module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c2b2d_DyadicRectangles

@[expose] public section

/-!
# `R18` Step 9a3b1: General Conditional Finite-Entropy Chain Rules & Fiber Bounds

Self-contained probability / information-theory lemmas backing the tile entropy and mutual
information budget of `R15` (L169–193):
1. `finEnt_ge_neg_log_of_atom_le`: atom-mass upper bound `∀ a, P(a) ≤ M` gives `H(P) ≥ -log M`.
2. `finEnt_le_log_card_of_support`: support inside `S : Finset γ` gives `H(P) ≤ log S.card`.
3. `klDiv_prod_right_eq_add_mutInfo`: `D(ρ ‖ ρ.fst × q) = D(ρ.snd ‖ q) + I(X; A)` for arbitrary
   `X` and finite `A`.
4. `condFinEnt_prod_fin_fst_eq_sum` & `sum_condAtom_mutInfo_eq_condFinEnt_sub`:
   `H(A | J, X) = ∑_j P(J = j) H(A | X, J = j)` and
   `∑_t P(T = t) I(X; A | T = t) = H(A | T) - H(A | X, T)`.
5. `condFinEnt_pair_eq_add` & `condFinEnt_snd_le_pair`:
   `H(A, B | X) = H(A | X) + H(B | X, A)` and `H(B | X) ≤ H(A, B | X)` for arbitrary `X` and
   finite `A, B`.
6. `condFinEnt_le_log_card_of_fiber`: if `X : Ω → α` (`StandardBorelSpace Ω`, measurable diagonal
   on `α`) has fiber covers of `A : Ω → γ` (`Fintype γ`) of cardinality `≤ N` on a full-measure
   set `S`, then `H(A | X) ≤ log N`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ## 1. Finite-Alphabet Entropy Lower & Support Upper Bounds -/

/-- Atom-mass lower bound on Shannon entropy: if `∀ a, P({a}) ≤ M` (`M > 0`), then `-log M ≤ H(P)`. -/
lemma finEnt_ge_neg_log_of_atom_le {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (ν : Measure γ) [IsProbabilityMeasure ν] {M : ℝ} (_hM : 0 < M)
    (hle : ∀ a : γ, (ν {a}).toReal ≤ M) :
    -Real.log M ≤ finEnt ν := by
  have hsum1 : ∑ a : γ, (ν {a}).toReal = 1 := by
    have h1 : ∑ a : γ, ν {a} = 1 := by
      rw [← measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
        (fun x _ => measurableSet_singleton x)]
      have hu : (⋃ a ∈ (Finset.univ : Finset γ), ({a} : Set γ)) = univ := by ext y; simp
      rw [hu, measure_univ]
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top ν _), h1, ENNReal.toReal_one]
  calc -Real.log M = ∑ a : γ, -(ν {a}).toReal * Real.log M := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, hsum1]; ring
    _ ≤ ∑ a : γ, -(ν {a}).toReal * Real.log (ν {a}).toReal := by
        refine Finset.sum_le_sum fun a _ => ?_
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := ν {a})) with h0 | hpos
        · simp [← h0]
        · have hlog : Real.log (ν {a}).toReal ≤ Real.log M := Real.log_le_log hpos (hle a)
          nlinarith only [hpos, hlog]

/-- Support upper bound on Shannon entropy: if `ν` is supported on `S : Finset γ` (`1 ≤ S.card`),
then `finEnt ν ≤ Real.log S.card`. -/
lemma finEnt_le_log_card_of_support {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (ν : Measure γ) [IsProbabilityMeasure ν]
    {S : Finset γ} (hS : 1 ≤ S.card) (hsupp : ∀ a : γ, a ∉ S → ν {a} = 0) :
    finEnt ν ≤ Real.log (S.card : ℝ) := by
  have hsumS : ∑ a ∈ S, (ν {a}).toReal = 1 := by
    have h1 : ∑ a : γ, ν {a} = 1 := by
      rw [← measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
        (fun x _ => measurableSet_singleton x)]
      have hu : (⋃ a ∈ (Finset.univ : Finset γ), ({a} : Set γ)) = univ := by ext y; simp
      rw [hu, measure_univ]
    have h2 : ∑ a ∈ S, ν {a} = 1 := by
      rw [← h1]; exact Finset.sum_subset (Finset.subset_univ S) fun a _ ha => hsupp a ha
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top ν _), h2, ENNReal.toReal_one]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hent_S : finEnt ν = ∑ a ∈ S, -(ν {a}).toReal * Real.log (ν {a}).toReal := by
    unfold finEnt; exact (Finset.sum_subset (Finset.subset_univ S) fun a _ ha => by simp [hsupp a ha]).symm
  have hle : ∑ a ∈ S, (-(ν {a}).toReal * Real.log (ν {a}).toReal - (ν {a}).toReal * Real.log (S.card : ℝ)) ≤
      ∑ a ∈ S, ((S.card : ℝ)⁻¹ - (ν {a}).toReal) := by
    refine Finset.sum_le_sum fun a _ => ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := ν {a})) with h0 | hpos
    · simp only [← h0, neg_zero, zero_mul, sub_zero]; positivity
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hS_pos) hpos)
      rw [Real.log_div (inv_pos.mpr hS_pos).ne' hpos.ne', Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hrhs : (ν {a}).toReal * ((S.card : ℝ)⁻¹ / (ν {a}).toReal - 1) = (S.card : ℝ)⁻¹ - (ν {a}).toReal := by
        field_simp [hpos.ne']
      rw [hrhs] at hmul; linarith only [hmul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hent_S, ← Finset.sum_mul, hsumS, one_mul,
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS_pos.ne', sub_self] at hle
  linarith only [hle]

/-! ## 2. Exact Discrete-Conditioning Identities & Chain Rule over Arbitrary Spaces -/

/-- Exact KL decomposition against a product reference with arbitrary first marginal and finite
second marginal: `D(ρ ‖ ρ.fst × q) = D(ρ.snd ‖ q) + I(X; A)`. -/
lemma klDiv_prod_right_eq_add_mutInfo {α γ : Type*} [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (ρ : Measure (α × γ)) [IsProbabilityMeasure ρ]
    (q : Measure γ) [IsProbabilityMeasure q] :
    InformationTheory.klDiv ρ (ρ.fst.prod q) = InformationTheory.klDiv ρ.snd q + mutInfo ρ := by
  classical
  have : ∀ a : γ, IsProbabilityMeasure (condAtom ρ a) := isProbabilityMeasure_condAtom ρ
  let κ : Kernel γ α := { toFun := condAtom ρ, measurable' := measurable_of_countable _ }
  have : IsMarkovKernel κ := ⟨fun a => by change IsProbabilityMeasure (condAtom ρ a); infer_instance⟩
  have hν_eq : ρ.snd = ∑ a : γ, (ρ.snd {a}) • Measure.dirac a := by
    ext s hs
    simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    have hsum : ρ.snd s = ∑ a ∈ Finset.univ.filter (· ∈ s), ρ.snd {a} := by
      rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun a _ => measurableSet_singleton a)]
      congr 1; ext x; simp
    rw [hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ s <;> simp [Set.indicator, ha]
  have hdisint : measSwap ρ = ρ.snd ⊗ₘ κ := by
    ext s hs
    rw [measSwap, Measure.map_apply measurable_swap hs, Measure.compProd_apply hs, hν_eq]
    simp only [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have hpart : (Prod.swap ⁻¹' s : Set (α × γ)) = ⋃ a : γ, (Prod.swap ⁻¹' s ∩ (univ ×ˢ {a})) := by
      ext ⟨x, y⟩; simp
    rw [hpart, measure_iUnion (f := fun a : γ => Prod.swap ⁻¹' s ∩ ((univ : Set α) ×ˢ ({a} : Set γ)))
      (fun a b hab => Set.disjoint_left.mpr fun p hp1 hp2 =>
        hab (hp1.2.2.symm.trans hp2.2.2))
      (fun a => (measurable_swap hs).inter (MeasurableSet.univ.prod (measurableSet_singleton a))), tsum_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ρ (Prod.swap ⁻¹' s ∩ univ ×ˢ {a}) = ρ.snd {a} * condAtom ρ a (Prod.mk a ⁻¹' s)
    unfold condAtom
    split_ifs with h0
    · rw [h0, zero_mul]
      exact measure_mono_null (t := Prod.snd ⁻¹' {a}) (fun p hp => hp.2.2)
        (by rwa [← Measure.snd_apply (measurableSet_singleton a)])
    · rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul,
        Measure.fst_apply (measurable_prodMk_left hs),
        Measure.restrict_apply (measurable_fst (measurable_prodMk_left hs))]
      congr 1; ext ⟨x, y⟩; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and]
      exact ⟨fun ⟨hx, hy⟩ => ⟨hy ▸ hx, hy⟩, fun ⟨hx, hy⟩ => ⟨hy ▸ hx, hy⟩⟩
  have hswap : InformationTheory.klDiv ρ (ρ.fst.prod q) = InformationTheory.klDiv (measSwap ρ) (q.prod ρ.fst) := by
    conv_rhs => rw [← measSwap_prod]
    exact (klDiv_map_measurableEquiv ρ (ρ.fst.prod q) MeasurableEquiv.prodComm).symm
  rw [hswap, hdisint, ← Measure.compProd_const (μ := q) (ν := ρ.fst), klDiv_compProd_eq_add,
    ← hdisint, Measure.compProd_const, ← measSwap_prod]
  congr 1
  exact klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) MeasurableEquiv.prodComm

/-- Conditioning out a finite first coordinate `J : Ω → ι` in `condFinEnt`:
`H(A | (J, X)) = ∑_i P(J = i) H(A | X, J = i)`. -/
lemma condFinEnt_prod_fin_fst_eq_sum {Ω ι α γ : Type*} [Fintype ι] [Fintype γ]
    [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSingletonClass ι] [MeasurableSingletonClass γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {J : Ω → ι} {X : Ω → α} {A : Ω → γ}
    (hJ : Measurable J) (hX : Measurable X) (hA : Measurable A) :
    let μ_i : ι → Measure Ω := fun i => condAtom (μ.map (fun ω => (ω, J ω))) i
    condFinEnt (μ.map (fun ω => ((J ω, X ω), A ω))) =
      ∑ i : ι, (μ (J ⁻¹' {i})).toReal * condFinEnt ((μ_i i).map (fun ω => (X ω, A ω))) := by
  classical
  intro μ_i
  have hmJ : Measurable fun ω => (ω, J ω) := measurable_id.prodMk hJ
  have hmXA : Measurable fun ω => (X ω, A ω) := hX.prodMk hA
  have hmJXA : Measurable fun ω => ((J ω, X ω), A ω) := (hJ.prodMk hX).prodMk hA
  have hmJX : Measurable fun ω => (J ω, X ω) := hJ.prodMk hX
  have : IsProbabilityMeasure (μ.map (fun ω => (ω, J ω))) :=
    ⟨by rw [Measure.map_apply hmJ MeasurableSet.univ]; exact measure_univ⟩
  have : ∀ i : ι, IsProbabilityMeasure (μ_i i) := fun i => isProbabilityMeasure_condAtom _ i
  let M : ι → Measure (α × γ) := fun i => (μ_i i).map (fun ω => (X ω, A ω))
  have : ∀ i : ι, IsProbabilityMeasure (M i) := fun i =>
    ⟨by rw [Measure.map_apply hmXA MeasurableSet.univ]; exact measure_univ⟩
  have hpi : ∀ i : ι, (μ.map (fun ω => (ω, J ω))).snd {i} = μ (J ⁻¹' {i}) := fun i => by
    rw [Measure.snd, Measure.map_map measurable_snd hmJ]
    exact Measure.map_apply hJ (measurableSet_singleton i)
  let w : ι → ℝ≥0 := fun i => (μ (J ⁻¹' {i})).toNNReal
  have hw_coe : ∀ i : ι, (w i : ℝ≥0∞) = μ (J ⁻¹' {i}) := fun i => ENNReal.coe_toNNReal (measure_ne_top _ _)
  let νJ : Measure ι := ∑ i : ι, (w i : ℝ≥0∞) • Measure.dirac i
  let κ : Kernel ι (α × γ) := { toFun := M, measurable' := measurable_of_countable _ }
  let η : Kernel ι (α × γ) := { toFun := fun i => (M i).fst.prod (μ.map A), measurable' := measurable_of_countable _ }
  have : IsMarkovKernel κ := ⟨fun i => by change IsProbabilityMeasure (M i); infer_instance⟩
  have : IsProbabilityMeasure (μ.map A) := ⟨by rw [Measure.map_apply hA MeasurableSet.univ]; exact measure_univ⟩
  have : IsMarkovKernel η := ⟨fun i => by change IsProbabilityMeasure ((M i).fst.prod (μ.map A)); infer_instance⟩
  have hμi_mul : ∀ i : ι, ∀ s : Set Ω, MeasurableSet s →
      μ (J ⁻¹' {i}) * μ_i i s = μ (s ∩ J ⁻¹' {i}) := fun i s hs => by
    dsimp only [μ_i, condAtom]; rw [hpi i]
    split_ifs with h0
    · rw [h0, zero_mul]; exact (measure_mono_null inter_subset_right h0).symm
    · rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul,
        Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
        Measure.map_apply hmJ ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton i)))]
      congr 1; ext ω; simp
  have hcomp_κ : νJ ⊗ₘ κ = μ.map (fun ω => (J ω, (X ω, A ω))) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply (hJ.prodMk hmXA) hs]
    simp only [νJ, κ, Kernel.coe_mk, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, hw_coe]
    have hpart : (fun ω => (J ω, (X ω, A ω))) ⁻¹' s =
        ⋃ i : ι, ((fun ω => (X ω, A ω)) ⁻¹' (Prod.mk i ⁻¹' s) ∩ J ⁻¹' {i}) := by
      ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨J ω, h, rfl⟩, fun ⟨i, h1, h2⟩ => h2 ▸ h1⟩
    rw [hpart, measure_iUnion
      (f := fun i : ι => (fun ω => (X ω, A ω)) ⁻¹' (Prod.mk i ⁻¹' s) ∩ J ⁻¹' {i})
      (fun i j hij => Set.disjoint_left.mpr fun ω h1 h2 => hij (h1.2.symm.trans h2.2))
      (fun i => (hmXA (measurable_prodMk_left hs)).inter (hJ (measurableSet_singleton i))), tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_apply hmXA (measurable_prodMk_left hs), hμi_mul i _ (hmXA (measurable_prodMk_left hs))]
  have hcomp_η : νJ ⊗ₘ η = ((μ.map (fun ω => (J ω, X ω))).prod (μ.map A)).map (MeasurableEquiv.prodAssoc) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply MeasurableEquiv.prodAssoc.measurable hs]
    simp only [νJ, η, Kernel.coe_mk, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, hw_coe]
    have hprod_apply : ((μ.map (fun ω => (J ω, X ω))).prod (μ.map A)) (MeasurableEquiv.prodAssoc ⁻¹' s) =
        ∑ i : ι, μ (J ⁻¹' {i}) * ((M i).fst.prod (μ.map A)) (Prod.mk i ⁻¹' s) := by
      let κX : Kernel ι α := { toFun := fun i => (M i).fst, measurable' := measurable_of_countable _ }
      have : IsMarkovKernel κX := ⟨fun i => by change IsProbabilityMeasure (M i).fst; infer_instance⟩
      let νJX : Measure (ι × α) := νJ ⊗ₘ κX
      have hνJX_eq : νJX = μ.map (fun ω => (J ω, X ω)) := by
        ext t ht
        rw [Measure.compProd_apply ht, Measure.map_apply hmJX ht]
        simp only [νJ, κX, Kernel.coe_mk, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac,
          smul_eq_mul, hw_coe]
        have hpart : (fun ω => (J ω, X ω)) ⁻¹' t = ⋃ i : ι, (X ⁻¹' (Prod.mk i ⁻¹' t) ∩ J ⁻¹' {i}) := by
          ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
          exact ⟨fun h => ⟨J ω, h, rfl⟩, fun ⟨i, h1, h2⟩ => h2 ▸ h1⟩
        rw [hpart, measure_iUnion (f := fun i : ι => X ⁻¹' (Prod.mk i ⁻¹' t) ∩ J ⁻¹' {i})
          (fun i j hij => Set.disjoint_left.mpr fun ω h1 h2 => hij (h1.2.symm.trans h2.2))
          (fun i => (hX (measurable_prodMk_left ht)).inter (hJ (measurableSet_singleton i))), tsum_fintype]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hMfst : (M i).fst = (μ_i i).map X := by
          rw [Measure.fst, Measure.map_map measurable_fst hmXA]; rfl
        rw [hMfst, Measure.map_apply hX (measurable_prodMk_left ht), hμi_mul i _ (hX (measurable_prodMk_left ht))]
      rw [← hνJX_eq, Measure.prod_apply (MeasurableEquiv.prodAssoc.measurable hs)]
      have hlint : ∫⁻ p : ι × α, (μ.map A) (Prod.mk p ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' s)) ∂νJX =
          ∑ i : ι, μ (J ⁻¹' {i}) * ∫⁻ x : α, (μ.map A) (Prod.mk (i, x) ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' s)) ∂(M i).fst := by
        have hm_fn : Measurable fun p : ι × α => (μ.map A) (Prod.mk p ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' s)) :=
          measurable_measure_prodMk_left (MeasurableEquiv.prodAssoc.measurable hs)
        rw [Measure.lintegral_compProd hm_fn]
        simp only [νJ, κX, Kernel.coe_mk, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac,
          smul_eq_mul, hw_coe]
      rw [hlint]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.prod_apply (measurable_prodMk_left hs)]
      rfl
    exact hprod_apply.symm
  -- Compute `I((J, X); A)` via `klDiv_compProd_sum_dirac` + `klDiv_prod_right_eq_add_mutInfo`!
  have : IsProbabilityMeasure (μ.map (fun ω => ((J ω, X ω), A ω))) :=
    ⟨by rw [Measure.map_apply hmJXA MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure (μ.map (fun ω => (J ω, X ω))) :=
    ⟨by rw [Measure.map_apply hmJX MeasurableSet.univ]; exact measure_univ⟩
  have hmut_eq : mutInfo (μ.map (fun ω => ((J ω, X ω), A ω))) =
      ∑ i : ι, μ (J ⁻¹' {i}) * InformationTheory.klDiv (M i).snd (μ.map A) +
      ∑ i : ι, μ (J ⁻¹' {i}) * mutInfo (M i) := by
    have hfst : (μ.map (fun ω => ((J ω, X ω), A ω))).fst = μ.map (fun ω => (J ω, X ω)) := by
      rw [Measure.fst, Measure.map_map measurable_fst hmJXA]; rfl
    have hsnd : (μ.map (fun ω => ((J ω, X ω), A ω))).snd = μ.map A := by
      rw [Measure.snd, Measure.map_map measurable_snd hmJXA]; rfl
    have hmap_assoc : (μ.map (fun ω => ((J ω, X ω), A ω))).map MeasurableEquiv.prodAssoc =
        μ.map (fun ω => (J ω, (X ω, A ω))) := by
      rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable hmJXA]; rfl
    calc mutInfo (μ.map (fun ω => ((J ω, X ω), A ω)))
        = InformationTheory.klDiv (μ.map (fun ω => ((J ω, X ω), A ω))) ((μ.map (fun ω => (J ω, X ω))).prod (μ.map A)) := by
            unfold mutInfo; rw [hfst, hsnd]
      _ = InformationTheory.klDiv ((μ.map (fun ω => ((J ω, X ω), A ω))).map MeasurableEquiv.prodAssoc)
            (((μ.map (fun ω => (J ω, X ω))).prod (μ.map A)).map MeasurableEquiv.prodAssoc) :=
            (klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodAssoc).symm
      _ = InformationTheory.klDiv (νJ ⊗ₘ κ) (νJ ⊗ₘ η) := by rw [hmap_assoc, hcomp_κ, hcomp_η]
      _ = ∑ i : ι, μ (J ⁻¹' {i}) * InformationTheory.klDiv (M i) ((M i).fst.prod (μ.map A)) := by
            have h1 := klDiv_compProd_sum_dirac w κ η
            simpa only [νJ, hw_coe, κ, η, Kernel.coe_mk] using h1
      _ = ∑ i : ι, μ (J ⁻¹' {i}) * (InformationTheory.klDiv (M i).snd (μ.map A) + mutInfo (M i)) :=
            Finset.sum_congr rfl fun i _ => by rw [klDiv_prod_right_eq_add_mutInfo (M i) (μ.map A)]
      _ = ∑ i : ι, μ (J ⁻¹' {i}) * InformationTheory.klDiv (M i).snd (μ.map A) + ∑ i : ι, μ (J ⁻¹' {i}) * mutInfo (M i) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
  -- Also identify `∑ i, P(J=i) D(M_i.snd ‖ μ_A) = I(J; A)`!
  have : IsProbabilityMeasure (μ.map (fun ω => (A ω, J ω))) :=
    ⟨by rw [Measure.map_apply (hA.prodMk hJ) MeasurableSet.univ]; exact measure_univ⟩
  have hJA_eq : mutInfo (μ.map (fun ω => (A ω, J ω))) =
      ∑ i : ι, μ (J ⁻¹' {i}) * InformationTheory.klDiv (M i).snd (μ.map A) := by
    have hfst : (μ.map (fun ω => (A ω, J ω))).fst = μ.map A := by
      rw [Measure.fst, Measure.map_map measurable_fst (hA.prodMk hJ)]; rfl
    have h1 := klDiv_condAtom_sum (μ.map (fun ω => (A ω, J ω))) (μ.map A)
    rw [hfst, klDiv_self, zero_add] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsnd_i : (μ.map (fun ω => (A ω, J ω))).snd {i} = μ (J ⁻¹' {i}) := by
      rw [Measure.snd, Measure.map_map measurable_snd (hA.prodMk hJ)]
      exact Measure.map_apply hJ (measurableSet_singleton i)
    rw [hsnd_i]
    by_cases h0 : μ (J ⁻¹' {i}) = 0
    · simp [h0]
    · refine congrArg (fun ν => μ (J ⁻¹' {i}) * InformationTheory.klDiv ν (μ.map A)) ?_
      ext s hs
      rw [Measure.snd, Measure.map_map measurable_snd hmXA]
      change (condAtom (μ.map (fun ω => (A ω, J ω))) i) s = ((μ_i i).map A) s
      unfold condAtom
      rw [hsnd_i, ite_eq_right_iff.mpr fun h => (h0 h).elim, Measure.map_apply hA hs, Measure.smul_apply, smul_eq_mul,
        Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
        Measure.map_apply (hA.prodMk hJ) ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton i)))]
      have hmul := hμi_mul i (A ⁻¹' s) (hA hs)
      have hinv : μ_i i (A ⁻¹' s) = (μ (J ⁻¹' {i}))⁻¹ * μ (A ⁻¹' s ∩ J ⁻¹' {i}) := by
        rw [← hmul, ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
      rw [hinv]; congr 2; ext ω; simp
  -- Convert `hmut_eq` to `ℝ` using `mutInfo_le_finEnt`!
  have hJA_fin : mutInfo (μ.map (fun ω => (A ω, J ω))) ≠ ⊤ := by
    rw [← mutInfo_measSwap]
    exact (lt_of_le_of_lt (mutInfo_le_finEnt _) ENNReal.ofReal_lt_top).ne
  have hMi_fin : ∀ i : ι, mutInfo (M i) ≠ ⊤ := fun i =>
    (lt_of_le_of_lt (mutInfo_le_finEnt (M i)) ENNReal.ofReal_lt_top).ne
  have hterm_fin : ∀ i : ι, μ (J ⁻¹' {i}) * mutInfo (M i) ≠ ⊤ := fun i =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (hMi_fin i)
  have hsum_fin : ∑ i : ι, μ (J ⁻¹' {i}) * mutInfo (M i) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i _ => (hterm_fin i).lt_top).ne
  have hmut_real : (mutInfo (μ.map (fun ω => ((J ω, X ω), A ω)))).toReal =
      (mutInfo (μ.map (fun ω => (A ω, J ω)))).toReal + ∑ i : ι, (μ (J ⁻¹' {i})).toReal * (mutInfo (M i)).toReal := by
    rw [hmut_eq, ← hJA_eq, ENNReal.toReal_add hJA_fin hsum_fin, ENNReal.toReal_sum (fun i _ => hterm_fin i)]
    congr 1; exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_mul
  -- Evaluate `(mutInfo (A, J)).toReal = H(A) - ∑_i P(J=i) H(M_i.snd)` via `condFinEnt_eq_sum_condAtom`!
  have hJA_ent : finEnt (μ.map A) - (mutInfo (μ.map (fun ω => (A ω, J ω)))).toReal =
      ∑ i : ι, (μ (J ⁻¹' {i})).toReal * finEnt (M i).snd := by
    have hsw : condFinEnt (measSwap (μ.map (fun ω => (A ω, J ω)))) =
        ∑ i : ι, (μ (J ⁻¹' {i})).toReal * finEnt (M i).snd := by
      rw [condFinEnt_eq_sum_condAtom]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfst_i : (measSwap (μ.map (fun ω => (A ω, J ω)))).fst {i} = μ (J ⁻¹' {i}) := by
        rw [fst_measSwap, Measure.snd, Measure.map_map measurable_snd (hA.prodMk hJ)]
        exact Measure.map_apply hJ (measurableSet_singleton i)
      rw [hfst_i]
      by_cases h0 : μ (J ⁻¹' {i}) = 0
      · simp [h0]
      · refine congrArg (fun ν => (μ (J ⁻¹' {i})).toReal * finEnt ν) ?_
        have hss : measSwap (measSwap (μ.map (fun ω => (A ω, J ω)))) = μ.map (fun ω => (A ω, J ω)) := by
          unfold measSwap; rw [Measure.map_map measurable_swap measurable_swap]; simp
        rw [hss]
        ext s hs
        rw [Measure.snd, Measure.map_map measurable_snd hmXA]
        change (condAtom (μ.map (fun ω => (A ω, J ω))) i) s = ((μ_i i).map A) s
        unfold condAtom
        have hsnd_i : (μ.map (fun ω => (A ω, J ω))).snd {i} = μ (J ⁻¹' {i}) := by
          rw [Measure.snd, Measure.map_map measurable_snd (hA.prodMk hJ)]
          exact Measure.map_apply hJ (measurableSet_singleton i)
        rw [hsnd_i, ite_eq_right_iff.mpr fun h => (h0 h).elim, Measure.map_apply hA hs, Measure.smul_apply, smul_eq_mul,
          Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
          Measure.map_apply (hA.prodMk hJ) ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton i)))]
        have hmul := hμi_mul i (A ⁻¹' s) (hA hs)
        have hinv : μ_i i (A ⁻¹' s) = (μ (J ⁻¹' {i}))⁻¹ * μ (A ⁻¹' s ∩ J ⁻¹' {i}) := by
          rw [← hmul, ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
        rw [hinv]; congr 2; ext ω; simp
    have hsnd_sw : (measSwap (μ.map (fun ω => (A ω, J ω)))).snd = μ.map A := by
      rw [snd_measSwap, Measure.fst, Measure.map_map measurable_fst (hA.prodMk hJ)]; rfl
    unfold condFinEnt at hsw
    rw [hsnd_sw, mutInfo_measSwap] at hsw
    exact hsw
  have hsnd_JXA : (μ.map (fun ω => ((J ω, X ω), A ω))).snd = μ.map A := by
    rw [Measure.snd, Measure.map_map measurable_snd hmJXA]; rfl
  unfold condFinEnt
  rw [hsnd_JXA, hmut_real]
  calc finEnt (μ.map A) - ((mutInfo (μ.map (fun ω => (A ω, J ω)))).toReal + ∑ i : ι, (μ (J ⁻¹' {i})).toReal * (mutInfo (M i)).toReal)
      = (finEnt (μ.map A) - (mutInfo (μ.map (fun ω => (A ω, J ω)))).toReal) - ∑ i : ι, (μ (J ⁻¹' {i})).toReal * (mutInfo (M i)).toReal := by ring
    _ = ∑ i : ι, (μ (J ⁻¹' {i})).toReal * finEnt (M i).snd - ∑ i : ι, (μ (J ⁻¹' {i})).toReal * (mutInfo (M i)).toReal := by rw [hJA_ent]
    _ = ∑ i : ι, (μ (J ⁻¹' {i})).toReal * (finEnt (M i).snd - (mutInfo (M i)).toReal) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

/-- Average conditional mutual information identity:
`∑_t P(T = t) I(X; A | T = t) = H(A | T) - H(A | X, T)`. -/
lemma sum_condAtom_mutInfo_eq_condFinEnt_sub {Ω τ α γ : Type*} [Fintype τ] [Fintype γ]
    [MeasurableSpace Ω] [MeasurableSpace τ] [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSingletonClass τ] [MeasurableSingletonClass γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → τ} {X : Ω → α} {A : Ω → γ}
    (hT : Measurable T) (hX : Measurable X) (hA : Measurable A) :
    let μ_t : τ → Measure Ω := fun t => condAtom (μ.map (fun ω => (ω, T ω))) t
    ∑ t : τ, (μ (T ⁻¹' {t})).toReal * (mutInfo ((μ_t t).map (fun ω => (X ω, A ω)))).toReal =
      condFinEnt (μ.map (fun ω => (T ω, A ω))) - condFinEnt (μ.map (fun ω => ((T ω, X ω), A ω))) := by
  intro μ_t
  have hmωT : Measurable fun ω => (ω, T ω) := measurable_id.prodMk hT
  have h1 := condFinEnt_prod_fin_fst_eq_sum μ hT hX hA
  dsimp only at h1
  have : IsProbabilityMeasure (μ.map (fun ω => (T ω, A ω))) :=
    ⟨by rw [Measure.map_apply (hT.prodMk hA) MeasurableSet.univ]; exact measure_univ⟩
  have h2 : condFinEnt (μ.map (fun ω => (T ω, A ω))) =
      ∑ t : τ, (μ (T ⁻¹' {t})).toReal * finEnt (((μ_t t).map (fun ω => (X ω, A ω))).snd) := by
    rw [condFinEnt_eq_sum_condAtom]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfst_t : (μ.map (fun ω => (T ω, A ω))).fst {t} = μ (T ⁻¹' {t}) := by
      rw [Measure.fst, Measure.map_map measurable_fst (hT.prodMk hA)]
      exact Measure.map_apply hT (measurableSet_singleton t)
    rw [hfst_t]
    by_cases h0 : μ (T ⁻¹' {t}) = 0
    · simp [h0]
    · refine congrArg (fun ν => (μ (T ⁻¹' {t})).toReal * finEnt ν) ?_
      ext s hs
      rw [Measure.snd, Measure.map_map measurable_snd (hX.prodMk hA)]
      change condAtom (measSwap (μ.map (fun ω => (T ω, A ω)))) t s = ((μ_t t).map A) s
      unfold condAtom
      have hsnd_sw : (measSwap (μ.map (fun ω => (T ω, A ω)))).snd {t} = μ (T ⁻¹' {t}) := by
        rwa [snd_measSwap]
      have hsnd_ωT : (μ.map (fun ω => (ω, T ω))).snd {t} = μ (T ⁻¹' {t}) := by
        rw [Measure.snd, Measure.map_map measurable_snd hmωT]
        exact Measure.map_apply hT (measurableSet_singleton t)
      dsimp only [μ_t, condAtom]
      rw [hsnd_sw, hsnd_ωT, ite_eq_right_iff.mpr fun h => (h0 h).elim, ite_eq_right_iff.mpr fun h => (h0 h).elim,
        Measure.map_apply hA hs, Measure.smul_apply, smul_eq_mul, Measure.smul_apply, smul_eq_mul,
        Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
        Measure.fst_apply (hA hs), Measure.restrict_apply (measurable_fst (hA hs)),
        measSwap, Measure.map_apply measurable_swap
          ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton t))),
        Measure.map_apply (hT.prodMk hA) (measurable_swap ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton t)))),
        Measure.map_apply hmωT ((measurable_fst (hA hs)).inter (MeasurableSet.univ.prod (measurableSet_singleton t)))]
      refine congrArg (fun u => (μ (T ⁻¹' {t}))⁻¹ * μ u) ?_
      ext ω; simp
  rw [h2, h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold condFinEnt; ring

/-- General chain rule for two finite variables `(A, B)` conditioned on an arbitrary measurable `X`:
`H(A, B | X) = H(A | X) + H(B | (A, X))`. -/
lemma condFinEnt_pair_eq_add {Ω α β γ : Type*} [Fintype β] [Fintype γ]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {A : Ω → β} {B : Ω → γ}
    (hX : Measurable X) (hA : Measurable A) (hB : Measurable B) :
    condFinEnt (μ.map (fun ω => (X ω, (A ω, B ω)))) =
      condFinEnt (μ.map (fun ω => (X ω, A ω))) +
        condFinEnt (μ.map (fun ω => ((A ω, X ω), B ω))) := by
  classical
  have hmAB : Measurable fun ω => (A ω, B ω) := hA.prodMk hB
  have hmXAB : Measurable fun ω => (X ω, (A ω, B ω)) := hX.prodMk hmAB
  have hmXA : Measurable fun ω => (X ω, A ω) := hX.prodMk hA
  have hmXB : Measurable fun ω => (X ω, B ω) := hX.prodMk hB
  have hmωA : Measurable fun ω => (ω, A ω) := measurable_id.prodMk hA
  let μAB := μ.map (fun ω => (A ω, B ω))
  let μXAB := μ.map (fun ω => (X ω, (A ω, B ω)))
  let μXA := μ.map (fun ω => (X ω, A ω))
  let μωA := μ.map (fun ω => (ω, A ω))
  have : IsProbabilityMeasure μAB := ⟨by rw [Measure.map_apply hmAB MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure μXAB := ⟨by rw [Measure.map_apply hmXAB MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure μXA := ⟨by rw [Measure.map_apply hmXA MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure μωA := ⟨by rw [Measure.map_apply hmωA MeasurableSet.univ]; exact measure_univ⟩
  let μ_a : β → Measure Ω := fun a => condAtom μωA a
  have : ∀ a : β, IsProbabilityMeasure (μ_a a) := fun a => isProbabilityMeasure_condAtom _ a
  let ρ_a : β → Measure (α × γ) := fun a => (μ_a a).map (fun ω => (X ω, B ω))
  have : ∀ a : β, IsProbabilityMeasure (ρ_a a) := fun a =>
    ⟨by rw [Measure.map_apply hmXB MeasurableSet.univ]; exact measure_univ⟩
  -- Key helper: `μ(A=a) * μ_a(s) = μ(s ∩ A⁻¹{a})`
  have hμa_mul : ∀ a : β, ∀ s : Set Ω, MeasurableSet s →
      μ (A ⁻¹' {a}) * μ_a a s = μ (s ∩ A ⁻¹' {a}) := fun a s hs => by
    have hsnd : μωA.snd {a} = μ (A ⁻¹' {a}) := by
      rw [Measure.snd, Measure.map_map measurable_snd hmωA]; exact Measure.map_apply hA (measurableSet_singleton a)
    dsimp only [μ_a, condAtom]; rw [hsnd]
    split_ifs with h0
    · rw [h0, zero_mul]; exact (measure_mono_null inter_subset_right h0).symm
    · rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul,
        Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
        Measure.map_apply hmωA ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton a)))]
      congr 1; ext ω; simp
  -- Step 1: `I(X; (A, B)) = I(X; A) + ∑_a P(A=a) I(X; B | A=a)` via `klDiv_condAtom_sum`!
  have hmut_split : mutInfo μXAB =
      mutInfo μXA + ∑ a : β, μ (A ⁻¹' {a}) * mutInfo (ρ_a a) := by
    have hfst_XAB : μXAB.fst = μ.map X := by rw [Measure.fst, Measure.map_map measurable_fst hmXAB]; rfl
    have hfst_XA : μXA.fst = μ.map X := by rw [Measure.fst, Measure.map_map measurable_fst hmXA]; rfl
    have : IsProbabilityMeasure (μ.map X) := ⟨by rw [Measure.map_apply hX MeasurableSet.univ]; exact measure_univ⟩
    have h1 := klDiv_condAtom_sum μXAB (μ.map X)
    rw [hfst_XAB, klDiv_self, zero_add] at h1
    have h2 := klDiv_condAtom_sum μXA (μ.map X)
    rw [hfst_XA, klDiv_self, zero_add] at h2
    rw [← h1, ← h2, Fintype.sum_prod_type]
    have hterm_a : ∀ a : β, ∑ b : γ, μXAB.snd {(a, b)} * InformationTheory.klDiv (condAtom μXAB (a, b)) (μ.map X) =
        μXA.snd {a} * InformationTheory.klDiv (condAtom μXA a) (μ.map X) + μ (A ⁻¹' {a}) * mutInfo (ρ_a a) := fun a => by
      have ha_eq : μXA.snd {a} = μ (A ⁻¹' {a}) := by
        rw [Measure.snd, Measure.map_map measurable_snd hmXA]; exact Measure.map_apply hA (measurableSet_singleton a)
      rw [ha_eq]
      by_cases ha0 : μ (A ⁻¹' {a}) = 0
      · have hab0 : ∀ b : γ, μXAB.snd {(a, b)} = 0 := fun b => by
          rw [Measure.snd, Measure.map_map measurable_snd hmXAB]; dsimp only [Function.comp_def]
          rw [Measure.map_apply hmAB (measurableSet_singleton (a, b))]
          exact measure_mono_null (fun ω hω => (Prod.mk.inj hω).1) ha0
        simp [ha0, hab0]
      · have hca_a : (ρ_a a).fst = condAtom μXA a := by
          ext s hs
          rw [Measure.fst, Measure.map_map measurable_fst hmXB]
          change (μ_a a).map X s = condAtom μXA a s
          unfold condAtom; rw [ha_eq, ite_eq_right_iff.mpr fun h => (ha0 h).elim, Measure.map_apply hX hs, Measure.smul_apply, smul_eq_mul,
            Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
            Measure.map_apply hmXA ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton a)))]
          have hinv : μ_a a (X ⁻¹' s) = (μ (A ⁻¹' {a}))⁻¹ * μ (X ⁻¹' s ∩ A ⁻¹' {a}) := by
            rw [← hμa_mul a _ (hX hs), ← mul_assoc, ENNReal.inv_mul_cancel ha0 (measure_ne_top _ _), one_mul]
          rw [hinv]; congr 2; ext ω; simp
        have hka := klDiv_condAtom_sum (ρ_a a) (μ.map X)
        rw [hca_a] at hka
        calc ∑ b : γ, μXAB.snd {(a, b)} * InformationTheory.klDiv (condAtom μXAB (a, b)) (μ.map X)
            = ∑ b : γ, μ (A ⁻¹' {a}) * ((ρ_a a).snd {b} * InformationTheory.klDiv (condAtom (ρ_a a) b) (μ.map X)) := by
                refine Finset.sum_congr rfl fun b _ => ?_
                have hab_eq : μXAB.snd {(a, b)} = μ (B ⁻¹' {b} ∩ A ⁻¹' {a}) := by
                  rw [Measure.snd, Measure.map_map measurable_snd hmXAB]; dsimp only [Function.comp_def]
                  rw [Measure.map_apply hmAB (measurableSet_singleton (a, b))]
                  congr 1; ext ω; simp [and_comm]
                have hrb_eq : (ρ_a a).snd {b} = (μ (A ⁻¹' {a}))⁻¹ * μ (B ⁻¹' {b} ∩ A ⁻¹' {a}) := by
                  rw [Measure.snd, Measure.map_map measurable_snd hmXB]
                  change (μ_a a).map B {b} = _
                  rw [Measure.map_apply hB (measurableSet_singleton b), ← hμa_mul a _ (hB (measurableSet_singleton b)),
                    ← mul_assoc, ENNReal.inv_mul_cancel ha0 (measure_ne_top _ _), one_mul]
                have hmul_b : μ (A ⁻¹' {a}) * (ρ_a a).snd {b} = μXAB.snd {(a, b)} := by
                  rw [hrb_eq, hab_eq, ← mul_assoc, ENNReal.mul_inv_cancel ha0 (measure_ne_top _ _), one_mul]
                rw [← mul_assoc, hmul_b]
                by_cases hb0 : μXAB.snd {(a, b)} = 0
                · simp [hb0]
                · refine congrArg (fun ν => μXAB.snd {(a, b)} * InformationTheory.klDiv ν (μ.map X)) ?_
                  have hrb_ne : (ρ_a a).snd {b} ≠ 0 := fun h0 => hb0 (by rw [← hmul_b, h0, mul_zero])
                  ext s hs; unfold condAtom
                  rw [ite_eq_right_iff.mpr fun h => (hb0 h).elim, ite_eq_right_iff.mpr fun h => (hrb_ne h).elim,
                    Measure.smul_apply, smul_eq_mul, Measure.smul_apply, smul_eq_mul,
                    Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
                    Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
                    Measure.map_apply hmXAB ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton (a, b)))),
                    Measure.map_apply hmXB ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton b)))]
                  have hpre1 : (fun ω => (X ω, (A ω, B ω))) ⁻¹' (Prod.fst ⁻¹' s ∩ univ ×ˢ {(a, b)}) =
                      (X ⁻¹' s ∩ B ⁻¹' {b}) ∩ A ⁻¹' {a} := by ext ω; simp; tauto
                  have hpre2 : (fun ω => (X ω, B ω)) ⁻¹' (Prod.fst ⁻¹' s ∩ univ ×ˢ {b}) = X ⁻¹' s ∩ B ⁻¹' {b} := by ext ω; simp
                  rw [hpre1, hpre2, ← hμa_mul a _ ((hX hs).inter (hB (measurableSet_singleton b))), ← hmul_b,
                    ENNReal.mul_inv (Or.inl ha0) (Or.inl (measure_ne_top _ _)), mul_assoc,
                    mul_left_comm (μ (A ⁻¹' {a}))⁻¹, ← mul_assoc (μ (A ⁻¹' {a}))⁻¹,
                    ENNReal.inv_mul_cancel ha0 (measure_ne_top _ _), one_mul]
          _ = μ (A ⁻¹' {a}) * (∑ b : γ, (ρ_a a).snd {b} * InformationTheory.klDiv (condAtom (ρ_a a) b) (μ.map X)) := by
                rw [← Finset.mul_sum]
          _ = μ (A ⁻¹' {a}) * InformationTheory.klDiv (condAtom μXA a) (μ.map X) + μ (A ⁻¹' {a}) * mutInfo (ρ_a a) := by
                rw [hka, mul_add]
    rw [Finset.sum_congr rfl fun a _ => hterm_a a, Finset.sum_add_distrib]
  -- Step 2: Convert `hmut_split` to `ℝ` and combine with `finEnt_prod_eq_add_condFinEnt` & `condFinEnt_prod_fin_fst_eq_sum`!
  have hXA_fin : mutInfo μXA ≠ ⊤ := (lt_of_le_of_lt (mutInfo_le_finEnt _) ENNReal.ofReal_lt_top).ne
  have hρ_fin : ∀ a : β, mutInfo (ρ_a a) ≠ ⊤ := fun a => (lt_of_le_of_lt (mutInfo_le_finEnt _) ENNReal.ofReal_lt_top).ne
  have hterm_fin : ∀ a : β, μ (A ⁻¹' {a}) * mutInfo (ρ_a a) ≠ ⊤ := fun a => ENNReal.mul_ne_top (measure_ne_top _ _) (hρ_fin a)
  have hsum_fin : ∑ a : β, μ (A ⁻¹' {a}) * mutInfo (ρ_a a) ≠ ⊤ := (ENNReal.sum_lt_top.mpr fun a _ => (hterm_fin a).lt_top).ne
  have hmut_real : (mutInfo μXAB).toReal =
      (mutInfo μXA).toReal + ∑ a : β, (μ (A ⁻¹' {a})).toReal * (mutInfo (ρ_a a)).toReal := by
    rw [hmut_split, ENNReal.toReal_add hXA_fin hsum_fin, ENNReal.toReal_sum (fun a _ => hterm_fin a)]
    congr 1; exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
  have hAB_ent := finEnt_prod_eq_add_condFinEnt μAB
  have hAB_cond : condFinEnt μAB = ∑ a : β, (μ (A ⁻¹' {a})).toReal * finEnt (ρ_a a).snd := by
    rw [condFinEnt_eq_sum_condAtom]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hfst_a : μAB.fst {a} = μ (A ⁻¹' {a}) := by
      rw [Measure.fst, Measure.map_map measurable_fst hmAB]; exact Measure.map_apply hA (measurableSet_singleton a)
    rw [hfst_a]
    by_cases h0 : μ (A ⁻¹' {a}) = 0
    · simp [h0]
    · refine congrArg (fun ν => (μ (A ⁻¹' {a})).toReal * finEnt ν) ?_
      ext s hs
      rw [Measure.snd, Measure.map_map measurable_snd hmXB]
      change condAtom (measSwap μAB) a s = (μ_a a).map B s
      unfold condAtom
      have hsnd_sw : (measSwap μAB).snd {a} = μ (A ⁻¹' {a}) := by rwa [snd_measSwap]
      rw [hsnd_sw, ite_eq_right_iff.mpr fun h => (h0 h).elim, Measure.map_apply hB hs, Measure.smul_apply, smul_eq_mul,
        Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
        measSwap, Measure.map_apply measurable_swap ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton a))),
        Measure.map_apply hmAB (measurable_swap ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton a))))]
      have hinv : μ_a a (B ⁻¹' s) = (μ (A ⁻¹' {a}))⁻¹ * μ (B ⁻¹' s ∩ A ⁻¹' {a}) := by
        rw [← hμa_mul a _ (hB hs), ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
      rw [hinv]; congr 2; ext ω; simp [and_comm]
  have hfst_AB : μAB.fst = μXA.snd := by
    rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst hmAB, Measure.map_map measurable_snd hmXA]; rfl
  have hsnd_XAB : μXAB.snd = μAB := by
    rw [Measure.snd, Measure.map_map measurable_snd hmXAB]; rfl
  have hcond_AX := condFinEnt_prod_fin_fst_eq_sum μ hA hX hB
  dsimp only at hcond_AX
  change condFinEnt μXAB = condFinEnt μXA + condFinEnt (μ.map (fun ω => ((A ω, X ω), B ω)))
  unfold condFinEnt at hcond_AX ⊢
  rw [hsnd_XAB, hAB_ent, hfst_AB, hAB_cond, hmut_real, hcond_AX]
  have hsum_sub : ∑ a : β, (μ (A ⁻¹' {a})).toReal * (finEnt (ρ_a a).snd - (mutInfo (ρ_a a)).toReal) =
      ∑ a : β, (μ (A ⁻¹' {a})).toReal * finEnt (ρ_a a).snd -
        ∑ a : β, (μ (A ⁻¹' {a})).toReal * (mutInfo (ρ_a a)).toReal := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  linarith only [hsum_sub]

/-- Monotonicity of conditional finite entropy in the target: `H(B | X) ≤ H((A, B) | X)`. -/
lemma condFinEnt_snd_le_pair {Ω α β γ : Type*} [Fintype β] [Fintype γ]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {A : Ω → β} {B : Ω → γ}
    (hX : Measurable X) (hA : Measurable A) (hB : Measurable B) :
    condFinEnt (μ.map (fun ω => (X ω, B ω))) ≤ condFinEnt (μ.map (fun ω => (X ω, (A ω, B ω)))) := by
  have heq_swap : condFinEnt (μ.map (fun ω => (X ω, (A ω, B ω)))) =
      condFinEnt (μ.map (fun ω => (X ω, (B ω, A ω)))) := by
    let e : (α × (β × γ)) ≃ᵐ (α × (γ × β)) := (MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodComm
    have hmap : (μ.map (fun ω => (X ω, (A ω, B ω)))).map e = μ.map (fun ω => (X ω, (B ω, A ω))) := by
      rw [Measure.map_map e.measurable (hX.prodMk (hA.prodMk hB))]; rfl
    have hmut : mutInfo (μ.map (fun ω => (X ω, (B ω, A ω)))) = mutInfo (μ.map (fun ω => (X ω, (A ω, B ω)))) := by
      unfold mutInfo
      have hprod : ((μ.map (fun ω => (X ω, (A ω, B ω)))).fst.prod (μ.map (fun ω => (X ω, (A ω, B ω)))).snd).map e =
          (μ.map (fun ω => (X ω, (B ω, A ω)))).fst.prod (μ.map (fun ω => (X ω, (B ω, A ω)))).snd := by
        have hf : (μ.map (fun ω => (X ω, (B ω, A ω)))).fst = (μ.map (fun ω => (X ω, (A ω, B ω)))).fst := by
          rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (hX.prodMk (hB.prodMk hA)),
            Measure.map_map measurable_fst (hX.prodMk (hA.prodMk hB))]; rfl
        have hs : (μ.map (fun ω => (X ω, (B ω, A ω)))).snd =
            (μ.map (fun ω => (X ω, (A ω, B ω)))).snd.map MeasurableEquiv.prodComm := by
          rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hX.prodMk (hB.prodMk hA)),
            Measure.map_map measurable_snd (hX.prodMk (hA.prodMk hB)),
            Measure.map_map MeasurableEquiv.prodComm.measurable (measurable_snd.comp (hX.prodMk (hA.prodMk hB)))]; rfl
        rw [hf, hs]
        have hmp := Measure.map_prod_map (μ.map (fun ω => (X ω, (A ω, B ω)))).fst
          (μ.map (fun ω => (X ω, (A ω, B ω)))).snd measurable_id MeasurableEquiv.prodComm.measurable
        rw [Measure.map_id] at hmp
        exact hmp.symm
      rw [← hprod, ← hmap]
      exact klDiv_map_measurableEquiv _ _ e
    have hent : finEnt (μ.map (fun ω => (X ω, (B ω, A ω)))).snd = finEnt (μ.map (fun ω => (X ω, (A ω, B ω)))).snd := by
      have hs : (μ.map (fun ω => (X ω, (B ω, A ω)))).snd =
          (μ.map (fun ω => (X ω, (A ω, B ω)))).snd.map (Equiv.prodComm β γ) := by
        rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hX.prodMk (hB.prodMk hA)),
          Measure.map_map measurable_snd (hX.prodMk (hA.prodMk hB))]
        rw [Measure.map_map (show Measurable (Equiv.prodComm β γ) from measurable_swap)
          (measurable_snd.comp (hX.prodMk (hA.prodMk hB)))]; rfl
      rw [hs]; exact finEnt_map_equiv _ (Equiv.prodComm β γ)
    unfold condFinEnt; rw [hent, hmut]
  rw [heq_swap, condFinEnt_pair_eq_add μ hX hB hA]
  have : IsProbabilityMeasure (μ.map (fun ω => ((B ω, X ω), A ω))) :=
    ⟨by rw [Measure.map_apply ((hB.prodMk hX).prodMk hA) MeasurableSet.univ]; exact measure_univ⟩
  linarith only [condFinEnt_nonneg (μ.map (fun ω => ((B ω, X ω), A ω)))]

/-! ## 3. Uniform Fiber-Cardinality Upper Bound on `condFinEnt` -/

private lemma lintegral_fin_eq_sum {γ : Type*} [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (ν : Measure γ) (f : γ → ℝ≥0∞) :
    ∫⁻ a, f a ∂ν = ∑ a : γ, f a * ν {a} := by
  classical
  have hdecomp : ν = ∑ a : γ, (ν {a}) • Measure.dirac a := by
    ext t ht
    simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ ht]
    have hsum : ν t = ∑ a ∈ Finset.univ.filter (· ∈ t), ν {a} := by
      rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun a _ => measurableSet_singleton a)]
      congr 1; ext y; simp
    rw [hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ t
    · simp only [ha, ↓reduceIte, Set.indicator_of_mem ha, Pi.one_apply, mul_one]
    · simp only [ha, ↓reduceIte, Set.indicator_of_notMem ha, mul_zero]
  conv_lhs => rw [hdecomp]
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

private lemma rnDeriv_compProd_fin {α γ : Type*}
    [MeasurableSpace α] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (ρXA : Measure (α × γ)) [IsProbabilityMeasure ρXA]
    (κA : Kernel α γ) [IsMarkovKernel κA]
    (hdisint_XA : ρXA.fst ⊗ₘ κA = ρXA)
    (ν : Measure γ) [IsProbabilityMeasure ν] (hν : ρXA.snd = ν)
    (hac : ρXA ≪ ρXA.fst.prod ν) :
    ρXA.rnDeriv (ρXA.fst.prod ν) =ᵐ[ρXA.fst.prod ν]
      fun p : α × γ => κA p.1 {p.2} / ν {p.2} := by
  classical
  have hmarg_enn : ∀ a : γ, ∫⁻ x, κA x {a} ∂ρXA.fst = ν {a} := fun a => by
    rw [← hν]
    have h2 := Measure.compProd_apply_prod (μ := ρXA.fst) (κ := κA) MeasurableSet.univ (measurableSet_singleton a)
    rw [hdisint_XA, Measure.restrict_univ] at h2
    rw [Measure.snd_apply (measurableSet_singleton a), ← show (univ ×ˢ {a} : Set (α × γ)) = Prod.snd ⁻¹' {a} by ext ⟨_, _⟩; simp, h2]
  have hzero_ae : ∀ a : γ, ν {a} = 0 → ∀ᵐ x ∂ρXA.fst, κA x {a} = 0 := fun a ha0 =>
    (lintegral_eq_zero_iff (Kernel.measurable_coe κA (measurableSet_singleton a))).mp (ha0 ▸ hmarg_enn a)
  have hm_prod_fin : ∀ (f : α × γ → ℝ≥0∞),
      (∀ a : γ, Measurable fun x => f (x, a)) → Measurable f := fun f hf s hs => by
    have hpre : f ⁻¹' s = ⋃ a : γ, ((fun x => f (x, a)) ⁻¹' s) ×ˢ {a} := by
      ext ⟨x, a⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun a => (hf a hs).prod (measurableSet_singleton a)
  have hm_rfun : Measurable (fun p : α × γ => κA p.1 {p.2} / ν {p.2}) :=
    hm_prod_fin (fun p : α × γ => κA p.1 {p.2} / ν {p.2}) fun a =>
      (Kernel.measurable_coe κA (measurableSet_singleton a)).div_const (ν {a})
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measure.measurable_rnDeriv _ _) hm_rfun fun s hs _ => ?_
  have hL : ∫⁻ p in s, ρXA.rnDeriv (ρXA.fst.prod ν) p ∂(ρXA.fst.prod ν) =
      ∫⁻ x, κA x (Prod.mk x ⁻¹' s) ∂ρXA.fst := by
    rw [Measure.setLIntegral_rnDeriv hac s]
    conv_lhs => rw [← hdisint_XA]
    exact Measure.compProd_apply hs
  rw [hL, ← lintegral_indicator hs, lintegral_prod _ (hm_rfun.indicator hs).aemeasurable]
  have hR_sum : ∫⁻ x, ∫⁻ a, s.indicator (fun p : α × γ => κA p.1 {p.2} / ν {p.2}) (x, a) ∂ν ∂ρXA.fst =
      ∑ a : γ, ∫⁻ x, ({ x : α | (x, a) ∈ s }.indicator (fun x => (κA x {a} / ν {a}) * ν {a}) x) ∂ρXA.fst := by
    have hsec : ∀ x : α, ∫⁻ a, s.indicator (fun p : α × γ => κA p.1 {p.2} / ν {p.2}) (x, a) ∂ν =
        ∑ a : γ, { x : α | (x, a) ∈ s }.indicator (fun x => (κA x {a} / ν {a}) * ν {a}) x := fun x => by
      rw [lintegral_fin_eq_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hxa : (x, a) ∈ s
      · rw [Set.indicator_of_mem hxa, Set.indicator_of_mem (show x ∈ { x : α | (x, a) ∈ s } from hxa)]
      · rw [Set.indicator_of_notMem hxa, Set.indicator_of_notMem (show x ∉ { x : α | (x, a) ∈ s } from hxa), zero_mul]
    rw [lintegral_congr hsec]
    refine lintegral_finsetSum _ fun a _ => ?_
    have hm_sec : MeasurableSet { x : α | (x, a) ∈ s } := (measurable_id.prodMk measurable_const) hs
    exact (((Kernel.measurable_coe κA (measurableSet_singleton a)).div_const (ν {a})).mul
      (measurable_const (a := ν {a}))).indicator hm_sec
  have hL_sum : ∫⁻ x, κA x (Prod.mk x ⁻¹' s) ∂ρXA.fst =
      ∑ a : γ, ∫⁻ x, ({ x : α | (x, a) ∈ s }.indicator (fun x => κA x {a}) x) ∂ρXA.fst := by
    have hsec : ∀ x : α, κA x (Prod.mk x ⁻¹' s) =
        ∑ a : γ, { x : α | (x, a) ∈ s }.indicator (fun x => κA x {a}) x := fun x => by
      have hsum : κA x (Prod.mk x ⁻¹' s) = ∑ a ∈ Finset.univ.filter (fun a => (x, a) ∈ s), κA x {a} := by
        rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
          (fun a _ => measurableSet_singleton a)]
        congr 1; ext a; simp
      rw [hsum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hxa : (x, a) ∈ s
      · rw [ite_eq_left_iff.mpr fun h => (h hxa).elim,
          Set.indicator_of_mem (show x ∈ { x : α | (x, a) ∈ s } from hxa)]
      · rw [ite_eq_right_iff.mpr fun h => (hxa h).elim,
          Set.indicator_of_notMem (show x ∉ { x : α | (x, a) ∈ s } from hxa)]
    rw [lintegral_congr hsec]
    refine lintegral_finsetSum _ fun a _ => ?_
    exact (Kernel.measurable_coe κA (measurableSet_singleton a)).indicator ((measurable_id.prodMk measurable_const) hs)
  rw [hR_sum, hL_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha0 : ν {a} = 0
  · refine lintegral_congr_ae ?_
    filter_upwards [hzero_ae a ha0] with x hx
    by_cases hxa : (x, a) ∈ s
    · rw [Set.indicator_of_mem (show x ∈ { x : α | (x, a) ∈ s } from hxa),
        Set.indicator_of_mem (show x ∈ { x : α | (x, a) ∈ s } from hxa), ha0, hx, mul_zero]
    · rw [Set.indicator_of_notMem (show x ∉ { x : α | (x, a) ∈ s } from hxa),
        Set.indicator_of_notMem (show x ∉ { x : α | (x, a) ∈ s } from hxa)]
  · refine lintegral_congr fun x => ?_
    by_cases hxa : (x, a) ∈ s
    · rw [Set.indicator_of_mem (show x ∈ { x : α | (x, a) ∈ s } from hxa),
        Set.indicator_of_mem (show x ∈ { x : α | (x, a) ∈ s } from hxa)]
      exact (ENNReal.div_mul_cancel ha0 (measure_ne_top _ _)).symm
    · rw [Set.indicator_of_notMem (show x ∉ { x : α | (x, a) ∈ s } from hxa),
        Set.indicator_of_notMem (show x ∉ { x : α | (x, a) ∈ s } from hxa)]

/-- Disintegration formula for conditional finite entropy: if `ρXA = ρXA.fst ⊗ₘ κA` for a
Markov kernel `κA : Kernel α γ`, then `H(A | X) = ∫ x, finEnt (κA x) ∂ρXA.fst`. -/
lemma condFinEnt_eq_integral_disint {α γ : Type*}
    [MeasurableSpace α] [Fintype γ] [Nonempty γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (ρXA : Measure (α × γ)) [IsProbabilityMeasure ρXA]
    (κA : Kernel α γ) [IsMarkovKernel κA]
    (hdisint_XA : ρXA.fst ⊗ₘ κA = ρXA) :
    condFinEnt ρXA = ∫ x, finEnt (κA x) ∂ρXA.fst ∧
      Integrable (fun x => finEnt (κA x)) ρXA.fst := by
  classical
  have hmarg_enn : ∀ a : γ, ∫⁻ x, κA x {a} ∂ρXA.fst = ρXA.snd {a} := fun a => by
    have h2 := Measure.compProd_apply_prod (μ := ρXA.fst) (κ := κA) MeasurableSet.univ (measurableSet_singleton a)
    rw [hdisint_XA, Measure.restrict_univ] at h2
    rw [Measure.snd_apply (measurableSet_singleton a), ← show (univ ×ˢ {a} : Set (α × γ)) = Prod.snd ⁻¹' {a} by ext ⟨_, _⟩; simp, h2]
  have hzero_ae : ∀ a : γ, ρXA.snd {a} = 0 → ∀ᵐ x ∂ρXA.fst, κA x {a} = 0 := fun a ha0 =>
    (lintegral_eq_zero_iff (Kernel.measurable_coe κA (measurableSet_singleton a))).mp (ha0 ▸ hmarg_enn a)
  have hmut_lt : mutInfo ρXA < ⊤ := lt_of_le_of_lt (mutInfo_le_finEnt ρXA) ENNReal.ofReal_lt_top
  obtain ⟨hac, hint_llr⟩ := klDiv_ne_top_iff.mp hmut_lt.ne
  have hm_prod_fin : ∀ (f : α × γ → ℝ≥0∞),
      (∀ a : γ, Measurable fun x => f (x, a)) → Measurable f := fun f hf s hs => by
    have hpre : f ⁻¹' s = ⋃ a : γ, ((fun x => f (x, a)) ⁻¹' s) ×ˢ {a} := by
      ext ⟨x, a⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun a => (hf a hs).prod (measurableSet_singleton a)
  have hrn_ae_ρ : ρXA.rnDeriv (ρXA.fst.prod ρXA.snd) =ᵐ[ρXA]
      fun p : α × γ => κA p.1 {p.2} / ρXA.snd {p.2} :=
    hac.ae_eq (rnDeriv_compProd_fin ρXA κA hdisint_XA ρXA.snd rfl hac)
  have hllr_ae : llr ρXA (ρXA.fst.prod ρXA.snd) =ᵐ[ρXA]
      fun p => Real.log (κA p.1 {p.2}).toReal - Real.log (ρXA.snd {p.2}).toReal := by
    have hzero_all : ∀ᵐ p ∂ρXA, κA p.1 {p.2} ≠ 0 ∧ ρXA.snd {p.2} ≠ 0 := by
      have hbad_m : MeasurableSet { p : α × γ | κA p.1 {p.2} = 0 ∨ ρXA.snd {p.2} = 0 } := by
        have hm1 : Measurable fun p : α × γ => κA p.1 {p.2} :=
          hm_prod_fin (fun p : α × γ => κA p.1 {p.2}) fun a => Kernel.measurable_coe κA (measurableSet_singleton a)
        have hm2 : Measurable fun p : α × γ => ρXA.snd {p.2} :=
          (measurable_of_countable fun a : γ => ρXA.snd {a}).comp measurable_snd
        exact (hm1 (measurableSet_singleton 0)).union (hm2 (measurableSet_singleton 0))
      have hbad : ρXA { p : α × γ | κA p.1 {p.2} = 0 ∨ ρXA.snd {p.2} = 0 } = 0 := by
        refine (congrArg (fun ν => ν { p : α × γ | κA p.1 {p.2} = 0 ∨ ρXA.snd {p.2} = 0 }) hdisint_XA.symm).trans ?_
        rw [Measure.compProd_apply hbad_m]
        have h0 : ∀ᵐ x ∂ρXA.fst, κA x (Prod.mk x ⁻¹' { p : α × γ | κA p.1 {p.2} = 0 ∨ ρXA.snd {p.2} = 0 }) = 0 := by
          have hall : ∀ᵐ x ∂ρXA.fst, ∀ a : γ, ρXA.snd {a} = 0 → κA x {a} = 0 :=
            ae_all_iff.mpr fun a => by
              by_cases ha0 : ρXA.snd {a} = 0
              · filter_upwards [hzero_ae a ha0] with x hx _; exact hx
              · exact ae_of_all _ fun _ h => (ha0 h).elim
          filter_upwards [hall] with x hx
          have hsum : κA x { a : γ | κA x {a} = 0 ∨ ρXA.snd {a} = 0 } =
              ∑ a ∈ Finset.univ.filter (fun a => κA x {a} = 0 ∨ ρXA.snd {a} = 0), κA x {a} := by
            rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
              (fun a _ => measurableSet_singleton a)]
            congr 1; ext a; simp
          change κA x { a : γ | κA x {a} = 0 ∨ ρXA.snd {a} = 0 } = 0
          rw [hsum]; refine Finset.sum_eq_zero fun a ha => ?_
          rcases (Finset.mem_filter.mp ha).2 with h1 | h2
          · exact h1
          · exact hx a h2
        exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad_m)).mpr h0
      rw [ae_iff]; convert hbad using 2; ext p; by_cases h1 : κA p.1 {p.2} = 0 <;> simp [h1]
    filter_upwards [hrn_ae_ρ, hzero_all] with p hp ⟨hκne, hρne⟩
    rw [llr, hp]
    rw [ENNReal.toReal_div,
      Real.log_div (ENNReal.toReal_pos hκne (measure_ne_top _ _)).ne'
        (ENNReal.toReal_pos hρne (measure_ne_top _ _)).ne']
  have hm_κa : ∀ a : γ, Measurable fun x => (κA x {a}).toReal := fun a =>
    ENNReal.measurable_toReal.comp (Kernel.measurable_coe κA (measurableSet_singleton a))
  have hint_κa : ∀ a : γ, Integrable (fun x => (κA x {a}).toReal) ρXA.fst := fun a =>
    Integrable.of_bound (hm_κa a).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := κA x) (s := {a})))
  have hint_marg : ∀ a : γ, ∫ x, (κA x {a}).toReal ∂ρXA.fst = (ρXA.snd {a}).toReal := fun a => by
    rw [integral_toReal (Kernel.measurable_coe κA (measurableSet_singleton a)).aemeasurable
      (ae_of_all _ fun x => measure_lt_top (κA x) {a}), hmarg_enn a]
  have hint_finEnt : Integrable (fun x => finEnt (κA x)) ρXA.fst := by
    have hm_ent : Measurable fun x => finEnt (κA x) :=
      Finset.measurable_sum _ fun a _ => (hm_κa a).neg.mul (Real.measurable_log.comp (hm_κa a))
    refine Integrable.of_bound hm_ent.aestronglyMeasurable (Real.log (Fintype.card γ : ℝ) + 1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (finEnt_nonneg (κA x))]
    linarith only [finEnt_le_log_card (κA x)]
  have hmut_eq_int : (mutInfo ρXA).toReal = -(∫ x, finEnt (κA x) ∂ρXA.fst) + finEnt ρXA.snd := by
    unfold mutInfo
    rw [toReal_klDiv hac hint_llr]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
    rw [integral_congr_ae hllr_ae]
    have hint_f : Integrable (fun p : α × γ => Real.log (κA p.1 {p.2}).toReal - Real.log (ρXA.snd {p.2}).toReal) (ρXA.fst ⊗ₘ κA) := by
      rw [hdisint_XA]; exact hint_llr.congr hllr_ae
    have hI : ∫ p : α × γ, (Real.log (κA p.1 {p.2}).toReal - Real.log (ρXA.snd {p.2}).toReal) ∂ρXA =
        ∫ x : α, ∫ a : γ, (Real.log (κA x {a}).toReal - Real.log (ρXA.snd {a}).toReal) ∂(κA x) ∂ρXA.fst := by
      refine (congrArg (fun ν => ∫ p : α × γ, (Real.log (κA p.1 {p.2}).toReal - Real.log (ρXA.snd {p.2}).toReal) ∂ν) hdisint_XA.symm).trans ?_
      exact Measure.integral_compProd hint_f
    rw [hI]
    have hinner : ∀ x : α, ∫ a : γ, (Real.log (κA x {a}).toReal - Real.log (ρXA.snd {a}).toReal) ∂(κA x) =
        -finEnt (κA x) - ∑ a : γ, (κA x {a}).toReal * Real.log (ρXA.snd {a}).toReal := fun x => by
      have hdecomp : κA x = ∑ a : γ, (κA x {a}) • Measure.dirac a := by
        ext t ht
        simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ ht]
        have hsum : κA x t = ∑ a ∈ Finset.univ.filter (· ∈ t), κA x {a} := by
          rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
            (fun a _ => measurableSet_singleton a)]
          congr 1; ext y; simp
        rw [hsum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ t <;> simp [Set.indicator, ha]
      refine (congrArg (fun ν => ∫ b : γ, (Real.log (κA x {b}).toReal - Real.log (ρXA.snd {b}).toReal) ∂ν) hdecomp).trans ?_
      rw [integral_finsetSum_measure (fun a _ => Integrable.smul_measure (integrable_dirac (by simp)) (measure_ne_top _ _))]
      have hterm : ∀ a : γ, ∫ b, (Real.log (κA x {b}).toReal - Real.log (ρXA.snd {b}).toReal) ∂(κA x {a} • Measure.dirac a) =
          -(-(κA x {a}).toReal * Real.log (κA x {a}).toReal) - (κA x {a}).toReal * Real.log (ρXA.snd {a}).toReal := fun a => by
        rw [integral_smul_measure, integral_dirac, smul_eq_mul]; ring
      rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rfl
    simp_rw [hinner]
    rw [integral_sub (f := fun x => -finEnt (κA x)) hint_finEnt.neg
      (integrable_finsetSum _ fun a _ => (hint_κa a).mul_const _),
      integral_neg, integral_finsetSum _ fun a _ => (hint_κa a).mul_const _]
    have hsum2 : ∑ a : γ, ∫ x, (κA x {a}).toReal * Real.log (ρXA.snd {a}).toReal ∂ρXA.fst = -finEnt ρXA.snd := by
      unfold finEnt
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_mul_const, hint_marg a]; ring
    rw [hsum2]; ring
  exact ⟨by unfold condFinEnt; linarith only [hmut_eq_int], hint_finEnt⟩

/-- If `X : Ω → α` has fiber covers of `A : Ω → γ` (`Fintype γ`) of cardinality `≤ N` on a
full-measure set `S ⊆ Ω`, then `H(A | X) ≤ log N`. -/
lemma condFinEnt_le_log_card_of_fiber {Ω α γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace α] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (hdiag : MeasurableSet (Set.diagonal α))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {A : Ω → γ} (hX : Measurable X) (hA : Measurable A)
    {S : Set Ω} (hSm : MeasurableSet S) (hSfull : μ S = 1)
    {N : ℕ}
    (hfiber : ∀ ω ∈ S, ∃ F : Finset γ, F.card ≤ N ∧ ∀ ω' ∈ S, X ω' = X ω → A ω' ∈ F) :
    condFinEnt (μ.map (fun ω => (X ω, A ω))) ≤ Real.log (N : ℝ) := by
  classical
  have : Nonempty γ := ⟨A (Classical.arbitrary Ω)⟩
  have hmXω : Measurable fun ω => (X ω, ω) := hX.prodMk measurable_id
  have hmXA : Measurable fun ω => (X ω, A ω) := hX.prodMk hA
  let ρΩ : Measure (α × Ω) := μ.map (fun ω => (X ω, ω))
  let ρXA : Measure (α × γ) := μ.map (fun ω => (X ω, A ω))
  have : IsProbabilityMeasure ρΩ := ⟨by rw [Measure.map_apply hmXω MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure ρXA := ⟨by rw [Measure.map_apply hmXA MeasurableSet.univ]; exact measure_univ⟩
  let κ : Kernel α Ω := ρΩ.condKernel
  let κA : Kernel α γ := κ.map A
  have : IsMarkovKernel κ := inferInstance
  have : IsMarkovKernel κA := Kernel.IsMarkovKernel.map κ hA
  have hfst_eq : ρΩ.fst = ρXA.fst := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst hmXω, Measure.map_map measurable_fst hmXA]; rfl
  have hdisint_XA : ρXA.fst ⊗ₘ κA = ρXA := by
    rw [← hfst_eq]
    have hmap_comp : (ρΩ.fst ⊗ₘ κ).map (Prod.map id A) = ρΩ.fst ⊗ₘ κA := by
      ext s hs
      rw [Measure.map_apply (measurable_id.prodMap hA) hs, Measure.compProd_apply (measurable_id.prodMap hA hs),
        Measure.compProd_apply hs]
      refine lintegral_congr fun x => ?_
      rw [Kernel.map_apply' _ hA _ (measurable_prodMk_left hs)]
      congr 1
    rw [← hmap_comp, Measure.disintegrate ρΩ κ, Measure.map_map (measurable_id.prodMap hA) hmXω]; rfl
  let G : Set (α × Ω) := { p | X p.2 = p.1 ∧ p.2 ∈ S }
  have hGm : MeasurableSet G :=
    ((hX.comp measurable_snd).prodMk measurable_fst hdiag).inter (measurable_snd hSm)
  have hGc0 : ρΩ Gᶜ = 0 := by
    rw [Measure.map_apply hmXω hGm.compl]
    have hsub : (fun ω => (X ω, ω)) ⁻¹' Gᶜ = Sᶜ := by ext ω; simp [G]
    rw [hsub, measure_compl hSm (measure_ne_top μ S), measure_univ, hSfull, tsub_self]
  have hκ_ae : ∀ᵐ x ∂ρXA.fst, κ x { ω | X ω = x ∧ ω ∈ S } = 1 := by
    rw [← hfst_eq]
    have h0 : ∫⁻ x, κ x (Prod.mk x ⁻¹' Gᶜ) ∂ρΩ.fst = 0 := by
      rw [← Measure.compProd_apply hGm.compl, Measure.disintegrate ρΩ κ, hGc0]
    have hm_f : Measurable fun x => κ x (Prod.mk x ⁻¹' Gᶜ) :=
      Kernel.measurable_kernel_prodMk_left hGm.compl
    have hae0 := (lintegral_eq_zero_iff hm_f).mp h0
    filter_upwards [hae0] with x hx
    have hsec_m : MeasurableSet { ω | X ω = x ∧ ω ∈ S } := measurable_prodMk_left hGm
    have hcomp_eq : κ x { ω | X ω = x ∧ ω ∈ S }ᶜ = 0 := hx
    have hadd := measure_add_measure_compl (μ := κ x) hsec_m
    rw [hcomp_eq, add_zero, measure_univ] at hadd
    exact hadd
  have hκA_ent_ae : ∀ᵐ x ∂ρXA.fst, finEnt (κA x) ≤ Real.log (N : ℝ) := by
    filter_upwards [hκ_ae] with x hx
    have hne : ({ ω | X ω = x ∧ ω ∈ S }).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hem, measure_empty] at hx; exact zero_ne_one hx
    obtain ⟨ω₀, hX0, hS0⟩ := hne
    obtain ⟨F, hFcard, hFcov⟩ := hfiber ω₀ hS0
    have hFne : 1 ≤ F.card := Finset.card_pos.mpr ⟨A ω₀, hFcov ω₀ hS0 rfl⟩
    have hsupp : ∀ a : γ, a ∉ F → κA x {a} = 0 := fun a ha => by
      rw [Kernel.map_apply' κ hA x (measurableSet_singleton a)]
      have hsub : A ⁻¹' {a} ⊆ { ω | X ω = x ∧ ω ∈ S }ᶜ := fun ω hω ⟨hXω, hSω⟩ =>
        ha (hω ▸ hFcov ω hSω (hXω.trans hX0.symm))
      have hsec_m : MeasurableSet { ω | X ω = x ∧ ω ∈ S } := measurable_prodMk_left hGm
      have hcomp0 : κ x { ω | X ω = x ∧ ω ∈ S }ᶜ = 0 := by
        have hadd := measure_add_measure_compl (μ := κ x) hsec_m
        rw [hx, measure_univ] at hadd
        exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by rwa [add_zero])
      exact measure_mono_null hsub hcomp0
    exact (finEnt_le_log_card_of_support (κA x) hFne hsupp).trans
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hFcard))
  obtain ⟨hcond_eq_int, hint_finEnt⟩ := condFinEnt_eq_integral_disint ρXA κA hdisint_XA
  rw [hcond_eq_int]
  calc ∫ x, finEnt (κA x) ∂ρXA.fst
      ≤ ∫ _x, Real.log (N : ℝ) ∂ρXA.fst := integral_mono_ae hint_finEnt (integrable_const _) hκA_ent_ae
    _ = Real.log (N : ℝ) := by simp

end

end SmallParameterStandardMap.TwoPeak.R18
