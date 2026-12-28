module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c1_KLReplication
public import SmallParameterStandardMap.TwoPeak.R18.Step8c2a2_BLAndSymm

@[expose] public section

/-!
# `R18` Step 8c2b1a: Full-Entry Array Completion Kernel (`R13` L65)

1. `measurableSet_eq_standardBorel`: diagonal measurability in Standard Borel spaces.
2. `kernelFinProd`: finite product of Markov kernels (`Fin k → Kernel Ω β`) with coordinate
   marginals, rectangle measure formula, and permutation equivariance.
3. `fullEntryKernel` & `fullEntryArray`: attaches conditionally independent full entries `E_{ij}`
   given `(R_i, C_j)` to an `m × m` label coupling `μ_arr`, preserving exact triple marginals,
   a.e. constant row/column labels, full-set membership, separate exchangeability, and direct
   application of `pairCouplingCost_replication_ineq`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### 1. Standard Borel diagonal measurability & finite product of Markov kernels -/

lemma measurableSet_eq_standardBorel {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α] {f g : Ω → α} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet { ω | f ω = g ω } := by
  let _ := upgradeStandardBorel α
  have hdiag : MeasurableSet (Set.diagonal α) := isClosed_diagonal.measurableSet
  exact (hf.prodMk hg) hdiag

/-- Finite independent product of a `Fin k`-indexed family of kernels `κ i : Kernel Ω β`. -/
def kernelFinProd {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] :
    ∀ {k : ℕ}, (Fin k → Kernel Ω β) → Kernel Ω (Fin k → β)
  | 0, _ => Kernel.const Ω (Measure.dirac Fin.elim0)
  | k + 1, κ => ((κ 0) ×ₖ kernelFinProd (fun j => κ j.succ)).map (finConsEquiv β k)

instance isMarkovKernel_kernelFinProd {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] :
    ∀ {k : ℕ} (κ : Fin k → Kernel Ω β) [∀ i, IsMarkovKernel (κ i)],
      IsMarkovKernel (kernelFinProd κ)
  | 0, _, _ => by unfold kernelFinProd; infer_instance
  | k + 1, κ, hκ => by
      have _h0 : IsMarkovKernel (κ 0) := hκ 0
      have _ih : IsMarkovKernel (kernelFinProd (fun j => κ j.succ)) :=
        isMarkovKernel_kernelFinProd (fun j => κ j.succ)
      unfold kernelFinProd
      exact Kernel.IsMarkovKernel.map _ (finConsEquiv β k).measurable

lemma kernelFinProd_univ_pi {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] :
    ∀ {k : ℕ} (κ : Fin k → Kernel Ω β) [∀ i, IsMarkovKernel (κ i)]
      (ω : Ω) (S : Fin k → Set β), (∀ i, MeasurableSet (S i)) →
      kernelFinProd κ ω (Set.univ.pi S) = ∏ i : Fin k, κ i ω (S i)
  | 0, _, _, ω, S, _ => by
      simp only [kernelFinProd, Kernel.const_apply, Finset.univ_eq_empty, Finset.prod_empty]
      have : Set.univ.pi S = univ := by ext f; simp
      rw [this, measure_univ]
  | k + 1, κ, hκ, ω, S, hS => by
      have _h0 : IsMarkovKernel (κ 0) := hκ 0
      have _ih : IsMarkovKernel (kernelFinProd (fun j => κ j.succ)) :=
        isMarkovKernel_kernelFinProd (fun j => κ j.succ)
      rw [kernelFinProd, Kernel.map_apply' _ (finConsEquiv β k).measurable _ (MeasurableSet.univ_pi hS)]
      have hpre : finConsEquiv β k ⁻¹' Set.univ.pi S = S 0 ×ˢ Set.univ.pi (fun j : Fin k => S j.succ) := by
        ext ⟨a, f⟩
        simp only [mem_preimage, mem_univ_pi, mem_prod, finConsEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        exact ⟨fun h => ⟨h 0, fun j => h j.succ⟩, fun ⟨h0, h1⟩ i => Fin.cases h0 h1 i⟩
      rw [hpre, Kernel.prod_apply_prod, kernelFinProd_univ_pi (fun j => κ j.succ) ω _ (fun j => hS j.succ),
        Fin.prod_univ_succ]

lemma map_eval_kernelFinProd {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] :
    ∀ {k : ℕ} (κ : Fin k → Kernel Ω β) [∀ i, IsMarkovKernel (κ i)] (i : Fin k) (ω : Ω),
      (kernelFinProd κ ω).map (fun f => f i) = κ i ω
  | 0, _, _, i, _ => Fin.elim0 i
  | k + 1, κ, hκ, i, ω => by
      have _h0 : IsMarkovKernel (κ 0) := hκ 0
      have _ih : IsMarkovKernel (kernelFinProd (fun j => κ j.succ)) :=
        isMarkovKernel_kernelFinProd (fun j => κ j.succ)
      rw [kernelFinProd, Kernel.map_apply _ (finConsEquiv β k).measurable,
        Measure.map_map (measurable_pi_apply i) (finConsEquiv β k).measurable, Kernel.prod_apply]
      refine Fin.cases ?_ ?_ i
      · have heq : ((fun f : Fin (k + 1) → β => f 0) ∘ finConsEquiv β k) = Prod.fst := by ext ⟨a, f⟩; rfl
        rw [heq]; exact Measure.fst_prod
      · intro j
        have heq : ((fun f : Fin (k + 1) → β => f j.succ) ∘ finConsEquiv β k) =
            (fun f : Fin k → β => f j) ∘ Prod.snd := by ext ⟨a, f⟩; rfl
        rw [heq, ← Measure.map_map (measurable_pi_apply j) measurable_snd]
        change (((κ 0) ω).prod ((kernelFinProd fun t => κ t.succ) ω)).snd.map (fun f => f j) = _
        rw [Measure.snd_prod]
        exact map_eval_kernelFinProd (fun t => κ t.succ) j ω

lemma map_eval_compProd_kernelFinProd {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (κ : Fin k → Kernel Ω β) [∀ i, IsMarkovKernel (κ i)] (i : Fin k) :
    (μ ⊗ₘ kernelFinProd κ).map (fun p => (p.1, p.2 i)) = μ ⊗ₘ κ i := by
  have hm : Measurable fun p : Ω × (Fin k → β) => (p.1, p.2 i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun ω => ?_
  have h1 : (Prod.mk ω ⁻¹' ((fun p : Ω × (Fin k → β) => (p.1, p.2 i)) ⁻¹' s)) =
      (fun f : Fin k → β => f i) ⁻¹' (Prod.mk ω ⁻¹' s) := rfl
  rw [h1, ← Measure.map_apply (measurable_pi_apply i) (measurable_prodMk_left hs),
    map_eval_kernelFinProd κ i ω]

lemma kernelFinProd_map_perm {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {k : ℕ} (κ : Fin k → Kernel Ω β) [∀ i, IsMarkovKernel (κ i)]
    (σ : Equiv.Perm (Fin k)) (ω : Ω) :
    (kernelFinProd κ ω).map (fun f => f ∘ σ) = kernelFinProd (fun i => κ (σ i)) ω := by
  have hmσ : Measurable fun f : Fin k → β => f ∘ σ :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
  have _hP : IsProbabilityMeasure ((kernelFinProd κ ω).map (fun f => f ∘ σ)) :=
    ⟨by rw [Measure.map_apply hmσ MeasurableSet.univ]; exact measure_univ⟩
  refine Measure.ext_of_generateFrom_of_iUnion
    (C := { s | ∃ S : Fin k → Set β, (∀ i, MeasurableSet (S i)) ∧ s = Set.univ.pi S })
    (B := fun _ : ℕ => univ) ?_ ?_ (Set.iUnion_const univ)
    (fun _ => ⟨fun _ => univ, fun _ => MeasurableSet.univ, by ext f; simp⟩)
    (fun _ => measure_ne_top _ _) ?_
  · rw [← generateFrom_pi]; congr 1; ext s; simp [Set.mem_image, eq_comm]
  · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ _
    exact ⟨fun i => S i ∩ T i, fun i => (hS i).inter (hT i), by ext f; simp [forall_and]⟩
  · rintro _ ⟨S, hS, rfl⟩
    rw [Measure.map_apply hmσ (MeasurableSet.univ_pi hS),
      kernelFinProd_univ_pi (fun i => κ (σ i)) ω S hS]
    have hpre : (fun f : Fin k → β => f ∘ σ) ⁻¹' Set.univ.pi S = Set.univ.pi (fun j => S (σ.symm j)) := by
      ext f; simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
      exact ⟨fun h j => by simpa using h (σ.symm j), fun h i => by simpa using h (σ i)⟩
    rw [hpre, kernelFinProd_univ_pi κ ω _ (fun j => hS (σ.symm j))]
    exact Fintype.prod_equiv σ.symm (fun j => κ j ω (S (σ.symm j))) (fun i => κ (σ i) ω (S i))
      (fun j => by simp)

/-! ### 2. Full-entry conditional completion of an `m × m` label coupling (`R13` L65) -/

/-- Conditional kernel completing a label pair `(R_vec, C_vec)` to an `m × m` matrix of
conditionally independent entries `E_{ij} ~ L(E | R = R_i, C = C_j)`. -/
def fullEntryKernel {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace E] [Nonempty E]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {R_of : E → R} {C_of : E → C} (hR : Measurable R_of) (hC : Measurable C_of) (m : ℕ) :
    Kernel ((Fin m → R) × (Fin m → C)) (Fin m → Fin m → E) :=
  let ρRCE : Measure ((R × C) × E) := μE.map (fun e => ((R_of e, C_of e), e))
  have hm_rce : Measurable fun e : E => ((R_of e, C_of e), e) := (hR.prodMk hC).prodMk measurable_id
  haveI : IsProbabilityMeasure ρRCE :=
    ⟨by rw [Measure.map_apply hm_rce MeasurableSet.univ]; exact measure_univ⟩
  let κE : Kernel (R × C) E := ρRCE.condKernel
  kernelFinProd fun i : Fin m =>
    kernelFinProd fun j : Fin m =>
      κE.comap (fun rc : (Fin m → R) × (Fin m → C) => (rc.1 i, rc.2 j)) (by fun_prop)

instance isMarkovKernel_fullEntryKernel {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R]
    [MeasurableSpace C] [StandardBorelSpace E] [Nonempty E]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {R_of : E → R} {C_of : E → C} (hR : Measurable R_of) (hC : Measurable C_of) (m : ℕ) :
    IsMarkovKernel (fullEntryKernel μE hR hC m) := by
  unfold fullEntryKernel
  have hm_rce : Measurable fun e : E => ((R_of e, C_of e), e) := (hR.prodMk hC).prodMk measurable_id
  have _h1 : IsProbabilityMeasure (μE.map (fun e => ((R_of e, C_of e), e))) :=
    ⟨by rw [Measure.map_apply hm_rce MeasurableSet.univ]; exact measure_univ⟩
  infer_instance

/-- Joint law of `((R_vec, C_vec), (E_{ij}))` obtained by completing `μ_arr` via `fullEntryKernel`. -/
def fullEntryArray {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace E] [Nonempty E]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {R_of : E → R} {C_of : E → C} (hR : Measurable R_of) (hC : Measurable C_of) {m : ℕ}
    (μ_arr : Measure ((Fin m → R) × (Fin m → C))) :
    Measure (((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → E)) :=
  μ_arr ⊗ₘ fullEntryKernel μE hR hC m

instance isProbabilityMeasure_fullEntryArray {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R]
    [MeasurableSpace C] [StandardBorelSpace E] [Nonempty E]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {R_of : E → R} {C_of : E → C} (hR : Measurable R_of) (hC : Measurable C_of) {m : ℕ}
    (μ_arr : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure μ_arr] :
    IsProbabilityMeasure (fullEntryArray μE hR hC μ_arr) := by
  unfold fullEntryArray; infer_instance

lemma fullEntryArray_triple_marginal {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R]
    [MeasurableSpace C] [StandardBorelSpace E] [Nonempty E]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {R_of : E → R} {C_of : E → C} (hR : Measurable R_of) (hC : Measurable C_of) {m : ℕ}
    (μ_arr : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure μ_arr]
    (hmarg : ∀ i j : Fin m, μ_arr.map (fun rc => (rc.1 i, rc.2 j)) = μE.map (fun e => (R_of e, C_of e)))
    (i j : Fin m) :
    (fullEntryArray μE hR hC μ_arr).map (fun x => ((x.1.1 i, x.1.2 j), x.2 i j)) =
      μE.map (fun e => ((R_of e, C_of e), e)) := by
  have hm_rce : Measurable fun e : E => ((R_of e, C_of e), e) := (hR.prodMk hC).prodMk measurable_id
  set ρRCE : Measure ((R × C) × E) := μE.map (fun e => ((R_of e, C_of e), e))
  have _hP : IsProbabilityMeasure ρRCE :=
    ⟨by rw [Measure.map_apply hm_rce MeasurableSet.univ]; exact measure_univ⟩
  let κE : Kernel (R × C) E := ρRCE.condKernel
  have hm_ij : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.1 i, rc.2 j) := by fun_prop
  have hm_row : Measurable fun x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → E) => (x.1, x.2 i) := by fun_prop
  have hm_col : Measurable fun x : ((Fin m → R) × (Fin m → C)) × (Fin m → E) => (x.1, x.2 j) := by fun_prop
  have hm_proj : Measurable fun x : ((Fin m → R) × (Fin m → C)) × E => ((x.1.1 i, x.1.2 j), x.2) := by fun_prop
  have h1 : (fullEntryArray μE hR hC μ_arr).map (fun x => ((x.1.1 i, x.1.2 j), x.2 i j)) =
      (((fullEntryArray μE hR hC μ_arr).map (fun x => (x.1, x.2 i))).map (fun x => (x.1, x.2 j))).map
        (fun x => ((x.1.1 i, x.1.2 j), x.2)) := by
    rw [Measure.map_map hm_col hm_row, Measure.map_map hm_proj (hm_col.comp hm_row)]; rfl
  rw [h1]
  have hstep1 : (fullEntryArray μE hR hC μ_arr).map (fun x => (x.1, x.2 i)) =
      μ_arr ⊗ₘ kernelFinProd (fun j' : Fin m => κE.comap (fun rc => (rc.1 i, rc.2 j')) (by fun_prop)) :=
    map_eval_compProd_kernelFinProd μ_arr _ i
  rw [hstep1, map_eval_compProd_kernelFinProd μ_arr _ j]
  have hstep2 : (μ_arr ⊗ₘ (κE.comap (fun rc => (rc.1 i, rc.2 j)) hm_ij)).map
      (fun x => ((x.1.1 i, x.1.2 j), x.2)) = (μ_arr.map (fun rc => (rc.1 i, rc.2 j))) ⊗ₘ κE := by
    ext s hs
    rw [Measure.map_apply hm_proj hs, Measure.compProd_apply (hm_proj hs),
      Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hm_ij]
    refine lintegral_congr fun rc => ?_
    rw [Kernel.comap_apply]; rfl
  rw [hstep2, hmarg i j]
  have hfst : ρRCE.fst = μE.map (fun e => (R_of e, C_of e)) := by
    rw [Measure.fst]; dsimp only [ρRCE]
    rw [Measure.map_map measurable_fst hm_rce]; rfl
  rw [← hfst]
  exact Measure.disintegrate ρRCE κE

lemma fullEntryArray_entry_marginal {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R]
    [MeasurableSpace C] [StandardBorelSpace E] [Nonempty E]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {R_of : E → R} {C_of : E → C} (hR : Measurable R_of) (hC : Measurable C_of) {m : ℕ}
    (μ_arr : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure μ_arr]
    (hmarg : ∀ i j : Fin m, μ_arr.map (fun rc => (rc.1 i, rc.2 j)) = μE.map (fun e => (R_of e, C_of e)))
    (i j : Fin m) :
    (fullEntryArray μE hR hC μ_arr).map (fun x => x.2 i j) = μE := by
  have hm_rce : Measurable fun e : E => ((R_of e, C_of e), e) := (hR.prodMk hC).prodMk measurable_id
  have h := fullEntryArray_triple_marginal μE hR hC μ_arr hmarg i j
  have h2 := congrArg (Measure.map Prod.snd) h
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_map measurable_snd hm_rce] at h2
  have hL : (Prod.snd ∘ fun x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → E) =>
      ((x.1.1 i, x.1.2 j), x.2 i j)) = fun x => x.2 i j := rfl
  have hR' : (Prod.snd ∘ fun e : E => ((R_of e, C_of e), e)) = id := rfl
  rw [hL, hR', Measure.map_id] at h2
  exact h2

lemma fullEntryArray_ae_labels {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R]
    [MeasurableSpace C] [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [StandardBorelSpace C]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {R_of : E → R} {C_of : E → C} (hR : Measurable R_of) (hC : Measurable C_of) {m : ℕ}
    (μ_arr : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure μ_arr]
    (hmarg : ∀ i j : Fin m, μ_arr.map (fun rc => (rc.1 i, rc.2 j)) = μE.map (fun e => (R_of e, C_of e))) :
    ∀ᵐ x ∂(fullEntryArray μE hR hC μ_arr),
      ∀ i j : Fin m, R_of (x.2 i j) = x.1.1 i ∧ C_of (x.2 i j) = x.1.2 j := by
  have hm_rce : Measurable fun e : E => ((R_of e, C_of e), e) := (hR.prodMk hC).prodMk measurable_id
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  have hm_eq : MeasurableSet { p : (R × C) × E | (R_of p.2, C_of p.2) = p.1 } :=
    measurableSet_eq_standardBorel ((hR.comp measurable_snd).prodMk (hC.comp measurable_snd)) measurable_fst
  have h0 : μE.map (fun e => ((R_of e, C_of e), e)) { p : (R × C) × E | (R_of p.2, C_of p.2) = p.1 }ᶜ = 0 := by
    rw [Measure.map_apply hm_rce hm_eq.compl]
    have hemp : (fun e => ((R_of e, C_of e), e)) ⁻¹' { p : (R × C) × E | (R_of p.2, C_of p.2) = p.1 }ᶜ = ∅ := by
      ext e; simp
    rw [hemp, measure_empty]
  have hae : ∀ᵐ p ∂(μE.map (fun e => ((R_of e, C_of e), e))), (R_of p.2, C_of p.2) = p.1 :=
    mem_ae_iff.mpr h0
  rw [← fullEntryArray_triple_marginal μE hR hC μ_arr hmarg i j] at hae
  have h1 := ae_of_ae_map (by fun_prop : Measurable fun x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → E) =>
    ((x.1.1 i, x.1.2 j), x.2 i j)).aemeasurable hae
  exact h1.mono fun x hx => Prod.mk.inj hx

lemma fullEntryArray_ae_mem {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R]
    [MeasurableSpace C] [StandardBorelSpace E] [Nonempty E]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {R_of : E → R} {C_of : E → C} (hR : Measurable R_of) (hC : Measurable C_of) {m : ℕ}
    (μ_arr : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure μ_arr]
    (hmarg : ∀ i j : Fin m, μ_arr.map (fun rc => (rc.1 i, rc.2 j)) = μE.map (fun e => (R_of e, C_of e)))
    {S : Set E} (hS : ∀ᵐ e ∂μE, e ∈ S) :
    ∀ᵐ x ∂(fullEntryArray μE hR hC μ_arr), ∀ i j : Fin m, x.2 i j ∈ S := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  rw [← fullEntryArray_entry_marginal μE hR hC μ_arr hmarg i j] at hS
  exact ae_of_ae_map (by fun_prop : Measurable fun x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → E) =>
    x.2 i j).aemeasurable hS

lemma fullEntryArray_sepExch {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R]
    [MeasurableSpace C] [StandardBorelSpace E] [Nonempty E]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {R_of : E → R} {C_of : E → C} (hR : Measurable R_of) (hC : Measurable C_of) {m : ℕ}
    (μ_arr : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure μ_arr]
    (hexch : ∀ στ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), μ_arr.map (permPair στ) = μ_arr)
    (στ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :
    ((fullEntryArray μE hR hC μ_arr).map Prod.snd).map (fun M i j => M (στ.1 i) (στ.2 j)) =
      (fullEntryArray μE hR hC μ_arr).map Prod.snd := by
  have hm_rce : Measurable fun e : E => ((R_of e, C_of e), e) := (hR.prodMk hC).prodMk measurable_id
  set ρRCE : Measure ((R × C) × E) := μE.map (fun e => ((R_of e, C_of e), e))
  have _hP : IsProbabilityMeasure ρRCE :=
    ⟨by rw [Measure.map_apply hm_rce MeasurableSet.univ]; exact measure_univ⟩
  let κE : Kernel (R × C) E := ρRCE.condKernel
  have hm_mat : Measurable fun M : Fin m → Fin m → E => fun i j => M (στ.1 i) (στ.2 j) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply (στ.2 j)).comp (measurable_pi_apply (στ.1 i))
  have hm_perm : Measurable (permPair (R := R) (C := C) στ) :=
    ((measurable_pi_iff.mpr fun i => measurable_pi_apply (στ.1 i)).comp measurable_fst).prodMk
      ((measurable_pi_iff.mpr fun j => measurable_pi_apply (στ.2 j)).comp measurable_snd)
  have hker_eq : ∀ rc : (Fin m → R) × (Fin m → C),
      (fullEntryKernel μE hR hC m rc).map (fun M i j => M (στ.1 i) (στ.2 j)) =
        fullEntryKernel μE hR hC m (permPair στ rc) := fun rc => by
    have hstep1 : (fullEntryKernel μE hR hC m rc).map (fun M : Fin m → Fin m → E => M ∘ στ.1) =
        kernelFinProd (fun i : Fin m => kernelFinProd fun j : Fin m =>
          κE.comap (fun p : (Fin m → R) × (Fin m → C) => (p.1 (στ.1 i), p.2 j)) (by fun_prop)) rc :=
      kernelFinProd_map_perm _ στ.1 rc
    have hcomp : (fun M : Fin m → Fin m → E => fun i j => M (στ.1 i) (στ.2 j)) =
        (fun M : Fin m → Fin m → E => fun i => M i ∘ στ.2) ∘ (fun M => M ∘ στ.1) := rfl
    have hm1 : Measurable fun M : Fin m → Fin m → E => M ∘ στ.1 :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (στ.1 i)
    have hm2 : Measurable fun M : Fin m → Fin m → E => fun i => M i ∘ στ.2 :=
      measurable_pi_iff.mpr fun i => (measurable_pi_iff.mpr fun j => measurable_pi_apply (στ.2 j)).comp
        (measurable_pi_apply i)
    rw [hcomp, ← Measure.map_map hm2 hm1, hstep1]
    set κ_row : Fin m → Kernel ((Fin m → R) × (Fin m → C)) (Fin m → E) := fun i =>
      kernelFinProd fun j : Fin m => κE.comap (fun p : (Fin m → R) × (Fin m → C) => (p.1 (στ.1 i), p.2 j)) (by fun_prop)
    have _hP1 : IsProbabilityMeasure ((kernelFinProd κ_row rc).map (fun M i => M i ∘ στ.2)) :=
      ⟨by rw [Measure.map_apply hm2 MeasurableSet.univ]; exact measure_univ⟩
    refine Measure.ext_of_generateFrom_of_iUnion
      (C := { s | ∃ S : Fin m → Set (Fin m → E), (∀ i, MeasurableSet (S i)) ∧ s = Set.univ.pi S })
      (B := fun _ : ℕ => univ) ?_ ?_ (Set.iUnion_const univ)
      (fun _ => ⟨fun _ => univ, fun _ => MeasurableSet.univ, by ext f; simp⟩)
      (fun _ => measure_ne_top _ _) ?_
    · rw [← generateFrom_pi]; congr 1; ext s; simp [Set.mem_image, eq_comm]
    · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ _
      exact ⟨fun i => S i ∩ T i, fun i => (hS i).inter (hT i), by ext f; simp [forall_and]⟩
    · rintro _ ⟨S, hS, rfl⟩
      rw [Measure.map_apply hm2 (MeasurableSet.univ_pi hS),
        fullEntryKernel, kernelFinProd_univ_pi _ (permPair στ rc) S hS]
      have hm_c : Measurable fun row : Fin m → E => row ∘ στ.2 :=
        measurable_pi_iff.mpr fun j => measurable_pi_apply (στ.2 j)
      have hpre : (fun M : Fin m → Fin m → E => fun i => M i ∘ στ.2) ⁻¹' Set.univ.pi S =
          Set.univ.pi (fun i => (fun row : Fin m → E => row ∘ στ.2) ⁻¹' S i) := by
        ext M; simp
      rw [hpre, kernelFinProd_univ_pi κ_row rc _ (fun i => hm_c (hS i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Measure.map_apply hm_c (hS i), kernelFinProd_map_perm _ στ.2 rc]
      congr 1
      refine Measure.ext_of_generateFrom_of_iUnion
        (C := { s | ∃ T : Fin m → Set E, (∀ j, MeasurableSet (T j)) ∧ s = Set.univ.pi T })
        (B := fun _ : ℕ => univ) ?_ ?_ (Set.iUnion_const univ)
        (fun _ => ⟨fun _ => univ, fun _ => MeasurableSet.univ, by ext f; simp⟩)
        (fun _ => measure_ne_top _ _) ?_
      · rw [← generateFrom_pi]; congr 1; ext s; simp [Set.mem_image, eq_comm]
      · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _
        exact ⟨fun j => A j ∩ B j, fun j => (hA j).inter (hB j), by ext f; simp [forall_and]⟩
      · rintro _ ⟨T, hT, rfl⟩
        rw [kernelFinProd_univ_pi _ rc T hT, kernelFinProd_univ_pi _ (permPair στ rc) T hT]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [Kernel.comap_apply, permPair, Function.comp_apply]; rfl
  ext s hs
  rw [Measure.map_apply hm_mat hs, Measure.map_apply measurable_snd (hm_mat hs),
    Measure.map_apply measurable_snd hs]
  have hcomp_eq : ∀ (T : Set (Fin m → Fin m → E)), MeasurableSet T →
      (fullEntryArray μE hR hC μ_arr) (Prod.snd ⁻¹' T) =
        ∫⁻ rc, fullEntryKernel μE hR hC m rc T ∂μ_arr := fun T hT => by
    rw [fullEntryArray, Measure.compProd_apply (measurable_snd hT)]
    refine lintegral_congr fun rc => rfl
  rw [hcomp_eq _ (hm_mat hs), hcomp_eq s hs]
  have hrew : ∀ rc, fullEntryKernel μE hR hC m rc ((fun M i j => M (στ.1 i) (στ.2 j)) ⁻¹' s) =
      fullEntryKernel μE hR hC m (permPair στ rc) s := fun rc => by
    rw [← Measure.map_apply hm_mat hs, hker_eq rc]
  simp_rw [hrew]
  rw [← lintegral_map (Kernel.measurable_coe (fullEntryKernel μE hR hC m) hs) hm_perm, hexch στ]

lemma fullEntryArray_replication_ineq {E R C γ : Type*} [MeasurableSpace E] [MeasurableSpace R]
    [MeasurableSpace C] [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {R_of : E → R} {C_of : E → C} (hR : Measurable R_of) (hC : Measurable C_of)
    {T_of : E → γ} (hT : Measurable T_of) {m : ℕ} (hm : 0 < m)
    (μ_arr : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure μ_arr]
    (hmarg : ∀ i j : Fin m, μ_arr.map (fun rc => (rc.1 i, rc.2 j)) = μE.map (fun e => (R_of e, C_of e))) :
    let ρ : Measure ((R × C) × γ) := μE.map (fun e => ((R_of e, C_of e), T_of e))
    let Λ_snd : Measure (Fin m → Fin m → γ) :=
      (fullEntryArray μE hR hC μ_arr).map (fun x i j => T_of (x.2 i j))
    ∑ a : γ, ρ.snd {a} * pairCouplingCost m (condAtom ρ a) +
      (m : ℝ≥0∞) * (mutInfo (μE.map (fun e => (R_of e, T_of e))) +
        mutInfo (μE.map (fun e => (C_of e, T_of e)))) ≤
      InformationTheory.klDiv μ_arr ((measPow (μE.map R_of) m).prod (measPow (μE.map C_of) m)) +
        ENNReal.ofReal (finEnt Λ_snd) := by
  intro ρ Λ_snd
  have hm_rce : Measurable fun e : E => ((R_of e, C_of e), e) := (hR.prodMk hC).prodMk measurable_id
  have hm_rct : Measurable fun e : E => ((R_of e, C_of e), T_of e) := (hR.prodMk hC).prodMk hT
  have _hρP : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hm_rct MeasurableSet.univ]; exact measure_univ⟩
  let Λ : Measure (((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → γ)) :=
    (fullEntryArray μE hR hC μ_arr).map (fun x => (x.1, fun i j => T_of (x.2 i j)))
  have hmΛ : Measurable fun x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → E) =>
      (x.1, fun i j => T_of (x.2 i j)) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      hT.comp ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)))
  have _hΛP : IsProbabilityMeasure Λ :=
    ⟨by rw [Measure.map_apply hmΛ MeasurableSet.univ]; exact measure_univ⟩
  have hΛ_marg : ∀ i j : Fin m, Λ.map (fun x => ((x.1.1 i, x.1.2 j), x.2 i j)) = ρ := fun i j => by
    have hm1 : Measurable fun x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → γ) =>
        ((x.1.1 i, x.1.2 j), x.2 i j) := by fun_prop
    have hm2 : Measurable fun p : (R × C) × E => (p.1, T_of p.2) :=
      measurable_fst.prodMk (hT.comp measurable_snd)
    have hcomp : ((fun x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → γ) =>
        ((x.1.1 i, x.1.2 j), x.2 i j)) ∘ (fun x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → E) =>
        (x.1, fun i j => T_of (x.2 i j)))) =
        (fun p : (R × C) × E => (p.1, T_of p.2)) ∘
          (fun x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → E) => ((x.1.1 i, x.1.2 j), x.2 i j)) := rfl
    rw [Measure.map_map hm1 hmΛ, hcomp, ← Measure.map_map hm2 (by fun_prop),
      fullEntryArray_triple_marginal μE hR hC μ_arr hmarg i j, Measure.map_map hm2 hm_rce]; rfl
  have hrep := pairCouplingCost_replication_ineq hm ρ Λ hΛ_marg
  have hΛ_fst : Λ.fst = μ_arr := by
    rw [Measure.fst, Measure.map_map measurable_fst hmΛ]
    change (μ_arr ⊗ₘ fullEntryKernel μE hR hC m).fst = μ_arr
    exact Measure.fst_compProd μ_arr (fullEntryKernel μE hR hC m)
  have hΛ_snd : Λ.snd = Λ_snd := by
    rw [Measure.snd, Measure.map_map measurable_snd hmΛ]; rfl
  have hρ_fst_fst : ρ.fst.fst = μE.map R_of := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst measurable_fst,
      Measure.map_map (measurable_fst.comp measurable_fst) hm_rct]; rfl
  have hρ_fst_snd : ρ.fst.snd = μE.map C_of := by
    rw [Measure.snd, Measure.fst, Measure.map_map measurable_snd measurable_fst,
      Measure.map_map (measurable_snd.comp measurable_fst) hm_rct]; rfl
  have hρR : ρ.map (fun x => (x.1.1, x.2)) = μE.map (fun e => (R_of e, T_of e)) := by
    rw [Measure.map_map (by fun_prop) hm_rct]; rfl
  have hρC : ρ.map (fun x => (x.1.2, x.2)) = μE.map (fun e => (C_of e, T_of e)) := by
    rw [Measure.map_map (by fun_prop) hm_rct]; rfl
  rwa [hΛ_fst, hΛ_snd, hρ_fst_fst, hρ_fst_snd, hρR, hρC] at hrep

end

end SmallParameterStandardMap.TwoPeak.R18
