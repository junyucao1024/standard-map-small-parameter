module

public import Mathlib.Analysis.PSeries
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

/-!
# `R27` / `R25` Stage 1: Countable Determining Cut π-Systems and `L²`/`L¹` Empirical Limits

Pure measure-theoretic and combinatorial infrastructure for `R25` (*Disintegration*, Proof L74–76),
using only targeted `Mathlib.*` imports (no `SmallParameterStandardMap.Defs`):
1. Countable rational-cut π-systems (`ratCutSet`, `markCutSet`, `piBoxSet`).
2. Permutation extension & collision bound (`extendInjToPerm`, `card_not_injective_div_le`).
3. Exchangeable `[0, 1]` empirical frequency convergence (`empAvg`, `empLim`).
-/

set_option autoImplicit false

namespace SmallParameterStandardMap.R27.Step1

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology ENNReal

/-! ## 1. Countable rational-cut π-systems on `ℝ`, `ℝ × α`, and `Fin K → β` -/

/-- Rational half-line or `univ` cut on `ℝ`, indexed by `Option ℚ`. -/
def ratCutSet : Option ℚ → Set ℝ
  | none => Set.univ
  | some q => Set.Iic (q : ℝ)

/-- Meet operation on `Option ℚ` corresponding to intersection of `ratCutSet`. -/
def optRatMin : Option ℚ → Option ℚ → Option ℚ
  | none, b => b
  | some a, none => some a
  | some a, some b => some (min a b)

lemma ratCutSet_none : ratCutSet none = Set.univ := rfl
lemma ratCutSet_some (q : ℚ) : ratCutSet (some q) = Set.Iic (q : ℝ) := rfl

lemma measurableSet_ratCutSet (o : Option ℚ) : MeasurableSet (ratCutSet o) := by
  cases o with | none => exact MeasurableSet.univ | some _ => exact measurableSet_Iic

lemma ratCutSet_inter (a b : Option ℚ) : ratCutSet a ∩ ratCutSet b = ratCutSet (optRatMin a b) := by
  cases a with
  | none => exact Set.univ_inter _
  | some x => cases b with
    | none => exact Set.inter_univ _
    | some y => dsimp [ratCutSet, optRatMin]; rw [Set.Iic_inter_Iic, Rat.cast_min]

lemma isPiSystem_range_ratCutSet : IsPiSystem (Set.range ratCutSet) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact ⟨optRatMin a b, (ratCutSet_inter a b).symm⟩

lemma isCountablySpanning_range_ratCutSet : IsCountablySpanning (Set.range ratCutSet) :=
  ⟨fun _ => Set.univ, fun _ => ⟨none, rfl⟩, Set.iUnion_const _⟩

lemma generateFrom_range_ratCutSet :
    MeasurableSpace.generateFrom (Set.range ratCutSet) = Real.measurableSpace := by
  refine le_antisymm (by apply MeasurableSpace.generateFrom_le; rintro _ ⟨o, rfl⟩; exact measurableSet_ratCutSet o) ?_
  rw [Real.measurableSpace, Real.borel_eq_generateFrom_Iic_rat]
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
  rcases hs with ⟨q, rfl⟩; exact MeasurableSpace.measurableSet_generateFrom ⟨some q, rfl⟩

/-- Countable determining cut sets on a marked space `ℝ × α` (`α` standard Borel). -/
noncomputable def markCutSet {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (p : Option ℚ × Option ℚ) : Set (ℝ × α) :=
  ratCutSet p.1 ×ˢ (MeasureTheory.embeddingReal α ⁻¹' ratCutSet p.2)

lemma markCutSet_none_none {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] :
    markCutSet (α := α) (none, none) = Set.univ := by simp [markCutSet, ratCutSet]

lemma markCutSet_pos_only {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] (q : ℚ) :
    markCutSet (α := α) (some q, none) = { r : ℝ × α | r.1 ≤ (q : ℝ) } := by
  ext ⟨x, a⟩; simp [markCutSet, ratCutSet]

lemma measurableSet_markCutSet {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (p : Option ℚ × Option ℚ) : MeasurableSet (markCutSet (α := α) p) :=
  (measurableSet_ratCutSet p.1).prod
    ((MeasureTheory.measurable_embeddingReal α) (measurableSet_ratCutSet p.2))

lemma markCutSet_inter {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (p₁ p₂ : Option ℚ × Option ℚ) :
    markCutSet (α := α) p₁ ∩ markCutSet (α := α) p₂ =
      markCutSet (α := α) (optRatMin p₁.1 p₂.1, optRatMin p₁.2 p₂.2) := by
  unfold markCutSet; rw [Set.prod_inter_prod, ← Set.preimage_inter, ratCutSet_inter, ratCutSet_inter]

lemma isPiSystem_range_markCutSet {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] :
    IsPiSystem (Set.range (markCutSet (α := α))) := by
  rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ _
  exact ⟨(optRatMin p₁.1 p₂.1, optRatMin p₁.2 p₂.2), (markCutSet_inter p₁ p₂).symm⟩

lemma isCountablySpanning_range_markCutSet {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] :
    IsCountablySpanning (Set.range (markCutSet (α := α))) :=
  ⟨fun _ => Set.univ, fun _ => ⟨(none, none), markCutSet_none_none⟩, Set.iUnion_const _⟩

lemma generateFrom_range_markCutSet {α : Type*} [mα : MeasurableSpace α] [StandardBorelSpace α] :
    MeasurableSpace.generateFrom (Set.range (markCutSet (α := α))) = Prod.instMeasurableSpace := by
  let C_α : Set (Set α) := Set.range (fun o : Option ℚ => MeasureTheory.embeddingReal α ⁻¹' ratCutSet o)
  have hgen_α : MeasurableSpace.generateFrom C_α = mα := by
    rw [← (MeasureTheory.measurableEmbedding_embeddingReal α).comap_eq,
      ← generateFrom_range_ratCutSet, MeasurableSpace.comap_generateFrom]
    congr 1; ext s; simp [C_α, Set.mem_range]
  have hspan_α : IsCountablySpanning C_α :=
    ⟨fun _ => Set.univ, fun _ => ⟨none, by simp [ratCutSet]⟩, Set.iUnion_const _⟩
  have himg : Set.image2 (· ×ˢ ·) (Set.range ratCutSet) C_α = Set.range (markCutSet (α := α)) := by
    ext s; constructor
    · rintro ⟨_, ⟨o₁, rfl⟩, _, ⟨o₂, rfl⟩, rfl⟩; exact ⟨(o₁, o₂), rfl⟩
    · rintro ⟨⟨o₁, o₂⟩, rfl⟩; exact ⟨_, ⟨o₁, rfl⟩, _, ⟨o₂, rfl⟩, rfl⟩
  rw [← himg]
  exact generateFrom_eq_prod generateFrom_range_ratCutSet hgen_α isCountablySpanning_range_ratCutSet hspan_α

/-- Box π-system `∏_{i : Fin K} C` on `Fin K → β`. -/
def piBoxSet {β : Type*} (C : Set (Set β)) (K : ℕ) : Set (Set (Fin K → β)) :=
  { s | ∃ t : Fin K → Set β, (∀ i, t i ∈ C) ∧ s = Set.univ.pi t }

lemma univ_mem_piBoxSet {β : Type*} {C : Set (Set β)} (huniv : Set.univ ∈ C) (K : ℕ) :
    Set.univ ∈ piBoxSet C K :=
  ⟨fun _ => Set.univ, fun _ => huniv, (Set.pi_univ Set.univ).symm⟩

lemma isCountablySpanning_piBoxSet {β : Type*} {C : Set (Set β)}
    (huniv : Set.univ ∈ C) (K : ℕ) : IsCountablySpanning (piBoxSet C K) :=
  ⟨fun _ => Set.univ, fun _ => univ_mem_piBoxSet huniv K, Set.iUnion_const _⟩

lemma isPiSystem_piBoxSet {β : Type*} {C : Set (Set β)}
    (hC : IsPiSystem C) (K : ℕ) : IsPiSystem (piBoxSet C K) := by
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ ⟨x, hx₁, hx₂⟩
  refine ⟨fun i => t₁ i ∩ t₂ i, fun i => ?_, Set.pi_inter_distrib.symm⟩
  exact hC (t₁ i) (ht₁ i) (t₂ i) (ht₂ i) ⟨x i, hx₁ i trivial, hx₂ i trivial⟩

lemma generateFrom_piBoxSet {β : Type*} [mβ : MeasurableSpace β] {C : Set (Set β)}
    (huniv : Set.univ ∈ C) (hgen : MeasurableSpace.generateFrom C = mβ) (K : ℕ) :
    MeasurableSpace.generateFrom (piBoxSet C K) = MeasurableSpace.pi := by
  have hspan : ∀ _ : Fin K, IsCountablySpanning C :=
    fun _ => ⟨fun _ => Set.univ, fun _ => huniv, Set.iUnion_const _⟩
  have hset : Set.pi Set.univ '' Set.pi Set.univ (fun _ : Fin K => C) = piBoxSet C K := by
    ext s; simp [piBoxSet, Set.mem_pi, eq_comm]
  rw [← hset]
  exact generateFrom_eq_pi (fun _ => hgen) hspan

/-! ## 2. Extending injections `Fin K → Fin n` to `Equiv.Perm (Fin n)` & collision bound -/

/-- Every injective map `f : Fin K → Fin n` (`K ≤ n`) extends to a permutation of `Fin n`. -/
lemma extendInjToPerm :
    ∀ {K n : ℕ} (hKn : K ≤ n) (f : Fin K → Fin n), Function.Injective f →
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin K, σ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ = f i
  | 0, _, _, _, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | K + 1, n, hKn, f, hf => by
      obtain ⟨σ₀, hσ₀⟩ := extendInjToPerm (Nat.le_of_succ_le hKn)
        (fun i : Fin K => f i.castSucc) (hf.comp (Fin.castSucc_injective K))
      let u : Fin n := σ₀ ⟨K, hKn⟩; let v : Fin n := f (Fin.last K)
      refine ⟨σ₀.trans (Equiv.swap u v), fun i => Fin.lastCases (Equiv.swap_apply_left u v) (fun j => ?_) i⟩
      have hj : σ₀ ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt hKn⟩ = f j.castSucc := hσ₀ j
      change Equiv.swap u v (σ₀ ⟨j.castSucc.val, _⟩) = f j.castSucc; rw [hj]
      have hne_u : f j.castSucc ≠ u := by
        rw [← hj]; intro heq; have hidx := congrArg Fin.val (σ₀.injective heq); have := j.isLt; dsimp at hidx; omega
      have hne_v : f j.castSucc ≠ v := by
        intro heq; have hidx := congrArg Fin.val (hf heq); have := j.isLt; dsimp at hidx; omega
      exact Equiv.swap_apply_of_ne_of_ne hne_u hne_v

/-- The fraction of maps `Fin K → Fin n` (`1 ≤ n`) that fail to be injective is at most `K^2 / n`. -/
lemma card_not_injective_div_le (K n : ℕ) (hn : 1 ≤ n) :
    (((Finset.univ.filter (fun f : Fin K → Fin n => ¬ Function.Injective f)).card : ℕ) : ℝ) /
      ((n : ℝ) ^ K) ≤ (K : ℝ) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  cases K with
  | zero =>
      have hemp : (Finset.univ.filter (fun f : Fin 0 → Fin n => ¬ Function.Injective f)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; exact fun _ _ h => h fun i => Fin.elim0 i
      rw [hemp]; simp
  | succ m =>
      let K := m + 1
      let pairs : Finset (Fin K × Fin K) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)
      let slice (p : Fin K × Fin K) : Finset (Fin K → Fin n) := Finset.univ.filter (fun f => f p.1 = f p.2)
      have hsub : Finset.univ.filter (fun f : Fin K → Fin n => ¬ Function.Injective f) ⊆ pairs.biUnion slice := by
        intro f hf; rw [Finset.mem_filter] at hf
        have hex : ∃ i₁ i₂ : Fin K, i₁ ≠ i₂ ∧ f i₁ = f i₂ := by
          by_contra hno; exact hf.2 fun i₁ i₂ heq => by_contra fun hne => hno ⟨i₁, i₂, hne, heq⟩
        obtain ⟨i₁, i₂, hne, heq⟩ := hex
        exact Finset.mem_biUnion.mpr ⟨(i₁, i₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
      have hslice_card : ∀ p ∈ pairs, (slice p).card = n ^ m := by
        intro p hp; have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        let S : Finset (Fin K) := Finset.univ.erase p.2
        have hS_card : S.card = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p.2), Finset.card_univ, Fintype.card_fin]; rfl
        let extFn (g : S → Fin n) (i : Fin K) : Fin n :=
          if h : i = p.2 then g ⟨p.1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
          else g ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
        have hext_mem : ∀ g : S → Fin n, extFn g ∈ slice p := fun g => by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; dsimp [extFn]; simp [hne]
        let res : { f : Fin K → Fin n // f ∈ slice p } ≃ (S → Fin n) :=
          { toFun := fun f j => f.1 j.1
            invFun := fun g => ⟨extFn g, hext_mem g⟩
            left_inv := by
              rintro ⟨f, hf⟩; ext i; dsimp [extFn]
              by_cases hi : i = p.2
              · subst hi; simp [(Finset.mem_filter.mp hf).2]
              · simp [hi]
            right_inv := fun g => by
              ext ⟨j, hj⟩; dsimp [extFn]; simp [(Finset.mem_erase.mp hj).1] }
        rw [← Fintype.card_coe (slice p), Fintype.card_congr res, Fintype.card_fun,
          Fintype.card_coe, Fintype.card_fin, hS_card]
      have hpairs_le : pairs.card ≤ K * K :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin])
      have hbad_le : (Finset.univ.filter (fun f : Fin K → Fin n => ¬ Function.Injective f)).card ≤ (K * K) * n ^ m :=
        (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
          (Finset.sum_congr rfl hslice_card).trans_le <| by
            rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hpairs_le
      have hbad_R : (((Finset.univ.filter (fun f : Fin K → Fin n => ¬ Function.Injective f)).card : ℕ) : ℝ) ≤
          (K : ℝ) ^ 2 * (n : ℝ) ^ m := by
        have hcast : (((K * K) * n ^ m : ℕ) : ℝ) = (K : ℝ) ^ 2 * (n : ℝ) ^ m := by push_cast; ring
        rw [← hcast]; exact_mod_cast hbad_le
      calc (((Finset.univ.filter (fun f : Fin K → Fin n => ¬ Function.Injective f)).card : ℕ) : ℝ) / ((n : ℝ) ^ K)
          ≤ ((K : ℝ) ^ 2 * (n : ℝ) ^ m) / ((n : ℝ) ^ m * (n : ℝ)) := by
            rw [← pow_succ (n : ℝ) m]; exact div_le_div_of_nonneg_right hbad_R (pow_pos hn_pos K).le
        _ = (K : ℝ) ^ 2 / (n : ℝ) := by
            rw [mul_comm ((n : ℝ) ^ m) (n : ℝ), mul_div_mul_right _ _ (pow_pos hn_pos m).ne']

/-! ## 3. Exchangeable `[0, 1]` empirical averages and `L¹` convergence (`R25` Proof L74) -/

/-- Empirical average `(n : ℝ)⁻¹ * ∑_{i < n} X i ω` (`0` at `n = 0`). -/
noncomputable def empAvg {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω

/-- Clamped `[0, 1]` empirical limit along `n_k = (k + 1)^4` via `Filter.limsup`. -/
noncomputable def empLim {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  max 0 (min 1 (Filter.limsup (fun k : ℕ => empAvg X ((k + 1) ^ 4) ω) atTop))

lemma empAvg_mem_Icc {Ω : Type*} {X : ℕ → Ω → ℝ}
    (h0 : ∀ i ω, 0 ≤ X i ω) (h1 : ∀ i ω, X i ω ≤ 1) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    empAvg X n ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  simp only [empAvg, hn0, ↓reduceIte, Set.mem_Icc]
  refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ => h0 i ω), ?_⟩
  have hsum_le : ∑ i ∈ Finset.range n, X i ω ≤ (n : ℝ) :=
    (Finset.sum_le_sum fun i _ => h1 i ω).trans (by simp)
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)).trans_eq
    (inv_mul_cancel₀ hn_pos.ne')

lemma empLim_mem_Icc {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    empLim X ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma measurable_empAvg {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (empAvg X n) := by
  unfold empAvg; by_cases hn : n = 0
  · simp [hn, measurable_const]
  · simp only [hn, ↓reduceIte]; exact measurable_const.mul (Finset.measurable_sum _ fun i _ => hX i)

lemma measurable_empLim {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) : Measurable (empLim X) :=
  measurable_const.max (measurable_const.min (Measurable.limsup fun k => measurable_empAvg hX ((k + 1) ^ 4)))

lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (hbd : ∀ ω, |f ω| ≤ C) : Integrable f π :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbd ω)

/-- Extending `σ : Equiv.Perm (Fin N)` by the identity on `{i ≥ N}`. -/
def extendPermNat {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : ℕ) : ℕ :=
  if h : i < N then (σ ⟨i, h⟩).val else i

lemma empAvg_comp_extendPermNat {Ω : Type*} (X : ℕ → Ω → ℝ) {N M : ℕ}
    (σ : Equiv.Perm (Fin N)) (hNM : N ≤ M) (ω : Ω) :
    empAvg (fun i => X (extendPermNat σ i)) M ω = empAvg X M ω := by
  unfold empAvg; by_cases hM0 : M = 0
  · simp [hM0]
  · simp only [hM0, ↓reduceIte]; congr 1
    let τ : Fin M ≃ Fin M :=
      { toFun := fun j => if h : j.val < N then ⟨(σ ⟨j.val, h⟩).val, Nat.lt_of_lt_of_le (σ ⟨j.val, h⟩).isLt hNM⟩ else j
        invFun := fun j => if h : j.val < N then ⟨(σ.symm ⟨j.val, h⟩).val, Nat.lt_of_lt_of_le (σ.symm ⟨j.val, h⟩).isLt hNM⟩ else j
        left_inv := fun j => by dsimp; by_cases h : j.val < N <;> simp [h]
        right_inv := fun j => by dsimp; by_cases h : j.val < N <;> simp [h] }
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i => X i ω)]
    have hrew : (∑ j : Fin M, X (extendPermNat σ j.val) ω) = ∑ j : Fin M, X (τ j).val ω :=
      Finset.sum_congr rfl fun j _ => by dsimp [extendPermNat, τ]; split_ifs <;> rfl
    rw [hrew]; exact Equiv.sum_comp τ (fun j : Fin M => X j.val ω)

lemma empLim_comp_extendPermNat {Ω : Type*} (X : ℕ → Ω → ℝ) {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (ω : Ω) :
    empLim (fun i => X (extendPermNat σ i)) ω = empLim X ω := by
  unfold empLim; congr 2; refine Filter.limsup_congr ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  exact empAvg_comp_extendPermNat X σ (by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) (k + 1); omega) ω

/-- Elementary `L²` difference bound for any pair-exchangeable `[0, 1]` sequence:
`∫ (empAvg X n - empAvg X m)^2 ∂π ≤ 2 / n` for `1 ≤ n ≤ m`. -/
lemma integral_sq_empAvg_sub_le {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (h0 : ∀ i ω, 0 ≤ X i ω) (h1 : ∀ i ω, X i ω ≤ 1)
    (h_diag : ∀ i : ℕ, ∫ ω, X i ω * X i ω ∂π = ∫ ω, X 0 ω * X 0 ω ∂π)
    (h_off : ∀ i j : ℕ, i ≠ j → ∫ ω, X i ω * X j ω ∂π = ∫ ω, X 0 ω * X 1 ω ∂π)
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∫ ω, (empAvg X n ω - empAvg X m ω) ^ 2 ∂π ≤ 2 / (n : ℝ) := by
  have hm : 1 ≤ m := le_trans hn hnm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  let c₁ : ℝ := ∫ ω, X 0 ω * X 0 ω ∂π
  let c₂ : ℝ := ∫ ω, X 0 ω * X 1 ω ∂π
  have hint_prod : ∀ i j : ℕ, Integrable (fun ω => X i ω * X j ω) π := fun i j =>
    integrable_of_abs_le π ((hX_meas i).mul (hX_meas j)) 1 fun ω => by
      rw [abs_of_nonneg (mul_nonneg (h0 i ω) (h0 j ω))]
      exact (mul_le_mul (h1 i ω) (h1 j ω) (h0 j ω) zero_le_one).trans_eq (mul_one 1)
  have hcross : ∀ {p q : ℕ}, 1 ≤ p → p ≤ q →
      ∫ ω, (empAvg X p ω * empAvg X q ω) ∂π = c₂ + (c₁ - c₂) / (q : ℝ) := by
    intro p q hp hpq
    have hq : 1 ≤ q := le_trans hp hpq
    have hp0 : p ≠ 0 := by omega
    have hq0 : q ≠ 0 := by omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hp)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hq)
    have hexp : ∀ ω : Ω, empAvg X p ω * empAvg X q ω =
        ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) * ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q, X i ω * X j ω := fun ω => by
      simp only [empAvg, hp0, hq0, ↓reduceIte]
      have hmul : ((p : ℝ)⁻¹ * ∑ i ∈ Finset.range p, X i ω) * ((q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, X j ω) =
          ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) * ((∑ i ∈ Finset.range p, X i ω) * ∑ j ∈ Finset.range q, X j ω) := by ring
      rw [hmul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hint_prod i j]
    have hrow : ∀ i ∈ Finset.range p,
        (∫ ω, (∑ j ∈ Finset.range q, X i ω * X j ω) ∂π) = c₁ + ((q : ℝ) - 1) * c₂ := by
      intro i hi
      rw [integral_finsetSum _ fun j _ => hint_prod i j]
      have hi_q : i ∈ Finset.range q :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hpq)
      rw [← Finset.add_sum_erase _ _ hi_q, h_diag i]
      have hoff_sum : ∑ j ∈ (Finset.range q).erase i, (∫ ω, X i ω * X j ω ∂π) =
          ∑ _j ∈ (Finset.range q).erase i, c₂ :=
        Finset.sum_congr rfl fun j hj => h_off i j (Finset.ne_of_mem_erase hj).symm
      rw [hoff_sum, Finset.sum_const, Finset.card_erase_of_mem hi_q, Finset.card_range,
        nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    field_simp; ring
  have hint_mul : ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      Integrable (fun ω => empAvg X p ω * empAvg X q ω) π := fun p q hp hq =>
    integrable_of_abs_le π ((measurable_empAvg hX_meas p).mul (measurable_empAvg hX_meas q)) 1
      fun ω => by
        have hmp := empAvg_mem_Icc h0 h1 hp ω; have hmq := empAvg_mem_Icc h0 h1 hq ω
        rw [abs_of_nonneg (mul_nonneg hmp.1 hmq.1)]
        exact (mul_le_mul hmp.2 hmq.2 hmq.1 zero_le_one).trans_eq (mul_one 1)
  have hint_sub : Integrable
      (fun ω => empAvg X n ω * empAvg X n ω - 2 * (empAvg X n ω * empAvg X m ω)) π :=
    Integrable.sub (hint_mul n n hn hn) ((hint_mul n m hn hm).const_mul 2)
  have hsq_eq : ∫ ω, (empAvg X n ω - empAvg X m ω) ^ 2 ∂π =
      (∫ ω, empAvg X n ω * empAvg X n ω ∂π - 2 * ∫ ω, empAvg X n ω * empAvg X m ω ∂π) +
        ∫ ω, empAvg X m ω * empAvg X m ω ∂π := by
    have hfn : (fun ω => (empAvg X n ω - empAvg X m ω) ^ 2) =
        (fun ω => (empAvg X n ω * empAvg X n ω - 2 * (empAvg X n ω * empAvg X m ω)) +
          empAvg X m ω * empAvg X m ω) := by funext ω; ring
    rw [hfn, integral_add hint_sub (hint_mul m m hm hm),
      integral_sub (hint_mul n n hn hn) ((hint_mul n m hn hm).const_mul 2), integral_const_mul]
  rw [hsq_eq, hcross hn le_rfl, hcross hn hnm, hcross hm le_rfl]
  have hc1_le1 : c₁ ≤ 1 :=
    (integral_mono (hint_prod 0 0) (integrable_const 1) fun ω =>
      (mul_le_mul (h1 0 ω) (h1 0 ω) (h0 0 ω) zero_le_one).trans_eq (mul_one 1)).trans_eq (by simp)
  have hc2_nn : 0 ≤ c₂ := integral_nonneg fun ω => mul_nonneg (h0 0 ω) (h0 1 ω)
  have hdiff_le : c₁ - c₂ ≤ 2 := by linarith only [hc1_le1, hc2_nn]
  have hinv_le : (1 : ℝ) / (n : ℝ) - 1 / (m : ℝ) ≤ 1 / (n : ℝ) := by
    linarith [one_div_nonneg.mpr hm_pos.le]
  have hinv_nn : 0 ≤ (1 : ℝ) / (n : ℝ) - 1 / (m : ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hn_pos (by exact_mod_cast hnm))
  calc (c₂ + (c₁ - c₂) / (n : ℝ) - 2 * (c₂ + (c₁ - c₂) / (m : ℝ))) +
          (c₂ + (c₁ - c₂) / (m : ℝ))
      = (c₁ - c₂) * ((1 : ℝ) / (n : ℝ) - 1 / (m : ℝ)) := by ring
    _ ≤ 2 * ((1 : ℝ) / (n : ℝ)) :=
        (mul_le_mul_of_nonneg_right hdiff_le hinv_nn).trans
          (mul_le_mul_of_nonneg_left hinv_le (by norm_num))
    _ = 2 / (n : ℝ) := by ring

/-- Pointwise a.e. convergence of `empAvg X ((k + 1)^4)` and `L¹` convergence
`∫ ω, |empAvg X n ω - empLim X ω| ∂π → 0` (`R25` Proof L74). -/
theorem tendsto_L1_empAvg_empLim {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (h0 : ∀ i ω, 0 ≤ X i ω) (h1 : ∀ i ω, X i ω ≤ 1)
    (h_diag : ∀ i : ℕ, ∫ ω, X i ω * X i ω ∂π = ∫ ω, X 0 ω * X 0 ω ∂π)
    (h_off : ∀ i j : ℕ, i ≠ j → ∫ ω, X i ω * X j ω ∂π = ∫ ω, X 0 ω * X 1 ω ∂π) :
    (∀ᵐ ω ∂π, Tendsto (fun k : ℕ => empAvg X ((k + 1) ^ 4) ω) atTop (𝓝 (empLim X ω))) ∧
      Tendsto (fun n : ℕ => ∫ ω, |empAvg X n ω - empLim X ω| ∂π) atTop (𝓝 0) := by
  let Y : ℕ → Ω → ℝ := fun k => empAvg X ((k + 1) ^ 4)
  have hY_meas : ∀ k, Measurable (Y k) := fun k => measurable_empAvg hX_meas ((k + 1) ^ 4)
  have hY_bd : ∀ k ω, Y k ω ∈ Set.Icc (0 : ℝ) 1 := fun k ω =>
    empAvg_mem_Icc h0 h1 (Nat.one_le_pow 4 (k + 1) (by omega)) ω
  have h_amgm : ∀ (x δ : ℝ), 0 < δ → |x| ≤ δ / 2 + x ^ 2 / (2 * δ) := by
    intro x δ hδ
    have h2 : 2 * δ * |x| ≤ δ ^ 2 + x ^ 2 := by
      have : |x| ^ 2 = x ^ 2 := sq_abs x
      linarith [sq_nonneg (|x| - δ)]
    calc |x| = (2 * δ * |x|) / (2 * δ) := (mul_div_cancel_left₀ _ (by positivity)).symm
      _ ≤ (δ ^ 2 + x ^ 2) / (2 * δ) := div_le_div_of_nonneg_right h2 (by positivity)
      _ = δ / 2 + x ^ 2 / (2 * δ) := by field_simp
  have habs_le2 : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → |a - b| ≤ 2 := by
    intro a b ha hb
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha.1, abs_of_nonneg hb.1]; linarith [ha.2, hb.2])
  have hsq_le4 : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → |(a - b) ^ 2| ≤ 4 := by
    intro a b ha hb
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |a - b| ^ 2 ≤ (2 : ℝ) ^ 2 := by
          rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) (habs_le2 ha hb)
      _ = 4 := by norm_num
  have hdiff_int_le : ∀ k : ℕ,
      ∫ ω, |Y (k + 1) ω - Y k ω| ∂π ≤ (3 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro k
    let δ : ℝ := (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hsq_int : ∫ ω, (Y (k + 1) ω - Y k ω) ^ 2 ∂π ≤ 2 / (((k + 1) ^ 4 : ℕ) : ℝ) := by
      have hsym : (fun ω => (Y (k + 1) ω - Y k ω) ^ 2) =
          (fun ω => (Y k ω - Y (k + 1) ω) ^ 2) := by funext ω; ring
      rw [hsym]
      exact integral_sq_empAvg_sub_le hX_meas h0 h1 h_diag h_off
        (Nat.one_le_pow 4 (k + 1) (by omega)) (Nat.pow_le_pow_left (by omega) 4)
    have hint_abs := integrable_of_abs_le π
      (show Measurable (fun ω => |Y (k + 1) ω - Y k ω|) from
        continuous_abs.measurable.comp ((hY_meas (k + 1)).sub (hY_meas k))) 2
      fun ω => by rw [abs_abs]; exact habs_le2 (hY_bd (k + 1) ω) (hY_bd k ω)
    have hint_sq := integrable_of_abs_le π
      (show Measurable (fun ω => (Y (k + 1) ω - Y k ω) ^ 2) from
        ((hY_meas (k + 1)).sub (hY_meas k)).pow_const 2) 4
      fun ω => hsq_le4 (hY_bd (k + 1) ω) (hY_bd k ω)
    have hint_rhs : Integrable (fun ω => δ / 2 + (Y (k + 1) ω - Y k ω) ^ 2 / (2 * δ)) π :=
      Integrable.add (integrable_const _) (hint_sq.div_const _)
    calc ∫ ω, |Y (k + 1) ω - Y k ω| ∂π
        ≤ ∫ ω, (δ / 2 + (Y (k + 1) ω - Y k ω) ^ 2 / (2 * δ)) ∂π :=
          integral_mono hint_abs hint_rhs fun ω => h_amgm _ δ hδ_pos
      _ = δ / 2 + (∫ ω, (Y (k + 1) ω - Y k ω) ^ 2 ∂π) / (2 * δ) := by
          rw [integral_add (integrable_const _) (hint_sq.div_const _), integral_const,
            probReal_univ, one_smul, integral_div]
      _ ≤ δ / 2 + (2 / (((k + 1) ^ 4 : ℕ) : ℝ)) / (2 * δ) :=
          add_le_add le_rfl (div_le_div_of_nonneg_right hsq_int (by positivity))
      _ = (3 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          dsimp [δ]; push_cast; have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
          field_simp; ring
  have hae_conv : ∀ᵐ ω ∂π, Tendsto (fun k => Y k ω) atTop (𝓝 (empLim X ω)) := by
    have hsum_R : Summable (fun k : ℕ => (3 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by simp [Real.summable_nat_pow_inv]
      exact ((summable_nat_add_iff 1).mpr h1).mul_left (3 / 2 : ℝ)
    have hmeas_d : ∀ k, Measurable (fun ω => ENNReal.ofReal |Y (k + 1) ω - Y k ω|) := fun k =>
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((hY_meas (k + 1)).sub (hY_meas k)))
    have hlint_sum : (∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal |Y (k + 1) ω - Y k ω|) ∂π) < ⊤ := by
      rw [lintegral_tsum fun k => (hmeas_d k).aemeasurable]
      have hle : ∀ k : ℕ, (∫⁻ ω, ENNReal.ofReal |Y (k + 1) ω - Y k ω| ∂π) ≤
          ENNReal.ofReal ((3 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := fun k => by
        have hint_abs := integrable_of_abs_le π
          (show Measurable (fun ω => |Y (k + 1) ω - Y k ω|) from
            continuous_abs.measurable.comp ((hY_meas (k + 1)).sub (hY_meas k))) 2
          fun ω => by rw [abs_abs]; exact habs_le2 (hY_bd (k + 1) ω) (hY_bd k ω)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_abs
          (Eventually.of_forall fun _ => abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hdiff_int_le k)
      exact (ENNReal.tsum_le_tsum hle).trans_lt <| by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_R]
        exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top (Measurable.tsum hmeas_d) hlint_sum.ne] with ω hfin
    have hsum_ω : Summable (fun k : ℕ => |Y (k + 1) ω - Y k ω|) :=
      summable_of_sum_range_le (fun _ => abs_nonneg _) fun N => by
        rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
        exact ENNReal.toReal_mono hfin.ne (ENNReal.sum_le_tsum (Finset.range N))
    have hsum_pos : Summable (fun k : ℕ => max 0 (Y (k + 1) ω - Y k ω)) :=
      Summable.of_nonneg_of_le (fun _ => le_max_left _ _)
        (fun _ => max_le (abs_nonneg _) (le_abs_self _)) hsum_ω
    have hsum_neg : Summable (fun k : ℕ => max 0 (-(Y (k + 1) ω - Y k ω))) :=
      Summable.of_nonneg_of_le (fun _ => le_max_left _ _)
        (fun _ => max_le (abs_nonneg _) (neg_le_abs _)) hsum_ω
    have hhas : HasSum (fun k : ℕ => Y (k + 1) ω - Y k ω)
        ((∑' k, max 0 (Y (k + 1) ω - Y k ω)) - ∑' k, max 0 (-(Y (k + 1) ω - Y k ω))) := by
      have heq : (fun k : ℕ => Y (k + 1) ω - Y k ω) =
          (fun k => max 0 (Y (k + 1) ω - Y k ω) - max 0 (-(Y (k + 1) ω - Y k ω))) := by
        funext k; by_cases h : 0 ≤ Y (k + 1) ω - Y k ω
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      rw [heq]; exact hsum_pos.hasSum.sub hsum_neg.hasSum
    let S_inf : ℝ := Y 0 ω + ((∑' k, max 0 (Y (k + 1) ω - Y k ω)) -
      ∑' k, max 0 (-(Y (k + 1) ω - Y k ω)))
    have htend : Tendsto (fun K : ℕ => Y 0 ω + ∑ k ∈ Finset.range K, (Y (k + 1) ω - Y k ω))
        atTop (𝓝 S_inf) :=
      Filter.Tendsto.add (tendsto_const_nhds (x := Y 0 ω)) hhas.tendsto_sum_nat
    have htel : ∀ K : ℕ, Y 0 ω + ∑ k ∈ Finset.range K, (Y (k + 1) ω - Y k ω) = Y K ω := fun K => by
      induction K with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ← add_assoc, ihm]; ring
    simp_rw [htel] at htend
    have hmem : S_inf ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall fun k => hY_bd k ω)
    have hclamp : empLim X ω = S_inf := by
      unfold empLim; change max 0 (min 1 (Filter.limsup (fun k => Y k ω) atTop)) = _
      rw [htend.limsup_eq, min_eq_right hmem.2, max_eq_right hmem.1]
    rwa [hclamp]
  refine ⟨hae_conv, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 / ε ^ 2 + 1)
  refine ⟨N₀ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hint_n_Yk : ∀ k : ℕ, n ≤ (k + 1) ^ 4 → ∫ ω, |empAvg X n ω - Y k ω| ∂π ≤ ε / 2 := by
    intro k hnk
    have hsq_le : ∫ ω, (empAvg X n ω - Y k ω) ^ 2 ∂π ≤ 2 / (n : ℝ) :=
      integral_sq_empAvg_sub_le hX_meas h0 h1 h_diag h_off hn1 hnk
    have hint_abs := integrable_of_abs_le π
      (show Measurable (fun ω => |empAvg X n ω - Y k ω|) from
        continuous_abs.measurable.comp ((measurable_empAvg hX_meas n).sub (hY_meas k))) 2
      fun ω => by rw [abs_abs]; exact habs_le2 (empAvg_mem_Icc h0 h1 hn1 ω) (hY_bd k ω)
    have hint_sq := integrable_of_abs_le π
      (show Measurable (fun ω => (empAvg X n ω - Y k ω) ^ 2) from
        ((measurable_empAvg hX_meas n).sub (hY_meas k)).pow_const 2) 4
      fun ω => hsq_le4 (empAvg_mem_Icc h0 h1 hn1 ω) (hY_bd k ω)
    have hint_rhs : Integrable (fun ω => (ε / 4) + (empAvg X n ω - Y k ω) ^ 2 / (2 * (ε / 2))) π :=
      Integrable.add (integrable_const _) (hint_sq.div_const _)
    calc ∫ ω, |empAvg X n ω - Y k ω| ∂π
        ≤ ∫ ω, ((ε / 4) + (empAvg X n ω - Y k ω) ^ 2 / (2 * (ε / 2))) ∂π :=
          integral_mono hint_abs hint_rhs fun ω => by
            linarith [h_amgm (empAvg X n ω - Y k ω) (ε / 2) (half_pos hε)]
      _ = ε / 4 + (∫ ω, (empAvg X n ω - Y k ω) ^ 2 ∂π) / ε := by
          rw [integral_add (integrable_const _) (hint_sq.div_const _), integral_const,
            probReal_univ, one_smul, integral_div]; ring
      _ ≤ ε / 4 + (2 / (n : ℝ)) / ε :=
          add_le_add le_rfl (div_le_div_of_nonneg_right hsq_le hε.le)
      _ ≤ ε / 2 := by
          have hn_gt : 8 / ε ^ 2 < (n : ℝ) := by
            have h1 : (N₀ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₀ < n)
            linarith
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have h1 : 2 / ((n : ℝ) * ε) ≤ ε / 4 := by
            rw [div_le_div_iff₀ (mul_pos hn_pos hε) (by norm_num : (0 : ℝ) < 4)]
            have h2 : 8 < (n : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn_gt
            nlinarith
          rw [div_div]; linarith
  have hdct : Tendsto (fun k : ℕ => ∫ ω, |empAvg X n ω - Y k ω| ∂π)
      atTop (𝓝 (∫ ω, |empAvg X n ω - empLim X ω| ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
      (fun k => (continuous_abs.measurable.comp
        ((measurable_empAvg hX_meas n).sub (hY_meas k))).aestronglyMeasurable)
      (integrable_const (2 : ℝ))
      (fun k => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_abs]; exact habs_le2 (empAvg_mem_Icc h0 h1 hn1 ω) (hY_bd k ω))
      ?_
    filter_upwards [hae_conv] with ω hω
    exact continuous_abs.continuousAt.tendsto.comp
      (Filter.Tendsto.sub (tendsto_const_nhds (x := empAvg X n ω)) hω)
  have hle_lim : ∫ ω, |empAvg X n ω - empLim X ω| ∂π ≤ ε / 2 := by
    refine le_of_tendsto hdct ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    refine hint_n_Yk k ?_
    have h1 : k + 1 ≤ (k + 1) ^ 4 := Nat.le_self_pow (by norm_num) (k + 1)
    omega
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

/-- Finite product difference bound on `[0, 1]`: `|∏_{i ∈ s} a_i - ∏_{i ∈ s} b_i| ≤ ∑_{i ∈ s} |a_i - b_i|`. -/
lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, a i ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i ∈ s, b i ∈ Set.Icc (0 : ℝ) 1) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  have hprod_mem : ∀ (u : Finset ι), (∀ i ∈ u, a i ∈ Set.Icc (0 : ℝ) 1) →
      (∏ i ∈ u, a i) ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | insert y v hy ihu =>
        intro huv
        rw [Finset.prod_insert hy]
        have hay := huv y (Finset.mem_insert_self y v)
        have hpv := ihu fun i hi => huv i (Finset.mem_insert_of_mem hi)
        exact ⟨mul_nonneg hay.1 hpv.1,
          (mul_le_mul hay.2 hpv.2 hpv.1 zero_le_one).trans_eq (mul_one 1)⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
      have hbx := hb x (Finset.mem_insert_self x t)
      have hat : ∀ i ∈ t, a i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
      have hbt : ∀ i ∈ t, b i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
      have hpt := hprod_mem t hat
      have htel : a x * (∏ i ∈ t, a i) - b x * (∏ i ∈ t, b i) =
          (a x - b x) * (∏ i ∈ t, a i) + b x * ((∏ i ∈ t, a i) - ∏ i ∈ t, b i) := by ring
      rw [htel]
      have h1 : |(a x - b x) * (∏ i ∈ t, a i)| ≤ |a x - b x| := by
        rw [abs_mul, abs_of_nonneg hpt.1]
        exact (mul_le_mul_of_nonneg_left hpt.2 (abs_nonneg _)).trans_eq (mul_one _)
      have h2 : |b x * ((∏ i ∈ t, a i) - ∏ i ∈ t, b i)| ≤ ∑ i ∈ t, |a i - b i| := by
        rw [abs_mul, abs_of_nonneg hbx.1]
        exact (mul_le_mul hbx.2 (ih hat hbt) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)

end SmallParameterStandardMap.R27.Step1
