module

public import SmallParameterStandardMap.Convergence.R27.Step1_EmpiricalLimits
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

/-!
# `R27` / `R25` Stage 2a: Two-List Tail Empirical Kernels & Countable Cut Evaluation

Pure standard-Borel measure-theoretic infrastructure for `R25` (*Disintegration*, Proof L74–76),
using only targeted `Mathlib.*` imports + `Step1_EmpiricalLimits` (no `SmallParameterStandardMap.Defs`):
1. Uniform probability measure `unifIooMeasure a b` and finite i.i.d. product kernel `kernelPiFin`.
2. Abstract standard-Borel `TwoListExchangeableData` (with row/column symmetry `symm`) and
   tail empirical data `tailMap`, `μ_H`, `ν_H`.
3. Finite-prefix permutation invariance of `tailMap` (`map_tail_perm_eq`) and almost-sure evaluation
   of `μ_H`, `ν_H` on all `markCutSet` cuts (`ae_kernel_apply_markCutSet`).
-/

set_option autoImplicit false

namespace SmallParameterStandardMap.R27.Step2

open Filter Finset MeasureTheory ProbabilityTheory Set SmallParameterStandardMap.R27.Step1
open scoped BigOperators Topology ENNReal ProbabilityTheory

/-! ## 1. Uniform open-interval measure `unifIooMeasure` and finite product kernel `kernelPiFin` -/

/-- Normalized Lebesgue measure on `Set.Ioo a b` when `a < b` (and `Measure.dirac 0` otherwise),
so `unifIooMeasure a b` is unconditionally a probability measure. -/
noncomputable def unifIooMeasure (a b : ℝ) : Measure ℝ :=
  if a < b then ENNReal.ofReal (b - a)⁻¹ • (volume : Measure ℝ).restrict (Set.Ioo a b)
  else Measure.dirac 0

lemma unifIooMeasure_of_lt {a b : ℝ} (h : a < b) :
    unifIooMeasure a b = ENNReal.ofReal (b - a)⁻¹ • (volume : Measure ℝ).restrict (Set.Ioo a b) := by
  simp [unifIooMeasure, h]

instance unifIooMeasure_isProb (a b : ℝ) : IsProbabilityMeasure (unifIooMeasure a b) := by
  unfold unifIooMeasure
  by_cases h : a < b
  · simp only [h, ↓reduceIte]
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
    have hpos : 0 < b - a := sub_pos.mpr h
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  · simp only [h, ↓reduceIte]; infer_instance

lemma unifIooMeasure_null_of_volume_null {a b : ℝ} (h : a < b) {s : Set ℝ} (hs : volume s = 0) :
    unifIooMeasure a b s = 0 := by
  rw [unifIooMeasure_of_lt h, Measure.smul_apply, smul_eq_mul]
  have h0 : ((volume : Measure ℝ).restrict (Set.Ioo a b)) s = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le (Set.Ioo a b) s).trans_eq hs)
  simp [h0]

lemma unifIooMeasure_Iic_of_lt {a b : ℝ} (h : a < b) (x : ℝ) :
    unifIooMeasure a b (Set.Iic x) =
      ENNReal.ofReal ((b - a)⁻¹ * (volume (Set.Iic x ∩ Set.Ioo a b)).toReal) := by
  have hpos : 0 < b - a := sub_pos.mpr h
  have hfin : volume (Set.Iic x ∩ Set.Ioo a b) ≠ ∞ :=
    ((measure_mono Set.inter_subset_right).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
  rw [unifIooMeasure_of_lt h, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic, ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    ENNReal.ofReal_toReal hfin]

/-- Prepending `p.1` onto `p.2 : Fin K → β`. -/
def finConsPair {β : Type*} {K : ℕ} (p : β × (Fin K → β)) : Fin (K + 1) → β :=
  Fin.cons (α := fun _ => β) p.1 p.2

private lemma measurable_finConsPair {β : Type*} [MeasurableSpace β] (K : ℕ) :
    Measurable (finConsPair (β := β) (K := K)) :=
  measurable_pi_iff.mpr fun i =>
    Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i

/-- Finite `K`-fold i.i.d. product kernel `a ↦ Measure.pi (fun _ : Fin K => κ a)`. -/
noncomputable def kernelPiFin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) : (K : ℕ) → Kernel α (Fin K → β)
  | 0 => Kernel.const α (Measure.dirac (fun i : Fin 0 => Fin.elim0 i))
  | K + 1 => (κ ×ₖ kernelPiFin κ K).map (finConsPair (β := β) (K := K))

instance isMarkovKernel_kernelPiFin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] : ∀ K : ℕ, IsMarkovKernel (kernelPiFin κ K)
  | 0 => by unfold kernelPiFin; infer_instance
  | K + 1 => by
      unfold kernelPiFin
      have : IsMarkovKernel (kernelPiFin κ K) := isMarkovKernel_kernelPiFin κ K
      exact Kernel.IsMarkovKernel.map (κ ×ₖ kernelPiFin κ K) (measurable_finConsPair K)

lemma kernelPiFin_apply_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    ∀ (K : ℕ) (a : α) (t : Fin K → Set β), (∀ i, MeasurableSet (t i)) →
      kernelPiFin κ K a (Set.univ.pi t) = ∏ i : Fin K, κ a (t i)
  | 0, a, t, _ => by
      have huniv : Set.univ.pi t = Set.univ := by ext x; simp
      rw [huniv]; unfold kernelPiFin; simp
  | K + 1, a, t, ht => by
      have : IsMarkovKernel (kernelPiFin κ K) := isMarkovKernel_kernelPiFin κ K
      have hmeas_box : MeasurableSet (Set.univ.pi t) := MeasurableSet.univ_pi ht
      unfold kernelPiFin
      rw [Kernel.map_apply' _ (measurable_finConsPair K) a hmeas_box]
      have hpre : finConsPair (β := β) (K := K) ⁻¹' (Set.univ.pi t) =
          t 0 ×ˢ (Set.univ.pi fun j : Fin K => t j.succ) := by
        ext ⟨b, g⟩
        simp only [finConsPair, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod,
          Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      rw [hpre, Kernel.prod_apply_prod,
        kernelPiFin_apply_pi κ K a (fun j => t j.succ) (fun j => ht j.succ), Fin.prod_univ_succ]

lemma kernelPiFin_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (K : ℕ) (a : α) :
    kernelPiFin κ K a = Measure.pi (fun _ : Fin K => κ a) :=
  (Measure.pi_eq fun t ht => kernelPiFin_apply_pi κ K a t ht).symm

/-! ## 2. Abstract two-list exchangeable data and row/column symmetry -/

/-- Two-list exchangeable marked data with conditional uniform positions on `(aL, bL)` and
`(aR, bR)` (`R25` Statement L13–18). -/
structure TwoListExchangeableData (α_L α_R : Type*)
    [MeasurableSpace α_L] [StandardBorelSpace α_L] [Nonempty α_L]
    [MeasurableSpace α_R] [StandardBorelSpace α_R] [Nonempty α_R] where
  Ω : Type*
  [mΩ : MeasurableSpace Ω]
  π : Measure Ω
  [isProb : IsProbabilityMeasure π]
  aL : Ω → ℝ
  bL : Ω → ℝ
  aR : Ω → ℝ
  bR : Ω → ℝ
  s_pos : ℕ → Ω → ℝ
  t_pos : ℕ → Ω → ℝ
  markL : ℕ → Ω → α_L
  markR : ℕ → Ω → α_R
  meas_intervals : Measurable aL ∧ Measurable bL ∧ Measurable aR ∧ Measurable bR
  meas_s : ∀ i, Measurable (s_pos i)
  meas_t : ∀ j, Measurable (t_pos j)
  meas_markL : ∀ i, Measurable (markL i)
  meas_markR : ∀ j, Measurable (markR j)
  intervals_lt : ∀ᵐ ω ∂π, aL ω < bL ω ∧ aR ω < bR ω
  exchangeable :
    ∀ (N : ℕ) (σ τ : Equiv.Perm (Fin N))
      (S : Set ((ℝ × ℝ × ℝ × ℝ) × (Fin N → ℝ × α_L) × (Fin N → ℝ × α_R))),
      MeasurableSet S →
      π { ω | ((aL ω, bL ω, aR ω, bR ω),
        (fun i => (s_pos (σ i).val ω, markL (σ i).val ω)),
        (fun j => (t_pos (τ j).val ω, markR (τ j).val ω))) ∈ S } =
      π { ω | ((aL ω, bL ω, aR ω, bR ω),
        (fun i => (s_pos i.val ω, markL i.val ω)),
        (fun j => (t_pos j.val ω, markR j.val ω))) ∈ S }
  positions_cond_uniform :
    ∀ (N : ℕ) (φ : ℝ × ℝ × ℝ × ℝ → ℝ) (ψ_s ψ_t : (Fin N → ℝ) → ℝ),
      Measurable φ → Measurable ψ_s → Measurable ψ_t →
      (∃ B_0 : ℝ, ∀ iv, |φ iv| ≤ B_0) →
      (∃ B_1 : ℝ, ∀ xs, |ψ_s xs| ≤ B_1 ∧ |ψ_t xs| ≤ B_1) →
      ∫ ω, φ (aL ω, bL ω, aR ω, bR ω) *
          ψ_s (fun i => s_pos i.val ω) * ψ_t (fun j => t_pos j.val ω) ∂π =
        ∫ ω, φ (aL ω, bL ω, aR ω, bR ω) *
          ((bL ω - aL ω) ^ (-(N : ℤ)) *
            ∫ xs in Set.pi Set.univ (fun _ : Fin N => Set.Ioo (aL ω) (bL ω)), ψ_s xs) *
          ((bR ω - aR ω) ^ (-(N : ℤ)) *
            ∫ xt in Set.pi Set.univ (fun _ : Fin N => Set.Ioo (aR ω) (bR ω)), ψ_t xt) ∂π

attribute [instance] TwoListExchangeableData.mΩ TwoListExchangeableData.isProb

namespace TwoListExchangeableData

variable {α_L α_R : Type*}
  [MeasurableSpace α_L] [StandardBorelSpace α_L] [Nonempty α_L]
  [MeasurableSpace α_R] [StandardBorelSpace α_R] [Nonempty α_R]
  (D : TwoListExchangeableData α_L α_R)

/-- Row/column transpose of `TwoListExchangeableData`. -/
abbrev symm : TwoListExchangeableData α_R α_L where
  Ω := D.Ω
  mΩ := D.mΩ
  π := D.π
  isProb := D.isProb
  aL := D.aR
  bL := D.bR
  aR := D.aL
  bR := D.bL
  s_pos := D.t_pos
  t_pos := D.s_pos
  markL := D.markR
  markR := D.markL
  meas_intervals :=
    ⟨D.meas_intervals.2.2.1, D.meas_intervals.2.2.2, D.meas_intervals.1, D.meas_intervals.2.1⟩
  meas_s := D.meas_t
  meas_t := D.meas_s
  meas_markL := D.meas_markR
  meas_markR := D.meas_markL
  intervals_lt := D.intervals_lt.mono fun _ h => ⟨h.2, h.1⟩
  exchangeable := fun N σ τ S hS => by
    let sw : ((ℝ × ℝ × ℝ × ℝ) × (Fin N → ℝ × α_L) × (Fin N → ℝ × α_R)) →
        ((ℝ × ℝ × ℝ × ℝ) × (Fin N → ℝ × α_R) × (Fin N → ℝ × α_L)) :=
      fun w => ((w.1.2.2.1, w.1.2.2.2, w.1.1, w.1.2.1), w.2.2, w.2.1)
    have hsw : Measurable sw := by fun_prop
    simpa [sw] using D.exchangeable N τ σ (sw ⁻¹' S) (hsw hS)
  positions_cond_uniform := fun N φ ψ_s ψ_t hφ hψ_s hψ_t ⟨B₀, hB₀⟩ ⟨B₁, hB₁⟩ => by
    let φ' : ℝ × ℝ × ℝ × ℝ → ℝ := fun w => φ (w.2.2.1, w.2.2.2, w.1, w.2.1)
    have hφ' : Measurable φ' := hφ.comp (by fun_prop)
    have h := D.positions_cond_uniform N φ' ψ_t ψ_s hφ' hψ_t hψ_s
      ⟨B₀, fun w => hB₀ _⟩ ⟨B₁, fun xs => ⟨(hB₁ xs).2, (hB₁ xs).1⟩⟩
    simpa only [φ', mul_right_comm] using h

/-- Row marked evaluation `row i ω = (s_pos i ω, markL i ω)`. -/
def row (i : ℕ) (ω : D.Ω) : ℝ × α_L := (D.s_pos i ω, D.markL i ω)

/-- Column marked evaluation `col j ω = (t_pos j ω, markR j ω)`. -/
def col (j : ℕ) (ω : D.Ω) : ℝ × α_R := (D.t_pos j ω, D.markR j ω)

/-- Interval tuple `iv ω = (aL ω, bL ω, aR ω, bR ω)`. -/
def iv (ω : D.Ω) : ℝ × ℝ × ℝ × ℝ := (D.aL ω, D.bL ω, D.aR ω, D.bR ω)

lemma measurable_row (i : ℕ) : Measurable (D.row i) := (D.meas_s i).prodMk (D.meas_markL i)
lemma measurable_col (j : ℕ) : Measurable (D.col j) := (D.meas_t j).prodMk (D.meas_markR j)
lemma measurable_iv : Measurable D.iv :=
  D.meas_intervals.1.prodMk (D.meas_intervals.2.1.prodMk
    (D.meas_intervals.2.2.1.prodMk D.meas_intervals.2.2.2))

/-- `[0, 1]` indicator of `markCutSet p` at row `i`. -/
noncomputable def indL (p : Option ℚ × Option ℚ) (i : ℕ) (ω : D.Ω) : ℝ :=
  (markCutSet (α := α_L) p).indicator (fun _ => (1 : ℝ)) (D.row i ω)

/-- `[0, 1]` indicator of `markCutSet q` at column `j`. -/
noncomputable def indR (q : Option ℚ × Option ℚ) (j : ℕ) (ω : D.Ω) : ℝ :=
  (markCutSet (α := α_R) q).indicator (fun _ => (1 : ℝ)) (D.col j ω)

lemma measurable_indL (p : Option ℚ × Option ℚ) (i : ℕ) : Measurable (D.indL p i) :=
  (measurable_const.indicator (measurableSet_markCutSet p)).comp (D.measurable_row i)
lemma measurable_indR (q : Option ℚ × Option ℚ) (j : ℕ) : Measurable (D.indR q j) := D.symm.measurable_indL q j
lemma indL_nonneg (p : Option ℚ × Option ℚ) (i : ℕ) (ω : D.Ω) : 0 ≤ D.indL p i ω := Set.indicator_nonneg (fun _ _ => zero_le_one) _
lemma indL_le_one (p : Option ℚ × Option ℚ) (i : ℕ) (ω : D.Ω) : D.indL p i ω ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) _
lemma indR_nonneg (q : Option ℚ × Option ℚ) (j : ℕ) (ω : D.Ω) : 0 ≤ D.indR q j ω := D.symm.indL_nonneg q j ω
lemma indR_le_one (q : Option ℚ × Option ℚ) (j : ℕ) (ω : D.Ω) : D.indR q j ω ≤ 1 := D.symm.indL_le_one q j ω

/-- Tail common-data space `H = (iv, empLim_L, empLim_R)`. -/
abbrev TailSpace : Type := (ℝ × ℝ × ℝ × ℝ) × ((Option ℚ × Option ℚ) → ℝ) × ((Option ℚ × Option ℚ) → ℝ)

/-- Enlarged common-data map `tailMap ω = (iv ω, fun p => empLim (indL p) ω, fun q => empLim (indR q) ω)`. -/
noncomputable def tailMap (ω : D.Ω) : TailSpace :=
  (D.iv ω, (fun p => empLim (D.indL p) ω), (fun q => empLim (D.indR q) ω))

lemma measurable_tailMap : Measurable D.tailMap :=
  D.measurable_iv.prodMk ((measurable_pi_iff.mpr fun p => measurable_empLim (D.measurable_indL p)).prodMk
    (measurable_pi_iff.mpr fun q => measurable_empLim (D.measurable_indR q)))

/-- Regular conditional row and column mark distributions given `tailMap`. -/
noncomputable def μ_H : Kernel TailSpace (ℝ × α_L) := condDistrib (D.row 0) D.tailMap D.π
noncomputable def ν_H : Kernel TailSpace (ℝ × α_R) := condDistrib (D.col 0) D.tailMap D.π

instance : IsMarkovKernel D.μ_H := by unfold μ_H; infer_instance
instance : IsMarkovKernel D.ν_H := by unfold ν_H; infer_instance

/-! ## 3. Permutation invariance of `tailMap` together with any finite prefix -/

/-- Joint measure invariance of `(tailMap ω, (row (σ k) ω)_{k < N}, (col (τ k) ω)_{k < N})`
under any `σ, τ : Equiv.Perm (Fin N)`. -/
lemma map_tail_perm_eq (N : ℕ) (σ τ : Equiv.Perm (Fin N)) :
    D.π.map (fun ω => (D.tailMap ω,
      (fun i : Fin N => D.row (σ i).val ω), (fun j : Fin N => D.col (τ j).val ω))) =
    D.π.map (fun ω => (D.tailMap ω,
      (fun i : Fin N => D.row i.val ω), (fun j : Fin N => D.col j.val ω))) := by
  let PackM (M : ℕ) := (ℝ × ℝ × ℝ × ℝ) × (Fin M → ℝ × α_L) × (Fin M → ℝ × α_R)
  let Φ (M : ℕ) : D.Ω → PackM M :=
    fun ω => (D.iv ω, (fun i : Fin M => D.row i.val ω), (fun j : Fin M => D.col j.val ω))
  let Φ_perm (M : ℕ) (_hNM : N ≤ M) : D.Ω → PackM M :=
    fun ω => (D.iv ω,
      (fun i : Fin M => D.row (extendPermNat σ i.val) ω),
      (fun j : Fin M => D.col (extendPermNat τ j.val) ω))
  have hΦ_meas : ∀ M, Measurable (Φ M) := fun M =>
    D.measurable_iv.prodMk
      ((measurable_pi_iff.mpr fun i : Fin M => D.measurable_row i.val).prodMk
        (measurable_pi_iff.mpr fun j : Fin M => D.measurable_col j.val))
  have hΦ_perm_eq : ∀ (M : ℕ) (hNM : N ≤ M), D.π.map (Φ_perm M hNM) = D.π.map (Φ M) := by
    intro M hNM
    let σ' : Equiv.Perm (Fin M) :=
      { toFun := fun j => if h : j.val < N then ⟨(σ ⟨j.val, h⟩).val, Nat.lt_of_lt_of_le (σ ⟨j.val, h⟩).isLt hNM⟩ else j
        invFun := fun j => if h : j.val < N then ⟨(σ.symm ⟨j.val, h⟩).val, Nat.lt_of_lt_of_le (σ.symm ⟨j.val, h⟩).isLt hNM⟩ else j
        left_inv := fun j => by dsimp; by_cases h : j.val < N <;> simp [h]
        right_inv := fun j => by dsimp; by_cases h : j.val < N <;> simp [h] }
    let τ' : Equiv.Perm (Fin M) :=
      { toFun := fun j => if h : j.val < N then ⟨(τ ⟨j.val, h⟩).val, Nat.lt_of_lt_of_le (τ ⟨j.val, h⟩).isLt hNM⟩ else j
        invFun := fun j => if h : j.val < N then ⟨(τ.symm ⟨j.val, h⟩).val, Nat.lt_of_lt_of_le (τ.symm ⟨j.val, h⟩).isLt hNM⟩ else j
        left_inv := fun j => by dsimp; by_cases h : j.val < N <;> simp [h]
        right_inv := fun j => by dsimp; by_cases h : j.val < N <;> simp [h] }
    have hmeas_p : Measurable (Φ_perm M hNM) := D.measurable_iv.prodMk
      ((measurable_pi_iff.mpr fun i : Fin M => D.measurable_row _).prodMk (measurable_pi_iff.mpr fun j : Fin M => D.measurable_col _))
    ext S hS; rw [Measure.map_apply hmeas_p hS, Measure.map_apply (hΦ_meas M) hS]
    have hset : (Φ_perm M hNM) ⁻¹' S = { ω | (D.iv ω, (fun i : Fin M => D.row (σ' i).val ω), (fun j : Fin M => D.col (τ' j).val ω)) ∈ S } := by
      ext ω
      have h1 : (fun i : Fin M => D.row (extendPermNat σ i.val) ω) = (fun i : Fin M => D.row (σ' i).val ω) := by
        funext i; dsimp [extendPermNat, σ']; split_ifs <;> rfl
      have h2 : (fun j : Fin M => D.col (extendPermNat τ j.val) ω) = (fun j : Fin M => D.col (τ' j).val ω) := by
        funext j; dsimp [extendPermNat, τ']; split_ifs <;> rfl
      change (D.iv ω, (fun i : Fin M => D.row (extendPermNat σ i.val) ω), (fun j : Fin M => D.col (extendPermNat τ j.val) ω)) ∈ S ↔ _
      rw [h1, h2]; rfl
    rw [hset]; exact D.exchangeable M σ' τ' S hS
  let Seq := (ℝ × ℝ × ℝ × ℝ) × (ℕ → ℝ × α_L) × (ℕ → ℝ × α_R)
  let Ψ : D.Ω → Seq := fun ω => (D.iv ω, (fun i => D.row i ω), (fun j => D.col j ω))
  let Ψ_perm : D.Ω → Seq := fun ω =>
    (D.iv ω, (fun i => D.row (extendPermNat σ i) ω), (fun j => D.col (extendPermNat τ j) ω))
  have hΨ_meas : Measurable Ψ :=
    D.measurable_iv.prodMk ((measurable_pi_iff.mpr D.measurable_row).prodMk
      (measurable_pi_iff.mpr D.measurable_col))
  have hΨp_meas : Measurable Ψ_perm :=
    D.measurable_iv.prodMk
      ((measurable_pi_iff.mpr fun i => D.measurable_row _).prodMk
        (measurable_pi_iff.mpr fun j => D.measurable_col _))
  let proj (M : ℕ) : Seq → PackM M :=
    fun z => (z.1, (fun i : Fin M => z.2.1 i.val), (fun j : Fin M => z.2.2 j.val))
  have hproj_meas : ∀ M, Measurable (proj M) := fun _ => by fun_prop
  let Cyl : Set (Set Seq) := { A | ∃ M : ℕ, ∃ S : Set (PackM M), MeasurableSet S ∧ A = proj M ⁻¹' S }
  have hCyl_pi : IsPiSystem Cyl := by
    rintro _ ⟨M₁, S₁, hS₁, rfl⟩ _ ⟨M₂, S₂, hS₂, rfl⟩ _
    let M := max M₁ M₂
    let r₁ : PackM M → PackM M₁ := fun w =>
      (w.1, (fun i : Fin M₁ => w.2.1 ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left _ _)⟩),
        (fun j : Fin M₁ => w.2.2 ⟨j.val, lt_of_lt_of_le j.isLt (le_max_left _ _)⟩))
    let r₂ : PackM M → PackM M₂ := fun w =>
      (w.1, (fun i : Fin M₂ => w.2.1 ⟨i.val, lt_of_lt_of_le i.isLt (le_max_right _ _)⟩),
        (fun j : Fin M₂ => w.2.2 ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right _ _)⟩))
    have hr₁ : Measurable r₁ := by fun_prop
    have hr₂ : Measurable r₂ := by fun_prop
    exact ⟨M, (r₁ ⁻¹' S₁) ∩ (r₂ ⁻¹' S₂), (hr₁ hS₁).inter (hr₂ hS₂), rfl⟩
  have hCyl_gen : (inferInstance : MeasurableSpace Seq) = MeasurableSpace.generateFrom Cyl := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine sup_le ?_ ?_
      · rintro _ ⟨V, hV, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom ⟨0, Prod.fst ⁻¹' V, measurable_fst hV, rfl⟩
      · change MeasurableSpace.comap Prod.snd (_ ⊔ _) ≤ _
        rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
        refine sup_le ?_ ?_
        · change MeasurableSpace.comap _ (⨆ i, _) ≤ _
          rw [MeasurableSpace.comap_iSup]; refine iSup_le fun i => ?_
          rw [MeasurableSpace.comap_comp]; rintro _ ⟨V, hV, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨i + 1, { w : PackM (i + 1) | w.2.1 ⟨i, Nat.lt_succ_self i⟩ ∈ V },
              ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)) hV, rfl⟩
        · change MeasurableSpace.comap _ (⨆ j, _) ≤ _
          rw [MeasurableSpace.comap_iSup]; refine iSup_le fun j => ?_
          rw [MeasurableSpace.comap_comp]; rintro _ ⟨V, hV, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨j + 1, { w : PackM (j + 1) | w.2.2 ⟨j, Nat.lt_succ_self j⟩ ∈ V },
              ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)) hV, rfl⟩
    · rintro _ ⟨M, S, hS, rfl⟩; exact hproj_meas M hS
  have hΨ_eq : D.π.map Ψ_perm = D.π.map Ψ := by
    refine ext_of_generate_finite Cyl hCyl_gen hCyl_pi (fun A hA => ?_) ?_
    · rcases hA with ⟨M, S, hS, rfl⟩
      let M' := max N M
      let r : PackM M' → PackM M := fun w =>
        (w.1, (fun i : Fin M => w.2.1 ⟨i.val, lt_of_lt_of_le i.isLt (le_max_right _ _)⟩),
          (fun j : Fin M => w.2.2 ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right _ _)⟩))
      have hr : Measurable r := by fun_prop
      have hmeas_p : Measurable (Φ_perm M' (le_max_left N M)) :=
        D.measurable_iv.prodMk
          ((measurable_pi_iff.mpr fun i : Fin M' => D.measurable_row (extendPermNat σ i.val)).prodMk
            (measurable_pi_iff.mpr fun j : Fin M' => D.measurable_col (extendPermNat τ j.val)))
      have h1 : (D.π.map Ψ_perm) (proj M ⁻¹' S) = (D.π.map (Φ_perm M' (le_max_left N M))) (r ⁻¹' S) := by
        rw [Measure.map_apply hΨp_meas (hproj_meas M hS), Measure.map_apply hmeas_p (hr hS)]; rfl
      have h2 : (D.π.map Ψ) (proj M ⁻¹' S) = (D.π.map (Φ M')) (r ⁻¹' S) := by
        rw [Measure.map_apply hΨ_meas (hproj_meas M hS), Measure.map_apply (hΦ_meas M') (hr hS)]; rfl
      rw [h1, h2, hΦ_perm_eq M' (le_max_left N M)]
    · simp [Measure.map_apply hΨp_meas MeasurableSet.univ, Measure.map_apply hΨ_meas MeasurableSet.univ]
  let G : Seq → TailSpace × (Fin N → ℝ × α_L) × (Fin N → ℝ × α_R) :=
    fun z =>
      ((z.1,
        (fun p => empLim (fun i z' => (markCutSet (α := α_L) p).indicator (fun _ => (1 : ℝ)) (z'.2.1 i)) z),
        (fun q => empLim (fun j z' => (markCutSet (α := α_R) q).indicator (fun _ => (1 : ℝ)) (z'.2.2 j)) z)),
       (fun i : Fin N => z.2.1 i.val), (fun j : Fin N => z.2.2 j.val))
  have hG_meas : Measurable G :=
    (measurable_fst.prodMk
      ((measurable_pi_iff.mpr fun p => measurable_empLim fun i =>
          (measurable_const.indicator (measurableSet_markCutSet p)).comp
            ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_pi_iff.mpr fun q => measurable_empLim fun j =>
          (measurable_const.indicator (measurableSet_markCutSet q)).comp
            ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))).prodMk
      ((measurable_pi_iff.mpr fun i : Fin N =>
          (measurable_pi_apply i.val).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_pi_iff.mpr fun j : Fin N =>
          (measurable_pi_apply j.val).comp (measurable_snd.comp measurable_snd)))
  have hmap_eq : (D.π.map Ψ_perm).map G = (D.π.map Ψ).map G := by rw [hΨ_eq]
  rw [Measure.map_map hG_meas hΨp_meas, Measure.map_map hG_meas hΨ_meas] at hmap_eq
  have hcomp_p : G ∘ Ψ_perm = fun ω => (D.tailMap ω,
      (fun i : Fin N => D.row (σ i).val ω), (fun j : Fin N => D.col (τ j).val ω)) := by
    funext ω; dsimp only [Function.comp_apply, G, Ψ_perm, tailMap]
    have hL : (fun p => empLim (fun i => D.indL p (extendPermNat σ i)) ω) =
        (fun p => empLim (D.indL p) ω) :=
      funext fun p => empLim_comp_extendPermNat (D.indL p) σ ω
    have hR : (fun q => empLim (fun j => D.indR q (extendPermNat τ j)) ω) =
        (fun q => empLim (D.indR q) ω) :=
      funext fun q => empLim_comp_extendPermNat (D.indR q) τ ω
    have hpL : (fun i : Fin N => D.row (extendPermNat σ i.val) ω) =
        (fun i : Fin N => D.row (σ i).val ω) := by
      funext i; simp [extendPermNat, i.isLt]
    have hpR : (fun j : Fin N => D.col (extendPermNat τ j.val) ω) =
        (fun j : Fin N => D.col (τ j).val ω) := by
      funext j; simp [extendPermNat, j.isLt]
    exact Prod.ext (Prod.ext rfl (Prod.ext hL hR)) (Prod.ext hpL hpR)
  have hcomp_id : G ∘ Ψ = fun ω => (D.tailMap ω,
      (fun i : Fin N => D.row i.val ω), (fun j : Fin N => D.col j.val ω)) := rfl
  rwa [hcomp_p, hcomp_id] at hmap_eq

/-! ## 4. `L¹` empirical convergence and kernel evaluation on `markCutSet` -/

lemma tendsto_L1_indL (p : Option ℚ × Option ℚ) :
    Tendsto (fun n : ℕ => ∫ ω, |empAvg (D.indL p) n ω - empLim (D.indL p) ω| ∂D.π)
      atTop (𝓝 0) := by
  refine (tendsto_L1_empAvg_empLim (D.measurable_indL p) (D.indL_nonneg p) (D.indL_le_one p)
    (fun i => ?_) (fun i j hij => ?_)).2
  · let N := i + 1; let i_fin : Fin N := ⟨i, Nat.lt_succ_self i⟩; let z_fin : Fin N := ⟨0, Nat.succ_pos i⟩
    have hlaw := D.map_tail_perm_eq N (Equiv.swap z_fin i_fin) (Equiv.refl _)
    let f : TailSpace × (Fin N → ℝ × α_L) × (Fin N → ℝ × α_R) → ℝ :=
      fun w => (markCutSet p).indicator (fun _ => (1 : ℝ)) (w.2.1 z_fin) * (markCutSet p).indicator (fun _ => (1 : ℝ)) (w.2.1 z_fin)
    have hf : Measurable f :=
      (((measurable_const.indicator (measurableSet_markCutSet p)).comp ((measurable_pi_apply z_fin).comp (measurable_fst.comp measurable_snd)))).mul
        ((measurable_const.indicator (measurableSet_markCutSet p)).comp ((measurable_pi_apply z_fin).comp (measurable_fst.comp measurable_snd)))
    have hm_map : ∀ σ₀ τ₀ : Equiv.Perm (Fin N), Measurable fun ω => (D.tailMap ω, (fun k : Fin N => D.row (σ₀ k).val ω), (fun k : Fin N => D.col (τ₀ k).val ω)) :=
      fun _ _ => D.measurable_tailMap.prodMk ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk (measurable_pi_iff.mpr fun _ => D.measurable_col _))
    have h1 := congrArg (fun μ => ∫ w, f w ∂μ) hlaw
    rw [integral_map (hm_map _ _).aemeasurable hf.aestronglyMeasurable, integral_map (D.measurable_tailMap.prodMk ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk (measurable_pi_iff.mpr fun _ => D.measurable_col _))).aemeasurable hf.aestronglyMeasurable] at h1
    simpa [f, indL, Equiv.swap_apply_left, z_fin, i_fin] using h1
  · let N := max i j + 2; let z0 : Fin N := ⟨0, by omega⟩; let z1 : Fin N := ⟨1, by omega⟩
    obtain ⟨σ, hσ⟩ := extendInjToPerm (K := 2) (n := N) (by omega) (![⟨i, by omega⟩, ⟨j, by omega⟩]) (by
      intro a b hab; fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (hij (congrArg Fin.val hab))
      · exact False.elim (hij (congrArg Fin.val hab).symm)
      · rfl)
    have hσ0 : (σ z0).val = i := congrArg Fin.val (hσ 0)
    have hσ1 : (σ z1).val = j := congrArg Fin.val (hσ 1)
    have hlaw := D.map_tail_perm_eq N σ (Equiv.refl _)
    let f : TailSpace × (Fin N → ℝ × α_L) × (Fin N → ℝ × α_R) → ℝ :=
      fun w => (markCutSet p).indicator (fun _ => (1 : ℝ)) (w.2.1 z0) * (markCutSet p).indicator (fun _ => (1 : ℝ)) (w.2.1 z1)
    have hf : Measurable f :=
      ((measurable_const.indicator (measurableSet_markCutSet p)).comp ((measurable_pi_apply z0).comp (measurable_fst.comp measurable_snd))).mul
      ((measurable_const.indicator (measurableSet_markCutSet p)).comp ((measurable_pi_apply z1).comp (measurable_fst.comp measurable_snd)))
    have hm_map : ∀ σ₀ τ₀ : Equiv.Perm (Fin N), Measurable fun ω => (D.tailMap ω, (fun k : Fin N => D.row (σ₀ k).val ω), (fun k : Fin N => D.col (τ₀ k).val ω)) :=
      fun _ _ => D.measurable_tailMap.prodMk ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk (measurable_pi_iff.mpr fun _ => D.measurable_col _))
    have h1 := congrArg (fun μ => ∫ w, f w ∂μ) hlaw
    rw [integral_map (hm_map _ _).aemeasurable hf.aestronglyMeasurable, integral_map (D.measurable_tailMap.prodMk ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk (measurable_pi_iff.mpr fun _ => D.measurable_col _))).aemeasurable hf.aestronglyMeasurable] at h1
    dsimp only [f] at h1
    change ∫ ω, D.indL p (σ z0).val ω * D.indL p (σ z1).val ω ∂D.π = ∫ ω, D.indL p z0.val ω * D.indL p z1.val ω ∂D.π at h1
    rwa [hσ0, hσ1] at h1

lemma tendsto_L1_indR (q : Option ℚ × Option ℚ) :
    Tendsto (fun n : ℕ => ∫ ω, |empAvg (D.indR q) n ω - empLim (D.indR q) ω| ∂D.π)
      atTop (𝓝 0) :=
  D.symm.tendsto_L1_indL q

private lemma ae_μ_H_apply_one (p : Option ℚ × Option ℚ) :
    ∀ᵐ h ∂(D.π.map D.tailMap), D.μ_H h (markCutSet p) = ENNReal.ofReal (h.2.1 p) := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (D.μ_H.measurable_coe (measurableSet_markCutSet p)) (by fun_prop) fun T hT _ => ?_
  rw [setLIntegral_map hT (D.μ_H.measurable_coe (measurableSet_markCutSet p)) D.measurable_tailMap]
  unfold μ_H
  rw [setLIntegral_preimage_condDistrib D.measurable_tailMap (D.measurable_row 0).aemeasurable
      (measurableSet_markCutSet p) hT,
    setLIntegral_map (f := fun x : TailSpace => ENNReal.ofReal (x.2.1 p)) hT (by fun_prop)
      D.measurable_tailMap]
  let A : Set D.Ω := D.tailMap ⁻¹' T
  have hA : MeasurableSet A := D.measurable_tailMap hT
  have hint_lim : Integrable (empLim (D.indL p)) (D.π.restrict A) :=
    (integrable_of_abs_le D.π (measurable_empLim (D.measurable_indL p)) 1 fun ω => by
      rw [abs_of_nonneg (empLim_mem_Icc _ ω).1]; exact (empLim_mem_Icc _ ω).2).restrict
  have hrhs : (∫⁻ ω in A, ENNReal.ofReal (empLim (D.indL p) ω) ∂D.π) =
      ENNReal.ofReal (∫ ω in A, empLim (D.indL p) ω ∂D.π) :=
    (ofReal_integral_eq_lintegral_ofReal hint_lim
      (Eventually.of_forall fun ω => (empLim_mem_Icc _ ω).1)).symm
  change D.π (A ∩ D.row 0 ⁻¹' markCutSet p) = ∫⁻ ω in A, ENNReal.ofReal (empLim (D.indL p) ω) ∂D.π
  rw [hrhs]
  have hlhs_real : D.π (A ∩ D.row 0 ⁻¹' markCutSet p) =
      ENNReal.ofReal (∫ ω in A, D.indL p 0 ω ∂D.π) := by
    have hi : ∫ ω in A, D.indL p 0 ω ∂D.π = (D.π (A ∩ D.row 0 ⁻¹' markCutSet p)).toReal := by
      unfold indL
      have hcomp : (fun ω => (markCutSet (α := α_L) p).indicator (fun _ => (1 : ℝ)) (D.row 0 ω)) =
          (D.row 0 ⁻¹' markCutSet p).indicator (fun _ => (1 : ℝ)) := rfl
      rw [hcomp, setIntegral_indicator (D.measurable_row 0 (measurableSet_markCutSet p)),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [hi, ENNReal.ofReal_toReal (measure_ne_top D.π _)]
  rw [hlhs_real]; congr 1
  have havg_eq : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in A, D.indL p 0 ω ∂D.π = ∫ ω in A, empAvg (D.indL p) n ω ∂D.π := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
    have hterm : ∀ i : Fin n, ∫ ω in A, D.indL p i.val ω ∂D.π = ∫ ω in A, D.indL p 0 ω ∂D.π := by
      intro i; let z_fin : Fin n := ⟨0, Nat.succ_le_iff.mp hn⟩
      have hlaw := D.map_tail_perm_eq n (Equiv.swap z_fin i) (Equiv.refl _)
      let f : TailSpace × (Fin n → ℝ × α_L) × (Fin n → ℝ × α_R) → ℝ :=
        fun w => T.indicator (fun _ => (1 : ℝ)) w.1 * (markCutSet p).indicator (fun _ => (1 : ℝ)) (w.2.1 z_fin)
      have hf : Measurable f :=
        ((measurable_const.indicator hT).comp measurable_fst).mul
          ((measurable_const.indicator (measurableSet_markCutSet p)).comp ((measurable_pi_apply z_fin).comp (measurable_fst.comp measurable_snd)))
      have hm_map : ∀ σ₀ τ₀ : Equiv.Perm (Fin n), Measurable fun ω => (D.tailMap ω, (fun k : Fin n => D.row (σ₀ k).val ω), (fun k : Fin n => D.col (τ₀ k).val ω)) :=
        fun _ _ => D.measurable_tailMap.prodMk ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk (measurable_pi_iff.mpr fun _ => D.measurable_col _))
      have h1 := congrArg (fun μ => ∫ w, f w ∂μ) hlaw
      rw [integral_map (hm_map _ _).aemeasurable hf.aestronglyMeasurable, integral_map (D.measurable_tailMap.prodMk ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk (measurable_pi_iff.mpr fun _ => D.measurable_col _))).aemeasurable hf.aestronglyMeasurable] at h1
      have hrew : ∀ j : Fin n,
          (∫ ω, T.indicator (fun _ => (1 : ℝ)) (D.tailMap ω) * D.indL p j.val ω ∂D.π) =
            ∫ ω in A, D.indL p j.val ω ∂D.π := fun j => by
        rw [← integral_indicator hA]
        congr 1; funext ω; dsimp [A]; by_cases hω : D.tailMap ω ∈ T <;> simp [hω]
      dsimp [f] at h1; simp only [Equiv.swap_apply_left] at h1
      change (∫ ω, T.indicator (fun _ => (1 : ℝ)) (D.tailMap ω) * D.indL p i.val ω ∂D.π) =
        ∫ ω, T.indicator (fun _ => (1 : ℝ)) (D.tailMap ω) * D.indL p z_fin.val ω ∂D.π at h1
      rwa [hrew i, hrew z_fin] at h1
    have hexp : (fun ω => empAvg (D.indL p) n ω) =
        fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, D.indL p i.val ω := by
      funext ω; simp only [empAvg, hn0, ↓reduceIte]
      rw [← Fin.sum_univ_eq_sum_range (fun i => D.indL p i ω)]
    rw [hexp, integral_const_mul, integral_finsetSum _ fun i _ =>
      (integrable_of_abs_le D.π (D.measurable_indL p i.val) 1 fun ω => by
        rw [abs_of_nonneg (D.indL_nonneg p _ _)]; exact D.indL_le_one p _ _).restrict]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  refine tendsto_nhds_unique (f := fun n : ℕ => ∫ ω in A, empAvg (D.indL p) (n + 1) ω ∂D.π)
    (l := atTop) (tendsto_const_nhds.congr fun n => havg_eq (n + 1) (Nat.succ_pos n)) ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (D.tendsto_L1_indL p) ε hε
  refine ⟨N₀, fun n hn => ?_⟩
  have hint1 : Integrable (empAvg (D.indL p) (n + 1)) (D.π.restrict A) :=
    (integrable_of_abs_le D.π (measurable_empAvg (D.measurable_indL p) (n + 1)) 1 fun ω => by
      have hm := empAvg_mem_Icc (D.indL_nonneg p) (D.indL_le_one p) (Nat.succ_pos n) ω
      rw [abs_of_nonneg hm.1]; exact hm.2).restrict
  have hint_abs : Integrable (fun ω => |empAvg (D.indL p) (n + 1) ω - empLim (D.indL p) ω|) D.π :=
    integrable_of_abs_le D.π
      (continuous_abs.measurable.comp ((measurable_empAvg (D.measurable_indL p) (n + 1)).sub
        (measurable_empLim (D.measurable_indL p)))) 2 fun ω => by
      have hm1 := empAvg_mem_Icc (D.indL_nonneg p) (D.indL_le_one p) (Nat.succ_pos n) ω
      have hm2 := empLim_mem_Icc (D.indL p) ω
      rw [abs_abs]; exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg hm1.1, abs_of_nonneg hm2.1]; linarith [hm1.2, hm2.2])
  rw [Real.dist_eq, ← integral_sub hint1 hint_lim]
  calc |∫ ω in A, (empAvg (D.indL p) (n + 1) ω - empLim (D.indL p) ω) ∂D.π|
      ≤ ∫ ω in A, |empAvg (D.indL p) (n + 1) ω - empLim (D.indL p) ω| ∂D.π :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, |empAvg (D.indL p) (n + 1) ω - empLim (D.indL p) ω| ∂D.π :=
        setIntegral_le_integral hint_abs (Eventually.of_forall fun _ => abs_nonneg _)
    _ < ε := by
        have hd := hN₀ (n + 1) (by omega)
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hd

/-- Simultaneously for all `p, q : Option ℚ × Option ℚ`, `μ_H h (markCutSet p) = ENNReal.ofReal (h.2.1 p)`
and `ν_H h (markCutSet q) = ENNReal.ofReal (h.2.2 q)` for `(D.π.map D.tailMap)`-a.e. `h`. -/
lemma ae_kernel_apply_markCutSet :
    ∀ᵐ h ∂(D.π.map D.tailMap),
      (∀ p : Option ℚ × Option ℚ, D.μ_H h (markCutSet p) = ENNReal.ofReal (h.2.1 p)) ∧
      (∀ q : Option ℚ × Option ℚ, D.ν_H h (markCutSet q) = ENNReal.ofReal (h.2.2 q)) := by
  rw [eventually_and, ae_all_iff, ae_all_iff]
  refine ⟨fun p => D.ae_μ_H_apply_one p, fun q => ?_⟩
  let sw : TailSpace → TailSpace := fun h => ((h.1.2.2.1, h.1.2.2.2, h.1.1, h.1.2.1), h.2.2, h.2.1)
  have hsw : Measurable sw := by fun_prop
  have htail_symm : D.symm.tailMap = sw ∘ D.tailMap := rfl
  have hν_eq : D.ν_H =ᵐ[D.π.map D.tailMap] D.symm.μ_H.comap sw hsw := by
    refine condDistrib_ae_eq_of_measure_eq_compProd D.measurable_tailMap.aemeasurable
      (D.measurable_col 0).aemeasurable ?_
    ext S hS
    have hcomp := compProd_map_condDistrib (μ := D.π) (X := D.symm.tailMap) (Y := D.symm.row 0)
      D.symm.measurable_tailMap.aemeasurable (D.symm.measurable_row 0).aemeasurable
    have hmap_sw : D.π.map D.symm.tailMap = (D.π.map D.tailMap).map sw := by
      rw [htail_symm, ← Measure.map_map hsw D.measurable_tailMap]
    let swP : TailSpace × (ℝ × α_R) → TailSpace × (ℝ × α_R) := fun w => (sw w.1, w.2)
    have hswP : Measurable swP := by fun_prop
    have h1 := congrArg (fun μ => (μ.map swP) S) hcomp.symm
    rw [Measure.map_map hswP (D.symm.measurable_tailMap.prodMk (D.symm.measurable_row 0))] at h1
    have hfun : swP ∘ (fun a => (D.symm.tailMap a, D.symm.row 0 a)) =
        fun a => (D.tailMap a, D.col 0 a) := rfl
    rw [hfun] at h1
    rw [h1, Measure.map_apply hswP hS, Measure.compProd_apply (hswP hS), hmap_sw,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hswP hS)) hsw, Measure.compProd_apply hS]
    rfl
  have hae_symm : ∀ᵐ h ∂(D.π.map D.tailMap),
      D.symm.μ_H (sw h) (markCutSet q) = ENNReal.ofReal ((sw h).2.1 q) := by
    have h : ∀ᵐ h ∂(D.π.map (sw ∘ D.tailMap)),
        D.symm.μ_H h (markCutSet q) = ENNReal.ofReal (h.2.1 q) := D.symm.ae_μ_H_apply_one q
    rw [← Measure.map_map hsw D.measurable_tailMap] at h
    exact ae_of_ae_map hsw.aemeasurable h
  filter_upwards [hν_eq, hae_symm] with h h1 h2
  rw [h1, Kernel.comap_apply, h2]

end TwoListExchangeableData

end SmallParameterStandardMap.R27.Step2
