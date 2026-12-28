module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

/-!
# `R18` Step 1a: Maximal Ergodic Inequality and Sublinear `L¹` Decay (`R18` L74–75)

Pure measure-theoretic ergodic preliminaries (with targeted `Mathlib.*` imports only, avoiding
`SmallParameterStandardMap.Defs`):
1. `integral_comp_measurePreserving` and `maximal_measure_bound`: for any measure-preserving `T`
   on a finite measure space and any nonnegative `L¹` observable `h`,
   `μ { x | ∃ n, n * δ < birkhoffSum T h n x } ≤ ENNReal.ofReal ((∫ h dμ) / δ)`.
2. `ae_tendsto_div_atTop_zero_of_integrable` and `ae_tendsto_tail_sum_div_zero`: along any
   measure-preserving `T` on a finite measure space, every nonnegative `L¹` observable `f`
   satisfies `f (T^[n] x) / n → 0` and `(∑_{N - M ≤ j < N} f (T^[j] x)) / N → 0` almost everywhere.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

/-! ### 1. Maximal ergodic inequality for nonnegative `L¹` observables -/

section MaximalInequality

variable {X : Type*}

private noncomputable def excessAux (T : X → X) (h : X → ℝ) (δ : ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | n + 1, x => max 0 (h x - δ + excessAux T h δ n (T x))

private lemma excessAux_nonneg (T : X → X) (h : X → ℝ) (δ : ℝ) (n : ℕ) (x : X) :
    0 ≤ excessAux T h δ n x := by
  cases n with
  | zero => rfl
  | succ _ => exact le_max_left _ _

private lemma excessAux_succ_mono (T : X → X) (h : X → ℝ) (δ : ℝ) (n : ℕ) (x : X) :
    excessAux T h δ n x ≤ excessAux T h δ (n + 1) x := by
  induction n generalizing x with
  | zero => exact excessAux_nonneg T h δ 1 x
  | succ n ih => exact max_le_max le_rfl (add_le_add le_rfl (ih (T x)))

private lemma excessAux_mono (T : X → X) (h : X → ℝ) (δ : ℝ) (x : X) :
    Monotone (fun n => excessAux T h δ n x) :=
  monotone_nat_of_le_succ (fun n => excessAux_succ_mono T h δ n x)

private lemma birkhoffSum_sub_le_excessAux (T : X → X) (h : X → ℝ) (δ : ℝ) (n : ℕ) (x : X) :
    birkhoffSum T h n x - (n : ℝ) * δ ≤ excessAux T h δ n x := by
  induction n generalizing x with
  | zero => simp [birkhoffSum, excessAux]
  | succ n ih =>
    rw [birkhoffSum_succ_apply']
    have hm : h x - δ + excessAux T h δ n (T x) ≤ excessAux T h δ (n + 1) x := le_max_right _ _
    have hi := ih (T x)
    push_cast
    linarith

private lemma excessAux_account (T : X → X) (h : X → ℝ) (δ : ℝ)
    (hh : ∀ x, 0 ≤ h x) (n : ℕ) (x : X) :
    (if 0 < excessAux T h δ (n + 1) x then δ else 0) ≤
      h x + excessAux T h δ (n + 1) (T x) - excessAux T h δ (n + 1) x := by
  split_ifs with hp
  · have he : excessAux T h δ (n + 1) x = h x - δ + excessAux T h δ n (T x) := by
      apply max_eq_right
      change 0 < max 0 (h x - δ + excessAux T h δ n (T x)) at hp
      exact ((lt_max_iff.mp hp).resolve_left (lt_irrefl 0)).le
    rw [he]
    linarith [excessAux_succ_mono T h δ n (T x)]
  · have he : excessAux T h δ (n + 1) x = 0 :=
      le_antisymm (not_lt.mp hp) (excessAux_nonneg T h δ _ x)
    rw [he]
    linarith [hh x, excessAux_nonneg T h δ (n + 1) (T x)]

private lemma measurable_excessAux [MeasurableSpace X] {T : X → X} {h : X → ℝ} {δ : ℝ}
    (hT : Measurable T) (hh : Measurable h) (n : ℕ) :
    Measurable (excessAux T h δ n) := by
  induction n with
  | zero => exact measurable_const
  | succ _ ih => exact measurable_const.max ((hh.sub measurable_const).add (ih.comp hT))

private lemma integrable_excessAux [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {h : X → ℝ} {δ : ℝ}
    (hT : MeasurePreserving T μ μ) (hh : Integrable h μ) (n : ℕ) :
    Integrable (excessAux T h δ n) μ := by
  induction n with
  | zero => exact integrable_const 0
  | succ _ ih =>
    exact (integrable_const (0 : ℝ)).sup
      ((hh.sub (integrable_const δ)).add (hT.integrable_comp_of_integrable ih))

lemma integral_comp_measurePreserving [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    (∫ x, g (T x) ∂μ) = ∫ x, g x ∂μ := by
  have hg' : AEStronglyMeasurable g (Measure.map T μ) := by rwa [hT.map_eq]
  simpa only [hT.map_eq] using (integral_map hT.measurable.aemeasurable hg').symm

/-- Maximal ergodic inequality for a nonnegative integrable function `h` (`R18` L75). -/
theorem maximal_measure_bound [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {h : X → ℝ}
    (hm : Measurable h) (hi : Integrable h μ) (h0 : ∀ x, 0 ≤ h x) {δ : ℝ} (hδ : 0 < δ) :
    μ { x | ∃ n : ℕ, (n : ℝ) * δ < birkhoffSum T h n x } ≤
      ENNReal.ofReal ((∫ x, h x ∂μ) / δ) := by
  have hn_bound : ∀ n : ℕ,
      μ { x | 0 < excessAux T h δ n x } ≤ ENNReal.ofReal ((∫ x, h x ∂μ) / δ) := by
    intro n
    cases n with
    | zero => simp [excessAux]
    | succ n =>
      let s : Set X := { x | 0 < excessAux T h δ (n + 1) x }
      have hs : MeasurableSet s :=
        measurableSet_lt measurable_const (measurable_excessAux hT.measurable hm _)
      have he := integrable_excessAux (δ := δ) hT hi (n + 1)
      have heT : Integrable (fun x => excessAux T h δ (n + 1) (T x)) μ :=
        hT.integrable_comp_of_integrable he
      have hb : (∫ x, s.indicator (fun _ => δ) x ∂μ) ≤
          ∫ x, h x + excessAux T h δ (n + 1) (T x) - excessAux T h δ (n + 1) x ∂μ := by
        apply integral_mono ((integrable_const δ).indicator hs) ((hi.add heT).sub he)
        intro x
        simpa only [Set.indicator, s, Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply] using
          excessAux_account T h δ h0 n x
      have hsub := integral_sub (hi.add heT) he
      have hadd := integral_add hi heT
      simp only [Pi.add_apply] at hsub hadd
      rw [integral_indicator_const δ hs, hsub, hadd,
        integral_comp_measurePreserving hT he.aestronglyMeasurable] at hb
      have hb' : (μ s).toReal ≤ (∫ x, h x ∂μ) / δ := by
        rw [le_div_iff₀ hδ]
        simpa only [Measure.real, smul_eq_mul, add_sub_cancel_right] using hb
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ s)]
      exact ENNReal.ofReal_le_ofReal hb'
  have hsub : { x | ∃ n : ℕ, (n : ℝ) * δ < birkhoffSum T h n x } ⊆
      ⋃ n : ℕ, { x | 0 < excessAux T h δ n x } := by
    rintro x ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n,
      lt_of_lt_of_le (sub_pos.mpr hn) (birkhoffSum_sub_le_excessAux T h δ n x)⟩
  refine (measure_mono hsub).trans ?_
  have hm_set : Monotone (fun n : ℕ => { x | 0 < excessAux T h δ n x }) := fun _ _ hmn _ hx =>
    lt_of_lt_of_le hx (excessAux_mono T h δ _ hmn)
  rw [hm_set.measure_iUnion]
  exact iSup_le hn_bound

end MaximalInequality

/-! ### 2. Sublinear decay `f(T^n x) / n → 0` a.e. for `L¹` observables -/

section SublinearDecay

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Along any measure-preserving map `T`, every nonnegative `L¹` observable satisfies
`f (T^[n] x) / n → 0` almost everywhere. -/
theorem ae_tendsto_div_atTop_zero_of_integrable {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => f (T^[n] x) / (n : ℝ)) atTop (𝓝 0) := by
  have heps : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, f (T^[n + 1] x) < ε * ((n + 1 : ℕ) : ℝ) := by
    intro ε hε
    let E (n : ℕ) : Set X := { x | ε * ((n + 1 : ℕ) : ℝ) ≤ f (T^[n + 1] x) }
    let A (n : ℕ) : Set X := { y | ε * ((n + 1 : ℕ) : ℝ) ≤ f y }
    have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun _ => measurableSet_le measurable_const hm
    have hEA_eq : ∀ n : ℕ, μ (E n) = μ (A n) := fun n =>
      (hT.iterate (n + 1)).measure_preimage (hA_meas n).nullMeasurableSet
    have hsum_le : ∀ K : ℕ,
        (∑ n ∈ Finset.range K, μ (E n)) ≤ ENNReal.ofReal ((∫ y, f y ∂μ) / ε) := by
      intro K
      simp_rw [hEA_eq]
      have hfin : ∀ n : ℕ, μ (A n) ≠ ⊤ := fun n => measure_ne_top μ (A n)
      have hpt : ∀ y : X,
          (∑ n ∈ Finset.range K, (A n).indicator (fun _ => (1 : ℝ)) y) ≤ f y / ε := by
        intro y
        let M : ℕ := Nat.floor (f y / ε)
        have hdiv_nn : 0 ≤ f y / ε := div_nonneg (hf0 y) hε.le
        let S_act : Finset ℕ := (Finset.range K).filter (fun n => y ∈ A n)
        have hsum_card : (∑ n ∈ Finset.range K, (A n).indicator (fun _ => (1 : ℝ)) y) =
            (S_act.card : ℝ) := by
          rw [Finset.sum_indicator_eq_sum_filter]
          simp [S_act]
        have hsub_M : S_act ⊆ Finset.range M := by
          intro n hn
          rw [Finset.mem_filter] at hn
          rw [Finset.mem_range]
          have hle_div : ((n + 1 : ℕ) : ℝ) ≤ f y / ε := (le_div_iff₀' hε).mpr hn.2
          have hle_M : n + 1 ≤ M := Nat.le_floor hle_div
          omega
        rw [hsum_card]
        calc (S_act.card : ℝ) ≤ ((Finset.range M).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub_M
          _ = (M : ℝ) := by simp
          _ ≤ f y / ε := Nat.floor_le hdiv_nn
      have hint_sum :
          (∑ n ∈ Finset.range K, (μ (A n)).toReal) ≤ (∫ y, f y ∂μ) / ε := by
        have h1 : (∑ n ∈ Finset.range K, (μ (A n)).toReal) =
            ∫ y, (∑ n ∈ Finset.range K, (A n).indicator (fun _ => (1 : ℝ)) y) ∂μ := by
          rw [integral_finsetSum (Finset.range K)
            (f := fun n y => (A n).indicator (fun _ => (1 : ℝ)) y)
            (fun n _ => (integrable_const (1 : ℝ)).indicator (hA_meas n))]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [integral_indicator_const (1 : ℝ) (hA_meas n), Measure.real, smul_eq_mul, mul_one]
        rw [h1, ← integral_div ε f]
        exact integral_mono
          (integrable_finsetSum (Finset.range K)
            (f := fun n y => (A n).indicator (fun _ => (1 : ℝ)) y)
            (fun n _ => (integrable_const (1 : ℝ)).indicator (hA_meas n)))
          (hfi.div_const ε) hpt
      calc (∑ n ∈ Finset.range K, μ (A n))
          = ∑ n ∈ Finset.range K, ENNReal.ofReal (μ (A n)).toReal :=
            Finset.sum_congr rfl (fun n _ => (ENNReal.ofReal_toReal (hfin n)).symm)
        _ = ENNReal.ofReal (∑ n ∈ Finset.range K, (μ (A n)).toReal) :=
            (ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)).symm
        _ ≤ ENNReal.ofReal ((∫ y, f y ∂μ) / ε) := ENNReal.ofReal_le_ofReal hint_sum
    have htsum_ne_top : (∑' n : ℕ, μ (E n)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ENNReal.tsum_le_of_sum_range_le hsum_le)
    filter_upwards [ae_eventually_notMem htsum_ne_top] with x hx
    exact hx.mono fun n hn => not_le.mp hn
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ,
      ∀ᶠ n : ℕ in atTop, f (T^[n + 1] x) < ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) :=
    ae_all_iff.mpr fun _ => heps _ (by positivity)
  filter_upwards [hall] with x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk_lt : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hk' := (div_lt_iff₀ hε).mp hk
    push_cast
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx k)
  refine ⟨N₀ + 1, fun n hn => ?_⟩
  have hn_pos : 1 ≤ n := by omega
  have hpred : N₀ ≤ n - 1 := by omega
  have hlt := hN₀ (n - 1) hpred
  rw [Nat.sub_add_cancel hn_pos] at hlt
  have hdiv_nn : 0 ≤ f (T^[n] x) / (n : ℝ) := div_nonneg (hf0 _) (Nat.cast_nonneg n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nn, div_lt_iff₀ (by positivity)]
  exact lt_trans hlt (mul_lt_mul_of_pos_right hk_lt (by positivity))

/-- At any fixed window size `M : ℕ`, the normalized tail sum `(∑_{N - M ≤ j < N} f (T^j x)) / N`
tends to `0` almost everywhere (`R18` L74). -/
theorem ae_tendsto_tail_sum_div_zero {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f μ) (M : ℕ) :
    ∀ᵐ x ∂μ,
      Tendsto (fun N : ℕ => (∑ j ∈ Finset.Ico (N - M) N, f (T^[j] x)) / (N : ℝ))
        atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_div_atTop_zero_of_integrable hT hm hf0 hfi] with x hx
  have hterm : ∀ r : ℕ,
      Tendsto (fun N : ℕ => f (T^[N - 1 - r] x) / (N : ℝ)) atTop (𝓝 0) := by
    intro r
    have hshift : Tendsto (fun N : ℕ => f (T^[N - 1 - r] x) / ((N - 1 - r : ℕ) : ℝ))
        atTop (𝓝 0) :=
      hx.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
        (fun b => ⟨b + 1 + r, by omega⟩))
    refine squeeze_zero' (Eventually.of_forall fun N => div_nonneg (hf0 _) (Nat.cast_nonneg N))
      ?_ hshift
    filter_upwards [eventually_ge_atTop (r + 2)] with N hN
    have hm_pos : (0 : ℝ) < ((N - 1 - r : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N - 1 - r by omega)
    have hm_le : ((N - 1 - r : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show N - 1 - r ≤ N by omega)
    exact div_le_div_of_nonneg_left (hf0 _) hm_pos hm_le
  have hsum_r : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range M, (f (T^[N - 1 - r] x) / (N : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range M) fun r _ => hterm r
  refine hsum_r.congr' ?_
  filter_upwards [eventually_ge_atTop (M + 1)] with N hN
  rw [← Finset.sum_div]
  congr 1
  refine Finset.sum_bij (fun r _ => N - 1 - r) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_Ico]
    omega
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_range] at hr₁ hr₂
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    refine ⟨N - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩

end SublinearDecay

end SmallParameterStandardMap.TwoPeak.R18
