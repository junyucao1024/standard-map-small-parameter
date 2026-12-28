module

public import SmallParameterStandardMap.Convergence.R27.Step2a_TailKernels

@[expose] public section

/-!
# `R27` / `R25` Stage 2b: Two-List de Finetti Finite-Tuple Product Disintegration

Proves `TwoListExchangeableData.disintegrate_fin` (`R25` Proof L76) on top of `Step2a_TailKernels`
using only targeted `Mathlib.*` imports (no `SmallParameterStandardMap.Defs`): conditional on `D.tailMap`, any
finite prefix of `K_L` rows and `K_R` columns has conditional law
`kernelPiFin D.μ_H K_L ×ₖ kernelPiFin D.ν_H K_R`.
-/

set_option autoImplicit false

namespace SmallParameterStandardMap.R27.Step2

open Filter Finset MeasureTheory ProbabilityTheory Set SmallParameterStandardMap.R27.Step1
open scoped BigOperators Topology ENNReal ProbabilityTheory

private lemma finset_prod_mem_Icc {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ k ∈ s, u k ∈ Set.Icc (0 : ℝ) 1) : (∏ k ∈ s, u k) ∈ Set.Icc (0 : ℝ) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      rw [Finset.prod_insert ha]
      have ha' := hu a (Finset.mem_insert_self a s')
      have hs' := ih fun k hk => hu k (Finset.mem_insert_of_mem hk)
      exact ⟨mul_nonneg ha'.1 hs'.1, (mul_le_mul ha'.2 hs'.2 hs'.1 zero_le_one).trans_eq (mul_one 1)⟩

namespace TwoListExchangeableData

variable {α_L α_R : Type*}
  [MeasurableSpace α_L] [StandardBorelSpace α_L] [Nonempty α_L]
  [MeasurableSpace α_R] [StandardBorelSpace α_R] [Nonempty α_R]
  (D : TwoListExchangeableData α_L α_R)

/-- Conditional on `D.tailMap`, the first `K_L` rows and first `K_R` columns are independent i.i.d.
draws from `D.μ_H` and `D.ν_H`. -/
theorem disintegrate_fin (K_L K_R : ℕ) :
    D.π.map (fun ω => (D.tailMap ω,
      (fun i : Fin K_L => D.row i.val ω),
      (fun j : Fin K_R => D.col j.val ω))) =
    (D.π.map D.tailMap) ⊗ₘ (kernelPiFin D.μ_H K_L ×ₖ kernelPiFin D.ν_H K_R) := by
  let Φ : D.Ω → TailSpace × (Fin K_L → ℝ × α_L) × (Fin K_R → ℝ × α_R) :=
    fun ω => (D.tailMap ω, (fun i : Fin K_L => D.row i.val ω), (fun j : Fin K_R => D.col j.val ω))
  have hΦ : Measurable Φ :=
    D.measurable_tailMap.prodMk
      ((measurable_pi_iff.mpr fun i : Fin K_L => D.measurable_row i.val).prodMk
        (measurable_pi_iff.mpr fun j : Fin K_R => D.measurable_col j.val))
  let CL := piBoxSet (Set.range (markCutSet (α := α_L))) K_L
  let CR := piBoxSet (Set.range (markCutSet (α := α_R))) K_R
  have hunivL : Set.univ ∈ Set.range (markCutSet (α := α_L)) := ⟨(none, none), markCutSet_none_none⟩
  have hunivR : Set.univ ∈ Set.range (markCutSet (α := α_R)) := ⟨(none, none), markCutSet_none_none⟩
  let BoxLR : Set (Set ((Fin K_L → ℝ × α_L) × (Fin K_R → ℝ × α_R))) := Set.image2 (· ×ˢ ·) CL CR
  have hBox_pi : IsPiSystem BoxLR := by
    rintro _ ⟨b₁, hb₁, c₁, hc₁, rfl⟩ _ ⟨b₂, hb₂, c₂, hc₂, rfl⟩ ⟨⟨x, y⟩, h₁, h₂⟩
    rw [Set.prod_inter_prod]
    exact ⟨_, isPiSystem_piBoxSet isPiSystem_range_markCutSet K_L _ hb₁ _ hb₂ ⟨x, h₁.1, h₂.1⟩,
      _, isPiSystem_piBoxSet isPiSystem_range_markCutSet K_R _ hc₁ _ hc₂ ⟨y, h₁.2, h₂.2⟩, rfl⟩
  have hBox_gen : MeasurableSpace.generateFrom BoxLR = Prod.instMeasurableSpace :=
    generateFrom_eq_prod (generateFrom_piBoxSet hunivL generateFrom_range_markCutSet K_L)
      (generateFrom_piBoxSet hunivR generateFrom_range_markCutSet K_R)
      (isCountablySpanning_piBoxSet hunivL K_L) (isCountablySpanning_piBoxSet hunivR K_R)
  have hBox_span : IsCountablySpanning BoxLR :=
    ⟨fun _ => Set.univ,
      fun _ => ⟨_, univ_mem_piBoxSet hunivL K_L, _, univ_mem_piBoxSet hunivR K_R, Set.univ_prod_univ⟩,
      Set.iUnion_const _⟩
  let Cyl : Set (Set (TailSpace × (Fin K_L → ℝ × α_L) × (Fin K_R → ℝ × α_R))) :=
    Set.image2 (· ×ˢ ·) { T : Set TailSpace | MeasurableSet T } BoxLR
  have hCyl_pi : IsPiSystem Cyl := by
    rintro _ ⟨T₁, hT₁, B₁, hB₁, rfl⟩ _ ⟨T₂, hT₂, B₂, hB₂, rfl⟩ ⟨⟨_, z⟩, h₁, h₂⟩
    have hT₁' : MeasurableSet T₁ := hT₁; have hT₂' : MeasurableSet T₂ := hT₂
    rw [Set.prod_inter_prod]
    exact ⟨T₁ ∩ T₂, hT₁'.inter hT₂', B₁ ∩ B₂, hBox_pi _ hB₁ _ hB₂ ⟨z, h₁.2, h₂.2⟩, rfl⟩
  have hCyl_gen : (Prod.instMeasurableSpace :
      MeasurableSpace (TailSpace × (Fin K_L → ℝ × α_L) × (Fin K_R → ℝ × α_R))) =
      MeasurableSpace.generateFrom Cyl :=
    (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet hBox_gen
      ⟨fun _ => Set.univ, fun _ => MeasurableSet.univ, Set.iUnion_const _⟩ hBox_span).symm
  have : IsProbabilityMeasure (D.π.map D.tailMap) :=
    ⟨by rw [Measure.map_apply D.measurable_tailMap MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (D.π.map Φ) :=
    ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ]; simp⟩
  refine ext_of_generate_finite Cyl hCyl_gen hCyl_pi (fun S hS => ?_) ?_
  · rcases hS with ⟨T, hT_mem, _, ⟨BL, ⟨tL, htL, rfl⟩, BR, ⟨tR, htR, rfl⟩, rfl⟩, rfl⟩
    have hT : MeasurableSet T := hT_mem
    choose p hp using fun i => htL i
    choose q hq using fun j => htR j
    have hp' : tL = fun i => markCutSet (p i) := funext fun i => (hp i).symm
    have hq' : tR = fun j => markCutSet (q j) := funext fun j => (hq j).symm
    subst hp'; subst hq'
    have hBL_meas : MeasurableSet (Set.univ.pi fun i : Fin K_L => markCutSet (α := α_L) (p i)) :=
      MeasurableSet.univ_pi fun i => measurableSet_markCutSet (p i)
    have hBR_meas : MeasurableSet (Set.univ.pi fun j : Fin K_R => markCutSet (α := α_R) (q j)) :=
      MeasurableSet.univ_pi fun j => measurableSet_markCutSet (q j)
    let indT : D.Ω → ℝ := fun ω => T.indicator (fun _ => (1 : ℝ)) (D.tailMap ω)
    have hindT_meas : Measurable indT := (measurable_const.indicator hT).comp D.measurable_tailMap
    have hindT_Icc : ∀ ω, indT ω ∈ Set.Icc (0 : ℝ) 1 := fun ω =>
      ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) _, Set.indicator_le_self' (fun _ _ => zero_le_one) _⟩
    let g_rhs : D.Ω → ℝ := fun ω =>
      indT ω * ((∏ i : Fin K_L, empLim (D.indL (p i)) ω) * (∏ j : Fin K_R, empLim (D.indR (q j)) ω))
    have hg_rhs_meas : Measurable g_rhs :=
      hindT_meas.mul ((Finset.measurable_prod _ fun i _ => measurable_empLim (D.measurable_indL (p i))).mul
        (Finset.measurable_prod _ fun j _ => measurable_empLim (D.measurable_indR (q j))))
    have hg_rhs_Icc : ∀ ω, g_rhs ω ∈ Set.Icc (0 : ℝ) 1 := fun ω => by
      have h1 := finset_prod_mem_Icc Finset.univ (fun i : Fin K_L => empLim (D.indL (p i)) ω)
        (fun i _ => empLim_mem_Icc (D.indL (p i)) ω)
      have h2 := finset_prod_mem_Icc Finset.univ (fun j : Fin K_R => empLim (D.indR (q j)) ω)
        (fun j _ => empLim_mem_Icc (D.indR (q j)) ω)
      have h12 : (∏ i : Fin K_L, empLim (D.indL (p i)) ω) * (∏ j : Fin K_R, empLim (D.indR (q j)) ω) ∈
          Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1)⟩
      exact ⟨mul_nonneg (hindT_Icc ω).1 h12.1,
        (mul_le_mul (hindT_Icc ω).2 h12.2 h12.1 zero_le_one).trans_eq (mul_one 1)⟩
    have hrhs : ((D.π.map D.tailMap) ⊗ₘ (kernelPiFin D.μ_H K_L ×ₖ kernelPiFin D.ν_H K_R))
        (T ×ˢ ((Set.univ.pi fun i => markCutSet (p i)) ×ˢ (Set.univ.pi fun j => markCutSet (q j)))) =
        ENNReal.ofReal (∫ ω, g_rhs ω ∂D.π) := by
      rw [Measure.compProd_apply_prod hT (hBL_meas.prod hBR_meas)]
      have hker : ∀ h : TailSpace,
          ((kernelPiFin D.μ_H K_L ×ₖ kernelPiFin D.ν_H K_R) h)
            ((Set.univ.pi fun i => markCutSet (p i)) ×ˢ (Set.univ.pi fun j => markCutSet (q j))) =
          (∏ i : Fin K_L, D.μ_H h (markCutSet (p i))) *
            (∏ j : Fin K_R, D.ν_H h (markCutSet (q j))) := fun h => by
        rw [Kernel.prod_apply_prod,
          kernelPiFin_apply_pi D.μ_H K_L h _ (fun i => measurableSet_markCutSet (p i)),
          kernelPiFin_apply_pi D.ν_H K_R h _ (fun j => measurableSet_markCutSet (q j))]
      simp_rw [hker]
      have hm_ker : Measurable (fun h : TailSpace =>
          (∏ i : Fin K_L, D.μ_H h (markCutSet (p i))) *
            (∏ j : Fin K_R, D.ν_H h (markCutSet (q j)))) :=
        (Finset.measurable_prod _ fun i _ => D.μ_H.measurable_coe (measurableSet_markCutSet (p i))).mul
          (Finset.measurable_prod _ fun j _ => D.ν_H.measurable_coe (measurableSet_markCutSet (q j)))
      rw [setLIntegral_map hT hm_ker D.measurable_tailMap]
      have hae_pull : ∀ᵐ ω ∂D.π.restrict (D.tailMap ⁻¹' T),
          (∏ i : Fin K_L, D.μ_H (D.tailMap ω) (markCutSet (p i))) *
            (∏ j : Fin K_R, D.ν_H (D.tailMap ω) (markCutSet (q j))) =
          ENNReal.ofReal ((∏ i : Fin K_L, empLim (D.indL (p i)) ω) *
            (∏ j : Fin K_R, empLim (D.indR (q j)) ω)) := by
        filter_upwards [ae_restrict_of_ae (ae_of_ae_map D.measurable_tailMap.aemeasurable
          D.ae_kernel_apply_markCutSet)] with ω ⟨hL, hR⟩
        simp_rw [hL, hR]; dsimp only [tailMap]
        rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (empLim_mem_Icc _ ω).1),
          ENNReal.ofReal_prod_of_nonneg (fun i _ => (empLim_mem_Icc _ ω).1),
          ENNReal.ofReal_prod_of_nonneg (fun j _ => (empLim_mem_Icc _ ω).1)]
      rw [lintegral_congr_ae hae_pull]
      have hm_prod : Measurable (fun ω : D.Ω =>
          (∏ i : Fin K_L, empLim (D.indL (p i)) ω) * (∏ j : Fin K_R, empLim (D.indR (q j)) ω)) :=
        (Finset.measurable_prod _ fun i _ => measurable_empLim (D.measurable_indL (p i))).mul
          (Finset.measurable_prod _ fun j _ => measurable_empLim (D.measurable_indR (q j)))
      have hint_prod : Integrable (fun ω : D.Ω =>
          (∏ i : Fin K_L, empLim (D.indL (p i)) ω) * (∏ j : Fin K_R, empLim (D.indR (q j)) ω))
          (D.π.restrict (D.tailMap ⁻¹' T)) :=
        (integrable_of_abs_le D.π hm_prod 1 fun ω => by
          have h1 := finset_prod_mem_Icc Finset.univ (fun i : Fin K_L => empLim (D.indL (p i)) ω)
            (fun i _ => empLim_mem_Icc (D.indL (p i)) ω)
          have h2 := finset_prod_mem_Icc Finset.univ (fun j : Fin K_R => empLim (D.indR (q j)) ω)
            (fun j _ => empLim_mem_Icc (D.indR (q j)) ω)
          rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
          exact (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1)).restrict
      rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (Eventually.of_forall fun ω =>
        mul_nonneg (Finset.prod_nonneg fun i _ => (empLim_mem_Icc _ ω).1)
          (Finset.prod_nonneg fun j _ => (empLim_mem_Icc _ ω).1))]
      congr 1; rw [← integral_indicator (D.measurable_tailMap hT)]
      congr 1; funext ω; dsimp [g_rhs, indT]; by_cases hω : D.tailMap ω ∈ T <;> simp [hω]
    let g_lhs : D.Ω → ℝ := fun ω =>
      indT ω * ((∏ i : Fin K_L, D.indL (p i) i.val ω) * (∏ j : Fin K_R, D.indR (q j) j.val ω))
    have hlhs : (D.π.map Φ)
        (T ×ˢ ((Set.univ.pi fun i => markCutSet (p i)) ×ˢ (Set.univ.pi fun j => markCutSet (q j)))) =
        ENNReal.ofReal (∫ ω, g_lhs ω ∂D.π) := by
      let Ev : Set D.Ω := Φ ⁻¹' (T ×ˢ ((Set.univ.pi fun i => markCutSet (p i)) ×ˢ
        (Set.univ.pi fun j => markCutSet (q j))))
      have hEv_meas : MeasurableSet Ev := hΦ (hT.prod (hBL_meas.prod hBR_meas))
      rw [Measure.map_apply hΦ (hT.prod (hBL_meas.prod hBR_meas))]
      have hind_eq : g_lhs = Ev.indicator (fun _ => (1 : ℝ)) := by
        funext ω; dsimp only [g_lhs, indT, indL, indR]
        by_cases h1 : D.tailMap ω ∈ T
        · by_cases h2 : ∀ i : Fin K_L, D.row i.val ω ∈ markCutSet (p i)
          · by_cases h3 : ∀ j : Fin K_R, D.col j.val ω ∈ markCutSet (q j)
            · have hm : ω ∈ Ev := ⟨h1, fun i _ => h2 i, fun j _ => h3 j⟩
              rw [Set.indicator_of_mem h1, Set.indicator_of_mem hm]
              simp_rw [Set.indicator_of_mem (h2 _), Set.indicator_of_mem (h3 _)]; simp
            · push Not at h3; obtain ⟨j₀, hj₀⟩ := h3
              have hnm : ω ∉ Ev := fun h => hj₀ (h.2.2 j₀ trivial)
              have hz : (markCutSet (q j₀)).indicator (fun _ => (1 : ℝ)) (D.col j₀.val ω) = 0 :=
                Set.indicator_of_notMem hj₀ _
              rw [Set.indicator_of_notMem hnm, Finset.prod_eq_zero (Finset.mem_univ j₀) hz]; ring
          · push Not at h2; obtain ⟨i₀, hi₀⟩ := h2
            have hnm : ω ∉ Ev := fun h => hi₀ (h.2.1 i₀ trivial)
            have hz : (markCutSet (p i₀)).indicator (fun _ => (1 : ℝ)) (D.row i₀.val ω) = 0 :=
              Set.indicator_of_notMem hi₀ _
            rw [Set.indicator_of_notMem hnm, Finset.prod_eq_zero (Finset.mem_univ i₀) hz]; ring
        · have hnm : ω ∉ Ev := fun h => h1 h.1
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hnm]; ring
      rw [hind_eq, integral_indicator_const _ hEv_meas, smul_eq_mul, mul_one, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top D.π _)]
    rw [hlhs, hrhs]; congr 1
    let g_avg (n : ℕ) (ω : D.Ω) : ℝ :=
      indT ω * ((∏ i : Fin K_L, empAvg (D.indL (p i)) n ω) *
        (∏ j : Fin K_R, empAvg (D.indR (q j)) n ω))
    let N_base : ℕ := max K_L K_R + 1
    refine tendsto_nhds_unique (f := fun m : ℕ => ∫ ω, g_avg (m + N_base) ω ∂D.π) (l := atTop) ?_ ?_
    · rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (((K_L : ℝ) ^ 2 + (K_R : ℝ) ^ 2 + 1) / ε)
      refine ⟨M₀, fun m hm => ?_⟩
      let n := m + N_base
      have hn1 : 1 ≤ n := by dsimp [n, N_base]; omega
      have hnKL : K_L ≤ n := by dsimp [n, N_base]; omega
      have hnKR : K_R ≤ n := by dsimp [n, N_base]; omega
      have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
      let term (f : Fin K_L → Fin n) (g : Fin K_R → Fin n) (ω : D.Ω) : ℝ :=
        indT ω * ((∏ i : Fin K_L, D.indL (p i) (f i).val ω) *
          (∏ j : Fin K_R, D.indR (q j) (g j).val ω))
      have hterm_meas : ∀ f g, Measurable (term f g) := fun f g =>
        hindT_meas.mul ((Finset.measurable_prod _ fun i _ => D.measurable_indL (p i) (f i).val).mul
          (Finset.measurable_prod _ fun j _ => D.measurable_indR (q j) (g j).val))
      have hterm_Icc : ∀ f g ω, term f g ω ∈ Set.Icc (0 : ℝ) 1 := fun f g ω => by
        have h1 := finset_prod_mem_Icc Finset.univ (fun i : Fin K_L => D.indL (p i) (f i).val ω)
          (fun i _ => ⟨D.indL_nonneg (p i) _ ω, D.indL_le_one (p i) _ ω⟩)
        have h2 := finset_prod_mem_Icc Finset.univ (fun j : Fin K_R => D.indR (q j) (g j).val ω)
          (fun j _ => ⟨D.indR_nonneg (q j) _ ω, D.indR_le_one (q j) _ ω⟩)
        have h12 : (∏ i : Fin K_L, D.indL (p i) (f i).val ω) *
            (∏ j : Fin K_R, D.indR (q j) (g j).val ω) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1)⟩
        exact ⟨mul_nonneg (hindT_Icc ω).1 h12.1,
          (mul_le_mul (hindT_Icc ω).2 h12.2 h12.1 zero_le_one).trans_eq (mul_one 1)⟩
      have hexp_avg : g_avg n = fun ω => (((n : ℝ) ^ K_L)⁻¹ * ((n : ℝ) ^ K_R)⁻¹) *
          ∑ f : Fin K_L → Fin n, ∑ g : Fin K_R → Fin n, term f g ω := by
        funext ω; dsimp [g_avg, term]
        have hL_sum : (∏ i : Fin K_L, empAvg (D.indL (p i)) n ω) =
            ((n : ℝ) ^ K_L)⁻¹ * ∑ f : Fin K_L → Fin n, ∏ i : Fin K_L, D.indL (p i) (f i).val ω := by
          have he : ∀ i : Fin K_L, empAvg (D.indL (p i)) n ω =
              (n : ℝ)⁻¹ * ∑ a : Fin n, D.indL (p i) a.val ω := fun i => by
            simp only [empAvg, hn0, ↓reduceIte]
            rw [← Fin.sum_univ_eq_sum_range (fun k => D.indL (p i) k ω)]
          simp_rw [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, inv_pow, Fintype.prod_sum]
        have hR_sum : (∏ j : Fin K_R, empAvg (D.indR (q j)) n ω) =
            ((n : ℝ) ^ K_R)⁻¹ * ∑ g : Fin K_R → Fin n, ∏ j : Fin K_R, D.indR (q j) (g j).val ω := by
          have he : ∀ j : Fin K_R, empAvg (D.indR (q j)) n ω =
              (n : ℝ)⁻¹ * ∑ b : Fin n, D.indR (q j) b.val ω := fun j => by
            simp only [empAvg, hn0, ↓reduceIte]
            rw [← Fin.sum_univ_eq_sum_range (fun k => D.indR (q j) k ω)]
          simp_rw [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, inv_pow, Fintype.prod_sum]
        rw [hL_sum, hR_sum]
        have hmul : indT ω * ((((n : ℝ) ^ K_L)⁻¹ *
              ∑ f : Fin K_L → Fin n, ∏ i : Fin K_L, D.indL (p i) (f i).val ω) *
            (((n : ℝ) ^ K_R)⁻¹ *
              ∑ g : Fin K_R → Fin n, ∏ j : Fin K_R, D.indR (q j) (g j).val ω)) =
            (((n : ℝ) ^ K_L)⁻¹ * ((n : ℝ) ^ K_R)⁻¹) *
              (indT ω * ((∑ f : Fin K_L → Fin n, ∏ i : Fin K_L, D.indL (p i) (f i).val ω) *
                ∑ g : Fin K_R → Fin n, ∏ j : Fin K_R, D.indR (q j) (g j).val ω)) := by ring
        rw [hmul]; congr 1; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      have hint_term : ∀ f g, Integrable (term f g) D.π := fun f g =>
        integrable_of_abs_le D.π (hterm_meas f g) 1 fun ω => by
          rw [abs_of_nonneg (hterm_Icc f g ω).1]; exact (hterm_Icc f g ω).2
      have hinj_eq : ∀ (f : Fin K_L → Fin n) (g : Fin K_R → Fin n),
          Function.Injective f → Function.Injective g →
          ∫ ω, term f g ω ∂D.π = ∫ ω, g_lhs ω ∂D.π := by
        intro f g hf hg
        obtain ⟨σ, hσ⟩ := extendInjToPerm hnKL f hf
        obtain ⟨τ, hτ⟩ := extendInjToPerm hnKR g hg
        have hlaw := D.map_tail_perm_eq n σ τ
        let F_ev : TailSpace × (Fin n → ℝ × α_L) × (Fin n → ℝ × α_R) → ℝ :=
          fun w => T.indicator (fun _ => (1 : ℝ)) w.1 *
            ((∏ i : Fin K_L, (markCutSet (p i)).indicator (fun _ => (1 : ℝ))
              (w.2.1 ⟨i.val, lt_of_lt_of_le i.isLt hnKL⟩)) *
             (∏ j : Fin K_R, (markCutSet (q j)).indicator (fun _ => (1 : ℝ))
              (w.2.2 ⟨j.val, lt_of_lt_of_le j.isLt hnKR⟩)))
        have hF_meas : Measurable F_ev :=
          ((measurable_const.indicator hT).comp measurable_fst).mul
            ((Finset.measurable_prod _ fun i _ =>
                (measurable_const.indicator (measurableSet_markCutSet (p i))).comp
                  ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))).mul
             (Finset.measurable_prod _ fun j _ =>
                (measurable_const.indicator (measurableSet_markCutSet (q j))).comp
                  ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))))
        have hm_map : ∀ σ₀ τ₀ : Equiv.Perm (Fin n),
            Measurable fun ω => (D.tailMap ω,
              (fun k : Fin n => D.row (σ₀ k).val ω), (fun k : Fin n => D.col (τ₀ k).val ω)) :=
          fun _ _ => D.measurable_tailMap.prodMk
            ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk
              (measurable_pi_iff.mpr fun _ => D.measurable_col _))
        have h1 := congrArg (fun μ => ∫ w, F_ev w ∂μ) hlaw
        rw [integral_map (hm_map σ τ).aemeasurable hF_meas.aestronglyMeasurable,
          integral_map (D.measurable_tailMap.prodMk
            ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk
              (measurable_pi_iff.mpr fun _ => D.measurable_col _))).aemeasurable
            hF_meas.aestronglyMeasurable] at h1
        have hl : (fun ω => F_ev (D.tailMap ω,
            (fun k : Fin n => D.row (σ k).val ω), (fun k : Fin n => D.col (τ k).val ω))) =
            term f g := by
          funext ω; dsimp [F_ev, term, indT, indL, indR]; congr 2
          · exact Finset.prod_congr rfl fun i _ => by rw [hσ i]
          · exact Finset.prod_congr rfl fun j _ => by rw [hτ j]
        have hr : (fun ω => F_ev (D.tailMap ω,
            (fun k : Fin n => D.row k.val ω), (fun k : Fin n => D.col k.val ω))) = g_lhs := rfl
        rwa [hl, hr] at h1
      have hI_lhs_Icc : (∫ ω, g_lhs ω ∂D.π) ∈ Set.Icc (0 : ℝ) 1 := by
        have hf0 : g_lhs = term (fun i => ⟨i.val, lt_of_lt_of_le i.isLt hnKL⟩)
            (fun j => ⟨j.val, lt_of_lt_of_le j.isLt hnKR⟩) := rfl
        rw [hf0]
        exact ⟨integral_nonneg fun ω => (hterm_Icc _ _ ω).1,
          (integral_mono (hint_term _ _) (integrable_const 1) fun ω =>
            (hterm_Icc _ _ ω).2).trans_eq (by simp)⟩
      have hJ_diff : ∀ f g,
          |(∫ ω, term f g ω ∂D.π) - ∫ ω, g_lhs ω ∂D.π| ≤
            (if ¬ Function.Injective f then (1 : ℝ) else 0) +
            (if ¬ Function.Injective g then (1 : ℝ) else 0) := by
        intro f g
        by_cases hf : Function.Injective f
        · by_cases hg : Function.Injective g
          · rw [hinj_eq f g hf hg, sub_self, abs_zero]; simp [hf, hg]
          · have hJ : (∫ ω, term f g ω ∂D.π) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨integral_nonneg fun ω => (hterm_Icc f g ω).1,
                (integral_mono (hint_term f g) (integrable_const 1) fun ω =>
                  (hterm_Icc f g ω).2).trans_eq (by simp)⟩
            simp only [hf, hg, not_true_eq_false, ↓reduceIte, not_false_eq_true, zero_add]
            exact abs_sub_le_iff.mpr ⟨by linarith [hJ.2, hI_lhs_Icc.1], by linarith [hI_lhs_Icc.2, hJ.1]⟩
        · have hJ : (∫ ω, term f g ω ∂D.π) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨integral_nonneg fun ω => (hterm_Icc f g ω).1,
              (integral_mono (hint_term f g) (integrable_const 1) fun ω =>
                (hterm_Icc f g ω).2).trans_eq (by simp)⟩
          have h1 : |(∫ ω, term f g ω ∂D.π) - ∫ ω, g_lhs ω ∂D.π| ≤ 1 :=
            abs_sub_le_iff.mpr ⟨by linarith [hJ.2, hI_lhs_Icc.1], by linarith [hI_lhs_Icc.2, hJ.1]⟩
          have h2 : (0 : ℝ) ≤ if ¬ Function.Injective g then 1 else 0 := by split_ifs <;> norm_num
          simp only [hf, not_false_eq_true, ↓reduceIte]; linarith
      have hint_avg_eq : ∫ ω, g_avg n ω ∂D.π =
          (((n : ℝ) ^ K_L)⁻¹ * ((n : ℝ) ^ K_R)⁻¹) *
            ∑ f : Fin K_L → Fin n, ∑ g : Fin K_R → Fin n, ∫ ω, term f g ω ∂D.π := by
        rw [hexp_avg, integral_const_mul, integral_finsetSum _ fun f _ =>
          integrable_finsetSum _ fun g _ => hint_term f g]
        congr 1; exact Finset.sum_congr rfl fun f _ => integral_finsetSum _ fun g _ => hint_term f g
      have hcard_prod : (((n : ℝ) ^ K_L)⁻¹ * ((n : ℝ) ^ K_R)⁻¹) *
          (∑ _f : Fin K_L → Fin n, ∑ _g : Fin K_R → Fin n, ∫ ω, g_lhs ω ∂D.π) =
          ∫ ω, g_lhs ω ∂D.π := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
        have h1 : ((n : ℝ) ^ K_L) ≠ 0 := (pow_pos hn_pos K_L).ne'
        have h2 : ((n : ℝ) ^ K_R) ≠ 0 := (pow_pos hn_pos K_R).ne'
        field_simp
      rw [Real.dist_eq, hint_avg_eq]; conv_lhs => rw [← hcard_prod]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hinner : ∀ f : Fin K_L → Fin n,
          (∑ g : Fin K_R → Fin n, ∫ ω, term f g ω ∂D.π) -
            (∑ _g : Fin K_R → Fin n, ∫ ω, g_lhs ω ∂D.π) =
          ∑ g : Fin K_R → Fin n, ((∫ ω, term f g ω ∂D.π) - ∫ ω, g_lhs ω ∂D.π) :=
        fun _ => by rw [← Finset.sum_sub_distrib]
      simp_rw [hinner]; rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum_abs : |∑ f : Fin K_L → Fin n, ∑ g : Fin K_R → Fin n,
          ((∫ ω, term f g ω ∂D.π) - ∫ ω, g_lhs ω ∂D.π)| ≤
          ∑ f : Fin K_L → Fin n, ∑ g : Fin K_R → Fin n,
            ((if ¬ Function.Injective f then (1 : ℝ) else 0) +
             (if ¬ Function.Injective g then (1 : ℝ) else 0)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun f _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun g _ => hJ_diff f g
      have hstep1 : (((n : ℝ) ^ K_L)⁻¹ * ((n : ℝ) ^ K_R)⁻¹) *
          |∑ f : Fin K_L → Fin n, ∑ g : Fin K_R → Fin n,
            ((∫ ω, term f g ω ∂D.π) - ∫ ω, g_lhs ω ∂D.π)| ≤
          ((K_L : ℝ) ^ 2 + (K_R : ℝ) ^ 2) / (n : ℝ) := by
        refine (mul_le_mul_of_nonneg_left hsum_abs (by positivity)).trans ?_
        let cL : ℝ := (((Finset.univ.filter (fun f : Fin K_L → Fin n => ¬ Function.Injective f)).card : ℕ) : ℝ)
        let cR : ℝ := (((Finset.univ.filter (fun g : Fin K_R → Fin n => ¬ Function.Injective g)).card : ℕ) : ℝ)
        have heq_sum : (∑ f : Fin K_L → Fin n, ∑ g : Fin K_R → Fin n,
            ((if ¬ Function.Injective f then (1 : ℝ) else 0) +
             (if ¬ Function.Injective g then (1 : ℝ) else 0))) =
            ((n : ℝ) ^ K_R * cL) + ((n : ℝ) ^ K_L * cR) := by
          simp_rw [Finset.sum_add_distrib]; congr 1
          · simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum, Finset.sum_boole]; rfl
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Finset.sum_boole]
        rw [heq_sum]
        have hpL : ((n : ℝ) ^ K_L) ≠ 0 := (pow_pos hn_pos K_L).ne'
        have hpR : ((n : ℝ) ^ K_R) ≠ 0 := (pow_pos hn_pos K_R).ne'
        have hrew : (((n : ℝ) ^ K_L)⁻¹ * ((n : ℝ) ^ K_R)⁻¹) *
            (((n : ℝ) ^ K_R * cL) + ((n : ℝ) ^ K_L * cR)) =
            cL / ((n : ℝ) ^ K_L) + cR / ((n : ℝ) ^ K_R) := by
          rw [mul_add, ← mul_assoc, mul_assoc (((n : ℝ) ^ K_L)⁻¹), inv_mul_cancel₀ hpR, mul_one,
            ← div_eq_inv_mul, mul_comm (((n : ℝ) ^ K_L)⁻¹), ← mul_assoc, mul_assoc (((n : ℝ) ^ K_R)⁻¹),
            inv_mul_cancel₀ hpL, mul_one, ← div_eq_inv_mul]
        rw [hrew]
        exact (add_le_add (card_not_injective_div_le K_L n hn1)
          (card_not_injective_div_le K_R n hn1)).trans_eq (add_div _ _ _).symm
      refine hstep1.trans_lt ?_
      rw [div_lt_iff₀ hn_pos]
      have hmn : (M₀ : ℝ) < (n : ℝ) := by exact_mod_cast (by dsimp [n, N_base]; omega : M₀ < n)
      have hM0' : (K_L : ℝ) ^ 2 + (K_R : ℝ) ^ 2 + 1 < (M₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hM₀
      nlinarith
    · have hpt_bd : ∀ (n : ℕ) (hn1 : 1 ≤ n) (ω : D.Ω),
          |g_avg n ω - g_rhs ω| ≤
            (∑ i : Fin K_L, |empAvg (D.indL (p i)) n ω - empLim (D.indL (p i)) ω|) +
            (∑ j : Fin K_R, |empAvg (D.indR (q j)) n ω - empLim (D.indR (q j)) ω|) := by
        intro n hn1 ω; dsimp only [g_avg, g_rhs]
        rw [← mul_sub, abs_mul, abs_of_nonneg (hindT_Icc ω).1]
        refine ((mul_le_mul_of_nonneg_right (hindT_Icc ω).2 (abs_nonneg _)).trans_eq (one_mul _)).trans ?_
        let aL := ∏ i : Fin K_L, empAvg (D.indL (p i)) n ω
        let bL := ∏ i : Fin K_L, empLim (D.indL (p i)) ω
        let aR := ∏ j : Fin K_R, empAvg (D.indR (q j)) n ω
        let bR := ∏ j : Fin K_R, empLim (D.indR (q j)) ω
        have haR_Icc : aR ∈ Set.Icc (0 : ℝ) 1 :=
          finset_prod_mem_Icc Finset.univ _ fun j _ =>
            empAvg_mem_Icc (D.indR_nonneg (q j)) (D.indR_le_one (q j)) hn1 ω
        have hbL_Icc : bL ∈ Set.Icc (0 : ℝ) 1 :=
          finset_prod_mem_Icc Finset.univ _ fun i _ => empLim_mem_Icc (D.indL (p i)) ω
        change |aL * aR - bL * bR| ≤ _
        rw [show aL * aR - bL * bR = (aL - bL) * aR + bL * (aR - bR) by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg haR_Icc.1]
          exact ((mul_le_mul_of_nonneg_left haR_Icc.2 (abs_nonneg _)).trans_eq (mul_one _)).trans
            (abs_prod_sub_prod_le Finset.univ
              (fun i _ => empAvg_mem_Icc (D.indL_nonneg (p i)) (D.indL_le_one (p i)) hn1 ω)
              (fun i _ => empLim_mem_Icc (D.indL (p i)) ω))
        · rw [abs_mul, abs_of_nonneg hbL_Icc.1]
          exact ((mul_le_mul_of_nonneg_right hbL_Icc.2 (abs_nonneg _)).trans_eq (one_mul _)).trans
            (abs_prod_sub_prod_le Finset.univ
              (fun j _ => empAvg_mem_Icc (D.indR_nonneg (q j)) (D.indR_le_one (q j)) hn1 ω)
              (fun j _ => empLim_mem_Icc (D.indR (q j)) ω))
      have htend_ub : Tendsto (fun m : ℕ =>
          (∑ i : Fin K_L, ∫ ω, |empAvg (D.indL (p i)) (m + N_base) ω - empLim (D.indL (p i)) ω| ∂D.π) +
          (∑ j : Fin K_R, ∫ ω, |empAvg (D.indR (q j)) (m + N_base) ω - empLim (D.indR (q j)) ω| ∂D.π))
          atTop (𝓝 0) := by
        rw [← add_zero (0 : ℝ)]; refine Filter.Tendsto.add ?_ ?_
        · simpa using tendsto_finsetSum Finset.univ fun i _ =>
            (D.tendsto_L1_indL (p i)).comp (tendsto_add_atTop_nat N_base)
        · simpa using tendsto_finsetSum Finset.univ fun j _ =>
            (D.tendsto_L1_indR (q j)).comp (tendsto_add_atTop_nat N_base)
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htend_ub ε hε
      refine ⟨M₁, fun m hm => ?_⟩
      let n := m + N_base
      have hn1 : 1 ≤ n := by dsimp [n, N_base]; omega
      have hg_avg_meas : Measurable (g_avg n) :=
        hindT_meas.mul ((Finset.measurable_prod _ fun i _ => measurable_empAvg (D.measurable_indL (p i)) n).mul
          (Finset.measurable_prod _ fun j _ => measurable_empAvg (D.measurable_indR (q j)) n))
      have hint_gavg : Integrable (g_avg n) D.π :=
        integrable_of_abs_le D.π hg_avg_meas 1 fun ω => by
          have h1 := finset_prod_mem_Icc Finset.univ (fun i : Fin K_L => empAvg (D.indL (p i)) n ω)
            (fun i _ => empAvg_mem_Icc (D.indL_nonneg (p i)) (D.indL_le_one (p i)) hn1 ω)
          have h2 := finset_prod_mem_Icc Finset.univ (fun j : Fin K_R => empAvg (D.indR (q j)) n ω)
            (fun j _ => empAvg_mem_Icc (D.indR_nonneg (q j)) (D.indR_le_one (q j)) hn1 ω)
          rw [abs_of_nonneg (mul_nonneg (hindT_Icc ω).1 (mul_nonneg h1.1 h2.1))]
          exact (mul_le_mul (hindT_Icc ω).2
            ((mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1))
            (mul_nonneg h1.1 h2.1) zero_le_one).trans_eq (mul_one 1)
      have hint_grhs : Integrable g_rhs D.π :=
        integrable_of_abs_le D.π hg_rhs_meas 1 fun ω => by
          rw [abs_of_nonneg (hg_rhs_Icc ω).1]; exact (hg_rhs_Icc ω).2
      have hint_L : ∀ i : Fin K_L,
          Integrable (fun ω => |empAvg (D.indL (p i)) n ω - empLim (D.indL (p i)) ω|) D.π :=
        fun i => integrable_of_abs_le D.π
          (continuous_abs.measurable.comp ((measurable_empAvg (D.measurable_indL (p i)) n).sub
            (measurable_empLim (D.measurable_indL (p i))))) 2 fun ω => by
          have h1 := empAvg_mem_Icc (D.indL_nonneg (p i)) (D.indL_le_one (p i)) hn1 ω
          have h2 := empLim_mem_Icc (D.indL (p i)) ω
          rw [abs_abs]; exact (abs_sub _ _).trans (by
            rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1]; linarith [h1.2, h2.2])
      have hint_R : ∀ j : Fin K_R,
          Integrable (fun ω => |empAvg (D.indR (q j)) n ω - empLim (D.indR (q j)) ω|) D.π :=
        fun j => integrable_of_abs_le D.π
          (continuous_abs.measurable.comp ((measurable_empAvg (D.measurable_indR (q j)) n).sub
            (measurable_empLim (D.measurable_indR (q j))))) 2 fun ω => by
          have h1 := empAvg_mem_Icc (D.indR_nonneg (q j)) (D.indR_le_one (q j)) hn1 ω
          have h2 := empLim_mem_Icc (D.indR (q j)) ω
          rw [abs_abs]; exact (abs_sub _ _).trans (by
            rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1]; linarith [h1.2, h2.2])
      rw [Real.dist_eq, ← integral_sub hint_gavg hint_grhs]
      calc |∫ ω, (g_avg n ω - g_rhs ω) ∂D.π|
          ≤ ∫ ω, |g_avg n ω - g_rhs ω| ∂D.π := abs_integral_le_integral_abs
        _ ≤ ∫ ω, ((∑ i : Fin K_L, |empAvg (D.indL (p i)) n ω - empLim (D.indL (p i)) ω|) +
              (∑ j : Fin K_R, |empAvg (D.indR (q j)) n ω - empLim (D.indR (q j)) ω|)) ∂D.π :=
            integral_mono (hint_gavg.sub hint_grhs).abs
              ((integrable_finsetSum _ fun i _ => hint_L i).add
                (integrable_finsetSum _ fun j _ => hint_R j)) (hpt_bd n hn1)
        _ = (∑ i : Fin K_L, ∫ ω, |empAvg (D.indL (p i)) n ω - empLim (D.indL (p i)) ω| ∂D.π) +
            (∑ j : Fin K_R, ∫ ω, |empAvg (D.indR (q j)) n ω - empLim (D.indR (q j)) ω| ∂D.π) := by
            rw [integral_add (integrable_finsetSum _ fun i _ => hint_L i)
              (integrable_finsetSum _ fun j _ => hint_R j),
              integral_finsetSum _ fun i _ => hint_L i,
              integral_finsetSum _ fun j _ => hint_R j]
        _ < ε := by
            have hd := hM₁ m hm
            have hnn : 0 ≤
                (∑ i : Fin K_L, ∫ ω, |empAvg (D.indL (p i)) n ω - empLim (D.indL (p i)) ω| ∂D.π) +
                (∑ j : Fin K_R, ∫ ω, |empAvg (D.indR (q j)) n ω - empLim (D.indR (q j)) ω| ∂D.π) :=
              add_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
                (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
  · simp

end TwoListExchangeableData

end SmallParameterStandardMap.R27.Step2
