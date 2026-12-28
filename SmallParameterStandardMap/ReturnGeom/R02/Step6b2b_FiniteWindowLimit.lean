module

public import SmallParameterStandardMap.ReturnGeom.R02.Step6b2a_ReturnDerivCocycleLimit

@[expose] public section

/-!
# `R02` Stage 6b2b: Finite-Window Log-Norm Convergence (`finiteWindow_converges`)

Builds on `Step6b2a_ReturnDerivCocycleLimit` to prove:
1. `log_stepBound_tail_integral_le`: uniform exponential layer-cake integrability and tail bound
   for `1 + max 0 (log stepBound)` from `stepBound_tail`.
2. `finiteWindow_converges_of_preLimit`: proves `ReturnGeomFamily.finiteWindow_converges`
   (`Defs.lean` L549–566).
-/

set_option autoImplicit false

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators Matrix ENNReal

/-! ## 1. Layer-cake tail integrability for `1 + max 0 (log stepBound)` -/

/-- Layer-cake tail bound: if `μ { t < log B } ≤ C₂ exp(-t)` for all `t ≥ 0` on a probability
space `μ`, then `g := 1 + max 0 (log B)` is integrable and `∫_{T < log B} g ∂μ ≤ 10 C₂ (T + 1) e^{-T}`. -/
lemma log_stepBound_tail_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ1 : μ univ = 1) {B : α → ℝ} (hB_meas : Measurable B) {C₂ : ℝ} (hC2 : 0 < C₂)
    (htail : ∀ t : ℝ, 0 ≤ t → (μ { z | t < Real.log (B z) }).toReal ≤ C₂ * Real.exp (-t)) :
    Integrable (fun z => 1 + max 0 (Real.log (B z))) μ ∧
    ∀ T : ℝ, 0 ≤ T →
      ∫ z in { z | T < Real.log (B z) }, (1 + max 0 (Real.log (B z))) ∂μ ≤
        10 * C₂ * (T + 1) * Real.exp (-T) := by
  have : IsFiniteMeasure μ := ⟨by rw [hμ1]; exact ENNReal.one_lt_top⟩
  set g : α → ℝ := fun z => 1 + max 0 (Real.log (B z))
  have hg_meas : Measurable g := measurable_const.add (measurable_const.max (Real.measurable_log.comp hB_meas))
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z => by dsimp [g]; linarith [le_max_left (0 : ℝ) (Real.log (B z))]
  have hlint_tail : ∀ T : ℝ, 0 ≤ T →
      ∫⁻ z in { z | T < Real.log (B z) }, ENNReal.ofReal (g z) ∂μ ≤
        ENNReal.ofReal (10 * C₂ * (T + 1) * Real.exp (-T)) := by
    intro T hT
    set S : ℕ → Set α := fun j =>
      { z | T + (j : ℝ) < Real.log (B z) ∧ Real.log (B z) ≤ T + ((j + 1 : ℕ) : ℝ) }
    have hS_meas : ∀ j : ℕ, MeasurableSet (S j) := fun j =>
      (measurableSet_lt measurable_const (Real.measurable_log.comp hB_meas)).inter
        (measurableSet_le (Real.measurable_log.comp hB_meas) measurable_const)
    have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i j hij => by
      rw [Function.onFun, Set.disjoint_left]; intro z hzi hzj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [hzi.2, hzj.1]
      · have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [hzj.2, hzi.1]
    have hS_union : { z | T < Real.log (B z) } = ⋃ j : ℕ, S j := by
      ext z; simp only [Set.mem_ofPred_eq, mem_iUnion, S]
      constructor
      · intro hlt
        set k : ℕ := ⌈Real.log (B z) - T⌉₊
        have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have : Real.log (B z) - T ≤ 0 := Nat.ceil_eq_zero.mp h0; linarith)
        refine ⟨k - 1, ?_, ?_⟩
        · have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk_pos
          rw [hsub]
          have h1 : (k : ℝ) - 1 < Real.log (B z) - T := by
            have := Nat.ceil_lt_add_one (show 0 ≤ Real.log (B z) - T by linarith)
            linarith
          linarith
        · rw [Nat.sub_add_cancel hk_pos]
          have := Nat.le_ceil (Real.log (B z) - T); linarith
      · rintro ⟨j, h1, _⟩; linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [hS_union, lintegral_iUnion hS_meas hS_disj]
    have hterm_le : ∀ j : ℕ,
        ∫⁻ z in S j, ENNReal.ofReal (g z) ∂μ ≤
          ENNReal.ofReal (C₂ * (T + (j : ℝ) + 2) * Real.exp (-(T + (j : ℝ)))) := fun j => by
      have hle_c : ∀ z ∈ S j, ENNReal.ofReal (g z) ≤ ENNReal.ofReal (T + (j : ℝ) + 2) := fun z hz => by
        apply ENNReal.ofReal_le_ofReal
        dsimp [g]
        have h2 : Real.log (B z) ≤ T + (j : ℝ) + 1 := by have := hz.2; push_cast at this; linarith
        have : max 0 (Real.log (B z)) ≤ T + (j : ℝ) + 1 := max_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) h2
        linarith
      have h1 : ∫⁻ z in S j, ENNReal.ofReal (g z) ∂μ ≤
          ENNReal.ofReal (T + (j : ℝ) + 2) * μ (S j) := by
        calc ∫⁻ z in S j, ENNReal.ofReal (g z) ∂μ
            ≤ ∫⁻ _ in S j, ENNReal.ofReal (T + (j : ℝ) + 2) ∂μ :=
              setLIntegral_mono' (hS_meas j) hle_c
          _ = ENNReal.ofReal (T + (j : ℝ) + 2) * μ (S j) := by
              rw [setLIntegral_const]
      have hμ_le : μ (S j) ≤ ENNReal.ofReal (C₂ * Real.exp (-(T + (j : ℝ)))) := by
        have hsub : S j ⊆ { z | T + (j : ℝ) < Real.log (B z) } := fun z hz => hz.1
        have hfin : μ { z | T + (j : ℝ) < Real.log (B z) } ≠ ⊤ := measure_ne_top _ _
        calc μ (S j) ≤ μ { z | T + (j : ℝ) < Real.log (B z) } := measure_mono hsub
          _ = ENNReal.ofReal (μ { z | T + (j : ℝ) < Real.log (B z) }).toReal :=
              (ENNReal.ofReal_toReal hfin).symm
          _ ≤ ENNReal.ofReal (C₂ * Real.exp (-(T + (j : ℝ)))) :=
              ENNReal.ofReal_le_ofReal (htail (T + (j : ℝ)) (by positivity))
      calc ∫⁻ z in S j, ENNReal.ofReal (g z) ∂μ
          ≤ ENNReal.ofReal (T + (j : ℝ) + 2) * ENNReal.ofReal (C₂ * Real.exp (-(T + (j : ℝ)))) :=
            h1.trans (mul_le_mul_of_nonneg_left hμ_le zero_le)
        _ = ENNReal.ofReal ((T + (j : ℝ) + 2) * (C₂ * Real.exp (-(T + (j : ℝ))))) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (C₂ * (T + (j : ℝ) + 2) * Real.exp (-(T + (j : ℝ)))) := by ring_nf
    have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ zero_lt_two h1
    have hexp_neg_half : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
      have hsq : (3 / 2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_gt_d9]
      have hge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) :=
        le_of_sq_le_sq hsq (Real.exp_pos _).le
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg,
        show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) hge
    have hdom : ∀ j : ℕ,
        C₂ * (T + (j : ℝ) + 2) * Real.exp (-(T + (j : ℝ))) ≤
          C₂ * Real.exp (-T) * ((T + 2) * (1 / 2 : ℝ) ^ j + 2 * (2 / 3 : ℝ) ^ j) := fun j => by
      have hsplit_e : Real.exp (-(T + (j : ℝ))) = Real.exp (-T) * Real.exp (-(j : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hp1 : Real.exp (-(j : ℝ)) ≤ (1 / 2 : ℝ) ^ j := by
        rw [show -(j : ℝ) = (j : ℕ) * (-1 : ℝ) by ring, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg1 j
      have hp2 : (j : ℝ) * Real.exp (-(j : ℝ)) ≤ 2 * (2 / 3 : ℝ) ^ j := by
        have hlin : (j : ℝ) / 2 ≤ Real.exp ((j : ℝ) / 2) := by
          linarith [Real.add_one_le_exp ((j : ℝ) / 2)]
        have h1 : (j : ℝ) * Real.exp (-(j : ℝ)) ≤ 2 * Real.exp (-(j : ℝ) / 2) := by
          have hm := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-(j : ℝ))).le
          have he : Real.exp ((j : ℝ) / 2) * Real.exp (-(j : ℝ)) = Real.exp (-(j : ℝ) / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [he] at hm; linarith
        have h2 : Real.exp (-(j : ℝ) / 2) ≤ (2 / 3 : ℝ) ^ j := by
          rw [show -(j : ℝ) / 2 = (j : ℕ) * (-1 / 2 : ℝ) by ring, Real.exp_natCast_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg_half j
        linarith
      rw [hsplit_e]
      have hfac : (T + (j : ℝ) + 2) * Real.exp (-(j : ℝ)) ≤
          (T + 2) * (1 / 2 : ℝ) ^ j + 2 * (2 / 3 : ℝ) ^ j := by
        rw [show T + (j : ℝ) + 2 = (T + 2) + (j : ℝ) by ring, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hp1 (by positivity)) hp2
      have hmul := mul_le_mul_of_nonneg_left hfac (show 0 ≤ C₂ * Real.exp (-T) by positivity)
      linarith
    have hsum1 : Summable (fun j : ℕ => (T + 2) * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum2 : Summable (fun j : ℕ => (2 : ℝ) * (2 / 3 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_dom : Summable (fun j : ℕ => C₂ * Real.exp (-T) * ((T + 2) * (1 / 2 : ℝ) ^ j + 2 * (2 / 3 : ℝ) ^ j)) :=
      (hsum1.add hsum2).mul_left _
    have hsum_val : ∑' j : ℕ, C₂ * Real.exp (-T) * ((T + 2) * (1 / 2 : ℝ) ^ j + 2 * (2 / 3 : ℝ) ^ j) ≤
        10 * C₂ * (T + 1) * Real.exp (-T) := by
      rw [tsum_mul_left, hsum1.tsum_add hsum2, tsum_mul_left, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1),
        tsum_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)]
      have hnum : (T + 2) * (1 - 1 / 2 : ℝ)⁻¹ + 2 * (1 - 2 / 3 : ℝ)⁻¹ ≤ 10 * (T + 1) := by
        norm_num; linarith
      have hmul := mul_le_mul_of_nonneg_left hnum (show 0 ≤ C₂ * Real.exp (-T) by positivity)
      linarith
    calc ∑' j : ℕ, ∫⁻ z in S j, ENNReal.ofReal (g z) ∂μ
        ≤ ∑' j : ℕ, ENNReal.ofReal (C₂ * (T + (j : ℝ) + 2) * Real.exp (-(T + (j : ℝ)))) :=
          ENNReal.tsum_le_tsum hterm_le
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (C₂ * Real.exp (-T) * ((T + 2) * (1 / 2 : ℝ) ^ j + 2 * (2 / 3 : ℝ) ^ j)) :=
          ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (hdom j)
      _ = ENNReal.ofReal (∑' j : ℕ, C₂ * Real.exp (-T) * ((T + 2) * (1 / 2 : ℝ) ^ j + 2 * (2 / 3 : ℝ) ^ j)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum_dom).symm
      _ ≤ ENNReal.ofReal (10 * C₂ * (T + 1) * Real.exp (-T)) :=
          ENNReal.ofReal_le_ofReal hsum_val
  have hg_int : Integrable g μ := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nonneg)]
    set A0 : Set α := { z | (0 : ℝ) < Real.log (B z) }
    have hA0 : MeasurableSet A0 := measurableSet_lt measurable_const (Real.measurable_log.comp hB_meas)
    rw [← lintegral_add_compl _ hA0]
    have h1 : ∫⁻ z in A0, ENNReal.ofReal (g z) ∂μ < ⊤ :=
      (hlint_tail 0 le_rfl).trans_lt ENNReal.ofReal_lt_top
    have h2 : ∫⁻ z in A0ᶜ, ENNReal.ofReal (g z) ∂μ < ⊤ := by
      have hle : ∫⁻ z in A0ᶜ, ENNReal.ofReal (g z) ∂μ ≤ ∫⁻ _ in A0ᶜ, (1 : ℝ≥0∞) ∂μ :=
        setLIntegral_mono' hA0.compl fun z hz => by
          have hle0 : Real.log (B z) ≤ 0 := not_lt.mp hz
          rw [show g z = 1 by dsimp [g]; rw [max_eq_left hle0, add_zero]]
          simp
      exact hle.trans_lt (by rw [setLIntegral_const, one_mul]; exact measure_lt_top _ _)
    exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩
  refine ⟨hg_int, fun T hT => ?_⟩
  have hlint := hlint_tail T hT
  have heq : ∫ z in { z | T < Real.log (B z) }, g z ∂μ =
      (∫⁻ z in { z | T < Real.log (B z) }, ENNReal.ofReal (g z) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nonneg) hg_meas.aestronglyMeasurable
  rw [heq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma prelimit_tail_term_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {R : α → α} {w : α → ℝ} {B : α → ℝ} {M_tot T tailBd : ℝ}
    (hMtot : 0 ≤ M_tot) (hT : 0 ≤ T)
    (hmp : MeasurePreserving R μ μ)
    (hw_meas : Measurable w) (hw_bds : ∀ z, 0 ≤ w z ∧ w z ≤ 1) (hw_int : Integrable w μ)
    (hB_meas : Measurable B)
    (hg_int : Integrable (fun z => 1 + max 0 (Real.log (B z))) μ)
    (hg_tail : ∫ z in { z | T < Real.log (B z) }, (1 + max 0 (Real.log (B z))) ∂μ ≤ tailBd)
    (r : ℕ) :
    Integrable (fun z => w z * (M_tot * (1 + max 0 (Real.log (B (R^[r] z)))))) μ ∧
    ∫ z, w z * (M_tot * (1 + max 0 (Real.log (B (R^[r] z))))) ∂μ ≤
      M_tot * ((1 + T) * (∫ z, w z ∂μ) + tailBd) := by
  set g : α → ℝ := fun z => 1 + max 0 (Real.log (B z))
  have hg_meas : Measurable g :=
    measurable_const.add (measurable_const.max (Real.measurable_log.comp hB_meas))
  have hmp_r : MeasurePreserving (R^[r]) μ μ := hmp.iterate r
  have hgr_int : Integrable (fun z => g (R^[r] z)) μ :=
    hmp_r.integrable_comp_of_integrable hg_int
  have hint_term : Integrable (fun z => w z * (M_tot * g (R^[r] z))) μ := by
    refine (hgr_int.const_mul M_tot).mono'
      (hw_meas.mul (measurable_const.mul (hg_meas.comp hmp_r.measurable))).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    have hg0 : 0 ≤ M_tot * g (R^[r] z) :=
      mul_nonneg hMtot (by dsimp [g]; linarith [le_max_left (0 : ℝ) (Real.log (B (R^[r] z)))])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bds z).1, abs_of_nonneg hg0]
    exact mul_le_of_le_one_left hg0 (hw_bds z).2
  refine ⟨hint_term, ?_⟩
  set E_r : Set α := { z | T < Real.log (B (R^[r] z)) }
  have hEr_meas : MeasurableSet E_r :=
    measurableSet_lt measurable_const (Real.measurable_log.comp (hB_meas.comp hmp_r.measurable))
  rw [← integral_add_compl hEr_meas hint_term]
  have hpart1 : ∫ z in E_r, w z * (M_tot * g (R^[r] z)) ∂μ ≤ M_tot * tailBd := by
    have hle1 : ∫ z in E_r, w z * (M_tot * g (R^[r] z)) ∂μ ≤ ∫ z in E_r, M_tot * g (R^[r] z) ∂μ := by
      refine setIntegral_mono_on hint_term.integrableOn (hgr_int.const_mul M_tot).integrableOn hEr_meas fun z _ => ?_
      have hg0 : 0 ≤ M_tot * g (R^[r] z) :=
        mul_nonneg hMtot (by dsimp [g]; linarith [le_max_left (0 : ℝ) (Real.log (B (R^[r] z)))])
      exact mul_le_of_le_one_left hg0 (hw_bds z).2
    rw [integral_const_mul] at hle1
    have hms : MeasurableSet { z | T < Real.log (B z) } :=
      measurableSet_lt measurable_const (Real.measurable_log.comp hB_meas)
    have hmp_eq : ∫ z in E_r, g (R^[r] z) ∂μ = ∫ z in { z | T < Real.log (B z) }, g z ∂μ := by
      rw [← integral_indicator hEr_meas, ← integral_indicator hms]
      have hind : E_r.indicator (fun z => g (R^[r] z)) =
          fun z => ({ z | T < Real.log (B z) }.indicator g) (R^[r] z) := by
        funext z; by_cases hz : T < Real.log (B (R^[r] z))
        · rw [Set.indicator_of_mem (show z ∈ E_r from hz),
            Set.indicator_of_mem (show R^[r] z ∈ { z | T < Real.log (B z) } from hz)]
        · rw [Set.indicator_of_notMem (show z ∉ E_r from hz),
            Set.indicator_of_notMem (show R^[r] z ∉ { z | T < Real.log (B z) } from hz)]
      rw [hind, ← integral_map hmp_r.measurable.aemeasurable (hg_meas.indicator hms).aestronglyMeasurable,
        hmp_r.map_eq]
    rw [hmp_eq] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_left hg_tail hMtot)
  have hpart2 : ∫ z in E_rᶜ, w z * (M_tot * g (R^[r] z)) ∂μ ≤ M_tot * ((1 + T) * ∫ z, w z ∂μ) := by
    have hle2 : ∫ z in E_rᶜ, w z * (M_tot * g (R^[r] z)) ∂μ ≤
        ∫ z in E_rᶜ, (M_tot * (1 + T)) * w z ∂μ := by
      refine setIntegral_mono_on hint_term.integrableOn
        (hw_int.const_mul (M_tot * (1 + T))).integrableOn hEr_meas.compl fun z hz => ?_
      have hleT : Real.log (B (R^[r] z)) ≤ T := not_lt.mp hz
      have hg_le : g (R^[r] z) ≤ 1 + T := by
        dsimp [g]; linarith [max_le hT hleT]
      have hw0 : 0 ≤ w z := (hw_bds z).1
      calc w z * (M_tot * g (R^[r] z)) ≤ w z * (M_tot * (1 + T)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_le hMtot) hw0
        _ = M_tot * (1 + T) * w z := by ring
    have hle3 : ∫ z in E_rᶜ, (M_tot * (1 + T)) * w z ∂μ ≤ ∫ z, (M_tot * (1 + T)) * w z ∂μ :=
      setIntegral_le_integral (hw_int.const_mul _) (Eventually.of_forall fun z =>
        mul_nonneg (mul_nonneg hMtot (by linarith)) (hw_bds z).1)
    calc ∫ z in E_rᶜ, w z * (M_tot * g (R^[r] z)) ∂μ
        ≤ ∫ z in E_rᶜ, (M_tot * (1 + T)) * w z ∂μ := hle2
      _ ≤ ∫ z, (M_tot * (1 + T)) * w z ∂μ := hle3
      _ = M_tot * ((1 + T) * ∫ z, w z ∂μ) := by rw [integral_const_mul, mul_assoc]
  linarith

/-! ## 2. Main theorem: `finiteWindow_converges_of_preLimit` -/

/-- Proves `ReturnGeomFamily.finiteWindow_converges` (`Defs.lean` L549–566) from `PreLimitReturnGeom`,
`onePoint_fastLift_tendsto_seq`, and `cocycleProd_log_eucOpNorm_close_ev`. -/
theorem finiteWindow_converges_of_preLimit {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C)
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    (hC4 : 4 ≤ C)
    (ks : ℕ → ℝ) (D_plus D_minus : ℝ)
    (hks_pos : ∀ n, 0 < ks n) (hks_zero : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => SmallParameterStandardMap.normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => SmallParameterStandardMap.normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (m : ℕ) :
    Tendsto
      (fun n =>
        (∫ z in (pre.sec (ks n)).carrier,
            Real.log (SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.cocycleProd (pre.sec (ks n)).returnMap
              (pre.sec (ks n)).returnDeriv z (m + 1)))
          ∂SmallParameterStandardMap.area) /
        ((SmallParameterStandardMap.area (pre.sec (ks n)).carrier).toReal * (m + 1 : ℝ)))
      atTop
      (𝓝 ((∫ x,
            Real.log (SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.actionFrame x.1 *
              SmallParameterStandardMap.limitingAngleDerivProd D_plus D_minus x (m + 1) * (SmallParameterStandardMap.actionFrame x.1)⁻¹))
          ∂SmallParameterStandardMap.limitingMeasure C) / (m + 1 : ℝ))) := by
  have hC0 : 0 < C := by linarith
  have hks_gt : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_zero (Eventually.of_forall hks_pos)
  set F_lim : SmallParameterStandardMap.LimitingState → ℝ := fun x =>
    Real.log (SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.actionFrame x.1 *
      SmallParameterStandardMap.limitingAngleDerivProd D_plus D_minus x (m + 1) * (SmallParameterStandardMap.actionFrame x.1)⁻¹))
  set F_phys : SmallParameterStandardMap.LimitingState → ℝ := fun x =>
    Real.log (SmallParameterStandardMap.eucOpNorm
      (SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
        (limPhysStepMat D_plus D_minus) x (m + 1)))
  set F_pre : ℕ → SmallParameterStandardMap.Torus → ℝ := fun n z =>
    Real.log (SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.cocycleProd (pre.sec (ks n)).returnMap
      (pre.sec (ks n)).returnDeriv z (m + 1)))
  -- Rewrite the normalized carrier integral as `(∫ z, F_pre n z ∂(sec (ks n)).prob) / (m + 1)`
  have hprob_eq : ∀ n : ℕ,
      (∫ z in (pre.sec (ks n)).carrier, F_pre n z ∂SmallParameterStandardMap.area) /
        ((SmallParameterStandardMap.area (pre.sec (ks n)).carrier).toReal * (m + 1 : ℝ)) =
      (∫ z, F_pre n z ∂(pre.sec (ks n)).prob) / (m + 1 : ℝ) := fun n => by
    dsimp only [SmallParameterStandardMap.ReturnSection.prob]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_mul_eq_div_div]
    congr 1; rw [div_eq_inv_mul]
  change Tendsto (fun n =>
      (∫ z in (pre.sec (ks n)).carrier, F_pre n z ∂SmallParameterStandardMap.area) /
        ((SmallParameterStandardMap.area (pre.sec (ks n)).carrier).toReal * (m + 1 : ℝ)))
    atTop (𝓝 ((∫ x, F_lim x ∂SmallParameterStandardMap.limitingMeasure C) / (m + 1 : ℝ)))
  simp_rw [hprob_eq]
  suffices hmain : Tendsto (fun n => ∫ z, F_pre n z ∂(pre.sec (ks n)).prob) atTop
      (𝓝 (∫ x, F_lim x ∂SmallParameterStandardMap.limitingMeasure C)) from
    hmain.div_const (m + 1 : ℝ)
  -- Establish local `BorelSpace` on `LimitingState` and integrability of `F_lim` / `F_phys`
  have : IsFiniteMeasure (SmallParameterStandardMap.limitingMeasure C) := isFiniteMeasure_limitingMeasure hC0
  have : BorelSpace SmallParameterStandardMap.RadianCircle :=
    ⟨(AddCircle.continuous_mk' (2 * Real.pi)).map_eq_borel QuotientAddGroup.mk_surjective⟩
  have : BorelSpace SmallParameterStandardMap.RadianTorus := Prod.borelSpace
  have : BorelSpace (Bool × SmallParameterStandardMap.RadianTorus) := Prod.borelSpace
  have : BorelSpace SmallParameterStandardMap.LimitingState := Prod.borelSpace
  have hlim_ae_strip : ∀ᵐ x ∂SmallParameterStandardMap.limitingMeasure C, x.1 ∈ Ioo (-C) C ∧ x.1 ≠ 0 := by
    have hmem : ∀ᵐ x ∂SmallParameterStandardMap.limitingMeasure C, x.1 ∈ Ioo (-C) C := by
      rw [ae_iff]
      have hsub : { x : SmallParameterStandardMap.LimitingState | x.1 ∉ Ioo (-C) C } =
          (Ioo (-C) C)ᶜ ×ˢ (univ : Set (Bool × SmallParameterStandardMap.RadianTorus)) := by ext x; simp
      rw [hsub, SmallParameterStandardMap.limitingMeasure, Measure.prod_prod, Measure.smul_apply,
        Measure.restrict_apply (measurableSet_Ioo.compl), compl_inter_self, measure_empty,
        smul_zero, zero_mul]
    have hne : ∀ᵐ x ∂SmallParameterStandardMap.limitingMeasure C, x.1 ≠ 0 := by
      rw [ae_iff]
      have hsub : { x : SmallParameterStandardMap.LimitingState | ¬ x.1 ≠ 0 } =
          ({(0 : ℝ)} : Set ℝ) ×ˢ (univ : Set (Bool × SmallParameterStandardMap.RadianTorus)) := by ext x; simp
      rw [hsub, SmallParameterStandardMap.limitingMeasure, Measure.prod_prod, Measure.smul_apply,
        Measure.restrict_apply (measurableSet_singleton 0)]
      have : volume ({(0 : ℝ)} ∩ Ioo (-C) C) = 0 :=
        measure_mono_null inter_subset_left Real.volume_singleton
      rw [this, smul_zero, zero_mul]
    exact hmem.and hne
  have hF_lim_eq_phys_ae : ∀ᵐ x ∂SmallParameterStandardMap.limitingMeasure C, F_lim x = F_phys x := by
    filter_upwards [hlim_ae_strip] with x ⟨_, hx0⟩
    dsimp [F_lim, F_phys]
    rw [actionFrame_conj_limitingAngleDerivProd D_plus D_minus x hx0 (m + 1)]
  have hF_phys_meas : Measurable F_phys := by
    have hcont : ContinuousOn F_phys { x : SmallParameterStandardMap.LimitingState | x.1 ≠ 0 } := by
      refine ContinuousOn.log (SmallParameterStandardMap.continuous_eucOpNorm.comp_continuousOn
        (continuousOn_limPhysCocycle D_plus D_minus (m + 1))) (fun x _ => ?_)
      have hge1 := SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one
        (det_cocycleProdGen_one (SmallParameterStandardMap.limitingMap D_plus D_minus)
          (limPhysStepMat D_plus D_minus) (det_limPhysStepMat D_plus D_minus) x (m + 1))
      linarith
    have hopen : IsOpen { x : SmallParameterStandardMap.LimitingState | x.1 ≠ 0 } :=
      isOpen_ne.preimage continuous_fst
    have hzero : ∀ x, x.1 = 0 → F_phys x = 0 := fun x hx => by
      dsimp [F_phys]
      have h1 : SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
          (limPhysStepMat D_plus D_minus) x (m + 1) = 1 := by
        have haux : ∀ r : ℕ, SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
            (limPhysStepMat D_plus D_minus) x r = 1 := fun r => by
          induction r with
          | zero => rfl
          | succ r ih =>
              simp only [SmallParameterStandardMap.cocycleProdGen, ih, Matrix.mul_one]
              have hy : ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] x).1 = 0 := by
                rw [limitingMap_iter_fst, hx]
              simp [limPhysStepMat, hy]
        exact haux (m + 1)
      rw [h1]
      have hle1 : SmallParameterStandardMap.eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 := SmallParameterStandardMap.eucOpNorm_one_le
      have hge1 : 1 ≤ SmallParameterStandardMap.eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
        SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one Matrix.det_one
      rw [le_antisymm hle1 hge1, Real.log_one]
    refine measurable_of_isOpen fun V hV => ?_
    classical
    set U : Set SmallParameterStandardMap.LimitingState := { x | x.1 ≠ 0 }
    have hpre : F_phys ⁻¹' V = (U ∩ F_phys ⁻¹' V) ∪ (Uᶜ ∩ if (0 : ℝ) ∈ V then univ else ∅) := by
      ext x; by_cases hx : x.1 = 0
      · simp [U, hx, hzero x hx]
      · simp [U, hx]
    rw [hpre]
    have h1 : MeasurableSet (U ∩ F_phys ⁻¹' V) :=
      (hcont.isOpen_inter_preimage hopen hV).measurableSet
    have h2 : MeasurableSet (Uᶜ ∩ if (0 : ℝ) ∈ V then univ else ∅) := by
      split_ifs <;> simp [hopen.measurableSet.compl]
    exact h1.union h2
  -- Explicit upper bound and integrability of `F_phys` on `limitingMeasure C`
  set K_0 : ℝ := 2 * (2 + 2 * Real.pi * max |D_plus| |D_minus|)
  have hK0_ge4 : 4 ≤ K_0 := by dsimp [K_0]; nlinarith [Real.two_pi_pos, le_max_left |D_plus| |D_minus|, abs_nonneg D_plus]
  have hF_phys_bd : ∀ x : SmallParameterStandardMap.LimitingState, x.1 ∈ Ioo (-C) C → x.1 ≠ 0 →
      0 ≤ F_phys x ∧ F_phys x ≤ ((m + 1 : ℕ) : ℝ) * (Real.log (K_0 * (C + 1)) + max 0 (-Real.log |x.1|)) := by
    intro x hxC hx0
    have hge1 : 1 ≤ SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
        (limPhysStepMat D_plus D_minus) x (m + 1)) :=
      SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one
        (det_cocycleProdGen_one _ _ (det_limPhysStepMat D_plus D_minus) x (m + 1))
    refine ⟨Real.log_nonneg hge1, ?_⟩
    have hstep_le : ∀ r : ℕ, SmallParameterStandardMap.eucOpNorm
        (SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
          (limPhysStepMat D_plus D_minus) x r) ≤ (K_0 * (1 + |x.1|⁻¹)) ^ r := fun r => by
      induction r with
      | zero => simpa [SmallParameterStandardMap.cocycleProdGen] using SmallParameterStandardMap.eucOpNorm_one_le
      | succ r ih =>
          simp only [SmallParameterStandardMap.cocycleProdGen]
          have hy1 : ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] x).1 = x.1 :=
            limitingMap_iter_fst D_plus D_minus x r
          have h1 := eucOpNorm_limPhysStepMat_le D_plus D_minus
            ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] x) (hy1 ▸ hx0)
          rw [hy1] at h1
          exact (SmallParameterStandardMap.eucOpNorm_mul_le _ _).trans
            ((mul_le_mul h1 ih (SmallParameterStandardMap.eucOpNorm_nonneg _) (by positivity)).trans_eq (pow_succ' _ r).symm)
    have hlog1 : F_phys x ≤ ((m + 1 : ℕ) : ℝ) * Real.log (K_0 * (1 + |x.1|⁻¹)) := by
      calc F_phys x ≤ Real.log ((K_0 * (1 + |x.1|⁻¹)) ^ (m + 1)) :=
            Real.log_le_log (by linarith) (hstep_le (m + 1))
        _ = ((m + 1 : ℕ) : ℝ) * Real.log (K_0 * (1 + |x.1|⁻¹)) := Real.log_pow _ _
    have harg : K_0 * (1 + |x.1|⁻¹) ≤ K_0 * (C + 1) * Real.exp (max 0 (-Real.log |x.1|)) := by
      have habsC : |x.1| < C := abs_lt.mpr hxC
      have h1_le : 1 + |x.1|⁻¹ ≤ (C + 1) * |x.1|⁻¹ := by
        have hpos : 0 < |x.1| := abs_pos.mpr hx0
        have hmul : (1 + |x.1|⁻¹) * |x.1| ≤ (C + 1) * |x.1|⁻¹ * |x.1| := by
          rw [add_mul, one_mul, inv_mul_cancel₀ hpos.ne', mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          linarith
        exact le_of_mul_le_mul_right hmul hpos
      have hinv_e : |x.1|⁻¹ ≤ Real.exp (max 0 (-Real.log |x.1|)) := by
        calc |x.1|⁻¹ = Real.exp (-Real.log |x.1|) := by
              rw [Real.exp_neg, Real.exp_log (abs_pos.mpr hx0)]
          _ ≤ Real.exp (max 0 (-Real.log |x.1|)) := Real.exp_le_exp.mpr (le_max_right 0 _)
      calc K_0 * (1 + |x.1|⁻¹) ≤ K_0 * ((C + 1) * |x.1|⁻¹) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = K_0 * (C + 1) * |x.1|⁻¹ := by ring
        _ ≤ K_0 * (C + 1) * Real.exp (max 0 (-Real.log |x.1|)) :=
            mul_le_mul_of_nonneg_left hinv_e (by positivity)
    have hlog2 : Real.log (K_0 * (1 + |x.1|⁻¹)) ≤ Real.log (K_0 * (C + 1)) + max 0 (-Real.log |x.1|) := by
      calc Real.log (K_0 * (1 + |x.1|⁻¹))
          ≤ Real.log (K_0 * (C + 1) * Real.exp (max 0 (-Real.log |x.1|))) :=
            Real.log_le_log (by positivity) harg
        _ = Real.log (K_0 * (C + 1)) + max 0 (-Real.log |x.1|) := by
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    exact hlog1.trans (mul_le_mul_of_nonneg_left hlog2 (by positivity))
  have hF_phys_int : Integrable F_phys (SmallParameterStandardMap.limitingMeasure C) := by
    have hlog_int : Integrable (fun x : SmallParameterStandardMap.LimitingState => max 0 (-Real.log |x.1|))
        (SmallParameterStandardMap.limitingMeasure C) := by
      have h1d : IntegrableOn (fun s : ℝ => max 0 (-Real.log |s|)) (Ioo (-C) C) volume :=
        SmallParameterStandardMap.integrableOn_max_zero_neg_log_abs C
      have h1d_smul : Integrable (fun s : ℝ => max 0 (-Real.log |s|))
          ((ENNReal.ofReal (2 * C))⁻¹ • volume.restrict (Ioo (-C) C)) :=
        h1d.integrable.smul_measure
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      have : IsFiniteMeasure (((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)).prod SmallParameterStandardMap.radianArea) :=
        ⟨by
          have hcard : (Measure.count : Measure Bool) univ = 2 := by
            rw [Measure.count_univ, ENat.card_eq_coe_fintype_card]; simp
          rw [← univ_prod_univ, Measure.prod_prod, Measure.smul_apply, smul_eq_mul, hcard,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), radianArea_univ, mul_one]
          exact ENNReal.one_lt_top⟩
      exact h1d_smul.comp_fst _
    have hdom_int : Integrable (fun x : SmallParameterStandardMap.LimitingState =>
        ((m + 1 : ℕ) : ℝ) * (Real.log (K_0 * (C + 1)) + max 0 (-Real.log |x.1|)))
        (SmallParameterStandardMap.limitingMeasure C) :=
      ((integrable_const _).add hlog_int).const_mul _
    refine hdom_int.mono' hF_phys_meas.aestronglyMeasurable ?_
    filter_upwards [hlim_ae_strip] with x ⟨hxC, hx0⟩
    obtain ⟨h0, hle⟩ := hF_phys_bd x hxC hx0
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle
  have hint_lim_eq : ∫ x, F_lim x ∂SmallParameterStandardMap.limitingMeasure C =
      ∫ x, F_phys x ∂SmallParameterStandardMap.limitingMeasure C :=
    integral_congr_ae hF_lim_eq_phys_ae
  rw [hint_lim_eq]
  -- Unpack uniform pre-limit hypotheses once
  obtain ⟨M₀, hM₀_0, hflat_ev⟩ := pre.flat_chart
  obtain ⟨C₁, C₂, hC1, hC2, htail_ev⟩ := pre.stepBound_tail
  obtain ⟨M_rt, hMrt0, hrt_ev⟩ := pre.returnTime_asymp
  obtain ⟨_, _, _, _, _, hgerms_ev⟩ := pre.analytic_germs
  set M_tot : ℝ := M_rt + 1
  have hMtot_pos : 0 < M_tot := by dsimp [M_tot]; linarith
  -- ε-argument: pick `T` for pre-limit log-tail, then `δ` for both small-`|s|` tails
  rw [Metric.tendsto_atTop]; intro ε hε
  -- Step A: choose `T ≥ 1` so `(m + 1) * M_tot * 10 * C₂ * (T + 1) * exp(-T) < ε / 8`
  have hT_lim : Tendsto (fun T : ℝ => ((m + 1 : ℕ) : ℝ) * M_tot * (10 * C₂ * (T + 1) * Real.exp (-T)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (T + 1) * Real.exp (-T)) atTop (𝓝 0) := by
      have heq : (fun T : ℝ => (T + 1) * Real.exp (-T)) =
          fun T => Real.exp 1 * ((T + 1) ^ 1 * Real.exp (-(T + 1))) := by
        funext T; rw [pow_one, neg_add, Real.exp_add]
        have : Real.exp 1 * ((T + 1) * (Real.exp (-T) * Real.exp (-1))) =
            (T + 1) * Real.exp (-T) * (Real.exp 1 * Real.exp (-1)) := by ring
        rw [this, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [heq]
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.atTop_add tendsto_const_nhds)).const_mul (Real.exp 1)
    have h2 : (fun T : ℝ => ((m + 1 : ℕ) : ℝ) * M_tot * (10 * C₂ * (T + 1) * Real.exp (-T))) =
        fun T => (((m + 1 : ℕ) : ℝ) * M_tot * 10 * C₂) * ((T + 1) * Real.exp (-T)) := by
      funext T; ring
    rw [h2]; simpa using h1.const_mul (((m + 1 : ℕ) : ℝ) * M_tot * 10 * C₂)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hT_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 8 by positivity)))
  set T : ℝ := max 1 T₀
  have hT_ge1 : 1 ≤ T := le_max_left 1 T₀
  have hT_tail : ((m + 1 : ℕ) : ℝ) * M_tot * (10 * C₂ * (T + 1) * Real.exp (-T)) < ε / 8 :=
    hT₀ T (le_max_right 1 T₀)
  -- Step B: choose `δ ∈ (0, C / 4)` small via DCT on `limitingMeasure C`
  set χ₁_of : ℝ → ℝ → ℝ := fun δ s => max 0 (min 1 ((|s| - δ) / δ))
  have hχ₁_bds : ∀ {δ : ℝ}, 0 < δ → ∀ s, 0 ≤ χ₁_of δ s ∧ χ₁_of δ s ≤ 1 := fun _ s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ₁_zero : ∀ {δ : ℝ}, 0 < δ → ∀ s, |s| ≤ δ → χ₁_of δ s = 0 := fun {δ} hδ s hs => by
    dsimp [χ₁_of]
    have hle : (|s| - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  have hχ₁_one : ∀ {δ : ℝ}, 0 < δ → ∀ s, 2 * δ ≤ |s| → χ₁_of δ s = 1 := fun {δ} hδ s hs => by
    dsimp [χ₁_of]
    have hge : 1 ≤ (|s| - δ) / δ := (one_le_div hδ).mpr (by linarith)
    rw [min_eq_left hge, max_eq_right zero_le_one]
  have hχ₁_cont : ∀ {δ : ℝ}, Continuous (χ₁_of δ) := fun {δ} =>
    continuous_const.max (continuous_const.min ((continuous_abs.sub continuous_const).div_const δ))
  have hdct : Tendsto (fun j : ℕ =>
      ∫ x, (1 - χ₁_of ((C / 4) / ((j : ℝ) + 1)) x.1) * F_phys x ∂SmallParameterStandardMap.limitingMeasure C)
      atTop (𝓝 0) := by
    have hlim_zero : (∫ x, (0 : ℝ) ∂SmallParameterStandardMap.limitingMeasure C) = 0 := by simp
    rw [← hlim_zero]
    refine tendsto_integral_of_dominated_convergence F_phys ?_ hF_phys_int ?_ ?_
    · intro j
      exact ((continuous_const.sub (hχ₁_cont.comp continuous_fst)).measurable.mul hF_phys_meas).aestronglyMeasurable
    · intro j
      have hδj : 0 < (C / 4) / ((j : ℝ) + 1) := by positivity
      filter_upwards [hlim_ae_strip] with x ⟨hxC, hx0⟩
      obtain ⟨h0, _⟩ := hF_phys_bd x hxC hx0
      have hb := hχ₁_bds hδj x.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) h0)]
      nlinarith
    · filter_upwards [hlim_ae_strip] with x ⟨_, hx0⟩
      have hpos : 0 < |x.1| := abs_pos.mpr hx0
      refine tendsto_const_nhds.congr' ?_
      have hev : ∀ᶠ j : ℕ in atTop, 2 * ((C / 4) / ((j : ℝ) + 1)) ≤ |x.1| := by
        obtain ⟨N, hN⟩ := exists_nat_gt (C / (2 * |x.1|))
        refine eventually_atTop.mpr ⟨N, fun j hj => ?_⟩
        have hlt : C / (2 * |x.1|) < (j : ℝ) + 1 := hN.trans_le (by exact_mod_cast (Nat.le_succ_of_le hj))
        rw [div_lt_iff₀ (by positivity : 0 < 2 * |x.1|)] at hlt
        rw [show 2 * ((C / 4) / ((j : ℝ) + 1)) = C / (2 * ((j : ℝ) + 1)) by field_simp; ring,
          div_le_iff₀ (by positivity : 0 < 2 * ((j : ℝ) + 1))]
        linarith
      filter_upwards [hev] with j hj
      rw [hχ₁_one (by positivity) x.1 hj, sub_self, zero_mul]
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp (hdct.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))
  obtain ⟨j₂, hj₂⟩ := exists_nat_gt ((((m + 1 : ℕ) : ℝ) * M_tot * (1 + T)) / (ε / 8))
  set j₀ : ℕ := max j₁ j₂
  set δ : ℝ := (C / 4) / ((j₀ : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_leC4 : δ ≤ C / 4 := by
    dsimp [δ]; exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j₀])
  have hlim_tail_lt : ∫ x, (1 - χ₁_of δ x.1) * F_phys x ∂SmallParameterStandardMap.limitingMeasure C < ε / 4 :=
    hj₁ j₀ (le_max_left j₁ j₂)
  have hδ_pre_lt : ((m + 1 : ℕ) : ℝ) * M_tot * (1 + T) * (2 * δ / C) < ε / 8 := by
    have hlt : (((m + 1 : ℕ) : ℝ) * M_tot * (1 + T)) / (ε / 8) < (j₀ : ℝ) + 1 :=
      hj₂.trans_le (by exact_mod_cast (Nat.le_succ_of_le (le_max_right j₁ j₂)))
    have hsimp : 2 * δ / C = 1 / (2 * ((j₀ : ℝ) + 1)) := by dsimp [δ]; field_simp [hC0.ne']; ring
    rw [hsimp]
    rw [div_lt_iff₀ (by positivity : 0 < ε / 8)] at hlt
    rw [mul_one_div, div_lt_iff₀ (by positivity : 0 < 2 * ((j₀ : ℝ) + 1))]
    nlinarith only [hlt, hε, Nat.cast_nonneg (α := ℝ) j₀]
  -- Step C: construct globally continuous & bounded cutoff observable `ψ(x) = χ(x.1) * F_phys(x)`
  set χ₁ : ℝ → ℝ := χ₁_of δ
  set χ₂ : ℝ → ℝ := fun s => max 0 (min 1 (2 - |s| / (C + 1)))
  have hχ₂_cont : Continuous χ₂ :=
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_abs.div_const (C + 1))))
  have hχ₂_bds : ∀ s, 0 ≤ χ₂ s ∧ χ₂ s ≤ 1 := fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ₂_one : ∀ s, |s| ≤ C + 1 → χ₂ s = 1 := fun s hs => by
    dsimp [χ₂]
    have hdiv : |s| / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr hs
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  set χ : ℝ → ℝ := fun s => χ₁ s * χ₂ s
  set ψ : SmallParameterStandardMap.LimitingState → ℝ := fun x => χ x.1 * F_phys x
  have hψ_cont : Continuous ψ := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : |x.1| < δ
    · have hev : ψ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        have hopen : IsOpen { y : SmallParameterStandardMap.LimitingState | |y.1| < δ } :=
          isOpen_Iio.preimage (continuous_abs.comp continuous_fst)
        filter_upwards [hopen.mem_nhds hx] with y hy
        dsimp [ψ, χ, χ₁]; rw [hχ₁_zero hδ_pos y.1 (le_of_lt hy), zero_mul, zero_mul]
      exact continuousAt_const.congr hev.symm
    · have hx0 : x.1 ≠ 0 := fun h0 => hx (by rw [h0, abs_zero]; exact hδ_pos)
      have hopen : IsOpen { y : SmallParameterStandardMap.LimitingState | y.1 ≠ 0 } := isOpen_ne.preimage continuous_fst
      have hFp_at : ContinuousAt F_phys x := by
        refine (ContinuousOn.log (SmallParameterStandardMap.continuous_eucOpNorm.comp_continuousOn
          (continuousOn_limPhysCocycle D_plus D_minus (m + 1))) (fun y _ => ?_)).continuousAt
            (hopen.mem_nhds hx0)
        have hge1 := SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one
          (det_cocycleProdGen_one (SmallParameterStandardMap.limitingMap D_plus D_minus)
            (limPhysStepMat D_plus D_minus) (det_limPhysStepMat D_plus D_minus) y (m + 1))
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one hge1)
      exact (((hχ₁_cont.mul hχ₂_cont).comp continuous_fst).continuousAt).mul hFp_at
  have hψ_bd : ∃ B_ψ : ℝ, ∀ x, |ψ x| ≤ B_ψ := by
    refine ⟨((m + 1 : ℕ) : ℝ) * Real.log (K_0 * (1 + δ⁻¹)), fun x => ?_⟩
    by_cases hx1 : |x.1| ≤ δ
    · dsimp [ψ, χ, χ₁]; rw [hχ₁_zero hδ_pos x.1 hx1, zero_mul, zero_mul, abs_zero]
      have harg : 1 ≤ K_0 * (1 + δ⁻¹) := by nlinarith [inv_pos.mpr hδ_pos]
      exact mul_nonneg (by positivity) (Real.log_nonneg harg)
    · push Not at hx1
      have hx0 : x.1 ≠ 0 := fun h0 => by rw [h0, abs_zero] at hx1; linarith
      have hge1 : 1 ≤ SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
          (limPhysStepMat D_plus D_minus) x (m + 1)) :=
        SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one
          (det_cocycleProdGen_one _ _ (det_limPhysStepMat D_plus D_minus) x (m + 1))
      have hFp_nonneg : 0 ≤ F_phys x := Real.log_nonneg hge1
      have hstep_le : ∀ r : ℕ, SmallParameterStandardMap.eucOpNorm
          (SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
            (limPhysStepMat D_plus D_minus) x r) ≤ (K_0 * (1 + δ⁻¹)) ^ r := fun r => by
        induction r with
        | zero => simpa [SmallParameterStandardMap.cocycleProdGen] using SmallParameterStandardMap.eucOpNorm_one_le
        | succ r ih =>
            simp only [SmallParameterStandardMap.cocycleProdGen]
            have hy1 : ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] x).1 = x.1 :=
              limitingMap_iter_fst D_plus D_minus x r
            have h1 := eucOpNorm_limPhysStepMat_le D_plus D_minus
              ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] x) (hy1 ▸ hx0)
            rw [hy1] at h1
            have hinv : |x.1|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos hx1.le
            have h1' : SmallParameterStandardMap.eucOpNorm (limPhysStepMat D_plus D_minus
                ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] x)) ≤ K_0 * (1 + δ⁻¹) :=
              h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            exact (SmallParameterStandardMap.eucOpNorm_mul_le _ _).trans
              ((mul_le_mul h1' ih (SmallParameterStandardMap.eucOpNorm_nonneg _) (by positivity)).trans_eq (pow_succ' _ r).symm)
      have hFp_le : F_phys x ≤ ((m + 1 : ℕ) : ℝ) * Real.log (K_0 * (1 + δ⁻¹)) := by
        calc F_phys x ≤ Real.log ((K_0 * (1 + δ⁻¹)) ^ (m + 1)) :=
              Real.log_le_log (by linarith) (hstep_le (m + 1))
          _ = ((m + 1 : ℕ) : ℝ) * Real.log (K_0 * (1 + δ⁻¹)) := Real.log_pow _ _
      have hχ_b : 0 ≤ χ x.1 ∧ χ x.1 ≤ 1 :=
        ⟨mul_nonneg (hχ₁_bds hδ_pos x.1).1 (hχ₂_bds x.1).1,
         (mul_le_mul (hχ₁_bds hδ_pos x.1).2 (hχ₂_bds x.1).2 (hχ₂_bds x.1).1 zero_le_one).trans_eq (mul_one 1)⟩
      dsimp [ψ]; rw [abs_mul, abs_of_nonneg hχ_b.1, abs_of_nonneg hFp_nonneg]
      calc χ x.1 * F_phys x ≤ 1 * (((m + 1 : ℕ) : ℝ) * Real.log (K_0 * (1 + δ⁻¹))) :=
            mul_le_mul hχ_b.2 hFp_le hFp_nonneg zero_le_one
        _ = ((m + 1 : ℕ) : ℝ) * Real.log (K_0 * (1 + δ⁻¹)) := one_mul _
  -- Weak convergence of `ψ ∘ fastLift` and `(1 - χ₁) ∘ fastLift`
  have hlim_ψ := onePoint_fastLift_tendsto_seq pre hsplit hC0 hks_pos hks_zero ψ hψ_cont hψ_bd
  have hlim_tail := onePoint_fastLift_tendsto_seq pre hsplit hC0 hks_pos hks_zero
    (fun x => 1 - χ₁ x.1)
    (continuous_const.sub (hχ₁_cont.comp continuous_fst))
    ⟨1, fun x => by
      rw [abs_of_nonneg (by linarith [(hχ₁_bds hδ_pos x.1).2])]; linarith [(hχ₁_bds hδ_pos x.1).1]⟩
  have htail_lim_le : ∫ x, (1 - χ₁ x.1) ∂SmallParameterStandardMap.limitingMeasure C ≤ 2 * δ / C := by
    have hsub : ∀ x, 1 - χ₁ x.1 ≤ { y : SmallParameterStandardMap.LimitingState | |y.1| < 2 * δ }.indicator (fun _ => (1 : ℝ)) x := by
      intro x; by_cases hx : |x.1| < 2 * δ
      · simp [Set.indicator, hx]; exact (hχ₁_bds hδ_pos x.1).1
      · push Not at hx
        rw [Set.indicator_of_notMem (show x ∉ { y : SmallParameterStandardMap.LimitingState | |y.1| < 2 * δ } from not_lt.mpr hx),
          show χ₁ x.1 = 1 from hχ₁_one hδ_pos x.1 hx, sub_self]
    have hms : MeasurableSet { y : SmallParameterStandardMap.LimitingState | |y.1| < 2 * δ } :=
      measurableSet_lt (continuous_abs.comp continuous_fst).measurable measurable_const
    have hint1 : Integrable (fun x : SmallParameterStandardMap.LimitingState => 1 - χ₁ x.1) (SmallParameterStandardMap.limitingMeasure C) :=
      Integrable.of_bound (continuous_const.sub (hχ₁_cont.comp continuous_fst)).measurable.aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχ₁_bds hδ_pos x.1).2])]; linarith [(hχ₁_bds hδ_pos x.1).1])
    have hint2 : Integrable ({ y : SmallParameterStandardMap.LimitingState | |y.1| < 2 * δ }.indicator (fun _ => (1 : ℝ)))
        (SmallParameterStandardMap.limitingMeasure C) := (integrable_const 1).indicator hms
    have hle := integral_mono hint1 hint2 hsub
    rw [integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hle
    have hmeas_eq : { y : SmallParameterStandardMap.LimitingState | |y.1| < 2 * δ } =
        Ioo (-(2 * δ)) (2 * δ) ×ˢ (univ : Set (Bool × SmallParameterStandardMap.RadianTorus)) := by
      ext y; simp [abs_lt]
    rw [hmeas_eq, SmallParameterStandardMap.limitingMeasure, Measure.prod_prod] at hle
    have hbr : (((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)).prod SmallParameterStandardMap.radianArea) univ = 1 := by
      have hcard : (Measure.count : Measure Bool) univ = 2 := by
        rw [Measure.count_univ, ENat.card_eq_coe_fintype_card]; simp
      rw [← univ_prod_univ, Measure.prod_prod, Measure.smul_apply, smul_eq_mul, hcard,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), radianArea_univ, mul_one]
    rw [hbr, mul_one, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo (by linarith) (by linarith)), Real.volume_Ioo,
      show 2 * δ - -(2 * δ) = 4 * δ by ring, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hle
    exact hle.trans_eq (by field_simp [hC0.ne']; ring)
  -- Compare `∫ ψ ∂μ_*` with `∫ F_phys ∂μ_*`
  have hlim_piece3 : |(∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C) -
      ∫ x, F_phys x ∂SmallParameterStandardMap.limitingMeasure C| < ε / 4 := by
    have hψ_int : Integrable ψ (SmallParameterStandardMap.limitingMeasure C) := by
      obtain ⟨B_ψ, hB_ψ⟩ := hψ_bd
      exact Integrable.of_bound hψ_cont.measurable.aestronglyMeasurable B_ψ
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB_ψ x)
    have hdiff_ae : ∀ᵐ x ∂SmallParameterStandardMap.limitingMeasure C, F_phys x - ψ x = (1 - χ₁ x.1) * F_phys x := by
      filter_upwards [hlim_ae_strip] with x ⟨hxC, _⟩
      have hx_le : |x.1| ≤ C + 1 := by linarith [(abs_lt.mpr hxC)]
      dsimp [ψ, χ]; rw [hχ₂_one x.1 hx_le, mul_one]; ring
    rw [abs_sub_comm, ← integral_sub hF_phys_int hψ_int, integral_congr_ae hdiff_ae]
    have hnonneg : 0 ≤ ∫ x, (1 - χ₁ x.1) * F_phys x ∂SmallParameterStandardMap.limitingMeasure C := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hlim_ae_strip] with x ⟨hxC, hx0⟩
      exact mul_nonneg (by linarith [(hχ₁_bds hδ_pos x.1).2]) (hF_phys_bd x hxC hx0).1
    rw [abs_of_nonneg hnonneg]; exact hlim_tail_lt
  -- Gather all eventual conditions in `n`
  have hbulk_ev := cocycleProd_log_eucOpNorm_close_ev hρ_pos hρ_lt loc pre hsplit hβ_lt hb_lower
    hks_pos hks_zero hDp hDm hC4 m hδ_pos (by linarith) (show (0 : ℝ) < ε / 8 by positivity)
  have hψ_ev := hlim_ψ.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < ε / 8 by positivity))
  have htail_margin : 0 < (ε / 8 - ((m + 1 : ℕ) : ℝ) * M_tot * (1 + T) * (2 * δ / C)) /
      (((m + 1 : ℕ) : ℝ) * M_tot * (1 + T)) := by
    have : 0 < ε / 8 - ((m + 1 : ℕ) : ℝ) * M_tot * (1 + T) * (2 * δ / C) := by linarith
    positivity
  have htail_ev_n := hlim_tail.eventually (Iio_mem_nhds (show (∫ x, (1 - χ₁ x.1) ∂SmallParameterStandardMap.limitingMeasure C) <
    2 * δ / C + (ε / 8 - ((m + 1 : ℕ) : ℝ) * M_tot * (1 + T) * (2 * δ / C)) /
      (((m + 1 : ℕ) : ℝ) * M_tot * (1 + T)) by linarith))
  have hh_M0 : ∀ᶠ n in atTop, 0 < h_mult (ks n) ∧ h_mult (ks n) * M₀ ≤ 1 := by
    have hh0 : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0) := by
      have h_a : Tendsto (fun n => SmallParameterStandardMap.aScale (ks n)) atTop (𝓝 0) := by
        have hc : Continuous SmallParameterStandardMap.aScale := by
          unfold SmallParameterStandardMap.aScale
          exact (Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)
        have h0 : SmallParameterStandardMap.aScale 0 = 0 := by unfold SmallParameterStandardMap.aScale; norm_num
        simpa [h0, Function.comp_def] using (hc.tendsto 0).comp hks_zero
      have hmul := (hsplit.h_asymp.comp hks_gt).mul (h_a.const_mul 3)
      have hzero : (1 : ℝ) * (3 * 0) = 0 := by norm_num
      rw [hzero] at hmul
      refine hmul.congr' ?_
      filter_upwards [Eventually.of_forall hks_pos] with n hn
      have ha_pos : 0 < SmallParameterStandardMap.aScale (ks n) := by unfold SmallParameterStandardMap.aScale; positivity
      dsimp only [Function.comp_def]; field_simp [ha_pos.ne']
    filter_upwards [hks_gt.eventually hsplit.pos_h,
      (hh0.mul_const M₀).eventually (Iic_mem_nhds (by linarith : (0 : ℝ) * M₀ < 1))] with n h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hbulk_ev.and (hψ_ev.and (htail_ev_n.and (hh_M0.and
    ((hks_gt.eventually hflat_ev).and ((hks_gt.eventually htail_ev).and
      ((hks_gt.eventually hrt_ev).and (hks_gt.eventually hgerms_ev))))))))
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hbulk_n, hψ_n, htail_n, ⟨hh_pos, hhM0⟩, hflat_n, hst_n, hrt_n, hgm_n⟩ := hN₀ n hn
  set k := ks n
  set μ := (pre.sec k).prob
  set R := (pre.sec k).returnMap
  have hprob_univ : μ univ = 1 := by
    have h1 : μ (pre.goodCarrier k) ≤ μ univ := measure_mono (subset_univ _)
    have h2 : μ univ ≤ 1 := by
      dsimp only [μ, SmallParameterStandardMap.ReturnSection.prob]
      rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
      exact ENNReal.inv_mul_le_one _
    exact le_antisymm h2 (hgm_n.2.2.2.2.1 ▸ h1)
  have : IsFiniteMeasure μ := ⟨by rw [hprob_univ]; exact ENNReal.one_lt_top⟩
  have hgood_ae : ∀ᵐ z ∂μ, z ∈ pre.goodCarrier k := by
    rw [ae_iff, show { z | z ∉ pre.goodCarrier k } = (pre.goodCarrier k)ᶜ from rfl]
    have h1 : μ (pre.goodCarrier k) + μ (pre.goodCarrier k)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right (pre.measurable_goodCarrier k).compl, union_compl_self, hprob_univ]
    rw [hgm_n.2.2.2.2.1] at h1
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using h1)
  -- Pre-limit integrability & domination by `∑ r < m + 1, M_tot * g(R^[r] z)`
  set g : SmallParameterStandardMap.Torus → ℝ := fun z => 1 + max 0 (Real.log ((pre.sec k).stepBound z))
  obtain ⟨hg_int, hg_tail⟩ := log_stepBound_tail_integral_le hprob_univ
    (pre.sec k).measurable_stepBound hC2 hst_n.2.2
  have hmp_iter : ∀ r : ℕ, MeasurePreserving (R^[r]) μ μ := fun r => hflat_n.1.iterate r
  have hgr_int : ∀ r : ℕ, Integrable (fun z => g (R^[r] z)) μ := fun r =>
    (hmp_iter r).integrable_comp_of_integrable hg_int
  have hF_pre_meas : Measurable (F_pre n) := by
    have hcoc_meas : ∀ r : ℕ, Measurable (fun z => SmallParameterStandardMap.cocycleProd R (pre.sec k).returnDeriv z r) := fun r => by
      induction r with
      | zero => exact measurable_const
      | succ r ih =>
          change Measurable (fun z => (pre.sec k).returnDeriv (R^[r] z) *
            SmallParameterStandardMap.cocycleProd R (pre.sec k).returnDeriv z r)
          exact SmallParameterStandardMap.measurable_matrix_mul
            ((pre.sec k).measurable_returnDeriv.comp (hflat_n.1.measurable.iterate r)) ih
    exact Real.measurable_log.comp (SmallParameterStandardMap.continuous_eucOpNorm.measurable.comp (hcoc_meas (m + 1)))
  have hstep_dom_ae : ∀ᵐ z ∂μ,
      0 ≤ Real.log (SmallParameterStandardMap.eucOpNorm ((pre.sec k).returnDeriv z)) ∧
      Real.log (SmallParameterStandardMap.eucOpNorm ((pre.sec k).returnDeriv z)) ≤ M_tot * g z := by
    filter_upwards [hgood_ae, hrt_n, hst_n.2.1] with z hz hrt_z hst_z
    have hdet1 : ((pre.sec k).returnDeriv z).det = 1 := (hgm_n.2.2.2.2.2 z hz).2.2.2.2.1
    have hge1 : 1 ≤ SmallParameterStandardMap.eucOpNorm ((pre.sec k).returnDeriv z) :=
      SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one hdet1
    refine ⟨Real.log_nonneg hge1, ?_⟩
    set s' := (pre.sec k).action (h_mult k) (R z)
    have hBz_eq : (pre.sec k).stepBound z =
        C₁ * (1 + |(pre.sec k).action (h_mult k) z|⁻¹ + |s'|⁻¹) := hst_z.2.2
    have hinv_le : |s'|⁻¹ ≤ (pre.sec k).stepBound z := by
      rw [hBz_eq]
      have h1 : 0 ≤ |(pre.sec k).action (h_mult k) z|⁻¹ := by positivity
      have h2 : 0 ≤ |s'|⁻¹ := by positivity
      nlinarith only [hC1, h1, h2]
    have hlog_le : max 0 (Real.log |s'|⁻¹) ≤ max 0 (Real.log ((pre.sec k).stepBound z)) := by
      apply max_le_max_left 0
      exact Real.log_le_log (inv_pos.mpr (abs_pos.mpr hst_z.2.1)) hinv_le
    have h1 := hrt_z.2
    have hmax0 : 0 ≤ max 0 (Real.log ((pre.sec k).stepBound z)) := le_max_left 0 _
    dsimp only [M_tot, g]
    nlinarith only [h1, hlog_le, hMrt0, hmax0]
  have hF_pre_dom_ae : ∀ᵐ z ∂μ,
      0 ≤ F_pre n z ∧ F_pre n z ≤ ∑ r ∈ Finset.range (m + 1), M_tot * g (R^[r] z) := by
    have hall : ∀ᵐ z ∂μ, ∀ r : ℕ,
        0 ≤ Real.log (SmallParameterStandardMap.eucOpNorm ((pre.sec k).returnDeriv (R^[r] z))) ∧
        Real.log (SmallParameterStandardMap.eucOpNorm ((pre.sec k).returnDeriv (R^[r] z))) ≤ M_tot * g (R^[r] z) ∧
        ((pre.sec k).returnDeriv (R^[r] z)).det = 1 := by
      refine ae_all_iff.mpr fun r => ?_
      have h1 : ∀ᵐ z ∂μ,
          0 ≤ Real.log (SmallParameterStandardMap.eucOpNorm ((pre.sec k).returnDeriv (R^[r] z))) ∧
          Real.log (SmallParameterStandardMap.eucOpNorm ((pre.sec k).returnDeriv (R^[r] z))) ≤ M_tot * g (R^[r] z) :=
        (hmp_iter r).quasiMeasurePreserving.ae hstep_dom_ae
      have h2 : ∀ᵐ z ∂μ, ((pre.sec k).returnDeriv (R^[r] z)).det = 1 :=
        (hmp_iter r).quasiMeasurePreserving.ae (by
          filter_upwards [hgood_ae] with z hz; exact (hgm_n.2.2.2.2.2 z hz).2.2.2.2.1)
      filter_upwards [h1, h2] with z h1z h2z; exact ⟨h1z.1, h1z.2, h2z⟩
    filter_upwards [hall] with z hz
    have haux : ∀ j : ℕ, j ≤ m + 1 →
        (SmallParameterStandardMap.cocycleProd R (pre.sec k).returnDeriv z j).det = 1 ∧
        Real.log (SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.cocycleProd R (pre.sec k).returnDeriv z j)) ≤
          ∑ r ∈ Finset.range j, M_tot * g (R^[r] z) := by
      intro j
      induction j with
      | zero =>
          intro _
          refine ⟨by simp [SmallParameterStandardMap.cocycleProd, SmallParameterStandardMap.cocycleProdGen], ?_⟩
          simp only [SmallParameterStandardMap.cocycleProd, SmallParameterStandardMap.cocycleProdGen, Finset.range_zero, Finset.sum_empty]
          have h1 : SmallParameterStandardMap.eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
            le_antisymm SmallParameterStandardMap.eucOpNorm_one_le (SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one Matrix.det_one)
          rw [h1, Real.log_one]
      | succ j ih =>
          intro hj
          obtain ⟨hdet_j, hle_j⟩ := ih (Nat.le_of_succ_le hj)
          obtain ⟨_, hstep_le, hdet_s⟩ := hz j
          have hdet_succ : (SmallParameterStandardMap.cocycleProd R (pre.sec k).returnDeriv z (j + 1)).det = 1 := by
            unfold SmallParameterStandardMap.cocycleProd at hdet_j ⊢
            simp only [SmallParameterStandardMap.cocycleProdGen, Matrix.det_mul, hdet_s, hdet_j, one_mul]
          refine ⟨hdet_succ, ?_⟩
          have hA1 : 1 ≤ SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.cocycleProd R (pre.sec k).returnDeriv z (j + 1)) :=
            SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one hdet_succ
          have hB1 : 1 ≤ SmallParameterStandardMap.eucOpNorm ((pre.sec k).returnDeriv (R^[j] z)) :=
            SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one hdet_s
          have hC1' : 1 ≤ SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.cocycleProd R (pre.sec k).returnDeriv z j) :=
            SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one hdet_j
          have hmul : SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.cocycleProd R (pre.sec k).returnDeriv z (j + 1)) ≤
              SmallParameterStandardMap.eucOpNorm ((pre.sec k).returnDeriv (R^[j] z)) *
                SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.cocycleProd R (pre.sec k).returnDeriv z j) :=
            SmallParameterStandardMap.eucOpNorm_mul_le _ _
          have hlog := Real.log_le_log (by linarith) hmul
          rw [Real.log_mul (by linarith) (by linarith)] at hlog
          rw [Finset.sum_range_succ]; linarith
    obtain ⟨hdet_m, hle_m⟩ := haux (m + 1) le_rfl
    exact ⟨Real.log_nonneg (SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one hdet_m), hle_m⟩
  have hF_pre_int : Integrable (F_pre n) μ := by
    have hsum_int : Integrable (fun z => ∑ r ∈ Finset.range (m + 1), M_tot * g (R^[r] z)) μ :=
      integrable_finsetSum _ fun r _ => (hgr_int r).const_mul M_tot
    refine hsum_int.mono' hF_pre_meas.aestronglyMeasurable ?_
    filter_upwards [hF_pre_dom_ae] with z ⟨h0, hle⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle
  have hχ₁_k_meas : Measurable (fun z => χ₁ ((pre.sec k).action (h_mult k) z)) :=
    hχ₁_cont.measurable.comp (measurable_const.mul (pre.sec k).measurable_energy)
  have hχ₁F_int : Integrable (fun z => χ₁ ((pre.sec k).action (h_mult k) z) * F_pre n z) μ := by
    refine hF_pre_int.mono' (hχ₁_k_meas.mul hF_pre_meas).aestronglyMeasurable ?_
    filter_upwards [hF_pre_dom_ae] with z ⟨h0, _⟩
    have hb := hχ₁_bds hδ_pos ((pre.sec k).action (h_mult k) z)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg h0]
    exact mul_le_of_le_one_left h0 hb.2
  have hψ_k_int : Integrable (fun z => ψ (pre.fastLift k z)) μ := by
    obtain ⟨B_ψ, hB_ψ⟩ := hψ_bd
    exact Integrable.of_bound (hψ_cont.measurable.comp (pre.measurable_fastLift k)).aestronglyMeasurable B_ψ
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB_ψ _)
  have htail_k_int : Integrable (fun z => 1 - χ₁ ((pre.sec k).action (h_mult k) z)) μ :=
    Integrable.of_bound (measurable_const.sub hχ₁_k_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        have hb := hχ₁_bds hδ_pos ((pre.sec k).action (h_mult k) z)
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hb.2])]
        linarith [hb.1])
  -- Piece 1: `|∫ χ₁ * F_pre - ∫ ψ ∘ fastLift| ≤ ε / 8`
  have hpiece1 : |(∫ z, χ₁ ((pre.sec k).action (h_mult k) z) * F_pre n z ∂μ) -
      ∫ z, ψ (pre.fastLift k z) ∂μ| ≤ ε / 8 := by
    rw [← integral_sub hχ₁F_int hψ_k_int]
    refine abs_integral_le_integral_abs.trans ?_
    have hpt : ∀ᵐ z ∂μ, |χ₁ ((pre.sec k).action (h_mult k) z) * F_pre n z - ψ (pre.fastLift k z)| ≤ ε / 8 := by
      filter_upwards [hgood_ae] with z hz
      set s := (pre.sec k).action (h_mult k) z
      have hs_le : |s| ≤ C + 1 := by
        obtain ⟨_, _, _, _, hgood_flat, _, _, _⟩ := hflat_n.2
        have hen := (hgood_flat z hz).1
        have hmul := mul_lt_mul_of_pos_left hen hh_pos
        rw [mul_add, mul_div_cancel₀ _ hh_pos.ne'] at hmul
        dsimp [s, SmallParameterStandardMap.ReturnSection.action]
        rw [abs_mul, abs_of_pos hh_pos]; linarith
      have hψ_eq : ψ (pre.fastLift k z) = χ₁ s * F_phys (pre.fastLift k z) := by
        dsimp [ψ, χ]; change χ₁ s * χ₂ s * F_phys (pre.fastLift k z) = _
        rw [hχ₂_one s hs_le, mul_one]
      rw [hψ_eq, ← mul_sub, abs_mul, abs_of_nonneg (hχ₁_bds hδ_pos s).1]
      rcases le_or_gt |s| δ with hle | hgt
      · rw [hχ₁_zero hδ_pos s hle, zero_mul]; positivity
      · have hcl := hbulk_n z hz hgt.le hs_le
        calc χ₁ s * |F_pre n z - F_phys (pre.fastLift k z)|
            ≤ 1 * (ε / 8) := mul_le_mul (hχ₁_bds hδ_pos s).2 hcl.le (abs_nonneg _) zero_le_one
          _ = ε / 8 := one_mul _
    calc (∫ z, |χ₁ ((pre.sec k).action (h_mult k) z) * F_pre n z - ψ (pre.fastLift k z)| ∂μ)
        ≤ ∫ _ : SmallParameterStandardMap.Torus, (ε / 8) ∂μ :=
          integral_mono_ae (hχ₁F_int.sub hψ_k_int).abs (integrable_const _) hpt
      _ = ε / 8 := by rw [integral_const, Measure.real_def, hprob_univ, ENNReal.toReal_one, one_smul]
  -- Piece 4: `|∫ (1 - χ₁) * F_pre| < ε / 4`
  have hpiece4 : |∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * F_pre n z ∂μ| < ε / 4 := by
    have hnonneg : 0 ≤ ∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * F_pre n z ∂μ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hF_pre_dom_ae] with z ⟨h0, _⟩
      have hb := hχ₁_bds hδ_pos ((pre.sec k).action (h_mult k) z)
      exact mul_nonneg (by linarith [hb.2]) h0
    rw [abs_of_nonneg hnonneg]
    have h1χF_int : Integrable (fun z => (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * F_pre n z) μ := by
      have : (fun z => (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * F_pre n z) =
          fun z => F_pre n z - χ₁ ((pre.sec k).action (h_mult k) z) * F_pre n z := by funext z; ring
      rw [this]; exact hF_pre_int.sub hχ₁F_int
    have hterm_all : ∀ r : ℕ,
        Integrable (fun z => (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * (M_tot * g (R^[r] z))) μ ∧
        ∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * (M_tot * g (R^[r] z)) ∂μ ≤
          M_tot * ((1 + T) * (∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) ∂μ) +
            10 * C₂ * (T + 1) * Real.exp (-T)) := fun r =>
      prelimit_tail_term_le hMtot_pos.le (by linarith only [hT_ge1]) hflat_n.1
        (measurable_const.sub hχ₁_k_meas)
        (fun z => by
          have hb : 0 ≤ χ₁ ((pre.sec k).action (h_mult k) z) ∧
              χ₁ ((pre.sec k).action (h_mult k) z) ≤ 1 := hχ₁_bds hδ_pos _
          change 0 ≤ 1 - χ₁ ((pre.sec k).action (h_mult k) z) ∧
            1 - χ₁ ((pre.sec k).action (h_mult k) z) ≤ 1
          exact ⟨by linarith only [hb.2], by linarith only [hb.1]⟩)
        htail_k_int (pre.sec k).measurable_stepBound hg_int (hg_tail T (by linarith only [hT_ge1])) r
    have hsum_le : ∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * F_pre n z ∂μ ≤
        ∑ r ∈ Finset.range (m + 1),
          ∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * (M_tot * g (R^[r] z)) ∂μ := by
      have hint_r : ∀ r ∈ Finset.range (m + 1),
          Integrable (fun z => (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * (M_tot * g (R^[r] z))) μ :=
        fun r _ => (hterm_all r).1
      rw [← integral_finsetSum _ hint_r]
      refine integral_mono_ae h1χF_int (integrable_finsetSum _ hint_r) ?_
      filter_upwards [hF_pre_dom_ae] with z ⟨_, hle⟩
      have hb := hχ₁_bds hδ_pos ((pre.sec k).action (h_mult k) z)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hle (by linarith [hb.2])
    have hsum_bd : ∑ r ∈ Finset.range (m + 1),
        ∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * (M_tot * g (R^[r] z)) ∂μ ≤
        ((m + 1 : ℕ) : ℝ) * M_tot * ((1 + T) * (∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) ∂μ) +
          10 * C₂ * (T + 1) * Real.exp (-T)) := by
      calc ∑ r ∈ Finset.range (m + 1),
              ∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * (M_tot * g (R^[r] z)) ∂μ
          ≤ ∑ _r ∈ Finset.range (m + 1),
              M_tot * ((1 + T) * (∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) ∂μ) +
                10 * C₂ * (T + 1) * Real.exp (-T)) := Finset.sum_le_sum fun r _ => (hterm_all r).2
        _ = ((m + 1 : ℕ) : ℝ) * M_tot * ((1 + T) * (∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) ∂μ) +
              10 * C₂ * (T + 1) * Real.exp (-T)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    have htail_val_lt : ((m + 1 : ℕ) : ℝ) * M_tot * (1 + T) *
        (∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) ∂μ) < ε / 8 := by
      set A_t : ℝ := ((m + 1 : ℕ) : ℝ) * M_tot * (1 + T)
      have hAt_pos : 0 < A_t := by dsimp [A_t]; positivity
      have h1 : (∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) ∂μ) <
          2 * δ / C + (ε / 8 - A_t * (2 * δ / C)) / A_t := htail_n
      have hmul := mul_lt_mul_of_pos_left h1 hAt_pos
      rw [mul_add, mul_div_cancel₀ _ hAt_pos.ne'] at hmul
      linarith only [hmul]
    have hcomb := hsum_le.trans hsum_bd
    have hdist_r : ((m + 1 : ℕ) : ℝ) * M_tot *
        ((1 + T) * (∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) ∂μ) +
          10 * C₂ * (T + 1) * Real.exp (-T)) =
        ((m + 1 : ℕ) : ℝ) * M_tot * (1 + T) * (∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) ∂μ) +
        ((m + 1 : ℕ) : ℝ) * M_tot * (10 * C₂ * (T + 1) * Real.exp (-T)) := by ring
    linarith only [hcomb, hdist_r, htail_val_lt, hT_tail]
  -- Combine all 4 pieces
  have hpiece2 : |(∫ z, ψ (pre.fastLift k z) ∂μ) - ∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C| < ε / 8 := by
    simpa [Metric.mem_ball, Real.dist_eq, μ, k] using hψ_n
  have hdecomp : (∫ z, F_pre n z ∂μ) - ∫ x, F_phys x ∂SmallParameterStandardMap.limitingMeasure C =
      (∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * F_pre n z ∂μ) +
      ((∫ z, χ₁ ((pre.sec k).action (h_mult k) z) * F_pre n z ∂μ) - ∫ z, ψ (pre.fastLift k z) ∂μ) +
      ((∫ z, ψ (pre.fastLift k z) ∂μ) - ∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C) +
      ((∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C) - ∫ x, F_phys x ∂SmallParameterStandardMap.limitingMeasure C) := by
    have hsplit_F : ∫ z, F_pre n z ∂μ =
        (∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * F_pre n z ∂μ) +
        (∫ z, χ₁ ((pre.sec k).action (h_mult k) z) * F_pre n z ∂μ) := by
      have h1χF_int : Integrable (fun z => (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * F_pre n z) μ := by
        have : (fun z => (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * F_pre n z) =
            fun z => F_pre n z - χ₁ ((pre.sec k).action (h_mult k) z) * F_pre n z := by funext z; ring
        rw [this]; exact hF_pre_int.sub hχ₁F_int
      rw [← integral_add h1χF_int hχ₁F_int]
      congr 1; funext z; ring
    rw [hsplit_F]; ring
  rw [Real.dist_eq, hdecomp]
  have ht1 := abs_add_le
    ((∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * F_pre n z ∂μ) +
      ((∫ z, χ₁ ((pre.sec k).action (h_mult k) z) * F_pre n z ∂μ) - ∫ z, ψ (pre.fastLift k z) ∂μ) +
      ((∫ z, ψ (pre.fastLift k z) ∂μ) - ∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C))
    ((∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C) - ∫ x, F_phys x ∂SmallParameterStandardMap.limitingMeasure C)
  have ht2 := abs_add_le
    ((∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * F_pre n z ∂μ) +
      ((∫ z, χ₁ ((pre.sec k).action (h_mult k) z) * F_pre n z ∂μ) - ∫ z, ψ (pre.fastLift k z) ∂μ))
    ((∫ z, ψ (pre.fastLift k z) ∂μ) - ∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C)
  have ht3 := abs_add_le
    (∫ z, (1 - χ₁ ((pre.sec k).action (h_mult k) z)) * F_pre n z ∂μ)
    ((∫ z, χ₁ ((pre.sec k).action (h_mult k) z) * F_pre n z ∂μ) - ∫ z, ψ (pre.fastLift k z) ∂μ)
  linarith

end SmallParameterStandardMap.ReturnGeom.R02
