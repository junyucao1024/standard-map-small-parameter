module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c2b1a_ArrayCompletion
public import SmallParameterStandardMap.TwoPeak.R18.Step8c2b1b_DigitDeficiency

@[expose] public section

/-!
# `R18` Step 8c2b2a: Binary Entropy Bound, Cell Fano Predictors & Replication Step Inequality

Proves the cell-level analytic ingredients for `R13` Part 2 (`e15894a278915635`, L80–98):
1. `binEnt_le_three_sqrt`: `∀ x ∈ [0, 1], binEnt x ≤ 3 * √x`.
2. `dyadicRescale_diff_le_of_fiber`: inside any depth-`n` cell (`n ≤ K`), the Lipschitz label-fiber
   hypothesis scales to `|res_v e - res_v e'| ≤ 2 ζ` (and symmetrically for `u`).
3. `condFinEnt_subDigit_given_label_le`: Fano bound `H(Y | R, A_n = a) ≤ (3 + r log 2) √(p_n(a))`
   (applied to both `(R, v)` and `(C, u)`).
4. `arrayCoordAvg`, `arrayCoordAvg_mem_Icc`, `arrayCoordAvg_spread_ae`, and
   `condFinEnt_Tmat_given_S_le`: Fano bound on `H(T_mat | S, A_n = a)`.
5. `cell_replication_digit_deficiency_le`: per-cell step inequality combining
   `fullEntryArray_replication_ineq` with the three Fano bounds (`R13` L89–97).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### 1. Elementary `binEnt x ≤ 3 √x` bound and rescaled fiber spread -/

/-- Elementary square-root upper bound on binary entropy: `h₂(x) ≤ 3 √x` for all `x ∈ [0, 1]`. -/
lemma binEnt_le_three_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binEnt x ≤ 3 * Real.sqrt x := by
  unfold binEnt
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  rcases eq_or_lt_of_le hx1 with rfl | hlt1
  · simp
  have h1pos : 0 < 1 - x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
  have h1 : -(x * Real.log x) ≤ 2 * Real.sqrt x := by
    have hlog : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
    have hrew : Real.log (Real.sqrt x)⁻¹ = -(Real.log x / 2) := by
      rw [Real.log_inv, Real.log_sqrt hx0]
    rw [hrew] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * x)
    have h2 : 2 * x * ((Real.sqrt x)⁻¹ - 1) = 2 * Real.sqrt x - 2 * x := by
      rw [mul_sub, mul_one]
      have h3 : 2 * x * (Real.sqrt x)⁻¹ = 2 * Real.sqrt x := by
        calc 2 * x * (Real.sqrt x)⁻¹ = 2 * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by
              rw [Real.mul_self_sqrt hx0]
          _ = 2 * Real.sqrt x * (Real.sqrt x * (Real.sqrt x)⁻¹) := by ring
          _ = 2 * Real.sqrt x := by rw [mul_inv_cancel₀ hsq_pos.ne', mul_one]
      linarith
    linarith
  have h2 : -((1 - x) * Real.log (1 - x)) ≤ Real.sqrt x := by
    have hlog : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog h1pos.le
    have hrew : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp [h1pos.ne']; ring
    have hx_le_sq : x ≤ Real.sqrt x := by
      have hle1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
      calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0).symm
        _ ≤ Real.sqrt x * 1 := mul_le_mul_of_nonneg_left hle1 hsq_pos.le
        _ = Real.sqrt x := mul_one _
    linarith
  linarith

/-- Inside a common depth-`n` dyadic square (`n ≤ K`), the Lipschitz label-fiber inequality
scales to `|dyadicRescale n y - dyadicRescale n y'| ≤ ζ * (|res_x - res_x'| + 2^{n - K}) ≤ 2 ζ`. -/
lemma dyadicRescale_diff_le_of_fiber {n K : ℕ} {ζ x x' y y' : ℝ}
    (hζ : 0 ≤ ζ) (hnK : n ≤ K)
    (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (_hy : y ∈ Icc (0 : ℝ) 1) (_hy' : y' ∈ Icc (0 : ℝ) 1)
    (hcx : dyadicCell n x = dyadicCell n x') (hcy : dyadicCell n y = dyadicCell n y')
    (hfiber : |y - y'| ≤ ζ * (|x - x'| + (2 : ℝ) ^ (-(K : ℤ)))) :
    |dyadicRescale n y - dyadicRescale n y'| ≤
      ζ * (|dyadicRescale n x - dyadicRescale n x'| + (2 : ℝ) ^ ((n : ℤ) - (K : ℤ))) ∧
    |dyadicRescale n y - dyadicRescale n y'| ≤ 2 * ζ := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdx : dyadicRescale n x - dyadicRescale n x' = (2 : ℝ) ^ n * (x - x') := by
    unfold dyadicRescale; rw [hcx]; ring
  have hdy : dyadicRescale n y - dyadicRescale n y' = (2 : ℝ) ^ n * (y - y') := by
    unfold dyadicRescale; rw [hcy]; ring
  have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(K : ℤ)) = (2 : ℝ) ^ ((n : ℤ) - (K : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]
  have h1 : |dyadicRescale n y - dyadicRescale n y'| ≤
      ζ * (|dyadicRescale n x - dyadicRescale n x'| + (2 : ℝ) ^ ((n : ℤ) - (K : ℤ))) := by
    rw [hdy, hdx, abs_mul, abs_mul, abs_of_pos h2n]
    calc (2 : ℝ) ^ n * |y - y'| ≤ (2 : ℝ) ^ n * (ζ * (|x - x'| + (2 : ℝ) ^ (-(K : ℤ)))) :=
          mul_le_mul_of_nonneg_left hfiber h2n.le
      _ = ζ * ((2 : ℝ) ^ n * |x - x'| + (2 : ℝ) ^ n * (2 : ℝ) ^ (-(K : ℤ))) := by ring
      _ = ζ * ((2 : ℝ) ^ n * |x - x'| + (2 : ℝ) ^ ((n : ℤ) - (K : ℤ))) := by rw [hpow]
  have hrx := dyadicRescale_mem_Icc (n := n) hx
  have hrx' := dyadicRescale_mem_Icc (n := n) hx'
  have hdiff_le1 : |dyadicRescale n x - dyadicRescale n x'| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hrx.1, hrx.2, hrx'.1, hrx'.2]
  have hpow_le1 : (2 : ℝ) ^ ((n : ℤ) - (K : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  exact ⟨h1, h1.trans (by nlinarith)⟩

/-! ### 2. Single-coordinate Fano bound given a label (`R13` L80–86) -/

/-- **Conditional digit entropy given a label (`R13` L85)**:
If a cell law `μa` on `E` is supported a.e. on a measurable set `Sa` where `y_res ∈ [0, 1]` and
`L_of e = L_of e' → |y_res e - y_res e'| ≤ 2 ζ`, then
`H(dyadicCell r (y_res) | L_of) ≤ (3 + r log 2) √p_bad`. -/
lemma condFinEnt_subDigit_given_label_le {E L : Type*} [MeasurableSpace E] [MeasurableSpace L]
    [StandardBorelSpace E] [Nonempty E] [StandardBorelSpace L] [Nonempty L]
    (μa : Measure E) [IsProbabilityMeasure μa]
    {L_of : E → L} {y_res : E → ℝ} (hL : Measurable L_of) (hy : Measurable y_res)
    {Sa : Set E} (hSa_meas : MeasurableSet Sa) (hSa_ae : ∀ᵐ e ∂μa, e ∈ Sa)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (r : ℕ)
    (hy_mem : ∀ e ∈ Sa, y_res e ∈ Icc (0 : ℝ) 1)
    (hfiber : ∀ e ∈ Sa, ∀ e' ∈ Sa, L_of e = L_of e' → |y_res e - y_res e'| ≤ 2 * ζ) :
    condFinEnt (μa.map (fun e => (L_of e, dyadicCell r (y_res e)))) ≤
      (3 + (r : ℝ) * Real.log 2) *
        Real.sqrt (μa { e | nearGrid r (3 * ζ) (y_res e) }).toReal := by
  have hm_le : Measurable fun e : E => (L_of e, e) := hL.prodMk measurable_id
  let ρLE : Measure (L × E) := μa.map (fun e => (L_of e, e))
  have _hρLE_P : IsProbabilityMeasure ρLE :=
    ⟨by rw [Measure.map_apply hm_le MeasurableSet.univ]; exact measure_univ⟩
  let κ : Kernel L E := ρLE.condKernel
  let g : L → ℝ := fun x => ∫ e, y_res e ∂(κ x)
  have hg_meas : Measurable g := hy.stronglyMeasurable.integral_kernel.measurable
  let f : L → Fin (2 ^ r) := fun x => dyadicCell r (g x)
  have hf_meas : Measurable f := (measurable_dyadicCell r).comp hg_meas
  let B : Set (L × E) := { p | p.2 ∈ Sa ∧ L_of p.2 = p.1 }
  have hB_meas : MeasurableSet B :=
    (measurable_snd hSa_meas).inter (measurableSet_eq_standardBorel (hL.comp measurable_snd) measurable_fst)
  have hρ_B : ρLE Bᶜ = 0 := by
    rw [Measure.map_apply hm_le hB_meas.compl]
    refine measure_mono_null (fun e he => ?_) (mem_ae_iff.mp hSa_ae)
    simp only [mem_preimage, mem_compl_iff, B, mem_ofPred_eq, not_and] at he
    exact fun hmem => he hmem trivial
  have hdis : (ρLE.fst ⊗ₘ κ) Bᶜ = 0 := by rw [Measure.disintegrate ρLE κ]; exact hρ_B
  rw [Measure.compProd_apply hB_meas.compl] at hdis
  have hκ_ae : ∀ᵐ x ∂ρLE.fst, κ x (Prod.mk x ⁻¹' Bᶜ) = 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hB_meas.compl)).mp hdis
  have hρ_fst : ρLE.fst = μa.map L_of := by
    rw [Measure.fst]; dsimp only [ρLE]; rw [Measure.map_map measurable_fst hm_le]; rfl
  rw [hρ_fst] at hκ_ae
  have hpull : ∀ᵐ e ∂μa, κ (L_of e) (Prod.mk (L_of e) ⁻¹' Bᶜ) = 0 := ae_of_ae_map hL.aemeasurable hκ_ae
  have hae_close : ∀ᵐ e ∂μa, e ∈ Sa ∧ |y_res e - g (L_of e)| ≤ 2 * ζ := by
    filter_upwards [hSa_ae, hpull] with e heS hκ0
    refine ⟨heS, ?_⟩
    have hae_e' : ∀ᵐ e' ∂(κ (L_of e)), e' ∈ Sa ∧ L_of e' = L_of e := mem_ae_iff.mpr hκ0
    have hint_y : Integrable y_res (κ (L_of e)) :=
      Integrable.of_bound hy.aestronglyMeasurable 1 (by
        filter_upwards [hae_e'] with e' ⟨he'S, _⟩
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hy_mem e' he'S).1, (hy_mem e' he'S).2])
    have hdiff : y_res e - g (L_of e) = ∫ e', (y_res e - y_res e') ∂(κ (L_of e)) := by
      rw [integral_sub (integrable_const _) hint_y, integral_const]
      simp [g]
    rw [hdiff]
    calc |∫ e', (y_res e - y_res e') ∂(κ (L_of e))|
        ≤ ∫ e', |y_res e - y_res e'| ∂(κ (L_of e)) := abs_integral_le_integral_abs
      _ ≤ ∫ _, (2 * ζ) ∂(κ (L_of e)) :=
          integral_mono_ae ((integrable_const _).sub hint_y).abs (integrable_const _)
            (by filter_upwards [hae_e'] with e' ⟨he'S, hLeq⟩ using hfiber e heS e' he'S hLeq.symm)
      _ = 2 * ζ := by simp
  let ρLY := μa.map (fun e => (L_of e, dyadicCell r (y_res e)))
  have hmLY : Measurable fun e : E => (L_of e, dyadicCell r (y_res e)) :=
    hL.prodMk ((measurable_dyadicCell r).comp hy)
  have _hρLY_P : IsProbabilityMeasure ρLY :=
    ⟨by rw [Measure.map_apply hmLY MeasurableSet.univ]; exact measure_univ⟩
  have hfano := condFinEnt_le_fano ρLY hf_meas
  set e_err : ℝ := (ρLY { p | f p.1 ≠ p.2 }).toReal
  have he_nn : 0 ≤ e_err := ENNReal.toReal_nonneg
  have he_le1 : e_err ≤ 1 := by
    have hle : ρLY { p | f p.1 ≠ p.2 } ≤ 1 := (measure_mono (subset_univ _)).trans (le_of_eq measure_univ)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have he_le_p : e_err ≤ (μa { e | nearGrid r (3 * ζ) (y_res e) }).toReal := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have hm_ne : MeasurableSet { p : L × Fin (2 ^ r) | f p.1 ≠ p.2 } :=
      (measurableSet_eq_fun (hf_meas.comp measurable_fst) measurable_snd).compl
    rw [Measure.map_apply hmLY hm_ne]
    refine measure_mono_ae ?_
    filter_upwards [hae_close] with e ⟨heS, hclose⟩ hne
    by_contra hnot
    exact hne (dyadicCell_eq_of_not_nearGrid hζ (hy_mem e heS) hnot hclose)
  have hlog_card : Real.log (Fintype.card (Fin (2 ^ r)) : ℝ) = (r : ℝ) * Real.log 2 := by
    simp [Real.log_pow]
  rw [hlog_card] at hfano
  have he_le_sq : e_err ≤ Real.sqrt e_err := by
    calc e_err = Real.sqrt e_err * Real.sqrt e_err := (Real.mul_self_sqrt he_nn).symm
      _ ≤ Real.sqrt e_err * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr he_le1) (Real.sqrt_nonneg _)
      _ = Real.sqrt e_err := mul_one _
  calc condFinEnt ρLY
      ≤ binEnt e_err + e_err * ((r : ℝ) * Real.log 2) := hfano
    _ ≤ 3 * Real.sqrt e_err + Real.sqrt e_err * ((r : ℝ) * Real.log 2) :=
        add_le_add (binEnt_le_three_sqrt he_nn he_le1)
          (mul_le_mul_of_nonneg_right he_le_sq (by positivity))
    _ = (3 + (r : ℝ) * Real.log 2) * Real.sqrt e_err := by ring
    _ ≤ (3 + (r : ℝ) * Real.log 2) * Real.sqrt (μa { e | nearGrid r (3 * ζ) (y_res e) }).toReal :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he_le_p) (by positivity)

/-! ### 3. Array coordinate averages `Z = (U_1..U_m, V_1..V_m)` and matrix Fano bound (`R13` L85) -/

/-- `2 m`-tuple of column `u`-averages and row `v`-averages of rescaled coordinates inside a depth-`n`
cell (`R13` L35–36). -/
def arrayCoordAvg {E : Type*} (u v : E → ℝ) (n m : ℕ) (M : Fin m → Fin m → E) : Fin (2 * m) → ℝ :=
  fun k =>
    if h : k.val < m then
      (∑ i : Fin m, dyadicRescale n (u (M i ⟨k.val, h⟩))) / (m : ℝ)
    else
      (∑ j : Fin m, dyadicRescale n (v (M ⟨k.val - m, by omega⟩ j))) / (m : ℝ)

lemma measurable_arrayCoordAvg {E : Type*} [MeasurableSpace E] {u v : E → ℝ}
    (hu : Measurable u) (hv : Measurable v) (n m : ℕ) :
    Measurable (arrayCoordAvg u v n m) := by
  refine measurable_pi_iff.mpr fun k => ?_
  by_cases h : k.val < m <;> simp only [arrayCoordAvg, h, ↓reduceDIte]
  · refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
    exact (measurable_dyadicRescale n).comp (hu.comp ((measurable_pi_apply (⟨k.val, h⟩ : Fin m)).comp (measurable_pi_apply i)))
  · refine (Finset.measurable_sum _ fun j _ => ?_).div_const _
    exact (measurable_dyadicRescale n).comp (hv.comp ((measurable_pi_apply j).comp (measurable_pi_apply (⟨k.val - m, by omega⟩ : Fin m))))

lemma arrayCoordAvg_mem_Icc {E : Type*} {u v : E → ℝ} {n m : ℕ} (hm : 0 < m)
    {M : Fin m → Fin m → E}
    (hmem : ∀ i j : Fin m, u (M i j) ∈ Icc (0 : ℝ) 1 ∧ v (M i j) ∈ Icc (0 : ℝ) 1) :
    ∀ k : Fin (2 * m), arrayCoordAvg u v n m M k ∈ Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  intro k; by_cases h : k.val < m <;> simp only [arrayCoordAvg, h, ↓reduceDIte]
  · constructor
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (dyadicRescale_mem_Icc (hmem i _).1).1) hm_pos.le
    · rw [div_le_one hm_pos]
      calc ∑ i : Fin m, dyadicRescale n (u (M i ⟨k.val, h⟩))
          ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => (dyadicRescale_mem_Icc (hmem i _).1).2
        _ = (m : ℝ) := by simp
  · constructor
    · exact div_nonneg (Finset.sum_nonneg fun j _ => (dyadicRescale_mem_Icc (hmem _ j).2).1) hm_pos.le
    · rw [div_le_one hm_pos]
      calc ∑ j : Fin m, dyadicRescale n (v (M ⟨k.val - m, by omega⟩ j))
          ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => (dyadicRescale_mem_Icc (hmem _ j).2).2
        _ = (m : ℝ) := by simp

/-- **Matrix digit Fano bound given `S` (`R13` L85)**:
For any completed array `Λ := fullEntryArray μa hR hC μ_arr` inside a depth-`n` cell (`n ≤ K`),
the conditional entropy `H(T_mat | S)` of all `m × m` depth-`r` sub-digit pairs given the `2m`-tuple
`S` of depth-`r` digits of `Z = arrayCoordAvg` is bounded by
`(3 + 2 m² r log 2) * m * √p_bad`. -/
lemma condFinEnt_Tmat_given_S_le {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R]
    [MeasurableSpace C] [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (μa : Measure E) [IsProbabilityMeasure μa]
    {R_of : E → R} {C_of : E → C} {u v : E → ℝ}
    (hR : Measurable R_of) (hC : Measurable C_of) (hu : Measurable u) (hv : Measurable v)
    {Sa : Set E} (hSa_ae : ∀ᵐ e ∂μa, e ∈ Sa)
    {n K m r : ℕ} (hm : 0 < m) (hnK : n ≤ K) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hSa_mem : ∀ e ∈ Sa, u e ∈ Icc (0 : ℝ) 1 ∧ v e ∈ Icc (0 : ℝ) 1)
    (hSa_cell : ∀ e ∈ Sa, ∀ e' ∈ Sa, dyadicSq n (u e, v e) = dyadicSq n (u e', v e'))
    (hSa_row : ∀ e ∈ Sa, ∀ e' ∈ Sa, R_of e = R_of e' → |v e - v e'| ≤ ζ * (|u e - u e'| + (2 : ℝ) ^ (-(K : ℤ))))
    (hSa_col : ∀ e ∈ Sa, ∀ e' ∈ Sa, C_of e = C_of e' → |u e - u e'| ≤ ζ * (|v e - v e'| + (2 : ℝ) ^ (-(K : ℤ))))
    (μ_arr : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure μ_arr]
    (hmarg : ∀ i j : Fin m, μ_arr.map (fun rc => (rc.1 i, rc.2 j)) = μa.map (fun e => (R_of e, C_of e))) :
    let Λ := fullEntryArray μa hR hC μ_arr
    let S_of : (Fin m → Fin m → E) → (Fin (2 * m) → Fin (2 ^ r)) :=
      fun M k => dyadicCell r (arrayCoordAvg u v n m M k)
    let T_mat : (Fin m → Fin m → E) → (Fin m → Fin m → Fin (2 ^ r) × Fin (2 ^ r)) :=
      fun M i j => (dyadicSubDigits n r (u (M i j)), dyadicSubDigits n r (v (M i j)))
    condFinEnt (Λ.map (fun x => (S_of x.2, T_mat x.2))) ≤
      (3 + 2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) * (m : ℝ) *
        Real.sqrt (μa { e | nearGrid r (3 * ζ) (dyadicRescale n (u e)) ∨
          nearGrid r (3 * ζ) (dyadicRescale n (v e)) }).toReal := by
  intro Λ S_of T_mat
  have hmS : Measurable S_of :=
    measurable_pi_iff.mpr fun k => (measurable_dyadicCell r).comp
      ((measurable_pi_apply k).comp (measurable_arrayCoordAvg hu hv n m))
  have hmT : Measurable T_mat :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      ((measurable_dyadicCell r).comp ((measurable_dyadicRescale n).comp
        (hu.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))))).prodMk
      ((measurable_dyadicCell r).comp ((measurable_dyadicRescale n).comp
        (hv.comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))))
  let ρST := Λ.map (fun x => (S_of x.2, T_mat x.2))
  have hmST : Measurable fun x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → E) => (S_of x.2, T_mat x.2) :=
    (hmS.comp measurable_snd).prodMk (hmT.comp measurable_snd)
  have _hρP : IsProbabilityMeasure ρST :=
    ⟨by rw [Measure.map_apply hmST MeasurableSet.univ]; exact measure_univ⟩
  let pred : (Fin (2 * m) → Fin (2 ^ r)) → (Fin m → Fin m → Fin (2 ^ r) × Fin (2 ^ r)) :=
    fun s i j => (s ⟨j.val, by omega⟩, s ⟨m + i.val, by omega⟩)
  have hfano := condFinEnt_le_fano ρST (measurable_of_countable pred)
  set e_err : ℝ := (ρST { p | pred p.1 ≠ p.2 }).toReal
  have he_nn : 0 ≤ e_err := ENNReal.toReal_nonneg
  have he_le1 : e_err ≤ 1 := by
    have hle : ρST { p | pred p.1 ≠ p.2 } ≤ 1 := (measure_mono (subset_univ _)).trans (le_of_eq measure_univ)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  set p_bad : ℝ := (μa { e | nearGrid r (3 * ζ) (dyadicRescale n (u e)) ∨
      nearGrid r (3 * ζ) (dyadicRescale n (v e)) }).toReal
  have hp_bad_nn : 0 ≤ p_bad := ENNReal.toReal_nonneg
  have he_le_m2p : e_err ≤ (m : ℝ) ^ 2 * p_bad := by
    have hm_ne : MeasurableSet { p : (Fin (2 * m) → Fin (2 ^ r)) × (Fin m → Fin m → Fin (2 ^ r) × Fin (2 ^ r)) |
        pred p.1 ≠ p.2 } := MeasurableSet.of_discrete
    have hbad_meas : MeasurableSet { e : E | nearGrid r (3 * ζ) (dyadicRescale n (u e)) ∨
        nearGrid r (3 * ζ) (dyadicRescale n (v e)) } :=
      (((measurable_dyadicRescale n).comp hu) (measurableSet_nearGrid r (3 * ζ))).union
        (((measurable_dyadicRescale n).comp hv) (measurableSet_nearGrid r (3 * ζ)))
    have hsub_ae : ∀ᵐ x ∂Λ, pred (S_of x.2) ≠ T_mat x.2 →
        ∃ i : Fin m, ∃ j : Fin m,
          nearGrid r (3 * ζ) (dyadicRescale n (u (x.2 i j))) ∨
          nearGrid r (3 * ζ) (dyadicRescale n (v (x.2 i j))) := by
      filter_upwards [fullEntryArray_ae_labels μa hR hC μ_arr hmarg,
        fullEntryArray_ae_mem μa hR hC μ_arr hmarg hSa_ae] with x hlab hmem hne
      have hspread := dyadic_cell_spread_bound hm
        (fun i j => dyadicRescale n (u (x.2 i j))) (fun i j => dyadicRescale n (v (x.2 i j)))
        hζ hnK
        (fun i j => dyadicRescale_mem_Icc (hSa_mem _ (hmem i j)).1)
        (fun i j => dyadicRescale_mem_Icc (hSa_mem _ (hmem i j)).2)
        (fun i j j' => (dyadicRescale_diff_le_of_fiber hζ hnK
          (hSa_mem _ (hmem i j)).1 (hSa_mem _ (hmem i j')).1
          (hSa_mem _ (hmem i j)).2 (hSa_mem _ (hmem i j')).2
          (Prod.mk.inj (hSa_cell _ (hmem i j) _ (hmem i j'))).1
          (Prod.mk.inj (hSa_cell _ (hmem i j) _ (hmem i j'))).2
          (hSa_row _ (hmem i j) _ (hmem i j') ((hlab i j).1.trans (hlab i j').1.symm))).1)
        (fun i i' j => (dyadicRescale_diff_le_of_fiber hζ hnK
          (hSa_mem _ (hmem i j)).2 (hSa_mem _ (hmem i' j)).2
          (hSa_mem _ (hmem i j)).1 (hSa_mem _ (hmem i' j)).1
          (Prod.mk.inj (hSa_cell _ (hmem i j) _ (hmem i' j))).2
          (Prod.mk.inj (hSa_cell _ (hmem i j) _ (hmem i' j))).1
          (hSa_col _ (hmem i j) _ (hmem i' j) ((hlab i j).2.trans (hlab i' j).2.symm))).1)
      by_contra hnone
      push Not at hnone
      apply hne; funext i j; refine Prod.ext ?_ ?_
      · have h1 := (hspread i j).1
        have heq_U : arrayCoordAvg u v n m x.2 ⟨j.val, by omega⟩ =
            (∑ i' : Fin m, dyadicRescale n (u (x.2 i' j))) / (m : ℝ) := by
          unfold arrayCoordAvg; simp [j.isLt]
        change dyadicCell r (arrayCoordAvg u v n m x.2 ⟨j.val, by omega⟩) = dyadicSubDigits n r (u (x.2 i j))
        rw [heq_U]
        exact dyadicCell_eq_of_not_nearGrid hζ (dyadicRescale_mem_Icc (hSa_mem _ (hmem i j)).1)
          (hnone i j).1 h1
      · have h2 := (hspread i j).2
        have hnotlt : ¬ (m + i.val < m) := by omega
        have heq_V : arrayCoordAvg u v n m x.2 ⟨m + i.val, by omega⟩ =
            (∑ j' : Fin m, dyadicRescale n (v (x.2 i j'))) / (m : ℝ) := by
          unfold arrayCoordAvg; simp [hnotlt]
        change dyadicCell r (arrayCoordAvg u v n m x.2 ⟨m + i.val, by omega⟩) = dyadicSubDigits n r (v (x.2 i j))
        rw [heq_V]
        exact dyadicCell_eq_of_not_nearGrid hζ (dyadicRescale_mem_Icc (hSa_mem _ (hmem i j)).2)
          (hnone i j).2 h2
    have hmeas_le : ρST { p | pred p.1 ≠ p.2 } ≤
        ∑ ij : Fin m × Fin m, μa { e | nearGrid r (3 * ζ) (dyadicRescale n (u e)) ∨
          nearGrid r (3 * ζ) (dyadicRescale n (v e)) } := by
      rw [Measure.map_apply hmST hm_ne]
      calc Λ ((fun x => (S_of x.2, T_mat x.2)) ⁻¹' { p | pred p.1 ≠ p.2 })
          ≤ Λ (⋃ ij ∈ (Finset.univ : Finset (Fin m × Fin m)),
              { x | nearGrid r (3 * ζ) (dyadicRescale n (u (x.2 ij.1 ij.2))) ∨
                    nearGrid r (3 * ζ) (dyadicRescale n (v (x.2 ij.1 ij.2))) }) := by
            refine measure_mono_ae ?_
            filter_upwards [hsub_ae] with x hx hne
            rcases hx hne with ⟨i, j, hij⟩
            exact mem_biUnion (Finset.mem_univ (i, j)) hij
        _ ≤ ∑ ij : Fin m × Fin m, Λ { x | nearGrid r (3 * ζ) (dyadicRescale n (u (x.2 ij.1 ij.2))) ∨
              nearGrid r (3 * ζ) (dyadicRescale n (v (x.2 ij.1 ij.2))) } :=
            measure_biUnion_finset_le _ _
        _ = ∑ ij : Fin m × Fin m, μa { e | nearGrid r (3 * ζ) (dyadicRescale n (u e)) ∨
              nearGrid r (3 * ζ) (dyadicRescale n (v e)) } := by
            refine Finset.sum_congr rfl fun ij _ => ?_
            have hmarg_ij := fullEntryArray_entry_marginal μa hR hC μ_arr hmarg ij.1 ij.2
            rw [← hmarg_ij, Measure.map_apply (by fun_prop) hbad_meas]; rfl
    have htoR := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) hmeas_le
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at htoR
    simpa [e_err, p_bad, sq, Nat.cast_mul] using htoR
  have hlog_card : Real.log (Fintype.card (Fin m → Fin m → Fin (2 ^ r) × Fin (2 ^ r)) : ℝ) =
      2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2 := by
    have hc : (Fintype.card (Fin m → Fin m → Fin (2 ^ r) × Fin (2 ^ r)) : ℝ) =
        ((2 : ℝ) ^ (2 * r * m * m)) := by
      simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Finset.prod_const,
        Finset.card_univ, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
      rw [← pow_add, ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [hc, Real.log_pow]; push_cast; ring
  rw [hlog_card] at hfano
  have he_le_sq : e_err ≤ Real.sqrt e_err := by
    calc e_err = Real.sqrt e_err * Real.sqrt e_err := (Real.mul_self_sqrt he_nn).symm
      _ ≤ Real.sqrt e_err * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr he_le1) (Real.sqrt_nonneg _)
      _ = Real.sqrt e_err := mul_one _
  have hsq_le : Real.sqrt e_err ≤ (m : ℝ) * Real.sqrt p_bad := by
    calc Real.sqrt e_err ≤ Real.sqrt ((m : ℝ) ^ 2 * p_bad) := Real.sqrt_le_sqrt he_le_m2p
      _ = Real.sqrt ((m : ℝ) ^ 2) * Real.sqrt p_bad := Real.sqrt_mul (sq_nonneg _) _
      _ = (m : ℝ) * Real.sqrt p_bad := by rw [Real.sqrt_sq (Nat.cast_nonneg m)]
  calc condFinEnt ρST
      ≤ binEnt e_err + e_err * (2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) := hfano
    _ ≤ 3 * Real.sqrt e_err + Real.sqrt e_err * (2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) :=
        add_le_add (binEnt_le_three_sqrt he_nn he_le1)
          (mul_le_mul_of_nonneg_right he_le_sq (by positivity))
    _ = (3 + 2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) * Real.sqrt e_err := by ring
    _ ≤ (3 + 2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) * ((m : ℝ) * Real.sqrt p_bad) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = (3 + 2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) * (m : ℝ) * Real.sqrt p_bad := by ring

/-! ### 4. Per-cell replication digit-deficiency step inequality (`R13` L89–97) -/

/-- **Per-cell step inequality (`R13` L89–97)**:
Inside a single cell law `μa`, if `μ_arr` is an `m × m` label coupling of `μRC := μa.map (R, C)`
with finite KL cost `J₀ < ∞`, then for any `r ≥ 1`,
`2 m r log 2 - H(S) ≤ J₀ - ∑_t P(T=t) J_m(L(R,C | T=t)) + 2 m Δ_T + m H(Y | R) + m H(X | C) + H(T_mat | S)`. -/
lemma cell_replication_digit_deficiency_le {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R]
    [MeasurableSpace C] [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (μa : Measure E) [IsProbabilityMeasure μa]
    {R_of : E → R} {C_of : E → C} {u v : E → ℝ}
    (hR : Measurable R_of) (hC : Measurable C_of) (hu : Measurable u) (hv : Measurable v)
    {n m r : ℕ} (hm : 0 < m)
    (μ_arr : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure μ_arr]
    (hmarg : ∀ i j : Fin m, μ_arr.map (fun rc => (rc.1 i, rc.2 j)) = μa.map (fun e => (R_of e, C_of e)))
    (hkl_fin : InformationTheory.klDiv μ_arr ((measPow (μa.map R_of) m).prod (measPow (μa.map C_of) m)) ≠ ⊤) :
    let Λ := fullEntryArray μa hR hC μ_arr
    let X_of : E → Fin (2 ^ r) := fun e => dyadicSubDigits n r (u e)
    let Y_of : E → Fin (2 ^ r) := fun e => dyadicSubDigits n r (v e)
    let T_of : E → Fin (2 ^ r) × Fin (2 ^ r) := fun e => (X_of e, Y_of e)
    let ρT : Measure ((R × C) × (Fin (2 ^ r) × Fin (2 ^ r))) := μa.map (fun e => ((R_of e, C_of e), T_of e))
    let S_of : (Fin m → Fin m → E) → (Fin (2 * m) → Fin (2 ^ r)) :=
      fun M k => dyadicCell r (arrayCoordAvg u v n m M k)
    let T_mat : (Fin m → Fin m → E) → (Fin m → Fin m → Fin (2 ^ r) × Fin (2 ^ r)) :=
      fun M i j => T_of (M i j)
    2 * (m : ℝ) * (r : ℝ) * Real.log 2 - finEnt (Λ.map (fun x => S_of x.2)) ≤
      (InformationTheory.klDiv μ_arr ((measPow (μa.map R_of) m).prod (measPow (μa.map C_of) m))).toReal -
        ∑ t : Fin (2 ^ r) × Fin (2 ^ r), (ρT.snd {t}).toReal * (pairCouplingCost m (condAtom ρT t)).toReal +
        2 * (m : ℝ) * (2 * (r : ℝ) * Real.log 2 - finEnt (μa.map T_of)) +
        (m : ℝ) * condFinEnt (μa.map (fun e => (R_of e, Y_of e))) +
        (m : ℝ) * condFinEnt (μa.map (fun e => (C_of e, X_of e))) +
        condFinEnt (Λ.map (fun x => (S_of x.2, T_mat x.2))) := by
  intro Λ X_of Y_of T_of ρT S_of T_mat
  have hmX : Measurable X_of := (measurable_dyadicCell r).comp ((measurable_dyadicRescale n).comp hu)
  have hmY : Measurable Y_of := (measurable_dyadicCell r).comp ((measurable_dyadicRescale n).comp hv)
  have hmT : Measurable T_of := hmX.prodMk hmY
  have hmS : Measurable S_of :=
    measurable_pi_iff.mpr fun k => (measurable_dyadicCell r).comp
      ((measurable_pi_apply k).comp (measurable_arrayCoordAvg hu hv n m))
  have hmTmat : Measurable T_mat :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      hmT.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hrep := fullEntryArray_replication_ineq μa hR hC hmT hm μ_arr hmarg
  -- Finiteness of RHS in `ℝ≥0∞` so we can pass to `.toReal` cleanly
  have hrhs_ne_top :
      InformationTheory.klDiv μ_arr ((measPow (μa.map R_of) m).prod (measPow (μa.map C_of) m)) +
        ENNReal.ofReal (finEnt (Λ.map (fun x i j => T_of (x.2 i j)))) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hkl_fin, ENNReal.ofReal_ne_top⟩
  have hrep_toReal := ENNReal.toReal_mono hrhs_ne_top hrep
  have hlhs_ne_top :
      ∑ t : Fin (2 ^ r) × Fin (2 ^ r), ρT.snd {t} * pairCouplingCost m (condAtom ρT t) +
        (m : ℝ≥0∞) * (mutInfo (μa.map (fun e => (R_of e, T_of e))) +
          mutInfo (μa.map (fun e => (C_of e, T_of e)))) ≠ ⊤ :=
    ne_top_of_le_ne_top hrhs_ne_top hrep
  have hsum_ne_top :
      ∑ t : Fin (2 ^ r) × Fin (2 ^ r), ρT.snd {t} * pairCouplingCost m (condAtom ρT t) ≠ ⊤ :=
    (ENNReal.add_ne_top.mp hlhs_ne_top).1
  have hm_mut_ne_top :
      (m : ℝ≥0∞) * (mutInfo (μa.map (fun e => (R_of e, T_of e))) +
        mutInfo (μa.map (fun e => (C_of e, T_of e)))) ≠ ⊤ :=
    (ENNReal.add_ne_top.mp hlhs_ne_top).2
  have hmutR_ne_top : mutInfo (μa.map (fun e => (R_of e, T_of e))) ≠ ⊤ := by
    have _hP : IsProbabilityMeasure (μa.map (fun e => (R_of e, T_of e))) :=
      ⟨by rw [Measure.map_apply (hR.prodMk hmT) MeasurableSet.univ]; exact measure_univ⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mutInfo_le_finEnt _)
  have hmutC_ne_top : mutInfo (μa.map (fun e => (C_of e, T_of e))) ≠ ⊤ := by
    have _hP : IsProbabilityMeasure (μa.map (fun e => (C_of e, T_of e))) :=
      ⟨by rw [Measure.map_apply (hC.prodMk hmT) MeasurableSet.univ]; exact measure_univ⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mutInfo_le_finEnt _)
  rw [ENNReal.toReal_add hsum_ne_top hm_mut_ne_top,
    ENNReal.toReal_sum (fun t _ => ne_top_of_le_ne_top hsum_ne_top
      (Finset.single_le_sum (f := fun s => ρT.snd {s} * pairCouplingCost m (condAtom ρT s))
        (fun _ _ => zero_le) (Finset.mem_univ t))),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_add hmutR_ne_top hmutC_ne_top,
    ENNReal.toReal_add hkl_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (finEnt_nonneg _)] at hrep_toReal
  have hsum_rew : ∑ t : Fin (2 ^ r) × Fin (2 ^ r), (ρT.snd {t} * pairCouplingCost m (condAtom ρT t)).toReal =
      ∑ t : Fin (2 ^ r) × Fin (2 ^ r), (ρT.snd {t}).toReal * (pairCouplingCost m (condAtom ρT t)).toReal :=
    Finset.sum_congr rfl fun t _ => ENNReal.toReal_mul
  rw [hsum_rew] at hrep_toReal
  -- Upper bound `H(T_mat) ≤ H(S) + H(T_mat | S)`
  have hH_Tmat_le : finEnt (Λ.map (fun x i j => T_of (x.2 i j))) ≤
      finEnt (Λ.map (fun x => S_of x.2)) + condFinEnt (Λ.map (fun x => (S_of x.2, T_mat x.2))) := by
    let ρST := Λ.map (fun x => (S_of x.2, T_mat x.2))
    have hmST : Measurable fun x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → E) => (S_of x.2, T_mat x.2) :=
      (hmS.comp measurable_snd).prodMk (hmTmat.comp measurable_snd)
    have _hρP : IsProbabilityMeasure ρST :=
      ⟨by rw [Measure.map_apply hmST MeasurableSet.univ]; exact measure_univ⟩
    have hchain := finEnt_prod_eq_add_condFinEnt ρST
    have hfst : ρST.fst = Λ.map (fun x => S_of x.2) := by
      rw [Measure.fst]; dsimp only [ρST]; rw [Measure.map_map measurable_fst hmST]; rfl
    have hsnd : ρST.snd = Λ.map (fun x i j => T_of (x.2 i j)) := by
      rw [Measure.snd]; dsimp only [ρST]; rw [Measure.map_map measurable_snd hmST]; rfl
    have hsw : finEnt (measSwap ρST) = finEnt ρST := finEnt_map_equiv ρST (Equiv.prodComm _ _)
    have hchain2 := finEnt_prod_eq_add_condFinEnt (measSwap ρST)
    rw [hsw, fst_measSwap, hsnd] at hchain2
    have hnn := condFinEnt_nonneg (measSwap ρST)
    rw [hfst] at hchain; linarith
  -- Data processing: `I(R; T) ≥ I(R; Y)` and `I(C; T) ≥ I(C; X)`
  have hIR : (mutInfo (μa.map (fun e => (R_of e, Y_of e)))).toReal ≤
      (mutInfo (μa.map (fun e => (R_of e, T_of e)))).toReal := by
    refine ENNReal.toReal_mono hmutR_ne_top ?_
    have hmap : (μa.map (fun e => (R_of e, T_of e))).map (Prod.map id Prod.snd) =
        μa.map (fun e => (R_of e, Y_of e)) := by
      rw [Measure.map_map (measurable_id.prodMap measurable_snd) (hR.prodMk hmT)]; rfl
    have hprod_map : ((μa.map (fun e => (R_of e, T_of e))).fst.prod
        (μa.map (fun e => (R_of e, T_of e))).snd).map (Prod.map id Prod.snd) =
        (μa.map (fun e => (R_of e, Y_of e))).fst.prod (μa.map (fun e => (R_of e, Y_of e))).snd := by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id]
      congr 1
      · rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (hR.prodMk hmT),
          Measure.map_map measurable_fst (hR.prodMk hmY)]; rfl
      · rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hR.prodMk hmT),
          Measure.map_map measurable_snd (hR.prodMk hmY),
          Measure.map_map measurable_snd (measurable_snd.comp (hR.prodMk hmT))]; rfl
    unfold mutInfo; rw [← hprod_map, ← hmap]
    exact klDiv_map_le _ _ (measurable_id.prodMap measurable_snd)
  have hIC : (mutInfo (μa.map (fun e => (C_of e, X_of e)))).toReal ≤
      (mutInfo (μa.map (fun e => (C_of e, T_of e)))).toReal := by
    refine ENNReal.toReal_mono hmutC_ne_top ?_
    have hmap : (μa.map (fun e => (C_of e, T_of e))).map (Prod.map id Prod.fst) =
        μa.map (fun e => (C_of e, X_of e)) := by
      rw [Measure.map_map (measurable_id.prodMap measurable_fst) (hC.prodMk hmT)]; rfl
    have hprod_map : ((μa.map (fun e => (C_of e, T_of e))).fst.prod
        (μa.map (fun e => (C_of e, T_of e))).snd).map (Prod.map id Prod.fst) =
        (μa.map (fun e => (C_of e, X_of e))).fst.prod (μa.map (fun e => (C_of e, X_of e))).snd := by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id]
      congr 1
      · rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (hC.prodMk hmT),
          Measure.map_map measurable_fst (hC.prodMk hmX)]; rfl
      · rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hC.prodMk hmT),
          Measure.map_map measurable_snd (hC.prodMk hmX),
          Measure.map_map measurable_fst (measurable_snd.comp (hC.prodMk hmT))]; rfl
    unfold mutInfo; rw [← hprod_map, ← hmap]
    exact klDiv_map_le _ _ (measurable_id.prodMap measurable_fst)
  -- Express `I(R; Y) = H(Y) - H(Y | R)` and `I(C; X) = H(X) - H(X | C)`, and bound `H(X), H(Y) ≥ H(T) - r log 2`
  have hIY_eq : (mutInfo (μa.map (fun e => (R_of e, Y_of e)))).toReal =
      finEnt (μa.map Y_of) - condFinEnt (μa.map (fun e => (R_of e, Y_of e))) := by
    unfold condFinEnt
    have hsnd : (μa.map (fun e => (R_of e, Y_of e))).snd = μa.map Y_of := by
      rw [Measure.snd, Measure.map_map measurable_snd (hR.prodMk hmY)]; rfl
    rw [hsnd]; ring
  have hIX_eq : (mutInfo (μa.map (fun e => (C_of e, X_of e)))).toReal =
      finEnt (μa.map X_of) - condFinEnt (μa.map (fun e => (C_of e, X_of e))) := by
    unfold condFinEnt
    have hsnd : (μa.map (fun e => (C_of e, X_of e))).snd = μa.map X_of := by
      rw [Measure.snd, Measure.map_map measurable_snd (hC.prodMk hmX)]; rfl
    rw [hsnd]; ring
  have hlog2r : Real.log (Fintype.card (Fin (2 ^ r)) : ℝ) = (r : ℝ) * Real.log 2 := by
    simp [Real.log_pow]
  have hHX_ge : finEnt (μa.map T_of) - (r : ℝ) * Real.log 2 ≤ finEnt (μa.map X_of) := by
    have _hTP : IsProbabilityMeasure (μa.map T_of) :=
      ⟨by rw [Measure.map_apply hmT MeasurableSet.univ]; exact measure_univ⟩
    have hch := finEnt_prod_eq_add_condFinEnt (μa.map T_of)
    have hfst : (μa.map T_of).fst = μa.map X_of := by
      rw [Measure.fst, Measure.map_map measurable_fst hmT]; rfl
    have hle : condFinEnt (μa.map T_of) ≤ (r : ℝ) * Real.log 2 :=
      (condFinEnt_le_finEnt _).trans ((finEnt_le_log_card _).trans (le_of_eq hlog2r))
    rw [hfst] at hch; linarith
  have hHY_ge : finEnt (μa.map T_of) - (r : ℝ) * Real.log 2 ≤ finEnt (μa.map Y_of) := by
    have _hTP : IsProbabilityMeasure (μa.map T_of) :=
      ⟨by rw [Measure.map_apply hmT MeasurableSet.univ]; exact measure_univ⟩
    have hsw : finEnt (measSwap (μa.map T_of)) = finEnt (μa.map T_of) :=
      finEnt_map_equiv (μa.map T_of) (Equiv.prodComm _ _)
    have hch := finEnt_prod_eq_add_condFinEnt (measSwap (μa.map T_of))
    have hfst : (measSwap (μa.map T_of)).fst = μa.map Y_of := by
      rw [fst_measSwap, Measure.snd, Measure.map_map measurable_snd hmT]; rfl
    have hle : condFinEnt (measSwap (μa.map T_of)) ≤ (r : ℝ) * Real.log 2 :=
      (condFinEnt_le_finEnt _).trans ((finEnt_le_log_card _).trans (le_of_eq hlog2r))
    rw [hsw, hfst] at hch; linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hcomb : (m : ℝ) * (2 * (finEnt (μa.map T_of) - (r : ℝ) * Real.log 2) -
      condFinEnt (μa.map (fun e => (R_of e, Y_of e))) -
      condFinEnt (μa.map (fun e => (C_of e, X_of e)))) ≤
      (m : ℝ) * ((mutInfo (μa.map (fun e => (R_of e, T_of e)))).toReal +
        (mutInfo (μa.map (fun e => (C_of e, T_of e)))).toReal) :=
    mul_le_mul_of_nonneg_left (by linarith) hm_nn
  linarith

end

end SmallParameterStandardMap.TwoPeak.R18
