module

public import SmallParameterStandardMap.Excursions.R04
public import SmallParameterStandardMap.Excursions.R06
public import SmallParameterStandardMap.Excursions.R12
public import SmallParameterStandardMap.TwoPeak.R13
public import Mathlib.Algebra.Order.Star.Int

@[expose] public section

/-!
# Record `R16` (`0c711589bd000df5`): Area Rectangles with Tight Exterior Dates

Core mass-retention, `L¹`-reference-averaging, `Q`-perturbation, and de Finetti anchor-position
theorems from `R16`:
1. Retained valley-offset mass and temporal-side pigeonhole (`R16` Part 1, L19–25; `R18` at
   `δ = 1 / 32`, `ε = L / 8`): total retained mass `Z_tot ≥ (1 - 2 δ) L - ε = (13 / 16) L`, so at
   least one temporal orientation `pOnLeft : Bool` retains pair mass `≥ (13 / 32) L > 0`.
2. Common reference fraction `L¹` averaging (`R16` L80–81): if `∫ ρ in [δ/16, δ/12], fail ρ ≤ 2 err`,
   there exists `ρ₀ ∈ [δ/16, δ/12]` with `fail ρ₀ ≤ (96 / δ) * err`.
3. Lower-peak `Q`-perturbation error scales (`R16` Part 2, L27–28 & L98–100): perturbations of size
   `e^{-24 D}` (resp. `C₀ e^{-196 D}` against vectors `≤ e^{4 D}`) perturb positions and transfers
   by at most `e^{-6 D}` (resp. `e^{-170 D}`).
4. Conditional uniform anchor rescaling and without-replacement collision bound (`R16` Part 3,
   L43–46 & L125): for `1 ≤ c ≤ 2` and `u₁ ∈ (0, 1)`, `(-c u₁, c (1 - u₁)) ⊆ (-3, 3)` has length `c`,
   maps `u_j ∈ (0, 1)` into `(-c u₁, c (1 - u₁))`, and index-collision probability for `a` and `b`
   draws without replacement from `m` slots is at most `(a (a - 1) + b (b - 1)) / m`.
-/

namespace SmallParameterStandardMap.TwoPeak

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### 1. Retained valley-offset mass and temporal-side selection (`R16` Part 1, `R18`) -/

/-- Retained valley-offset mass lower bound (`R16` Part 1, L21–23) and specialization at trim
`δ = 1 / 32`, `ε = L / 8` (`R18` / `TwoPeakArrayRealization`):
`(1 - 2 * (1 / 32)) * L - L / 8 = (13 / 16) * L`, and splitting `Z_tot = Z_left + Z_right` into the
two temporal sides of `P` yields `pOnLeft : Bool` with retained side mass `≥ (13 / 32) * L > 0`. -/
theorem retained_valley_mass_and_side_pigeonhole
    {L Z_left Z_right : ℝ} (hL : 0 < L)
    (hZ_ge : (1 - 2 * (1 / 32 : ℝ)) * L - L / 8 ≤ Z_left + Z_right) :
    (1 - 2 * (1 / 32 : ℝ)) * L - L / 8 = (13 / 16 : ℝ) * L ∧
    0 < (13 / 32 : ℝ) * L ∧
    ∃ pOnLeft : Bool,
      (13 / 32 : ℝ) * L ≤ (if pOnLeft then Z_left else Z_right) ∧
      0 < (if pOnLeft then Z_left else Z_right) := by
  have heq : (1 - 2 * (1 / 32 : ℝ)) * L - L / 8 = (13 / 16 : ℝ) * L := by ring
  have hpos : 0 < (13 / 32 : ℝ) * L := by positivity
  refine ⟨heq, hpos, ?_⟩
  by_cases hleft : (13 / 32 : ℝ) * L ≤ Z_left
  · exact ⟨true, by simpa using hleft, by simpa using lt_of_lt_of_le hpos hleft⟩
  · push Not at hleft
    have hright : (13 / 32 : ℝ) * L ≤ Z_right := by linarith
    exact ⟨false, by simpa using hright, by simpa using lt_of_lt_of_le hpos hright⟩

/-! ### 2. Common reference fraction `L¹` averaging (`R16` L80–81) -/

/-- Averaging over `I₀ = [δ / 16, δ / 12]` (`0 < δ`): any integrable function `fail : ℝ → ℝ` on `I₀`
with `∫ ρ in I₀, fail ρ ≤ 2 * err_ω` admits a point `ρ₀ ∈ [δ / 16, δ / 12]` where
`fail ρ₀ ≤ (96 / δ) * err_ω`. -/
theorem common_reference_fraction_averaging {δ err_ω : ℝ} (hδ : 0 < δ)
    (fail : ℝ → ℝ) (h_int : IntegrableOn fail (Icc (δ / 16) (δ / 12)) volume)
    (h_avg : ∫ ρ in Icc (δ / 16) (δ / 12), fail ρ ≤ 2 * err_ω) :
    ∃ ρ₀ ∈ Icc (δ / 16) (δ / 12), fail ρ₀ ≤ (96 / δ) * err_ω := by
  let I₀ : Set ℝ := Icc (δ / 16) (δ / 12)
  let B : ℝ := (96 / δ) * err_ω
  by_contra hnot
  push Not at hnot
  -- Then `g ρ = fail ρ - B > 0` for every `ρ ∈ I₀`
  let μ₀ : Measure ℝ := volume.restrict I₀
  have hvol_lt : volume I₀ < ⊤ := by
    dsimp only [I₀]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hconst_int : IntegrableOn (fun _ : ℝ => B) I₀ volume := integrableOn_const hvol_lt.ne
  have hg_int : Integrable (fun ρ => fail ρ - B) μ₀ := h_int.sub hconst_int
  have hg_ae_nn : 0 ≤ᵐ[μ₀] fun ρ => fail ρ - B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ρ hρ
    change 0 ≤ fail ρ - B
    linarith [hnot ρ hρ]
  have hint_const : ∫ _ in I₀, B = B * (δ / 12 - δ / 16) := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ δ / 12 - δ / 16), smul_eq_mul, mul_comm]
  have hB_len : B * (δ / 12 - δ / 16) = 2 * err_ω := by
    dsimp only [B]
    field_simp [hδ.ne']
    ring
  have hint_le0 : ∫ ρ, (fail ρ - B) ∂μ₀ ≤ 0 := by
    change ∫ ρ in I₀, (fail ρ - B) ≤ 0
    rw [integral_sub h_int hconst_int, hint_const, hB_len]
    linarith
  have hint_ge0 : 0 ≤ ∫ ρ, (fail ρ - B) ∂μ₀ := integral_nonneg_of_ae hg_ae_nn
  have hint_eq0 : ∫ ρ, (fail ρ - B) ∂μ₀ = 0 := le_antisymm hint_le0 hint_ge0
  have hae_zero : (fun ρ => fail ρ - B) =ᵐ[μ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_ae_nn hg_int).mp hint_eq0
  have hae_pos : ∀ᵐ ρ ∂μ₀, fail ρ - B ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ρ hρ
    exact ne_of_gt (sub_pos.mpr (hnot ρ hρ))
  have hμ_pos : μ₀ univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < δ / 12 - δ / 16)).ne'
  have hae_false : ∀ᵐ _ ∂μ₀, False := by
    filter_upwards [hae_zero, hae_pos] with ρ h0 hne
    exact hne h0
  rw [ae_iff] at hae_false
  simp only [not_false_eq_true, Set.ofPred_true] at hae_false
  exact hμ_pos hae_false

/-! ### 3. Small corrections through the lower peak (`R16` Part 2, L27–28, L98–100) -/

/-- Quantitative `Q`-segment perturbation bounds (`R16` L27–28 & L99–100):
for `D ≥ 1`, `0 ≤ η_D ≤ D`, transfer growth `≤ exp(8 D + η_D)`, and derivative error growth
`≤ exp(16 D + η_D)`, inputs `|ζ₁| ≤ exp(-24 D)` move positions and transfers by `≤ exp(-6 D)`, and
inputs `|ζ₂| ≤ C₀ exp(-196 D)` (`0 ≤ C₀ ≤ exp D`) applied to vectors of norm `≤ exp(4 D)` perturb
images by `≤ exp(-170 D)`. -/
theorem lower_peak_perturbation_scales
    {D η_D ζ₁ ζ₂ C₀ v_norm : ℝ}
    (hD : 1 ≤ D) (hη : 0 ≤ η_D ∧ η_D ≤ D)
    (hζ₁ : 0 ≤ ζ₁ ∧ ζ₁ ≤ Real.exp (-24 * D))
    (hC₀ : 0 ≤ C₀ ∧ C₀ ≤ Real.exp D)
    (hζ₂ : 0 ≤ ζ₂ ∧ ζ₂ ≤ C₀ * Real.exp (-196 * D))
    (hv : 0 ≤ v_norm ∧ v_norm ≤ Real.exp (4 * D)) :
    Real.exp (8 * D + η_D) * ζ₁ ≤ Real.exp (-6 * D) ∧
    Real.exp (16 * D + η_D) * ζ₁ ≤ Real.exp (-6 * D) ∧
    Real.exp (16 * D + η_D) * ζ₂ * v_norm ≤ Real.exp (-170 * D) := by
  refine ⟨?_, ?_, ?_⟩
  · calc Real.exp (8 * D + η_D) * ζ₁
        ≤ Real.exp (8 * D + η_D) * Real.exp (-24 * D) :=
          mul_le_mul_of_nonneg_left hζ₁.2 (Real.exp_pos _).le
      _ = Real.exp (η_D - 16 * D) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-6 * D) := Real.exp_le_exp.mpr (by linarith)
  · calc Real.exp (16 * D + η_D) * ζ₁
        ≤ Real.exp (16 * D + η_D) * Real.exp (-24 * D) :=
          mul_le_mul_of_nonneg_left hζ₁.2 (Real.exp_pos _).le
      _ = Real.exp (η_D - 8 * D) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-6 * D) := Real.exp_le_exp.mpr (by linarith)
  · have hζ₂_exp : ζ₂ ≤ Real.exp (-195 * D) := by
      calc ζ₂ ≤ C₀ * Real.exp (-196 * D) := hζ₂.2
        _ ≤ Real.exp D * Real.exp (-196 * D) :=
          mul_le_mul_of_nonneg_right hC₀.2 (Real.exp_pos _).le
        _ = Real.exp (-195 * D) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (16 * D + η_D) * ζ₂ * v_norm
        ≤ Real.exp (16 * D + η_D) * Real.exp (-195 * D) * Real.exp (4 * D) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hζ₂_exp (Real.exp_pos _).le) hv.2 hv.1 ?_
          positivity
      _ = Real.exp (η_D - 175 * D) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-170 * D) := Real.exp_le_exp.mpr (by linarith)

/-! ### 4. Conditional uniform anchor rescaling & collision bound (`R16` Part 3, L44–46, L125) -/

/-- Anchor rescaling geometry (`R16` Part 3, L44–46) and without-replacement index collision bound
(`R16` L125):
1. For `1 ≤ c ≤ 2` and `u₁, u_j ∈ (0, 1)`, the interval `(a, b) = (-c u₁, c (1 - u₁))` satisfies
   `-3 ≤ a < 0 < b ≤ 3`, `b - a = c`, and `c (u_j - u₁) ∈ (a, b)`.
2. In `m ≥ 1` index slots, the union-bound collision cost of drawing `a` row indices and `b` column
   indices without replacement vs with replacement is bounded by `(a (a - 1) + b (b - 1)) / m`. -/
theorem anchor_rescaled_interval_and_collision_bound
    {c u₁ u_j : ℝ} (hc_lo : 1 ≤ c) (hc_hi : c ≤ 2)
    (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (huj : u_j ∈ Ioo (0 : ℝ) 1)
    {a b m : ℕ} (hm : 1 ≤ m) :
    let a_end : ℝ := -c * u₁
    let b_end : ℝ := c * (1 - u₁)
    (-3 ≤ a_end ∧ a_end < 0 ∧ 0 < b_end ∧ b_end ≤ 3 ∧ b_end - a_end = c ∧
      c * (u_j - u₁) ∈ Ioo a_end b_end) ∧
    ((∑ i ∈ Finset.range a, (i : ℝ) / (m : ℝ)) +
      (∑ j ∈ Finset.range b, (j : ℝ) / (m : ℝ)) ≤
      ((a * (a - 1) + b * (b - 1) : ℕ) : ℝ) / (m : ℝ)) := by
  intro a_end b_end
  have hu₁_lo : 0 < u₁ := hu₁.1
  have hu₁_hi : u₁ < 1 := hu₁.2
  have huj_lo : 0 < u_j := huj.1
  have huj_hi : u_j < 1 := huj.2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [a_end]; nlinarith
  · dsimp only [a_end]; nlinarith
  · dsimp only [b_end]; nlinarith
  · dsimp only [b_end]; nlinarith
  · dsimp only [a_end, b_end]; ring
  · refine ⟨?_, ?_⟩ <;> dsimp only [a_end, b_end] <;> nlinarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsum_nat : ∀ k : ℕ, ∑ i ∈ Finset.range k, (i : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : k * (k - 1) + k ≤ (k + 1) * k := by
          cases k with
          | zero => simp
          | succ k' =>
            simp only [Nat.add_sub_cancel]
            nlinarith
        have hstep_r : ((k * (k - 1) : ℕ) : ℝ) + (k : ℝ) ≤ (((k + 1) * k : ℕ) : ℝ) := by
          exact_mod_cast hstep
        simp only [Nat.add_sub_cancel]
        linarith
    rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    rw [Nat.cast_add]
    linarith [hsum_nat a, hsum_nat b]

end SmallParameterStandardMap.TwoPeak
