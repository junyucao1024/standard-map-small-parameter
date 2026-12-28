module

public import SmallParameterStandardMap.Excursions.R04
public import SmallParameterStandardMap.Excursions.R12
public import SmallParameterStandardMap.TwoPeak.R13

@[expose] public section

/-!
# Record `R17` (`48e65a15a063dc75`): Simultaneous Realization of Two-Peak Paths & Outward Records

Core tiny-probe band separation, inner-arm shape, `Q`-arm central velocity decay, outward-record
stop window, and Borel–Cantelli coupling tail theorems from `R17`:
1. Tiny-probe count `p = 216` at `δ = 1 / 32` (`(3 / 5) * 216 > 1 + 4 / (1 / 32)`) and explicit
   construction of `216` disjoint closed exponent bands `[α₁ l, α₂ l] ⊆ (1.6, 1.8)` with uniform
   gap `1 / 1800 > 0`, forcing `e^{-1.8 ℓ} ≤ |τ_l| ≤ e^{-1.6 ℓ}` and diverging ratios
   `|τ_l| / |τ_{l+1}| ≥ e^{ℓ / 1800} → ∞` (`R17` L17, L32–34, L48–50).
2. Inner-arm `[z, J]` shape upgrade from reference offset `x₀ ≤ δ D / 12` to `x ≥ δ D`:
   `h_i ≤ lam0 * h_min + (lam0 - 1) * x₀ + C ⇒ h_i ≤ 2 * h_min + x / 12 + C` (`R17` L28, L62–64).
3. Tiny-probe central `Q`-arm velocity exponential decay (`R17` L35, L65–69): for `1 ≤ lam < 2`,
   `c₀ = (2 - lam) / (2 * lam) > 0` satisfies
   `C₁ (2 + m)^{C_pow} e^{Δ_i - 2 m} ≤ C' e^{-c₀ Δ_i}` under polynomial absorption.
4. Outward-record stop window `[0.97 ℓ, 1.02 ℓ]` and nested-partition coupling Borel–Cantelli tail
   `∑'_{k ≥ 0} 2^{-(J + k)} = 2^{1 - J}` (`R17` L37, L86, L99).
-/

namespace SmallParameterStandardMap.TwoPeak

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### 1. Explicit `p = 216` disjoint tiny-probe exponent bands in `(1.6, 1.8)` (`R17` L17, L32–34) -/

/-- Lower exponent `α₁ l` of the `l`-th tiny-probe band (`l : Fin 216`) inside `(1.6, 1.8)`. -/
noncomputable def tinyBandLo (l : Fin 216) : ℝ :=
  (161 / 100 : ℝ) + (18 / 100 : ℝ) * ((3 * l.val : ℕ) : ℝ) / 648

/-- Upper exponent `α₂ l` of the `l`-th tiny-probe band (`l : Fin 216`) inside `(1.6, 1.8)`. -/
noncomputable def tinyBandHi (l : Fin 216) : ℝ :=
  (161 / 100 : ℝ) + (18 / 100 : ℝ) * ((3 * l.val + 1 : ℕ) : ℝ) / 648

/-- At `δ = 1 / 32`, `p = 216` satisfies `0.6 * p > 1 + 4 / δ`, and the `216` intervals
`[tinyBandLo l, tinyBandHi l]` lie strictly inside `(1.6, 1.8)` with uniform inter-band gap
`1 / 1800 > 0`, forcing `e^{-1.8 ℓ} ≤ |τ_l| ≤ e^{-1.6 ℓ}` and `|τ_l| / |τ_{l+1}| → ∞` as `ℓ → ∞`. -/
theorem tiny_probe_bands_and_ratio_divergence :
    (1 + 4 / (1 / 32 : ℝ) < (3 / 5 : ℝ) * (216 : ℝ)) ∧
    (∀ l : Fin 216,
      (16 / 10 : ℝ) < tinyBandLo l ∧
      tinyBandLo l < tinyBandHi l ∧
      tinyBandHi l < (18 / 10 : ℝ)) ∧
    (∀ l : Fin 215,
      tinyBandLo ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩ -
        tinyBandHi ⟨l.val, Nat.lt_trans l.isLt (by omega)⟩ = (1 / 1800 : ℝ)) ∧
    (∀ (ℓ_seq : ℕ → ℝ) (τ : ℕ → Fin 216 → ℝ),
      Tendsto ℓ_seq atTop atTop →
      (∀ n, 0 ≤ ℓ_seq n) →
      (∀ n (l : Fin 216),
        Real.exp (-tinyBandHi l * ℓ_seq n) ≤ |τ n l| ∧
        |τ n l| ≤ Real.exp (-tinyBandLo l * ℓ_seq n)) →
      (∀ n (l : Fin 216),
        Real.exp (-(18 / 10 : ℝ) * ℓ_seq n) ≤ |τ n l| ∧
        |τ n l| ≤ Real.exp (-(16 / 10 : ℝ) * ℓ_seq n)) ∧
      (∀ l : Fin 215,
        Tendsto (fun n =>
          |τ n ⟨l.val, Nat.lt_trans l.isLt (by omega)⟩| /
            |τ n ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩|) atTop atTop)) := by
  have hbands : ∀ l : Fin 216,
      (16 / 10 : ℝ) < tinyBandLo l ∧
      tinyBandLo l < tinyBandHi l ∧
      tinyBandHi l < (18 / 10 : ℝ) := by
    intro l
    have hl_le : (l.val : ℝ) ≤ 215 := by exact_mod_cast Nat.le_of_lt_succ l.isLt
    have hl_nn : (0 : ℝ) ≤ (l.val : ℝ) := Nat.cast_nonneg l.val
    unfold tinyBandLo tinyBandHi
    push_cast
    refine ⟨by linarith, by linarith, by linarith⟩
  have hgap : ∀ l : Fin 215,
      tinyBandLo ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩ -
        tinyBandHi ⟨l.val, Nat.lt_trans l.isLt (by omega)⟩ = (1 / 1800 : ℝ) := by
    intro l
    unfold tinyBandLo tinyBandHi
    dsimp only
    push_cast
    ring
  refine ⟨by norm_num, hbands, hgap, fun ℓ_seq τ hℓ_top hℓ_nn hτ => ⟨?_, ?_⟩⟩
  · intro n l
    have hb := hbands l
    have hℓ := hℓ_nn n
    refine ⟨?_, ?_⟩
    · refine le_trans (Real.exp_le_exp.mpr ?_) (hτ n l).1
      nlinarith [hb.2.2]
    · refine (hτ n l).2.trans (Real.exp_le_exp.mpr ?_)
      nlinarith [hb.1]
  · intro l
    let l0 : Fin 216 := ⟨l.val, Nat.lt_trans l.isLt (by omega)⟩
    let l1 : Fin 216 := ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩
    have hratio_ge : ∀ n : ℕ,
        Real.exp ((1 / 1800 : ℝ) * ℓ_seq n) ≤ |τ n l0| / |τ n l1| := by
      intro n
      have h1_pos : 0 < |τ n l1| :=
        lt_of_lt_of_le (Real.exp_pos _) (hτ n l1).1
      have hdiv : Real.exp (-tinyBandHi l0 * ℓ_seq n) / Real.exp (-tinyBandLo l1 * ℓ_seq n) ≤
          |τ n l0| / |τ n l1| :=
        div_le_div₀ (abs_nonneg _) (hτ n l0).1 h1_pos (hτ n l1).2
      have hexp_sub :
          Real.exp (-tinyBandHi l0 * ℓ_seq n) / Real.exp (-tinyBandLo l1 * ℓ_seq n) =
            Real.exp ((1 / 1800 : ℝ) * ℓ_seq n) := by
        rw [← Real.exp_sub]
        congr 1
        have hg := hgap l
        change tinyBandLo l1 - tinyBandHi l0 = (1 / 1800 : ℝ) at hg
        calc -tinyBandHi l0 * ℓ_seq n - (-tinyBandLo l1 * ℓ_seq n)
            = (tinyBandLo l1 - tinyBandHi l0) * ℓ_seq n := by ring
          _ = (1 / 1800 : ℝ) * ℓ_seq n := by rw [hg]
      rwa [hexp_sub] at hdiv
    have hexp_top : Tendsto (fun n => Real.exp ((1 / 1800 : ℝ) * ℓ_seq n)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (by norm_num) hℓ_top)
    exact tendsto_atTop_mono hratio_ge hexp_top

/-! ### 2. Inner-arm `[z, J]` shape upgrade (`R17` L28, L62–64) -/

/-- Translating the reference-offset shape `h_i ≤ lam0 * h_min + (lam0 - 1) * x₀ + C` (`1 ≤ lam0 < 2`)
on `0 ≤ h_min`, `0 ≤ x₀ ≤ δ * D / 12`, `δ * D ≤ x` gives `h_i ≤ 2 * h_min + x / 12 + C`. -/
theorem inner_arm_reference_to_offset_shape
    {lam0 x₀ x δ D C h_min h_i : ℝ}
    (hlam_hi : lam0 < 2)
    (hx₀_nn : 0 ≤ x₀) (hx₀_hi : x₀ ≤ δ * D / 12) (hx_lo : δ * D ≤ x)
    (hh_min : 0 ≤ h_min)
    (h_ref : h_i ≤ lam0 * h_min + (lam0 - 1) * x₀ + C) :
    h_i ≤ 2 * h_min + x / 12 + C := by
  have h1 : lam0 * h_min ≤ 2 * h_min := mul_le_mul_of_nonneg_right hlam_hi.le hh_min
  have h2 : (lam0 - 1) * x₀ ≤ 1 * x₀ := mul_le_mul_of_nonneg_right (by linarith) hx₀_nn
  linarith

/-! ### 3. Tiny-probe central `Q`-arm velocity decay (`R17` L35, L65–69) -/

/-- Central `Q`-arm velocity exponential decay (`R17` L35 & L65–69):
for `1 ≤ lam < 2`, `c₀ = (2 - lam) / (2 * lam) > 0`, `0 ≤ m`, `Δ_i ≤ lam * m + C`, and polynomial
absorption `poly_m ≤ M_abs * exp (((2 - lam) / 2) * m)`, one has
`C₁ * poly_m * exp (Δ_i - 2 * m) ≤ (C₁ * M_abs * exp ((1 + c₀) * C)) * exp (-c₀ * Δ_i)`. -/
theorem tiny_probe_central_Q_velocity_decay
    {lam C C₁ M_abs m Δ_i poly_m : ℝ}
    (hlam_lo : 1 ≤ lam) (hlam_hi : lam < 2)
    (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M_abs)
    (hshape : Δ_i ≤ lam * m + C)
    (hpoly : poly_m ≤ M_abs * Real.exp (((2 - lam) / 2) * m)) :
    let c₀ : ℝ := (2 - lam) / (2 * lam)
    0 < c₀ ∧
    C₁ * poly_m * Real.exp (Δ_i - 2 * m) ≤
      (C₁ * M_abs * Real.exp ((1 + c₀) * C)) * Real.exp (-c₀ * Δ_i) := by
  intro c₀
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_lo
  have hc₀_pos : 0 < c₀ := div_pos (by linarith) (by linarith)
  refine ⟨hc₀_pos, ?_⟩
  calc C₁ * poly_m * Real.exp (Δ_i - 2 * m)
      ≤ C₁ * (M_abs * Real.exp (((2 - lam) / 2) * m)) * Real.exp (Δ_i - 2 * m) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC₁) (Real.exp_pos _).le
    _ = C₁ * M_abs * Real.exp (Δ_i - ((2 + lam) / 2) * m) := by
        rw [← mul_assoc C₁ M_abs, mul_assoc (C₁ * M_abs), ← Real.exp_add]
        congr 2
        ring
    _ ≤ C₁ * M_abs * Real.exp ((1 + c₀) * C - c₀ * Δ_i) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hC₁ hM)
        -- First `Δ_i - ((2 + lam) / 2) * m = (Δ_i - lam * m) - ((2 - lam) / 2) * m`
        have hstep1 : Δ_i - ((2 + lam) / 2) * m ≤ C - ((2 - lam) / 2) * m := by linarith
        -- Also `(Δ_i - C) / lam ≤ m`
        have hm_ge : (Δ_i - C) / lam ≤ m := (div_le_iff₀ hlam_pos).mpr (by linarith)
        have hstep2 : ((2 - lam) / 2) * ((Δ_i - C) / lam) ≤ ((2 - lam) / 2) * m :=
          mul_le_mul_of_nonneg_left hm_ge (by linarith)
        have hrew : C - ((2 - lam) / 2) * ((Δ_i - C) / lam) = (1 + c₀) * C - c₀ * Δ_i := by
          dsimp only [c₀]
          field_simp [hlam_pos.ne']
          ring
        linarith
    _ = (C₁ * M_abs * Real.exp ((1 + c₀) * C)) * Real.exp (-c₀ * Δ_i) := by
        rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, neg_mul]

/-! ### 4. Outward-record stop window & Borel–Cantelli coupling tail (`R17` L37, L86, L99) -/

/-- Outward-record first crossing window `[0.97 ℓ, 1.02 ℓ]` (`R17` L37, L86) and nested-partition
subsequence coupling mismatch tail `∑'_{k ≥ 0} 2^{-(J + k)} = 2^{1 - J}` (`R17` L99). -/
theorem outward_stop_window_and_coupling_tail
    {ℓ_n P_prev P_stop step_jump : ℝ}
    (hprev : P_prev < (98 / 100 : ℝ) * ℓ_n)
    (hstop : (98 / 100 : ℝ) * ℓ_n ≤ P_stop)
    (hjump : P_stop - P_prev ≤ step_jump)
    (hstep_small : step_jump ≤ (4 / 100 : ℝ) * ℓ_n)
    (J : ℕ) :
    ((97 / 100 : ℝ) * ℓ_n ≤ P_stop ∧ P_stop ≤ (102 / 100 : ℝ) * ℓ_n) ∧
    Summable (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) ∧
    (∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (J + k)) = (2 : ℝ) ^ (1 - (J : ℤ)) := by
  have hgeom : Summable (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨⟨by linarith, by linarith⟩, hgeom, ?_⟩
  have hsplit : ∀ k : ℕ, ((2 : ℝ)⁻¹) ^ (J + k) = ((2 : ℝ)⁻¹) ^ J * ((2 : ℝ)⁻¹) ^ k :=
    fun k => pow_add _ J k
  simp_rw [hsplit]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have h1 : ((1 : ℝ) - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
  rw [h1, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, neg_one_mul,
    show (2 : ℝ) ^ (-(J : ℤ)) * 2 = (2 : ℝ) ^ (-(J : ℤ)) * (2 : ℝ) ^ (1 : ℤ) by rw [zpow_one],
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

end SmallParameterStandardMap.TwoPeak
