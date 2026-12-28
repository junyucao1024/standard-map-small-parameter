module

public import SmallParameterStandardMap.Defs
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# Record `R12` (`338d5488855ad68e`): Saturation, Transverse Angle & Exterior Records

Core analytical, combinatorial, and linear-algebraic estimates from `R12`:
1. Uncut / single-valley shape deduction (`R12` eq. (3) & L98): when intermediate valley rises above
   threshold `D` satisfy `a * b_w < m_i` (`a > 1`), `Δ_i ≤ (1 + 1 / a) * m_i + D` with
   `1 < 1 + 1 / a < 2`.
2. Saturation total-variation and dyadic band straddling estimates (`R12` L91–96):
   `ω_miss + I_excess ≤ e + p`, `|ω_mass - μ_mass| ≤ max e p`, and on `s ≤ b ≤ 2 s`, `b / 2 < x < b`,
   `b ≤ B`, the upper height `b - x < s` while the lower height `B + x > s`.
3. Reference lower-offset shape upgrade (`R12` L43 & L125): combining a shifted reference shape at
   `x₀ < x` (`λ₀ < 2`) for `m > x - x₀` with the overlapping-valley bound `Δ - m ≤ m / 4 + C₄` for
   `0 ≤ m ≤ x - x₀` yields `Δ ≤ max λ₀ (5 / 4) * m + max A₀ C₄` with `max λ₀ (5 / 4) < 2`.
4. Height-frame transverse angle identity (`R12` L47–48, L128–135): for any unit vector `e`
   (`normSq2 e = 1`) and `W_P, W_Q` with `det2 e W_P = 1` and `det2 e W_Q = 1`,
   `W_P - W_Q = (det2 W_P W_Q) • e`.
5. Exceptional-block transfer exponent estimate (`R12` eq. (5) & L155–159): for `0 < η < 1 / 20`,
   `20 ≤ b`, `(1 - η / 4) b < x < (1 - η / 8) b`, `|h_{r₀} - b / 4| ≤ η b / 20`, and `κ = η / 10`,
   both block depths and transfer exponents satisfy `κ Δ_{r₀} ≤ m' ≤ Δ_{r₀} - 1`,
   `x + b ≤ Δ_{r₀} / κ`, and `max (b - h_{r₀}) (h_{r₀} + (1 - η) b) ≤ (1 - 2 κ) Δ_{r₀}`.
-/

namespace SmallParameterStandardMap.Excursions

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### 1. Uncut / single-counted-valley shape deduction (`R12` eq. (3), L98) -/

/-- If `a > 1`, `0 ≤ D`, `0 ≤ m_i`, and the intermediate rise `b_min ≥ Δ_i - m_i` either does
not exceed `D` or fails the `a`-cut test (`a * b_min < m_i`), then `Δ_i ≤ (1 + 1 / a) * m_i + D`
with `1 < 1 + 1 / a < 2`. -/
theorem uncut_valley_shape_bound {a D m_i Δ_i b_min : ℝ}
    (ha : 1 < a) (hD : 0 ≤ D) (hm_nn : 0 ≤ m_i)
    (h_rise : Δ_i - m_i ≤ b_min)
    (h_uncut : b_min ≤ D ∨ a * b_min < m_i) :
    1 < 1 + 1 / a ∧ 1 + 1 / a < 2 ∧ Δ_i ≤ (1 + 1 / a) * m_i + D := by
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have h1a_pos : 0 < 1 / a := one_div_pos.mpr ha_pos
  have h1a_lt1 : 1 / a < 1 := (div_lt_one ha_pos).mpr ha
  refine ⟨by linarith, by linarith, ?_⟩
  rcases h_uncut with hbD | hcut
  · have h1 : Δ_i ≤ m_i + D := by linarith
    have h2 : m_i ≤ (1 + 1 / a) * m_i := by nlinarith
    linarith
  · have hb_lt : b_min < (1 / a) * m_i := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀' ha_pos]
      exact hcut
    linarith

/-! ### 2. Saturation mass balance and dyadic band straddling (`R12` L91–96) -/

/-- Saturation mass balance (`R12` L92–96):
1. From `ω_mass ≤ μ_mass + e` and `ω_miss + I_excess = ω_mass - μ_mass + p`, one has
   `ω_miss + I_excess ≤ e + p`, and if also `μ_mass - p ≤ ω_mass`, then
   `|ω_mass - μ_mass| ≤ max e p`.
2. On the dyadic band `s ≤ b ≤ 2 s` (`s > 0`), every offset `x ∈ (b / 2, b)` with `b ≤ B`
   straddles threshold `s`: its upper height `b - x < s` while its lower height `B + x > s`. -/
theorem saturation_tv_and_dyadic_straddle
    {ω_mass μ_mass e p ω_miss I_excess : ℝ}
    (h_upper : ω_mass ≤ μ_mass + e)
    (h_lower : μ_mass - p ≤ ω_mass)
    (h_balance : ω_miss + I_excess = ω_mass - μ_mass + p) :
    (ω_miss + I_excess ≤ e + p) ∧
    (|ω_mass - μ_mass| ≤ max e p) ∧
    (∀ {s b B x : ℝ}, 0 < s → s ≤ b → b ≤ 2 * s → b ≤ B → b / 2 < x → x < b →
      b - x < s ∧ s < B + x) := by
  refine ⟨by linarith, ?_, ?_⟩
  · rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -max e p ≤ -p := neg_le_neg (le_max_right e p)
      linarith
    · have : e ≤ max e p := le_max_left e p
      linarith
  · intro s b B x _ hsb hb2s hbB hxb2 _
    constructor <;> linarith

/-! ### 3. Reference lower-offset shape upgrade (`R12` L43 & L125) -/

/-- Upgrading a reference shape `(λ₀, A₀)` (`1 ≤ λ₀ < 2`) from `x₀ < x` to `x`:
combining the shifted reference bound on `m > x - x₀` with the overlapping-valley bound
`Δ - m ≤ m / 4 + C₄` on `0 ≤ m ≤ x - x₀` gives `Δ ≤ max λ₀ (5 / 4) * m + max A₀ C₄`
with `1 ≤ max λ₀ (5 / 4) < 2`. -/
theorem reference_offset_shape_upgrade {x₀ x lam0 A₀ C₄ m Δ : ℝ}
    (hxx₀ : x₀ < x) (hlam_lo : 1 ≤ lam0) (hlam_hi : lam0 < 2) (hm_nn : 0 ≤ m)
    (h_high : x - x₀ < m → Δ - (x - x₀) ≤ lam0 * (m - (x - x₀)) + A₀)
    (h_low : m ≤ x - x₀ → Δ - m ≤ (1 / 4 : ℝ) * m + C₄) :
    1 ≤ max lam0 (5 / 4 : ℝ) ∧
    max lam0 (5 / 4 : ℝ) < 2 ∧
    Δ ≤ max lam0 (5 / 4 : ℝ) * m + max A₀ C₄ := by
  refine ⟨le_trans hlam_lo (le_max_left _ _), max_lt hlam_hi (by norm_num), ?_⟩
  by_cases hm : x - x₀ < m
  · have h1 := h_high hm
    have hdrop : 0 ≤ (lam0 - 1) * (x - x₀) :=
      mul_nonneg (sub_nonneg.mpr hlam_lo) (sub_nonneg.mpr hxx₀.le)
    have h2 : Δ ≤ lam0 * m + A₀ := by linarith
    have h3 : lam0 * m ≤ max lam0 (5 / 4 : ℝ) * m :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hm_nn
    have h4 : A₀ ≤ max A₀ C₄ := le_max_left _ _
    linarith
  · push Not at hm
    have h1 := h_low hm
    have h2 : Δ ≤ (5 / 4 : ℝ) * m + C₄ := by linarith
    have h3 : (5 / 4 : ℝ) * m ≤ max lam0 (5 / 4 : ℝ) * m :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hm_nn
    have h4 : C₄ ≤ max A₀ C₄ := le_max_right _ _
    linarith

/-! ### 4. Height-frame transverse angle identity (`R12` L47–48, L128–135) -/

/-- Positive right-angle rotation `n = (-e.2, e.1)` in `ℝ × ℝ`. -/
def orthoRot2 (e : ℝ × ℝ) : ℝ × ℝ := (-e.2, e.1)

theorem normSq2_orthoRot2 (e : ℝ × ℝ) : normSq2 (orthoRot2 e) = normSq2 e := by
  unfold orthoRot2 normSq2
  dsimp only
  ring

theorem det2_orthoRot2 {e : ℝ × ℝ} (he : normSq2 e = 1) : det2 e (orthoRot2 e) = 1 := by
  have hsq : e.1 ^ 2 + e.2 ^ 2 = 1 := he
  unfold orthoRot2 det2
  dsimp only
  linarith

/-- In the orthonormal basis `(e, orthoRot2 e)` (`normSq2 e = 1`), any two vectors `W_P, W_Q` with
unit determinants `det2 e W_P = 1` and `det2 e W_Q = 1` decompose as
`W_J = orthoRot2 e + (det2 W_J (orthoRot2 e)) • e` and satisfy
`W_P - W_Q = (det2 W_P W_Q) • e` (`R12` L129 & L135). -/
theorem height_frame_transverse_diff {e W_P W_Q : ℝ × ℝ}
    (he : normSq2 e = 1) (hP : det2 e W_P = 1) (hQ : det2 e W_Q = 1) :
    W_P = orthoRot2 e + (det2 W_P (orthoRot2 e)) • e ∧
    W_Q = orthoRot2 e + (det2 W_Q (orthoRot2 e)) • e ∧
    W_P - W_Q = (det2 W_P W_Q) • e := by
  have hsq : e.1 ^ 2 + e.2 ^ 2 = 1 := he
  have hdecomp : ∀ W : ℝ × ℝ, det2 e W = 1 →
      W = orthoRot2 e + (det2 W (orthoRot2 e)) • e := by
    intro W hW
    have hdet : e.1 * W.2 - e.2 * W.1 = 1 := hW
    ext
    · change W.1 = -e.2 + (W.1 * e.1 - W.2 * (-e.2)) * e.1
      have hid : (-e.2 + (W.1 * e.1 - W.2 * (-e.2)) * e.1) - W.1 =
          W.1 * (e.1 ^ 2 + e.2 ^ 2 - 1) - e.2 * (1 - (e.1 * W.2 - e.2 * W.1)) := by ring
      rw [hsq, hdet] at hid
      linarith
    · change W.2 = e.1 + (W.1 * e.1 - W.2 * (-e.2)) * e.2
      have hid : (e.1 + (W.1 * e.1 - W.2 * (-e.2)) * e.2) - W.2 =
          W.2 * (e.1 ^ 2 + e.2 ^ 2 - 1) + e.1 * (1 - (e.1 * W.2 - e.2 * W.1)) := by ring
      rw [hsq, hdet] at hid
      linarith
  have hdP := hdecomp W_P hP
  have hdQ := hdecomp W_Q hQ
  refine ⟨hdP, hdQ, ?_⟩
  let cP := det2 W_P (orthoRot2 e)
  let cQ := det2 W_Q (orthoRot2 e)
  have hsigma : det2 W_P W_Q = cP - cQ := by
    conv_lhs => rw [hdP, hdQ]
    change (-e.2 + cP * e.1) * (e.1 + cQ * e.2) - (e.1 + cP * e.2) * (-e.2 + cQ * e.1) = cP - cQ
    have hid : (-e.2 + cP * e.1) * (e.1 + cQ * e.2) - (e.1 + cP * e.2) * (-e.2 + cQ * e.1) =
        (cP - cQ) * (e.1 ^ 2 + e.2 ^ 2) := by ring
    rw [hid, hsq, mul_one]
  rw [hsigma]
  conv_lhs => rw [hdP, hdQ]
  ext <;> dsimp only [cP, cQ, orthoRot2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-! ### 5. Exceptional-block transfer exponent bounds (`R12` eq. (5), L155–159) -/

/-- Quantitative verification of the exceptional-block hypothesis (`R12` eq. (5) & L155–159):
for `0 < η < 1 / 20`, `20 ≤ b`, `(1 - η / 4) * b < x < (1 - η / 8) * b`,
`|h_r0 - b / 4| ≤ η * b / 20`, `Δ_r0 = x + h_r0`, and `|m' - x| ≤ η * b / 20`, taking `κ = η / 10`
satisfies `κ * Δ_r0 ≤ m' ≤ Δ_r0 - 1`, `x + b ≤ Δ_r0 / κ`, and
`max (b - h_r0) (h_r0 + (1 - η) * b) ≤ Δ_r0 - (1 / 3) * η * b ≤ (1 - 2 * κ) * Δ_r0`. -/
theorem exceptional_block_exponent_bound {η b x h_r0 m' : ℝ}
    (hη_pos : 0 < η) (hη_hi : η < 1 / 20) (hb : 20 ≤ b)
    (hx_lo : (1 - η / 4) * b < x) (hx_hi : x < (1 - η / 8) * b)
    (hh_r0 : |h_r0 - b / 4| ≤ η * b / 20)
    (hm' : |m' - x| ≤ η * b / 20) :
    let Δ_r0 : ℝ := x + h_r0
    let κ : ℝ := η / 10
    0 < κ ∧
    κ * Δ_r0 ≤ m' ∧
    m' ≤ Δ_r0 - 1 ∧
    x + b ≤ Δ_r0 / κ ∧
    max (b - h_r0) (h_r0 + (1 - η) * b) ≤ Δ_r0 - (1 / 3 : ℝ) * η * b ∧
    Δ_r0 - (1 / 3 : ℝ) * η * b ≤ (1 - 2 * κ) * Δ_r0 := by
  intro Δ_r0 κ
  have hr0_bounds := abs_le.mp hh_r0
  have hm'_bounds := abs_le.mp hm'
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  have hΔ_lo : (6 / 5 : ℝ) * b ≤ Δ_r0 := by dsimp only [Δ_r0]; nlinarith
  have hΔ_hi : Δ_r0 ≤ (5 / 4 : ℝ) * b := by dsimp only [Δ_r0]; nlinarith
  refine ⟨hκ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [κ]
    nlinarith
  · dsimp only [Δ_r0]
    nlinarith
  · rw [le_div_iff₀ hκ_pos]
    dsimp only [κ]
    nlinarith
  · apply max_le
    · dsimp only [Δ_r0]; nlinarith
    · dsimp only [Δ_r0]; nlinarith
  · dsimp only [κ]
    nlinarith

end SmallParameterStandardMap.Excursions
