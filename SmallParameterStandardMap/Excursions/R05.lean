module

public import SmallParameterStandardMap.Defs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

/-!
# Record `R05` (`757ba21e5222d436`): Peak Displacement Coupling, Valley Counting & Dyadic Smoothing

Core analytical, geometric, and measure-theoretic lemmas from `R05`:
1. Valley rise band-integral monotonicity and `AEMeasurable` Markov tail bound
   `(ν {b₀ > D}).toReal ≤ (∫ b₀ dν) / D` + `a * ∫_{b₀ > D} b₀ dν ≤ a * ∫ b₀ dν`.
2. Measurable signed coordinate unit-axis selector `peakCoordAxis : ℝ × ℝ → ℝ × ℝ` satisfying
   `normSq2 (peakCoordAxis e) = 1` and `(√2)⁻¹ ≤ det2 e (peakCoordAxis e)` for every unit vector `e`.
3. Dyadic scale-refinement entropy gain lower bound (`R05` L84):
   `(x - y)² / (2 (x + y)) ≤ x log(x / y) - x + y` for `0 ≤ x`, `0 < y`.
4. Perspective function `Ψ(u, w) = w² / u` subadditivity (`(w₁ + w₂)² / (u₁ + u₂) ≤ w₁²/u₁ + w₂²/u₂`)
   and tag-density triangle estimate `|w - w₀| ≤ |u - u₀| + u |w/u - w₀/u₀|` (`R05` L86–89).
-/

namespace SmallParameterStandardMap.Excursions

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

/-! ### 1. Valley rise band integrals and Markov tail inequality -/

/-- Valley counting band integral bound and Markov tail bound (`R05` L21–22, L61) without
requiring exact measurability of `b0` beyond `Integrable b0 ν`. -/
theorem valley_band_and_markov_bounds {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν]
    (b0 : Ω → ℝ) (hb0_nn : ∀ ω, 0 ≤ b0 ω) (hb0_int : Integrable b0 ν)
    {a D : ℝ} (ha : 0 < a) (hD : 0 < D) :
    (a * ∫ ω in { ω | D < b0 ω }, b0 ω ∂ν ≤ a * ∫ ω, b0 ω ∂ν) ∧
    (∀ D_hi : ℝ,
      ∫ ω in { ω | D < b0 ω ∧ b0 ω ≤ D_hi }, b0 ω ∂ν ≤
        ∫ ω in { ω | D < b0 ω }, b0 ω ∂ν) ∧
    ((ν { ω | D < b0 ω }).toReal ≤ (∫ ω, b0 ω ∂ν) / D) := by
  have hle_univ : ∫ ω in { ω | D < b0 ω }, b0 ω ∂ν ≤ ∫ ω, b0 ω ∂ν :=
    setIntegral_le_integral hb0_int (Eventually.of_forall hb0_nn)
  refine ⟨mul_le_mul_of_nonneg_left hle_univ ha.le, ?_, ?_⟩
  · intro D_hi
    have hsub : { ω | D < b0 ω ∧ b0 ω ≤ D_hi } ⊆ { ω | D < b0 ω } := fun _ h => h.1
    exact setIntegral_mono_set hb0_int.integrableOn (Eventually.of_forall hb0_nn)
      hsub.eventuallySubset
  · -- Markov's inequality via `mul_meas_ge_le_lintegral₀` for `ENNReal.ofReal ∘ b0`
    have hae_meas : AEMeasurable (fun ω => ENNReal.ofReal (b0 ω)) ν :=
      hb0_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hmarkov := mul_meas_ge_le_lintegral₀ hae_meas (ENNReal.ofReal D)
    have hset_sub : { ω | D < b0 ω } ⊆ { ω | ENNReal.ofReal D ≤ ENNReal.ofReal (b0 ω) } :=
      fun ω hω => ENNReal.ofReal_le_ofReal (le_of_lt hω)
    have hmeas_le :
        ENNReal.ofReal D * ν { ω | D < b0 ω } ≤ ∫⁻ ω, ENNReal.ofReal (b0 ω) ∂ν :=
      (mul_le_mul_of_nonneg_left (measure_mono hset_sub) zero_le).trans hmarkov
    have hlint : ∫⁻ ω, ENNReal.ofReal (b0 ω) ∂ν = ENNReal.ofReal (∫ ω, b0 ω ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal hb0_int (Eventually.of_forall hb0_nn)).symm
    rw [hlint] at hmeas_le
    have hfin : ν { ω | D < b0 ω } ≠ ⊤ := measure_ne_top ν _
    have hint_nn : 0 ≤ ∫ ω, b0 ω ∂ν := integral_nonneg hb0_nn
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hD.le] at hmeas_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff hint_nn).mp hmeas_le
    exact (le_div_iff₀' hD).mpr hreal

/-! ### 2. Measurable signed coordinate unit-axis selection (`det(e, v) ≥ 1 / √2`) -/

/-- Measurable choice of signed coordinate unit vector `v ∈ {(0, 1), (0, -1), (-1, 0), (1, 0)}`
maximizing `det2 e v` (`R05` L37, `R12` L45, `R15` L48). -/
noncomputable def peakCoordAxis (e : ℝ × ℝ) : ℝ × ℝ :=
  if |e.2| ≤ |e.1| then
    if 0 ≤ e.1 then (0, 1) else (0, -1)
  else
    if 0 ≤ e.2 then (-1, 0) else (1, 0)

theorem measurable_peakCoordAxis : Measurable peakCoordAxis := by
  unfold peakCoordAxis
  refine Measurable.ite (measurableSet_le measurable_snd.norm measurable_fst.norm) ?_ ?_
  · exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      measurable_const measurable_const
  · exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
      measurable_const measurable_const

theorem normSq2_peakCoordAxis (e : ℝ × ℝ) : normSq2 (peakCoordAxis e) = 1 := by
  unfold peakCoordAxis
  split_ifs <;> simp [normSq2]

/-- For every unit vector `e` (`normSq2 e = 1`), `(√2)⁻¹ ≤ det2 e (peakCoordAxis e) ≤ 1`. -/
theorem det2_peakCoordAxis_bounds {e : ℝ × ℝ} (he : normSq2 e = 1) :
    (Real.sqrt 2)⁻¹ ≤ det2 e (peakCoordAxis e) ∧ det2 e (peakCoordAxis e) ≤ 1 := by
  have he_sq : e.1 ^ 2 + e.2 ^ 2 = 1 := he
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdet_eq : det2 e (peakCoordAxis e) = max |e.1| |e.2| := by
    unfold peakCoordAxis
    by_cases h12 : |e.2| ≤ |e.1|
    · simp only [h12, ↓reduceIte, max_eq_left h12]
      by_cases h1 : 0 ≤ e.1
      · simp only [h1, ↓reduceIte, abs_of_nonneg h1, det2]; ring
      · push Not at h1
        simp only [not_le_of_gt h1, ↓reduceIte, abs_of_neg h1, det2]; ring
    · push Not at h12
      simp only [not_le_of_gt h12, ↓reduceIte, max_eq_right h12.le]
      by_cases h2 : 0 ≤ e.2
      · simp only [h2, ↓reduceIte, abs_of_nonneg h2, det2]; ring
      · push Not at h2
        simp only [not_le_of_gt h2, ↓reduceIte, abs_of_neg h2, det2]; ring
  rw [hdet_eq]
  have hmax_nn : 0 ≤ max |e.1| |e.2| := le_trans (abs_nonneg _) (le_max_left _ _)
  have hmax_sq_ge : (1 / 2 : ℝ) ≤ (max |e.1| |e.2|) ^ 2 := by
    have h1 : e.1 ^ 2 ≤ (max |e.1| |e.2|) ^ 2 := by
      rw [← sq_abs e.1]
      exact sq_le_sq' (by linarith [abs_nonneg e.1, le_max_left |e.1| |e.2|]) (le_max_left _ _)
    have h2 : e.2 ^ 2 ≤ (max |e.1| |e.2|) ^ 2 := by
      rw [← sq_abs e.2]
      exact sq_le_sq' (by linarith [abs_nonneg e.2, le_max_right |e.1| |e.2|]) (le_max_right _ _)
    linarith
  have hmax_sq_le : (max |e.1| |e.2|) ^ 2 ≤ 1 := by
    rcases max_cases |e.1| |e.2| with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · rw [hEq, sq_abs]; nlinarith [sq_nonneg e.2]
    · rw [hEq, sq_abs]; nlinarith [sq_nonneg e.1]
  constructor
  · have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    rw [← hinv_sq] at hmax_sq_ge
    nlinarith [hsqrt2_pos, inv_pos.mpr hsqrt2_pos]
  · nlinarith

/-! ### 3. Dyadic refinement entropy gain and perspective inequalities (`R05` Sec 3) -/

/-- Pointwise dyadic refinement entropy gain lower bound (`R05` L84):
`(x - y)² / (2 (x + y)) ≤ x log(x / y) - x + y` for `0 ≤ x` and `0 < y`. -/
theorem dyadic_entropy_gain_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x - y) ^ 2 / (2 * (x + y)) ≤ x * Real.log (x / y) - x + y := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [zero_sub, neg_sq, zero_add, zero_div, Real.log_zero, mul_zero]
    have : y ^ 2 / (2 * y) = y / 2 := by field_simp [hy.ne']
    linarith
  · -- Reduce by homogeneity `t = x / y > 0` to `f(t) = t log t - t + 1 - (t - 1)² / (2(t + 1)) ≥ 0`
    let t : ℝ := x / y
    have ht : 0 < t := div_pos hx_pos hy
    suffices h_unit : (t - 1) ^ 2 / (2 * (t + 1)) ≤ t * Real.log t - t + 1 by
      have hmul := mul_le_mul_of_nonneg_left h_unit hy.le
      have hLHS : y * ((t - 1) ^ 2 / (2 * (t + 1))) = (x - y) ^ 2 / (2 * (x + y)) := by
        have hxy : 0 < x + y := add_pos hx_pos hy
        have ht1 : 0 < t + 1 := by positivity
        dsimp only [t]
        field_simp [hy.ne', hxy.ne', ht1.ne']
      have hRHS : y * (t * Real.log t - t + 1) = x * Real.log (x / y) - x + y := by
        dsimp only [t]
        field_simp [hy.ne']
      linarith
    -- Note `(t - 1)² / (2(t + 1)) = t / 2 - 3 / 2 + 2 / (t + 1)`
    let f : ℝ → ℝ := fun s => s * Real.log s - s + 1 - (s / 2 - 3 / 2 + 2 / (s + 1))
    let f' : ℝ → ℝ := fun s => Real.log s - 1 / 2 + 2 / (s + 1) ^ 2
    have hf_eq : ∀ s : ℝ, 0 < s →
        f s = s * Real.log s - s + 1 - (s - 1) ^ 2 / (2 * (s + 1)) := by
      intro s hs
      have hs1 : s + 1 ≠ 0 := by linarith
      dsimp only [f]
      field_simp [hs1]
      ring
    have hderiv_f' : ∀ s : ℝ, 0 < s →
        HasDerivAt f' ((s ^ 3 + 3 * s ^ 2 - s + 1) / (s * (s + 1) ^ 3)) s := by
      intro s hs
      have hs1 : 0 < s + 1 := by linarith
      have hd1 : HasDerivAt Real.log (s⁻¹) s := Real.hasDerivAt_log hs.ne'
      have hd_lin : HasDerivAt (fun u => u + 1) 1 s := by
        convert (hasDerivAt_id' s).add_const (1 : ℝ) using 1
      have hd_sq : HasDerivAt (fun u => (u + 1) ^ 2) (2 * (s + 1)) s := by
        convert hd_lin.mul hd_lin using 1
        · ext u; simp [sq]
        · ring
      have hd_inv : HasDerivAt (fun u => 2 / (u + 1) ^ 2) (-4 * (s + 1) / ((s + 1) ^ 2) ^ 2) s := by
        have hinv := hd_sq.inv (pow_ne_zero 2 hs1.ne')
        convert hinv.const_mul 2 using 1
        · ext u; simp [div_eq_mul_inv]
        · field_simp [hs1.ne']; ring
      have hd_sub := (hd1.sub_const (1 / 2 : ℝ)).add hd_inv
      convert hd_sub using 1
      field_simp [hs.ne', hs1.ne']
      ring
    have hf''_pos : ∀ s : ℝ, 0 < s →
        0 ≤ (s ^ 3 + 3 * s ^ 2 - s + 1) / (s * (s + 1) ^ 3) := by
      intro s hs
      apply div_nonneg
      · have : s ^ 3 + 3 * s ^ 2 - s + 1 = s ^ 3 + 2 * s ^ 2 + (s - 1 / 2) ^ 2 + 3 / 4 := by ring
        rw [this]
        positivity
      · positivity
    have hderiv_f : ∀ s : ℝ, 0 < s → HasDerivAt f (f' s) s := by
      intro s hs
      have hs1 : 0 < s + 1 := by linarith
      have hd_slog : HasDerivAt (fun u => u * Real.log u) (Real.log s + 1) s := by
        convert (hasDerivAt_id' s).mul (Real.hasDerivAt_log hs.ne') using 1
        field_simp [hs.ne']
      have hd_poly : HasDerivAt (fun u => u - 1 + (u / 2 - 3 / 2)) (3 / 2) s := by
        have h1 := (hasDerivAt_id' s).sub_const (1 : ℝ)
        have h2 := ((hasDerivAt_id' s).div_const (2 : ℝ)).sub_const (3 / 2 : ℝ)
        convert h1.add h2 using 1
        ring
      have hd_lin : HasDerivAt (fun u => u + 1) 1 s := by
        convert (hasDerivAt_id' s).add_const (1 : ℝ) using 1
      have hd_frac : HasDerivAt (fun u => 2 / (u + 1)) (-2 / (s + 1) ^ 2) s := by
        convert (hd_lin.inv hs1.ne').const_mul 2 using 1
        · ext u; simp [div_eq_mul_inv]
        · field_simp [hs1.ne']
      have hd_all := (hd_slog.sub hd_poly).sub hd_frac
      convert hd_all using 1
      · ext u; simp only [f, Pi.sub_apply]; ring
      · dsimp only [f']; ring
    have hf1 : f 1 = 0 := by
      rw [hf_eq 1 zero_lt_one, Real.log_one]
      norm_num
    have hf'1 : f' 1 = 0 := by
      dsimp only [f']
      rw [Real.log_one]
      norm_num
    -- Monotonicity of `f'` on `(0, ∞)` implies `f' ≤ 0` on `(0, 1]` and `f' ≥ 0` on `[1, ∞)`
    have hmono_f' : MonotoneOn f' (Ioi (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
      · exact fun s hs => (hderiv_f' s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hderiv_f' s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs_pos : 0 < s := interior_subset hs
        rw [(hderiv_f' s hs_pos).deriv]
        exact hf''_pos s hs_pos
    have hft_nn : 0 ≤ f t := by
      rcases le_total t 1 with ht1 | h1t
      · have hanti_f : AntitoneOn f (Icc t 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc t 1) ?_ ?_ ?_
          · exact fun s hs => (hderiv_f s (lt_of_lt_of_le ht hs.1)).continuousAt.continuousWithinAt
          · exact fun s hs =>
              (hderiv_f s (lt_of_lt_of_le ht (interior_subset hs).1)).differentiableAt.differentiableWithinAt
          · intro s hs
            have hs_mem : s ∈ Icc t 1 := interior_subset hs
            have hs_pos : 0 < s := lt_of_lt_of_le ht hs_mem.1
            rw [(hderiv_f s hs_pos).deriv, ← hf'1]
            exact hmono_f' (mem_Ioi.mpr hs_pos) (mem_Ioi.mpr zero_lt_one) hs_mem.2
        have := hanti_f ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
        linarith
      · have hmono_f : MonotoneOn f (Icc 1 t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 1 t) ?_ ?_ ?_
          · exact fun s hs => (hderiv_f s (lt_of_lt_of_le zero_lt_one hs.1)).continuousAt.continuousWithinAt
          · exact fun s hs =>
              (hderiv_f s (lt_of_lt_of_le zero_lt_one (interior_subset hs).1)).differentiableAt.differentiableWithinAt
          · intro s hs
            have hs_mem : s ∈ Icc 1 t := interior_subset hs
            have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_mem.1
            rw [(hderiv_f s hs_pos).deriv, ← hf'1]
            exact hmono_f' (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr hs_pos) hs_mem.1
        have := hmono_f ⟨le_rfl, h1t⟩ ⟨h1t, le_rfl⟩ h1t
        linarith
    rw [hf_eq t ht] at hft_nn
    linarith

/-- Perspective convexity / subadditivity (`R05` L86–87):
`(w₁ + w₂)² / (u₁ + u₂) ≤ w₁² / u₁ + w₂² / u₂` for `u₁, u₂ > 0`. -/
theorem perspective_sq_div_subadd {u₁ u₂ w₁ w₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    (w₁ + w₂) ^ 2 / (u₁ + u₂) ≤ w₁ ^ 2 / u₁ + w₂ ^ 2 / u₂ := by
  have hu : 0 < u₁ + u₂ := add_pos hu₁ hu₂
  rw [div_le_iff₀ hu]
  have hdiff : (w₁ ^ 2 / u₁ + w₂ ^ 2 / u₂) * (u₁ + u₂) - (w₁ + w₂) ^ 2 =
      (u₁ * w₂ - u₂ * w₁) ^ 2 / (u₁ * u₂) := by
    field_simp [hu₁.ne', hu₂.ne']
    ring
  have hnn : 0 ≤ (u₁ * w₂ - u₂ * w₁) ^ 2 / (u₁ * u₂) := by positivity
  linarith

/-- Tag-proportion triangle inequality (`R05` L88):
`|w - w₀| ≤ |u - u₀| + u * |w / u - w₀ / u₀|` for `0 < u`, `0 < u₀`, and `|w₀| ≤ u₀`. -/
theorem tag_proportion_diff_le {u u₀ w w₀ : ℝ} (hu : 0 < u) (hu₀ : 0 < u₀)
    (hw₀ : |w₀| ≤ u₀) :
    |w - w₀| ≤ |u - u₀| + u * |w / u - w₀ / u₀| := by
  have hratio : |w₀ / u₀| ≤ 1 := by
    rw [abs_div, abs_of_pos hu₀]
    exact (div_le_one hu₀).mpr hw₀
  have hid : w - w₀ = (w₀ / u₀) * (u - u₀) + u * (w / u - w₀ / u₀) := by
    field_simp [hu.ne', hu₀.ne']
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul, abs_of_pos hu]))
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hratio

end SmallParameterStandardMap.Excursions
