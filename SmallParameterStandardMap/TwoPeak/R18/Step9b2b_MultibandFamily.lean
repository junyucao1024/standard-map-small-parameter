module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b1_PrelimitMainArray

@[expose] public section

/-!
# `R18` Step 9b2b: Multi-Band Finite-Stage `R13` Family & `W_K`/`W_def` Bounds (`R15`, `R16` Part 1)

1. `sum_Ico_linear_div_two_pow_le`: geometric tail `∑_{b ∈ Ico b_min B_max} (1 + b) / 2^b ≤ 4 (2 + b_min) / 2^{b_min}`.
2. `sum_band_mass_mul_pow_le`: disjoint band mass bound `∑ 2^k m_{2^k} ≤ (valleyMeas SL D univ).toReal`.
3. `r15_multiband_dyadicLaw_family`: packages all active `(b, θ, T)` with `θ.pOnLeft = pOnLeft`
   into `(I_act, L_fam)` satisfying all hypotheses of `r15StageMainArrayLaw_props`, exact
   `Z_act = valleyMeas SL D Dom_cut`, `W_K ≤ 5 * V_tot`, and `W_def → 0` as `b_min → ∞, β → 0`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Geometric tail bound `∑ b ∈ Finset.Ico b_min B_max, (1 + b) / 2^b ≤ 4 * (2 + b_min) / 2^{b_min}`. -/
lemma sum_Ico_linear_div_two_pow_le (b_min B_max : ℕ) :
    ∑ b ∈ Finset.Ico b_min B_max, (1 + (b : ℝ)) / (2 : ℝ) ^ b ≤
      4 * (2 + (b_min : ℝ)) / (2 : ℝ) ^ b_min := by
  let g : ℕ → ℝ := fun n => 4 * (2 + (n : ℝ)) / (2 : ℝ) ^ n
  have hstep : ∀ n : ℕ, (1 + (n : ℝ)) / (2 : ℝ) ^ n ≤ g n - g (n + 1) := fun n => by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    dsimp only [g]
    rw [pow_succ]; push_cast
    have hrew : 4 * (2 + (n : ℝ)) / (2 : ℝ) ^ n - 4 * (2 + ((n : ℝ) + 1)) / ((2 : ℝ) ^ n * 2) =
        (2 + 2 * (n : ℝ)) / (2 : ℝ) ^ n := by field_simp [h2.ne']; ring
    rw [hrew, div_le_div_iff_of_pos_right h2]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have htel : ∀ m : ℕ, b_min ≤ m → ∑ b ∈ Finset.Ico b_min m, (g b - g (b + 1)) = g b_min - g m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
  by_cases hle : b_min ≤ B_max
  · calc ∑ b ∈ Finset.Ico b_min B_max, (1 + (b : ℝ)) / (2 : ℝ) ^ b
        ≤ ∑ b ∈ Finset.Ico b_min B_max, (g b - g (b + 1)) :=
          Finset.sum_le_sum fun b _ => hstep b
      _ = g b_min - g B_max := htel B_max hle
      _ ≤ g b_min := by
          have hg0 : 0 ≤ g B_max := by dsimp only [g]; positivity
          linarith
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hle), Finset.sum_empty]; positivity

/-- Elementary bound `Real.log x ≤ 2 * Real.sqrt x` for all `x ≥ 0`. -/
private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := by
    have := Real.add_one_le_exp (Real.sqrt x - 1)
    have hpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hle : Real.sqrt x ≤ Real.exp (Real.sqrt x - 1) := by linarith
    have hlog := Real.log_le_log hpos hle
    rwa [Real.log_exp] at hlog
  rw [Real.log_sqrt hx.le] at h1
  linarith

/-- Pure arithmetic helper for the per-band information deficit bound in `r15_multiband_dyadicLaw_family`. -/
private lemma r15_band_def_arith_le {C_T C_tot β D₀ ν_b : ℝ} {k : ℕ}
    (hCT2 : 2 ≤ C_T) (hC_pos : 0 < C_tot) (hD0_12 : (10 : ℝ) ^ (12 : ℕ) ≤ D₀)
    (hDb_ge : D₀ ≤ (2 : ℝ) ^ k) (hν_nn : 0 ≤ ν_b) :
    8 * (2000 * ((8 * C_tot / (2 : ℝ) ^ k) * (1 + Real.log ((2 : ℝ) ^ k)) + C_tot / (Real.exp 1 * (2 : ℝ) ^ k)) +
      8 * C_tot / (Real.exp 1 * (2 : ℝ) ^ k)) + 4 / (Real.exp 1 * (2 : ℝ) ^ k) +
    ν_b * (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) + Real.log (2 + (2 : ℝ) ^ k)) + 6 * r15LD β ((2 : ℝ) ^ k)) +
      Real.log ((2 : ℝ) ^ k) + 1 + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) ≤
    ((1 + (k : ℝ)) / (2 : ℝ) ^ k) * (160000 * C_tot + 64 * C_tot + 4) +
      ((2 : ℝ) ^ k * ν_b) *
        (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) / D₀ + 4 / Real.sqrt D₀) +
          6 * (1 / Real.sqrt D₀ + β)) + (2 / Real.sqrt D₀ + 20 / D₀)) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hD0_pos : 0 < D₀ := by linarith only [hD0_12]
  refine add_le_add ?_ ?_
  · have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hlog2k : Real.log ((2 : ℝ) ^ k) ≤ (k : ℝ) := by
      rw [Real.log_pow]
      have hlog2_lt1 : Real.log 2 ≤ 1 :=
        (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith only [Real.exp_one_gt_d9])
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_e : ∀ x : ℝ, 0 ≤ x → x / (Real.exp 1 * (2 : ℝ) ^ k) ≤ x / (2 : ℝ) ^ k := fun x hx =>
      div_le_div_of_nonneg_left hx h2k_pos (by nlinarith)
    have h1 : (8 * C_tot / (2 : ℝ) ^ k) * (1 + Real.log ((2 : ℝ) ^ k)) ≤
        8 * C_tot * ((1 + (k : ℝ)) / (2 : ℝ) ^ k) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) h2k_pos.le) (by positivity)
    have h2 : C_tot / (Real.exp 1 * (2 : ℝ) ^ k) ≤ C_tot * ((1 + (k : ℝ)) / (2 : ℝ) ^ k) := by
      calc C_tot / (Real.exp 1 * (2 : ℝ) ^ k) ≤ C_tot / (2 : ℝ) ^ k := hinv_e C_tot hC_pos.le
        _ ≤ C_tot * ((1 + (k : ℝ)) / (2 : ℝ) ^ k) := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) h2k_pos.le
    have h3 : 8 * C_tot / (Real.exp 1 * (2 : ℝ) ^ k) ≤ 8 * C_tot * ((1 + (k : ℝ)) / (2 : ℝ) ^ k) := by
      calc 8 * C_tot / (Real.exp 1 * (2 : ℝ) ^ k) ≤ 8 * C_tot / (2 : ℝ) ^ k := hinv_e (8 * C_tot) (by positivity)
        _ ≤ 8 * C_tot * ((1 + (k : ℝ)) / (2 : ℝ) ^ k) := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) h2k_pos.le
    have h4 : 4 / (Real.exp 1 * (2 : ℝ) ^ k) ≤ 4 * ((1 + (k : ℝ)) / (2 : ℝ) ^ k) := by
      calc 4 / (Real.exp 1 * (2 : ℝ) ^ k) ≤ 4 / (2 : ℝ) ^ k := hinv_e 4 (by norm_num)
        _ ≤ 4 * ((1 + (k : ℝ)) / (2 : ℝ) ^ k) := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) h2k_pos.le
    have ht_nn : 0 ≤ C_tot * ((1 + (k : ℝ)) / (2 : ℝ) ^ k) := by positivity
    linarith only [h1, h2, h3, h4, ht_nn]
  · have hrt_le : Real.sqrt D₀ ≤ Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_le_sqrt hDb_ge
    have hrt_pos : 0 < Real.sqrt D₀ := Real.sqrt_pos.mpr hD0_pos
    have hrt2k_pos : 0 < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.mpr h2k_pos
    have hsq2k : Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
      Real.mul_self_sqrt h2k_pos.le
    have hlog_CT_nn : 0 ≤ Real.log (2 + C_T) := Real.log_nonneg (by linarith)
    have hlog_CT : Real.log (2 + C_T) / (2 : ℝ) ^ k ≤ Real.log (2 + C_T) / D₀ :=
      div_le_div_of_nonneg_left hlog_CT_nn hD0_pos hDb_ge
    have hlog_2D : Real.log (2 + (2 : ℝ) ^ k) / (2 : ℝ) ^ k ≤ 4 / Real.sqrt D₀ := by
      have h1 : Real.log (2 + (2 : ℝ) ^ k) ≤ 2 * Real.sqrt (2 + (2 : ℝ) ^ k) := log_le_two_sqrt (by positivity)
      have h2 : Real.sqrt (2 + (2 : ℝ) ^ k) ≤ 2 * Real.sqrt ((2 : ℝ) ^ k) := by
        have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
        calc Real.sqrt (2 + (2 : ℝ) ^ k) ≤ Real.sqrt (4 * (2 : ℝ) ^ k) :=
              Real.sqrt_le_sqrt (by linarith only [hD0_12, hDb_ge])
          _ = Real.sqrt (2 ^ 2) * Real.sqrt ((2 : ℝ) ^ k) := by rw [← h4, Real.sqrt_mul (by norm_num)]
          _ = 2 * Real.sqrt ((2 : ℝ) ^ k) := by rw [Real.sqrt_sq (by norm_num)]
      have h3 : 4 * Real.sqrt ((2 : ℝ) ^ k) / (2 : ℝ) ^ k = 4 / Real.sqrt ((2 : ℝ) ^ k) := by
        field_simp [h2k_pos.ne', hrt2k_pos.ne']; linarith [hsq2k]
      calc Real.log (2 + (2 : ℝ) ^ k) / (2 : ℝ) ^ k
          ≤ (4 * Real.sqrt ((2 : ℝ) ^ k)) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right (by linarith) h2k_pos.le
        _ = 4 / Real.sqrt ((2 : ℝ) ^ k) := h3
        _ ≤ 4 / Real.sqrt D₀ := div_le_div_of_nonneg_left (by norm_num) hrt_pos hrt_le
    have hlog_D : Real.log ((2 : ℝ) ^ k) / (2 : ℝ) ^ k ≤ 2 / Real.sqrt D₀ := by
      have h1 : Real.log ((2 : ℝ) ^ k) ≤ 2 * Real.sqrt ((2 : ℝ) ^ k) := log_le_two_sqrt h2k_pos
      have h3 : 2 * Real.sqrt ((2 : ℝ) ^ k) / (2 : ℝ) ^ k = 2 / Real.sqrt ((2 : ℝ) ^ k) := by
        field_simp [h2k_pos.ne', hrt2k_pos.ne']; linarith [hsq2k]
      calc Real.log ((2 : ℝ) ^ k) / (2 : ℝ) ^ k
          ≤ 2 * Real.sqrt ((2 : ℝ) ^ k) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right h1 h2k_pos.le
        _ = 2 / Real.sqrt ((2 : ℝ) ^ k) := h3
        _ ≤ 2 / Real.sqrt D₀ := div_le_div_of_nonneg_left (by norm_num) hrt_pos hrt_le
    have hLD : r15LD β ((2 : ℝ) ^ k) / (2 : ℝ) ^ k ≤ 1 / Real.sqrt D₀ + β := by
      unfold r15LD
      rw [add_div, mul_div_cancel_right₀ _ h2k_pos.ne']
      have h3 : Real.sqrt ((2 : ℝ) ^ k) / (2 : ℝ) ^ k = 1 / Real.sqrt ((2 : ℝ) ^ k) := by
        field_simp [h2k_pos.ne', hrt2k_pos.ne']; linarith [hsq2k]
      rw [h3]; exact add_le_add (div_le_div_of_nonneg_left zero_le_one hrt_pos hrt_le) le_rfl
    have hconst_le : 1 + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43 ≤ 20 := by
      have h1 : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith only [Real.exp_one_gt_d9])
      have h2 : Real.log 4 ≤ 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
      have h3 : Real.log 165 ≤ 8 := by
        have : (165 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
        have hl := Real.log_le_log (by norm_num) this; rw [Real.log_pow] at hl; push_cast at hl; linarith
      have h4 : Real.log 43 ≤ 6 := by
        have : (43 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) := by norm_num
        have hl := Real.log_le_log (by norm_num) this; rw [Real.log_pow] at hl; push_cast at hl; linarith
      linarith
    have hconst_div : (1 + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) / (2 : ℝ) ^ k ≤ 20 / D₀ :=
      (div_le_div_of_nonneg_right hconst_le h2k_pos.le).trans (div_le_div_of_nonneg_left (by norm_num) hD0_pos hDb_ge)
    have hinner_div : (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) + Real.log (2 + (2 : ℝ) ^ k)) + 6 * r15LD β ((2 : ℝ) ^ k)) +
          Real.log ((2 : ℝ) ^ k) + 1 + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) / (2 : ℝ) ^ k ≤
        2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) / D₀ + 4 / Real.sqrt D₀) + 6 * (1 / Real.sqrt D₀ + β)) +
          (2 / Real.sqrt D₀ + 20 / D₀) := by
      have hrew : (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) + Real.log (2 + (2 : ℝ) ^ k)) + 6 * r15LD β ((2 : ℝ) ^ k)) +
            Real.log ((2 : ℝ) ^ k) + 1 + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) / (2 : ℝ) ^ k =
          2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) / (2 : ℝ) ^ k + Real.log (2 + (2 : ℝ) ^ k) / (2 : ℝ) ^ k) +
            6 * (r15LD β ((2 : ℝ) ^ k) / (2 : ℝ) ^ k)) +
            (Real.log ((2 : ℝ) ^ k) / (2 : ℝ) ^ k + (1 + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) / (2 : ℝ) ^ k) := by
        field_simp [h2k_pos.ne']; ring
      rw [hrew]
      have h40 : 0 ≤ 40 + 4 * C_T := by linarith
      nlinarith only [hlog_CT, hlog_2D, hlog_D, hLD, hconst_div, h40]
    have hmul := mul_le_mul_of_nonneg_left hinner_div (mul_nonneg h2k_pos.le hν_nn)
    have hcancel : ((2 : ℝ) ^ k * ν_b) *
        ((2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) + Real.log (2 + (2 : ℝ) ^ k)) + 6 * r15LD β ((2 : ℝ) ^ k)) +
          Real.log ((2 : ℝ) ^ k) + 1 + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) / (2 : ℝ) ^ k) =
        ν_b * (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) + Real.log (2 + (2 : ℝ) ^ k)) + 6 * r15LD β ((2 : ℝ) ^ k)) +
          Real.log ((2 : ℝ) ^ k) + 1 + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) := by
      field_simp [h2k_pos.ne']
    rwa [hcancel] at hmul

/-- Disjoint band-mass-times-`2^b` sum bound:
`∑ b ∈ Ico b_min B_max, (2^b) * (SL.ν (r15BandSlice SL Sel (2^b) J)).toReal ≤ (valleyMeas SL D univ).toReal`. -/
lemma sum_band_mass_mul_pow_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {D : ℝ} (hD : 1 ≤ D)
    {Sel : Set (LiftState Torus)} (hSel_m : MeasurableSet Sel)
    (hSel_b : ∀ x ∈ Sel, ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 ∧
      valleySmallerRise (SL.H x) x.2.2 < ⊤)
    (hω_fin : valleyMeas SL D univ < ⊤) (b_min B_max J : ℕ) :
    ∑ k ∈ Finset.Ico b_min B_max,
        (2 : ℝ) ^ k * (SL.ν (r15BandSlice SL Sel ((2 : ℝ) ^ k) J)).toReal ≤
      (valleyMeas SL D univ).toReal := by
  have := SL.isProb
  have hterm : ∀ k ∈ Finset.Ico b_min B_max,
      SL.ν (r15BandSlice SL Sel ((2 : ℝ) ^ k) J) * ENNReal.ofReal ((2 : ℝ) ^ k) ≤
        valleyMeas SL D (r15BandSlice SL Sel ((2 : ℝ) ^ k) J ×ˢ univ) := fun k _ => by
    have hsub : r15BandSlice SL Sel ((2 : ℝ) ^ k) J ×ˢ Ioo (0 : ℝ) ((2 : ℝ) ^ k) ⊆
        (r15BandSlice SL Sel ((2 : ℝ) ^ k) J ×ˢ univ) ∩
          { q : LiftState Torus × ℝ | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧
            0 < q.2 ∧ ENNReal.ofReal q.2 < valleySmallerRise (SL.H q.1) q.1.2.2 } := by
      rintro ⟨x, t⟩ ⟨hx, ht0, htk⟩
      have hxb := hSel_b x hx.1
      have hb1 : 1 ≤ (valleySmallerRise (SL.H x) x.2.2).toReal := by
        have h1 := ENNReal.toReal_mono hxb.2.ne hxb.1.le
        rw [ENNReal.toReal_ofReal (by linarith)] at h1; linarith
      have hsp := dyadicBand_spec hb1
      rw [hx.2.1] at hsp
      refine ⟨⟨hx, mem_univ _⟩, hxb.1, ht0, ?_⟩
      rw [← ENNReal.ofReal_toReal hxb.2.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_of_lt_of_le htk hsp.2.1)
    rw [valleyMeas, Measure.restrict_apply ((measurableSet_r15BandSlice SL hSel_m _ J).prod MeasurableSet.univ)]
    have hprod : (SL.ν.prod volume) (r15BandSlice SL Sel ((2 : ℝ) ^ k) J ×ˢ Ioo (0 : ℝ) ((2 : ℝ) ^ k)) =
        SL.ν (r15BandSlice SL Sel ((2 : ℝ) ^ k) J) * ENNReal.ofReal ((2 : ℝ) ^ k) := by
      rw [Measure.prod_prod, Real.volume_Ioo, sub_zero]
    rw [← hprod]; exact measure_mono hsub
  have hsum_enn : ∑ k ∈ Finset.Ico b_min B_max,
      SL.ν (r15BandSlice SL Sel ((2 : ℝ) ^ k) J) * ENNReal.ofReal ((2 : ℝ) ^ k) ≤
      valleyMeas SL D univ := by
    calc ∑ k ∈ Finset.Ico b_min B_max, SL.ν (r15BandSlice SL Sel ((2 : ℝ) ^ k) J) * ENNReal.ofReal ((2 : ℝ) ^ k)
        ≤ ∑ k ∈ Finset.Ico b_min B_max, valleyMeas SL D (r15BandSlice SL Sel ((2 : ℝ) ^ k) J ×ˢ univ) :=
          Finset.sum_le_sum hterm
      _ = valleyMeas SL D (⋃ k ∈ Finset.Ico b_min B_max, r15BandSlice SL Sel ((2 : ℝ) ^ k) J ×ˢ univ) :=
          (measure_biUnion_finset (f := fun k : ℕ => r15BandSlice SL Sel ((2 : ℝ) ^ k) J ×ˢ (univ : Set ℝ))
            (fun k₁ _ k₂ _ hne => disjoint_left.mpr fun p h1 h2 => by
              have heq : (2 : ℝ) ^ k₁ = (2 : ℝ) ^ k₂ := h1.1.2.1.symm.trans h2.1.2.1
              exact hne ((StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2))) heq))
            (fun k _ => (measurableSet_r15BandSlice SL hSel_m _ J).prod MeasurableSet.univ)).symm
      _ ≤ valleyMeas SL D univ := measure_mono (subset_univ _)
  have htr := ENNReal.toReal_mono hω_fin.ne hsum_enn
  rw [ENNReal.toReal_sum (fun k _ => (ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top).ne)] at htr
  refine le_trans ?_ htr
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- **Multi-band finite-stage `R13` family & `R15` main array package**:
for any stage with `r15ColDepthThresh ≤ 2^{b_min}`, finite cutoffs `b_min ≤ B_max`, `J`, and
target temporal side `pOnLeft : Bool`, packages all active `(b, θ, T)` with `θ.pOnLeft = pOnLeft`
into `I_act` and `L_fam` satisfying ALL hypotheses of `r15StageMainArrayLaw_props`, exact
`Z_act = valleyMeas SL D Dom_cut`, `W_K ≤ 5 * V_tot`, uniform `K_min`, `ζ_max`, and explicit
`W_def` bound vanishing as `b_min → ∞` and `β → 0`. -/
theorem r15_multiband_dyadicLaw_family {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hBm : MeasurableSet B_torus) (hGDm : MeasurableSet GoodDisk)
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    (hdet_step : ∀ z ∈ F.goodCarrier k_s, z ∉ B_torus →
      let r := ((F.sec k_s).stepBound z)⁻¹
      let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      ∀ ζ ∈ cBall r, let d1 := fderiv ℂ g ζ (1, 0); let d2 := fderiv ℂ g ζ (0, 1);
        d1.1 * d2.2 - d2.1 * d1.2 = 1)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000)
    (hβ_arm : β ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048)
    {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    (hω_fin : valleyMeas SL D univ < ⊤)
    (b_min B_max J : ℕ)
    (hb_thresh : r15ColDepthThresh C_B C_T d_shape a_ref L_cut ≤ (2 : ℝ) ^ b_min)
    (pOnLeft : Bool) :
    let Sel := R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β
    let D₀ : ℝ := (2 : ℝ) ^ b_min
    let C_tot : ℝ := max 2 (pairMeas SL univ).toReal
    let V_tot : ℝ := (valleyMeas SL D univ).toReal
    let Dom_cut : Set (LiftState Torus × ℝ) :=
      { q | q.1 ∈ Sel ∧ q ∈ TrimmedOffsetDom SL ∧
        decide (valleyPDir (SL.H q.1) q.1.2.2 = -1) = pOnLeft ∧
        (∃ k ∈ Finset.Ico b_min B_max, dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal = (2 : ℝ) ^ k) ∧
        Nat.floor (SL.H q.1 (valleyPDate (SL.H q.1) q.1.2.2) /
          (dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 8)) ∈ Finset.Ico 8 J }
    ∃ (I_act : Finset R15BandTileIdx)
      (L_fam : R15BandTileIdx → DyadicLawData (LiftState Torus) R15RowLabel ℤ),
      (∀ idx₁ ∈ I_act, ∀ idx₂ ∈ I_act, idx₁ ≠ idx₂ →
        Disjoint (r15BandTileSlice SL β Sel J idx₁) (r15BandTileSlice SL β Sel J idx₂)) ∧
      (∀ idx ∈ I_act,
        idx.1 ∈ Finset.Ico b_min B_max ∧
        idx.2.1.pOnLeft = pOnLeft ∧
        (128 : ℝ) ≤ (2 : ℝ) ^ idx.1 ∧
        0 < SL.ν (r15BandTileSlice SL β Sel J idx) ∧
        r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 ⊆ Ioo ((1 / 32 : ℝ) * (2 : ℝ) ^ idx.1) (2 * (2 : ℝ) ^ idx.1) ∧
        (L_fam idx).μE = (SL.ν (r15BandTileSlice SL β Sel J idx))⁻¹ • SL.ν.restrict (r15BandTileSlice SL β Sel J idx) ∧
        (L_fam idx).K = r15TileDepth ((2 : ℝ) ^ idx.1) ∧
        (L_fam idx).ζ = 2 * r15SlopeBound β a_ref ((2 : ℝ) ^ idx.1) ∧
        (L_fam idx).R_of = r15RowLabelOf SL (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 ∧
        (L_fam idx).C_of = r15ColLabelOf SD SL β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 ∧
        (L_fam idx).u = (fun x => (r15TileUnitCoord F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 x).1) ∧
        (L_fam idx).v = (fun x => (r15TileUnitCoord F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 x).2) ∧
        (L_fam idx).Sfull = r15BandTileSlice SL β Sel J idx ∧
        mutInfo ((L_fam idx).μE.map (fun e => ((L_fam idx).R_of e, (L_fam idx).C_of e))) ≠ ⊤ ∧
        r15TileDepth D₀ ≤ (L_fam idx).K ∧
        (L_fam idx).ζ ≤ 2 * r15SlopeBound β a_ref D₀) ∧
      ((⋃ idx ∈ I_act, r15BandTileSlice SL β Sel J idx ×ˢ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1) ⊆
        { q : LiftState Torus × ℝ | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧
          0 < q.2 ∧ ENNReal.ofReal q.2 < valleySmallerRise (SL.H q.1) q.1.2.2 }) ∧
      (∑ idx ∈ I_act, SL.ν (r15BandTileSlice SL β Sel J idx) * volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1) =
        valleyMeas SL D Dom_cut) ∧
      (∑ idx ∈ I_act, (SL.ν (r15BandTileSlice SL β Sel J idx)).toReal * ((L_fam idx).K : ℝ) ≤ 5 * V_tot) ∧
      (∑ idx ∈ I_act, (SL.ν (r15BandTileSlice SL β Sel J idx)).toReal *
        ((mutInfo ((L_fam idx).μE.map (fun e => ((L_fam idx).R_of e, (L_fam idx).C_of e)))).toReal +
          (2 * ((L_fam idx).K : ℝ) * Real.log 2 - finEnt ((L_fam idx).μE.map ((L_fam idx).sqMap (L_fam idx).K)))) ≤
        (4 * (2 + (b_min : ℝ)) / D₀) * (160000 * C_tot + 64 * C_tot + 4) +
          V_tot * (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) / D₀ + 4 / Real.sqrt D₀) +
            6 * (1 / Real.sqrt D₀ + β)) + (2 / Real.sqrt D₀ + 20 / D₀))) := by
  classical
  intro Sel D₀ C_tot V_tot Dom_cut
  have := SL.isProb
  have hSel_m : MeasurableSet Sel := measurableSet_r15ValleySelection SD SL hBm hGDm C_B C₃ C₄ m₀ a_ref d_shape ρ β
  have hD0_ge : ∀ k ∈ Finset.Ico b_min B_max, r15ColDepthThresh C_B C_T d_shape a_ref L_cut ≤ (2 : ℝ) ^ k := fun k hk =>
    hb_thresh.trans (pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hk).1)
  have hD0_12 : (10 : ℝ) ^ (12 : ℕ) ≤ D₀ := by
    have hrow : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D₀ := (le_max_left _ _).trans hb_thresh
    have hfr : r15FrameDepthThresh C_B C_T d_shape ≤ D₀ :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hrow
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans hfr
  -- Call `r15_band_dyadicLaw_family_bound` at each band `k ∈ Finset.Ico b_min B_max`
  have hband_fam : ∀ k ∈ Finset.Ico b_min B_max,
      ∃ L_k : (Σ _θ : R15Tag, ℤ × ℤ) → DyadicLawData (LiftState Torus) R15RowLabel ℤ,
        (∀ p ∈ ((r15TagFinset C_T ((2 : ℝ) ^ k) β).sigma fun θ => r15ActiveTileFinset SD β (1 / 128) ((2 : ℝ) ^ k) θ).filter
            (fun p => 0 < SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)),
          (L_k p).μE = (SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩))⁻¹ • SL.ν.restrict (r15BandTileSlice SL β Sel J ⟨k, p⟩) ∧
          (L_k p).K = r15TileDepth ((2 : ℝ) ^ k) ∧
          (L_k p).ζ = 2 * r15SlopeBound β a_ref ((2 : ℝ) ^ k) ∧
          (L_k p).R_of = r15RowLabelOf SL (1 / 128) ((2 : ℝ) ^ k) p.1 ∧
          (L_k p).C_of = r15ColLabelOf SD SL β (1 / 128) ((2 : ℝ) ^ k) p.1 ∧
          (L_k p).u = (fun x => (r15TileUnitCoord F k_s β (1 / 128) ((2 : ℝ) ^ k) p.1 x).1) ∧
          (L_k p).v = (fun x => (r15TileUnitCoord F k_s β (1 / 128) ((2 : ℝ) ^ k) p.1 x).2) ∧
          (L_k p).Sfull = r15BandTileSlice SL β Sel J ⟨k, p⟩ ∧
          mutInfo ((L_k p).μE.map (fun e => ((L_k p).R_of e, (L_k p).C_of e))) ≠ ⊤) ∧
        (∑ p ∈ ((r15TagFinset C_T ((2 : ℝ) ^ k) β).sigma fun θ => r15ActiveTileFinset SD β (1 / 128) ((2 : ℝ) ^ k) θ).filter
            (fun p => 0 < SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)),
          (SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)).toReal = (SL.ν (r15BandSlice SL Sel ((2 : ℝ) ^ k) J)).toReal) ∧
        (∑ p ∈ ((r15TagFinset C_T ((2 : ℝ) ^ k) β).sigma fun θ => r15ActiveTileFinset SD β (1 / 128) ((2 : ℝ) ^ k) θ).filter
            (fun p => 0 < SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)),
          (SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)).toReal *
            ((mutInfo ((L_k p).μE.map (fun e => ((L_k p).R_of e, (L_k p).C_of e)))).toReal +
              (2 * ((L_k p).K : ℝ) * Real.log 2 - finEnt ((L_k p).μE.map ((L_k p).sqMap (L_k p).K)))) ≤
          8 * (2000 * ((8 * C_tot / (2 : ℝ) ^ k) * (1 + Real.log ((2 : ℝ) ^ k)) + C_tot / (Real.exp 1 * (2 : ℝ) ^ k)) +
            8 * C_tot / (Real.exp 1 * (2 : ℝ) ^ k)) + 4 / (Real.exp 1 * (2 : ℝ) ^ k) +
          (SL.ν (r15BandSlice SL Sel ((2 : ℝ) ^ k) J)).toReal *
            (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) + Real.log (2 + (2 : ℝ) ^ k)) + 6 * r15LD β ((2 : ℝ) ^ k)) +
              Real.log ((2 : ℝ) ^ k) + 1 + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43)) := fun k hk =>
    r15_band_dyadicLaw_family_bound SD SL hD hBm hGDm hB0 hB_step hB_avoid hdet_step
      hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hβ_arm le_rfl (by norm_num) hW1 hGD htri_all (hD0_ge k hk) J
  let F_band (k : ℕ) : Finset (Σ _θ : R15Tag, ℤ × ℤ) :=
    ((r15TagFinset C_T ((2 : ℝ) ^ k) β).sigma fun θ => r15ActiveTileFinset SD β (1 / 128) ((2 : ℝ) ^ k) θ).filter
      (fun p => 0 < SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩))
  let F_side (k : ℕ) : Finset (Σ _θ : R15Tag, ℤ × ℤ) := (F_band k).filter fun p => p.1.pOnLeft = pOnLeft
  let I_act : Finset R15BandTileIdx := (Finset.Ico b_min B_max).sigma F_side
  let L_dummy : DyadicLawData (LiftState Torus) R15RowLabel ℤ :=
    { μE := SL.ν, hProb := SL.isProb, R_of := fun _ => (0, (0, 0)), C_of := fun _ => 0,
      u := fun _ => 0, v := fun _ => 0, hR := measurable_const, hC := measurable_const,
      hu := measurable_const, hv := measurable_const, K := 1, hK := Nat.zero_lt_one,
      ζ := 0, hζ := le_rfl, Sfull := univ, hSfull_meas := MeasurableSet.univ,
      hSfull_ae := ae_of_all _ fun _ => mem_univ _, huv_mem := fun _ _ => ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩,
      hrow_lip := fun _ _ _ _ _ => by simp, hcol_lip := fun _ _ _ _ _ => by simp }
  let L_fam : R15BandTileIdx → DyadicLawData (LiftState Torus) R15RowLabel ℤ := fun idx =>
    if h : idx.1 ∈ Finset.Ico b_min B_max then (Classical.choose (hband_fam idx.1 h)) idx.2 else L_dummy
  refine ⟨I_act, L_fam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Disjointness
    intro idx₁ _ idx₂ _ hne
    refine disjoint_left.mpr fun x h1 h2 => hne ?_
    have hk : idx₁.1 = idx₂.1 :=
      (StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2))) (h1.1.1.2.1.symm.trans h2.1.1.2.1)
    rcases idx₁ with ⟨k₁, θ₁, T₁⟩; rcases idx₂ with ⟨k₂, θ₂, T₂⟩
    dsimp only at hk; subst hk
    have hθ : θ₁ = θ₂ := h1.1.2.symm.trans h2.1.2
    subst hθ
    have hT : T₁ = T₂ := h1.2.symm.trans h2.2
    subst hT; rfl
  · -- Per-`idx` specs
    intro idx hidx
    rcases Finset.mem_sigma.mp hidx with ⟨hk, hp_side⟩
    rcases Finset.mem_filter.mp hp_side with ⟨hp_band, hside⟩
    have hspec_k := Classical.choose_spec (hband_fam idx.1 hk)
    have hp_sp := hspec_k.1 idx.2 hp_band
    have hL_eq : L_fam idx = (Classical.choose (hband_fam idx.1 hk)) idx.2 := by
      dsimp only [L_fam]; simp only [hk, ↓reduceDIte]
    have hDb_ge : D₀ ≤ (2 : ℝ) ^ idx.1 := pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hk).1
    have hpos : 0 < SL.ν (r15BandTileSlice SL β Sel J idx) := (Finset.mem_filter.mp hp_band).2
    have hne_S : (r15BandTileSlice SL β Sel J idx).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; rw [hem, measure_empty] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨x₀, hx₀⟩ := hne_S
    have hb1 : 1 ≤ (valleySmallerRise (SL.H x₀) x₀.2.2).toReal := by
      have h1 := ENNReal.toReal_mono hx₀.1.1.1.1.2.2.1.ne hx₀.1.1.1.1.2.1.le
      rw [ENNReal.toReal_ofReal (by linarith [le_max_right D 100])] at h1; linarith [le_max_right D 100]
    have hK_mono : r15TileDepth D₀ ≤ r15TileDepth ((2 : ℝ) ^ idx.1) :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le)
    have hζ_mono : r15SlopeBound β a_ref ((2 : ℝ) ^ idx.1) ≤ r15SlopeBound β a_ref D₀ := by
      unfold r15SlopeBound r15LD
      have hrt : Real.sqrt D₀ ≤ Real.sqrt ((2 : ℝ) ^ idx.1) := Real.sqrt_le_sqrt hDb_ge
      have hγ_pos : 0 < armPropEps ((2 - (1 + 1 / a_ref)) / 4) := by
        unfold armPropEps
        have h1 : 1 / a_ref < 1 := (div_lt_one (by linarith)).mpr ha
        linarith
      exact add_le_add (add_le_add
        (Real.exp_le_exp.mpr (by nlinarith [hβ_pos, hDb_ge, hrt]))
        (Real.exp_le_exp.mpr (by nlinarith [hγ_pos, hDb_ge])))
        (Real.exp_le_exp.mpr (by linarith))
    rw [hL_eq]
    refine ⟨hk, hside, by linarith only [hD0_12, hDb_ge], hpos,
      r15TagTrimIoo_sub_Ioo SL hb1 hx₀.1.1.2.1 hx₀.1.2,
      hp_sp.1, hp_sp.2.1, hp_sp.2.2.1, hp_sp.2.2.2.1, hp_sp.2.2.2.2.1, hp_sp.2.2.2.2.2.1,
      hp_sp.2.2.2.2.2.2.1, hp_sp.2.2.2.2.2.2.2.1, hp_sp.2.2.2.2.2.2.2.2,
      by rw [hp_sp.2.1]; exact hK_mono, by rw [hp_sp.2.2.1]; exact mul_le_mul_of_nonneg_left hζ_mono (by norm_num)⟩
  · -- Domain inclusion in `valleyMeas` base region
    rintro ⟨x, t⟩ hmem
    simp only [mem_iUnion, mem_prod] at hmem
    obtain ⟨idx, hidx, hx, ht⟩ := hmem
    have hD_lt : ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left D 100)) hx.1.1.1.1.2.1
    have hfin : valleySmallerRise (SL.H x) x.2.2 < ⊤ := hx.1.1.1.1.2.2.1
    have htrim := (r15TagTrimIoo_iff_trimmedOffsetDom SL hx.1.1.2.1 hx.1.2 t).mpr ht
    have hDb_pos : 0 < (2 : ℝ) ^ idx.1 := by positivity
    have hb1 : 1 ≤ (valleySmallerRise (SL.H x) x.2.2).toReal := by
      have h1 := ENNReal.toReal_mono hfin.ne hx.1.1.1.1.2.1.le
      rw [ENNReal.toReal_ofReal (by linarith [le_max_right D 100])] at h1; linarith [le_max_right D 100]
    have hsp := dyadicBand_spec hb1; rw [hx.1.1.2.1] at hsp
    have hlb_le : lowerBinEdge (valleySmallerRise (SL.H x) x.2.2).toReal ≤
        (valleySmallerRise (SL.H x) x.2.2).toReal := by
      unfold lowerBinEdge; rw [hx.1.1.2.1, div_le_iff₀ hDb_pos]; exact Int.floor_le _
    refine ⟨hD_lt, by linarith [ht.1, hDb_pos], ?_⟩
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith [htrim.2, hlb_le, hDb_pos, hx.1.1.2.1])
  · -- Exact total mass `Z_act = valleyMeas SL D Dom_cut`
    have hDom_sub : Dom_cut ⊆ { q : LiftState Torus × ℝ | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧
        0 < q.2 ∧ ENNReal.ofReal q.2 < valleySmallerRise (SL.H q.1) q.1.2.2 } := by
      rintro ⟨x, t⟩ ⟨hxSel, htrim, _, ⟨k, _, hDb⟩, _⟩
      have hD_lt := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left D 100)) hxSel.1.2.1
      have hfin := hxSel.1.2.2.1
      have hDb_pos : 0 < (2 : ℝ) ^ k := by positivity
      have hlb_le : lowerBinEdge (valleySmallerRise (SL.H x) x.2.2).toReal ≤
          (valleySmallerRise (SL.H x) x.2.2).toReal := by
        unfold lowerBinEdge; rw [hDb, div_le_iff₀ hDb_pos]; exact Int.floor_le _
      refine ⟨hD_lt, by linarith [htrim.1, hDb, hDb_pos], ?_⟩
      rw [← ENNReal.ofReal_toReal hfin.ne]
      have hb1 : 1 ≤ (valleySmallerRise (SL.H x) x.2.2).toReal := by
        have h1 := ENNReal.toReal_mono hfin.ne hxSel.1.2.1.le
        rw [ENNReal.toReal_ofReal (by linarith [le_max_right D 100])] at h1; linarith [le_max_right D 100]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith [htrim.2, hlb_le, hDb, hDb_pos])
    -- Decompose `Dom_cut` over `k ∈ Ico b_min B_max`, `θ ∈ r15TagFinset` (`pOnLeft`), `T ∈ r15ActiveTileFinset`
    let I_full : Finset R15BandTileIdx := (Finset.Ico b_min B_max).sigma fun k =>
      ((r15TagFinset C_T ((2 : ℝ) ^ k) β).filter fun θ => θ.pOnLeft = pOnLeft).sigma fun θ =>
        r15ActiveTileFinset SD β (1 / 128) ((2 : ℝ) ^ k) θ
    have hDom_eq : Dom_cut = ⋃ idx ∈ I_full,
        r15BandTileSlice SL β Sel J idx ×ˢ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 := by
      ext ⟨x, t⟩; simp only [Dom_cut, mem_ofPred_eq, mem_iUnion, mem_prod, I_full, Finset.mem_sigma, Finset.mem_filter]
      constructor
      · rintro ⟨hxSel, htrim, hside, ⟨k, hk, hDb⟩, hj⟩
        have hDb_col := hD0_ge k hk
        have hDb_row : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ (2 : ℝ) ^ k := (le_max_left _ _).trans hDb_col
        have hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ (2 : ℝ) ^ k :=
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_row
        have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ (2 : ℝ) ^ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
        have hDb_win : max (max (blockWinThreshold C_B) (d_shape + 10)) 100 ≤ (2 : ℝ) ^ k :=
          max_le (((le_max_left _ _).trans (le_max_left _ _)).trans hDb_frame) (by linarith only [hDb12])
        have hΘ := r15Tag_finset_cover_and_card (SD := SD) (SL := SL) (B_torus := B_torus)
          (C₃ := C₃) (C₄ := C₄) (m₀ := m₀) hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos
          (by linarith only [hβ_small]) hW1 hGD htri_all hDb_win
        set θ := r15TagOf SL β x
        have hθ_in : θ ∈ r15TagFinset C_T ((2 : ℝ) ^ k) β := hΘ.1 x hxSel hDb
        have hθ_side : θ.pOnLeft = pOnLeft := by
          dsimp only [θ, r15TagOf]; exact hside
        have hT_sp := r15ActiveTileFinset_spec hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small
          (le_rfl : (1 / 128 : ℝ) ≤ 1 / 128) hW1 hGD htri_all hDb_frame ⟨x, hxSel, hDb, rfl⟩
        refine ⟨⟨k, θ, r15TileIdx F k_s β (1 / 128) ((2 : ℝ) ^ k) θ x⟩,
          ⟨hk, ⟨hθ_in, hθ_side⟩, hT_sp.1 x hxSel hDb rfl⟩,
          ⟨⟨⟨hxSel, hDb, by rwa [hDb] at hj⟩, rfl⟩, rfl⟩,
          (r15TagTrimIoo_iff_trimmedOffsetDom SL hDb rfl t).mp htrim⟩
      · rintro ⟨⟨k, θ, T⟩, ⟨hk, ⟨_, hθ_side⟩, _⟩, ⟨⟨⟨hxSel, hDb, hj⟩, hθ⟩, _⟩, ht⟩
        refine ⟨hxSel, (r15TagTrimIoo_iff_trimmedOffsetDom SL hDb hθ t).mpr ht, ?_, ⟨k, hk, hDb⟩, by rwa [hDb]⟩
        have h := congrArg R15Tag.pOnLeft hθ; dsimp only [r15TagOf] at h; exact h.trans hθ_side
    have hDom_m : MeasurableSet Dom_cut := by
      rw [hDom_eq]
      exact Finset.measurableSet_biUnion I_full fun idx _ =>
        ((measurableSet_r15TagSlice SL β hSel_m _ J idx.2.1).inter
          ((measurable_r15TileIdx F k_s β (1 / 128) _ idx.2.1) (measurableSet_singleton idx.2.2))).prod
          (measurableSet_r15TagTrimIoo _ _)
    rw [valleyMeas, Measure.restrict_apply hDom_m, inter_eq_left.mpr (by exact hDom_sub : Dom_cut ⊆ valleyDom SL D), hDom_eq,
      measure_biUnion_finset
        (f := fun idx => r15BandTileSlice SL β Sel J idx ×ˢ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)
        (fun idx₁ _ idx₂ _ hne => disjoint_left.mpr fun p h1 h2 => hne (by
          have hk : idx₁.1 = idx₂.1 :=
            (StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2))) (h1.1.1.1.2.1.symm.trans h2.1.1.1.2.1)
          rcases idx₁ with ⟨k₁, θ₁, T₁⟩; rcases idx₂ with ⟨k₂, θ₂, T₂⟩; dsimp only at hk; subst hk
          have hθ : θ₁ = θ₂ := h1.1.1.2.symm.trans h2.1.1.2; subst hθ
          have hT : T₁ = T₂ := h1.1.2.symm.trans h2.1.2; subst hT; rfl))
        (fun idx _ => ((measurableSet_r15TagSlice SL β hSel_m _ J idx.2.1).inter
          ((measurable_r15TileIdx F k_s β (1 / 128) _ idx.2.1) (measurableSet_singleton idx.2.2))).prod
          (measurableSet_r15TagTrimIoo _ _))]
    simp_rw [Measure.prod_prod]
    have hI_sub : I_act ⊆ I_full := by
      intro idx hidx
      rcases Finset.mem_sigma.mp hidx with ⟨hk, hp⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_band, hside⟩
      rcases Finset.mem_sigma.mp (Finset.mem_filter.mp hp_band).1 with ⟨hθ, hT⟩
      exact Finset.mem_sigma.mpr ⟨hk, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hθ, hside⟩, hT⟩⟩
    exact Finset.sum_subset hI_sub fun idx hfull hnot => by
      have h0 : SL.ν (r15BandTileSlice SL β Sel J idx) = 0 := by
        by_contra hne
        have hpos : 0 < SL.ν (r15BandTileSlice SL β Sel J idx) := pos_iff_ne_zero.mpr hne
        rcases Finset.mem_sigma.mp hfull with ⟨hk, hp⟩
        rcases Finset.mem_sigma.mp hp with ⟨hθf, hT⟩
        rcases Finset.mem_filter.mp hθf with ⟨hθ, hside⟩
        exact hnot (Finset.mem_sigma.mpr ⟨hk, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_sigma.mpr ⟨hθ, hT⟩, hpos⟩, hside⟩⟩)
      rw [h0, zero_mul]
  · -- `W_K ≤ 5 * V_tot`
    have hK_le5 : ∀ k ∈ Finset.Ico b_min B_max, ((r15TileDepth ((2 : ℝ) ^ k) : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ k := fun k hk => by
      have hDb_ge : D₀ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hk).1
      have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hceil := Nat.ceil_lt_add_one (div_nonneg (by positivity : (0 : ℝ) ≤ 3 * (2 : ℝ) ^ k) (by linarith))
      have hdiv : 3 * (2 : ℝ) ^ k / Real.log 2 ≤ (300 / 69 : ℝ) * (2 : ℝ) ^ k := by
        rw [div_le_iff₀ (by linarith)]; nlinarith only [hlog2, hD0_12, hDb_ge]
      unfold r15TileDepth; linarith only [hceil, hdiv, hD0_12, hDb_ge]
    have hsum_K : ∑ idx ∈ I_act, (SL.ν (r15BandTileSlice SL β Sel J idx)).toReal * ((L_fam idx).K : ℝ) ≤
        ∑ k ∈ Finset.Ico b_min B_max, (5 * (2 : ℝ) ^ k) * (SL.ν (r15BandSlice SL Sel ((2 : ℝ) ^ k) J)).toReal := by
      dsimp only [I_act]
      rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun k hk => ?_
      have hspec_k := Classical.choose_spec (hband_fam k hk)
      have hterm_le : ∑ p ∈ F_side k, (SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)).toReal * ((L_fam ⟨k, p⟩).K : ℝ) ≤
          ∑ p ∈ F_band k, (SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)).toReal * (5 * (2 : ℝ) ^ k) := by
        have h1 : ∑ p ∈ F_side k, (SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)).toReal * ((L_fam ⟨k, p⟩).K : ℝ) =
            ∑ p ∈ F_side k, (SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)).toReal * ((r15TileDepth ((2 : ℝ) ^ k) : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun p hp => by
            have hL : L_fam ⟨k, p⟩ = (Classical.choose (hband_fam k hk)) p := by dsimp only [L_fam]; simp only [hk, ↓reduceDIte]
            rw [hL, (hspec_k.1 p (Finset.mem_filter.mp hp).1).2.1]
        rw [h1]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
          (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hK_le5 k hk) ENNReal.toReal_nonneg)
      rw [← Finset.sum_mul, hspec_k.2.1, mul_comm] at hterm_le
      exact hterm_le
    refine hsum_K.trans ?_
    have h5 : ∑ k ∈ Finset.Ico b_min B_max, (5 * (2 : ℝ) ^ k) * (SL.ν (r15BandSlice SL Sel ((2 : ℝ) ^ k) J)).toReal =
        5 * ∑ k ∈ Finset.Ico b_min B_max, (2 : ℝ) ^ k * (SL.ν (r15BandSlice SL Sel ((2 : ℝ) ^ k) J)).toReal := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left (sum_band_mass_mul_pow_le SL hD hSel_m
      (fun x hx => ⟨lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left D 100)) hx.1.2.1, hx.1.2.2.1⟩)
      hω_fin b_min B_max J) (by norm_num)
  · -- `W_def` sum bound over `k ∈ Ico b_min B_max`
    have hdef_nn : ∀ (k : ℕ) (hk : k ∈ Finset.Ico b_min B_max), ∀ p ∈ F_band k,
        0 ≤ (SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)).toReal *
          ((mutInfo (((Classical.choose (hband_fam k hk)) p).μE.map
              (fun e => (((Classical.choose (hband_fam k hk)) p).R_of e, ((Classical.choose (hband_fam k hk)) p).C_of e)))).toReal +
            (2 * (((Classical.choose (hband_fam k hk)) p).K : ℝ) * Real.log 2 -
              finEnt (((Classical.choose (hband_fam k hk)) p).μE.map
                (((Classical.choose (hband_fam k hk)) p).sqMap ((Classical.choose (hband_fam k hk)) p).K)))) := fun k hk p _ => by
      set Lp := (Classical.choose (hband_fam k hk)) p
      refine mul_nonneg ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg ?_)
      have _ : IsProbabilityMeasure (Lp.μE.map (Lp.sqMap Lp.K)) :=
        ⟨by rw [Measure.map_apply (Lp.measurable_sqMap _) MeasurableSet.univ]; exact measure_univ⟩
      have hle := finEnt_le_log_card (Lp.μE.map (Lp.sqMap Lp.K))
      have hc : Real.log (Fintype.card (Fin (2 ^ Lp.K) × Fin (2 ^ Lp.K)) : ℝ) = 2 * (Lp.K : ℝ) * Real.log 2 := by
        have h1 : (Fintype.card (Fin (2 ^ Lp.K) × Fin (2 ^ Lp.K)) : ℝ) = (2 : ℝ) ^ (2 * Lp.K) := by
          simp [Fintype.card_prod, ← pow_add, two_mul]
        rw [h1, Real.log_pow]; push_cast; ring
      rw [hc] at hle; linarith
    have hper_k : ∀ k ∈ Finset.Ico b_min B_max,
        ∑ p ∈ F_side k, (SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)).toReal *
          ((mutInfo ((L_fam ⟨k, p⟩).μE.map (fun e => ((L_fam ⟨k, p⟩).R_of e, (L_fam ⟨k, p⟩).C_of e)))).toReal +
            (2 * ((L_fam ⟨k, p⟩).K : ℝ) * Real.log 2 - finEnt ((L_fam ⟨k, p⟩).μE.map ((L_fam ⟨k, p⟩).sqMap (L_fam ⟨k, p⟩).K)))) ≤
        ((1 + (k : ℝ)) / (2 : ℝ) ^ k) * (160000 * C_tot + 64 * C_tot + 4) +
          ((2 : ℝ) ^ k * (SL.ν (r15BandSlice SL Sel ((2 : ℝ) ^ k) J)).toReal) *
            (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) / D₀ + 4 / Real.sqrt D₀) +
              6 * (1 / Real.sqrt D₀ + β)) + (2 / Real.sqrt D₀ + 20 / D₀)) := fun k hk => by
      have hspec_k := Classical.choose_spec (hband_fam k hk)
      have hsub_le : ∑ p ∈ F_side k, (SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)).toReal *
            ((mutInfo ((L_fam ⟨k, p⟩).μE.map (fun e => ((L_fam ⟨k, p⟩).R_of e, (L_fam ⟨k, p⟩).C_of e)))).toReal +
              (2 * ((L_fam ⟨k, p⟩).K : ℝ) * Real.log 2 - finEnt ((L_fam ⟨k, p⟩).μE.map ((L_fam ⟨k, p⟩).sqMap (L_fam ⟨k, p⟩).K)))) ≤
          8 * (2000 * ((8 * C_tot / (2 : ℝ) ^ k) * (1 + Real.log ((2 : ℝ) ^ k)) + C_tot / (Real.exp 1 * (2 : ℝ) ^ k)) +
            8 * C_tot / (Real.exp 1 * (2 : ℝ) ^ k)) + 4 / (Real.exp 1 * (2 : ℝ) ^ k) +
          (SL.ν (r15BandSlice SL Sel ((2 : ℝ) ^ k) J)).toReal *
            (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) + Real.log (2 + (2 : ℝ) ^ k)) + 6 * r15LD β ((2 : ℝ) ^ k)) +
              Real.log ((2 : ℝ) ^ k) + 1 + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) := by
        have hrew : ∑ p ∈ F_side k, (SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)).toReal *
              ((mutInfo ((L_fam ⟨k, p⟩).μE.map (fun e => ((L_fam ⟨k, p⟩).R_of e, (L_fam ⟨k, p⟩).C_of e)))).toReal +
                (2 * ((L_fam ⟨k, p⟩).K : ℝ) * Real.log 2 - finEnt ((L_fam ⟨k, p⟩).μE.map ((L_fam ⟨k, p⟩).sqMap (L_fam ⟨k, p⟩).K)))) =
            ∑ p ∈ F_side k, (SL.ν (r15BandTileSlice SL β Sel J ⟨k, p⟩)).toReal *
              ((mutInfo (((Classical.choose (hband_fam k hk)) p).μE.map
                  (fun e => (((Classical.choose (hband_fam k hk)) p).R_of e, ((Classical.choose (hband_fam k hk)) p).C_of e)))).toReal +
                (2 * (((Classical.choose (hband_fam k hk)) p).K : ℝ) * Real.log 2 -
                  finEnt (((Classical.choose (hband_fam k hk)) p).μE.map
                    (((Classical.choose (hband_fam k hk)) p).sqMap ((Classical.choose (hband_fam k hk)) p).K)))) :=
          Finset.sum_congr rfl fun p _ => by
            have hL : L_fam ⟨k, p⟩ = Classical.choose (hband_fam k hk) p := by
              dsimp only [L_fam]; split_ifs; rfl
            rw [hL]
        rw [hrew]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => hdef_nn k hk p hp).trans hspec_k.2.2
      exact hsub_le.trans (r15_band_def_arith_le hCT2 (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hD0_12
        (pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hk).1) ENNReal.toReal_nonneg)
    dsimp only [I_act]
    rw [Finset.sum_sigma]
    refine (Finset.sum_le_sum hper_k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have hC1_nn : 0 ≤ 160000 * C_tot + 64 * C_tot + 4 := by
      have : 0 < C_tot := lt_of_lt_of_le (by norm_num) (le_max_left _ _); positivity
    have hC2_nn : 0 ≤ 2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) / D₀ + 4 / Real.sqrt D₀) +
        6 * (1 / Real.sqrt D₀ + β)) + (2 / Real.sqrt D₀ + 20 / D₀) := by
      have : 0 ≤ Real.log (2 + C_T) := Real.log_nonneg (by linarith); positivity
    exact add_le_add
      (mul_le_mul_of_nonneg_right (sum_Ico_linear_div_two_pow_le b_min B_max) hC1_nn)
      (mul_le_mul_of_nonneg_right (sum_band_mass_mul_pow_le SL hD hSel_m
        (fun x hx => ⟨lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left D 100)) hx.1.2.1, hx.1.2.2.1⟩)
        hω_fin b_min B_max J) hC2_nn)

end

end SmallParameterStandardMap.TwoPeak.R18
