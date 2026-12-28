module

public import SmallParameterStandardMap.Splitting.R01.Step6c1b2_StripFourierLimits
public import SmallParameterStandardMap.Splitting.R01.Step6c2b2a_MelnikovSeries

@[expose] public section

/-!
# `R01` Stage 6c2b2b: The Sampled Melnikov Limit (`R01` Eq. `(11)`)

Exports `tendsto_exp_melnikovJ`: for `eps ∈ {1, -1}`, any `b ≥ b_mel`, and any
`C : CutoffVolterraData eps` with `C.R = R_r01 eps heps b`,
```
Tendsto (fun a => Real.exp ((Real.pi / (2 * a)) * ω) * melnikovJ eps heps a)
  (𝓝[>] 0) (𝓝 (-4 * Real.pi * ω ^ 3 * C.endpointD)).
```
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

private lemma tendsto_exp_neg_div_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a : ℝ => Real.exp (-c / a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hinv : Tendsto (fun a : ℝ => -c / a) (𝓝[>] (0 : ℝ)) atBot := by
    have h1 : Tendsto (fun a : ℝ => a⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun a : ℝ => (-c) * a⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) h1
    exact h2.congr fun a => by ring
  exact Real.tendsto_exp_atBot.comp hinv

private lemma summable_nat_add_two_mul_half_pow :
    Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := by
  have hle : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ≤ 4 * (3 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ k ih =>
      push_cast at ih ⊢; rw [pow_succ]; linarith
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left 4)
  calc ((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n
      ≤ (4 * (3 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right (hle n) (by positivity)
    _ = 4 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = 4 * (3 / 4 : ℝ) ^ n := by norm_num

theorem tendsto_exp_melnikovJ {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ b_mel : ℝ, 1026 ≤ b_mel ∧ ∀ {b : ℝ}, b_mel ≤ b →
      ∀ (C : CutoffVolterraData eps), (∀ l ξ, C.R l ξ = R_r01 eps heps b l ξ) →
        Tendsto (fun a : ℝ => Real.exp ((Real.pi / (2 * a)) * ω) * melnikovJ eps heps a)
          (𝓝[>] (0 : ℝ)) (𝓝 (-4 * Real.pi * ω ^ 3 * C.endpointD)) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_lim, hblim_1026, hlim_all⟩ := strip_fourier_a_to_zero_limits heps
  obtain ⟨b_ser, hbser_1026, hser_all⟩ := melnikovJ_mode_split heps
  obtain ⟨b_inv, hbinv_1026, hinv_all⟩ := sampled_real_inv_and_identities heps
  obtain ⟨b_F, C_8, hbF_1026, hC8_1, hF_all⟩ := strip_fourier_identities_and_bounds heps
  let b_mel : ℝ := max (max b_lim b_ser) (max b_inv b_F)
  have hbmel_1026 : 1026 ≤ b_mel := le_trans hblim_1026 ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨b_mel, hbmel_1026, fun {b} hb C hCR => ?_⟩
  have hb_lim : b_lim ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hb_ser : b_ser ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hb_inv : b_inv ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb_F : b_F ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hb_ge1026 : 1026 ≤ b := le_trans hbmel_1026 hb
  have hω_pos : 0 < ω := by unfold ω; positivity
  let l_end : ZMod 3 := if eps = 1 then -1 else 1
  have hl_end : l_end = -epsMod3 eps := by
    rcases heps with rfl | rfl
    · simp [l_end, epsMod3]
    · simp [l_end, epsMod3, show (-1 : ℝ) ≠ 1 by norm_num]
  let hY' : ℝ → ZMod 3 → ℝ → ℂ := fun a l ξ => r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ
  let hE : ℝ → ZMod 3 → ℝ → ℂ := fun a l ξ => r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ
  have ha_small : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a ∧ a * (b + 3) ≤ 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * (b + 3)))] with a ⟨ha0, ha_ub⟩
    have h1 := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (b + 3))).mp ha_ub.le
    exact ⟨ha0, by linarith⟩
  -- 1. Main term limit: `(4π) * e^{η ω} * melnikovTerm a 1 → -4π ω³ C.endpointD`
  have hmain_lim : Tendsto (fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ω) : ℝ) : ℂ) *
        ((4 * Real.pi : ℂ) * melnikovTerm eps heps a 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (((-4 * Real.pi * ω ^ 3 * C.endpointD : ℝ) : ℂ))) := by
    have hmode_lim : ∀ j : ZMod 3,
        Tendsto (fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ω) : ℝ) : ℂ) *
            ∫ ξ : ℝ, hY' a j ξ * hE a (l_end - j) (ω - ξ))
          (𝓝[>] (0 : ℝ))
          (𝓝 (Complex.I * (((∫ ξ in Ioo 0 ω, cutoffKernelH eps C.R j ξ * (1 - chi_r01 (ω - ξ)) * C.R (l_end - j) (ω - ξ) : ℝ) : ℂ)))) := by
      intro j
      let M_dom : ℝ := C_8 ^ 2 * Real.exp (b * (2 * T'_r01 + ω))
      have hint_lim : Tendsto (fun a : ℝ => ∫ ξ in Ioo (-T'_r01) T'_r01,
            ((Real.exp ((Real.pi / (2 * a)) * ω) : ℝ) : ℂ) * (hY' a j ξ * hE a (l_end - j) (ω - ξ)))
          (𝓝[>] (0 : ℝ))
          (𝓝 (∫ ξ in Ioo (-T'_r01) T'_r01,
            if 0 < ξ then Complex.I * (((cutoffKernelH eps C.R j ξ * (1 - chi_r01 (ω - ξ)) * C.R (l_end - j) (ω - ξ) : ℝ) : ℂ)) else 0)) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => M_dom) ?_ ?_
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
        · filter_upwards [ha_small] with a ⟨ha0, hab3⟩
          have hinv := hinv_all ha0 (by nlinarith : a * (b_inv + 3) ≤ 1 / 2)
          exact (continuous_const.mul ((hinv.2.1 j).1.mul ((hinv.2.1 (l_end - j)).2.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
        · filter_upwards [ha_small] with a ⟨ha0, hab3⟩
          have hab : a * b ≤ 1 / 2 := by nlinarith
          have hF := hF_all ha0 hb_F hab
          refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ξ hξ => ?_)
          have hωm_pos : 0 < ω - ξ := by linarith [hξ.2, T'_r01_lt_omega]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          calc Real.exp ((Real.pi / (2 * a)) * ω) * (‖hY' a j ξ‖ * ‖hE a (l_end - j) (ω - ξ)‖)
              ≤ Real.exp ((Real.pi / (2 * a)) * ω) *
                  ((C_8 * Real.exp (b * T'_r01) * Real.exp (-(Real.pi / (2 * a)) * |ξ|)) *
                    (C_8 * Real.exp (-(Real.pi / (2 * a) - b) * |ω - ξ|))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (hF j ξ).2.2.2.2.2.2.2.2.2.1 (hF (l_end - j) (ω - ξ)).2.2.2.2.2.2.2.2.2.2.2.1
                  (norm_nonneg _) (by positivity)) (Real.exp_pos _).le
            _ = C_8 ^ 2 * Real.exp (b * T'_r01 + b * (ω - ξ) - (Real.pi / (2 * a)) * (|ξ| - ξ)) := by
                rw [abs_of_pos hωm_pos,
                  show Real.exp (Real.pi / (2 * a) * ω) * (C_8 * Real.exp (b * T'_r01) * Real.exp (-(Real.pi / (2 * a)) * |ξ|) *
                      (C_8 * Real.exp (-(Real.pi / (2 * a) - b) * (ω - ξ)))) =
                    C_8 ^ 2 * (Real.exp (Real.pi / (2 * a) * ω) * (Real.exp (b * T'_r01) *
                      (Real.exp (-(Real.pi / (2 * a)) * |ξ|) * Real.exp (-(Real.pi / (2 * a) - b) * (ω - ξ))))) by ring,
                  ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
            _ ≤ M_dom := by
                dsimp [M_dom]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
                have hη0 : 0 ≤ Real.pi / (2 * a) := by positivity
                have hge0 : 0 ≤ |ξ| - ξ := sub_nonneg.mpr (le_abs_self ξ)
                nlinarith [hξ.1, hb_ge1026, mul_nonneg hη0 hge0]
        · have hne0 : ∀ᵐ ξ ∂(volume.restrict (Ioo (-T'_r01) T'_r01)), ξ ∈ Ioo (-T'_r01) T'_r01 ∧ ξ ≠ 0 :=
            (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae (by rw [ae_iff]; simp))
          filter_upwards [hne0] with ξ ⟨hξ, hξne⟩
          rcases lt_or_gt_of_ne hξne with hneg | hpos
          · have hnot : ¬ (0 < ξ) := not_lt.mpr hneg.le
            simp only [hnot, ↓reduceIte]
            refine squeeze_zero_norm' ?_
              (by simpa [mul_zero] using (tendsto_exp_neg_div_zero (by nlinarith [Real.pi_pos, hneg] : 0 < Real.pi * (-ξ))).const_mul M_dom)
            filter_upwards [ha_small] with a ⟨ha0, hab3⟩
            have hab : a * b ≤ 1 / 2 := by nlinarith
            have hF := hF_all ha0 hb_F hab
            have hωm_pos : 0 < ω - ξ := by linarith [hξ.2, T'_r01_lt_omega]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            calc Real.exp ((Real.pi / (2 * a)) * ω) * (‖hY' a j ξ‖ * ‖hE a (l_end - j) (ω - ξ)‖)
                ≤ Real.exp ((Real.pi / (2 * a)) * ω) *
                    ((C_8 * Real.exp (b * T'_r01) * Real.exp (-(Real.pi / (2 * a)) * |ξ|)) *
                      (C_8 * Real.exp (-(Real.pi / (2 * a) - b) * |ω - ξ|))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul (hF j ξ).2.2.2.2.2.2.2.2.2.1 (hF (l_end - j) (ω - ξ)).2.2.2.2.2.2.2.2.2.2.2.1
                    (norm_nonneg _) (by positivity)) (Real.exp_pos _).le
              _ = C_8 ^ 2 * Real.exp (b * T'_r01 + b * (ω - ξ)) * Real.exp (-(Real.pi * (-ξ)) / a) := by
                  rw [abs_of_neg hneg, abs_of_pos hωm_pos,
                    show Real.exp (Real.pi / (2 * a) * ω) * (C_8 * Real.exp (b * T'_r01) * Real.exp (-(Real.pi / (2 * a)) * -ξ) *
                        (C_8 * Real.exp (-(Real.pi / (2 * a) - b) * (ω - ξ)))) =
                      C_8 ^ 2 * (Real.exp (Real.pi / (2 * a) * ω) * (Real.exp (b * T'_r01) *
                        (Real.exp (-(Real.pi / (2 * a)) * -ξ) * Real.exp (-(Real.pi / (2 * a) - b) * (ω - ξ))))) by ring,
                    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, mul_assoc (C_8 ^ 2), ← Real.exp_add]; congr 2; ring
              _ ≤ M_dom * Real.exp (-(Real.pi * (-ξ)) / a) := by
                  dsimp [M_dom]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr (by nlinarith [hξ.1, hb_ge1026])) (sq_nonneg _)) (Real.exp_pos _).le
              _ = M_dom * Real.exp (Real.pi * ξ / a) := by congr 2; ring
          · simp only [hpos, ↓reduceIte]
            have hωm_pos : 0 < ω - ξ := by linarith [hξ.2, T'_r01_lt_omega]
            have hmul := (hlim_all hb_lim j ξ hpos).2.2.mul (hlim_all hb_lim (l_end - j) (ω - ξ) hωm_pos).2.1
            have hlim_eq : ((cutoffKernelH eps (R_r01 eps heps b) j ξ : ℝ) : ℂ) *
                (Complex.I * (((1 - chi_r01 (ω - ξ)) * R_r01 eps heps b (l_end - j) (ω - ξ) : ℝ) : ℂ)) =
                Complex.I * (((cutoffKernelH eps C.R j ξ * (1 - chi_r01 (ω - ξ)) * C.R (l_end - j) (ω - ξ) : ℝ) : ℂ)) := by
              have hRfun : R_r01 eps heps b = C.R := funext fun l => funext fun s => (hCR l s).symm
              rw [hRfun]; push_cast; ring
            rw [hlim_eq] at hmul
            refine hmul.congr fun a => ?_
            have hexp : ((Real.exp (Real.pi / (2 * a) * ξ) : ℝ) : ℂ) * ((Real.exp (Real.pi / (2 * a) * (ω - ξ)) : ℝ) : ℂ) =
                ((Real.exp (Real.pi / (2 * a) * ω) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
            calc ((Real.exp (Real.pi / (2 * a) * ξ) : ℝ) : ℂ) * hY' a j ξ *
                  (((Real.exp (Real.pi / (2 * a) * (ω - ξ)) : ℝ) : ℂ) * hE a (l_end - j) (ω - ξ))
                = (((Real.exp (Real.pi / (2 * a) * ξ) : ℝ) : ℂ) * ((Real.exp (Real.pi / (2 * a) * (ω - ξ)) : ℝ) : ℂ)) *
                    (hY' a j ξ * hE a (l_end - j) (ω - ξ)) := by ring
              _ = _ := by rw [hexp]
      have hlim_int_eq : (∫ ξ in Ioo (-T'_r01) T'_r01,
            if 0 < ξ then Complex.I * (((cutoffKernelH eps C.R j ξ * (1 - chi_r01 (ω - ξ)) * C.R (l_end - j) (ω - ξ) : ℝ) : ℂ)) else 0) =
          Complex.I * (((∫ ξ in Ioo 0 ω, cutoffKernelH eps C.R j ξ * (1 - chi_r01 (ω - ξ)) * C.R (l_end - j) (ω - ξ) : ℝ) : ℂ)) := by
        let g : ℝ → ℝ := fun ξ => cutoffKernelH eps C.R j ξ * (1 - chi_r01 (ω - ξ)) * C.R (l_end - j) (ω - ξ)
        have h1 : (∫ ξ in Ioo (-T'_r01) T'_r01, if 0 < ξ then Complex.I * ((g ξ : ℝ) : ℂ) else 0) =
            ∫ ξ in Ioo 0 T'_r01, Complex.I * ((g ξ : ℝ) : ℂ) := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          by_cases h1 : ξ ∈ Ioo 0 T'_r01
          · have h2 : ξ ∈ Ioo (-T'_r01) T'_r01 := ⟨by linarith [h1.1, T'_r01_pos], h1.2⟩
            simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, h1.1]
          · rw [Set.indicator_of_notMem h1]
            by_cases h2 : ξ ∈ Ioo (-T'_r01) T'_r01
            · rw [Set.indicator_of_mem h2]; have hnot : ¬ (0 < ξ) := fun hp => h1 ⟨hp, h2.2⟩; simp [hnot]
            · rw [Set.indicator_of_notMem h2]
        have h2 : (∫ ξ in Ioo 0 T'_r01, g ξ) = ∫ ξ in Ioo 0 ω, g ξ := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          by_cases h1 : ξ ∈ Ioo 0 T'_r01
          · have h2 : ξ ∈ Ioo 0 ω := ⟨h1.1, h1.2.trans T'_r01_lt_omega⟩
            simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          · rw [Set.indicator_of_notMem h1]
            by_cases h2 : ξ ∈ Ioo 0 ω
            · rw [Set.indicator_of_mem h2]
              have hgt : T'_r01 ≤ ξ := not_lt.mp fun hlt => h1 ⟨h2.1, hlt⟩
              by_cases heq : ξ = T'_r01
              · subst heq
                have hc0 : chi_r01 T'_r01 = 0 := chi_r01_eq_zero_of_le_abs (by rw [abs_of_pos T'_r01_pos])
                dsimp [g]; unfold cutoffKernelH; simp [hc0]
              · have hgt' : ¬ (ξ ≤ T'_r01) := not_le.mpr (lt_of_le_of_ne hgt (Ne.symm heq))
                dsimp [g]; unfold cutoffKernelH; simp [hgt']
            · rw [Set.indicator_of_notMem h2]
        rw [h1, integral_const_mul, ← h2]
        exact congrArg (Complex.I * ·) (integral_ofReal (f := g))
      rw [hlim_int_eq] at hint_lim
      refine hint_lim.congr' ?_
      filter_upwards [ha_small] with a ⟨ha0, hab3⟩
      have hab : a * b ≤ 1 / 2 := by nlinarith
      have hF := hF_all ha0 hb_F hab
      have hsupp : ∀ ξ : ℝ, ξ ∉ Ioo (-T'_r01) T'_r01 → hY' a j ξ * hE a (l_end - j) (ω - ξ) = 0 := fun ξ hξ => by
        have hge : T'_r01 ≤ |ξ| := by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hξ
          rcases hξ with h1 | h2
          · rw [abs_of_nonpos (by linarith [T'_r01_pos])]; linarith
          · rw [abs_of_nonneg (by linarith [T'_r01_pos])]; linarith
        dsimp only [hY']; rw [(hF j ξ).2.2.2.2.2.2.1 hge, zero_mul]
      rw [integral_const_mul, MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have hsum_lim := tendsto_finsetSum (Finset.univ : Finset (ZMod 3)) fun j _ => hmode_lim j
    have hmul_lim := hsum_lim.const_mul ((4 * Real.pi : ℂ) * (Complex.I * (ω : ℂ)))
    have hlim_val : (4 * Real.pi : ℂ) * (Complex.I * (ω : ℂ)) *
        ∑ j : ZMod 3, Complex.I * (((∫ ξ in Ioo 0 ω, cutoffKernelH eps C.R j ξ * (1 - chi_r01 (ω - ξ)) * C.R (l_end - j) (ω - ξ) : ℝ) : ℂ)) =
        (((-4 * Real.pi * ω ^ 3 * C.endpointD : ℝ) : ℂ)) := by
      have hend : (∑ j : ZMod 3, ∫ ξ in Ioo 0 ω, cutoffKernelH eps C.R j ξ * (1 - chi_r01 (ω - ξ)) * C.R (l_end - j) (ω - ξ)) =
          ω ^ 2 * C.endpointD := by
        unfold CutoffVolterraData.endpointD; dsimp [l_end]; field_simp [hω_pos.ne']
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, hend]
      calc (4 * Real.pi : ℂ) * (Complex.I * (ω : ℂ)) * (Complex.I * ((ω ^ 2 * C.endpointD : ℝ) : ℂ))
          = Complex.I ^ 2 * (4 * Real.pi : ℂ) * (ω : ℂ) * ((ω ^ 2 * C.endpointD : ℝ) : ℂ) := by ring
        _ = ((-4 * Real.pi * ω ^ 3 * C.endpointD : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    rw [hlim_val] at hmul_lim
    refine hmul_lim.congr fun a => ?_
    unfold melnikovTerm; rw [← Finset.mul_sum]
    simp only [Int.cast_one, one_mul, mul_one, ← hl_end]
    dsimp only [hY', hE]; ring
  -- 2. Tail `|m| ≥ 2` vanishes after multiplying by `e^{η ω}`
  have htail_lim : Tendsto (fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ω) : ℝ) : ℂ) *
        ((2 * Real.pi : ℂ) * ∑' n : ℕ,
          (melnikovTerm eps heps a ((n + 2 : ℕ) : ℤ) + melnikovTerm eps heps a (-(((n + 2 : ℕ) : ℤ))))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let C_t : ℝ := 24 * Real.pi * T'_r01 * ω * C_8 ^ 2 * Real.exp (2 * b * T'_r01 + b * ω)
    have hS_sum : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) :=
      summable_nat_add_two_mul_half_pow
    let S0 : ℝ := ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n
    have hlim0 : Tendsto (fun a : ℝ => (C_t * S0 * Real.exp (b * ω)) * Real.exp (-(Real.pi * ω / 2) / a))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_exp_neg_div_zero (by positivity : 0 < Real.pi * ω / 2)).const_mul (C_t * S0 * Real.exp (b * ω))
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [ha_small] with a ⟨ha0, hab3⟩
    have hser := hser_all ha0 hb_ser hab3
    have hpos2 := hser.2.1; have hneg2 := hser.2.2
    let η : ℝ := Real.pi / (2 * a)
    have hab : a * b ≤ 1 / 2 := by nlinarith
    have hη_ge : b + 3 ≤ η := by
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      dsimp [η]; rw [le_div_iff₀ (by positivity : 0 < 2 * a)]; nlinarith
    have hF := hF_all ha0 hb_F hab
    have hinv := hinv_all ha0 (by nlinarith : a * (b_inv + 3) ≤ 1 / 2)
    have hq_le_half : Real.exp (-(η - b) * ω) ≤ 1 / 2 := by
      have hge1 : 1 ≤ (η - b) * ω := by
        have hω1 : 2 < ω := by unfold ω; linarith [Real.pi_gt_three]
        nlinarith
      calc Real.exp (-(η - b) * ω) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hI_tail_bd : ∀ (m : ℤ),
        Real.exp (η * ω) * ‖melnikovTerm eps heps a m‖ ≤
          (6 * T'_r01 * ω * C_8 ^ 2 * Real.exp (2 * b * T'_r01 + b * ω)) * |(m : ℝ)| *
            Real.exp (-(η - b) * ω * (|(m : ℝ)| - 1)) := fun m => by
      unfold melnikovTerm
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
        Real.norm_of_nonneg hω_pos.le]
      have hsum_le : ‖∑ j : ZMod 3, ∫ ξ : ℝ, hY' a j ξ * hE a (-(epsMod3 eps * (m : ZMod 3)) - j) ((m : ℝ) * ω - ξ)‖ ≤
          3 * ((2 * T'_r01 * (C_8 * Real.exp (b * T'_r01)) * C_8 * Real.exp (b * T'_r01)) *
            Real.exp (-(η - b) * |(m : ℝ) * ω|)) := by
        calc ‖∑ j : ZMod 3, _‖ ≤ ∑ j : ZMod 3, ‖_‖ := norm_sum_le _ _
          _ ≤ ∑ _j : ZMod 3, ((2 * T'_r01 * (C_8 * Real.exp (b * T'_r01)) * C_8 * Real.exp (b * T'_r01)) *
                Real.exp (-(η - b) * |(m : ℝ) * ω|)) := Finset.sum_le_sum fun j _ =>
              melnikov_pair_bound (m_real := (m : ℝ) * ω) (by positivity) (by linarith) (by linarith) (by linarith)
                (hinv.2.1 j).1 (hinv.2.1 (-(epsMod3 eps * (m : ZMod 3)) - j)).2
                (fun ξ h => (hF j ξ).2.2.2.2.2.2.1 h)
                (fun ξ => (hF j ξ).2.2.2.2.2.2.2.2.2.1)
                (fun ν => (hF (-(epsMod3 eps * (m : ZMod 3)) - j) ν).2.2.2.2.2.2.2.2.2.2.2.1)
          _ = _ := by simp
      have hexp_shift : Real.exp (η * ω) * Real.exp (-(η - b) * |(m : ℝ) * ω|) =
          Real.exp (b * ω) * Real.exp (-(η - b) * ω * (|(m : ℝ)| - 1)) := by
        rw [abs_mul, abs_of_pos hω_pos, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (b * T'_r01) * Real.exp (b * T'_r01) * Real.exp (b * ω) = Real.exp (2 * b * T'_r01 + b * ω) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (η * ω) * (|(m : ℝ)| * ω * ‖∑ j : ZMod 3, _‖)
          ≤ Real.exp (η * ω) * (|(m : ℝ)| * ω * (3 * ((2 * T'_r01 * (C_8 * Real.exp (b * T'_r01)) * C_8 * Real.exp (b * T'_r01)) *
              Real.exp (-(η - b) * |(m : ℝ) * ω|)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (Real.exp_pos _).le
        _ = 6 * T'_r01 * ω * C_8 ^ 2 * (Real.exp (b * T'_r01) * Real.exp (b * T'_r01)) * |(m : ℝ)| *
              (Real.exp (η * ω) * Real.exp (-(η - b) * |(m : ℝ) * ω|)) := by ring
        _ = 6 * T'_r01 * ω * C_8 ^ 2 * (Real.exp (b * T'_r01) * Real.exp (b * T'_r01) * Real.exp (b * ω)) *
              |(m : ℝ)| * Real.exp (-(η - b) * ω * (|(m : ℝ)| - 1)) := by rw [hexp_shift]; ring
        _ = _ := by rw [hexp2]
    have hnat_bd : ∀ n : ℕ, Real.exp (η * ω) * ‖melnikovTerm eps heps a ((n + 2 : ℕ) : ℤ) +
          melnikovTerm eps heps a (-(((n + 2 : ℕ) : ℤ)))‖ ≤
        (12 * T'_r01 * ω * C_8 ^ 2 * Real.exp (2 * b * T'_r01 + b * ω)) * Real.exp (-(η - b) * ω) *
          (((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := fun n => by
      have h1 := hI_tail_bd ((n + 2 : ℕ) : ℤ)
      have h2 := hI_tail_bd (-(((n + 2 : ℕ) : ℤ)))
      have habs1 : |(((n + 2 : ℕ) : ℤ) : ℝ)| = ((n + 2 : ℕ) : ℝ) := by push_cast; rw [abs_of_nonneg (by positivity)]
      have habs2 : |((-(((n + 2 : ℕ) : ℤ)) : ℤ) : ℝ)| = ((n + 2 : ℕ) : ℝ) := by push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
      rw [habs1] at h1; rw [habs2] at h2
      have hpow : Real.exp (-(η - b) * ω * (((n + 2 : ℕ) : ℝ) - 1)) ≤ Real.exp (-(η - b) * ω) * (1 / 2 : ℝ) ^ n := by
        have hsplit : Real.exp (-(η - b) * ω * (((n + 2 : ℕ) : ℝ) - 1)) =
            Real.exp (-(η - b) * ω) * (Real.exp (-(η - b) * ω)) ^ n := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hq_le_half n) (Real.exp_pos _).le
      have hT'_pos := T'_r01_pos
      calc Real.exp (η * ω) * ‖melnikovTerm eps heps a ((n + 2 : ℕ) : ℤ) + melnikovTerm eps heps a (-(((n + 2 : ℕ) : ℤ)))‖
          ≤ Real.exp (η * ω) * ‖melnikovTerm eps heps a ((n + 2 : ℕ) : ℤ)‖ +
              Real.exp (η * ω) * ‖melnikovTerm eps heps a (-(((n + 2 : ℕ) : ℤ)))‖ := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
        _ ≤ (12 * T'_r01 * ω * C_8 ^ 2 * Real.exp (2 * b * T'_r01 + b * ω)) * ((n + 2 : ℕ) : ℝ) *
              Real.exp (-(η - b) * ω * (((n + 2 : ℕ) : ℝ) - 1)) := by linarith
        _ ≤ (12 * T'_r01 * ω * C_8 ^ 2 * Real.exp (2 * b * T'_r01 + b * ω)) * ((n + 2 : ℕ) : ℝ) *
              (Real.exp (-(η - b) * ω) * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by ring
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hts_norm : Real.exp (η * ω) * ‖∑' n : ℕ, (melnikovTerm eps heps a ((n + 2 : ℕ) : ℤ) +
          melnikovTerm eps heps a (-(((n + 2 : ℕ) : ℤ))))‖ ≤
        (12 * T'_r01 * ω * C_8 ^ 2 * Real.exp (2 * b * T'_r01 + b * ω)) * Real.exp (-(η - b) * ω) * S0 := by
      have hsn := (hpos2.add hneg2).norm
      calc Real.exp (η * ω) * ‖∑' n : ℕ, _‖
          ≤ Real.exp (η * ω) * ∑' n : ℕ, ‖_‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsn) (Real.exp_pos _).le
        _ = ∑' n : ℕ, Real.exp (η * ω) * ‖_‖ := tsum_mul_left.symm
        _ ≤ ∑' n : ℕ, ((12 * T'_r01 * ω * C_8 ^ 2 * Real.exp (2 * b * T'_r01 + b * ω)) * Real.exp (-(η - b) * ω)) *
              (((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) :=
            Summable.tsum_le_tsum hnat_bd (hsn.mul_left _) (hS_sum.mul_left _)
        _ = _ := by rw [tsum_mul_left]
    have hexp_eq : Real.exp (-(η - b) * ω) = Real.exp (b * ω) * Real.exp (-(Real.pi * ω / 2) / a) := by
      rw [← Real.exp_add]; congr 1; dsimp [η]; ring
    calc Real.exp (η * ω) * (2 * Real.pi * ‖∑' n : ℕ, _‖)
        = 2 * Real.pi * (Real.exp (η * ω) * ‖∑' n : ℕ, _‖) := by ring
      _ ≤ 2 * Real.pi * ((12 * T'_r01 * ω * C_8 ^ 2 * Real.exp (2 * b * T'_r01 + b * ω)) * Real.exp (-(η - b) * ω) * S0) :=
          mul_le_mul_of_nonneg_left hts_norm Real.two_pi_pos.le
      _ = (C_t * S0 * Real.exp (b * ω)) * Real.exp (-(Real.pi * ω / 2) / a) := by
          dsimp [C_t]; rw [hexp_eq]; ring
  -- 3. Combine main term + tail and take `.re`
  have hfull_c : Tendsto (fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ω) * melnikovJ eps heps a : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (((-4 * Real.pi * ω ^ 3 * C.endpointD : ℝ) : ℂ))) := by
    have hsum := hmain_lim.add htail_lim
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [ha_small] with a ⟨ha0, hab3⟩
    rw [Complex.ofReal_mul, (hser_all ha0 hb_ser hab3).1, mul_add]
  have hre : Tendsto (Complex.re ∘ fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ω) * melnikovJ eps heps a : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-4 * Real.pi * ω ^ 3 * C.endpointD)) := by
    simpa only [Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hfull_c
  exact hre.congr fun a => Complex.ofReal_re _

end R01
end Splitting
end SmallParameterStandardMap
