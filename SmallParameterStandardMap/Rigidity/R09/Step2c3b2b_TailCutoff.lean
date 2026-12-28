module

public import SmallParameterStandardMap.Rigidity.R09.Step2c3b2a_TailGronwall

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2c3b2b): Uniform Forward-Tail Stable Cutoff Decay

Proves `tail_stable_cutoff`: for any regular reference orbit `z` and any
`η ∈ (0, min (χ_z / 8) (β_sh / 8)]`, there exists a constant `C_s > 0` (independent of
the shadowing regular orbit `w`) such that
```
  norm2 (matApp (cocycleStep A d w 0 k) (unitS A d w)) ≤ C_s * Real.exp (-(χ_z - 2 * η) * k)
```
for all `k : ℕ`, whenever `w` forward-shadows `z` at rate `C_sh * exp (-β_sh * k)`.

The proof uses a cutoff weight `W_N(k) = exp ((χ_z - 2 * η) * min k N)` and avoids all
infinite-series (`tsum`/`Summable`) machinery by taking a finite global maximizer `k_s ≥ k₀`
of `k ↦ W_N(k) * norm2 (s_k k)` and sending the truncation horizon `L → ∞` at that single `k_s`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10

theorem tail_stable_cutoff {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d)
    {C_sh β_sh : ℝ} (hCsh : 0 < C_sh) (hβsh : 0 < β_sh)
    {η : ℝ} (hη : 0 < η)
    (hη_le : η ≤ min ((Classical.choose (unitU_unitS_spec hz).2.2.2) / 8) (β_sh / 8)) :
    ∃ C_s : ℝ, 0 < C_s ∧
      ∀ {w : Fin d.period × RadianTorus}, w ∈ scheduleRegSet A d → w.1 = z.1 →
        (∀ k : ℕ, dist ((scheduleMap A d)^[k] w).2 ((scheduleMap A d)^[k] z).2 ≤
          C_sh * Real.exp (-β_sh * (k : ℝ))) →
        ∀ k : ℕ, norm2 (matApp (cocycleStep A d w 0 k) (unitS A d w)) ≤
          C_s * Real.exp (-(Classical.choose (unitU_unitS_spec hz).2.2.2 - 2 * η) * (k : ℝ)) := by
  set e₀ := unitU A d z
  set y₀ := unitS A d z
  have hz_spec := unitU_unitS_spec hz
  have hdet0_ne : det2 e₀ y₀ ≠ 0 := hz_spec.2.2.1
  have hdet0_pos : 0 < |det2 e₀ y₀| := abs_pos.mpr hdet0_ne
  set D₀ : ℝ := |det2 e₀ y₀|⁻¹
  have hD₀_pos : 0 < D₀ := inv_pos.mpr hdet0_pos
  set e_k : ℕ → ℝ × ℝ := fun k => matApp (cocycleStep A d z 0 k) e₀
  set y_k : ℕ → ℝ × ℝ := fun k => matApp (cocycleStep A d z 0 k) y₀
  have hdet_ek_yk : ∀ k : ℕ, det2 (e_k k) (y_k k) = det2 e₀ y₀ := fun k => by
    dsimp only [e_k, y_k]; rw [det2_matApp_eq, cocycleStep_det_one, one_mul]
  set C_M : ℝ := |A| * scheduleMaxK d * C_sh + 1
  have hCM_pos : 0 < C_M := by have := one_le_scheduleMaxK d; positivity
  set χ_z := Classical.choose hz_spec.2.2.2
  have hχz_pos : 0 < χ_z := (Classical.choose_spec hz_spec.2.2.2).1
  have hη_χ : η ≤ χ_z / 8 := hη_le.trans (min_le_left _ _)
  have hη_β : η ≤ β_sh / 8 := hη_le.trans (min_le_right _ _)
  obtain ⟨_, K_η, hKη_ge1, hKη⟩ := regular_unit_growth_bounds hz hη
  have hKη_pos : 0 < K_η := by linarith only [hKη_ge1]
  set C_ker : ℝ := D₀ * C_M * K_η ^ 2 * (1 + Real.exp (χ_z + η))
  have hCker_pos : 0 < C_ker := by positivity
  have hβ_rem : 0 < β_sh - 2 * η := by linarith only [hβsh, hη_β]
  have hden_pos : 0 < 1 - Real.exp (-(β_sh - 2 * η)) := by
    have : Real.exp (-(β_sh - 2 * η)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ_rem)
    linarith
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (Real.log (2 * C_ker / (1 - Real.exp (-(β_sh - 2 * η))) + 1) / (β_sh - 2 * η))
  have hk₀_small : C_ker * Real.exp (-(β_sh - 2 * η) * (k₀ : ℝ)) / (1 - Real.exp (-(β_sh - 2 * η))) ≤ 1 / 2 := by
    have h1 : Real.log (2 * C_ker / (1 - Real.exp (-(β_sh - 2 * η))) + 1) < (β_sh - 2 * η) * (k₀ : ℝ) := by
      have := (div_lt_iff₀ hβ_rem).mp hk₀; linarith only [this]
    have h2 : 2 * C_ker / (1 - Real.exp (-(β_sh - 2 * η))) < Real.exp ((β_sh - 2 * η) * (k₀ : ℝ)) := by
      have hpos : 0 < 2 * C_ker / (1 - Real.exp (-(β_sh - 2 * η))) + 1 := by positivity
      have hexp := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log hpos] at hexp; linarith only [hexp]
    have h3 : Real.exp (-(β_sh - 2 * η) * (k₀ : ℝ)) = (Real.exp ((β_sh - 2 * η) * (k₀ : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h3, div_le_iff₀ hden_pos, mul_comm C_ker, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
    have h4 := (div_lt_iff₀ hden_pos).mp h2
    nlinarith only [h4, hden_pos]
  set L₁ : ℝ := 4 + |A| * scheduleMaxK d
  have hL1_ge1 : 1 ≤ L₁ := by have := one_le_scheduleMaxK d; dsimp only [L₁]; nlinarith [abs_nonneg A]
  set C_k0 : ℝ := 2 * D₀ * K_η ^ 2 * Real.exp ((χ_z + η) * (k₀ : ℝ)) * (2 * L₁ ^ k₀)
  set C_s : ℝ := max C_k0 (2 * L₁ ^ k₀ * Real.exp ((χ_z - 2 * η) * (k₀ : ℝ))) + 1
  have hCs_pos : 0 < C_s := by
    have hnn : 0 ≤ max C_k0 (2 * L₁ ^ k₀ * Real.exp ((χ_z - 2 * η) * (k₀ : ℝ))) :=
      le_max_of_le_right (by positivity)
    dsimp only [C_s]; linarith
  refine ⟨C_s, hCs_pos, fun {w} hw hsh hshad => ?_⟩
  set s_k : ℕ → ℝ × ℝ := fun k => matApp (cocycleStep A d w 0 k) (unitS A d w)
  have hsk_le_pow : ∀ k : ℕ, norm2 (s_k k) ≤ 2 * L₁ ^ k := fun k => by
    have hmat : ∀ m : ℕ, matNorm2 (cocycleStep A d w 0 m) ≤ 2 * L₁ ^ m := fun m => by
      induction m with
      | zero => simp [cocycleStep_self, matNorm2_one]
      | succ m ih =>
        rw [Nat.cast_add, Nat.cast_one, cocycleStep_add_one_right]
        calc matNorm2 _ ≤ matNorm2 (scheduleDerivMat A d _) * matNorm2 _ := matNorm2_mul_le _ _
          _ ≤ L₁ * (2 * L₁ ^ m) := mul_le_mul (matNorm2_scheduleDerivMat_le A d _) ih (matNorm2_nonneg _) (by positivity)
          _ = 2 * L₁ ^ (m + 1) := by ring
    have hs1 : norm2 (unitS A d w) = 1 := (unitU_unitS_spec hw).2.1
    calc norm2 (s_k k) ≤ matNorm2 (cocycleStep A d w 0 k) * norm2 (unitS A d w) := norm2_matApp_le _ _
      _ ≤ (2 * L₁ ^ k) * 1 := mul_le_mul (hmat k) hs1.le (norm2_nonneg' _) (by positivity)
      _ = 2 * L₁ ^ k := mul_one _
  have hs_tend0 : Tendsto (fun k : ℕ => norm2 (s_k k)) atTop (𝓝 0) := by
    obtain ⟨_, _, _, χ_w, hreg_w⟩ := unitU_unitS_spec hw
    have hχw : 0 < χ_w := hreg_w.1
    have hev := (hreg_w.2.2.2.1.eventually (gt_mem_nhds (show -χ_w < -(χ_w / 2) by linarith only [hχw]))).and
      (eventually_ge_atTop (1 : ℕ))
    refine squeeze_zero' (Eventually.of_forall fun k => norm2_nonneg' (s_k k)) ?_
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hχw)) |>.comp tendsto_natCast_atTop_atTop))
    filter_upwards [hev] with k ⟨hk_lt, hk1⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases h0 : norm2 (s_k k) = 0
    · rw [h0]; exact Real.exp_nonneg _
    · have hpos : 0 < norm2 (s_k k) := lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm h0)
      have hlog : Real.log (norm2 (s_k k)) < -(χ_w / 2) * (k : ℝ) := by
        simpa [s_k, cocycleStep, orbitAt_zero] using (div_lt_iff₀ hk_pos).mp hk_lt
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hlog.le
  have hM_step : ∀ r : ℕ,
      matNorm2 (scheduleDerivMat A d (orbitAt A d w r) - scheduleDerivMat A d (orbitAt A d z r)) ≤
        C_M * Real.exp (-β_sh * (r : ℝ)) := fun r => by
    have h1 := matNorm2_scheduleDerivMat_sub_le A d (orbitAt_nat_fst_eq A d hsh r)
    rw [orbitAt_nat, orbitAt_nat] at h1
    calc _ ≤ |A| * scheduleMaxK d * (C_sh * Real.exp (-β_sh * (r : ℝ))) :=
          h1.trans (mul_le_mul_of_nonneg_left (hshad r) (by have := one_le_scheduleMaxK d; positivity))
      _ ≤ C_M * Real.exp (-β_sh * (r : ℝ)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by dsimp only [C_M]; linarith) (Real.exp_nonneg _)
  have hs_rec : ∀ r : ℕ, s_k (r + 1) = matApp (scheduleDerivMat A d (orbitAt A d w r)) (s_k r) := fun r => by
    dsimp only [s_k]; rw [Nat.cast_add, Nat.cast_one, cocycleStep_add_one_right, matApp_mul_eq']
  have he_rec : ∀ r : ℕ, e_k (r + 1) = matApp (scheduleDerivMat A d (orbitAt A d z r)) (e_k r) := fun r => by
    dsimp only [e_k]; rw [Nat.cast_add, Nat.cast_one, cocycleStep_add_one_right, matApp_mul_eq']
  have hy_rec : ∀ r : ℕ, y_k (r + 1) = matApp (scheduleDerivMat A d (orbitAt A d z r)) (y_k r) := fun r => by
    dsimp only [y_k]; rw [Nat.cast_add, Nat.cast_one, cocycleStep_add_one_right, matApp_mul_eq']
  have hMz_det : ∀ r : ℕ, (scheduleDerivMat A d (orbitAt A d z r)).det = 1 := fun r => by
    unfold scheduleDerivMat; simp [Matrix.det_fin_two]
  have hvoc_y := variation_of_constants_det2 (Mz := fun r => scheduleDerivMat A d (orbitAt A d z r))
    (Mw := fun r => scheduleDerivMat A d (orbitAt A d w r)) hMz_det hs_rec hy_rec
  have hvoc_e := variation_of_constants_det2 (Mz := fun r => scheduleDerivMat A d (orbitAt A d z r))
    (Mw := fun r => scheduleDerivMat A d (orbitAt A d w r)) hMz_det hs_rec he_rec
  -- Main cutoff inequality for any `N ≥ k₀`
  have hcut_bd : ∀ N : ℕ, k₀ ≤ N → norm2 (s_k N) ≤ C_k0 * Real.exp (-(χ_z - 2 * η) * (N : ℝ)) := by
    intro N hNk₀
    set W : ℕ → ℝ := fun k => Real.exp ((χ_z - 2 * η) * ((min k N : ℕ) : ℝ))
    set f : ℕ → ℝ := fun k => W k * norm2 (s_k k)
    have hf_nn : ∀ k, 0 ≤ f k := fun k => mul_nonneg (Real.exp_nonneg _) (norm2_nonneg' _)
    have hW_bd : ∀ k, W k ≤ Real.exp ((χ_z - 2 * η) * (N : ℝ)) := fun k =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right k N)
        (by linarith only [hχz_pos, hη_χ]))
    have hf_tend0 : Tendsto f atTop (𝓝 0) := by
      refine squeeze_zero hf_nn (fun k => mul_le_mul_of_nonneg_right (hW_bd k) (norm2_nonneg' _)) ?_
      simpa using tendsto_const_nhds.mul hs_tend0
    obtain ⟨k_s, hks_ge, hks_max⟩ := exists_max_of_tendsto_zero hf_nn hf_tend0 k₀
    have hW_tri : ∀ a b : ℕ, W a ≤ W b * Real.exp ((χ_z - 2 * η) * |(a : ℝ) - (b : ℝ)|) := fun a b => by
      dsimp only [W]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hmin_lip : ((min a N : ℕ) : ℝ) - ((min b N : ℕ) : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
        rcases le_total a N with ha | ha <;> rcases le_total b N with hb | hb
        · rw [Nat.min_eq_left ha, Nat.min_eq_left hb]; exact le_abs_self _
        · rw [Nat.min_eq_left ha, Nat.min_eq_right hb]
          have h1 : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast ha
          linarith [abs_nonneg ((a : ℝ) - (b : ℝ))]
        · rw [Nat.min_eq_right ha, Nat.min_eq_left hb]
          have h1 : (N : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          exact le_trans (by linarith only [h1]) (le_abs_self _)
        · rw [Nat.min_eq_right ha, Nat.min_eq_right hb, sub_self]; exact abs_nonneg _
      nlinarith only [hmin_lip, hχz_pos, hη_χ]
    have hα_L_tend0 : Tendsto (fun L : ℕ => W k_s * D₀ * |det2 (s_k L) (y_k L)| * norm2 (e_k k_s)) atTop (𝓝 0) := by
      have hdy : Tendsto (fun L : ℕ => |det2 (s_k L) (y_k L)|) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => abs_nonneg _) (fun L => (det2_le_norm2_mul _ _).trans
          (mul_le_mul_of_nonneg_left ((hKη L).2.2.2.trans (mul_le_of_le_one_right hKη_pos.le
            (Real.exp_le_one_iff.mpr (by nlinarith only [hχz_pos, hη_χ, Nat.cast_nonneg (α := ℝ) L]))))
            (norm2_nonneg' _))) ?_
        simpa using hs_tend0.mul tendsto_const_nhds
      simpa using ((tendsto_const_nhds.mul hdy).mul tendsto_const_nhds)
    have hks_le : f k_s ≤ C_k0 / 2 + (1 / 2 : ℝ) * f k_s := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := C_k0 / 2 + (1 / 2 : ℝ) * f k_s)).add hα_L_tend0) ?_
      filter_upwards [eventually_ge_atTop k_s] with L hL
      have hdecomp : s_k k_s = (det2 (s_k k_s) (y_k k_s) / det2 e₀ y₀) • e_k k_s +
          (det2 (e_k k_s) (s_k k_s) / det2 e₀ y₀) • y_k k_s := by
        have h := frame_decomp (show det2 (e_k k_s) (y_k k_s) ≠ 0 by rw [hdet_ek_yk]; exact hdet0_ne) (s_k k_s)
        simpa only [uCoord, sCoord, hdet_ek_yk] using h
      have hf_sp : f k_s ≤ W k_s * D₀ * |det2 (s_k k_s) (y_k k_s)| * norm2 (e_k k_s) +
          W k_s * D₀ * |det2 (e_k k_s) (s_k k_s)| * norm2 (y_k k_s) := by
        dsimp only [f]
        have h1 : norm2 (s_k k_s) ≤ D₀ * |det2 (s_k k_s) (y_k k_s)| * norm2 (e_k k_s) +
            D₀ * |det2 (e_k k_s) (s_k k_s)| * norm2 (y_k k_s) := by
          conv_lhs => rw [hdecomp]
          refine (norm2_add_le' _ _).trans ?_
          rw [norm2_smul', norm2_smul', abs_div, abs_div, div_eq_inv_mul, div_eq_inv_mul]
        calc W k_s * norm2 (s_k k_s) ≤ W k_s * _ := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
          _ = _ := by ring
      have hα_tail : |det2 (s_k k_s) (y_k k_s)| ≤ |det2 (s_k L) (y_k L)| +
          ∑ r ∈ Finset.Ico k_s L, C_M * Real.exp (-β_sh * (r : ℝ)) * norm2 (s_k r) * norm2 (y_k (r + 1)) := by
        have hdiff : det2 (s_k L) (y_k L) - det2 (s_k k_s) (y_k k_s) =
            ∑ r ∈ Finset.Ico k_s L, det2 (matApp (scheduleDerivMat A d (orbitAt A d w r) -
              scheduleDerivMat A d (orbitAt A d z r)) (s_k r)) (y_k (r + 1)) := by
          rw [hvoc_y L, hvoc_y k_s, add_sub_add_left_eq_sub, ← Finset.sum_Ico_eq_sub _ hL]
        have hsp : det2 (s_k k_s) (y_k k_s) = det2 (s_k L) (y_k L) -
            ∑ r ∈ Finset.Ico k_s L, det2 (matApp (scheduleDerivMat A d (orbitAt A d w r) -
              scheduleDerivMat A d (orbitAt A d z r)) (s_k r)) (y_k (r + 1)) := by linarith only [hdiff]
        rw [hsp]
        refine (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ => ?_)))
        exact (det2_le_norm2_mul _ _).trans (mul_le_mul_of_nonneg_right
          ((norm2_matApp_le _ _).trans (mul_le_mul_of_nonneg_right (hM_step r) (norm2_nonneg' _)))
          (norm2_nonneg' _))
      have hβ_init : |det2 (e_k k_s) (s_k k_s)| ≤ |det2 (e_k k₀) (s_k k₀)| +
          ∑ r ∈ Finset.Ico k₀ k_s, C_M * Real.exp (-β_sh * (r : ℝ)) * norm2 (s_k r) * norm2 (e_k (r + 1)) := by
        have hsw1 : |det2 (e_k k_s) (s_k k_s)| = |det2 (s_k k_s) (e_k k_s)| := by
          rw [show det2 (e_k k_s) (s_k k_s) = -det2 (s_k k_s) (e_k k_s) by unfold det2; ring, abs_neg]
        have hsw0 : |det2 (e_k k₀) (s_k k₀)| = |det2 (s_k k₀) (e_k k₀)| := by
          rw [show det2 (e_k k₀) (s_k k₀) = -det2 (s_k k₀) (e_k k₀) by unfold det2; ring, abs_neg]
        rw [hsw1, hsw0]
        have hdiff : det2 (s_k k_s) (e_k k_s) - det2 (s_k k₀) (e_k k₀) =
            ∑ r ∈ Finset.Ico k₀ k_s, det2 (matApp (scheduleDerivMat A d (orbitAt A d w r) -
              scheduleDerivMat A d (orbitAt A d z r)) (s_k r)) (e_k (r + 1)) := by
          rw [hvoc_e k_s, hvoc_e k₀, add_sub_add_left_eq_sub, ← Finset.sum_Ico_eq_sub _ hks_ge]
        have hsp : det2 (s_k k_s) (e_k k_s) = det2 (s_k k₀) (e_k k₀) +
            ∑ r ∈ Finset.Ico k₀ k_s, det2 (matApp (scheduleDerivMat A d (orbitAt A d w r) -
              scheduleDerivMat A d (orbitAt A d z r)) (s_k r)) (e_k (r + 1)) := by linarith only [hdiff]
        rw [hsp]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ => ?_)))
        exact (det2_le_norm2_mul _ _).trans (mul_le_mul_of_nonneg_right
          ((norm2_matApp_le _ _).trans (mul_le_mul_of_nonneg_right (hM_step r) (norm2_nonneg' _)))
          (norm2_nonneg' _))
      have hinit_le : W k_s * D₀ * |det2 (e_k k₀) (s_k k₀)| * norm2 (y_k k_s) ≤ C_k0 / 2 := by
        have hWy : W k_s * norm2 (y_k k_s) ≤ K_η := by
          have h1 : W k_s ≤ Real.exp ((χ_z - 2 * η) * (k_s : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left k_s N)
              (by linarith only [hχz_pos, hη_χ]))
          calc W k_s * norm2 (y_k k_s)
              ≤ Real.exp ((χ_z - 2 * η) * (k_s : ℝ)) * (K_η * Real.exp (-(χ_z - η) * (k_s : ℝ))) :=
                mul_le_mul h1 (hKη k_s).2.2.2 (norm2_nonneg' _) (Real.exp_nonneg _)
            _ = K_η * Real.exp (-η * (k_s : ℝ)) := by
                rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ K_η * 1 := mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.mpr (by nlinarith only [hη, Nat.cast_nonneg (α := ℝ) k_s])) hKη_pos.le
            _ = K_η := mul_one _
        have hdetk0 : |det2 (e_k k₀) (s_k k₀)| ≤ K_η * Real.exp ((χ_z + η) * (k₀ : ℝ)) * (2 * L₁ ^ k₀) :=
          (det2_le_norm2_mul _ _).trans (mul_le_mul (hKη k₀).2.1 (hsk_le_pow k₀) (norm2_nonneg' _) (by positivity))
        calc W k_s * D₀ * |det2 (e_k k₀) (s_k k₀)| * norm2 (y_k k_s)
            = D₀ * (W k_s * norm2 (y_k k_s)) * |det2 (e_k k₀) (s_k k₀)| := by ring
          _ ≤ D₀ * K_η * (K_η * Real.exp ((χ_z + η) * (k₀ : ℝ)) * (2 * L₁ ^ k₀)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hWy hD₀_pos.le) hdetk0 (abs_nonneg _) (by positivity)
          _ = C_k0 / 2 := by dsimp only [C_k0]; ring
      have hsum_past : W k_s * D₀ * (∑ r ∈ Finset.Ico k₀ k_s,
          C_M * Real.exp (-β_sh * (r : ℝ)) * norm2 (s_k r) * norm2 (e_k (r + 1))) * norm2 (y_k k_s) ≤
          ∑ r ∈ Finset.Ico k₀ k_s, C_ker * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) * f k_s := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_ge : k₀ ≤ r := (Finset.mem_Ico.mp hr).1
        have hr_lt : r < k_s := (Finset.mem_Ico.mp hr).2
        have hW := hW_tri k_s r
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hr_lt.le))] at hW
        have hprod : Real.exp ((χ_z - 2 * η) * ((k_s : ℝ) - (r : ℝ))) * Real.exp (-β_sh * (r : ℝ)) *
            norm2 (e_k (r + 1)) * norm2 (y_k k_s) ≤
            K_η ^ 2 * Real.exp (χ_z + η) * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) := by
          have h1 := mul_le_mul (hKη (r + 1)).2.1 (hKη k_s).2.2.2 (norm2_nonneg' _) (by positivity)
          calc _ ≤ Real.exp ((χ_z - 2 * η) * ((k_s : ℝ) - (r : ℝ))) * Real.exp (-β_sh * (r : ℝ)) *
                (K_η * Real.exp ((χ_z + η) * ((r + 1 : ℕ) : ℝ)) * (K_η * Real.exp (-(χ_z - η) * (k_s : ℝ)))) := by
                rw [mul_assoc (Real.exp _ * Real.exp _)]
                exact mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = K_η ^ 2 * (Real.exp ((χ_z - 2 * η) * ((k_s : ℝ) - (r : ℝ))) * Real.exp (-β_sh * (r : ℝ)) *
                Real.exp ((χ_z + η) * ((r + 1 : ℕ) : ℝ)) * Real.exp (-(χ_z - η) * (k_s : ℝ))) := by ring
            _ = K_η ^ 2 * Real.exp (χ_z + η) * Real.exp ((χ_z - 2 * η) * ((k_s : ℝ) - (r : ℝ)) +
                -β_sh * (r : ℝ) + (χ_z + η) * (r : ℝ) + -(χ_z - η) * (k_s : ℝ)) := by
                rw [mul_assoc (K_η ^ 2), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                congr 2; push_cast; ring
            _ ≤ K_η ^ 2 * Real.exp (χ_z + η) * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                  have hkr : (0 : ℝ) ≤ (k_s : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hr_lt.le)
                  nlinarith only [hη, hkr, Nat.cast_nonneg (α := ℝ) r])) (by positivity)
        have hfr : W r * norm2 (s_k r) ≤ f k_s := hks_max r hr_ge
        calc W k_s * D₀ * (C_M * Real.exp (-β_sh * (r : ℝ)) * norm2 (s_k r) * norm2 (e_k (r + 1))) * norm2 (y_k k_s)
            ≤ (W r * Real.exp ((χ_z - 2 * η) * ((k_s : ℝ) - (r : ℝ)))) * D₀ *
              (C_M * Real.exp (-β_sh * (r : ℝ)) * norm2 (s_k r) * norm2 (e_k (r + 1))) * norm2 (y_k k_s) := by
              have hnn : 0 ≤ D₀ * (C_M * Real.exp (-β_sh * (r : ℝ)) * norm2 (s_k r) * norm2 (e_k (r + 1))) * norm2 (y_k k_s) := by
                have := norm2_nonneg' (s_k r); have := norm2_nonneg' (e_k (r + 1)); have := norm2_nonneg' (y_k k_s); positivity
              have h' := mul_le_mul_of_nonneg_right hW hnn
              linarith only [h']
          _ = D₀ * C_M * (Real.exp ((χ_z - 2 * η) * ((k_s : ℝ) - (r : ℝ))) * Real.exp (-β_sh * (r : ℝ)) *
                norm2 (e_k (r + 1)) * norm2 (y_k k_s)) * (W r * norm2 (s_k r)) := by ring
          _ ≤ D₀ * C_M * (K_η ^ 2 * Real.exp (χ_z + η) * Real.exp (-(β_sh - 2 * η) * (r : ℝ))) * f k_s :=
              mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity)) hfr (hf_nn r) (by positivity)
          _ ≤ C_ker * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) * f k_s := by
              have hle : D₀ * C_M * (K_η ^ 2 * Real.exp (χ_z + η)) ≤ C_ker := by
                dsimp only [C_ker]
                have h1 : Real.exp (χ_z + η) ≤ 1 + Real.exp (χ_z + η) := by linarith
                calc D₀ * C_M * (K_η ^ 2 * Real.exp (χ_z + η))
                    = (D₀ * C_M * K_η ^ 2) * Real.exp (χ_z + η) := by ring
                  _ ≤ (D₀ * C_M * K_η ^ 2) * (1 + Real.exp (χ_z + η)) :=
                      mul_le_mul_of_nonneg_left h1 (by positivity)
              calc D₀ * C_M * (K_η ^ 2 * Real.exp (χ_z + η) * Real.exp (-(β_sh - 2 * η) * (r : ℝ))) * f k_s
                  = (D₀ * C_M * (K_η ^ 2 * Real.exp (χ_z + η))) * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) * f k_s := by ring
                _ ≤ C_ker * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) * f k_s :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)) (hf_nn k_s)
      have hsum_fut : W k_s * D₀ * (∑ r ∈ Finset.Ico k_s L,
          C_M * Real.exp (-β_sh * (r : ℝ)) * norm2 (s_k r) * norm2 (y_k (r + 1))) * norm2 (e_k k_s) ≤
          ∑ r ∈ Finset.Ico k_s L, C_ker * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) * f k_s := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_ge : k_s ≤ r := (Finset.mem_Ico.mp hr).1
        have hW := hW_tri k_s r
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hr_ge))] at hW
        have hprod : Real.exp ((χ_z - 2 * η) * ((r : ℝ) - (k_s : ℝ))) * Real.exp (-β_sh * (r : ℝ)) *
            norm2 (y_k (r + 1)) * norm2 (e_k k_s) ≤
            K_η ^ 2 * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) := by
          have h1 := mul_le_mul (hKη (r + 1)).2.2.2 (hKη k_s).2.1 (norm2_nonneg' _) (by positivity)
          calc _ ≤ Real.exp ((χ_z - 2 * η) * ((r : ℝ) - (k_s : ℝ))) * Real.exp (-β_sh * (r : ℝ)) *
                (K_η * Real.exp (-(χ_z - η) * ((r + 1 : ℕ) : ℝ)) * (K_η * Real.exp ((χ_z + η) * (k_s : ℝ)))) := by
                rw [mul_assoc (Real.exp _ * Real.exp _)]
                exact mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = K_η ^ 2 * (Real.exp ((χ_z - 2 * η) * ((r : ℝ) - (k_s : ℝ))) * Real.exp (-β_sh * (r : ℝ)) *
                Real.exp (-(χ_z - η) * ((r + 1 : ℕ) : ℝ)) * Real.exp ((χ_z + η) * (k_s : ℝ))) := by ring
            _ = K_η ^ 2 * Real.exp ((χ_z - 2 * η) * ((r : ℝ) - (k_s : ℝ)) + -β_sh * (r : ℝ) +
                -(χ_z - η) * ((r + 1 : ℕ) : ℝ) + (χ_z + η) * (k_s : ℝ)) := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            _ ≤ K_η ^ 2 * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                  have hrk : (0 : ℝ) ≤ (r : ℝ) - (k_s : ℝ) := sub_nonneg.mpr (by exact_mod_cast hr_ge)
                  push_cast; nlinarith only [hχz_pos, hη, hη_χ, hrk, Nat.cast_nonneg (α := ℝ) r])) (by positivity)
        have hfr : W r * norm2 (s_k r) ≤ f k_s := hks_max r (hks_ge.trans hr_ge)
        calc W k_s * D₀ * (C_M * Real.exp (-β_sh * (r : ℝ)) * norm2 (s_k r) * norm2 (y_k (r + 1))) * norm2 (e_k k_s)
            ≤ (W r * Real.exp ((χ_z - 2 * η) * ((r : ℝ) - (k_s : ℝ)))) * D₀ *
              (C_M * Real.exp (-β_sh * (r : ℝ)) * norm2 (s_k r) * norm2 (y_k (r + 1))) * norm2 (e_k k_s) := by
              have hnn : 0 ≤ D₀ * (C_M * Real.exp (-β_sh * (r : ℝ)) * norm2 (s_k r) * norm2 (y_k (r + 1))) * norm2 (e_k k_s) := by
                have := norm2_nonneg' (s_k r); have := norm2_nonneg' (y_k (r + 1)); have := norm2_nonneg' (e_k k_s); positivity
              have h' := mul_le_mul_of_nonneg_right hW hnn
              linarith only [h']
          _ = D₀ * C_M * (Real.exp ((χ_z - 2 * η) * ((r : ℝ) - (k_s : ℝ))) * Real.exp (-β_sh * (r : ℝ)) *
                norm2 (y_k (r + 1)) * norm2 (e_k k_s)) * (W r * norm2 (s_k r)) := by ring
          _ ≤ D₀ * C_M * (K_η ^ 2 * Real.exp (-(β_sh - 2 * η) * (r : ℝ))) * f k_s :=
              mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity)) hfr (hf_nn r) (by positivity)
          _ ≤ C_ker * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) * f k_s := by
              have hle : D₀ * C_M * K_η ^ 2 ≤ C_ker := by
                dsimp only [C_ker]
                have h1 : (1 : ℝ) ≤ 1 + Real.exp (χ_z + η) := by linarith [Real.exp_pos (χ_z + η)]
                calc D₀ * C_M * K_η ^ 2 = (D₀ * C_M * K_η ^ 2) * 1 := (mul_one _).symm
                  _ ≤ (D₀ * C_M * K_η ^ 2) * (1 + Real.exp (χ_z + η)) :=
                      mul_le_mul_of_nonneg_left h1 (by positivity)
              calc D₀ * C_M * (K_η ^ 2 * Real.exp (-(β_sh - 2 * η) * (r : ℝ))) * f k_s
                  = (D₀ * C_M * K_η ^ 2) * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) * f k_s := by ring
                _ ≤ C_ker * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) * f k_s :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)) (hf_nn k_s)
      have hcomb_sum : (∑ r ∈ Finset.Ico k₀ k_s, C_ker * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) * f k_s) +
          (∑ r ∈ Finset.Ico k_s L, C_ker * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) * f k_s) ≤ (1 / 2 : ℝ) * f k_s := by
        rw [Finset.sum_Ico_consecutive _ hks_ge hL, ← Finset.sum_mul, ← Finset.mul_sum]
        have hg := geom_Ico_sum_le hβ_rem k₀ L
        have h1 : C_ker * ∑ r ∈ Finset.Ico k₀ L, Real.exp (-(β_sh - 2 * η) * (r : ℝ)) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hg hCker_pos.le).trans (by rw [← mul_div_assoc]; exact hk₀_small)
        exact mul_le_mul_of_nonneg_right h1 (hf_nn k_s)
      have hWks_nn : 0 ≤ W k_s := Real.exp_nonneg _
      have ht1 : W k_s * D₀ * |det2 (s_k k_s) (y_k k_s)| * norm2 (e_k k_s) ≤
          W k_s * D₀ * |det2 (s_k L) (y_k L)| * norm2 (e_k k_s) +
          ∑ r ∈ Finset.Ico k_s L, C_ker * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) * f k_s := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_tail (mul_nonneg hWks_nn hD₀_pos.le)) (norm2_nonneg' (e_k k_s))
        rw [mul_add, add_mul] at h1; linarith only [h1, hsum_fut]
      have ht2 : W k_s * D₀ * |det2 (e_k k_s) (s_k k_s)| * norm2 (y_k k_s) ≤
          C_k0 / 2 + ∑ r ∈ Finset.Ico k₀ k_s, C_ker * Real.exp (-(β_sh - 2 * η) * (r : ℝ)) * f k_s := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_init (mul_nonneg hWks_nn hD₀_pos.le)) (norm2_nonneg' (y_k k_s))
        rw [mul_add, add_mul] at h1; linarith only [h1, hinit_le, hsum_past]
      linarith only [hf_sp, ht1, ht2, hcomb_sum]
    have hfk_le : f k_s ≤ C_k0 := by linarith only [hks_le]
    have hN_le := (hks_max N hNk₀).trans hfk_le
    dsimp only [f, W] at hN_le
    rw [Nat.min_self] at hN_le
    have := mul_le_mul_of_nonneg_left hN_le (Real.exp_pos (-(χ_z - 2 * η) * (N : ℝ))).le
    rw [← mul_assoc, ← Real.exp_add, show -(χ_z - 2 * η) * (N : ℝ) + (χ_z - 2 * η) * (N : ℝ) = 0 by ring,
      Real.exp_zero, one_mul] at this
    linarith only [this]
  intro k
  by_cases hk : k₀ ≤ k
  · exact (hcut_bd k hk).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (by dsimp only [C_s]; linarith)) (Real.exp_nonneg _))
  · have hk_lt : k < k₀ := not_le.mp hk
    have hpow : L₁ ^ k ≤ L₁ ^ k₀ := pow_le_pow_right₀ hL1_ge1 hk_lt.le
    have hexp : Real.exp ((χ_z - 2 * η) * (k : ℝ)) ≤ Real.exp ((χ_z - 2 * η) * (k₀ : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hk_lt.le) (by linarith only [hχz_pos, hη_χ]))
    have h1 : norm2 (s_k k) * Real.exp ((χ_z - 2 * η) * (k : ℝ)) ≤ C_s := by
      calc norm2 (s_k k) * Real.exp ((χ_z - 2 * η) * (k : ℝ))
          ≤ (2 * L₁ ^ k₀) * Real.exp ((χ_z - 2 * η) * (k₀ : ℝ)) :=
            mul_le_mul ((hsk_le_pow k).trans (mul_le_mul_of_nonneg_left hpow zero_le_two)) hexp
              (Real.exp_nonneg _) (by positivity)
        _ ≤ C_s := (le_max_right _ _).trans (by dsimp only [C_s]; linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(χ_z - 2 * η) * (k : ℝ))).le
    rw [mul_assoc, ← Real.exp_add, show (χ_z - 2 * η) * (k : ℝ) + -(χ_z - 2 * η) * (k : ℝ) = 0 by ring,
      Real.exp_zero, mul_one] at h2
    exact h2

end SmallParameterStandardMap.Rigidity.R09
