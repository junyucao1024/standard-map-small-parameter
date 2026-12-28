module

public import SmallParameterStandardMap.Rigidity.R09.Step2c3b2b_TailCutoff

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2c3b2c): Uniform Future & Past Tail Hyperbolic Lines

Combines `tail_unstable_gronwall` (`Step2c3b2a`) and `tail_stable_cutoff` (`Step2c3b2b`)
with `det (cocycleStep A d w 0 k) = 1` to prove:
1. `future_tail_uniform_lines`: uniform-in-`w` exponential line agreement `(11)`, uniform
   angle bound `(12a)`, forward-stable contraction `(12b)`, and backward-unstable contraction `(12c)`
   along any forward-shadowing regular orbit `w`.
2. `past_tail_uniform_lines`: time-reversal (`scheduleRev d`) corollary for backward-shadowing
   regular orbits.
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

/-- **Uniform Future-Tail Hyperbolic Line & Contraction Theorem**:
For any regular reference orbit `z` and shadowing parameters `C_sh, β_sh > 0`, `c₀ > 0`,
EVERY regular orbit `w` with `w.1 = z.1`, forward shadowing `dist (F^k w).2 (F^k z).2 ≤ C_sh * exp (-β_sh * k)`,
and initial angle `c₀ ≤ |det2 (unitU w) (unitS w)|` satisfies uniform (independent of `w`)
exponential line agreement `(11)` and uniform angle/contraction bounds `(12)`. -/
theorem future_tail_uniform_lines {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d)
    {C_sh β_sh c₀ : ℝ} (hCsh : 0 < C_sh) (hβsh : 0 < β_sh) (hc₀ : 0 < c₀) :
    ∃ (C_line β_line χ_z : ℝ), 0 < C_line ∧ 0 < β_line ∧ 0 < χ_z ∧
      (∀ {w : Fin d.period × RadianTorus}, w ∈ scheduleRegSet A d → w.1 = z.1 →
        (∀ k : ℕ, dist ((scheduleMap A d)^[k] w).2 ((scheduleMap A d)^[k] z).2 ≤
          C_sh * Real.exp (-β_sh * (k : ℝ))) →
        c₀ ≤ |det2 (unitU A d w) (unitS A d w)| →
        ∀ k : ℕ,
          |det2 (unitS A d (orbitAt A d w k)) (unitS A d (orbitAt A d z k))| ≤
            C_line * Real.exp (-β_line * (k : ℝ)) ∧
          |det2 (unitU A d (orbitAt A d w k)) (unitU A d (orbitAt A d z k))| ≤
            C_line * Real.exp (-β_line * (k : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ min (χ_z / 4) (β_sh / 4) →
        ∃ C_ε : ℝ, 0 < C_ε ∧
          ∀ {w : Fin d.period × RadianTorus}, w ∈ scheduleRegSet A d → w.1 = z.1 →
            (∀ k : ℕ, dist ((scheduleMap A d)^[k] w).2 ((scheduleMap A d)^[k] z).2 ≤
              C_sh * Real.exp (-β_sh * (k : ℝ))) →
            c₀ ≤ |det2 (unitU A d w) (unitS A d w)| →
            (∀ k : ℕ, |det2 (unitU A d (orbitAt A d w k)) (unitS A d (orbitAt A d w k))|⁻¹ ≤
              C_ε * Real.exp (ε * (k : ℝ))) ∧
            (∀ l k : ℕ, l ≤ k →
              norm2 (matApp (cocycleStep A d w l k) (unitS A d (orbitAt A d w l))) ≤
                C_ε * Real.exp (ε * (l : ℝ) - (χ_z - ε) * ((k - l : ℕ) : ℝ))) ∧
            (∀ j l : ℕ, j ≤ l →
              norm2 (matApp (cocycleStep A d w l j) (unitU A d (orbitAt A d w l))) ≤
                C_ε * Real.exp (ε * (l : ℝ) - (χ_z - ε) * ((l - j : ℕ) : ℝ)))) := by
  set e₀ := unitU A d z
  set y₀ := unitS A d z
  have hz_spec := unitU_unitS_spec hz
  set e_k : ℕ → ℝ × ℝ := fun k => matApp (cocycleStep A d z 0 k) e₀
  set y_k : ℕ → ℝ × ℝ := fun k => matApp (cocycleStep A d z 0 k) y₀
  set C_M : ℝ := |A| * scheduleMaxK d * C_sh + 1
  have hCM_pos : 0 < C_M := by have := one_le_scheduleMaxK d; positivity
  set χ_z := Classical.choose hz_spec.2.2.2
  have hχz_pos : 0 < χ_z := (Classical.choose_spec hz_spec.2.2.2).1
  obtain ⟨C_ub, C_βu, hCub_pos, hCβu_pos, hA_all⟩ := tail_unstable_gronwall hz hCsh hβsh
  set η₀ : ℝ := min (χ_z / 16) (β_sh / 16)
  have hη0_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη0_le : η₀ ≤ min (χ_z / 8) (β_sh / 8) := min_le_min (by linarith only [hχz_pos]) (by linarith only [hβsh])
  obtain ⟨_, K₀, hK0_ge1, hK0⟩ := regular_unit_growth_bounds hz hη0_pos
  obtain ⟨C_s0, hCs0_pos, hB0⟩ := tail_stable_cutoff hz hCsh hβsh hη0_pos hη0_le
  set β_line : ℝ := min (χ_z / 4) (β_sh / 16)
  have hβline_pos : 0 < β_line := lt_min (by positivity) (by positivity)
  set C_line : ℝ := max
    (C_ub * K₀ ^ 3 * C_M * C_s0 / (c₀ * (1 - Real.exp (-(χ_z + β_sh)))))
    (C_s0 * C_βu * K₀ ^ 2 / c₀) + 1
  refine ⟨C_line, β_line, χ_z, by
    have h1 : 0 < 1 - Real.exp (-(χ_z + β_sh)) := by
      have : Real.exp (-(χ_z + β_sh)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχz_pos, hβsh]); linarith
    have hK0_pos : 0 < K₀ := by linarith only [hK0_ge1]
    have : 0 ≤ max (C_ub * K₀ ^ 3 * C_M * C_s0 / (c₀ * (1 - Real.exp (-(χ_z + β_sh))))) (C_s0 * C_βu * K₀ ^ 2 / c₀) :=
      le_max_of_le_right (by positivity)
    dsimp only [C_line]; linarith, hβline_pos, hχz_pos, ?_, ?_⟩
  · -- Part 1: Exponential line agreement `(11)`
    intro w hw hsh hshad hang k
    set u_k : ℕ → ℝ × ℝ := fun j => matApp (cocycleStep A d w 0 j) (unitU A d w)
    set s_k : ℕ → ℝ × ℝ := fun j => matApp (cocycleStep A d w 0 j) (unitS A d w)
    have hdet_us : c₀ ≤ |det2 (u_k k) (s_k k)| := by
      dsimp only [u_k, s_k]; rw [det2_matApp_eq, cocycleStep_det_one, one_mul]; exact hang
    have huk_ub : norm2 (u_k k) ≤ C_ub * norm2 (e_k k) := (hA_all hsh hshad k).1
    have hsk_ub : norm2 (s_k k) ≤ C_s0 * Real.exp (-(χ_z - 2 * η₀) * (k : ℝ)) := hB0 hw hsh hshad k
    have hsk_pos : 0 < norm2 (s_k k) := by
      by_contra hle; push Not at hle
      have h0 := (norm2_eq_zero_iff' _).mp (le_antisymm hle (norm2_nonneg' _))
      rw [h0] at hdet_us; simp [det2] at hdet_us; linarith only [hc₀, hdet_us]
    have huk_pos : 0 < norm2 (u_k k) := by
      by_contra hle; push Not at hle
      have h0 := (norm2_eq_zero_iff' _).mp (le_antisymm hle (norm2_nonneg' _))
      rw [h0] at hdet_us; simp [det2] at hdet_us; linarith only [hc₀, hdet_us]
    have hek_pos : 0 < norm2 (e_k k) := lt_of_lt_of_le (mul_pos (inv_pos.mpr (by linarith only [hK0_ge1])) (Real.exp_pos _)) (hK0 k).1
    have hyk_pos : 0 < norm2 (y_k k) := lt_of_lt_of_le (mul_pos (inv_pos.mpr (by linarith only [hK0_ge1])) (Real.exp_pos _)) (hK0 k).2.2.1
    have hsk_lb : c₀ / (C_ub * norm2 (e_k k)) ≤ norm2 (s_k k) := by
      rw [div_le_iff₀ (mul_pos hCub_pos hek_pos)]
      calc c₀ ≤ |det2 (u_k k) (s_k k)| := hdet_us
        _ ≤ norm2 (u_k k) * norm2 (s_k k) := det2_le_norm2_mul _ _
        _ ≤ (C_ub * norm2 (e_k k)) * norm2 (s_k k) := mul_le_mul_of_nonneg_right huk_ub (norm2_nonneg' _)
        _ = norm2 (s_k k) * (C_ub * norm2 (e_k k)) := mul_comm _ _
    have huk_lb : c₀ / (C_s0 * Real.exp (-(χ_z - 2 * η₀) * (k : ℝ))) ≤ norm2 (u_k k) := by
      rw [div_le_iff₀ (by positivity)]
      calc c₀ ≤ |det2 (u_k k) (s_k k)| := hdet_us
        _ ≤ norm2 (u_k k) * norm2 (s_k k) := det2_le_norm2_mul _ _
        _ ≤ norm2 (u_k k) * (C_s0 * Real.exp (-(χ_z - 2 * η₀) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hsk_ub (norm2_nonneg' _)
    have hunit_det : ∀ (v₁ v₂ u₁ u₂ : ℝ × ℝ), norm2 u₁ = 1 → norm2 u₂ = 1 →
        det2 v₁ u₁ = 0 → det2 v₂ u₂ = 0 → 0 < norm2 v₁ → 0 < norm2 v₂ →
        |det2 u₁ u₂| = |det2 v₁ v₂| / (norm2 v₁ * norm2 v₂) := fun v₁ v₂ u₁ u₂ hu1 hu2 hc1 hc2 hv1 hv2 => by
      have hu1_ne : u₁ ≠ 0 := fun h0 => by rw [h0] at hu1; simp [norm2, normSq2] at hu1
      have hu2_ne : u₂ ≠ 0 := fun h0 => by rw [h0] at hu2; simp [norm2, normSq2] at hu2
      obtain ⟨c₁, hc₁⟩ := exists_smul_of_det2_zero hu1_ne hc1
      obtain ⟨c₂, hc₂⟩ := exists_smul_of_det2_zero hu2_ne hc2
      have h1 : norm2 v₁ = |c₁| := by rw [hc₁, norm2_smul', hu1, mul_one]
      have h2 : norm2 v₂ = |c₂| := by rw [hc₂, norm2_smul', hu2, mul_one]
      have hc1_ne : |c₁| ≠ 0 := by linarith only [h1, hv1]
      have hc2_ne : |c₂| ≠ 0 := by linarith only [h2, hv2]
      rw [h1, h2, hc₁, hc₂, show det2 (c₁ • u₁) (c₂ • u₂) = (c₁ * c₂) * det2 u₁ u₂ by unfold det2; simp; ring,
        abs_mul, abs_mul]
      field_simp [hc1_ne, hc2_ne]
    have hwk_reg := scheduleRegSet_orbitAt hw k
    have hzk_reg := scheduleRegSet_orbitAt hz k
    constructor
    · -- Stable line agreement
      rw [hunit_det (s_k k) (y_k k) _ _ (unitU_unitS_spec hwk_reg).2.1 (unitU_unitS_spec hzk_reg).2.1
        (cocycleStep_unitS_collinear hw 0 k) (cocycleStep_unitS_collinear hz 0 k) hsk_pos hyk_pos]
      have hα_s : |det2 (s_k k) (y_k k)| ≤
          C_M * K₀ * C_s0 * Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (k : ℝ)) / (1 - Real.exp (-(χ_z + β_sh))) := by
        have hs_rec : ∀ r : ℕ, s_k (r + 1) = matApp (scheduleDerivMat A d (orbitAt A d w r)) (s_k r) := fun r => by
          dsimp only [s_k]; rw [Nat.cast_add, Nat.cast_one, cocycleStep_add_one_right, matApp_mul_eq']
        have hy_rec : ∀ r : ℕ, y_k (r + 1) = matApp (scheduleDerivMat A d (orbitAt A d z r)) (y_k r) := fun r => by
          dsimp only [y_k]; rw [Nat.cast_add, Nat.cast_one, cocycleStep_add_one_right, matApp_mul_eq']
        have hvoc_y := variation_of_constants_det2 (Mz := fun r => scheduleDerivMat A d (orbitAt A d z r))
          (Mw := fun r => scheduleDerivMat A d (orbitAt A d w r))
          (fun r => by unfold scheduleDerivMat; simp [Matrix.det_fin_two]) hs_rec hy_rec
        have hdy_lim : Tendsto (fun L : ℕ => |det2 (s_k L) (y_k L)|) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ => abs_nonneg _) (fun L => (det2_le_norm2_mul _ _).trans
            (mul_le_mul (hB0 hw hsh hshad L) (hK0 L).2.2.2 (norm2_nonneg' _) (by positivity))) ?_
          have hrew : (fun L : ℕ => C_s0 * Real.exp (-(χ_z - 2 * η₀) * (L : ℝ)) *
              (K₀ * Real.exp (-(χ_z - η₀) * (L : ℝ)))) =
              fun L : ℕ => (C_s0 * K₀) * Real.exp (-(2 * χ_z - 3 * η₀) * (L : ℝ)) := funext fun L => by
            calc C_s0 * Real.exp (-(χ_z - 2 * η₀) * (L : ℝ)) * (K₀ * Real.exp (-(χ_z - η₀) * (L : ℝ)))
                = (C_s0 * K₀) * (Real.exp (-(χ_z - 2 * η₀) * (L : ℝ)) * Real.exp (-(χ_z - η₀) * (L : ℝ))) := by ring
              _ = (C_s0 * K₀) * Real.exp (-(2 * χ_z - 3 * η₀) * (L : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
          rw [hrew]
          have hpos : 0 < 2 * χ_z - 3 * η₀ := by have : η₀ ≤ χ_z / 16 := min_le_left _ _; linarith only [hχz_pos, this]
          simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
            ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)).comp tendsto_natCast_atTop_atTop))
        refine le_of_tendsto_of_tendsto tendsto_const_nhds
          (by simpa only [add_zero] using (tendsto_const_nhds (x := C_M * K₀ * C_s0 * Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (k : ℝ)) /
            (1 - Real.exp (-(χ_z + β_sh))))).add hdy_lim) ?_
        filter_upwards [eventually_ge_atTop k] with L hL
        have hdiff : det2 (s_k L) (y_k L) - det2 (s_k k) (y_k k) =
            ∑ r ∈ Finset.Ico k L, det2 (matApp (scheduleDerivMat A d (orbitAt A d w r) -
              scheduleDerivMat A d (orbitAt A d z r)) (s_k r)) (y_k (r + 1)) := by
          rw [hvoc_y L, hvoc_y k, add_sub_add_left_eq_sub, ← Finset.sum_Ico_eq_sub _ hL]
        have hsp : det2 (s_k k) (y_k k) = det2 (s_k L) (y_k L) -
            ∑ r ∈ Finset.Ico k L, det2 (matApp (scheduleDerivMat A d (orbitAt A d w r) -
              scheduleDerivMat A d (orbitAt A d z r)) (s_k r)) (y_k (r + 1)) := by linarith only [hdiff]
        have hsum_le : |∑ r ∈ Finset.Ico k L, det2 (matApp (scheduleDerivMat A d (orbitAt A d w r) -
            scheduleDerivMat A d (orbitAt A d z r)) (s_k r)) (y_k (r + 1))| ≤
            C_M * K₀ * C_s0 * Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (k : ℝ)) / (1 - Real.exp (-(χ_z + β_sh))) := by
          have hterm : ∀ r ∈ Finset.Ico k L,
              |det2 (matApp (scheduleDerivMat A d (orbitAt A d w r) -
                scheduleDerivMat A d (orbitAt A d z r)) (s_k r)) (y_k (r + 1))| ≤
              (C_M * K₀ * C_s0) * Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (r : ℝ)) := fun r _ => by
            have hM : matNorm2 (scheduleDerivMat A d (orbitAt A d w r) - scheduleDerivMat A d (orbitAt A d z r)) ≤
                C_M * Real.exp (-β_sh * (r : ℝ)) := by
              have h1 := matNorm2_scheduleDerivMat_sub_le A d (orbitAt_nat_fst_eq A d hsh r)
              rw [orbitAt_nat, orbitAt_nat] at h1
              calc _ ≤ |A| * scheduleMaxK d * (C_sh * Real.exp (-β_sh * (r : ℝ))) :=
                    h1.trans (mul_le_mul_of_nonneg_left (hshad r) (by have := one_le_scheduleMaxK d; positivity))
                _ ≤ C_M * Real.exp (-β_sh * (r : ℝ)) := by
                    rw [← mul_assoc]
                    exact mul_le_mul_of_nonneg_right (by dsimp only [C_M]; linarith) (Real.exp_nonneg _)
            have hy1 : norm2 (y_k (r + 1)) ≤ K₀ * Real.exp (-(χ_z - η₀) * (r : ℝ)) :=
              (hK0 (r + 1)).2.2.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                have : η₀ ≤ χ_z / 16 := min_le_left _ _; push_cast; linarith only [hχz_pos, this])) (by linarith only [hK0_ge1]))
            calc _ ≤ norm2 (matApp _ (s_k r)) * norm2 (y_k (r + 1)) := det2_le_norm2_mul _ _
              _ ≤ (matNorm2 _ * norm2 (s_k r)) * norm2 (y_k (r + 1)) :=
                  mul_le_mul_of_nonneg_right (norm2_matApp_le _ _) (norm2_nonneg' _)
              _ ≤ ((C_M * Real.exp (-β_sh * (r : ℝ))) * (C_s0 * Real.exp (-(χ_z - 2 * η₀) * (r : ℝ)))) *
                    (K₀ * Real.exp (-(χ_z - η₀) * (r : ℝ))) :=
                  mul_le_mul (mul_le_mul hM (hB0 hw hsh hshad r) (norm2_nonneg' _) (by positivity))
                    hy1 (norm2_nonneg' _) (by positivity)
              _ = (C_M * K₀ * C_s0) * Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (r : ℝ)) := by
                  have hexp : Real.exp (-β_sh * (r : ℝ)) * Real.exp (-(χ_z - 2 * η₀) * (r : ℝ)) *
                      Real.exp (-(χ_z - η₀) * (r : ℝ)) = Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (r : ℝ)) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                  calc _ = (C_M * K₀ * C_s0) * (Real.exp (-β_sh * (r : ℝ)) * Real.exp (-(χ_z - 2 * η₀) * (r : ℝ)) *
                          Real.exp (-(χ_z - η₀) * (r : ℝ))) := by ring
                    _ = _ := by rw [hexp]
          have hc_pos : 0 < 2 * χ_z + β_sh - 3 * η₀ := by
            have : η₀ ≤ χ_z / 16 := min_le_left _ _; linarith only [hχz_pos, hβsh, this]
          have hden_le : 1 - Real.exp (-(χ_z + β_sh)) ≤ 1 - Real.exp (-(2 * χ_z + β_sh - 3 * η₀)) := by
            have hle : -(2 * χ_z + β_sh - 3 * η₀) ≤ -(χ_z + β_sh) := by
              have : η₀ ≤ χ_z / 16 := min_le_left _ _; linarith only [hχz_pos, this]
            linarith [Real.exp_le_exp.mpr hle]
          have hden1 : 0 < 1 - Real.exp (-(χ_z + β_sh)) := by
            have : Real.exp (-(χ_z + β_sh)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχz_pos, hβsh]); linarith
          calc _ ≤ ∑ r ∈ Finset.Ico k L, (C_M * K₀ * C_s0) * Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (r : ℝ)) :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
            _ = (C_M * K₀ * C_s0) * ∑ r ∈ Finset.Ico k L, Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (r : ℝ)) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (C_M * K₀ * C_s0) * (Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (k : ℝ)) /
                  (1 - Real.exp (-(2 * χ_z + β_sh - 3 * η₀)))) :=
                mul_le_mul_of_nonneg_left (geom_Ico_sum_le hc_pos k L) (by have := hK0_ge1; positivity)
            _ ≤ (C_M * K₀ * C_s0) * (Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (k : ℝ)) /
                  (1 - Real.exp (-(χ_z + β_sh)))) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_nonneg _) hden1 hden_le)
                  (by have := hK0_ge1; positivity)
            _ = _ := by ring
        rw [hsp]; exact (abs_sub _ _).trans (by linarith only [hsum_le])
      have hK0_pos : 0 < K₀ := by linarith only [hK0_ge1]
      have hden_lb : c₀ / (C_ub * K₀ ^ 2 * Real.exp ((2 * χ_z + 2 * η₀) * (k : ℝ))) ≤ norm2 (s_k k) * norm2 (y_k k) := by
        have h1 : norm2 (e_k k) / norm2 (y_k k) ≤ K₀ ^ 2 * Real.exp ((2 * χ_z + 2 * η₀) * (k : ℝ)) := by
          have hy_inv : (norm2 (y_k k))⁻¹ ≤ K₀ * Real.exp ((χ_z + η₀) * (k : ℝ)) := by
            have := inv_anti₀ (mul_pos (inv_pos.mpr hK0_pos) (Real.exp_pos _)) (hK0 k).2.2.1
            rw [mul_inv, inv_inv, ← Real.exp_neg] at this; exact this.trans_eq (by congr 2; ring)
          rw [div_eq_mul_inv]
          calc norm2 (e_k k) * (norm2 (y_k k))⁻¹
              ≤ (K₀ * Real.exp ((χ_z + η₀) * (k : ℝ))) * (K₀ * Real.exp ((χ_z + η₀) * (k : ℝ))) :=
                mul_le_mul (hK0 k).2.1 hy_inv (inv_nonneg.mpr hyk_pos.le) (by positivity)
            _ = K₀ ^ 2 * (Real.exp ((χ_z + η₀) * (k : ℝ)) * Real.exp ((χ_z + η₀) * (k : ℝ))) := by ring
            _ = K₀ ^ 2 * Real.exp ((2 * χ_z + 2 * η₀) * (k : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
        have h2 : c₀ / (C_ub * (norm2 (e_k k) / norm2 (y_k k))) ≤ norm2 (s_k k) * norm2 (y_k k) := by
          have := mul_le_mul_of_nonneg_right hsk_lb hyk_pos.le
          exact le_trans (le_of_eq (by field_simp [hCub_pos.ne', hek_pos.ne', hyk_pos.ne'])) this
        exact le_trans (div_le_div_of_nonneg_left hc₀.le (by positivity)
          ((mul_le_mul_of_nonneg_left h1 hCub_pos.le).trans_eq (by ring))) h2
      have hpos_den : 0 < 1 - Real.exp (-(χ_z + β_sh)) := by
        have : Real.exp (-(χ_z + β_sh)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχz_pos, hβsh]); linarith
      have hexp_s : Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (k : ℝ)) * Real.exp ((2 * χ_z + 2 * η₀) * (k : ℝ)) ≤
          Real.exp (-β_line * (k : ℝ)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have h1 : η₀ ≤ β_sh / 16 := min_le_right _ _
        have h2 : β_line ≤ β_sh / 16 := min_le_right _ _
        nlinarith only [h1, h2, hβsh, Nat.cast_nonneg (α := ℝ) k]
      calc |det2 (s_k k) (y_k k)| / (norm2 (s_k k) * norm2 (y_k k))
          ≤ (C_M * K₀ * C_s0 * Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (k : ℝ)) / (1 - Real.exp (-(χ_z + β_sh)))) /
              (c₀ / (C_ub * K₀ ^ 2 * Real.exp ((2 * χ_z + 2 * η₀) * (k : ℝ)))) :=
            div_le_div₀ (by positivity) hα_s (by positivity) hden_lb
        _ = (C_ub * K₀ ^ 3 * C_M * C_s0 / (c₀ * (1 - Real.exp (-(χ_z + β_sh))))) *
              (Real.exp (-(2 * χ_z + β_sh - 3 * η₀) * (k : ℝ)) * Real.exp ((2 * χ_z + 2 * η₀) * (k : ℝ))) := by
            field_simp [hc₀.ne', hpos_den.ne', hCub_pos.ne', hK0_pos.ne']
        _ ≤ C_line * Real.exp (-β_line * (k : ℝ)) :=
            mul_le_mul ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) hexp_s
              (by positivity) (by positivity)
    · -- Unstable line agreement
      rw [hunit_det (u_k k) (e_k k) _ _ (unitU_unitS_spec hwk_reg).1 (unitU_unitS_spec hzk_reg).1
        (cocycleStep_unitU_collinear hw 0 k) (cocycleStep_unitU_collinear hz 0 k) huk_pos hek_pos]
      have hβu := (hA_all hsh hshad k).2
      have hK0_pos : 0 < K₀ := by linarith only [hK0_ge1]
      have hsw : |det2 (u_k k) (e_k k)| = |det2 (e_k k) (u_k k)| := by
        rw [show det2 (u_k k) (e_k k) = -det2 (e_k k) (u_k k) by unfold det2; ring, abs_neg]
      rw [hsw]
      have hratio_y : (norm2 (y_k k))⁻¹ * Real.exp (-(χ_z - 2 * η₀) * (k : ℝ)) ≤ K₀ * Real.exp (3 * η₀ * (k : ℝ)) := by
        have hy_inv : (norm2 (y_k k))⁻¹ ≤ K₀ * Real.exp ((χ_z + η₀) * (k : ℝ)) := by
          have := inv_anti₀ (mul_pos (inv_pos.mpr hK0_pos) (Real.exp_pos _)) (hK0 k).2.2.1
          rw [mul_inv, inv_inv, ← Real.exp_neg] at this; exact this.trans_eq (by congr 2; ring)
        calc (norm2 (y_k k))⁻¹ * Real.exp (-(χ_z - 2 * η₀) * (k : ℝ))
            ≤ (K₀ * Real.exp ((χ_z + η₀) * (k : ℝ))) * Real.exp (-(χ_z - 2 * η₀) * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hy_inv (Real.exp_nonneg _)
          _ = K₀ * Real.exp (3 * η₀ * (k : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hexp_u : Real.exp (-(min (χ_z / 2) (β_sh / 4)) * (k : ℝ)) * Real.exp (3 * η₀ * (k : ℝ)) ≤
          Real.exp (-β_line * (k : ℝ)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have h1 : η₀ ≤ χ_z / 16 := min_le_left _ _
        have h2 : η₀ ≤ β_sh / 16 := min_le_right _ _
        have h3 : β_line ≤ χ_z / 4 := min_le_left _ _
        have h4 : β_line ≤ β_sh / 16 := min_le_right _ _
        rcases le_total (χ_z / 2) (β_sh / 4) with hm | hm
        · rw [min_eq_left hm]; nlinarith only [h1, h3, hχz_pos, Nat.cast_nonneg (α := ℝ) k]
        · rw [min_eq_right hm]; nlinarith only [h2, h4, hβsh, Nat.cast_nonneg (α := ℝ) k]
      calc |det2 (e_k k) (u_k k)| / (norm2 (u_k k) * norm2 (e_k k))
          ≤ |det2 (e_k k) (u_k k)| / ((c₀ / (C_s0 * Real.exp (-(χ_z - 2 * η₀) * (k : ℝ)))) * norm2 (e_k k)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (mul_le_mul_of_nonneg_right huk_lb hek_pos.le)
        _ = (C_s0 / c₀) * (|det2 (e_k k) (u_k k)| * (norm2 (y_k k) / norm2 (e_k k))) *
              ((norm2 (y_k k))⁻¹ * Real.exp (-(χ_z - 2 * η₀) * (k : ℝ))) := by
            field_simp [hc₀.ne', hCs0_pos.ne', hek_pos.ne', hyk_pos.ne']
        _ ≤ (C_s0 / c₀) * (C_βu * Real.exp (-(min (χ_z / 2) (β_sh / 4)) * (k : ℝ))) *
              (K₀ * Real.exp (3 * η₀ * (k : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hβu (by positivity)) hratio_y (by positivity) (by positivity)
        _ = (C_s0 * C_βu * K₀ / c₀) *
              (Real.exp (-(min (χ_z / 2) (β_sh / 4)) * (k : ℝ)) * Real.exp (3 * η₀ * (k : ℝ))) := by ring
        _ ≤ (C_s0 * C_βu * K₀ ^ 2 / c₀) * Real.exp (-β_line * (k : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith only [hK0_ge1]) (by positivity)) hc₀.le)
              hexp_u (by positivity) (by positivity)
        _ ≤ C_line * Real.exp (-β_line * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (Real.exp_nonneg _)
  · -- Part 2: Uniform angle & contraction bounds `(12)`
    intro ε hε hε_le
    set η : ℝ := ε / 4
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ min (χ_z / 8) (β_sh / 8) := by
      have h1 : ε ≤ χ_z / 4 := hε_le.trans (min_le_left _ _)
      have h2 : ε ≤ β_sh / 4 := hε_le.trans (min_le_right _ _)
      dsimp only [η]; exact le_min (by linarith only [h1, hχz_pos]) (by linarith only [h2, hβsh])
    obtain ⟨_, K_η, hKη_ge1, hKη⟩ := regular_unit_growth_bounds hz hη_pos
    obtain ⟨C_s, hCs_pos, hB⟩ := tail_stable_cutoff hz hCsh hβsh hη_pos hη_le
    set C_ε : ℝ := C_ub * C_s * K_η / c₀ + 1
    refine ⟨C_ε, by have := hKη_ge1; positivity, fun {w} hw hsh hshad hang => ?_⟩
    set u_k : ℕ → ℝ × ℝ := fun j => matApp (cocycleStep A d w 0 j) (unitU A d w)
    set s_k : ℕ → ℝ × ℝ := fun j => matApp (cocycleStep A d w 0 j) (unitS A d w)
    have hKη_pos : 0 < K_η := by linarith only [hKη_ge1]
    have hdet_us : ∀ j : ℕ, c₀ ≤ |det2 (u_k j) (s_k j)| := fun j => by
      dsimp only [u_k, s_k]; rw [det2_matApp_eq, cocycleStep_det_one, one_mul]; exact hang
    have huk_ub : ∀ j : ℕ, norm2 (u_k j) ≤ C_ub * K_η * Real.exp ((χ_z + η) * (j : ℝ)) := fun j =>
      (hA_all hsh hshad j).1.trans ((mul_le_mul_of_nonneg_left (hKη j).2.1 hCub_pos.le).trans_eq (by ring))
    have hsk_ub : ∀ j : ℕ, norm2 (s_k j) ≤ C_s * Real.exp (-(χ_z - 2 * η) * (j : ℝ)) := hB hw hsh hshad
    have hsk_lb : ∀ j : ℕ, c₀ / (C_ub * K_η) * Real.exp (-(χ_z + η) * (j : ℝ)) ≤ norm2 (s_k j) := fun j => by
      have h1 : c₀ ≤ (C_ub * K_η * Real.exp ((χ_z + η) * (j : ℝ))) * norm2 (s_k j) :=
        (hdet_us j).trans ((det2_le_norm2_mul _ _).trans (mul_le_mul_of_nonneg_right (huk_ub j) (norm2_nonneg' _)))
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos (inv_pos.mpr (mul_pos hCub_pos hKη_pos))
        (Real.exp_pos (-(χ_z + η) * (j : ℝ)))).le
      calc c₀ / (C_ub * K_η) * Real.exp (-(χ_z + η) * (j : ℝ))
          = (C_ub * K_η)⁻¹ * Real.exp (-(χ_z + η) * (j : ℝ)) * c₀ := by ring
        _ ≤ (C_ub * K_η)⁻¹ * Real.exp (-(χ_z + η) * (j : ℝ)) *
              ((C_ub * K_η * Real.exp ((χ_z + η) * (j : ℝ))) * norm2 (s_k j)) := h2
        _ = norm2 (s_k j) := by
            have he0 : Real.exp (-(χ_z + η) * (j : ℝ)) * Real.exp ((χ_z + η) * (j : ℝ)) = 1 := by
              rw [← Real.exp_add, show -(χ_z + η) * (j : ℝ) + (χ_z + η) * (j : ℝ) = 0 by ring, Real.exp_zero]
            calc _ = ((C_ub * K_η)⁻¹ * (C_ub * K_η)) * (Real.exp (-(χ_z + η) * (j : ℝ)) *
                    Real.exp ((χ_z + η) * (j : ℝ))) * norm2 (s_k j) := by ring
              _ = norm2 (s_k j) := by rw [inv_mul_cancel₀ (mul_pos hCub_pos hKη_pos).ne', he0, one_mul, one_mul]
    have huk_lb : ∀ j : ℕ, c₀ / C_s * Real.exp ((χ_z - 2 * η) * (j : ℝ)) ≤ norm2 (u_k j) := fun j => by
      have h1 : c₀ ≤ norm2 (u_k j) * (C_s * Real.exp (-(χ_z - 2 * η) * (j : ℝ))) :=
        (hdet_us j).trans ((det2_le_norm2_mul _ _).trans (mul_le_mul_of_nonneg_left (hsk_ub j) (norm2_nonneg' _)))
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos (inv_pos.mpr hCs_pos)
        (Real.exp_pos ((χ_z - 2 * η) * (j : ℝ)))).le
      calc c₀ / C_s * Real.exp ((χ_z - 2 * η) * (j : ℝ))
          = c₀ * (C_s⁻¹ * Real.exp ((χ_z - 2 * η) * (j : ℝ))) := by ring
        _ ≤ norm2 (u_k j) * (C_s * Real.exp (-(χ_z - 2 * η) * (j : ℝ))) *
              (C_s⁻¹ * Real.exp ((χ_z - 2 * η) * (j : ℝ))) := h2
        _ = norm2 (u_k j) := by
            have he0 : Real.exp (-(χ_z - 2 * η) * (j : ℝ)) * Real.exp ((χ_z - 2 * η) * (j : ℝ)) = 1 := by
              rw [← Real.exp_add, show -(χ_z - 2 * η) * (j : ℝ) + (χ_z - 2 * η) * (j : ℝ) = 0 by ring, Real.exp_zero]
            calc _ = norm2 (u_k j) * ((C_s * C_s⁻¹) * (Real.exp (-(χ_z - 2 * η) * (j : ℝ)) *
                    Real.exp ((χ_z - 2 * η) * (j : ℝ)))) := by ring
              _ = norm2 (u_k j) := by rw [mul_inv_cancel₀ hCs_pos.ne', he0, mul_one, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have hwk_reg := scheduleRegSet_orbitAt hw k
      have hu_pos : 0 < norm2 (u_k k) := lt_of_lt_of_le (by positivity) (huk_lb k)
      have hs_pos : 0 < norm2 (s_k k) := lt_of_lt_of_le (by positivity) (hsk_lb k)
      have hdet_unit : |det2 (unitU A d (orbitAt A d w k)) (unitS A d (orbitAt A d w k))| =
          |det2 (u_k k) (s_k k)| / (norm2 (u_k k) * norm2 (s_k k)) := by
        have hu1 := (unitU_unitS_spec hwk_reg).1; have hs1 := (unitU_unitS_spec hwk_reg).2.1
        have hu_ne : unitU A d (orbitAt A d w k) ≠ 0 := fun h0 => by rw [h0] at hu1; simp [norm2, normSq2] at hu1
        have hs_ne : unitS A d (orbitAt A d w k) ≠ 0 := fun h0 => by rw [h0] at hs1; simp [norm2, normSq2] at hs1
        obtain ⟨cu, hcu⟩ := exists_smul_of_det2_zero hu_ne (cocycleStep_unitU_collinear hw 0 k)
        obtain ⟨cs, hcs⟩ := exists_smul_of_det2_zero hs_ne (cocycleStep_unitS_collinear hw 0 k)
        rw [orbitAt_zero] at hcu hcs
        have hnu : norm2 (u_k k) = |cu| := by dsimp only [u_k]; rw [hcu, norm2_smul', hu1, mul_one]
        have hns : norm2 (s_k k) = |cs| := by dsimp only [s_k]; rw [hcs, norm2_smul', hs1, mul_one]
        have hcu_ne : |cu| ≠ 0 := by linarith only [hnu, hu_pos]
        have hcs_ne : |cs| ≠ 0 := by linarith only [hns, hs_pos]
        rw [hnu, hns]
        dsimp only [u_k, s_k]
        rw [hcu, hcs, show det2 (cu • _) (cs • _) = (cu * cs) * det2 _ _ by unfold det2; simp; ring,
          abs_mul, abs_mul]
        field_simp [hcu_ne, hcs_ne]
      rw [hdet_unit, inv_div]
      calc norm2 (u_k k) * norm2 (s_k k) / |det2 (u_k k) (s_k k)|
          ≤ (C_ub * K_η * Real.exp ((χ_z + η) * (k : ℝ))) * (C_s * Real.exp (-(χ_z - 2 * η) * (k : ℝ))) / c₀ :=
            div_le_div₀ (by positivity) (mul_le_mul (huk_ub k) (hsk_ub k) (norm2_nonneg' _) (by positivity))
              hc₀ (hdet_us k)
        _ = (C_ub * C_s * K_η / c₀) * (Real.exp ((χ_z + η) * (k : ℝ)) * Real.exp (-(χ_z - 2 * η) * (k : ℝ))) := by ring
        _ = (C_ub * C_s * K_η / c₀) * Real.exp (3 * η * (k : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
        _ ≤ C_ε * Real.exp (ε * (k : ℝ)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one)
              (Real.exp_le_exp.mpr (by dsimp only [η]; nlinarith only [hε, Nat.cast_nonneg (α := ℝ) k]))
              (Real.exp_nonneg _) (by positivity)
    · intro l k hlk
      have hsl_pos : 0 < norm2 (s_k l) := lt_of_lt_of_le (by positivity) (hsk_lb l)
      have hmul := cocycleStep_unitS_norm_mul hw 0 l k
      rw [orbitAt_zero] at hmul
      have heq : norm2 (matApp (cocycleStep A d w l k) (unitS A d (orbitAt A d w l))) =
          norm2 (s_k k) / norm2 (s_k l) := eq_div_of_mul_eq hsl_pos.ne' (by dsimp only [s_k]; linarith only [hmul])
      rw [heq]
      calc norm2 (s_k k) / norm2 (s_k l)
          ≤ (C_s * Real.exp (-(χ_z - 2 * η) * (k : ℝ))) / (c₀ / (C_ub * K_η) * Real.exp (-(χ_z + η) * (l : ℝ))) :=
            div_le_div₀ (by positivity) (hsk_ub k) (by positivity) (hsk_lb l)
        _ = (C_ub * C_s * K_η / c₀) * (Real.exp (-(χ_z - 2 * η) * (k : ℝ)) * (Real.exp (-(χ_z + η) * (l : ℝ)))⁻¹) := by
            field_simp [hc₀.ne', hCub_pos.ne', hKη_pos.ne']
        _ = (C_ub * C_s * K_η / c₀) * Real.exp (-(χ_z - 2 * η) * (k : ℝ) + (χ_z + η) * (l : ℝ)) := by
            rw [← Real.exp_neg, ← Real.exp_add]; congr 2; ring
        _ ≤ C_ε * Real.exp (ε * (l : ℝ) - (χ_z - ε) * ((k - l : ℕ) : ℝ)) := by
            refine mul_le_mul (le_add_of_nonneg_right zero_le_one) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
            rw [Nat.cast_sub hlk]
            have hkl : (0 : ℝ) ≤ (k : ℝ) - (l : ℝ) := sub_nonneg.mpr (by exact_mod_cast hlk)
            dsimp only [η]; nlinarith only [hε, hkl, Nat.cast_nonneg (α := ℝ) l]
    · intro j l hjl
      have hul_pos : 0 < norm2 (u_k l) := lt_of_lt_of_le (by positivity) (huk_lb l)
      have hmul := cocycleStep_unitU_norm_mul hw 0 l j
      rw [orbitAt_zero] at hmul
      have heq : norm2 (matApp (cocycleStep A d w l j) (unitU A d (orbitAt A d w l))) =
          norm2 (u_k j) / norm2 (u_k l) := eq_div_of_mul_eq hul_pos.ne' (by dsimp only [u_k]; linarith only [hmul])
      rw [heq]
      calc norm2 (u_k j) / norm2 (u_k l)
          ≤ (C_ub * K_η * Real.exp ((χ_z + η) * (j : ℝ))) / (c₀ / C_s * Real.exp ((χ_z - 2 * η) * (l : ℝ))) :=
            div_le_div₀ (by positivity) (huk_ub j) (by positivity) (huk_lb l)
        _ = (C_ub * C_s * K_η / c₀) * (Real.exp ((χ_z + η) * (j : ℝ)) * (Real.exp ((χ_z - 2 * η) * (l : ℝ)))⁻¹) := by
            field_simp [hc₀.ne', hCs_pos.ne']
        _ = (C_ub * C_s * K_η / c₀) * Real.exp ((χ_z + η) * (j : ℝ) - (χ_z - 2 * η) * (l : ℝ)) := by
            rw [← Real.exp_neg, ← Real.exp_add]; congr 2
        _ ≤ C_ε * Real.exp (ε * (l : ℝ) - (χ_z - ε) * ((l - j : ℕ) : ℝ)) := by
            refine mul_le_mul (le_add_of_nonneg_right zero_le_one) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
            rw [Nat.cast_sub hjl]
            have hlj : (0 : ℝ) ≤ (l : ℝ) - (j : ℝ) := sub_nonneg.mpr (by exact_mod_cast hjl)
            dsimp only [η]; nlinarith only [hε, hlj, Nat.cast_nonneg (α := ℝ) l]

/-- **Uniform Past-Tail Hyperbolic Line & Contraction Theorem**: `scheduleRev` corollary
of `future_tail_uniform_lines` for backward-shadowing regular orbits. -/
theorem past_tail_uniform_lines {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d)
    {C_sh β_sh c₀ : ℝ} (hCsh : 0 < C_sh) (hβsh : 0 < β_sh) (hc₀ : 0 < c₀) :
    ∃ (C_line β_line χ_z : ℝ), 0 < C_line ∧ 0 < β_line ∧ 0 < χ_z ∧
      (∀ {w : Fin d.period × RadianTorus}, w ∈ scheduleRegSet A d → w.1 = z.1 →
        (∀ k : ℕ, dist ((scheduleInvMap A d)^[k] w).2 ((scheduleInvMap A d)^[k] z).2 ≤
          C_sh * Real.exp (-β_sh * (k : ℝ))) →
        c₀ ≤ |det2 (unitU A d w) (unitS A d w)| →
        ∀ k : ℕ,
          |det2 (unitS A d (orbitAt A d w (-(k : ℤ)))) (unitS A d (orbitAt A d z (-(k : ℤ))))| ≤
            C_line * Real.exp (-β_line * (k : ℝ)) ∧
          |det2 (unitU A d (orbitAt A d w (-(k : ℤ)))) (unitU A d (orbitAt A d z (-(k : ℤ))))| ≤
            C_line * Real.exp (-β_line * (k : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ min (χ_z / 4) (β_sh / 4) →
        ∃ C_ε : ℝ, 0 < C_ε ∧
          ∀ {w : Fin d.period × RadianTorus}, w ∈ scheduleRegSet A d → w.1 = z.1 →
            (∀ k : ℕ, dist ((scheduleInvMap A d)^[k] w).2 ((scheduleInvMap A d)^[k] z).2 ≤
              C_sh * Real.exp (-β_sh * (k : ℝ))) →
            c₀ ≤ |det2 (unitU A d w) (unitS A d w)| →
            (∀ k : ℕ, |det2 (unitU A d (orbitAt A d w (-(k : ℤ)))) (unitS A d (orbitAt A d w (-(k : ℤ))))|⁻¹ ≤
              C_ε * Real.exp (ε * (k : ℝ))) ∧
            (∀ l j : ℕ, j ≤ l →
              norm2 (matApp (cocycleStep A d w (-(l : ℤ)) (-(j : ℤ))) (unitS A d (orbitAt A d w (-(l : ℤ))))) ≤
                C_ε * Real.exp (ε * (l : ℝ) - (χ_z - ε) * ((l - j : ℕ) : ℝ))) ∧
            (∀ j l : ℕ, j ≤ l →
              norm2 (matApp (cocycleStep A d w (-(j : ℤ)) (-(l : ℤ))) (unitU A d (orbitAt A d w (-(j : ℤ))))) ≤
                C_ε * Real.exp (ε * (j : ℝ) - (χ_z - ε) * ((l - j : ℕ) : ℝ)))) := by
  have hz_rev : scheduleRev d z ∈ scheduleRegSet A d := (mem_scheduleRegSet_scheduleRev_iff A d z).mpr hz
  obtain ⟨C_line, β_line, χ_z, hCl, hβl, hχz, hlines, hcon⟩ :=
    future_tail_uniform_lines hz_rev hCsh hβsh hc₀
  have hrev_eq_unitU : ∀ {x : Fin d.period × RadianTorus}, x ∈ scheduleRegSet A d →
      revLift (unitS A d x) = unitU A d (scheduleRev d x) ∨
      revLift (unitS A d x) = -unitU A d (scheduleRev d x) := fun {x} hx =>
    eq_or_eq_neg_of_unit_det2_zero
      (unitU_unitS_spec ((mem_scheduleRegSet_scheduleRev_iff A d x).mpr hx)).1
      (by rw [norm2_revLift]; exact (unitU_unitS_spec hx).2.1)
      (by rw [show det2 (unitU A d (scheduleRev d x)) (revLift (unitS A d x)) =
            -det2 (revLift (unitS A d x)) (unitU A d (scheduleRev d x)) by unfold det2; ring,
          unitU_scheduleRev_collinear hx, neg_zero])
  have hrev_eq_unitS : ∀ {x : Fin d.period × RadianTorus}, x ∈ scheduleRegSet A d →
      revLift (unitU A d x) = unitS A d (scheduleRev d x) ∨
      revLift (unitU A d x) = -unitS A d (scheduleRev d x) := fun {x} hx =>
    eq_or_eq_neg_of_unit_det2_zero
      (unitU_unitS_spec ((mem_scheduleRegSet_scheduleRev_iff A d x).mpr hx)).2.1
      (by rw [norm2_revLift]; exact (unitU_unitS_spec hx).1)
      (by rw [show det2 (unitS A d (scheduleRev d x)) (revLift (unitU A d x)) =
            -det2 (revLift (unitU A d x)) (unitS A d (scheduleRev d x)) by unfold det2; ring,
          unitS_scheduleRev_collinear hx, neg_zero])
  have habs_det_rev : ∀ {u₁ u₂ v₁ v₂ : ℝ × ℝ},
      (revLift u₁ = v₁ ∨ revLift u₁ = -v₁) → (revLift u₂ = v₂ ∨ revLift u₂ = -v₂) →
      |det2 u₁ u₂| = |det2 v₁ v₂| := fun {u₁ u₂ v₁ v₂} h1 h2 => by
    rw [← abs_neg, ← det2_revLift]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2, show det2 v₁ (-v₂) = -det2 v₁ v₂ by unfold det2; simp; ring, abs_neg]
    · rw [h1, h2, show det2 (-v₁) v₂ = -det2 v₁ v₂ by unfold det2; simp; ring, abs_neg]
    · rw [h1, h2, show det2 (-v₁) (-v₂) = det2 v₁ v₂ by unfold det2; simp]
  have hrev_sh : ∀ {w : Fin d.period × RadianTorus}, w.1 = z.1 → (scheduleRev d w).1 = (scheduleRev d z).1 :=
    fun {w} hsh => by simp [scheduleRev, hsh]
  have hrev_shad : ∀ {w : Fin d.period × RadianTorus},
      (∀ k : ℕ, dist ((scheduleInvMap A d)^[k] w).2 ((scheduleInvMap A d)^[k] z).2 ≤ C_sh * Real.exp (-β_sh * (k : ℝ))) →
      ∀ k : ℕ, dist ((scheduleMap A d)^[k] (scheduleRev d w)).2 ((scheduleMap A d)^[k] (scheduleRev d z)).2 ≤
        C_sh * Real.exp (-β_sh * (k : ℝ)) := fun {w} hshad k => by
    rw [scheduleMap_iterate_scheduleRev, scheduleMap_iterate_scheduleRev]
    have hswap : ∀ a b : Fin d.period × RadianTorus, dist (scheduleRev d a).2 (scheduleRev d b).2 = dist a.2 b.2 :=
      fun a b => by simp [scheduleRev, Prod.dist_eq, max_comm]
    rw [hswap]; exact hshad k
  have hrev_ang : ∀ {w : Fin d.period × RadianTorus}, w ∈ scheduleRegSet A d →
      |det2 (unitU A d (scheduleRev d w)) (unitS A d (scheduleRev d w))| = |det2 (unitU A d w) (unitS A d w)| :=
    fun {w} hw => by
      have := habs_det_rev (hrev_eq_unitS hw) (hrev_eq_unitU hw)
      rw [this, show det2 (unitS A d (scheduleRev d w)) (unitU A d (scheduleRev d w)) =
        -det2 (unitU A d (scheduleRev d w)) (unitS A d (scheduleRev d w)) by unfold det2; ring, abs_neg]
  refine ⟨C_line, β_line, χ_z, hCl, hβl, hχz, ?_, ?_⟩
  · intro w hw hsh hshad hang k
    have hw_rev := (mem_scheduleRegSet_scheduleRev_iff A d w).mpr hw
    have hres := hlines hw_rev (hrev_sh hsh) (hrev_shad hshad) (by rw [hrev_ang hw]; exact hang) k
    rw [orbitAt_scheduleRev, orbitAt_scheduleRev] at hres
    have hwk := scheduleRegSet_orbitAt hw (-(k : ℤ))
    have hzk := scheduleRegSet_orbitAt hz (-(k : ℤ))
    exact ⟨(habs_det_rev (hrev_eq_unitU hwk) (hrev_eq_unitU hzk)).trans_le hres.2,
      (habs_det_rev (hrev_eq_unitS hwk) (hrev_eq_unitS hzk)).trans_le hres.1⟩
  · intro ε hε hε_le
    obtain ⟨C_ε, hCε, hε_all⟩ := hcon ε hε hε_le
    refine ⟨C_ε, hCε, fun {w} hw hsh hshad hang => ?_⟩
    have hw_rev := (mem_scheduleRegSet_scheduleRev_iff A d w).mpr hw
    obtain ⟨hang_k, hst_k, hun_k⟩ := hε_all hw_rev (hrev_sh hsh) (hrev_shad hshad) (by rw [hrev_ang hw]; exact hang)
    refine ⟨fun k => ?_, fun l j hjl => ?_, fun j l hjl => ?_⟩
    · have hwk := scheduleRegSet_orbitAt hw (-(k : ℤ))
      have h1 := hang_k k; rw [orbitAt_scheduleRev] at h1
      rwa [hrev_ang hwk] at h1
    · have h1 := hun_k j l hjl
      rw [orbitAt_scheduleRev, cocycleStep_scheduleRev, matApp_mul_eq', matApp_mul_eq', matApp_J_rev, matApp_J_rev,
        norm2_revLift] at h1
      have hwl := scheduleRegSet_orbitAt hw (-(l : ℤ))
      rcases hrev_eq_unitU hwl with h | h
      · rw [← h, show revLift (revLift (unitS A d (orbitAt A d w (-(l : ℤ))))) =
          unitS A d (orbitAt A d w (-(l : ℤ))) by ext <;> simp [revLift]] at h1
        exact h1
      · have hneg : unitU A d (scheduleRev d (orbitAt A d w (-(l : ℤ)))) =
            -revLift (unitS A d (orbitAt A d w (-(l : ℤ)))) := by rw [← neg_eq_iff_eq_neg]; exact h.symm
        rw [hneg, show revLift (-revLift (unitS A d (orbitAt A d w (-(l : ℤ))))) =
          -(unitS A d (orbitAt A d w (-(l : ℤ)))) by ext <;> simp [revLift],
          show matApp _ (-(unitS A d _)) = -matApp _ (unitS A d _) by
            have := matApp_smul (cocycleStep A d w (-(l : ℤ)) (-(j : ℤ))) (-1 : ℝ) (unitS A d (orbitAt A d w (-(l : ℤ))))
            simpa using this,
          show norm2 (-matApp _ _) = norm2 (matApp _ _) by
            have := norm2_smul' (-1 : ℝ) (matApp (cocycleStep A d w (-(l : ℤ)) (-(j : ℤ))) (unitS A d (orbitAt A d w (-(l : ℤ)))))
            simpa using this] at h1
        exact h1
    · have h1 := hst_k j l hjl
      rw [orbitAt_scheduleRev, cocycleStep_scheduleRev, matApp_mul_eq', matApp_mul_eq', matApp_J_rev, matApp_J_rev,
        norm2_revLift] at h1
      have hwj := scheduleRegSet_orbitAt hw (-(j : ℤ))
      rcases hrev_eq_unitS hwj with h | h
      · rw [← h, show revLift (revLift (unitU A d (orbitAt A d w (-(j : ℤ))))) =
          unitU A d (orbitAt A d w (-(j : ℤ))) by ext <;> simp [revLift]] at h1
        exact h1
      · have hneg : unitS A d (scheduleRev d (orbitAt A d w (-(j : ℤ)))) =
            -revLift (unitU A d (orbitAt A d w (-(j : ℤ)))) := by rw [← neg_eq_iff_eq_neg]; exact h.symm
        rw [hneg, show revLift (-revLift (unitU A d (orbitAt A d w (-(j : ℤ))))) =
          -(unitU A d (orbitAt A d w (-(j : ℤ)))) by ext <;> simp [revLift],
          show matApp _ (-(unitU A d _)) = -matApp _ (unitU A d _) by
            have := matApp_smul (cocycleStep A d w (-(j : ℤ)) (-(l : ℤ))) (-1 : ℝ) (unitU A d (orbitAt A d w (-(j : ℤ))))
            simpa using this,
          show norm2 (-matApp _ _) = norm2 (matApp _ _) by
            have := norm2_smul' (-1 : ℝ) (matApp (cocycleStep A d w (-(j : ℤ)) (-(l : ℤ))) (unitU A d (orbitAt A d w (-(j : ℤ)))))
            simpa using this] at h1
        exact h1

end SmallParameterStandardMap.Rigidity.R09
