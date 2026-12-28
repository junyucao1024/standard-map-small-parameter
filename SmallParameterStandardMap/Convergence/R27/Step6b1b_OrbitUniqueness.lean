module

public import SmallParameterStandardMap.Convergence.R27.Step6b1b1_OrbitUniquenessCore
public import SmallParameterStandardMap.Convergence.R27.Step6a1_SectionAndRecenter

@[expose] public section

/-!
# R27 Step 6b1b (`R26` Limiting Curve & Recentering Identification)

Identifies the limiting shifted canonical curve and section representative with
`borelRecenter X_bar τ_*` from the `(6)` asymptotic match (`R26` L165–170).
-/

namespace SmallParameterStandardMap.R27.Step6

open Filter Set Metric Topology Finset
open scoped BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

/-! ## 3. Limiting canonical-curve & recentering identification (`R26` L165–170) -/

/-- **Main Limiting Identification Theorem (`R26` L165–170):**
Suppose `X_bar` and `X_lim` are regular crossings with the same label and phase `i₀`, and the
lifted orbit `z_lim j` and tangent `Y_lim j` of `X_lim` match `z_bar j + τ_* • Y_bar j` and
`Y_bar j` up to `O(L^{-1.697 j})` for `j ≥ J₀` (under bin bounds `C, L > 1`). Then:
1. `∀ s : ℝ, C_lim.Γ 0 s = C_bar.Γ 0 (τ_* + s)`,
2. `z_lim0 = C_bar.Γ 0 τ_*` and `X_lim.Y = deriv (C_bar.Γ 0) τ_*`,
3. `toLastGeOneSection X_lim = borelRecenter X_bar τ_*`. -/
theorem canonicalCurve_eq_recenter_of_asymptotic_match {γ : ℝ} (hR23 : RegularProfilesProp)
    {X_bar X_lim : LabeledCrossing γ} {χ_bar χ_lim : ℝ}
    (hlabel : X_lim.label = X_bar.label)
    (hphase : X_lim.point.1.val = X_bar.point.1.val)
    (hreg_bar : IsScheduleRegular X_bar.label.scale X_bar.label.schedule X_bar.point X_bar.E X_bar.Y χ_bar)
    (hreg_lim : IsScheduleRegular X_lim.label.scale X_lim.label.schedule X_lim.point X_lim.E X_lim.Y χ_lim)
    {z_lim0 : ℝ × ℝ} (hz_lim0 : radianLiftProj z_lim0 = X_lim.point.2)
    (C_bar : CanonicalStableCurve X_bar.label.scale X_bar.label.schedule X_bar.point.1.val
      (canonicalRadianLift X_bar.point.2) X_bar.E X_bar.Y X_bar.label.multiplier)
    (C_lim : CanonicalStableCurve X_bar.label.scale X_bar.label.schedule X_bar.point.1.val
      z_lim0 X_lim.E X_lim.Y X_bar.label.multiplier)
    {L C K τ_star : ℝ} {J₀ : ℕ} (hL : 1 < L) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hE_bar_bd : ∀ j : ℕ, norm2 (matApp (scheduleLiftDerivIter X_bar.label.scale X_bar.label.schedule
      X_bar.point.1.val j (canonicalRadianLift X_bar.point.2)) (X_bar.label.multiplier • X_bar.E)) ≤
      C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)))
    (hY_bar_bd : ∀ j : ℕ, norm2 (matApp (scheduleLiftDerivIter X_bar.label.scale X_bar.label.schedule
      X_bar.point.1.val j (canonicalRadianLift X_bar.point.2)) X_bar.Y) ≤
      C * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)))
    (hdisp_match : ∀ j : ℕ, J₀ ≤ j →
      norm2 ((scheduleLiftIter X_bar.label.scale X_bar.label.schedule X_bar.point.1.val j z_lim0 -
          scheduleLiftIter X_bar.label.scale X_bar.label.schedule X_bar.point.1.val j
            (canonicalRadianLift X_bar.point.2)) -
        τ_star • matApp (scheduleLiftDerivIter X_bar.label.scale X_bar.label.schedule
          X_bar.point.1.val j (canonicalRadianLift X_bar.point.2)) X_bar.Y) ≤
        K * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)))
    (hvel_match : ∀ j : ℕ, J₀ ≤ j →
      norm2 (matApp (scheduleLiftDerivIter X_bar.label.scale X_bar.label.schedule
          X_bar.point.1.val j z_lim0) X_lim.Y -
        matApp (scheduleLiftDerivIter X_bar.label.scale X_bar.label.schedule
          X_bar.point.1.val j (canonicalRadianLift X_bar.point.2)) X_bar.Y) ≤
        K * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ))) :
    (∀ s : ℝ, C_lim.Γ 0 s = C_bar.Γ 0 (τ_star + s)) ∧
    z_lim0 = C_bar.Γ 0 τ_star ∧
    X_lim.Y = deriv (C_bar.Γ 0) τ_star ∧
    toLastGeOneSection X_lim = borelRecenter X_bar τ_star := by
  let A := X_bar.label.scale
  let d := X_bar.label.schedule
  let i₀ := X_bar.point.1
  let d₀ := X_bar.label.multiplier
  let z_bar0 := canonicalRadianLift X_bar.point.2
  let E_bar0 : ℝ × ℝ := d₀ • X_bar.E
  let E_lim0 : ℝ × ℝ := d₀ • X_lim.E
  have hdet_bar0 : det2 E_bar0 X_bar.Y = 1 := by
    have h := X_bar.bracket_one
    unfold E_bar0 det2 at h ⊢; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith
  have hdet_lim0 : det2 E_lim0 X_lim.Y = 1 := by
    have h := X_lim.bracket_one; rw [hlabel] at h
    unfold E_lim0 det2; unfold det2 at h; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith
  have hreg_bar_ord : IsScheduleRegular A d (i₀, radianLiftProj z_bar0) E_bar0 X_bar.Y χ_bar := by
    have h0 := isScheduleRegular_heightShift (X := X_bar) hreg_bar 0
    -- Just scale `E_bar0 = d₀ • X_bar.E` (using `d₀ ≠ 0`)
    have hd₀_ne : d₀ ≠ 0 := X_bar.label.multiplier_ne_zero
    rcases hreg_bar with ⟨hχ, hdet, hEf, hYf, hEb, hYb⟩
    have hmat_smul : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : ℝ × ℝ),
        matApp M (c • v) = c • matApp M v := fun M c v => by ext <;> simp [matApp] <;> ring
    have hE_ne : X_bar.E ≠ 0 := fun h0 => hdet (by rw [h0]; simp [det2])
    have hcoc_ne : ∀ (R : (Fin d.period × RadianTorus) → (Fin d.period × RadianTorus))
        (DR : (Fin d.period × RadianTorus) → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ z, (DR z).det = 1) → ∀ n : ℕ,
        norm2 (matApp (cocycleProdGen R DR X_bar.point n) X_bar.E) ≠ 0 := fun R DR hDR n h0 => by
      have hdetM : ∀ m : ℕ, (cocycleProdGen R DR X_bar.point m).det = 1 := fun m => by
        induction m with
        | zero => simp [cocycleProdGen]
        | succ k ih => rw [cocycleProdGen, Matrix.det_mul, hDR, ih, one_mul]
      apply hE_ne
      let w := matApp (cocycleProdGen R DR X_bar.point n) X_bar.E
      have hw0 : w = (0, 0) := by
        have hsq : w.1 ^ 2 + w.2 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp h0
        exact Prod.ext (by nlinarith [sq_nonneg w.1, sq_nonneg w.2]) (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])
      have hu : IsUnit (cocycleProdGen R DR X_bar.point n).det := by rw [hdetM n]; exact isUnit_one
      have hinv := congrArg (matApp (cocycleProdGen R DR X_bar.point n)⁻¹) hw0
      rw [← matApp_mul_eq, Matrix.nonsing_inv_mul _ hu, matApp_one_eq] at hinv
      exact Prod.ext (by simpa [matApp] using congrArg Prod.fst hinv) (by simpa [matApp] using congrArg Prod.snd hinv)
    have hshift : ∀ {f : ℕ → ℝ × ℝ} {L₀ : ℝ}, (∀ n, norm2 (f n) ≠ 0) →
        Tendsto (fun n : ℕ => Real.log (norm2 (f n)) / (n : ℝ)) atTop (𝓝 L₀) →
        Tendsto (fun n : ℕ => Real.log (norm2 (d₀ • f n)) / (n : ℝ)) atTop (𝓝 L₀) := fun hne hL₀ => by
      have hsum := (tendsto_const_div_atTop_nhds_zero_nat (Real.log |d₀|)).add hL₀
      rw [zero_add] at hsum
      exact hsum.congr fun n => by rw [norm2_smul, Real.log_mul (abs_ne_zero.mpr hd₀_ne) (hne n), add_div]
    have hpt : (i₀, radianLiftProj z_bar0) = X_bar.point :=
      Prod.ext rfl (radianLiftProj_canonicalRadianLift _)
    rw [hpt]
    exact ⟨hχ, by rw [hdet_bar0]; exact one_ne_zero,
      by simpa [E_bar0, hmat_smul] using hshift (hcoc_ne _ _ (scheduleDerivMat_det _ _)) hEf, hYf,
      by simpa [E_bar0, hmat_smul] using hshift (hcoc_ne _ _ (scheduleInvDerivMat_det _ _)) hEb, hYb⟩
  have hreg_lim_ord : IsScheduleRegular A d (i₀, radianLiftProj z_lim0) E_lim0 X_lim.Y χ_lim := by
    have hreg_cast : IsScheduleRegular A d (i₀, radianLiftProj z_lim0) X_lim.E X_lim.Y χ_lim := by
      have hpt : ∀ (l : RigidityLabel γ) (hl : l = X_bar.label) (p : Fin l.schedule.period × RadianTorus)
          (hp1 : p.1.val = i₀.val) (hp2 : p.2 = radianLiftProj z_lim0),
          IsScheduleRegular l.scale l.schedule p X_lim.E X_lim.Y χ_lim →
          IsScheduleRegular A d (i₀, radianLiftProj z_lim0) X_lim.E X_lim.Y χ_lim := by
        intro l hl p hp1 hp2 hr; subst hl
        have hpeq : p = (i₀, radianLiftProj z_lim0) := Prod.ext (Fin.ext hp1) hp2
        rwa [← hpeq]
      exact hpt X_lim.label hlabel X_lim.point hphase hz_lim0.symm hreg_lim
    have hd₀_ne : d₀ ≠ 0 := X_bar.label.multiplier_ne_zero
    rcases hreg_cast with ⟨hχ, hdet, hEf, hYf, hEb, hYb⟩
    have hmat_smul : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : ℝ × ℝ),
        matApp M (c • v) = c • matApp M v := fun M c v => by ext <;> simp [matApp] <;> ring
    have hE_ne : X_lim.E ≠ 0 := fun h0 => hdet (by rw [h0]; simp [det2])
    have hcoc_ne : ∀ (R : (Fin d.period × RadianTorus) → (Fin d.period × RadianTorus))
        (DR : (Fin d.period × RadianTorus) → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ z, (DR z).det = 1) → ∀ n : ℕ,
        norm2 (matApp (cocycleProdGen R DR (i₀, radianLiftProj z_lim0) n) X_lim.E) ≠ 0 := fun R DR hDR n h0 => by
      have hdetM : ∀ m : ℕ, (cocycleProdGen R DR (i₀, radianLiftProj z_lim0) m).det = 1 := fun m => by
        induction m with
        | zero => simp [cocycleProdGen]
        | succ k ih => rw [cocycleProdGen, Matrix.det_mul, hDR, ih, one_mul]
      apply hE_ne
      let w := matApp (cocycleProdGen R DR (i₀, radianLiftProj z_lim0) n) X_lim.E
      have hw0 : w = (0, 0) := by
        have hsq : w.1 ^ 2 + w.2 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp h0
        exact Prod.ext (by nlinarith [sq_nonneg w.1, sq_nonneg w.2]) (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])
      have hu : IsUnit (cocycleProdGen R DR (i₀, radianLiftProj z_lim0) n).det := by rw [hdetM n]; exact isUnit_one
      have hinv := congrArg (matApp (cocycleProdGen R DR (i₀, radianLiftProj z_lim0) n)⁻¹) hw0
      rw [← matApp_mul_eq, Matrix.nonsing_inv_mul _ hu, matApp_one_eq] at hinv
      exact Prod.ext (by simpa [matApp] using congrArg Prod.fst hinv) (by simpa [matApp] using congrArg Prod.snd hinv)
    have hshift : ∀ {f : ℕ → ℝ × ℝ} {L₀ : ℝ}, (∀ n, norm2 (f n) ≠ 0) →
        Tendsto (fun n : ℕ => Real.log (norm2 (f n)) / (n : ℝ)) atTop (𝓝 L₀) →
        Tendsto (fun n : ℕ => Real.log (norm2 (d₀ • f n)) / (n : ℝ)) atTop (𝓝 L₀) := fun hne hL₀ => by
      have hsum := (tendsto_const_div_atTop_nhds_zero_nat (Real.log |d₀|)).add hL₀
      rw [zero_add] at hsum
      exact hsum.congr fun n => by rw [norm2_smul, Real.log_mul (abs_ne_zero.mpr hd₀_ne) (hne n), add_div]
    exact ⟨hχ, by rw [hdet_lim0]; exact one_ne_zero,
      by simpa [E_lim0, hmat_smul] using hshift (hcoc_ne _ _ (scheduleDerivMat_det _ _)) hEf, hYf,
      by simpa [E_lim0, hmat_smul] using hshift (hcoc_ne _ _ (scheduleInvDerivMat_det _ _)) hEb, hYb⟩
  let z_bar : ℕ → ℝ × ℝ := fun j => scheduleLiftIter A d i₀.val j z_bar0
  let z_lim : ℕ → ℝ × ℝ := fun j => scheduleLiftIter A d i₀.val j z_lim0
  let E_bar : ℕ → ℝ × ℝ := fun j => matApp (scheduleLiftDerivIter A d i₀.val j z_bar0) E_bar0
  let Y_bar : ℕ → ℝ × ℝ := fun j => matApp (scheduleLiftDerivIter A d i₀.val j z_bar0) X_bar.Y
  let E_lim : ℕ → ℝ × ℝ := fun j => matApp (scheduleLiftDerivIter A d i₀.val j z_lim0) E_lim0
  let Y_lim : ℕ → ℝ × ℝ := fun j => matApp (scheduleLiftDerivIter A d i₀.val j z_lim0) X_lim.Y
  have hdet_bar : ∀ j, det2 (E_bar j) (Y_bar j) = 1 := fun j => by
    induction j with
    | zero => simpa [E_bar, Y_bar, scheduleLiftDerivIter, matApp_one_eq] using hdet_bar0
    | succ m ih =>
        change det2 (matApp (scheduleLiftDeriv A d _ _ * _) E_bar0) (matApp (scheduleLiftDeriv A d _ _ * _) X_bar.Y) = 1
        rw [matApp_mul_eq, matApp_mul_eq, det2_matApp_sl2 _ (scheduleLiftDeriv_det _ _ _ _)]; exact ih
  have hdet_lim : ∀ j, det2 (E_lim j) (Y_lim j) = 1 := fun j => by
    induction j with
    | zero => simpa [E_lim, Y_lim, scheduleLiftDerivIter, matApp_one_eq] using hdet_lim0
    | succ m ih =>
        change det2 (matApp (scheduleLiftDeriv A d _ _ * _) E_lim0) (matApp (scheduleLiftDeriv A d _ _ * _) X_lim.Y) = 1
        rw [matApp_mul_eq, matApp_mul_eq, det2_matApp_sl2 _ (scheduleLiftDeriv_det _ _ _ _)]; exact ih
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hlogL : 0 < Real.log L := Real.log_pos hL
  -- Pairings against `E_bar j`
  have hpair_z : Tendsto (fun j : ℕ => det2 (E_bar j) (z_lim j - z_bar j)) atTop (𝓝 τ_star) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht : Tendsto (fun j : ℕ => (C * K) * L ^ (-(695 / 1000 : ℝ) * (j : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => (L ^ (-(695 / 1000 : ℝ))) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos hLpos _).le
          (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))
      have h2 := h1.const_mul (C * K); rw [mul_zero] at h2
      exact h2.congr fun j => by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    filter_upwards [eventually_ge_atTop J₀, ht.eventually (Iio_mem_nhds hε)] with j hj hlt
    rw [Real.dist_eq]
    have heq : det2 (E_bar j) (z_lim j - z_bar j) - τ_star =
        det2 (E_bar j) ((z_lim j - z_bar j) - τ_star • Y_bar j) := by
      have h1 : det2 (E_bar j) (τ_star • Y_bar j) = τ_star := by
        have h2 := hdet_bar j; unfold det2 at h2 ⊢; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linear_combination τ_star * h2
      conv_lhs => rw [← h1]
      unfold det2; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [heq]
    calc |det2 (E_bar j) ((z_lim j - z_bar j) - τ_star • Y_bar j)|
        ≤ norm2 (E_bar j) * norm2 ((z_lim j - z_bar j) - τ_star • Y_bar j) := abs_det2_le _ _
      _ ≤ (C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ))) * (K * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ))) :=
          mul_le_mul (hE_bar_bd j) (hdisp_match j hj) (norm2_nonneg _) (by positivity)
      _ = (C * K) * L ^ (-(695 / 1000 : ℝ) * (j : ℝ)) := by
          rw [show -(695 / 1000 : ℝ) * (j : ℝ) = (1002 / 1000 : ℝ) * (j : ℝ) + -(1697 / 1000 : ℝ) * (j : ℝ) by ring,
            Real.rpow_add hLpos]; ring
      _ < ε := hlt
  have hpair_Y : Tendsto (fun j : ℕ => det2 (E_bar j) (Y_lim j)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht : Tendsto (fun j : ℕ => (C * K) * L ^ (-(695 / 1000 : ℝ) * (j : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => (L ^ (-(695 / 1000 : ℝ))) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos hLpos _).le
          (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))
      have h2 := h1.const_mul (C * K); rw [mul_zero] at h2
      exact h2.congr fun j => by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    filter_upwards [eventually_ge_atTop J₀, ht.eventually (Iio_mem_nhds hε)] with j hj hlt
    rw [Real.dist_eq]
    have heq : det2 (E_bar j) (Y_lim j) - 1 = det2 (E_bar j) (Y_lim j - Y_bar j) := by
      rw [← hdet_bar j]; unfold det2; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [heq]
    calc |det2 (E_bar j) (Y_lim j - Y_bar j)| ≤ norm2 (E_bar j) * norm2 (Y_lim j - Y_bar j) := abs_det2_le _ _
      _ ≤ (C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ))) * (K * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ))) :=
          mul_le_mul (hE_bar_bd j) (hvel_match j hj) (norm2_nonneg _) (by positivity)
      _ = (C * K) * L ^ (-(695 / 1000 : ℝ) * (j : ℝ)) := by
          rw [show -(695 / 1000 : ℝ) * (j : ℝ) = (1002 / 1000 : ℝ) * (j : ℝ) + -(1697 / 1000 : ℝ) * (j : ℝ) by ring,
            Real.rpow_add hLpos]; ring
      _ < ε := hlt
  -- Exponential decay of `z_lim j - z_bar j`
  have hz_lim_dec : ∃ c > 0, ∃ K₁ ≥ 0, ∀ j : ℕ, norm2 (z_lim j - z_bar j) ≤ K₁ * Real.exp (-c * (j : ℝ)) := by
    let c₀ : ℝ := (999 / 1000 : ℝ) * Real.log L
    have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
    let K_init : ℝ := (|τ_star| * C + K) + ∑ j ∈ Finset.range J₀, norm2 (z_lim j - z_bar j) * Real.exp (c₀ * (j : ℝ))
    refine ⟨c₀, hc₀, K_init,
      add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hC) hK)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (norm2_nonneg _) (Real.exp_pos _).le), fun j => ?_⟩
    by_cases hj : J₀ ≤ j
    · have h1 : norm2 (z_lim j - z_bar j) ≤ (|τ_star| * C + K) * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) := by
        have htri : norm2 (z_lim j - z_bar j) ≤ norm2 ((z_lim j - z_bar j) - τ_star • Y_bar j) +
            norm2 (τ_star • Y_bar j) := by
          simpa [sub_add_cancel] using norm2_add_le ((z_lim j - z_bar j) - τ_star • Y_bar j) (τ_star • Y_bar j)
        have hY : norm2 (τ_star • Y_bar j) ≤ (|τ_star| * C) * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) := by
          rw [norm2_smul]; exact (mul_le_mul_of_nonneg_left (hY_bar_bd j) (abs_nonneg _)).trans_eq (by ring)
        have hL_le : L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) ≤ L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
        have hD : norm2 ((z_lim j - z_bar j) - τ_star • Y_bar j) ≤ K * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) :=
          (hdisp_match j hj).trans (mul_le_mul_of_nonneg_left hL_le hK)
        linarith
      have hrew : L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) = Real.exp (-c₀ * (j : ℝ)) := by
        rw [Real.rpow_def_of_pos hLpos]; congr 1; dsimp [c₀]; ring
      rw [hrew] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have hsum_nn := Finset.sum_nonneg (s := Finset.range J₀) (f := fun k => norm2 (z_lim k - z_bar k) * Real.exp (c₀ * (k : ℝ)))
        (fun _ _ => mul_nonneg (norm2_nonneg _) (Real.exp_pos _).le)
      dsimp [K_init]; linarith
    · push Not at hj
      have hle : norm2 (z_lim j - z_bar j) * Real.exp (c₀ * (j : ℝ)) ≤ K_init := by
        have h1 := Finset.single_le_sum (f := fun k => norm2 (z_lim k - z_bar k) * Real.exp (c₀ * (k : ℝ)))
          (fun _ _ => mul_nonneg (norm2_nonneg _) (Real.exp_pos _).le) (Finset.mem_range.mpr hj)
        dsimp [K_init]; linarith [mul_nonneg (abs_nonneg τ_star) hC]
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-c₀ * (j : ℝ))).le
      rwa [mul_assoc, ← Real.exp_add, show c₀ * (j : ℝ) + -c₀ * (j : ℝ) = 0 by ring, Real.exp_zero, mul_one] at hmul
  -- Show `∀ s : ℝ, C_lim.Γ 0 s = C_bar.Γ 0 (τ_star + s)` via `E_bar j = a_j • E_lim j + b_j • Y_lim j`
  let η : ℝ := min χ_bar χ_lim / 10
  have hη : 0 < η := by dsimp [η]; have := hreg_bar_ord.1; have := hreg_lim_ord.1; positivity
  have hη_bar : η < χ_bar := by dsimp [η]; have := min_le_left χ_bar χ_lim; have := hreg_bar_ord.1; linarith
  have hη_lim : η < χ_lim := by dsimp [η]; have := min_le_right χ_bar χ_lim; have := hreg_lim_ord.1; linarith
  obtain ⟨C_b, hCb1, hEb_exp, _⟩ := exists_exp_bounds_of_regular hreg_bar_ord hη
  obtain ⟨C_l, hCl1, hEl_exp, hYl_exp⟩ := exists_exp_bounds_of_regular hreg_lim_ord hη
  -- Bootstrap `z_lim j - z_bar j` to `exp (-(χ_bar - η) j)`
  obtain ⟨B_z, hBz_nn, hBz⟩ : ∃ B ≥ 0, ∀ k, |det2 (E_bar k) (z_lim k - z_bar k)| ≤ B := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hpair_z 1 zero_lt_one)
    refine ⟨(|τ_star| + 1) + ∑ k ∈ Finset.range N, |det2 (E_bar k) (z_lim k - z_bar k)|, by positivity, fun k => ?_⟩
    by_cases hk : N ≤ k
    · have h1 := hN k hk; rw [Real.dist_eq] at h1
      have h2 := abs_sub_abs_le_abs_sub (det2 (E_bar k) (z_lim k - z_bar k)) τ_star
      linarith [Finset.sum_nonneg (s := Finset.range N) (f := fun m => |det2 (E_bar m) (z_lim m - z_bar m)|) (fun _ _ => abs_nonneg _)]
    · push Not at hk
      linarith [Finset.single_le_sum (f := fun m => |det2 (E_bar m) (z_lim m - z_bar m)|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk), abs_nonneg τ_star]
  obtain ⟨c_z, hcz, K_z0, hKz0, hdz⟩ := hz_lim_dec
  obtain ⟨K_z, hKz_nn, hz_boot⟩ := orbit_exp_decay_bootstrap hreg_bar_ord hdet_bar0
    (fun _ => rfl) hcz hKz0 hBz_nn hdz hBz hη hη_bar
  -- Bound `|b_j| = |det2 (E_lim j) (E_bar j)| ≤ C_B * exp ((χ_lim + 3 η) j)`
  let b_seq : ℕ → ℝ := fun j => det2 (E_lim j) (E_bar j)
  have hb_step : ∀ k : ℕ, |b_seq (k + 1) - b_seq k| ≤
      (|A| * scheduleEntryBound d * C_l * C_b * K_z * Real.exp (χ_lim + η)) *
        Real.exp ((χ_lim + 3 * η) * (k : ℝ)) := fun k => by
    let M_b := scheduleLiftDeriv A d ((i₀.val : ℤ) + (k : ℤ)) (z_bar k)
    let M_l := scheduleLiftDeriv A d ((i₀.val : ℤ) + (k : ℤ)) (z_lim k)
    have hdiff : b_seq (k + 1) - b_seq k = det2 (E_lim (k + 1)) (matApp (M_b - M_l) (E_bar k)) := by
      have hE1_b : E_bar (k + 1) = matApp M_b (E_bar k) := by
        change matApp (M_b * scheduleLiftDerivIter A d i₀.val k z_bar0) E_bar0 = _; rw [matApp_mul_eq]
      have hE1_l : E_lim (k + 1) = matApp M_l (E_lim k) := by
        change matApp (M_l * scheduleLiftDerivIter A d i₀.val k z_lim0) E_lim0 = _; rw [matApp_mul_eq]
      have hlin : det2 (E_lim (k + 1)) (matApp M_l (E_bar k)) = b_seq k := by
        rw [hE1_l, det2_matApp_sl2 M_l (scheduleLiftDeriv_det _ _ _ _)]
      have hsub : matApp (M_b - M_l) (E_bar k) = E_bar (k + 1) - matApp M_l (E_bar k) := by
        rw [hE1_b]; ext <;> simp [matApp] <;> ring
      rw [hsub, ← hlin]; unfold b_seq det2; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [hdiff]
    have hMdiff : norm2 (matApp (M_b - M_l) (E_bar k)) ≤
        |A| * scheduleEntryBound d * norm2 (z_lim k - z_bar k) * norm2 (E_bar k) := by
      have hv2 : (matApp (M_b - M_l) (E_bar k)).2 = 0 := by
        simp [M_b, M_l, scheduleLiftDeriv, matApp]
      have hv1 : (matApp (M_b - M_l) (E_bar k)).1 =
          A * d.entry ((i₀.val : ℤ) + (k : ℤ)).natAbs * (Real.cos (z_bar k).1 - Real.cos (z_lim k).1) * (E_bar k).1 := by
        simp only [M_b, M_l, scheduleLiftDeriv, matApp, Matrix.sub_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
      have hnorm : norm2 (matApp (M_b - M_l) (E_bar k)) = |(matApp (M_b - M_l) (E_bar k)).1| := by
        rw [show matApp (M_b - M_l) (E_bar k) = ((matApp (M_b - M_l) (E_bar k)).1, 0) from Prod.ext rfl hv2,
          norm2_mk_zero_right]
      rw [hnorm, hv1, abs_mul, abs_mul, abs_mul]
      have hcos : |Real.cos (z_bar k).1 - Real.cos (z_lim k).1| ≤ norm2 (z_lim k - z_bar k) := by
        rw [abs_sub_comm]; exact (abs_cos_sub_cos_le _ _).trans (abs_fst_le_norm2 (z_lim k - z_bar k))
      have hd_le := sineSchedule_entry_abs_le d ((i₀.val : ℤ) + (k : ℤ)).natAbs
      have hE1 := abs_fst_le_norm2 (E_bar k)
      have h1 : |A| * |d.entry ((i₀.val : ℤ) + (k : ℤ)).natAbs| ≤ |A| * scheduleEntryBound d :=
        mul_le_mul_of_nonneg_left hd_le (abs_nonneg A)
      have h2 := mul_le_mul h1 hcos (abs_nonneg _) (mul_nonneg (abs_nonneg A) (scheduleEntryBound_nonneg d))
      exact mul_le_mul h2 hE1 (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg A) (scheduleEntryBound_nonneg d)) (norm2_nonneg _))
    have hEl1 : norm2 (E_lim (k + 1)) ≤ C_l * Real.exp (χ_lim + η) * Real.exp ((χ_lim + η) * (k : ℝ)) := by
      refine (hEl_exp (k + 1)).trans_eq ?_; push_cast; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hMprod : norm2 (matApp (M_b - M_l) (E_bar k)) ≤
        |A| * scheduleEntryBound d * K_z * C_b * Real.exp ((2 * η) * (k : ℝ)) := by
      refine hMdiff.trans ?_
      have h1 : norm2 (z_lim k - z_bar k) * norm2 (E_bar k) ≤
          K_z * C_b * Real.exp ((2 * η) * (k : ℝ)) := by
        calc _ ≤ (K_z * Real.exp (-(χ_bar - η) * (k : ℝ))) * (C_b * Real.exp ((χ_bar + η) * (k : ℝ))) :=
              mul_le_mul (hz_boot k) (hEb_exp k) (norm2_nonneg _) (by positivity)
          _ = K_z * C_b * Real.exp ((2 * η) * (k : ℝ)) := by
              rw [show (2 * η) * (k : ℝ) = -(χ_bar - η) * (k : ℝ) + (χ_bar + η) * (k : ℝ) by ring,
                Real.exp_add]; ring
      rw [mul_assoc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (scheduleEntryBound_nonneg d)) (abs_nonneg A)).trans_eq (by ring)
    calc |det2 (E_lim (k + 1)) (matApp (M_b - M_l) (E_bar k))|
        ≤ norm2 (E_lim (k + 1)) * norm2 (matApp (M_b - M_l) (E_bar k)) := abs_det2_le _ _
      _ ≤ (C_l * Real.exp (χ_lim + η) * Real.exp ((χ_lim + η) * (k : ℝ))) *
          (|A| * scheduleEntryBound d * K_z * C_b * Real.exp ((2 * η) * (k : ℝ))) :=
          mul_le_mul hEl1 hMprod (norm2_nonneg _) (by positivity)
      _ = _ := by
          have hexp : Real.exp ((χ_lim + η) * (k : ℝ)) * Real.exp ((2 * η) * (k : ℝ)) =
              Real.exp ((χ_lim + 3 * η) * (k : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (C_l * Real.exp (χ_lim + η) * Real.exp ((χ_lim + η) * (k : ℝ))) *
                (|A| * scheduleEntryBound d * K_z * C_b * Real.exp ((2 * η) * (k : ℝ)))
              = (|A| * scheduleEntryBound d * C_l * C_b * K_z * Real.exp (χ_lim + η)) *
                  (Real.exp ((χ_lim + η) * (k : ℝ)) * Real.exp ((2 * η) * (k : ℝ))) := by ring
            _ = _ := by rw [hexp]
  let C_bstep : ℝ := |A| * scheduleEntryBound d * C_l * C_b * K_z * Real.exp (χ_lim + η)
  have hCbstep_nn : 0 ≤ C_bstep := by dsimp [C_bstep]; have := scheduleEntryBound_nonneg d; positivity
  let C_B : ℝ := |b_seq 0| + C_bstep / (Real.exp (χ_lim + 3 * η) - 1)
  have hb_bd : ∀ j : ℕ, |b_seq j| ≤ C_B * Real.exp ((χ_lim + 3 * η) * (j : ℝ)) := fun j => by
    have hgt1 : 1 < Real.exp (χ_lim + 3 * η) := Real.one_lt_exp_iff.mpr (by have := hreg_lim_ord.1; linarith)
    have htel : b_seq j = b_seq 0 + ∑ k ∈ Finset.range j, (b_seq (k + 1) - b_seq k) := by
      induction j with | zero => simp | succ m ih => rw [Finset.sum_range_succ]; linarith
    have hsum_le : ∑ k ∈ Finset.range j, Real.exp ((χ_lim + 3 * η) * (k : ℝ)) ≤
        Real.exp ((χ_lim + 3 * η) * (j : ℝ)) / (Real.exp (χ_lim + 3 * η) - 1) := by
      have hpow : ∀ k : ℕ, Real.exp ((χ_lim + 3 * η) * (k : ℝ)) = (Real.exp (χ_lim + 3 * η)) ^ k := fun k => by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      simp_rw [hpow]
      rw [geom_sum_eq hgt1.ne']
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hgt1).le
      rw [← hpow j]; linarith
    calc |b_seq j| ≤ |b_seq 0| + ∑ k ∈ Finset.range j, |b_seq (k + 1) - b_seq k| := by
          rw [htel]; exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ |b_seq 0| + ∑ k ∈ Finset.range j, C_bstep * Real.exp ((χ_lim + 3 * η) * (k : ℝ)) :=
          add_le_add le_rfl (Finset.sum_le_sum fun k _ => hb_step k)
      _ = |b_seq 0| + C_bstep * ∑ k ∈ Finset.range j, Real.exp ((χ_lim + 3 * η) * (k : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ |b_seq 0| * Real.exp ((χ_lim + 3 * η) * (j : ℝ)) +
          C_bstep * (Real.exp ((χ_lim + 3 * η) * (j : ℝ)) / (Real.exp (χ_lim + 3 * η) - 1)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsum_le hCbstep_nn)
          have h1 : 1 ≤ Real.exp ((χ_lim + 3 * η) * (j : ℝ)) :=
            Real.one_le_exp (mul_nonneg (by have := hreg_lim_ord.1; linarith) (Nat.cast_nonneg j))
          nlinarith [abs_nonneg (b_seq 0)]
      _ = C_B * Real.exp ((χ_lim + 3 * η) * (j : ℝ)) := by dsimp [C_B]; ring
  -- Now identify `C_lim.Γ 0 s = C_bar.Γ 0 (τ_star + s)` for EVERY `s : ℝ`!
  have hcurve_eq : ∀ s : ℝ, C_lim.Γ 0 s = C_bar.Γ 0 (τ_star + s) := fun s => by
    let u_s : ℕ → ℝ × ℝ := fun j => C_lim.Γ (j : ℤ) s
    let v_s : ℕ → ℝ × ℝ := fun j => C_bar.Γ (j : ℤ) (τ_star + s)
    have hu_orb : ∀ k : ℕ, u_s (k + 1) = scheduleLift A d ((i₀.val : ℤ) + (k : ℤ)) (u_s k) := fun k => by
      simpa [u_s, Nat.cast_add, Nat.cast_one] using C_lim.transport (k : ℤ) s
    have hv_orb : ∀ k : ℕ, v_s (k + 1) = scheduleLift A d ((i₀.val : ℤ) + (k : ℤ)) (v_s k) := fun k => by
      simpa [v_s, Nat.cast_add, Nat.cast_one] using C_bar.transport (k : ℤ) (τ_star + s)
    have hnorm_lim : Tendsto (fun j : ℕ => det2 (E_lim j) (u_s j - z_lim j)) atTop (𝓝 s) := by
      refine (C_lim.normalization s).congr fun j => ?_
      have hms : matApp (scheduleLiftDerivIter A d i₀.val j z_lim0) (d₀ • X_lim.E) =
          d₀ • matApp (scheduleLiftDerivIter A d i₀.val j z_lim0) X_lim.E := by
        ext <;> simp [matApp] <;> ring
      dsimp only [E_lim, E_lim0, u_s, z_lim]; rw [hms]
      unfold det2; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hnorm_bar : Tendsto (fun j : ℕ => det2 (E_bar j) (v_s j - z_bar j)) atTop (𝓝 (τ_star + s)) := by
      refine (C_bar.normalization (τ_star + s)).congr fun j => ?_
      have hms : matApp (scheduleLiftDerivIter A d i₀.val j z_bar0) (d₀ • X_bar.E) =
          d₀ • matApp (scheduleLiftDerivIter A d i₀.val j z_bar0) X_bar.E := by
        ext <;> simp [matApp] <;> ring
      dsimp only [E_bar, E_bar0, v_s, z_bar]; rw [hms]
      unfold det2; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    -- Bootstrap `u_s j - z_lim j` to `exp (-(χ_lim - η) j)`
    obtain ⟨c_s, hcs, K_s0, hKs0⟩ := C_lim.decay s
    obtain ⟨B_s, hBs_nn, hBs⟩ : ∃ B ≥ 0, ∀ k, |det2 (E_lim k) (u_s k - z_lim k)| ≤ B := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hnorm_lim 1 zero_lt_one)
      refine ⟨(|s| + 1) + ∑ k ∈ Finset.range N, |det2 (E_lim k) (u_s k - z_lim k)|, by positivity, fun k => ?_⟩
      by_cases hk : N ≤ k
      · have h1 := hN k hk; rw [Real.dist_eq] at h1
        linarith [abs_sub_abs_le_abs_sub (det2 (E_lim k) (u_s k - z_lim k)) s,
          Finset.sum_nonneg (s := Finset.range N) (f := fun m => |det2 (E_lim m) (u_s m - z_lim m)|) (fun _ _ => abs_nonneg _)]
      · push Not at hk
        linarith [Finset.single_le_sum (f := fun m => |det2 (E_lim m) (u_s m - z_lim m)|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk), abs_nonneg s]
    have hKs0_nn : 0 ≤ max K_s0 0 := le_max_right _ _
    obtain ⟨K_s, hKs_nn, hus_boot⟩ := orbit_exp_decay_bootstrap hreg_lim_ord hdet_lim0 hu_orb hcs hKs0_nn hBs_nn
      (fun k => (hKs0 k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) hBs hη hη_lim
    -- Compute `det2 (E_bar j) (u_s j - z_lim j) → s` via `E_bar j = a_j • E_lim j + b_j • Y_lim j`
    have hpair_us_lim : Tendsto (fun j : ℕ => det2 (E_bar j) (u_s j - z_lim j)) atTop (𝓝 s) := by
      have hexp_E : ∀ j, E_bar j = det2 (E_bar j) (Y_lim j) • E_lim j + b_seq j • Y_lim j := fun j =>
        basis_expand_of_det2_eq_one (hdet_lim j) (E_bar j)
      have hdecomp : ∀ j, det2 (E_bar j) (u_s j - z_lim j) =
          det2 (E_bar j) (Y_lim j) * det2 (E_lim j) (u_s j - z_lim j) +
          b_seq j * det2 (Y_lim j) (u_s j - z_lim j) := fun j => by
        conv_lhs => rw [hexp_E j]
        unfold det2; dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      simp_rw [hdecomp]
      have htail0 : Tendsto (fun j : ℕ => b_seq j * det2 (Y_lim j) (u_s j - z_lim j)) atTop (𝓝 0) := by
        have hpos : 0 < χ_lim - 5 * η := by dsimp [η]; have := min_le_right χ_bar χ_lim; have := hreg_lim_ord.1; linarith
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero (g := fun j : ℕ => (|C_B| * C_l * K_s) * Real.exp (-(χ_lim - 5 * η) * (j : ℝ)))
            (fun _ => norm_nonneg _) (fun j => ?_) ?_)
        · rw [Real.norm_eq_abs, abs_mul]
          have hCB_le : |b_seq j| ≤ |C_B| * Real.exp ((χ_lim + 3 * η) * (j : ℝ)) :=
            (hb_bd j).trans (mul_le_mul_of_nonneg_right (le_abs_self C_B) (Real.exp_pos _).le)
          have hdetY : |det2 (Y_lim j) (u_s j - z_lim j)| ≤
              (C_l * K_s) * Real.exp (-2 * (χ_lim - η) * (j : ℝ)) := by
            calc _ ≤ norm2 (Y_lim j) * norm2 (u_s j - z_lim j) := abs_det2_le _ _
              _ ≤ (C_l * Real.exp (-(χ_lim - η) * (j : ℝ))) * (K_s * Real.exp (-(χ_lim - η) * (j : ℝ))) :=
                  mul_le_mul (hYl_exp j) (hus_boot j) (norm2_nonneg _) (by positivity)
              _ = _ := by
                  rw [show -2 * (χ_lim - η) * (j : ℝ) = -(χ_lim - η) * (j : ℝ) + -(χ_lim - η) * (j : ℝ) by ring,
                    Real.exp_add]; ring
          calc |b_seq j| * |det2 (Y_lim j) (u_s j - z_lim j)|
              ≤ (|C_B| * Real.exp ((χ_lim + 3 * η) * (j : ℝ))) *
                ((C_l * K_s) * Real.exp (-2 * (χ_lim - η) * (j : ℝ))) :=
                mul_le_mul hCB_le hdetY (abs_nonneg _) (by positivity)
            _ = (|C_B| * C_l * K_s) * Real.exp (-(χ_lim - 5 * η) * (j : ℝ)) := by
                rw [show -(χ_lim - 5 * η) * (j : ℝ) = (χ_lim + 3 * η) * (j : ℝ) + -2 * (χ_lim - η) * (j : ℝ) by ring,
                  Real.exp_add]; ring
        · simpa using (Real.tendsto_exp_atBot.comp
            (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos) tendsto_natCast_atTop_atTop)).const_mul (|C_B| * C_l * K_s)
      simpa using (hpair_Y.mul hnorm_lim).add htail0
    have hpair_us_bar : Tendsto (fun j : ℕ => det2 (E_bar j) (u_s j - z_bar j)) atTop (𝓝 (τ_star + s)) := by
      have heq : ∀ j, det2 (E_bar j) (u_s j - z_bar j) =
          det2 (E_bar j) (z_lim j - z_bar j) + det2 (E_bar j) (u_s j - z_lim j) := fun j => by
        unfold det2; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
      simp_rw [heq]; exact hpair_z.add hpair_us_lim
    have hu_s_dec : ∃ c > 0, ∃ K₂ ≥ 0, ∀ j : ℕ, norm2 (u_s j - z_bar j) ≤ K₂ * Real.exp (-c * (j : ℝ)) := by
      let c_min : ℝ := min (χ_bar - η) (χ_lim - η)
      have hc_min : 0 < c_min := lt_min (by linarith) (by linarith)
      refine ⟨c_min, hc_min, K_z + K_s, add_nonneg hKz_nn hKs_nn, fun j => ?_⟩
      have htri : norm2 (u_s j - z_bar j) ≤ norm2 (u_s j - z_lim j) + norm2 (z_lim j - z_bar j) := by
        simpa [sub_add_sub_cancel] using norm2_add_le (u_s j - z_lim j) (z_lim j - z_bar j)
      have h1 : Real.exp (-(χ_lim - η) * (j : ℝ)) ≤ Real.exp (-c_min * (j : ℝ)) :=
        Real.exp_le_exp.mpr (by have := min_le_right (χ_bar - η) (χ_lim - η); nlinarith [Nat.cast_nonneg (α := ℝ) j])
      have h2 : Real.exp (-(χ_bar - η) * (j : ℝ)) ≤ Real.exp (-c_min * (j : ℝ)) :=
        Real.exp_le_exp.mpr (by have := min_le_left (χ_bar - η) (χ_lim - η); nlinarith [Nat.cast_nonneg (α := ℝ) j])
      have h3 := (hus_boot j).trans (mul_le_mul_of_nonneg_left h1 hKs_nn)
      have h4 := (hz_boot j).trans (mul_le_mul_of_nonneg_left h2 hKz_nn)
      linarith
    have hv_s_dec : ∃ c > 0, ∃ K₂ ≥ 0, ∀ j : ℕ, norm2 (v_s j - z_bar j) ≤ K₂ * Real.exp (-c * (j : ℝ)) := by
      obtain ⟨c_v, hcv, K_v, hKv⟩ := C_bar.decay (τ_star + s)
      exact ⟨c_v, hcv, max K_v 0, le_max_right _ _,
        fun j => (hKv j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
    exact orbit_eq_of_exp_decay_and_same_pairing hreg_bar_ord hdet_bar0 hu_orb hv_orb
      hu_s_dec hv_s_dec hpair_us_bar hnorm_bar 0
  have hz0_eq : z_lim0 = C_bar.Γ 0 τ_star := by
    have h0 := hcurve_eq 0; rw [C_lim.base, add_zero] at h0; exact h0
  have hY0_eq : X_lim.Y = deriv (C_bar.Γ 0) τ_star := by
    have hfun : C_lim.Γ 0 = fun s => C_bar.Γ 0 (τ_star + s) := funext hcurve_eq
    rw [← C_lim.vel0, hfun, deriv_comp_const_add, add_zero]
  refine ⟨hcurve_eq, hz0_eq, hY0_eq, ?_⟩
  -- Deduce `toLastGeOneSection X_lim = borelRecenter X_bar τ_star` from `borelRecenter_spec`
  have hreg_t : IsScheduleRegular X_bar.label.scale X_bar.label.schedule
      (X_bar.point.1, radianLiftProj (C_bar.Γ 0 τ_star)) X_lim.E (deriv (C_bar.Γ 0) τ_star) χ_lim := by
    rw [← hz0_eq, ← hY0_eq]
    have hpt : ∀ (l : RigidityLabel γ) (hl : l = X_bar.label) (p : Fin l.schedule.period × RadianTorus)
        (hp1 : p.1.val = X_bar.point.1.val) (hp2 : p.2 = radianLiftProj z_lim0),
        IsScheduleRegular l.scale l.schedule p X_lim.E X_lim.Y χ_lim →
        IsScheduleRegular X_bar.label.scale X_bar.label.schedule
          (X_bar.point.1, radianLiftProj z_lim0) X_lim.E X_lim.Y χ_lim := by
      intro l hl p hp1 hp2 hr; subst hl
      have hpeq : p = (X_bar.point.1, radianLiftProj z_lim0) := Prod.ext (Fin.ext hp1) hp2
      rwa [← hpeq]
    exact hpt X_lim.label hlabel X_lim.point hphase hz_lim0.symm hreg_lim
  have hbr_t : X_bar.label.multiplier * det2 X_lim.E (deriv (C_bar.Γ 0) τ_star) = 1 := by
    rw [← hY0_eq, ← hlabel]; exact X_lim.bracket_one
  have hspec := (borelRecenter_spec hR23 hreg_bar C_bar hbr_t hreg_t).1
  rw [hspec]
  congr 1
  cases X_lim with | mk l p E Y br =>
  dsimp only at hlabel hphase hz_lim0 hY0_eq ⊢
  subst hlabel
  have hp_eq : p = (X_bar.point.1, radianLiftProj (C_bar.Γ 0 τ_star)) :=
    Prod.ext (Fin.ext hphase) (by rw [← hz_lim0, hz0_eq])
  subst hp_eq
  subst hY0_eq
  rfl

end SmallParameterStandardMap.R27.Step6
