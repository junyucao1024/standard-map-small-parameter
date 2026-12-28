module

public import SmallParameterStandardMap.Convergence.R27.Step6b3b2_LinearForcedLimits
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# R27 Step 6b3b (`R26` Deterministic Magnification Subsequence Identification)

Completes the deterministic subsequence identification for `R26` comparison `(1)` (`R26`
L165–172), covering BOTH the row side (`(V_k, κ_k)`) and the column side (`V_k = X_k.Y, κ_k = 0`):
from uniform `MagOrbitBounds`, normalized Taylor errors `(2) → 0`, `n_k → ∞`, convergent regular
section limits `(X_sec_k, X'_sec_k) → (X_bar, X'_bar)` (with `isLastGeOneAt γ X'_bar.encode 0`),
and `τ_k = v_k + borelAlpha γ (X_k).encode V_k κ_k * u_k → τ_*`, proves
`X'_bar = borelRecenter X_bar τ_*` and `X'_bar.encode = borelRecenterCode γ X_bar.encode τ_*`.
-/

namespace SmallParameterStandardMap.R27.Step6

open Filter Set Metric Topology Finset
open scoped BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

private lemma shiftDate_neg_phase_eq {γ : ℝ} (W₁ W₂ : LabeledCrossing γ)
    (hs : W₁.label.schedule = W₂.label.schedule) (hi : W₁.point.1.val = W₂.point.1.val) (r : ℕ) :
    (W₁.shiftDate (-(r : ℤ))).point.1.val = (W₂.shiftDate (-(r : ℤ))).point.1.val := by
  cases hs_d : W₂.label.schedule with
  | constant =>
      have h1 : (W₁.shiftDate (-(r : ℤ))).point.1.val < 1 :=
        lt_of_lt_of_eq (W₁.shiftDate (-(r : ℤ))).point.1.isLt (by rw [shiftDate_label, hs, hs_d]; rfl)
      have h2 : (W₂.shiftDate (-(r : ℤ))).point.1.val < 1 :=
        lt_of_lt_of_eq (W₂.shiftDate (-(r : ℤ))).point.1.isLt (by rw [shiftDate_label, hs_d]; rfl)
      omega
  | alternating γ' =>
      have hp : ∀ (W : LabeledCrossing γ), W.label.schedule = .alternating γ' →
          ∀ t : ℕ, (W.shiftDate (-(t : ℤ))).point.1.val = (W.point.1.val + t) % 2 := by
        intro W hW t; induction t with
        | zero =>
            rw [Nat.cast_zero, neg_zero, shiftDate_zero, add_zero]
            have hlt : W.point.1.val < 2 := lt_of_lt_of_eq W.point.1.isLt (by rw [hW]; rfl)
            exact (Nat.mod_eq_of_lt hlt).symm
        | succ t ih =>
            rw [show -((t + 1 : ℕ) : ℤ) = -(t : ℤ) - 1 by push_cast; ring, shiftDate_pred]
            have hsb : ∀ (U : LabeledCrossing γ), U.label.schedule = .alternating γ' →
                U.stepBwd.point.1.val = (U.point.1.val + 1) % 2 := fun U hU => by
              have hsf : U.stepBwd.stepFwd = U := stepFwd_stepBwd U
              have hlt1 : U.stepBwd.point.1.val < 2 :=
                lt_of_lt_of_eq U.stepBwd.point.1.isLt (by change U.label.schedule.period = 2; rw [hU]; rfl)
              have hlt2 : U.point.1.val < 2 := lt_of_lt_of_eq U.point.1.isLt (by rw [hU]; rfl)
              have h1 : U.stepBwd.stepFwd.point.1.val = (U.stepBwd.point.1.val + 1) % 2 := by
                cases hUb : U.stepBwd with | mk l p E Y br =>
                have hl' : l.schedule = .alternating γ' := by
                  have hlab : U.stepBwd.label = U.label := rfl
                  rw [hUb] at hlab; dsimp only at hlab; rw [hlab]; exact hU
                cases l with | mk sched vs sc sp mul mnz =>
                dsimp only at hl' ⊢; subst hl'
                simp [LabeledCrossing.stepFwd, scheduleMap, SineSchedule.period]
              rw [hsf] at h1; omega
            rw [hsb _ (by rw [shiftDate_label]; exact hW), ih]; omega
      rw [hp W₁ (hs.trans hs_d) r, hp W₂ hs_d r, hi]

private lemma exists_J0_contraction (Lb A1 A2 : ℝ) (hLb : 1 < Lb) (hA1 : 0 < A1) :
    ∃ J : ℕ, A2 * Lb ^ (-(847 / 1000 : ℝ) * (J : ℝ)) ≤ A1 / 2 ∧
      A1 * Lb ^ (-(85 / 100 : ℝ) * (J : ℝ)) < 1 := by
  have hLb_pos : 0 < Lb := zero_lt_one.trans hLb
  have ht1 : Tendsto (fun J : ℕ => A2 * Lb ^ (-(847 / 1000 : ℝ) * (J : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun J : ℕ => (Lb ^ (-(847 / 1000 : ℝ))) ^ J) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos hLb_pos _).le
        (Real.rpow_lt_one_of_one_lt_of_neg hLb (by norm_num))
    simpa [← Real.rpow_natCast, ← Real.rpow_mul hLb_pos.le] using h1.const_mul A2
  have ht2 : Tendsto (fun J : ℕ => A1 * Lb ^ (-(85 / 100 : ℝ) * (J : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun J : ℕ => (Lb ^ (-(85 / 100 : ℝ))) ^ J) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos hLb_pos _).le
        (Real.rpow_lt_one_of_one_lt_of_neg hLb (by norm_num))
    simpa [← Real.rpow_natCast, ← Real.rpow_mul hLb_pos.le] using h1.const_mul A1
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((ht1.eventually (Iio_mem_nhds (half_pos hA1))).and
    (ht2.eventually (Iio_mem_nhds zero_lt_one)))
  exact ⟨J, (hJ J le_rfl).1.le, (hJ J le_rfl).2⟩

private lemma mag_bounds_and_section_diff {γ : ℝ}
    {δ : ℝ} {X X' : LabeledCrossing γ} {V : ℝ × ℝ} {κ u v : ℝ} {D_init : ℝ × ℝ}
    {n n' : ℕ} {L L' C C_0 : ℝ} {d_bar : SineSchedule}
    (B : MagOrbitBounds X δ L C n) (B' : MagOrbitBounds X' δ L' C n')
    (hC₀ : 1 ≤ C_0) (hsched : X'.label.schedule = X.label.schedule)
    (hphase : X'.point.1.val = X.point.1.val) (hsched_bar : B.X_sec.label.schedule = d_bar)
    (hD_proj : radianLiftProj (scheduleLiftIter B.X_sec.label.scale B.X_sec.label.schedule
      B.X_sec.point.1.val n (canonicalRadianLift B.X_sec.point.2) + D_init) = X'.point.2)
    (hD_proj' : radianLiftProj (scheduleLiftIter B'.X_sec.label.scale B'.X_sec.label.schedule
      B'.X_sec.point.1.val n' (canonicalRadianLift B'.X_sec.point.2) + (-D_init)) = X.point.2)
    (hbd_uv : |u| ≤ C_0 ∧ |v| ≤ C_0 ∧ |κ| ≤ C_0 ∧ norm2 V ≤ C_0 ∧
      norm2 X.E ≤ C_0 ∧ norm2 X'.E ≤ C_0 ∧ norm2 X.Y ≤ C_0 ∧ norm2 X'.Y ≤ C_0)
    (hA_lt : |(X'.label.scale - X.label.scale) - δ * u * κ| / δ < 1)
    (hD_lt : norm2 (D_init - δ • (u • V + v • X.Y)) / δ < 1)
    {J₀ J₀' : ℕ}
    (hJ₀_con : let B₀ := 2 * C_0 ^ 2 + C_0 + 1; let B_det := C * C_0 * B₀ + 1
      let D_d := scheduleEntryBound d_bar
      let B_det_tot := B_det + B₀ * C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ)))
      let C_lin := 2 * C ^ 2 * B_det_tot + C ^ 6 * B₀ * (2 * C ^ 2 + D_d / (1 - L ^ (-(999 / 1000 : ℝ))))
      let C₁ := 2 * C_lin + 1; let C_Δ := B₀ * C ^ 2
      let C_quad := 4 * C ^ 4 * D_d * (C + 1) / (1 - L ^ (-(698 / 1000 : ℝ)))
      C_quad * (C₁ + C_Δ) ^ 2 * L ^ (-(847 / 1000 : ℝ) * (J₀ : ℝ)) ≤ C₁ / 2)
    (hJ₀_lt1 : let B₀ := 2 * C_0 ^ 2 + C_0 + 1; let B_det := C * C_0 * B₀ + 1
      let D_d := scheduleEntryBound d_bar
      let B_det_tot := B_det + B₀ * C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ)))
      let C_lin := 2 * C ^ 2 * B_det_tot + C ^ 6 * B₀ * (2 * C ^ 2 + D_d / (1 - L ^ (-(999 / 1000 : ℝ))))
      let C₁ := 2 * C_lin + 1
      C₁ * L ^ (-(85 / 100 : ℝ) * (J₀ : ℝ)) < 1)
    (hJ₀'_con : let B₀ := 2 * C_0 ^ 2 + C_0 + 1; let B_det := C * C_0 * B₀ + 1
      let D_d := scheduleEntryBound d_bar
      let B_det_tot' := B_det + B₀ * C ^ 2 * D_d / (1 - L' ^ (-(999 / 1000 : ℝ)))
      let C_lin' := 2 * C ^ 2 * B_det_tot' + C ^ 6 * B₀ * (2 * C ^ 2 + D_d / (1 - L' ^ (-(999 / 1000 : ℝ))))
      let C₁' := 2 * C_lin' + 1; let C_Δ := B₀ * C ^ 2
      let C_quad' := 4 * C ^ 4 * D_d * (C + 1) / (1 - L' ^ (-(698 / 1000 : ℝ)))
      C_quad' * (C₁' + C_Δ) ^ 2 * L' ^ (-(847 / 1000 : ℝ) * (J₀' : ℝ)) ≤ C₁' / 2)
    (hJ₀'_lt1 : let B₀ := 2 * C_0 ^ 2 + C_0 + 1; let B_det := C * C_0 * B₀ + 1
      let D_d := scheduleEntryBound d_bar
      let B_det_tot' := B_det + B₀ * C ^ 2 * D_d / (1 - L' ^ (-(999 / 1000 : ℝ)))
      let C_lin' := 2 * C ^ 2 * B_det_tot' + C ^ 6 * B₀ * (2 * C ^ 2 + D_d / (1 - L' ^ (-(999 / 1000 : ℝ))))
      let C₁' := 2 * C_lin' + 1
      C₁' * L' ^ (-(85 / 100 : ℝ) * (J₀' : ℝ)) < 1) :
    let B₀ := 2 * C_0 ^ 2 + C_0 + 1; let B_det := C * C_0 * B₀ + 1
    let D_d := scheduleEntryBound d_bar
    let B_det_tot := B_det + B₀ * C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ)))
    let C_lin := 2 * C ^ 2 * B_det_tot + C ^ 6 * B₀ * (2 * C ^ 2 + D_d / (1 - L ^ (-(999 / 1000 : ℝ))))
    let C₁ := 2 * C_lin + 1; let C_Δ := B₀ * C ^ 2
    let C_quad := 4 * C ^ 4 * D_d * (C + 1) / (1 - L ^ (-(698 / 1000 : ℝ)))
    let z_k := fun j => scheduleLiftIter B.X_sec.label.scale B.X_sec.label.schedule
      B.X_sec.point.1.val j (canonicalRadianLift B.X_sec.point.2)
    let z'_k := bwdLiftOrbit X'.label.scale B.X_sec.label.schedule
      B.X_sec.point.1.val (z_k n + D_init) n
    let P_k := bwdLinearForced B.X_sec.label.scale (X'.label.scale - B.X_sec.label.scale)
      B.X_sec.label.schedule B.X_sec.point.1.val z_k D_init n
    let H_k := bwdLinearForced B.X_sec.label.scale 0
      B.X_sec.label.schedule B.X_sec.point.1.val z_k (δ • X'.Y) n
    let H_star_k := fun j => δ • (X'.shiftDate (-((n - j : ℕ) : ℤ))).Y
    (∀ j, J₀ ≤ j → j ≤ n →
      norm2 (z'_k j - z_k j) + norm2 (H_star_k j) ≤ C₁ * L ^ (-(85 / 100 : ℝ) * (j : ℝ)) ∧
      norm2 ((z'_k j - z_k j) - P_k j) + norm2 (H_star_k j - H_k j) ≤
        C_quad * (C₁ + C_Δ) ^ 2 * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ))) ∧
    (n' : ℤ) - (n : ℤ) ∈ Finset.Icc (-(J₀ : ℤ)) (J₀' : ℤ) := by
  have hδ : 0 < δ := B.hδ
  have hC : 1 ≤ C := B.hC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let B₀ : ℝ := 2 * C_0 ^ 2 + C_0 + 1
  let B_det : ℝ := C * C_0 * B₀ + 1
  have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hBdet_nn : 0 ≤ B_det := by dsimp [B_det]; positivity
  have hC0_le_B0 : C_0 ≤ B₀ := by dsimp [B₀]; linarith [sq_nonneg C_0]
  obtain ⟨hu_b, hv_b, hκ_b, hV_b, hE_b, hE'_b, hY_b, hY'_b⟩ := hbd_uv
  have hΔA_le : |X'.label.scale - X.label.scale| ≤ B₀ * δ := by
    have h1 : |(X'.label.scale - X.label.scale) - δ * u * κ| < δ := by rwa [div_lt_one hδ] at hA_lt
    have h2 : |δ * u * κ| ≤ C_0 ^ 2 * δ := by
      rw [abs_mul, abs_mul, abs_of_pos hδ]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hu_b hδ.le) hκ_b (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 := abs_sub_abs_le_abs_sub (X'.label.scale - X.label.scale) (δ * u * κ)
    have h4 : (C_0 ^ 2 + 1) * δ ≤ B₀ * δ :=
      mul_le_mul_of_nonneg_right (by dsimp [B₀]; linarith [sq_nonneg C_0]) hδ.le
    linarith
  have hD_le : norm2 D_init ≤ B₀ * δ := by
    have h1 : norm2 (D_init - δ • (u • V + v • X.Y)) < δ := by rwa [div_lt_one hδ] at hD_lt
    have h2 : norm2 (δ • (u • V + v • X.Y)) ≤ 2 * C_0 ^ 2 * δ := by
      rw [norm2_smul, abs_of_pos hδ]
      have htri : norm2 (u • V + v • X.Y) ≤ |u| * norm2 V + |v| * norm2 X.Y := by
        calc _ ≤ norm2 (u • V) + norm2 (v • X.Y) := norm2_add_le _ _
          _ = _ := by rw [norm2_smul, norm2_smul]
      have h3 : |u| * norm2 V ≤ C_0 ^ 2 := (mul_le_mul hu_b hV_b (norm2_nonneg _) (by positivity)).trans_eq (by ring)
      have h4 : |v| * norm2 X.Y ≤ C_0 ^ 2 := (mul_le_mul hv_b hY_b (norm2_nonneg _) (by positivity)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left (htri.trans (add_le_add h3 h4)) hδ.le).trans_eq (by ring)
    have htri : norm2 D_init ≤ norm2 (D_init - δ • (u • V + v • X.Y)) + norm2 (δ • (u • V + v • X.Y)) := by
      simpa [sub_add_cancel] using norm2_add_le (D_init - δ • (u • V + v • X.Y)) (δ • (u • V + v • X.Y))
    have h4 : (2 * C_0 ^ 2 + 1) * δ ≤ B₀ * δ := mul_le_mul_of_nonneg_right (by dsimp [B₀]; linarith) hδ.le
    linarith
  have hEP_n : |det2 (X.label.multiplier • X.E) D_init| ≤ B_det * δ := by
    calc _ ≤ norm2 (X.label.multiplier • X.E) * norm2 D_init := abs_det2_le _ _
      _ = |X.label.multiplier| * norm2 X.E * norm2 D_init := by rw [norm2_smul]
      _ ≤ C * C_0 * (B₀ * δ) :=
          mul_le_mul (mul_le_mul B.hd₀_hi hE_b (norm2_nonneg _) hCpos.le) hD_le (norm2_nonneg _) (by positivity)
      _ = (C * C_0 * B₀) * δ := by ring
      _ ≤ B_det * δ := mul_le_mul_of_nonneg_right (by dsimp [B_det]; linarith) hδ.le
  have hEH_n : |det2 (X.label.multiplier • X.E) X'.Y| ≤ B_det := by
    calc _ ≤ norm2 (X.label.multiplier • X.E) * norm2 X'.Y := abs_det2_le _ _
      _ = |X.label.multiplier| * norm2 X.E * norm2 X'.Y := by rw [norm2_smul]
      _ ≤ C * C_0 * B₀ := mul_le_mul (mul_le_mul B.hd₀_hi hE_b (norm2_nonneg _) hCpos.le)
            (hY'_b.trans hC0_le_B0) (norm2_nonneg _) (by positivity)
      _ ≤ B_det := by dsimp [B_det]; linarith
  have hdir1 := B.bwd_orbit_approx hB₀_nn hBdet_nn hsched hphase hD_proj
    hD_le hΔA_le (hY'_b.trans hC0_le_B0) hEP_n hEH_n J₀ (by simpa [hsched_bar] using hJ₀_con)
  have hsched_bar' : B'.X_sec.label.schedule = d_bar := by rw [B'.label_eq, hsched, ← B.label_eq, hsched_bar]
  have hD_neg : norm2 (-D_init) ≤ B₀ * δ := by
    have : norm2 (-D_init) = norm2 D_init := by
      unfold norm2 normSq2; change Real.sqrt ((-D_init.1) ^ 2 + (-D_init.2) ^ 2) = _; congr 1; ring
    rwa [this]
  have hEP'_n : |det2 (X'.label.multiplier • X'.E) (-D_init)| ≤ B_det * δ := by
    calc _ ≤ norm2 (X'.label.multiplier • X'.E) * norm2 (-D_init) := abs_det2_le _ _
      _ = |X'.label.multiplier| * norm2 X'.E * norm2 (-D_init) := by rw [norm2_smul]
      _ ≤ C * C_0 * (B₀ * δ) :=
          mul_le_mul (mul_le_mul B'.hd₀_hi hE'_b (norm2_nonneg _) hCpos.le) hD_neg (norm2_nonneg _) (by positivity)
      _ = (C * C_0 * B₀) * δ := by ring
      _ ≤ B_det * δ := mul_le_mul_of_nonneg_right (by dsimp [B_det]; linarith) hδ.le
  have hEH'_n : |det2 (X'.label.multiplier • X'.E) X.Y| ≤ B_det := by
    calc _ ≤ norm2 (X'.label.multiplier • X'.E) * norm2 X.Y := abs_det2_le _ _
      _ = |X'.label.multiplier| * norm2 X'.E * norm2 X.Y := by rw [norm2_smul]
      _ ≤ C * C_0 * B₀ := mul_le_mul (mul_le_mul B'.hd₀_hi hE'_b (norm2_nonneg _) hCpos.le)
            (hY_b.trans hC0_le_B0) (norm2_nonneg _) (by positivity)
      _ ≤ B_det := by dsimp [B_det]; linarith
  have hdir2 := B'.bwd_orbit_approx hB₀_nn hBdet_nn hsched.symm hphase.symm hD_proj'
    hD_neg (by rw [abs_sub_comm]; exact hΔA_le) (hY_b.trans hC0_le_B0) hEP'_n hEH'_n
    J₀' (by simpa [hsched_bar'] using hJ₀'_con)
  have hlt1 : n < n' + J₀ := hdir1.2 (by simpa [hsched_bar] using hJ₀_lt1) B'
  have hlt2 : n' < n + J₀' := hdir2.2 (by simpa [hsched_bar'] using hJ₀'_lt1) B
  refine ⟨fun j hj0 hjn => by simpa [hsched_bar] using hdir1.1 j hj0 hjn, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private lemma bwdLiftOrbit_vel_fwd {γ : ℝ} {X' : LabeledCrossing γ} {δ : ℝ} {d_bar : SineSchedule}
    {i_bar : Fin d_bar.period} {z_end : ℝ × ℝ} {n j : ℕ} (a_sh b_sh : ℤ)
    (hd_eq : X'.label.schedule = d_bar)
    (hphase_n : ((i_bar.val : ℤ) + (n : ℤ)).natAbs % X'.label.schedule.period = X'.point.1.val)
    (hD_k : radianLiftProj z_end = X'.point.2) (hjn : j ≤ n) :
    matApp (scheduleLiftDerivIter X'.label.scale d_bar i_bar.val j
        (bwdLiftOrbit X'.label.scale d_bar i_bar.val z_end n 0 + linShift 0 a_sh b_sh))
      (δ • (X'.shiftDate (-(n : ℤ))).Y) =
      δ • (X'.shiftDate (-((n - j : ℕ) : ℤ))).Y := by
  have hstep_vel := (bwdLiftOrbit_proj_and_vel (X' := X') (δ := δ) (i₀ := i_bar.val) (n := n) hphase_n hD_k).2
  have hstep_fwd : ∀ t < n,
      δ • (X'.shiftDate (-((n - (t + 1) : ℕ) : ℤ))).Y =
        matApp (scheduleLiftDeriv X'.label.scale d_bar (i_bar.val + (t : ℤ))
          (bwdLiftOrbit X'.label.scale d_bar i_bar.val z_end n t + linShift t a_sh b_sh))
          (δ • (X'.shiftDate (-((n - t : ℕ) : ℤ))).Y) := fun t ht => by
    have hgen : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d_bar),
        δ • (X'.shiftDate (-((n - t : ℕ) : ℤ))).Y =
          matApp (scheduleLiftInvDeriv X'.label.scale d₁ (i_bar.val + (t : ℤ))
            (bwdLiftOrbit X'.label.scale d₁ i_bar.val z_end n (t + 1)))
            (δ • (X'.shiftDate (-((n - (t + 1) : ℕ) : ℤ))).Y) →
        δ • (X'.shiftDate (-((n - (t + 1) : ℕ) : ℤ))).Y =
          matApp (scheduleLiftDeriv X'.label.scale d_bar (i_bar.val + (t : ℤ))
            (bwdLiftOrbit X'.label.scale d_bar i_bar.val z_end n t + linShift t a_sh b_sh))
            (δ • (X'.shiftDate (-((n - t : ℕ) : ℤ))).Y) := by
      intro d₁ hd₁ h; subst d₁; rw [h, ← matApp_mul_eq]
      set w1 := bwdLiftOrbit X'.label.scale d_bar i_bar.val z_end n (t + 1)
      have hzt : scheduleLiftDeriv X'.label.scale d_bar (i_bar.val + (t : ℤ))
          (bwdLiftOrbit X'.label.scale d_bar i_bar.val z_end n t + linShift t a_sh b_sh) =
          scheduleLiftDeriv X'.label.scale d_bar (i_bar.val + (t : ℤ))
            (scheduleLiftInv X'.label.scale d_bar (i_bar.val + (t : ℤ)) w1) := by
        rw [← bwdLiftOrbit_step _ _ _ _ _ ht]; unfold scheduleLiftDeriv
        have hcos : Real.cos ((bwdLiftOrbit X'.label.scale d_bar i_bar.val z_end n t + linShift t a_sh b_sh).1) =
            Real.cos (bwdLiftOrbit X'.label.scale d_bar i_bar.val z_end n t).1 := by
          dsimp [linShift, Prod.fst_add]; rw [mul_comm (2 * Real.pi)]; exact Real.cos_add_int_mul_two_pi _ _
        rw [hcos]
      rw [hzt, scheduleLiftDeriv_mul_invDeriv, matApp_one_eq]
    exact hgen _ hd_eq (hstep_vel t ht)
  have hind : ∀ t ≤ n,
      matApp (scheduleLiftDerivIter X'.label.scale d_bar i_bar.val t
          (bwdLiftOrbit X'.label.scale d_bar i_bar.val z_end n 0 + linShift 0 a_sh b_sh))
        (δ • (X'.shiftDate (-(n : ℤ))).Y) =
        δ • (X'.shiftDate (-((n - t : ℕ) : ℤ))).Y := by
    intro t ht; induction t with
    | zero => simp [scheduleLiftDerivIter, matApp_one_eq]
    | succ t ih =>
        change matApp (scheduleLiftDeriv X'.label.scale d_bar (i_bar.val + (t : ℤ))
            (scheduleLiftIter X'.label.scale d_bar i_bar.val t
              (bwdLiftOrbit X'.label.scale d_bar i_bar.val z_end n 0 + linShift 0 a_sh b_sh)) *
            scheduleLiftDerivIter X'.label.scale d_bar i_bar.val t
              (bwdLiftOrbit X'.label.scale d_bar i_bar.val z_end n 0 + linShift 0 a_sh b_sh)) _ = _
        rw [matApp_mul_eq, ih (by omega), scheduleLiftIter_add_linShift,
          ← bwdLiftOrbit_fwd _ _ _ _ _ t (by omega), ← hstep_fwd t (by omega)]
  exact hind j hjn

/-- **Deterministic Magnification Subsequence Identification (`R26` L165–172):**
Given any sequence `(δ_k, X_k, X'_k, V_k, κ_k, u_k, v_k)` with `δ_k → 0`, `n_k → ∞`, uniform
`MagOrbitBounds` `(L, L', C)`, normalized `(2)` Taylor errors → 0, and convergent section limits
`X_sec_k → X_bar`, `X'_sec_k → X'_bar` (regular, with `isLastGeOneAt γ X'_bar.encode 0`) and
`τ_k = v_k + borelAlpha γ (X_k).encode V_k κ_k * u_k → τ_*`, we have
`X'_bar = borelRecenter X_bar τ_*` and `X'_bar.encode = borelRecenterCode γ X_bar.encode τ_*`. -/
theorem deterministic_magnification_subseq_limit {γ : ℝ} (hR23 : RegularProfilesProp)
    {δ : ℕ → ℝ} {X X' : ℕ → LabeledCrossing γ} {V : ℕ → ℝ × ℝ} {κ u v : ℕ → ℝ}
    {D_init : ℕ → ℝ × ℝ} {n n' : ℕ → ℕ} {L L' C C_0 τ_star : ℝ}
    {X_bar X'_bar : LabeledCrossing γ} {χ_bar χ'_bar : ℝ}
    (B : ∀ k, MagOrbitBounds (X k) (δ k) L C (n k))
    (B' : ∀ k, MagOrbitBounds (X' k) (δ k) L' C (n' k))
    (hregX : ∀ k, ∃ χ, IsScheduleRegular (X k).label.scale (X k).label.schedule (X k).point (X k).E (X k).Y χ)
    (hC₀ : 1 ≤ C_0)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hn_inf : Tendsto n atTop atTop)
    (hsched : ∀ k, (X' k).label.schedule = (X k).label.schedule)
    (hphase : ∀ k, (X' k).point.1.val = (X k).point.1.val)
    (hmul_err : Tendsto (fun k => |(X' k).label.multiplier - (X k).label.multiplier|) atTop (𝓝 0))
    (hD_proj : ∀ k, radianLiftProj (scheduleLiftIter (B k).X_sec.label.scale (B k).X_sec.label.schedule
      (B k).X_sec.point.1.val (n k) (canonicalRadianLift (B k).X_sec.point.2) + D_init k) = (X' k).point.2)
    (hD_proj' : ∀ k, radianLiftProj (scheduleLiftIter (B' k).X_sec.label.scale (B' k).X_sec.label.schedule
      (B' k).X_sec.point.1.val (n' k) (canonicalRadianLift (B' k).X_sec.point.2) + (-D_init k)) = (X k).point.2)
    (hbd_uv : ∀ k, |u k| ≤ C_0 ∧ |v k| ≤ C_0 ∧ |κ k| ≤ C_0 ∧ norm2 (V k) ≤ C_0 ∧
      norm2 (X k).E ≤ C_0 ∧ norm2 (X' k).E ≤ C_0 ∧ norm2 (X k).Y ≤ C_0 ∧ norm2 (X' k).Y ≤ C_0)
    (herr_A : Tendsto (fun k => |((X' k).label.scale - (X k).label.scale) - δ k * u k * κ k| / δ k) atTop (𝓝 0))
    (herr_D : Tendsto (fun k => norm2 (D_init k - δ k • (u k • V k + v k • (X k).Y)) / δ k) atTop (𝓝 0))
    (herr_Y : Tendsto (fun k => norm2 ((X' k).Y - (X k).Y)) atTop (𝓝 0))
    (hreg_bar : IsScheduleRegular X_bar.label.scale X_bar.label.schedule X_bar.point X_bar.E X_bar.Y χ_bar)
    (hreg'_bar : IsScheduleRegular X'_bar.label.scale X'_bar.label.schedule X'_bar.point X'_bar.E X'_bar.Y χ'_bar)
    (hsec'_bar : isLastGeOneAt γ X'_bar.encode 0)
    (hlim_X : Tendsto (fun k => (B k).X_sec.encode) atTop (𝓝 X_bar.encode))
    (hlim_X' : Tendsto (fun k => (B' k).X_sec.encode) atTop (𝓝 X'_bar.encode))
    (hlim_τ : Tendsto (fun k => v k + borelAlpha γ (X k).encode (V k) (κ k) * u k) atTop (𝓝 τ_star)) :
    X'_bar = borelRecenter X_bar τ_star ∧
    X'_bar.encode = borelRecenterCode γ X_bar.encode τ_star := by
  have hL : 1 < L := (B 0).hL
  have hL' : 1 < L' := (B' 0).hL
  have hC : 1 ≤ C := (B 0).hC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let B₀ : ℝ := 2 * C_0 ^ 2 + C_0 + 1
  let B_det : ℝ := C * C_0 * B₀ + 1
  have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hBdet_nn : 0 ≤ B_det := by dsimp [B_det]; positivity
  -- Extract component convergence of `hlim_X` cleanly
  have hX_c1 : Tendsto (fun k => (B k).X_sec.encode.1) atTop (𝓝 X_bar.encode.1) := (continuous_fst.tendsto _).comp hlim_X
  have hX_t2 := (continuous_snd.tendsto _).comp hlim_X
  have hX_c2 : Tendsto (fun k => (B k).X_sec.label.scale) atTop (𝓝 X_bar.label.scale) := (continuous_fst.tendsto _).comp hX_t2
  have hX_t3 := (continuous_snd.tendsto _).comp hX_t2
  have hX_c3 : Tendsto (fun k => (B k).X_sec.label.multiplier) atTop (𝓝 X_bar.label.multiplier) := (continuous_fst.tendsto _).comp hX_t3
  have hX_t4 := (continuous_snd.tendsto _).comp hX_t3
  have hX_c4 : Tendsto (fun k => (B k).X_sec.point.1.val) atTop (𝓝 X_bar.point.1.val) := (continuous_fst.tendsto _).comp hX_t4
  have hX_t5 := (continuous_snd.tendsto _).comp hX_t4
  have hX_c5 : Tendsto (fun k => (B k).X_sec.point.2) atTop (𝓝 X_bar.point.2) := (continuous_fst.tendsto _).comp hX_t5
  have hX_t6 := (continuous_snd.tendsto _).comp hX_t5
  have hX_c6 : Tendsto (fun k => (B k).X_sec.E) atTop (𝓝 X_bar.E) := (continuous_fst.tendsto _).comp hX_t6
  have hX_c7 : Tendsto (fun k => (B k).X_sec.Y) atTop (𝓝 X_bar.Y) := (continuous_snd.tendsto _).comp hX_t6
  -- Eventual bounds on Taylor errors, schedule, and phase
  have hev_bd : ∀ᶠ k in atTop,
      |((X' k).label.scale - (X k).label.scale) - δ k * u k * κ k| / δ k < 1 ∧
      norm2 (D_init k - δ k • (u k • V k + v k • (X k).Y)) / δ k < 1 ∧
      (B k).X_sec.label.schedule = X_bar.label.schedule ∧
      (B k).X_sec.point.1.val = X_bar.point.1.val := by
    have h3 : ∀ᶠ k in atTop, (B k).X_sec.label.schedule = X_bar.label.schedule := by
      filter_upwards [tendsto_pure.mp (by rwa [nhds_discrete] at hX_c1)] with k hk
      rcases (B k).X_sec.label.valid_schedule with hs1 | hs1 <;>
        rcases X_bar.label.valid_schedule with hs2 | hs2 <;>
        simp_all [LabeledCrossing.encode, SineSchedule.isAlternating]
    have h4 : ∀ᶠ k in atTop, (B k).X_sec.point.1.val = X_bar.point.1.val :=
      tendsto_pure.mp (by rwa [nhds_discrete] at hX_c4)
    exact (herr_A.eventually (Iio_mem_nhds zero_lt_one)).and
      ((herr_D.eventually (Iio_mem_nhds zero_lt_one)).and (h3.and h4))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_bd
  -- Uniform `(6)` constants and contraction thresholds `J₀, J₀'`
  let d_bar := X_bar.label.schedule
  let D_d := scheduleEntryBound d_bar
  let B_det_tot : ℝ := B_det + B₀ * C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ)))
  let C_lin : ℝ := 2 * C ^ 2 * B_det_tot + C ^ 6 * B₀ * (2 * C ^ 2 + D_d / (1 - L ^ (-(999 / 1000 : ℝ))))
  let C₁ : ℝ := 2 * C_lin + 1
  let C_Δ : ℝ := B₀ * C ^ 2
  let C_quad : ℝ := 4 * C ^ 4 * D_d * (C + 1) / (1 - L ^ (-(698 / 1000 : ℝ)))
  let B_det_tot' : ℝ := B_det + B₀ * C ^ 2 * D_d / (1 - L' ^ (-(999 / 1000 : ℝ)))
  let C_lin' : ℝ := 2 * C ^ 2 * B_det_tot' + C ^ 6 * B₀ * (2 * C ^ 2 + D_d / (1 - L' ^ (-(999 / 1000 : ℝ))))
  let C₁' : ℝ := 2 * C_lin' + 1
  let C_quad' : ℝ := 4 * C ^ 4 * D_d * (C + 1) / (1 - L' ^ (-(698 / 1000 : ℝ)))
  have hDd_nn : 0 ≤ D_d := scheduleEntryBound_nonneg d_bar
  have hC1_pos : 0 < C₁ := by
    have : 0 < 1 - L ^ (-(999 / 1000 : ℝ)) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))
    dsimp [C₁, C_lin, B_det_tot]; positivity
  have hC1'_pos : 0 < C₁' := by
    have : 0 < 1 - L' ^ (-(999 / 1000 : ℝ)) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hL' (by norm_num))
    dsimp [C₁', C_lin', B_det_tot']; positivity
  obtain ⟨J₀, hJ₀_con, hJ₀_lt1⟩ := exists_J0_contraction L C₁ (C_quad * (C₁ + C_Δ) ^ 2) hL hC1_pos
  obtain ⟨J₀', hJ₀'_con, hJ₀'_lt1⟩ := exists_J0_contraction L' C₁' (C_quad' * (C₁' + C_Δ) ^ 2) hL' hC1'_pos
  -- Apply `mag_bounds_and_section_diff` in BOTH directions for `k ≥ K₀`
  have hbounds_k : ∀ k, K₀ ≤ k →
      let z_k := fun j => scheduleLiftIter (B k).X_sec.label.scale (B k).X_sec.label.schedule
        (B k).X_sec.point.1.val j (canonicalRadianLift (B k).X_sec.point.2)
      let z'_k := bwdLiftOrbit (X' k).label.scale (B k).X_sec.label.schedule
        (B k).X_sec.point.1.val (z_k (n k) + D_init k) (n k)
      let P_k := bwdLinearForced (B k).X_sec.label.scale ((X' k).label.scale - (B k).X_sec.label.scale)
        (B k).X_sec.label.schedule (B k).X_sec.point.1.val z_k (D_init k) (n k)
      let H_k := bwdLinearForced (B k).X_sec.label.scale 0
        (B k).X_sec.label.schedule (B k).X_sec.point.1.val z_k (δ k • (X' k).Y) (n k)
      let H_star_k := fun j => δ k • ((X' k).shiftDate (-((n k - j : ℕ) : ℤ))).Y
      (∀ j, J₀ ≤ j → j ≤ n k →
        norm2 (z'_k j - z_k j) + norm2 (H_star_k j) ≤ C₁ * L ^ (-(85 / 100 : ℝ) * (j : ℝ)) ∧
        norm2 ((z'_k j - z_k j) - P_k j) + norm2 (H_star_k j - H_k j) ≤
          C_quad * (C₁ + C_Δ) ^ 2 * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ))) ∧
      (n' k : ℤ) - (n k : ℤ) ∈ Finset.Icc (-(J₀ : ℤ)) (J₀' : ℤ) := fun k hk =>
    mag_bounds_and_section_diff (B k) (B' k) hC₀ (hsched k) (hphase k) (hK₀ k hk).2.2.1
      (hD_proj k) (hD_proj' k) (hbd_uv k) (hK₀ k hk).1 (hK₀ k hk).2.1 hJ₀_con hJ₀_lt1 hJ₀'_con hJ₀'_lt1
  -- Pigeonhole subsequence `ψ` with constant section-date shift `m = n' (ψ k) - n (ψ k)`
  obtain ⟨m, φ₀, hφ₀_mono, hm_eq⟩ := exists_subseq_const_of_mem_Icc (a := -(J₀ : ℤ)) (b := (J₀' : ℤ))
    (f := fun k => (n' (k + K₀) : ℤ) - (n (k + K₀) : ℤ))
    fun k => (hbounds_k (k + K₀) (Nat.le_add_left K₀ k)).2
  let ψ : ℕ → ℕ := fun k => φ₀ k + K₀
  have hψ_mono : StrictMono ψ := fun a b hab => Nat.add_lt_add_right (hφ₀_mono hab) K₀
  have hψ_ge : ∀ k, K₀ ≤ ψ k := fun k => Nat.le_add_left K₀ _
  let X_lim : LabeledCrossing γ := X'_bar.shiftDate m
  have hlim_X_ψ : Tendsto (fun k => (B (ψ k)).X_sec.encode) atTop (𝓝 X_bar.encode) := hlim_X.comp hψ_mono.tendsto_atTop
  have hlim_Xlim : Tendsto (fun k => ((B' (ψ k)).X_sec.shiftDate m).encode) atTop (𝓝 X_lim.encode) :=
    tendsto_shiftDate_encode (hlim_X'.comp hψ_mono.tendsto_atTop) m
  have hL_c1 : Tendsto (fun k => ((B' (ψ k)).X_sec.shiftDate m).encode.1) atTop (𝓝 X_lim.encode.1) := (continuous_fst.tendsto _).comp hlim_Xlim
  have hL_t2 := (continuous_snd.tendsto _).comp hlim_Xlim
  have hL_c2 : Tendsto (fun k => ((B' (ψ k)).X_sec.shiftDate m).label.scale) atTop (𝓝 X_lim.label.scale) := (continuous_fst.tendsto _).comp hL_t2
  have hL_t3 := (continuous_snd.tendsto _).comp hL_t2
  have hL_c3 : Tendsto (fun k => ((B' (ψ k)).X_sec.shiftDate m).label.multiplier) atTop (𝓝 X_lim.label.multiplier) := (continuous_fst.tendsto _).comp hL_t3
  have hL_t4 := (continuous_snd.tendsto _).comp hL_t3
  have hL_c4 : Tendsto (fun k => ((B' (ψ k)).X_sec.shiftDate m).point.1.val) atTop (𝓝 X_lim.point.1.val) := (continuous_fst.tendsto _).comp hL_t4
  have hL_t5 := (continuous_snd.tendsto _).comp hL_t4
  have hL_c5 : Tendsto (fun k => ((B' (ψ k)).X_sec.shiftDate m).point.2) atTop (𝓝 X_lim.point.2) := (continuous_fst.tendsto _).comp hL_t5
  have hL_t6 := (continuous_snd.tendsto _).comp hL_t5
  have hL_c7 : Tendsto (fun k => ((B' (ψ k)).X_sec.shiftDate m).Y) atTop (𝓝 X_lim.Y) := (continuous_snd.tendsto _).comp hL_t6
  have hXlim_k : ∀ k, (B' (ψ k)).X_sec.shiftDate m =
      ((X' (ψ k)).heightShift (Real.log (δ (ψ k)))).shiftDate (-(n (ψ k) : ℤ)) := fun k => by
    rw [(B' (ψ k)).hX_sec, shiftDate_add, ← hm_eq k]; congr 1; ring
  have hXlim_label : X_lim.label = X_bar.label := by
    have hsched_eq : X_lim.label.schedule = X_bar.label.schedule := by
      have hb_eq : X_lim.encode.1 = X_bar.encode.1 := tendsto_nhds_unique hL_c1
        ((hX_c1.comp hψ_mono.tendsto_atTop).congr fun k => by
          dsimp only [Function.comp_def]
          simp only [LabeledCrossing.encode, shiftDate_label, (B' (ψ k)).label_eq, (B (ψ k)).label_eq, hsched])
      rcases X_lim.label.valid_schedule with hs1 | hs1 <;>
        rcases X_bar.label.valid_schedule with hs2 | hs2 <;>
        simp_all [LabeledCrossing.encode, SineSchedule.isAlternating]
    have hsc_eq : X_lim.label.scale = X_bar.label.scale := by
      have hdiff0 : Tendsto (fun k => (X' (ψ k)).label.scale - (X (ψ k)).label.scale) atTop (𝓝 0) := by
        have hle : ∀ k, |(X' (ψ k)).label.scale - (X (ψ k)).label.scale| ≤ B₀ * δ (ψ k) := fun k => by
          obtain ⟨hA_lt, _, _, _⟩ := hK₀ (ψ k) (hψ_ge k)
          have hδk := (B (ψ k)).hδ
          obtain ⟨hu_b, _, hκ_b, _, _, _, _, _⟩ := hbd_uv (ψ k)
          have h1' : |((X' (ψ k)).label.scale - (X (ψ k)).label.scale) - δ (ψ k) * u (ψ k) * κ (ψ k)| < δ (ψ k) := by
            rwa [div_lt_one hδk] at hA_lt
          have h2' : |δ (ψ k) * u (ψ k) * κ (ψ k)| ≤ C_0 ^ 2 * δ (ψ k) := by
            rw [abs_mul, abs_mul, abs_of_pos hδk]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left hu_b hδk.le) hκ_b (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have h3' := abs_sub_abs_le_abs_sub ((X' (ψ k)).label.scale - (X (ψ k)).label.scale) (δ (ψ k) * u (ψ k) * κ (ψ k))
          have h4' : (C_0 ^ 2 + 1) * δ (ψ k) ≤ B₀ * δ (ψ k) :=
            mul_le_mul_of_nonneg_right (by dsimp [B₀]; linarith [sq_nonneg C_0]) hδk.le
          linarith
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun k : ℕ => B₀ * δ (ψ k))
          (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact hle k)
          (by simpa using (hδ0.comp hψ_mono.tendsto_atTop).const_mul B₀))
      have h2' : Tendsto (fun k => (X' (ψ k)).label.scale) atTop (𝓝 X_lim.label.scale) :=
        hL_c2.congr fun k => by simp [shiftDate_label, (B' (ψ k)).label_eq]
      have h2b' : Tendsto (fun k => (X (ψ k)).label.scale) atTop (𝓝 X_bar.label.scale) :=
        (hX_c2.comp hψ_mono.tendsto_atTop).congr fun k => by simp [(B (ψ k)).label_eq]
      exact sub_eq_zero.mp (tendsto_nhds_unique (h2'.sub h2b') hdiff0)
    have hmul_eq : X_lim.label.multiplier = X_bar.label.multiplier := by
      have h3' : Tendsto (fun k => (X' (ψ k)).label.multiplier) atTop (𝓝 X_lim.label.multiplier) :=
        hL_c3.congr fun k => by simp [shiftDate_label, (B' (ψ k)).label_eq]
      have h3b' : Tendsto (fun k => (X (ψ k)).label.multiplier) atTop (𝓝 X_bar.label.multiplier) :=
        (hX_c3.comp hψ_mono.tendsto_atTop).congr fun k => by simp [(B (ψ k)).label_eq]
      exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique (h3'.sub h3b').abs (hmul_err.comp hψ_mono.tendsto_atTop)))
    cases hl1 : X_lim.label; cases hl2 : X_bar.label
    simp only [hl1, hl2] at hsched_eq hsc_eq hmul_eq; subst hsched_eq hsc_eq hmul_eq; rfl
  have hXlim_phase : X_lim.point.1.val = X_bar.point.1.val := by
    have heq_k : ∀ k, ((B' (ψ k)).X_sec.shiftDate m).point.1.val = (B (ψ k)).X_sec.point.1.val := fun k => by
      rw [hXlim_k k, (B (ψ k)).hX_sec]
      exact shiftDate_neg_phase_eq ((X' (ψ k)).heightShift (Real.log (δ (ψ k))))
        ((X (ψ k)).heightShift (Real.log (δ (ψ k)))) (hsched (ψ k)) (hphase (ψ k)) (n (ψ k))
    exact tendsto_nhds_unique hL_c4 ((hX_c4.comp hψ_mono.tendsto_atTop).congr fun k => (heq_k k).symm)
  -- Shifted near-lifts `z_k 0 → z_bar0` leaving `z'_k j - z_k j` unchanged
  set z_bar0 := canonicalRadianLift X_bar.point.2
  have hpt_tend : Tendsto (fun k => radianLiftProj (canonicalRadianLift (B (ψ k)).X_sec.point.2))
      atTop (𝓝 (radianLiftProj z_bar0)) := by
    rw [radianLiftProj_canonicalRadianLift]
    have h1 := hX_c5.comp hψ_mono.tendsto_atTop
    exact h1.congr fun k => (radianLiftProj_canonicalRadianLift _).symm
  obtain ⟨a_sh, b_sh, hz0_tend⟩ := exists_near_lift_torus hpt_tend
  let A_bar := X_bar.label.scale
  let i_bar := X_bar.point.1
  let z_k : ℕ → ℕ → ℝ × ℝ := fun k j =>
    scheduleLiftIter (B (ψ k)).X_sec.label.scale d_bar i_bar.val j
      (canonicalRadianLift (B (ψ k)).X_sec.point.2 + linShift 0 (a_sh k) (b_sh k))
  let z'_k : ℕ → ℕ → ℝ × ℝ := fun k j =>
    bwdLiftOrbit (X' (ψ k)).label.scale d_bar i_bar.val
      (scheduleLiftIter (B (ψ k)).X_sec.label.scale d_bar i_bar.val (n (ψ k))
        (canonicalRadianLift (B (ψ k)).X_sec.point.2) + D_init (ψ k)) (n (ψ k)) j +
      linShift j (a_sh k) (b_sh k)
  let z_bar : ℕ → ℝ × ℝ := fun j => scheduleLiftIter A_bar d_bar i_bar.val j z_bar0
  have hA_tend : Tendsto (fun k => (B (ψ k)).X_sec.label.scale) atTop (𝓝 A_bar) := hX_c2.comp hψ_mono.tendsto_atTop
  have hA'_tend : Tendsto (fun k => (X' (ψ k)).label.scale) atTop (𝓝 A_bar) := by
    have hsc : X_lim.label.scale = A_bar := congrArg RigidityLabel.scale hXlim_label
    rw [hsc] at hL_c2
    exact hL_c2.congr fun k => by simp [shiftDate_label, (B' (ψ k)).label_eq]
  have hz_k_tend : ∀ j : ℕ, Tendsto (fun k => z_k k j) atTop (𝓝 (z_bar j)) := fun j =>
    ((continuous_scheduleLiftIter d_bar i_bar.val j).tendsto (A_bar, z_bar0)).comp (hA_tend.prodMk_nhds hz0_tend)
  have hdiff_eq : ∀ k j, z'_k k j - z_k k j =
      bwdLiftOrbit (X' (ψ k)).label.scale d_bar i_bar.val
        (scheduleLiftIter (B (ψ k)).X_sec.label.scale d_bar i_bar.val (n (ψ k))
          (canonicalRadianLift (B (ψ k)).X_sec.point.2) + D_init (ψ k)) (n (ψ k)) j -
        scheduleLiftIter (B (ψ k)).X_sec.label.scale d_bar i_bar.val j
          (canonicalRadianLift (B (ψ k)).X_sec.point.2) := fun k j => by
    dsimp only [z'_k, z_k]; rw [scheduleLiftIter_add_linShift]; ext <;> simp
  have hn_ψ_inf : Tendsto (fun k => n (ψ k)) atTop atTop := hn_inf.comp hψ_mono.tendsto_atTop
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hn_ψ_inf.eventually_ge_atTop J₀)
  -- Subsequence `ρ` where `z'_k (ρ k) J₀ → w_J₀`, pulled back to `z_lim0`
  have hz'_J₀_bdd : ∀ k, K₁ ≤ k → norm2 (z'_k k J₀ - z_k k J₀) ≤ 1 := fun k hk => by
    obtain ⟨_, _, hsched_k, hphase_k⟩ := hK₀ (ψ k) (hψ_ge k)
    have hbd := (hbounds_k (ψ k) (hψ_ge k)).1 J₀ le_rfl (hK₁ k hk)
    have hrew : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d_bar) (i₁ : ℕ) (hi₁ : i₁ = i_bar.val),
        norm2 (bwdLiftOrbit (X' (ψ k)).label.scale d₁ i₁
          (scheduleLiftIter (B (ψ k)).X_sec.label.scale d₁ i₁ (n (ψ k))
            (canonicalRadianLift (B (ψ k)).X_sec.point.2) + D_init (ψ k)) (n (ψ k)) J₀ -
          scheduleLiftIter (B (ψ k)).X_sec.label.scale d₁ i₁ J₀
            (canonicalRadianLift (B (ψ k)).X_sec.point.2)) ≤ C₁ * L ^ (-(85 / 100 : ℝ) * (J₀ : ℝ)) →
        norm2 (z'_k k J₀ - z_k k J₀) ≤ 1 := by
      intro d₁ hd₁ i₁ hi₁ h; subst hd₁ hi₁; rw [hdiff_eq]; exact h.trans hJ₀_lt1.le
    exact hrew _ hsched_k _ hphase_k ((le_add_of_nonneg_right (norm2_nonneg _)).trans hbd.1)
  have hcomp_J₀ : ∃ (w_J₀ : ℝ × ℝ) (ρ : ℕ → ℕ), StrictMono ρ ∧ Tendsto (fun k => z'_k (ρ k) J₀) atTop (𝓝 w_J₀) := by
    have hball_mem : ∀ᶠ k in atTop, z'_k k J₀ ∈ Metric.closedBall (z_bar J₀) 2 := by
      filter_upwards [eventually_ge_atTop K₁, Metric.tendsto_nhds.mp (hz_k_tend J₀) 1 zero_lt_one] with k hk hdist
      rw [Metric.mem_closedBall]
      have h1 : dist (z'_k k J₀) (z_k k J₀) ≤ 1 := by
        have hle := hz'_J₀_bdd k hk
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_le ((abs_fst_le_norm2 _).trans hle) ((abs_snd_le_norm2 _).trans hle)
      exact (dist_triangle _ (z_k k J₀) _).trans (by linarith)
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hball_mem
    obtain ⟨w_J₀, _, ρ₀, hρ₀_mono, hρ₀_tend⟩ := (isCompact_closedBall (z_bar J₀) 2).tendsto_subseq
      (fun k => hK₂ (k + K₂) (Nat.le_add_left K₂ k))
    exact ⟨w_J₀, fun k => ρ₀ k + K₂, fun a b hab => Nat.add_lt_add_right (hρ₀_mono hab) K₂, hρ₀_tend⟩
  obtain ⟨w_J₀, ρ, hρ_mono, hw_tend⟩ := hcomp_J₀
  let pullBack : ℝ → ℝ × ℝ → ℝ × ℝ := fun A w =>
    Nat.rec (motive := fun _ => ℝ × ℝ) w
      (fun r prev => scheduleLiftInv A d_bar (i_bar.val + ((J₀ - 1 - r : ℕ) : ℤ)) prev) J₀
  let z_lim0 : ℝ × ℝ := pullBack A_bar w_J₀
  have hz'_k_0_eq : ∀ k, K₁ ≤ k → z'_k k 0 = pullBack (X' (ψ k)).label.scale (z'_k k J₀) := fun k hk => by
    have hstep_z' : ∀ r < J₀, z'_k k (J₀ - 1 - r) =
        scheduleLiftInv (X' (ψ k)).label.scale d_bar (i_bar.val + ((J₀ - 1 - r : ℕ) : ℤ)) (z'_k k (J₀ - r)) := by
      intro r hr
      have hlt : J₀ - 1 - r < n (ψ k) := by have := hK₁ k hk; omega
      have h1 := bwdLiftOrbit_step (X' (ψ k)).label.scale d_bar i_bar.val
        (scheduleLiftIter (B (ψ k)).X_sec.label.scale d_bar i_bar.val (n (ψ k))
          (canonicalRadianLift (B (ψ k)).X_sec.point.2) + D_init (ψ k)) (n (ψ k)) hlt
      rw [show J₀ - 1 - r + 1 = J₀ - r by omega] at h1
      dsimp only [z'_k]; rw [h1]
      set w0 := bwdLiftOrbit (X' (ψ k)).label.scale d_bar i_bar.val
        (scheduleLiftIter (B (ψ k)).X_sec.label.scale d_bar i_bar.val (n (ψ k))
          (canonicalRadianLift (B (ψ k)).X_sec.point.2) + D_init (ψ k)) (n (ψ k)) (J₀ - r)
      have hsin : Real.sin (w0.2 + (linShift (J₀ - r) (a_sh k) (b_sh k)).2) = Real.sin w0.2 := by
        dsimp [linShift]; rw [mul_comm (2 * Real.pi)]; exact Real.sin_add_int_mul_two_pi w0.2 _
      unfold scheduleLiftInv; ext
      · dsimp only [Prod.fst_add, Prod.snd_add, linShift]
        rw [show ((J₀ - r : ℕ) : ℤ) = ((J₀ - 1 - r : ℕ) : ℤ) + 1 by omega]; push_cast; ring
      · dsimp only [Prod.fst_add, Prod.snd_add]; rw [hsin]
        dsimp only [linShift]
        rw [show ((J₀ - r : ℕ) : ℤ) = ((J₀ - 1 - r : ℕ) : ℤ) + 1 by omega]; push_cast; ring
    have hind : ∀ t ≤ J₀, z'_k k (J₀ - t) = Nat.rec (motive := fun _ => ℝ × ℝ) (z'_k k J₀)
        (fun r prev => scheduleLiftInv (X' (ψ k)).label.scale d_bar (i_bar.val + ((J₀ - 1 - r : ℕ) : ℤ)) prev) t := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih => rw [show J₀ - (t + 1) = J₀ - 1 - t by omega, hstep_z' t (by omega), ih (by omega)]
    simpa [pullBack] using hind J₀ le_rfl
  have hz'_0_tend : Tendsto (fun k => z'_k (ρ k) 0) atTop (𝓝 z_lim0) := by
    have ht := ((continuous_scheduleLiftInvIter d_bar i_bar.val J₀).tendsto (A_bar, w_J₀)).comp
      ((hA'_tend.comp hρ_mono.tendsto_atTop).prodMk_nhds hw_tend)
    refine ht.congr' ?_
    filter_upwards [hρ_mono.tendsto_atTop.eventually (eventually_ge_atTop K₁)] with k hk
    exact (hz'_k_0_eq (ρ k) hk).symm
  have hz'_k_fwd : ∀ k j, j ≤ n (ψ k) → z'_k k j = scheduleLiftIter (X' (ψ k)).label.scale d_bar i_bar.val j (z'_k k 0) := fun k j hj => by
    dsimp only [z'_k]; rw [scheduleLiftIter_add_linShift, ← bwdLiftOrbit_fwd _ _ _ _ _ j hj]
  have hz'_j_tend : ∀ j : ℕ, Tendsto (fun k => z'_k (ρ k) j) atTop (𝓝 (scheduleLiftIter A_bar d_bar i_bar.val j z_lim0)) := fun j => by
    have ht := ((continuous_scheduleLiftIter d_bar i_bar.val j).tendsto (A_bar, z_lim0)).comp
      ((hA'_tend.comp hρ_mono.tendsto_atTop).prodMk_nhds hz'_0_tend)
    refine ht.congr' ?_
    filter_upwards [(hn_ψ_inf.comp hρ_mono.tendsto_atTop).eventually_ge_atTop j] with k hk
    exact (hz'_k_fwd (ρ k) j hk).symm
  -- Helper for `bwdLiftOrbit_proj_and_vel` hypotheses along `k' = ψ (ρ k)`
  let k' : ℕ → ℕ := fun k => ψ (ρ k)
  have hk'_mono : StrictMono k' := hψ_mono.comp hρ_mono
  have hk'_ge : ∀ k, K₀ ≤ k' k := fun k => hψ_ge (ρ k)
  have hbwd_hyps : ∀ k,
      ((i_bar.val : ℤ) + (n (k' k) : ℤ)).natAbs % (X' (k' k)).label.schedule.period = (X' (k' k)).point.1.val ∧
      radianLiftProj (scheduleLiftIter (B (k' k)).X_sec.label.scale (X' (k' k)).label.schedule
        (i_bar.val : ℤ) (n (k' k)) (canonicalRadianLift (B (k' k)).X_sec.point.2) + D_init (k' k)) =
        (X' (k' k)).point.2 := fun k => by
    obtain ⟨_, _, hsched_k, hphase_k⟩ := hK₀ (k' k) (hk'_ge k)
    refine ⟨?_, ?_⟩
    · have h1' := ((B (k' k)).X_sec_shift_nat_point_and_Y (n (k' k))).1
      rw [(B (k' k)).shiftDate_X_sec_eq_heightShift] at h1'
      have h3' : ((X (k' k)).heightShift (Real.log (δ (k' k)))).point.1.val = (X (k' k)).point.1.val := rfl
      have hnat : ((i_bar.val : ℤ) + (n (k' k) : ℤ)).natAbs = i_bar.val + n (k' k) := by omega
      rw [hnat, hphase, ← h3', h1', hsched, ← (B (k' k)).label_eq, hphase_k]
    · have hgen : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = (X' (k' k)).label.schedule) (i₁ : ℕ) (hi₁ : i₁ = i_bar.val),
          radianLiftProj (scheduleLiftIter (B (k' k)).X_sec.label.scale d₁ i₁ (n (k' k))
            (canonicalRadianLift (B (k' k)).X_sec.point.2) + D_init (k' k)) = (X' (k' k)).point.2 →
          radianLiftProj (scheduleLiftIter (B (k' k)).X_sec.label.scale (X' (k' k)).label.schedule
            (i_bar.val : ℤ) (n (k' k)) (canonicalRadianLift (B (k' k)).X_sec.point.2) + D_init (k' k)) =
            (X' (k' k)).point.2 := by intro d₁ hd₁ i₁ hi₁ h; subst hd₁ hi₁; exact h
      exact hgen _ (by rw [(B (k' k)).label_eq, hsched]) _ hphase_k (hD_proj (k' k))
  have hz_lim0_proj : radianLiftProj z_lim0 = X_lim.point.2 := by
    have hcont_proj : Continuous radianLiftProj :=
      ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_snd)
    have h1 := (hcont_proj.tendsto z_lim0).comp hz'_0_tend
    refine tendsto_nhds_unique h1 ((hL_c5.comp hρ_mono.tendsto_atTop).congr fun k => ?_)
    dsimp only [Function.comp_def]
    rw [hXlim_k (ρ k)]; dsimp only [z'_k]; rw [radianLiftProj_add_linShift]
    obtain ⟨_, _, hsched_k, _⟩ := hK₀ (k' k) (hk'_ge k)
    have hp0 := (bwdLiftOrbit_proj_and_vel (X' := X' (k' k)) (δ := δ (k' k)) (i₀ := i_bar.val) (n := n (k' k))
      (hbwd_hyps k).1 (hbwd_hyps k).2).1 0 (Nat.zero_le _)
    have hd_eq : (X' (k' k)).label.schedule = d_bar := by rw [hsched, ← (B (k' k)).label_eq, hsched_k]
    have hgen2 : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d_bar),
        radianLiftProj (bwdLiftOrbit (X' (k' k)).label.scale d₁ i_bar.val
          (scheduleLiftIter (B (k' k)).X_sec.label.scale d₁ i_bar.val (n (k' k))
            (canonicalRadianLift (B (k' k)).X_sec.point.2) + D_init (k' k)) (n (k' k)) 0) =
          ((X' (k' k)).shiftDate (-(n (k' k) : ℤ))).point.2 →
        radianLiftProj (bwdLiftOrbit (X' (k' k)).label.scale d_bar i_bar.val
          (scheduleLiftIter (B (k' k)).X_sec.label.scale d_bar i_bar.val (n (k' k))
            (canonicalRadianLift (B (k' k)).X_sec.point.2) + D_init (k' k)) (n (k' k)) 0) =
          (((X' (k' k)).heightShift (Real.log (δ (k' k)))).shiftDate (-(n (k' k) : ℤ))).point.2 := by
      intro d₁ hd₁ h; subst hd₁; rw [heightShift_shiftDate]; exact h
    exact (hgen2 _ hd_eq (by simpa using hp0)).symm
  -- Build canonical curves `C_bar` and `C_lim` via `hR23`
  have hBbar_ne : (diagFrameMat X_bar.label.multiplier).det ≠ 0 := by
    rw [diagFrameMat_det]; exact X_bar.label.multiplier_ne_zero
  have hbr_bar : (diagFrameMat X_bar.label.multiplier).det * det2 X_bar.E X_bar.Y = 1 := by
    rw [diagFrameMat_det]; exact X_bar.bracket_one
  obtain ⟨⟨C_bar0, _, _⟩, _, _, _⟩ :=
    (hR23.1 d_bar A_bar (diagFrameMat X_bar.label.multiplier) X_bar.label.scale_pos hBbar_ne).1
      X_bar.point z_bar0 X_bar.E X_bar.Y χ_bar (radianLiftProj_canonicalRadianLift _) hreg_bar hbr_bar
  let C_bar : CanonicalStableCurve A_bar d_bar i_bar.val z_bar0 X_bar.E X_bar.Y X_bar.label.multiplier :=
    ⟨C_bar0.Γ, C_bar0.analytic, C_bar0.base, C_bar0.vel0, C_bar0.transport, C_bar0.decay,
      fun t => (C_bar0.normalization t).congr fun n => congrArg (· * _) (diagFrameMat_det _)⟩
  have hreg_lim : IsScheduleRegular X_lim.label.scale X_lim.label.schedule X_lim.point X_lim.E X_lim.Y χ'_bar :=
    isScheduleRegular_shiftDate hreg'_bar m
  have hreg_lim_cast : IsScheduleRegular A_bar d_bar (i_bar, radianLiftProj z_lim0) X_lim.E X_lim.Y χ'_bar := by
    have hgen : ∀ (l : RigidityLabel γ) (hl : l = X_bar.label) (p : Fin l.schedule.period × RadianTorus)
        (hp1 : p.1.val = i_bar.val) (hp2 : p.2 = radianLiftProj z_lim0),
        IsScheduleRegular l.scale l.schedule p X_lim.E X_lim.Y χ'_bar →
        IsScheduleRegular A_bar d_bar (i_bar, radianLiftProj z_lim0) X_lim.E X_lim.Y χ'_bar := by
      intro l hl p hp1 hp2 hr; subst hl
      rwa [show p = (i_bar, radianLiftProj z_lim0) from Prod.ext (Fin.ext hp1) hp2] at hr
    exact hgen X_lim.label hXlim_label X_lim.point hXlim_phase hz_lim0_proj.symm hreg_lim
  have hbr_lim : (diagFrameMat X_bar.label.multiplier).det * det2 X_lim.E X_lim.Y = 1 := by
    rw [diagFrameMat_det, ← hXlim_label]; exact X_lim.bracket_one
  obtain ⟨⟨C_lim0, _, _⟩, _, _, _⟩ :=
    (hR23.1 d_bar A_bar (diagFrameMat X_bar.label.multiplier) X_bar.label.scale_pos hBbar_ne).1
      (i_bar, radianLiftProj z_lim0) z_lim0 X_lim.E X_lim.Y χ'_bar rfl hreg_lim_cast hbr_lim
  let C_lim : CanonicalStableCurve A_bar d_bar i_bar.val z_lim0 X_lim.E X_lim.Y X_bar.label.multiplier :=
    ⟨C_lim0.Γ, C_lim0.analytic, C_lim0.base, C_lim0.vel0, C_lim0.transport, C_lim0.decay,
      fun t => (C_lim0.normalization t).congr fun n => congrArg (· * _) (diagFrameMat_det _)⟩
  -- Pass `k → ∞` in forward bounds for `E_bar` and `Y_bar`
  have hnorm_cont : Continuous norm2 := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hE_bar_bd : ∀ j : ℕ, norm2 (matApp (scheduleLiftDerivIter A_bar d_bar i_bar.val j z_bar0)
      (X_bar.label.multiplier • X_bar.E)) ≤ C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)) := fun j => by
    have hE0_t := (hX_c3.comp hψ_mono.tendsto_atTop).smul (hX_c6.comp hψ_mono.tendsto_atTop)
    have ht := (hnorm_cont.tendsto _).comp (((continuous_scheduleLiftDerivIter_app d_bar i_bar.val j).tendsto _).comp
      (hA_tend.prodMk_nhds (hz0_tend.prodMk_nhds hE0_t)))
    refine le_of_tendsto ht (Eventually.of_forall fun k => ?_)
    dsimp only [Function.comp_def, Pi.smul_apply]
    rw [scheduleLiftDerivIter_add_linShift]
    obtain ⟨_, _, hsched_k, hphase_k⟩ := hK₀ (ψ k) (hψ_ge k)
    have hgen : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d_bar) (i₁ : ℕ) (hi₁ : i₁ = i_bar.val),
        norm2 (matApp (scheduleLiftDerivIter (B (ψ k)).X_sec.label.scale d₁ i₁ j
          (canonicalRadianLift (B (ψ k)).X_sec.point.2)) ((B (ψ k)).X_sec.label.multiplier • (B (ψ k)).X_sec.E)) ≤
          C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)) →
        norm2 (matApp (scheduleLiftDerivIter (B (ψ k)).X_sec.label.scale d_bar i_bar.val j
          (canonicalRadianLift (B (ψ k)).X_sec.point.2)) ((B (ψ k)).X_sec.label.multiplier • (B (ψ k)).X_sec.E)) ≤
          C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)) := by intro d₁ hd₁ i₁ hi₁ h; subst hd₁ hi₁; exact h
    exact hgen _ hsched_k _ hphase_k ((B (ψ k)).hE_sec_fwd j)
  have hY_bar_bd : ∀ j : ℕ, norm2 (matApp (scheduleLiftDerivIter A_bar d_bar i_bar.val j z_bar0) X_bar.Y) ≤
      C * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) := fun j => by
    have ht := (hnorm_cont.tendsto _).comp (((continuous_scheduleLiftDerivIter_app d_bar i_bar.val j).tendsto _).comp
      (hA_tend.prodMk_nhds (hz0_tend.prodMk_nhds (hX_c7.comp hψ_mono.tendsto_atTop))))
    refine le_of_tendsto ht (Eventually.of_forall fun k => ?_)
    dsimp only [Function.comp_def]
    rw [scheduleLiftDerivIter_add_linShift]
    obtain ⟨_, _, hsched_k, hphase_k⟩ := hK₀ (ψ k) (hψ_ge k)
    have hgen : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d_bar) (i₁ : ℕ) (hi₁ : i₁ = i_bar.val),
        norm2 (matApp (scheduleLiftDerivIter (B (ψ k)).X_sec.label.scale d₁ i₁ j
          (canonicalRadianLift (B (ψ k)).X_sec.point.2)) (B (ψ k)).X_sec.Y) ≤
          C * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) →
        norm2 (matApp (scheduleLiftDerivIter (B (ψ k)).X_sec.label.scale d_bar i_bar.val j
          (canonicalRadianLift (B (ψ k)).X_sec.point.2)) (B (ψ k)).X_sec.Y) ≤
          C * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) := by intro d₁ hd₁ i₁ hi₁ h; subst hd₁ hi₁; exact h
    exact hgen _ hsched_k _ hphase_k ((B (ψ k)).hY_sec_fwd j)
  -- Pass `k → ∞` in `(6)` using `tendsto_bwdLinearForced_disp` and `tendsto_bwdLinearForced_vel`!
  let K_err : ℝ := C_quad * (C₁ + C_Δ) ^ 2
  have hKerr_nn : 0 ≤ K_err := by
    have hden : 0 < 1 - L ^ (-(698 / 1000 : ℝ)) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))
    have hCq : 0 ≤ C_quad :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCpos.le 4)) hDd_nn) (by linarith)) hden.le
    exact mul_nonneg hCq (sq_nonneg _)
  have hmatch : ∀ j : ℕ, J₀ ≤ j →
      norm2 ((scheduleLiftIter A_bar d_bar i_bar.val j z_lim0 - z_bar j) -
        τ_star • matApp (scheduleLiftDerivIter A_bar d_bar i_bar.val j z_bar0) X_bar.Y) ≤
        K_err * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) ∧
      norm2 (matApp (scheduleLiftDerivIter A_bar d_bar i_bar.val j z_lim0) X_lim.Y -
        matApp (scheduleLiftDerivIter A_bar d_bar i_bar.val j z_bar0) X_bar.Y) ≤
        K_err * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) := by
    intro j hj0
    let H_star_seq : ℕ → ℝ × ℝ := fun k => δ (k' k) • ((X' (k' k)).shiftDate (-((n (k' k) - j : ℕ) : ℤ))).Y
    let P_seq_j : ℕ → ℝ × ℝ := fun k =>
      bwdLinearForced (B (k' k)).X_sec.label.scale ((X' (k' k)).label.scale - (B (k' k)).X_sec.label.scale)
        d_bar i_bar.val (fun m => scheduleLiftIter (B (k' k)).X_sec.label.scale d_bar i_bar.val m
          (canonicalRadianLift (B (k' k)).X_sec.point.2)) (D_init (k' k)) (n (k' k)) j
    let H_seq_j : ℕ → ℝ × ℝ := fun k =>
      bwdLinearForced (B (k' k)).X_sec.label.scale 0 d_bar i_bar.val
        (fun m => scheduleLiftIter (B (k' k)).X_sec.label.scale d_bar i_bar.val m
          (canonicalRadianLift (B (k' k)).X_sec.point.2)) (δ (k' k) • (X' (k' k)).Y) (n (k' k)) j
    have hYhat_tend : Tendsto (fun k => matApp (scheduleLiftDerivIter (B (k' k)).X_sec.label.scale d_bar i_bar.val j
        (canonicalRadianLift (B (k' k)).X_sec.point.2)) (B (k' k)).X_sec.Y) atTop
        (𝓝 (matApp (scheduleLiftDerivIter A_bar d_bar i_bar.val j z_bar0) X_bar.Y)) := by
      have ht := ((continuous_scheduleLiftDerivIter_app d_bar i_bar.val j).tendsto _).comp
        ((hA_tend.comp hρ_mono.tendsto_atTop).prodMk_nhds
          ((hz0_tend.comp hρ_mono.tendsto_atTop).prodMk_nhds (hX_c7.comp hk'_mono.tendsto_atTop)))
      exact ht.congr fun k => by dsimp only [Function.comp_def]; rw [scheduleLiftDerivIter_add_linShift]
    have hP_tend : Tendsto P_seq_j atTop
        (𝓝 (τ_star • matApp (scheduleLiftDerivIter A_bar d_bar i_bar.val j z_bar0) X_bar.Y)) :=
      tendsto_bwdLinearForced_disp j (fun k => B (k' k)) (fun k => hregX (k' k)) hC₀
        (fun k => (hK₀ (k' k) (hk'_ge k)).2.2.1) (fun k => (hK₀ (k' k) (hk'_ge k)).2.2.2)
        (hδ0.comp hk'_mono.tendsto_atTop) (hn_inf.comp hk'_mono.tendsto_atTop)
        (fun k => let h := hbd_uv (k' k); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
        (fun k => (hK₀ (k' k) (hk'_ge k)).1) (fun k => (hK₀ (k' k) (hk'_ge k)).2.1)
        (herr_A.comp hk'_mono.tendsto_atTop) (herr_D.comp hk'_mono.tendsto_atTop)
        (hlim_τ.comp hk'_mono.tendsto_atTop) hYhat_tend
    have hH_tend : Tendsto H_seq_j atTop
        (𝓝 (matApp (scheduleLiftDerivIter A_bar d_bar i_bar.val j z_bar0) X_bar.Y)) :=
      tendsto_bwdLinearForced_vel j (fun k => B (k' k))
        (fun k => (hK₀ (k' k) (hk'_ge k)).2.2.1) (fun k => (hK₀ (k' k) (hk'_ge k)).2.2.2)
        (hδ0.comp hk'_mono.tendsto_atTop) (hn_inf.comp hk'_mono.tendsto_atTop)
        (fun k => (hbd_uv (k' k)).2.2.2.2.1) (fun k => (hbd_uv (k' k)).2.2.2.2.2.2.2)
        (herr_Y.comp hk'_mono.tendsto_atTop) hYhat_tend
    have hHstar_tend : Tendsto H_star_seq atTop
        (𝓝 (matApp (scheduleLiftDerivIter A_bar d_bar i_bar.val j z_lim0) X_lim.Y)) := by
      have ht := ((continuous_scheduleLiftDerivIter_app d_bar i_bar.val j).tendsto _).comp
        ((hA'_tend.comp hρ_mono.tendsto_atTop).prodMk_nhds (hz'_0_tend.prodMk_nhds (hL_c7.comp hρ_mono.tendsto_atTop)))
      refine ht.congr' ?_
      filter_upwards [(hn_ψ_inf.comp hρ_mono.tendsto_atTop).eventually_ge_atTop j] with k hjn
      dsimp only [Function.comp_def]
      have hY0_eq : ((B' (ψ (ρ k))).X_sec.shiftDate m).Y = δ (k' k) • ((X' (k' k)).shiftDate (-(n (k' k) : ℤ))).Y := by
        rw [hXlim_k (ρ k), heightShift_shiftDate]
        change Real.exp (Real.log (δ (k' k))) • ((X' (k' k)).shiftDate (-(n (k' k) : ℤ))).Y = _
        rw [Real.exp_log (B (k' k)).hδ]
      rw [hY0_eq]
      obtain ⟨_, _, hsched_k, _⟩ := hK₀ (k' k) (hk'_ge k)
      have hd_eq : (X' (k' k)).label.schedule = d_bar := by rw [hsched, ← (B (k' k)).label_eq, hsched_k]
      have hD_k_bar : radianLiftProj (scheduleLiftIter (B (k' k)).X_sec.label.scale d_bar (i_bar.val : ℤ) (n (k' k))
          (canonicalRadianLift (B (k' k)).X_sec.point.2) + D_init (k' k)) = (X' (k' k)).point.2 := by
        have hgen : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d_bar),
            radianLiftProj (scheduleLiftIter (B (k' k)).X_sec.label.scale d₁ (i_bar.val : ℤ) (n (k' k))
              (canonicalRadianLift (B (k' k)).X_sec.point.2) + D_init (k' k)) = (X' (k' k)).point.2 →
            radianLiftProj (scheduleLiftIter (B (k' k)).X_sec.label.scale d_bar (i_bar.val : ℤ) (n (k' k))
              (canonicalRadianLift (B (k' k)).X_sec.point.2) + D_init (k' k)) = (X' (k' k)).point.2 := by
          intro d₁ hd₁ h; subst hd₁; exact h
        exact hgen _ hd_eq (hbwd_hyps k).2
      exact bwdLiftOrbit_vel_fwd (a_sh (ρ k)) (b_sh (ρ k)) hd_eq (hbwd_hyps k).1 hD_k_bar hjn
    have hdisp_t : Tendsto (fun k => norm2 ((z'_k (ρ k) j - z_k (ρ k) j) - P_seq_j k)) atTop
        (𝓝 (norm2 ((scheduleLiftIter A_bar d_bar i_bar.val j z_lim0 - z_bar j) -
          τ_star • matApp (scheduleLiftDerivIter A_bar d_bar i_bar.val j z_bar0) X_bar.Y))) :=
      (hnorm_cont.tendsto _).comp (((hz'_j_tend j).sub ((hz_k_tend j).comp hρ_mono.tendsto_atTop)).sub hP_tend)
    have hvel_t : Tendsto (fun k => norm2 (H_star_seq k - H_seq_j k)) atTop
        (𝓝 (norm2 (matApp (scheduleLiftDerivIter A_bar d_bar i_bar.val j z_lim0) X_lim.Y -
          matApp (scheduleLiftDerivIter A_bar d_bar i_bar.val j z_bar0) X_bar.Y))) :=
      (hnorm_cont.tendsto _).comp (hHstar_tend.sub hH_tend)
    have hev_6 : ∀ᶠ k in atTop,
        norm2 ((z'_k (ρ k) j - z_k (ρ k) j) - P_seq_j k) ≤ K_err * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) ∧
        norm2 (H_star_seq k - H_seq_j k) ≤ K_err * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) := by
      filter_upwards [(hn_ψ_inf.comp hρ_mono.tendsto_atTop).eventually_ge_atTop j] with k hjn
      obtain ⟨_, _, hsched_k, hphase_k⟩ := hK₀ (k' k) (hk'_ge k)
      have hbd := (hbounds_k (k' k) (hk'_ge k)).1 j hj0 hjn
      have hgen : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d_bar) (i₁ : ℕ) (hi₁ : i₁ = i_bar.val),
          norm2 ((bwdLiftOrbit (X' (k' k)).label.scale d₁ i₁
              (scheduleLiftIter (B (k' k)).X_sec.label.scale d₁ i₁ (n (k' k))
                (canonicalRadianLift (B (k' k)).X_sec.point.2) + D_init (k' k)) (n (k' k)) j -
              scheduleLiftIter (B (k' k)).X_sec.label.scale d₁ i₁ j
                (canonicalRadianLift (B (k' k)).X_sec.point.2)) -
            bwdLinearForced (B (k' k)).X_sec.label.scale ((X' (k' k)).label.scale - (B (k' k)).X_sec.label.scale)
              d₁ i₁ (fun m => scheduleLiftIter (B (k' k)).X_sec.label.scale d₁ i₁ m (canonicalRadianLift (B (k' k)).X_sec.point.2))
              (D_init (k' k)) (n (k' k)) j) +
          norm2 (H_star_seq k -
            bwdLinearForced (B (k' k)).X_sec.label.scale 0 d₁ i₁
              (fun m => scheduleLiftIter (B (k' k)).X_sec.label.scale d₁ i₁ m (canonicalRadianLift (B (k' k)).X_sec.point.2))
              (δ (k' k) • (X' (k' k)).Y) (n (k' k)) j) ≤ K_err * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) →
          norm2 ((z'_k (ρ k) j - z_k (ρ k) j) - P_seq_j k) ≤ K_err * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) ∧
          norm2 (H_star_seq k - H_seq_j k) ≤ K_err * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) := by
        intro d₁ hd₁ i₁ hi₁ h; subst hd₁ hi₁; rw [hdiff_eq]
        exact ⟨(le_add_of_nonneg_right (norm2_nonneg _)).trans h, (le_add_of_nonneg_left (norm2_nonneg _)).trans h⟩
      exact hgen _ hsched_k _ hphase_k hbd.2
    exact ⟨le_of_tendsto hdisp_t (hev_6.mono fun _ h => h.1), le_of_tendsto hvel_t (hev_6.mono fun _ h => h.2)⟩
  -- Apply `canonicalCurve_eq_recenter_of_asymptotic_match` (`Step6b1b`) and conclude!
  have hid_all := canonicalCurve_eq_recenter_of_asymptotic_match hR23 hXlim_label hXlim_phase
    hreg_bar hreg_lim hz_lim0_proj C_bar C_lim hL hCpos.le hKerr_nn hE_bar_bd hY_bar_bd
    (fun j hj => (hmatch j hj).1) (fun j hj => (hmatch j hj).2)
  have hsec_eq : toLastGeOneSection X_lim = X'_bar := by
    have h1 := toLastGeOneSection_shiftDate hreg'_bar m
    have h2 : toLastGeOneSection X'_bar = X'_bar := by
      have hex : ∃ j, isLastGeOneAt γ X'_bar.encode j := ⟨0, hsec'_bar⟩
      have hd0 : lastGeOneDateCode γ X'_bar.encode = 0 := by
        simp only [lastGeOneDateCode, hex, ↓reduceDIte]
        exact isLastGeOneAt_unique (Classical.choose_spec hex) hsec'_bar
      simp only [toLastGeOneSection, hd0, shiftDate_zero]
    exact h1.trans h2
  have hX'_eq : X'_bar = borelRecenter X_bar τ_star := hsec_eq.symm.trans hid_all.2.2.2
  have hbr_t : X_bar.label.multiplier * det2 X_lim.E (deriv (C_bar.Γ 0) τ_star) = 1 := by
    rw [← hid_all.2.2.1, ← hXlim_label]; exact X_lim.bracket_one
  have hreg_t : IsScheduleRegular X_bar.label.scale X_bar.label.schedule
      (X_bar.point.1, radianLiftProj (C_bar.Γ 0 τ_star)) X_lim.E (deriv (C_bar.Γ 0) τ_star) χ'_bar := by
    rw [← hid_all.2.1, ← hid_all.2.2.1]; exact hreg_lim_cast
  have henc := (borelRecenter_spec hR23 hreg_bar C_bar hbr_t hreg_t).2.1
  exact ⟨hX'_eq, by rw [hX'_eq, henc]⟩

end SmallParameterStandardMap.R27.Step6
