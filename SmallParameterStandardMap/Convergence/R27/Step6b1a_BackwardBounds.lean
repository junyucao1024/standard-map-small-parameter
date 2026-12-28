module

public import SmallParameterStandardMap.Convergence.R27.Step6b1a1_InverseMapAndTransport

@[expose] public section

/-!
# R27 Step 6b1a (`R26` Backward Linear Decay `(4)`–`(5)` & Downward Induction `(6)`)

Continuation of `Step6b1a1_InverseMapAndTransport` (`R26` L131–162):
1. Backward forcing determinant identity `(4)` (`det2_backward_linear_eq`) and geometric tail bound.
2. Linear backward decay bound `(5)` (`linear_backward_decay_le`).
3. Duhamel telescoping (`backward_duhamel_sum`) and downward induction `(6)`
   (`backward_downward_induction`).
-/

namespace SmallParameterStandardMap.R27.Step6

open Filter Set Metric Topology Finset
open scoped BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

/-- Exact backward forcing determinant identity (`R26` eq. `(4)`):
for any transported vector `U (m+1) = M_m U m` and forced linear backward sequence
`P (m+1) = M_m P m + ΔA • b_m`,
`det2 (U j) (P j) = det2 (U n) (P n) + ΔA * ∑ m ∈ Ico j n, (U m).1 * d_{i₀ + m} * sin (z m).1`. -/
lemma det2_backward_linear_eq {A ΔA : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z U P : ℕ → ℝ × ℝ} {n : ℕ}
    (hU : ∀ m < n, U (m + 1) = matApp (scheduleLiftDeriv A d (i₀ + (m : ℤ)) (z m)) (U m))
    (hP : ∀ m < n, P (m + 1) = matApp (scheduleLiftDeriv A d (i₀ + (m : ℤ)) (z m)) (P m) +
      ΔA • (d.entry (i₀ + (m : ℤ)).natAbs * Real.sin (z m).1, (0 : ℝ))) :
    ∀ j ≤ n,
      det2 (U j) (P j) = det2 (U n) (P n) +
        ΔA * ∑ m ∈ Finset.Ico j n,
          (U m).1 * d.entry (i₀ + (m : ℤ)).natAbs * Real.sin (z m).1 := by
  intro j hj
  induction hdiff : n - j generalizing j with
  | zero =>
      have hjn : j = n := by omega
      subst hjn; simp
  | succ r ih =>
      have hjlt : j < n := by omega
      have hstep : det2 (U j) (P j) = det2 (U (j + 1)) (P (j + 1)) +
          ΔA * ((U j).1 * d.entry (i₀ + (j : ℤ)).natAbs * Real.sin (z j).1) := by
        rw [hU j hjlt, hP j hjlt]
        have h1 := backward_forcing_det2_step A d (i₀ + (j : ℤ)) (z j) (U j) (P j) ΔA
        dsimp only at h1; linarith
      rw [hstep, ih (j + 1) (by omega) (by omega), Finset.sum_eq_sum_Ico_succ_bot hjlt]
      ring

/-- Geometric tail sum bound `∑_{m=j}^{n-1} r^m ≤ r^j / (1 - r)` for `0 < r < 1`. -/
lemma sum_rpow_Ico_le {L c : ℝ} (hL : 1 < L) (hc : 0 < c) (j n : ℕ) :
    ∑ m ∈ Finset.Ico j n, L ^ (-c * (m : ℝ)) ≤ L ^ (-c * (j : ℝ)) / (1 - L ^ (-c)) := by
  have hLpos : 0 < L := zero_lt_one.trans hL
  set r : ℝ := L ^ (-c)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hLpos _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (neg_lt_zero.mpr hc)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  have hpow : ∀ m : ℕ, L ^ (-c * (m : ℝ)) = r ^ m := fun m => by
    rw [show -c * (m : ℝ) = (-c) * (m : ℝ) from rfl, Real.rpow_mul hLpos.le, Real.rpow_natCast]
  simp_rw [hpow]
  by_cases hjn : j ≤ n
  · have hshift : ∑ m ∈ Finset.Ico j n, r ^ m = r ^ j * ∑ k ∈ Finset.range (n - j), r ^ k := by
      rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_add]
    rw [hshift, geom_sum_eq hr_lt.ne]
    have hnum : (r ^ (n - j) - 1) / (r - 1) = (1 - r ^ (n - j)) / (1 - r) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hnum, ← mul_div_assoc]
    have hle1 : 1 - r ^ (n - j) ≤ 1 := by linarith [pow_nonneg hr_pos.le (n - j)]
    have : r ^ j * (1 - r ^ (n - j)) ≤ r ^ j * 1 :=
      mul_le_mul_of_nonneg_left hle1 (pow_nonneg hr_pos.le j)
    rw [mul_one] at this
    exact div_le_div_of_nonneg_right this h1mr.le
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr_pos.le j) h1mr.le

/-- **Linear backward decay bound `(5)` (`R26` L142–149):**
Given `|det2 (E_hat j) (P j)| ≤ B_det`, `|det2 (E_hat j) (H j)| ≤ B_det`, `‖P n‖ + ‖H n‖ ≤ B₀ δ`,
`|ΔA| ≤ B₀ δ`, and `δ ≤ C L^{-0.999 n}`, we obtain a uniform constant `C_lin` (independent of
`n` and `δ`) such that `‖P j‖ + ‖H j‖ ≤ C_lin L^{-0.95 j}` for all `0 ≤ j ≤ n`. -/
theorem linear_backward_decay_le {A ΔA δ : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z E_hat Y_hat P H : ℕ → ℝ × ℝ} {n : ℕ} {C L B₀ B_det : ℝ}
    (hC : 1 ≤ C) (hL : 1 < L) (hB₀ : 0 ≤ B₀) (hBdet : 0 ≤ B_det) (hδ_nn : 0 ≤ δ)
    (hδ_le : δ ≤ C * L ^ (-(999 / 1000 : ℝ) * (n : ℝ)))
    (hE_tr : ∀ m < n, E_hat (m + 1) = matApp (scheduleLiftDeriv A d (i₀ + (m : ℤ)) (z m)) (E_hat m))
    (hY_tr : ∀ m < n, Y_hat (m + 1) = matApp (scheduleLiftDeriv A d (i₀ + (m : ℤ)) (z m)) (Y_hat m))
    (hP_tr : ∀ m < n, P (m + 1) = matApp (scheduleLiftDeriv A d (i₀ + (m : ℤ)) (z m)) (P m) +
      ΔA • (d.entry (i₀ + (m : ℤ)).natAbs * Real.sin (z m).1, (0 : ℝ)))
    (hH_tr : ∀ m < n, H (m + 1) = matApp (scheduleLiftDeriv A d (i₀ + (m : ℤ)) (z m)) (H m))
    (hdet0 : det2 (E_hat 0) (Y_hat 0) = 1)
    (hY_bd : ∀ k ≤ n, norm2 (Y_hat k) ≤ C * L ^ (-(999 / 1000 : ℝ) * (k : ℝ)))
    (hE_bd : ∀ k ≤ n, norm2 (E_hat k) ≤ C * L ^ ((1002 / 1000 : ℝ) * (k : ℝ)))
    (hEP_bd : ∀ j ≤ n, |det2 (E_hat j) (P j)| ≤ B_det)
    (hEH_bd : ∀ j ≤ n, |det2 (E_hat j) (H j)| ≤ B_det)
    (hPn : norm2 (P n) ≤ B₀ * δ) (hHn : norm2 (H n) ≤ B₀ * δ) (hΔA : |ΔA| ≤ B₀ * δ) :
    let D_d : ℝ := scheduleEntryBound d
    let C_lin : ℝ := 2 * C * B_det +
      C ^ 3 * B₀ * (2 * C + D_d / (1 - L ^ (-(999 / 1000 : ℝ))))
    ∀ j ≤ n, norm2 (P j) + norm2 (H j) ≤ C_lin * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := by
  intro D_d C_lin j hj
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hCpos : 0 < C := by linarith
  have hDd_nn : 0 ≤ D_d := scheduleEntryBound_nonneg d
  have h1m : 0 < 1 - L ^ (-(999 / 1000 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))
  have hdet_k : ∀ k ≤ n, det2 (E_hat k) (Y_hat k) = 1 := by
    intro k hk; induction k with
    | zero => exact hdet0
    | succ m ih =>
        rw [hE_tr m (by omega), hY_tr m (by omega),
          det2_matApp_sl2 _ (scheduleLiftDeriv_det _ _ _ _), ih (by omega)]
  have hYP_eq := det2_backward_linear_eq hY_tr hP_tr j hj
  have hYH_eq : det2 (Y_hat j) (H j) = det2 (Y_hat n) (H n) := by
    have h0 := det2_backward_linear_eq (ΔA := 0) hY_tr
      (fun m hm => by simpa using hH_tr m hm) j hj
    simpa using h0
  have hsum_Y : ∑ m ∈ Finset.Ico j n, |(Y_hat m).1 * d.entry (i₀ + (m : ℤ)).natAbs * Real.sin (z m).1| ≤
      C * D_d * (L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) / (1 - L ^ (-(999 / 1000 : ℝ)))) := by
    calc ∑ m ∈ Finset.Ico j n, |(Y_hat m).1 * d.entry (i₀ + (m : ℤ)).natAbs * Real.sin (z m).1|
        ≤ ∑ m ∈ Finset.Ico j n, (C * D_d) * L ^ (-(999 / 1000 : ℝ) * (m : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmn : m ≤ n := (Finset.mem_Ico.mp hm).2.le
          simp only [abs_mul]
          have h1 : |(Y_hat m).1| ≤ C * L ^ (-(999 / 1000 : ℝ) * (m : ℝ)) :=
            (abs_fst_le_norm2 _).trans (hY_bd m hmn)
          have h2 : |d.entry (i₀ + (m : ℤ)).natAbs| ≤ D_d := sineSchedule_entry_abs_le d _
          have h3 : |Real.sin (z m).1| ≤ 1 := Real.abs_sin_le_one _
          have hmul1 : |(Y_hat m).1| * |d.entry (i₀ + (m : ℤ)).natAbs| ≤
              (C * L ^ (-(999 / 1000 : ℝ) * (m : ℝ))) * D_d :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          calc |(Y_hat m).1| * |d.entry (i₀ + (m : ℤ)).natAbs| * |Real.sin (z m).1|
              ≤ ((C * L ^ (-(999 / 1000 : ℝ) * (m : ℝ))) * D_d) * 1 :=
                mul_le_mul hmul1 h3 (abs_nonneg _) (by positivity)
            _ = (C * D_d) * L ^ (-(999 / 1000 : ℝ) * (m : ℝ)) := by ring
      _ = (C * D_d) * ∑ m ∈ Finset.Ico j n, L ^ (-(999 / 1000 : ℝ) * (m : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C * D_d) * (L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) / (1 - L ^ (-(999 / 1000 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (sum_rpow_Ico_le hL (by norm_num) j n) (by positivity)
  have hYP_le : |det2 (Y_hat j) (P j)| ≤
      C * B₀ * δ * (L ^ (-(999 / 1000 : ℝ) * (n : ℝ)) +
        D_d * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) / (1 - L ^ (-(999 / 1000 : ℝ)))) := by
    rw [hYP_eq]
    calc |det2 (Y_hat n) (P n) + ΔA * ∑ m ∈ Finset.Ico j n, (Y_hat m).1 * d.entry (i₀ + (m : ℤ)).natAbs * Real.sin (z m).1|
        ≤ |det2 (Y_hat n) (P n)| + |ΔA| * |∑ m ∈ Finset.Ico j n, (Y_hat m).1 * d.entry (i₀ + (m : ℤ)).natAbs * Real.sin (z m).1| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ norm2 (Y_hat n) * norm2 (P n) +
          |ΔA| * ∑ m ∈ Finset.Ico j n, |(Y_hat m).1 * d.entry (i₀ + (m : ℤ)).natAbs * Real.sin (z m).1| :=
          add_le_add (abs_det2_le _ _) (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _))
      _ ≤ (C * L ^ (-(999 / 1000 : ℝ) * (n : ℝ))) * (B₀ * δ) +
          (B₀ * δ) * (C * D_d * (L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) / (1 - L ^ (-(999 / 1000 : ℝ))))) :=
          add_le_add (mul_le_mul (hY_bd n le_rfl) hPn (norm2_nonneg _) (by positivity))
            (mul_le_mul hΔA hsum_Y (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hYH_le : |det2 (Y_hat j) (H j)| ≤ C * B₀ * δ * L ^ (-(999 / 1000 : ℝ) * (n : ℝ)) := by
    rw [hYH_eq]
    calc |det2 (Y_hat n) (H n)| ≤ norm2 (Y_hat n) * norm2 (H n) := abs_det2_le _ _
      _ ≤ (C * L ^ (-(999 / 1000 : ℝ) * (n : ℝ))) * (B₀ * δ) :=
          mul_le_mul (hY_bd n le_rfl) hHn (norm2_nonneg _) (by positivity)
      _ = _ := by ring
  have hL_nj : L ^ (-(999 / 1000 : ℝ) * (n : ℝ)) ≤ L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
    have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
    linarith
  have hδ_pow : δ * L ^ ((3 / 1000 : ℝ) * (j : ℝ)) ≤ C * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := by
    calc δ * L ^ ((3 / 1000 : ℝ) * (j : ℝ))
        ≤ (C * L ^ (-(999 / 1000 : ℝ) * (n : ℝ))) * L ^ ((3 / 1000 : ℝ) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_right hδ_le (by positivity)
      _ = C * L ^ (-(999 / 1000 : ℝ) * (n : ℝ) + (3 / 1000 : ℝ) * (j : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hLpos]
      _ ≤ C * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL.le ?_) hCpos.le
          have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
          linarith [Nat.cast_nonneg (α := ℝ) j]
  have hL_999_95 : L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) ≤ L ^ (-(95 / 100 : ℝ) * (j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hexp_vec : ∀ v : ℝ × ℝ, norm2 v ≤ |det2 (Y_hat j) v| * norm2 (E_hat j) +
      |det2 (E_hat j) v| * norm2 (Y_hat j) := fun v => by
    conv_lhs => rw [basis_expand_of_det2_eq_one (hdet_k j hj) v]
    have hskew : det2 v (Y_hat j) = -det2 (Y_hat j) v := by unfold det2; ring
    calc norm2 (det2 v (Y_hat j) • E_hat j + det2 (E_hat j) v • Y_hat j)
        ≤ norm2 (det2 v (Y_hat j) • E_hat j) + norm2 (det2 (E_hat j) v • Y_hat j) := norm2_add_le _ _
      _ = |det2 (Y_hat j) v| * norm2 (E_hat j) + |det2 (E_hat j) v| * norm2 (Y_hat j) := by
          rw [norm2_smul, norm2_smul, hskew, abs_neg]
  have hEj_pow : L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)) =
      L ^ ((3 / 1000 : ℝ) * (j : ℝ)) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  have hPj : norm2 (P j) ≤ (C * B_det + C ^ 3 * B₀ * (C + D_d / (1 - L ^ (-(999 / 1000 : ℝ))))) *
      L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := by
    have hE_part : |det2 (Y_hat j) (P j)| * norm2 (E_hat j) ≤
        C ^ 3 * B₀ * (C + D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := by
      have hYP_j : |det2 (Y_hat j) (P j)| ≤
          C * B₀ * δ * (C + D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) := by
        calc |det2 (Y_hat j) (P j)|
            ≤ C * B₀ * δ * (L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) +
                D_d * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) / (1 - L ^ (-(999 / 1000 : ℝ)))) :=
              hYP_le.trans (mul_le_mul_of_nonneg_left (add_le_add hL_nj le_rfl) (by positivity))
          _ ≤ C * B₀ * δ * (C * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) +
                D_d * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) / (1 - L ^ (-(999 / 1000 : ℝ)))) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
              have hpos : 0 ≤ L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) := by positivity
              nlinarith
          _ = _ := by ring
      calc |det2 (Y_hat j) (P j)| * norm2 (E_hat j)
          ≤ (C * B₀ * δ * (C + D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) * L ^ (-(999 / 1000 : ℝ) * (j : ℝ))) *
            (C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ))) :=
            mul_le_mul hYP_j (hE_bd j hj) (norm2_nonneg _) (by positivity)
        _ = C ^ 2 * B₀ * (C + D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) *
            (δ * (L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)))) := by ring
        _ = C ^ 2 * B₀ * (C + D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) *
            (δ * L ^ ((3 / 1000 : ℝ) * (j : ℝ))) := by rw [hEj_pow]
        _ ≤ C ^ 2 * B₀ * (C + D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) *
            (C * L ^ (-(95 / 100 : ℝ) * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left hδ_pow (by positivity)
        _ = _ := by ring
    have hY_part : |det2 (E_hat j) (P j)| * norm2 (Y_hat j) ≤
        C * B_det * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := by
      calc |det2 (E_hat j) (P j)| * norm2 (Y_hat j)
          ≤ B_det * (C * L ^ (-(999 / 1000 : ℝ) * (j : ℝ))) :=
            mul_le_mul (hEP_bd j hj) (hY_bd j hj) (norm2_nonneg _) hBdet
        _ ≤ B_det * (C * L ^ (-(95 / 100 : ℝ) * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_999_95 hCpos.le) hBdet
        _ = _ := by ring
    linarith [hexp_vec (P j)]
  have hHj : norm2 (H j) ≤ (C * B_det + C ^ 4 * B₀) * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := by
    have hE_part : |det2 (Y_hat j) (H j)| * norm2 (E_hat j) ≤
        C ^ 4 * B₀ * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := by
      have h1 : |det2 (Y_hat j) (H j)| ≤ C * B₀ * δ * L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) :=
        hYH_le.trans (mul_le_mul_of_nonneg_left hL_nj (by positivity))
      calc |det2 (Y_hat j) (H j)| * norm2 (E_hat j)
          ≤ (C * B₀ * δ * L ^ (-(999 / 1000 : ℝ) * (j : ℝ))) *
            (C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ))) :=
            mul_le_mul h1 (hE_bd j hj) (norm2_nonneg _) (by positivity)
        _ = C ^ 2 * B₀ * (δ * (L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)))) := by ring
        _ = C ^ 2 * B₀ * (δ * L ^ ((3 / 1000 : ℝ) * (j : ℝ))) := by rw [hEj_pow]
        _ ≤ C ^ 2 * B₀ * (C * L ^ (-(95 / 100 : ℝ) * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left hδ_pow (by positivity)
        _ = C ^ 3 * B₀ * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := by ring
        _ ≤ C ^ 4 * B₀ * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := by
            have hC34 : C ^ 3 ≤ C ^ 4 := by
              have hC3 : 0 ≤ C ^ 3 := by positivity
              nlinarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC34 hB₀) (by positivity)
    have hY_part : |det2 (E_hat j) (H j)| * norm2 (Y_hat j) ≤
        C * B_det * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := by
      calc |det2 (E_hat j) (H j)| * norm2 (Y_hat j)
          ≤ B_det * (C * L ^ (-(999 / 1000 : ℝ) * (j : ℝ))) :=
            mul_le_mul (hEH_bd j hj) (hY_bd j hj) (norm2_nonneg _) hBdet
        _ ≤ B_det * (C * L ^ (-(95 / 100 : ℝ) * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_999_95 hCpos.le) hBdet
        _ = _ := by ring
    linarith [hexp_vec (H j)]
  calc norm2 (P j) + norm2 (H j)
      ≤ (C * B_det + C ^ 3 * B₀ * (C + D_d / (1 - L ^ (-(999 / 1000 : ℝ))))) *
          L ^ (-(95 / 100 : ℝ) * (j : ℝ)) +
        (C * B_det + C ^ 4 * B₀) * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := add_le_add hPj hHj
    _ = C_lin * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := by simp only [C_lin]; ring

/-! ## 4. Duhamel telescoping and downward induction `(6)` (`R26` L155–162) -/

/-- Exact backward Duhamel formula for `W j - W_lin j`. -/
lemma backward_duhamel_sum {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z W W_lin : ℕ → ℝ × ℝ}
    {err : ℕ → ℝ × ℝ} {n : ℕ}
    (hinit : W n = W_lin n)
    (hstep : ∀ l < n, W l - W_lin l =
      matApp (scheduleLiftInvDeriv A d (i₀ + (l : ℤ)) (z (l + 1))) (W (l + 1) - W_lin (l + 1)) +
        err l) :
    ∀ j ≤ n,
      W j - W_lin j = ∑ l ∈ Finset.Ico j n, matApp (bwdTransportMat A d i₀ z l j) (err l) := by
  intro j hj
  induction hdiff : n - j generalizing j with
  | zero =>
      have hjn : j = n := by omega
      subst hjn; simp [hinit]
  | succ r ih =>
      have hjlt : j < n := by omega
      rw [hstep j hjlt, ih (j + 1) (by omega) (by omega), Finset.sum_eq_sum_Ico_succ_bot hjlt,
        bwdTransportMat_self, matApp_one_eq, add_comm]
      congr 1
      have hlin_sum : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (s : Finset ℕ) (f : ℕ → ℝ × ℝ),
          matApp M (∑ l ∈ s, f l) = ∑ l ∈ s, matApp M (f l) := fun M s f => by
        induction s using Finset.cons_induction with
        | empty => ext <;> simp [matApp]
        | cons a s ha ihs =>
            rw [Finset.sum_cons, Finset.sum_cons, ← ihs]
            ext <;> simp [matApp] <;> ring
      rw [hlin_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hjl : j + 1 ≤ l := (Finset.mem_Ico.mp hl).1
      obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      rw [← matApp_mul_eq, ← bwdTransportMat_step_right A d i₀ z (by omega)]

/-- **Main Deterministic Downward-Induction Theorem `(6)` (`R26` L155–162):**
Under the bin bounds `C, L > 1`, linear decay `‖P j‖ + ‖H j‖ ≤ C_lin L^{-0.95 j}`, and
`|ΔA| ≤ C_Δ L^{-0.999 n}`, setting `C₁ = 2 C_lin + 1` and choosing `J₀` so that the propagated
quadratic tail is `≤ (C₁ / 2) L^{-0.85 j}` for all `j ≥ J₀`, downward induction from `n` to `J₀`
yields for every `J₀ ≤ j ≤ n`:
1. `‖D* j‖ + ‖H* j‖ ≤ C₁ L^{-0.85 j}`, and
2. `‖D* j - P j‖ + ‖H* j - H j‖ ≤ C_quad * (C₁ + C_Δ)² * L^{-1.697 j}`. -/
theorem backward_downward_induction {A A' : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z z' E_hat Y_hat P H H_star : ℕ → ℝ × ℝ} {n J₀ : ℕ} {C L C_lin C_Δ : ℝ}
    (hC : 1 ≤ C) (hL : 1 < L) (hClin : 0 ≤ C_lin) (hCΔ : 0 ≤ C_Δ)
    (hz : ∀ k < n, z (k + 1) = scheduleLift A d (i₀ + (k : ℤ)) (z k))
    (hz' : ∀ k < n, z' k = scheduleLiftInv A' d (i₀ + (k : ℤ)) (z' (k + 1)))
    (hE_tr : ∀ k < n, E_hat (k + 1) = matApp (scheduleLiftDeriv A d (i₀ + (k : ℤ)) (z k)) (E_hat k))
    (hY_tr : ∀ k < n, Y_hat (k + 1) = matApp (scheduleLiftDeriv A d (i₀ + (k : ℤ)) (z k)) (Y_hat k))
    (hP_tr : ∀ k < n, P (k + 1) = matApp (scheduleLiftDeriv A d (i₀ + (k : ℤ)) (z k)) (P k) +
      (A' - A) • (d.entry (i₀ + (k : ℤ)).natAbs * Real.sin (z k).1, (0 : ℝ)))
    (hH_tr : ∀ k < n, H (k + 1) = matApp (scheduleLiftDeriv A d (i₀ + (k : ℤ)) (z k)) (H k))
    (hHstar_tr : ∀ k < n, H_star k = matApp (scheduleLiftInvDeriv A' d (i₀ + (k : ℤ)) (z' (k + 1))) (H_star (k + 1)))
    (hdet0 : det2 (E_hat 0) (Y_hat 0) = 1)
    (hY_bd : ∀ k ≤ n, norm2 (Y_hat k) ≤ C * L ^ (-(999 / 1000 : ℝ) * (k : ℝ)))
    (hE_bd : ∀ k ≤ n, norm2 (E_hat k) ≤ C * L ^ ((1002 / 1000 : ℝ) * (k : ℝ)))
    (hPn_init : z' n - z n = P n) (hHn_init : H_star n = H n)
    (hlin_bd : ∀ j ≤ n, norm2 (P j) + norm2 (H j) ≤ C_lin * L ^ (-(95 / 100 : ℝ) * (j : ℝ)))
    (hΔA : |A' - A| ≤ C_Δ * L ^ (-(999 / 1000 : ℝ) * (n : ℝ)))
    (hJ₀ : let C₁ := 2 * C_lin + 1
           let C_quad := 4 * C ^ 2 * scheduleEntryBound d * (|A| + 1) / (1 - L ^ (-(698 / 1000 : ℝ)))
           C_quad * (C₁ + C_Δ) ^ 2 * L ^ (-(847 / 1000 : ℝ) * (J₀ : ℝ)) ≤ C₁ / 2) :
    let C₁ := 2 * C_lin + 1
    let C_quad := 4 * C ^ 2 * scheduleEntryBound d * (|A| + 1) / (1 - L ^ (-(698 / 1000 : ℝ)))
    ∀ j, J₀ ≤ j → j ≤ n →
      norm2 (z' j - z j) + norm2 (H_star j) ≤ C₁ * L ^ (-(85 / 100 : ℝ) * (j : ℝ)) ∧
      norm2 ((z' j - z j) - P j) + norm2 (H_star j - H j) ≤
        C_quad * (C₁ + C_Δ) ^ 2 * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) := by
  intro C₁ C_quad
  have hLpos : 0 < L := zero_lt_one.trans hL
  have h1m : 0 < 1 - L ^ (-(698 / 1000 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))
  have hDd_nn : 0 ≤ scheduleEntryBound d := scheduleEntryBound_nonneg d
  have hCquad_nn : 0 ≤ C_quad := by
    dsimp only [C_quad]; positivity
  let D_star : ℕ → ℝ × ℝ := fun k => z' k - z k
  let errD : ℕ → ℝ × ℝ := fun l =>
    D_star l - matApp (scheduleLiftInvDeriv A d (i₀ + (l : ℤ)) (z (l + 1)))
      (D_star (l + 1) - (A' - A) • (d.entry (i₀ + (l : ℤ)).natAbs * Real.sin (z l).1, (0 : ℝ)))
  let errH : ℕ → ℝ × ℝ := fun l =>
    H_star l - matApp (scheduleLiftInvDeriv A d (i₀ + (l : ℤ)) (z (l + 1))) (H_star (l + 1))
  have hD_step : ∀ l < n, D_star l - P l =
      matApp (scheduleLiftInvDeriv A d (i₀ + (l : ℤ)) (z (l + 1))) (D_star (l + 1) - P (l + 1)) +
        errD l := fun l hl => by
    have hPl : P l = matApp (scheduleLiftInvDeriv A d (i₀ + (l : ℤ)) (z (l + 1)))
        (P (l + 1) - (A' - A) • (d.entry (i₀ + (l : ℤ)).natAbs * Real.sin (z l).1, (0 : ℝ))) := by
      rw [hP_tr l hl, add_sub_cancel_right, hz l hl, ← matApp_mul_eq,
        scheduleLiftInvDeriv_mul_deriv, matApp_one_eq]
    have hlin_sub : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ),
        matApp M (u - v) = matApp M u - matApp M v := fun M u v => by ext <;> simp [matApp] <;> ring
    dsimp only [errD]
    rw [hPl]
    simp only [hlin_sub]
    ext <;> simp <;> ring
  have hH_step : ∀ l < n, H_star l - H l =
      matApp (scheduleLiftInvDeriv A d (i₀ + (l : ℤ)) (z (l + 1))) (H_star (l + 1) - H (l + 1)) +
        errH l := fun l hl => by
    have hHl : H l = matApp (scheduleLiftInvDeriv A d (i₀ + (l : ℤ)) (z (l + 1))) (H (l + 1)) := by
      rw [hH_tr l hl, hz l hl, ← matApp_mul_eq, scheduleLiftInvDeriv_mul_deriv, matApp_one_eq]
    have hlin_sub : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ),
        matApp M (u - v) = matApp M u - matApp M v := fun M u v => by ext <;> simp [matApp] <;> ring
    dsimp only [errH]; rw [hHl, hlin_sub]; ext <;> simp
  have hD_duh := backward_duhamel_sum (W := D_star) (W_lin := P) (err := errD) hPn_init hD_step
  have hH_duh := backward_duhamel_sum (W := H_star) (W_lin := H) (err := errH) hHn_init hH_step
  -- Strong downward induction on `r = n - j`
  have hstrong : ∀ r : ℕ, ∀ j : ℕ, n - j = r → J₀ ≤ j → j ≤ n →
      norm2 (D_star j) + norm2 (H_star j) ≤ C₁ * L ^ (-(85 / 100 : ℝ) * (j : ℝ)) ∧
      norm2 (D_star j - P j) + norm2 (H_star j - H j) ≤
        C_quad * (C₁ + C_Δ) ^ 2 * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro j hr hj0 hjn
      have hquad_j : norm2 (D_star j - P j) + norm2 (H_star j - H j) ≤
          C_quad * (C₁ + C_Δ) ^ 2 * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) := by
        rw [hD_duh j hjn, hH_duh j hjn]
        have hterm : ∀ l ∈ Finset.Ico j n,
            norm2 (matApp (bwdTransportMat A d i₀ z l j) (errD l)) +
            norm2 (matApp (bwdTransportMat A d i₀ z l j) (errH l)) ≤
              (4 * C ^ 2 * scheduleEntryBound d * (|A| + 1) * (C₁ + C_Δ) ^ 2) *
                L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) *
                L ^ (-(698 / 1000 : ℝ) * ((l - j : ℕ) : ℝ)) := fun l hl => by
          obtain ⟨hjl, hln⟩ := Finset.mem_Ico.mp hl
          have hl1_ih : norm2 (D_star (l + 1)) + norm2 (H_star (l + 1)) ≤
              C₁ * L ^ (-(85 / 100 : ℝ) * ((l + 1 : ℕ) : ℝ)) :=
            (ih (n - (l + 1)) (by omega) (l + 1) rfl (by omega) (by omega)).1
          have hl1_le_l : L ^ (-(85 / 100 : ℝ) * ((l + 1 : ℕ) : ℝ)) ≤
              L ^ (-(85 / 100 : ℝ) * (l : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hL.le (by push_cast; linarith)
          have hΔA_l : |A' - A| ≤ C_Δ * L ^ (-(85 / 100 : ℝ) * (l : ℝ)) := by
            refine hΔA.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL.le ?_) hCΔ)
            have : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln.le
            linarith [Nat.cast_nonneg (α := ℝ) l]
          have hsum_l : norm2 (D_star (l + 1)) + norm2 (H_star (l + 1)) + |A' - A| ≤
              (C₁ + C_Δ) * L ^ (-(85 / 100 : ℝ) * (l : ℝ)) := by
            have h1 : norm2 (D_star (l + 1)) + norm2 (H_star (l + 1)) ≤
                C₁ * L ^ (-(85 / 100 : ℝ) * (l : ℝ)) :=
              hl1_ih.trans (mul_le_mul_of_nonneg_left hl1_le_l (by dsimp [C₁]; linarith))
            linarith
          have herrD_l : norm2 (errD l) ≤ scheduleEntryBound d * (|A| + 1) *
              ((C₁ + C_Δ) * L ^ (-(85 / 100 : ℝ) * (l : ℝ))) ^ 2 := by
            have hz_inv : z l = scheduleLiftInv A d (i₀ + (l : ℤ)) (z (l + 1)) := by
              rw [hz l hln, scheduleLiftInv_scheduleLift]
            have h1 := oneStep_disp_rem_le A A' d (i₀ + (l : ℤ)) (z (l + 1)) (z' (l + 1))
            dsimp only at h1
            rw [← hz_inv, ← hz' l hln] at h1
            have h2 : |d.entry (i₀ + (l : ℤ)).natAbs| ≤ scheduleEntryBound d := sineSchedule_entry_abs_le d _
            have h3 : norm2 (D_star (l + 1)) + |A' - A| ≤ (C₁ + C_Δ) * L ^ (-(85 / 100 : ℝ) * (l : ℝ)) := by
              linarith [norm2_nonneg (H_star (l + 1))]
            have h3_nn : 0 ≤ norm2 (D_star (l + 1)) + |A' - A| := add_nonneg (norm2_nonneg _) (abs_nonneg _)
            exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity))
              (pow_le_pow_left₀ h3_nn h3 2) (sq_nonneg _) (by positivity))
          have herrH_l : norm2 (errH l) ≤ scheduleEntryBound d * (|A| + 1) *
              ((C₁ + C_Δ) * L ^ (-(85 / 100 : ℝ) * (l : ℝ))) ^ 2 := by
            have h1 := oneStep_vel_rem_le A A' d (i₀ + (l : ℤ)) (z (l + 1)) (z' (l + 1)) (H_star (l + 1))
            dsimp only at h1; rw [← hHstar_tr l hln] at h1
            have h2 : |d.entry (i₀ + (l : ℤ)).natAbs| ≤ scheduleEntryBound d := sineSchedule_entry_abs_le d _
            have h3_nn : 0 ≤ norm2 (D_star (l + 1)) + norm2 (H_star (l + 1)) + |A' - A| :=
              add_nonneg (add_nonneg (norm2_nonneg _) (norm2_nonneg _)) (abs_nonneg _)
            exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity))
              (pow_le_pow_left₀ h3_nn hsum_l 2) (sq_nonneg _) (by positivity))
          have hT_D := bwdTransportMat_norm_le (by linarith) hL hz hE_tr hY_tr hdet0 hY_bd hE_bd
            hjl hln.le (errD l)
          have hT_H := bwdTransportMat_norm_le (by linarith) hL hz hE_tr hY_tr hdet0 hY_bd hE_bd
            hjl hln.le (errH l)
          have hpow_sq : ((C₁ + C_Δ) * L ^ (-(85 / 100 : ℝ) * (l : ℝ))) ^ 2 =
              (C₁ + C_Δ) ^ 2 * L ^ (-(170 / 100 : ℝ) * (l : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hLpos.le]; congr 2; push_cast; ring
          have hexp_eq :
              L ^ ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) + (3 / 1000 : ℝ) * (j : ℝ)) *
                L ^ (-(170 / 100 : ℝ) * (l : ℝ)) =
              L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) * L ^ (-(698 / 1000 : ℝ) * ((l - j : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, Nat.cast_sub hjl]; congr 1; ring
          calc norm2 (matApp (bwdTransportMat A d i₀ z l j) (errD l)) +
                norm2 (matApp (bwdTransportMat A d i₀ z l j) (errH l))
              ≤ (2 * C ^ 2) * L ^ ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) + (3 / 1000 : ℝ) * (j : ℝ)) *
                  (norm2 (errD l) + norm2 (errH l)) := by linarith
            _ ≤ (2 * C ^ 2) * L ^ ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) + (3 / 1000 : ℝ) * (j : ℝ)) *
                  (2 * (scheduleEntryBound d * (|A| + 1) * ((C₁ + C_Δ) * L ^ (-(85 / 100 : ℝ) * (l : ℝ))) ^ 2)) := by
                refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (4 * C ^ 2 * scheduleEntryBound d * (|A| + 1) * (C₁ + C_Δ) ^ 2) *
                  (L ^ ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) + (3 / 1000 : ℝ) * (j : ℝ)) *
                    L ^ (-(170 / 100 : ℝ) * (l : ℝ))) := by rw [hpow_sq]; ring
            _ = _ := by rw [hexp_eq]; ring
        calc norm2 (∑ l ∈ Finset.Ico j n, matApp (bwdTransportMat A d i₀ z l j) (errD l)) +
              norm2 (∑ l ∈ Finset.Ico j n, matApp (bwdTransportMat A d i₀ z l j) (errH l))
            ≤ (∑ l ∈ Finset.Ico j n, norm2 (matApp (bwdTransportMat A d i₀ z l j) (errD l))) +
              (∑ l ∈ Finset.Ico j n, norm2 (matApp (bwdTransportMat A d i₀ z l j) (errH l))) :=
              add_le_add (norm2_sum_le _ _) (norm2_sum_le _ _)
          _ = ∑ l ∈ Finset.Ico j n,
                (norm2 (matApp (bwdTransportMat A d i₀ z l j) (errD l)) +
                 norm2 (matApp (bwdTransportMat A d i₀ z l j) (errH l))) :=
              (Finset.sum_add_distrib).symm
          _ ≤ ∑ l ∈ Finset.Ico j n,
                ((4 * C ^ 2 * scheduleEntryBound d * (|A| + 1) * (C₁ + C_Δ) ^ 2) *
                  L ^ (-(1697 / 1000 : ℝ) * (j : ℝ))) *
                L ^ (-(698 / 1000 : ℝ) * ((l - j : ℕ) : ℝ)) := Finset.sum_le_sum hterm
          _ = ((4 * C ^ 2 * scheduleEntryBound d * (|A| + 1) * (C₁ + C_Δ) ^ 2) *
                L ^ (-(1697 / 1000 : ℝ) * (j : ℝ))) *
              ∑ l ∈ Finset.Ico j n, L ^ (-(698 / 1000 : ℝ) * ((l - j : ℕ) : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ((4 * C ^ 2 * scheduleEntryBound d * (|A| + 1) * (C₁ + C_Δ) ^ 2) *
                L ^ (-(1697 / 1000 : ℝ) * (j : ℝ))) * (1 / (1 - L ^ (-(698 / 1000 : ℝ)))) := by
              have hshift_sum : ∑ l ∈ Finset.Ico j n, L ^ (-(698 / 1000 : ℝ) * ((l - j : ℕ) : ℝ)) =
                  ∑ k ∈ Finset.Ico 0 (n - j), L ^ (-(698 / 1000 : ℝ) * (k : ℝ)) := by
                rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
                simp only [Nat.sub_zero, add_tsub_cancel_left, zero_add]
              rw [hshift_sum]
              have hgeo := sum_rpow_Ico_le hL (c := (698 / 1000 : ℝ)) (by norm_num) 0 (n - j)
              simp only [Nat.cast_zero, mul_zero, Real.rpow_zero] at hgeo
              exact mul_le_mul_of_nonneg_left hgeo (by positivity)
          _ = C_quad * (C₁ + C_Δ) ^ 2 * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) := by
              dsimp only [C_quad]; ring
      refine ⟨?_, hquad_j⟩
      have htri : norm2 (D_star j) + norm2 (H_star j) ≤
          (norm2 (P j) + norm2 (H j)) + (norm2 (D_star j - P j) + norm2 (H_star j - H j)) := by
        have h1 : norm2 (D_star j) ≤ norm2 (D_star j - P j) + norm2 (P j) := by
          simpa [sub_add_cancel] using norm2_add_le (D_star j - P j) (P j)
        have h2 : norm2 (H_star j) ≤ norm2 (H_star j - H j) + norm2 (H j) := by
          simpa [sub_add_cancel] using norm2_add_le (H_star j - H j) (H j)
        linarith
      have hlin_j : norm2 (P j) + norm2 (H j) ≤ (C₁ / 2) * L ^ (-(85 / 100 : ℝ) * (j : ℝ)) := by
        calc norm2 (P j) + norm2 (H j)
            ≤ C_lin * L ^ (-(95 / 100 : ℝ) * (j : ℝ)) := hlin_bd j hjn
          _ ≤ (C₁ / 2) * L ^ (-(85 / 100 : ℝ) * (j : ℝ)) := by
              have hC_half : C_lin ≤ C₁ / 2 := by dsimp [C₁]; linarith
              have hpow : L ^ (-(95 / 100 : ℝ) * (j : ℝ)) ≤ L ^ (-(85 / 100 : ℝ) * (j : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
              gcongr
      have hquad_half : C_quad * (C₁ + C_Δ) ^ 2 * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) ≤
          (C₁ / 2) * L ^ (-(85 / 100 : ℝ) * (j : ℝ)) := by
        have hsplit : L ^ (-(1697 / 1000 : ℝ) * (j : ℝ)) =
            L ^ (-(847 / 1000 : ℝ) * (j : ℝ)) * L ^ (-(85 / 100 : ℝ) * (j : ℝ)) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
        rw [hsplit, ← mul_assoc]
        have hj_pow : L ^ (-(847 / 1000 : ℝ) * (j : ℝ)) ≤ L ^ (-(847 / 1000 : ℝ) * (J₀ : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
          have : (J₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
          linarith
        have hpre : C_quad * (C₁ + C_Δ) ^ 2 * L ^ (-(847 / 1000 : ℝ) * (j : ℝ)) ≤ C₁ / 2 :=
          (mul_le_mul_of_nonneg_left hj_pow (by positivity)).trans hJ₀
        exact mul_le_mul_of_nonneg_right hpre (Real.rpow_pos_of_pos hLpos _).le
      linarith
  exact fun j hj0 hjn => hstrong (n - j) j rfl hj0 hjn

end SmallParameterStandardMap.R27.Step6
