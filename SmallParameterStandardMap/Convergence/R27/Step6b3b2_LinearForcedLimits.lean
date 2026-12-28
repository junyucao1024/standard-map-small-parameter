module

public import SmallParameterStandardMap.Convergence.R27.Step6b3b1_LiftAndShiftCont

@[expose] public section

/-!
# R27 Step 6b3b2 (Limits of Backward Forced Linearized Orbits `P_k j → τ_* Y_bar j` and `H_k j → Y_bar j`)

Extracts the two core linearized limit lemmas used in `Step6b3b_SubseqIdentification`:
1. `tendsto_bwdLinearForced_disp`: under uniform `MagOrbitBounds`, normalized Taylor errors `(2) → 0`,
   `δ_k → 0`, `n_k → ∞`, and `v_k + borelAlpha(X_k, V_k, κ_k) u_k → τ_*`, the backward forced
   linearized displacement `P_k j` converges to `τ_* • Y_bar j`.
2. `tendsto_bwdLinearForced_vel`: under the same bounds and `‖Y'_k - Y_k‖ → 0`, the backward
   unforced linearized velocity `H_k j` converges to `Y_bar j`.
-/

namespace SmallParameterStandardMap.R27.Step6

open Filter Set Metric Topology Finset
open scoped BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

private lemma det2_E_hat_Y_hat_eq_one {γ : ℝ} {X : LabeledCrossing γ} {δ L C : ℝ} {n : ℕ}
    (B : MagOrbitBounds X δ L C n) {d_bar : SineSchedule} {i_bar : Fin d_bar.period} (j : ℕ) :
    det2
      (matApp (scheduleLiftDerivIter B.X_sec.label.scale d_bar i_bar.val j
        (canonicalRadianLift B.X_sec.point.2)) (B.X_sec.label.multiplier • B.X_sec.E))
      (matApp (scheduleLiftDerivIter B.X_sec.label.scale d_bar i_bar.val j
        (canonicalRadianLift B.X_sec.point.2)) B.X_sec.Y) = 1 := by
  induction j with
  | zero =>
      have h1 := B.X_sec.bracket_one
      dsimp only [scheduleLiftDerivIter]; rw [matApp_one_eq, matApp_one_eq]
      unfold det2 at h1 ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith
  | succ t ih =>
      change det2 (matApp (scheduleLiftDeriv _ _ _ _ * _) _) (matApp (scheduleLiftDeriv _ _ _ _ * _) _) = 1
      rw [matApp_mul_eq, matApp_mul_eq, det2_matApp_sl2 _ (scheduleLiftDeriv_det _ _ _ _)]
      exact ih

private lemma E_hat_and_sin_entry_eq {γ : ℝ} {X : LabeledCrossing γ} {δ L C : ℝ} {n : ℕ}
    (B : MagOrbitBounds X δ L C n) {d_bar : SineSchedule} {i_bar : Fin d_bar.period}
    (hsched : B.X_sec.label.schedule = d_bar) (hphase : B.X_sec.point.1.val = i_bar.val)
    {t : ℕ} (ht : t ≤ n) :
    matApp (scheduleLiftDerivIter B.X_sec.label.scale d_bar i_bar.val t
        (canonicalRadianLift B.X_sec.point.2)) (B.X_sec.label.multiplier • B.X_sec.E) =
      (δ⁻¹ * X.label.multiplier) • (X.shiftDate (-((n - t : ℕ) : ℤ))).E ∧
    Real.sin (scheduleLiftIter B.X_sec.label.scale d_bar i_bar.val t
        (canonicalRadianLift B.X_sec.point.2)).1 =
      sineRad (X.shiftDate (-((n - t : ℕ) : ℤ))).point.2.1 ∧
    d_bar.entry ((i_bar.val : ℤ) + (t : ℤ)).natAbs =
      X.label.schedule.entry (X.shiftDate (-((n - t : ℕ) : ℤ))).point.1.val := by
  have hgen : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d_bar) (i₁ : ℕ) (hi₁ : i₁ = i_bar.val),
      (matApp (scheduleLiftDerivIter B.X_sec.label.scale d₁ i₁ t
          (canonicalRadianLift B.X_sec.point.2)) (B.X_sec.label.multiplier • B.X_sec.E) =
        (δ⁻¹ * X.label.multiplier) • (X.shiftDate (-((n - t : ℕ) : ℤ))).E ∧
       Real.sin (scheduleLiftIter B.X_sec.label.scale d₁ i₁ t
          (canonicalRadianLift B.X_sec.point.2)).1 =
        sineRad (X.shiftDate (-((n - t : ℕ) : ℤ))).point.2.1 ∧
       d₁.entry ((i₁ : ℤ) + (t : ℤ)).natAbs =
        X.label.schedule.entry (X.shiftDate (-((n - t : ℕ) : ℤ))).point.1.val) →
      (matApp (scheduleLiftDerivIter B.X_sec.label.scale d_bar i_bar.val t
          (canonicalRadianLift B.X_sec.point.2)) (B.X_sec.label.multiplier • B.X_sec.E) =
        (δ⁻¹ * X.label.multiplier) • (X.shiftDate (-((n - t : ℕ) : ℤ))).E ∧
       Real.sin (scheduleLiftIter B.X_sec.label.scale d_bar i_bar.val t
          (canonicalRadianLift B.X_sec.point.2)).1 =
        sineRad (X.shiftDate (-((n - t : ℕ) : ℤ))).point.2.1 ∧
       d_bar.entry ((i_bar.val : ℤ) + (t : ℤ)).natAbs =
        X.label.schedule.entry (X.shiftDate (-((n - t : ℕ) : ℤ))).point.1.val) := by
    intro d₁ hd₁ i₁ hi₁ h; subst hd₁ hi₁; exact h
  refine hgen _ hsched _ hphase ?_
  have hsh := B.X_sec_shift_nat_point_and_Y t
  have hX_sh : B.X_sec.shiftDate (t : ℤ) =
      (X.shiftDate (-((n - t : ℕ) : ℤ))).heightShift (Real.log δ) := by
    rw [B.hX_sec, shiftDate_add, show -(n : ℤ) + (t : ℤ) = -((n - t : ℕ) : ℤ) by omega,
      heightShift_shiftDate]
  refine ⟨?_, ?_, ?_⟩
  · have hms : matApp (scheduleLiftDerivIter B.X_sec.label.scale B.X_sec.label.schedule
        B.X_sec.point.1.val t (canonicalRadianLift B.X_sec.point.2))
        (B.X_sec.label.multiplier • B.X_sec.E) =
        B.X_sec.label.multiplier • (B.X_sec.shiftDate (t : ℤ)).E := by
      rw [hsh.2.2.1]; ext <;> simp [matApp] <;> ring
    rw [hms, B.label_eq, hX_sh]
    simp [LabeledCrossing.heightShift, Real.exp_neg, Real.exp_log B.hδ, smul_smul, mul_comm]
  · have hp1 : (((scheduleLiftIter B.X_sec.label.scale B.X_sec.label.schedule
        B.X_sec.point.1.val t (canonicalRadianLift B.X_sec.point.2)).1 : ℝ) : RadianCircle) =
        (X.shiftDate (-((n - t : ℕ) : ℤ))).point.2.1 := by
      have h2' := congrArg Prod.fst hsh.2.1
      rw [hX_sh] at h2'; exact h2'.symm
    rw [← hp1]; exact (Real.sin_periodic.lift_coe _).symm
  · have hi1 : (B.X_sec.point.1.val + t) % B.X_sec.label.schedule.period =
        (X.shiftDate (-((n - t : ℕ) : ℤ))).point.1.val := by
      have h1' := hsh.1; rw [hX_sh] at h1'; exact h1'.symm
    have hnn : ((B.X_sec.point.1.val : ℤ) + (t : ℤ)).natAbs = B.X_sec.point.1.val + t := by omega
    rw [← hi1, hnn]
    have hs_eq : B.X_sec.label.schedule = X.label.schedule := congrArg RigidityLabel.schedule B.label_eq
    generalize B.X_sec.point.1.val = m0
    rw [hs_eq]
    cases hsd : X.label.schedule <;> simp [SineSchedule.entry, SineSchedule.period]

private lemma tendsto_zero_of_norm2_tendsto_zero {f : ℕ → ℝ × ℝ}
    (hnorm0 : Tendsto (fun k => norm2 (f k)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 (0 : ℝ × ℝ)) := by
  refine (Metric.tendsto_nhds.mpr fun ε hε => ?_).prodMk_nhds (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  · filter_upwards [hnorm0.eventually (Iio_mem_nhds hε)] with k hk
    rw [Real.dist_eq, sub_zero]; exact (abs_fst_le_norm2 _).trans_lt hk
  · filter_upwards [hnorm0.eventually (Iio_mem_nhds hε)] with k hk
    rw [Real.dist_eq, sub_zero]; exact (abs_snd_le_norm2 _).trans_lt hk

/-- Limit of backward forced linearized displacement `P_k j → τ_* • Y_bar j` (`R26` L156–164). -/
lemma tendsto_bwdLinearForced_disp {γ : ℝ}
    {δ : ℕ → ℝ} {X X' : ℕ → LabeledCrossing γ} {V : ℕ → ℝ × ℝ} {κ u v : ℕ → ℝ}
    {D_init : ℕ → ℝ × ℝ} {n : ℕ → ℕ} {L C C_0 τ_star : ℝ}
    {d_bar : SineSchedule} {i_bar : Fin d_bar.period} {Y_bar_j : ℝ × ℝ} (j : ℕ)
    (B : ∀ k, MagOrbitBounds (X k) (δ k) L C (n k))
    (hregX : ∀ k, ∃ χ, IsScheduleRegular (X k).label.scale (X k).label.schedule (X k).point (X k).E (X k).Y χ)
    (hC₀ : 1 ≤ C_0)
    (hsched_bar : ∀ k, (B k).X_sec.label.schedule = d_bar)
    (hphase_bar : ∀ k, (B k).X_sec.point.1.val = i_bar.val)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hn_inf : Tendsto n atTop atTop)
    (hbd_uv : ∀ k, |u k| ≤ C_0 ∧ |v k| ≤ C_0 ∧ |κ k| ≤ C_0 ∧ norm2 (V k) ≤ C_0 ∧
      norm2 (X k).E ≤ C_0 ∧ norm2 (X k).Y ≤ C_0)
    (hA_lt : ∀ k, |((X' k).label.scale - (X k).label.scale) - δ k * u k * κ k| / δ k < 1)
    (hD_lt : ∀ k, norm2 (D_init k - δ k • (u k • V k + v k • (X k).Y)) / δ k < 1)
    (herr_A : Tendsto (fun k => |((X' k).label.scale - (X k).label.scale) - δ k * u k * κ k| / δ k) atTop (𝓝 0))
    (herr_D : Tendsto (fun k => norm2 (D_init k - δ k • (u k • V k + v k • (X k).Y)) / δ k) atTop (𝓝 0))
    (hlim_τ : Tendsto (fun k => v k + borelAlpha γ (X k).encode (V k) (κ k) * u k) atTop (𝓝 τ_star))
    (hYhat_tend : Tendsto (fun k => matApp (scheduleLiftDerivIter (B k).X_sec.label.scale d_bar i_bar.val j
      (canonicalRadianLift (B k).X_sec.point.2)) (B k).X_sec.Y) atTop (𝓝 Y_bar_j)) :
    Tendsto (fun k => bwdLinearForced (B k).X_sec.label.scale
      ((X' k).label.scale - (B k).X_sec.label.scale) d_bar i_bar.val
      (fun m => scheduleLiftIter (B k).X_sec.label.scale d_bar i_bar.val m
        (canonicalRadianLift (B k).X_sec.point.2)) (D_init k) (n k) j) atTop (𝓝 (τ_star • Y_bar_j)) := by
  have hL : 1 < L := (B 0).hL
  have hC : 1 ≤ C := (B 0).hC
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let D_d := scheduleEntryBound d_bar
  have hDd_nn : 0 ≤ D_d := scheduleEntryBound_nonneg d_bar
  have h1m : 0 < 1 - L ^ (-(999 / 1000 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))
  let B₀ : ℝ := 2 * C_0 ^ 2 + C_0 + 1
  let z0_seq : ℕ → ℕ → ℝ × ℝ := fun k m =>
    scheduleLiftIter (B k).X_sec.label.scale d_bar i_bar.val m (canonicalRadianLift (B k).X_sec.point.2)
  let P_seq : ℕ → ℕ → ℝ × ℝ := fun k =>
    bwdLinearForced (B k).X_sec.label.scale ((X' k).label.scale - (B k).X_sec.label.scale)
      d_bar i_bar.val (z0_seq k) (D_init k) (n k)
  let E_hat_seq : ℕ → ℕ → ℝ × ℝ := fun k m =>
    matApp (scheduleLiftDerivIter (B k).X_sec.label.scale d_bar i_bar.val m
      (canonicalRadianLift (B k).X_sec.point.2)) ((B k).X_sec.label.multiplier • (B k).X_sec.E)
  let Y_hat_seq : ℕ → ℕ → ℝ × ℝ := fun k m =>
    matApp (scheduleLiftDerivIter (B k).X_sec.label.scale d_bar i_bar.val m
      (canonicalRadianLift (B k).X_sec.point.2)) (B k).X_sec.Y
  have hEP_tend : Tendsto (fun k => det2 (E_hat_seq k j) (P_seq k j)) atTop (𝓝 τ_star) := by
    have hdiff_zero : Tendsto (fun k => det2 (E_hat_seq k j) (P_seq k j) -
        (v k + borelAlpha γ (X k).encode (V k) (κ k) * u k)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have htail_t : Tendsto (fun k => (C_0 ^ 2 * C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) *
          L ^ (-(999 / 1000 : ℝ) * ((n k - j : ℕ) : ℝ))) atTop (𝓝 0) := by
        have hsub_inf : Tendsto (fun k => n k - j) atTop atTop := (tendsto_sub_atTop_nat j).comp hn_inf
        have hpow : Tendsto (fun r : ℕ => L ^ (-(999 / 1000 : ℝ) * (r : ℝ))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun r : ℕ => (L ^ (-(999 / 1000 : ℝ))) ^ r) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos hLpos _).le
              (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))
          exact h1.congr fun r => by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
        simpa using (hpow.comp hsub_inf).const_mul (C_0 ^ 2 * C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ))))
      let C_err1 : ℝ := C * C_0 + C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ))) + 1
      have hCerr1_pos : 0 < C_err1 := by dsimp [C_err1]; positivity
      filter_upwards [hn_inf.eventually_ge_atTop j,
        herr_D.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / (3 * C_err1))),
        herr_A.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / (3 * C_err1))),
        htail_t.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with k hjn hD_e hA_e htail_e
      rw [Real.dist_eq, sub_zero]
      obtain ⟨hu_b, hv_b, hκ_b, hV_b, hE_b, _⟩ := hbd_uv k
      have hδk : 0 < δ k := (B k).hδ
      have h4 := det2_backward_linear_eq
        (A := (B k).X_sec.label.scale) (ΔA := (X' k).label.scale - (B k).X_sec.label.scale)
        (d := d_bar) (i₀ := i_bar.val) (z := z0_seq k) (U := E_hat_seq k) (P := P_seq k) (n := n k)
        (fun t _ => by dsimp only [E_hat_seq, z0_seq, scheduleLiftDerivIter]; rw [matApp_mul_eq])
        (fun t ht => bwdLinearForced_fwd (z := z0_seq k) (fun _ _ => rfl) (D_init k) ht) j hjn
      dsimp only [P_seq] at h4; rw [bwdLinearForced_self] at h4
      have hE_eq_m : ∀ t ≤ n k, E_hat_seq k t =
          ((δ k)⁻¹ * (X k).label.multiplier) • ((X k).shiftDate (-((n k - t : ℕ) : ℤ))).E ∧
          Real.sin (z0_seq k t).1 = sineRad ((X k).shiftDate (-((n k - t : ℕ) : ℤ))).point.2.1 ∧
          d_bar.entry ((i_bar.val : ℤ) + (t : ℤ)).natAbs =
            (X k).label.schedule.entry ((X k).shiftDate (-((n k - t : ℕ) : ℤ))).point.1.val :=
        fun t ht => E_hat_and_sin_entry_eq (B k) (hsched_bar k) (hphase_bar k) ht
      obtain ⟨χ_k, hreg_k⟩ := hregX k
      obtain ⟨hsum_α, hα_eq⟩ := borelAlpha_summable_and_eq_of_regular hreg_k (V k) (κ k)
      let term_α : ℕ → ℝ := fun r =>
        let X_r := (X k).shiftDate (-(r + 1 : ℤ))
        ((X k).label.multiplier * X_r.E.1) * (X k).label.schedule.entry X_r.point.1.val * sineRad X_r.point.2.1
      have hfin_eq : ∑ t ∈ Finset.Ico j (n k),
            (E_hat_seq k t).1 * d_bar.entry ((i_bar.val : ℤ) + (t : ℤ)).natAbs * Real.sin (z0_seq k t).1 =
          (δ k)⁻¹ * ∑ r ∈ Finset.range (n k - j), term_α r := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => n k - 1 - t) (fun t ht => ?_) (fun a ha b hb h => ?_)
          (fun r hr => ?_) (fun t ht => ?_)
        · rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
        · rw [Finset.mem_Ico] at ha hb; omega
        · rw [Finset.mem_range] at hr
          exact ⟨n k - 1 - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · rw [Finset.mem_Ico] at ht
          obtain ⟨hE1, hsin1, hd1⟩ := hE_eq_m t ht.2.le
          rw [hE1, hsin1, hd1]
          have hidx : -((n k - t : ℕ) : ℤ) = -((n k - 1 - t : ℕ) + 1 : ℤ) := by omega
          dsimp only [term_α]; rw [hidx]
          simp only [Prod.smul_fst, smul_eq_mul]; ring
      have htsum_split : ∑' r : ℕ, term_α r =
          (∑ r ∈ Finset.range (n k - j), term_α r) + ∑' r : ℕ, term_α (r + (n k - j)) :=
        (hsum_α.sum_add_tsum_nat_add (n k - j)).symm
      have hEn : E_hat_seq k (n k) = (δ k)⁻¹ • ((X k).label.multiplier • (X k).E) := by
        have := (hE_eq_m (n k) le_rfl).1; simpa [shiftDate_zero, smul_smul] using this
      have hpart1 : |det2 (E_hat_seq k (n k)) (D_init k) -
          (v k + det2 ((X k).label.multiplier • (X k).E) (V k) * u k)| < ε / 3 := by
        rw [hEn]
        have hlin_id : det2 ((δ k)⁻¹ • ((X k).label.multiplier • (X k).E))
            (δ k • (u k • V k + v k • (X k).Y)) =
            v k + det2 ((X k).label.multiplier • (X k).E) (V k) * u k := by
          have hbr := (X k).bracket_one
          unfold det2 at hbr ⊢
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          have hne : δ k ≠ 0 := hδk.ne'
          field_simp [hne]; linear_combination v k * hbr
        rw [← hlin_id]
        have hsub_det : det2 ((δ k)⁻¹ • ((X k).label.multiplier • (X k).E)) (D_init k) -
            det2 ((δ k)⁻¹ • ((X k).label.multiplier • (X k).E))
              (δ k • (u k • V k + v k • (X k).Y)) =
            (δ k)⁻¹ * det2 ((X k).label.multiplier • (X k).E)
              (D_init k - δ k • (u k • V k + v k • (X k).Y)) := by
          unfold det2; simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hsub_det, abs_mul, abs_inv, abs_of_pos hδk]
        have hterm_nn : 0 ≤ C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ))) := by positivity
        calc (δ k)⁻¹ * |det2 ((X k).label.multiplier • (X k).E) _|
            ≤ (δ k)⁻¹ * (norm2 ((X k).label.multiplier • (X k).E) *
                norm2 (D_init k - δ k • (u k • V k + v k • (X k).Y))) :=
              mul_le_mul_of_nonneg_left (abs_det2_le _ _) (inv_nonneg.mpr hδk.le)
          _ = norm2 ((X k).label.multiplier • (X k).E) *
                (norm2 (D_init k - δ k • (u k • V k + v k • (X k).Y)) / δ k) := by ring
          _ ≤ (C * C_0) * (norm2 (D_init k - δ k • (u k • V k + v k • (X k).Y)) / δ k) := by
              rw [norm2_smul]
              exact mul_le_mul_of_nonneg_right (mul_le_mul (B k).hd₀_hi hE_b (norm2_nonneg _) hCpos.le)
                (div_nonneg (norm2_nonneg _) hδk.le)
          _ ≤ C_err1 * (norm2 (D_init k - δ k • (u k • V k + v k • (X k).Y)) / δ k) :=
              mul_le_mul_of_nonneg_right (by dsimp [C_err1]; linarith) (div_nonneg (norm2_nonneg _) hδk.le)
          _ < C_err1 * (ε / (3 * C_err1)) := mul_lt_mul_of_pos_left hD_e hCerr1_pos
          _ = ε / 3 := by field_simp [hCerr1_pos.ne']
      have hterm_bd : ∀ r : ℕ, |term_α r| ≤ C ^ 2 * D_d * L ^ (-(999 / 1000 : ℝ) * ((r + 1 : ℕ) : ℝ)) := fun r => by
        dsimp only [term_α]
        rw [abs_mul, abs_mul, abs_mul]
        have h1 : |((X k).shiftDate (-(r + 1 : ℤ))).E.1| ≤ C * L ^ (-(999 / 1000 : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
          have := (B k).hE_bwd (r + 1)
          have hcast : -((r + 1 : ℕ) : ℤ) = -(r + 1 : ℤ) := by push_cast; ring
          rw [hcast] at this; exact (abs_fst_le_norm2 _).trans this
        have h2 : |(X k).label.schedule.entry ((X k).shiftDate (-(r + 1 : ℤ))).point.1.val| ≤ D_d := by
          have hs_eq : (X k).label.schedule = d_bar := by rw [← (B k).label_eq, hsched_bar k]
          rw [hs_eq]; exact sineSchedule_entry_abs_le d_bar _
        have h3 : |sineRad ((X k).shiftDate (-(r + 1 : ℤ))).point.2.1| ≤ 1 := by
          obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective ((X k).shiftDate (-(r + 1 : ℤ))).point.2.1
          rw [← hx]; change |Real.sin_periodic.lift (x : RadianCircle)| ≤ 1
          rw [Real.sin_periodic.lift_coe]; exact Real.abs_sin_le_one x
        have h4' := mul_le_mul (B k).hd₀_hi h1 (abs_nonneg _) hCpos.le
        have h5' := mul_le_mul h4' h2 (abs_nonneg _) (by positivity)
        have h6' := mul_le_mul h5' h3 (abs_nonneg _) (by positivity)
        exact h6'.trans_eq (by ring)
      have hsum_bd : |∑ r ∈ Finset.range (n k - j), term_α r| ≤
          C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ))) := by
        calc _ ≤ ∑ r ∈ Finset.range (n k - j), |term_α r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r ∈ Finset.range (n k - j), C ^ 2 * D_d * L ^ (-(999 / 1000 : ℝ) * (r : ℝ)) := by
              refine Finset.sum_le_sum fun r _ => (hterm_bd r).trans ?_
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL.le (by push_cast; linarith)) (by positivity)
          _ = (C ^ 2 * D_d) * ∑ r ∈ Finset.Ico 0 (n k - j), L ^ (-(999 / 1000 : ℝ) * (r : ℝ)) := by
              rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
          _ ≤ (C ^ 2 * D_d) * (1 / (1 - L ^ (-(999 / 1000 : ℝ)))) :=
              mul_le_mul_of_nonneg_left (by simpa using sum_rpow_Ico_le hL (by norm_num : (0 : ℝ) < 999 / 1000) 0 (n k - j)) (by positivity)
          _ = _ := by ring
      have hpart2 : |(((X' k).label.scale - (X k).label.scale) / δ k - u k * κ k) *
          ∑ r ∈ Finset.range (n k - j), term_α r| < ε / 3 := by
        rw [abs_mul]
        have hdiv : |((X' k).label.scale - (X k).label.scale) / δ k - u k * κ k| =
            |((X' k).label.scale - (X k).label.scale) - δ k * u k * κ k| / δ k := by
          rw [show ((X' k).label.scale - (X k).label.scale) / δ k - u k * κ k =
            (((X' k).label.scale - (X k).label.scale) - δ k * u k * κ k) / δ k by field_simp [hδk.ne'],
            abs_div, abs_of_pos hδk]
        rw [hdiv]
        calc _ ≤ (|((X' k).label.scale - (X k).label.scale) - δ k * u k * κ k| / δ k) *
                (C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) :=
              mul_le_mul_of_nonneg_left hsum_bd (by positivity)
          _ ≤ (|((X' k).label.scale - (X k).label.scale) - δ k * u k * κ k| / δ k) * C_err1 :=
              mul_le_mul_of_nonneg_left (by dsimp [C_err1]; nlinarith [hCpos, hC₀]) (by positivity)
          _ < (ε / (3 * C_err1)) * C_err1 := mul_lt_mul_of_pos_right hA_e hCerr1_pos
          _ = ε / 3 := by field_simp [hCerr1_pos.ne']
      have hpart3 : |u k * κ k * ∑' r : ℕ, term_α (r + (n k - j))| < ε / 3 := by
        have htsum_tail : |∑' r : ℕ, term_α (r + (n k - j))| ≤
            (C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) * L ^ (-(999 / 1000 : ℝ) * ((n k - j : ℕ) : ℝ)) := by
          have hdom : Summable (fun r : ℕ => C ^ 2 * D_d * L ^ (-(999 / 1000 : ℝ) * ((n k - j : ℕ) : ℝ)) *
              (L ^ (-(999 / 1000 : ℝ))) ^ r) :=
            (summable_geometric_of_lt_one (Real.rpow_pos_of_pos hLpos _).le
              (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))).mul_left _
          have htsum_le : ∑' r : ℕ, |term_α (r + (n k - j))| ≤
              ∑' r : ℕ, C ^ 2 * D_d * L ^ (-(999 / 1000 : ℝ) * ((n k - j : ℕ) : ℝ)) *
                (L ^ (-(999 / 1000 : ℝ))) ^ r :=
            Summable.tsum_le_tsum (fun r => (hterm_bd (r + (n k - j))).trans (by
              have h1 : L ^ (-(999 / 1000 : ℝ) * (((r + (n k - j)) + 1 : ℕ) : ℝ)) ≤
                  L ^ (-(999 / 1000 : ℝ) * ((n k - j : ℕ) : ℝ)) * (L ^ (-(999 / 1000 : ℝ))) ^ r := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
                exact Real.rpow_le_rpow_of_exponent_le hL.le (by push_cast; linarith)
              exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)))
              (hsum_α.abs.comp_injective (add_left_injective _)) hdom
          have habs_le : |∑' r : ℕ, term_α (r + (n k - j))| ≤ ∑' r : ℕ, |term_α (r + (n k - j))| := by
            have h1 := norm_tsum_le_tsum_norm (hsum_α.norm.comp_injective (add_left_injective (n k - j)))
            simpa only [Real.norm_eq_abs, Function.comp_def] using h1
          refine (habs_le.trans htsum_le).trans_eq ?_
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_pos_of_pos hLpos _).le
            (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))]
          ring
        rw [abs_mul, abs_mul]
        calc |u k| * |κ k| * |∑' r : ℕ, term_α (r + (n k - j))|
            ≤ (C_0 * C_0) * ((C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) *
                L ^ (-(999 / 1000 : ℝ) * ((n k - j : ℕ) : ℝ))) :=
              mul_le_mul (mul_le_mul hu_b hκ_b (abs_nonneg _) (by positivity)) htsum_tail (abs_nonneg _) (by positivity)
          _ = (C_0 ^ 2 * C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) *
                L ^ (-(999 / 1000 : ℝ) * ((n k - j : ℕ) : ℝ)) := by ring
          _ < ε / 3 := htail_e
      have htotal_eq : det2 (E_hat_seq k j) (P_seq k j) -
          (v k + borelAlpha γ (X k).encode (V k) (κ k) * u k) =
          (det2 (E_hat_seq k (n k)) (D_init k) -
            (v k + det2 ((X k).label.multiplier • (X k).E) (V k) * u k)) +
          (((X' k).label.scale - (X k).label.scale) / δ k - u k * κ k) *
            (∑ r ∈ Finset.range (n k - j), term_α r) -
          u k * κ k * ∑' r : ℕ, term_α (r + (n k - j)) := by
        rw [h4, hfin_eq, hα_eq, htsum_split, (B k).label_eq]; ring
      rw [htotal_eq]
      have htri1 := abs_sub_le ((det2 (E_hat_seq k (n k)) (D_init k) -
          (v k + det2 ((X k).label.multiplier • (X k).E) (V k) * u k)) +
          (((X' k).label.scale - (X k).label.scale) / δ k - u k * κ k) *
            (∑ r ∈ Finset.range (n k - j), term_α r))
          0 (u k * κ k * ∑' r : ℕ, term_α (r + (n k - j)))
      simp only [sub_zero, zero_sub, abs_neg] at htri1
      have htri2 := abs_add_le (det2 (E_hat_seq k (n k)) (D_init k) -
          (v k + det2 ((X k).label.multiplier • (X k).E) (V k) * u k))
          ((((X' k).label.scale - (X k).label.scale) / δ k - u k * κ k) *
            (∑ r ∈ Finset.range (n k - j), term_α r))
      linarith
    simpa using hdiff_zero.add hlim_τ
  have hPY_zero : Tendsto (fun k => det2 (P_seq k j) (Y_hat_seq k j) • E_hat_seq k j) atTop (𝓝 (0 : ℝ × ℝ)) := by
    refine tendsto_zero_of_norm2_tendsto_zero ?_
    let C_py : ℝ := C ^ 2 * B₀ * (1 + D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) * L ^ ((1002 / 1000 : ℝ) * (j : ℝ))
    have hle : ∀ᶠ k in atTop,
        norm2 (det2 (P_seq k j) (Y_hat_seq k j) • E_hat_seq k j) ≤ C_py * δ k := by
      filter_upwards [hn_inf.eventually_ge_atTop j] with k hjn
      have hδk : 0 < δ k := (B k).hδ
      obtain ⟨hu_b, hv_b, hκ_b, hV_b, _, hY_b⟩ := hbd_uv k
      have hYP := det2_backward_linear_eq
        (A := (B k).X_sec.label.scale) (ΔA := (X' k).label.scale - (B k).X_sec.label.scale)
        (d := d_bar) (i₀ := i_bar.val) (z := z0_seq k) (U := Y_hat_seq k) (P := P_seq k) (n := n k)
        (fun t _ => by dsimp only [Y_hat_seq, z0_seq, scheduleLiftDerivIter]; rw [matApp_mul_eq])
        (fun t ht => bwdLinearForced_fwd (z := z0_seq k) (fun _ _ => rfl) (D_init k) ht) j hjn
      dsimp only [P_seq] at hYP; rw [bwdLinearForced_self] at hYP
      have hE_j : norm2 (E_hat_seq k j) ≤ C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)) := by
        have hgen : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d_bar) (i₁ : ℕ) (hi₁ : i₁ = i_bar.val),
            norm2 (matApp (scheduleLiftDerivIter (B k).X_sec.label.scale d₁ i₁ j
              (canonicalRadianLift (B k).X_sec.point.2)) ((B k).X_sec.label.multiplier • (B k).X_sec.E)) ≤
              C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)) →
            norm2 (E_hat_seq k j) ≤ C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)) := by intro d₁ hd₁ i₁ hi₁ h; subst hd₁ hi₁; exact h
        exact hgen _ (hsched_bar k) _ (hphase_bar k) ((B k).hE_sec_fwd j)
      have hY_t : ∀ t : ℕ, norm2 (Y_hat_seq k t) ≤ C * L ^ (-(999 / 1000 : ℝ) * (t : ℝ)) := fun t => by
        have hgen : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d_bar) (i₁ : ℕ) (hi₁ : i₁ = i_bar.val),
            norm2 (matApp (scheduleLiftDerivIter (B k).X_sec.label.scale d₁ i₁ t
              (canonicalRadianLift (B k).X_sec.point.2)) (B k).X_sec.Y) ≤
              C * L ^ (-(999 / 1000 : ℝ) * (t : ℝ)) →
            norm2 (Y_hat_seq k t) ≤ C * L ^ (-(999 / 1000 : ℝ) * (t : ℝ)) := by intro d₁ hd₁ i₁ hi₁ h; subst hd₁ hi₁; exact h
        exact hgen _ (hsched_bar k) _ (hphase_bar k) ((B k).hY_sec_fwd t)
      have hD_le : norm2 (D_init k) ≤ B₀ * δ k := by
        have h1 : norm2 (D_init k - δ k • (u k • V k + v k • (X k).Y)) < δ k :=
          (div_lt_one hδk).mp (hD_lt k)
        have h2 : norm2 (δ k • (u k • V k + v k • (X k).Y)) ≤ 2 * C_0 ^ 2 * δ k := by
          rw [norm2_smul, abs_of_pos hδk]
          have htri : norm2 (u k • V k + v k • (X k).Y) ≤ |u k| * norm2 (V k) + |v k| * norm2 (X k).Y := by
            calc _ ≤ norm2 (u k • V k) + norm2 (v k • (X k).Y) := norm2_add_le _ _
              _ = _ := by rw [norm2_smul, norm2_smul]
          have h3 : |u k| * norm2 (V k) ≤ C_0 ^ 2 :=
            (mul_le_mul hu_b hV_b (norm2_nonneg _) (by positivity)).trans_eq (by ring)
          have h4 : |v k| * norm2 (X k).Y ≤ C_0 ^ 2 :=
            (mul_le_mul hv_b hY_b (norm2_nonneg _) (by positivity)).trans_eq (by ring)
          nlinarith
        have htri : norm2 (D_init k) ≤ norm2 (D_init k - δ k • (u k • V k + v k • (X k).Y)) +
            norm2 (δ k • (u k • V k + v k • (X k).Y)) := by
          simpa [sub_add_cancel] using norm2_add_le (D_init k - δ k • (u k • V k + v k • (X k).Y))
            (δ k • (u k • V k + v k • (X k).Y))
        dsimp [B₀]; nlinarith [hC₀]
      have hΔA_le : |(X' k).label.scale - (B k).X_sec.label.scale| ≤ B₀ * δ k := by
        rw [(B k).label_eq]
        have h1 : |((X' k).label.scale - (X k).label.scale) - δ k * u k * κ k| < δ k :=
          (div_lt_one hδk).mp (hA_lt k)
        have h2 : |δ k * u k * κ k| ≤ C_0 ^ 2 * δ k := by
          rw [abs_mul, abs_mul, abs_of_pos hδk]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hu_b hδk.le) hκ_b (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have h3 := abs_sub_abs_le_abs_sub ((X' k).label.scale - (X k).label.scale) (δ k * u k * κ k)
        dsimp [B₀]; nlinarith [hC₀]
      have hdet_le : |det2 (P_seq k j) (Y_hat_seq k j)| ≤
          C * B₀ * (1 + D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) * δ k := by
        have hanti : det2 (P_seq k j) (Y_hat_seq k j) = -det2 (Y_hat_seq k j) (P_seq k j) := by unfold det2; ring
        rw [hanti, abs_neg, hYP]
        have h1 : |det2 (Y_hat_seq k (n k)) (D_init k)| ≤ C * B₀ * δ k := by
          calc _ ≤ norm2 (Y_hat_seq k (n k)) * norm2 (D_init k) := abs_det2_le _ _
            _ ≤ C * (B₀ * δ k) := by
                have hYn : norm2 (Y_hat_seq k (n k)) ≤ C := (hY_t (n k)).trans (by
                  have hle1 : L ^ (-(999 / 1000 : ℝ) * (n k : ℝ)) ≤ 1 :=
                    Real.rpow_le_one_of_one_le_of_nonpos hL.le (by nlinarith [Nat.cast_nonneg (α := ℝ) (n k)])
                  nlinarith)
                exact mul_le_mul hYn hD_le (norm2_nonneg _) hCpos.le
            _ = _ := by ring
        have h2 : ∑ t ∈ Finset.Ico j (n k),
              |(Y_hat_seq k t).1 * d_bar.entry ((i_bar.val : ℤ) + (t : ℤ)).natAbs * Real.sin (z0_seq k t).1| ≤
            C * D_d / (1 - L ^ (-(999 / 1000 : ℝ))) := by
          calc _ ≤ ∑ t ∈ Finset.Ico j (n k), (C * D_d) * L ^ (-(999 / 1000 : ℝ) * (t : ℝ)) := by
                refine Finset.sum_le_sum fun t _ => ?_
                rw [abs_mul, abs_mul]
                have ht1 := (abs_fst_le_norm2 _).trans (hY_t t)
                have ht2 := sineSchedule_entry_abs_le d_bar ((i_bar.val : ℤ) + (t : ℤ)).natAbs
                have ht3 := Real.abs_sin_le_one (z0_seq k t).1
                exact (mul_le_mul (mul_le_mul ht1 ht2 (abs_nonneg _) (by positivity)) ht3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
            _ = (C * D_d) * ∑ t ∈ Finset.Ico j (n k), L ^ (-(999 / 1000 : ℝ) * (t : ℝ)) := (Finset.mul_sum _ _ _).symm
            _ ≤ (C * D_d) * (1 / (1 - L ^ (-(999 / 1000 : ℝ)))) := by
                refine mul_le_mul_of_nonneg_left ((sum_rpow_Ico_le hL (by norm_num) j (n k)).trans ?_) (by positivity)
                exact div_le_div_of_nonneg_right
                  (Real.rpow_le_one_of_one_le_of_nonpos hL.le (by nlinarith [Nat.cast_nonneg (α := ℝ) j])) h1m.le
            _ = _ := by ring
        calc _ ≤ |det2 (Y_hat_seq k (n k)) (D_init k)| +
                |(X' k).label.scale - (B k).X_sec.label.scale| *
                  ∑ t ∈ Finset.Ico j (n k), |(Y_hat_seq k t).1 * d_bar.entry ((i_bar.val : ℤ) + (t : ℤ)).natAbs * Real.sin (z0_seq k t).1| := by
              refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ ≤ C * B₀ * δ k + (B₀ * δ k) * (C * D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) :=
              add_le_add h1 (mul_le_mul hΔA_le h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
          _ = _ := by ring
      rw [norm2_smul]
      exact (mul_le_mul hdet_le hE_j (norm2_nonneg _) (by positivity)).trans_eq (by dsimp [C_py]; ring)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm2_nonneg _) hle (by simpa using hδ0.const_mul C_py)
  have hexp_P : ∀ k, P_seq k j = det2 (P_seq k j) (Y_hat_seq k j) • E_hat_seq k j +
      det2 (E_hat_seq k j) (P_seq k j) • Y_hat_seq k j := fun k =>
    basis_expand_of_det2_eq_one (det2_E_hat_Y_hat_eq_one (B k) j) (P_seq k j)
  simpa [zero_add] using (hPY_zero.add (hEP_tend.smul hYhat_tend)).congr fun k => (hexp_P k).symm

/-- Limit of backward unforced linearized velocity `H_k j → Y_bar j` (`R26` L156–164). -/
lemma tendsto_bwdLinearForced_vel {γ : ℝ}
    {δ : ℕ → ℝ} {X X' : ℕ → LabeledCrossing γ} {n : ℕ → ℕ} {L C C_0 : ℝ}
    {d_bar : SineSchedule} {i_bar : Fin d_bar.period} {Y_bar_j : ℝ × ℝ} (j : ℕ)
    (B : ∀ k, MagOrbitBounds (X k) (δ k) L C (n k))
    (hsched_bar : ∀ k, (B k).X_sec.label.schedule = d_bar)
    (hphase_bar : ∀ k, (B k).X_sec.point.1.val = i_bar.val)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hn_inf : Tendsto n atTop atTop)
    (hE_b : ∀ k, norm2 (X k).E ≤ C_0)
    (hY'_b : ∀ k, norm2 (X' k).Y ≤ C_0)
    (herr_Y : Tendsto (fun k => norm2 ((X' k).Y - (X k).Y)) atTop (𝓝 0))
    (hYhat_tend : Tendsto (fun k => matApp (scheduleLiftDerivIter (B k).X_sec.label.scale d_bar i_bar.val j
      (canonicalRadianLift (B k).X_sec.point.2)) (B k).X_sec.Y) atTop (𝓝 Y_bar_j)) :
    Tendsto (fun k => bwdLinearForced (B k).X_sec.label.scale 0 d_bar i_bar.val
      (fun m => scheduleLiftIter (B k).X_sec.label.scale d_bar i_bar.val m
        (canonicalRadianLift (B k).X_sec.point.2)) (δ k • (X' k).Y) (n k) j) atTop (𝓝 Y_bar_j) := by
  have hL : 1 < L := (B 0).hL
  have hC : 1 ≤ C := (B 0).hC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let z0_seq : ℕ → ℕ → ℝ × ℝ := fun k m =>
    scheduleLiftIter (B k).X_sec.label.scale d_bar i_bar.val m (canonicalRadianLift (B k).X_sec.point.2)
  let H_seq : ℕ → ℕ → ℝ × ℝ := fun k =>
    bwdLinearForced (B k).X_sec.label.scale 0 d_bar i_bar.val (z0_seq k) (δ k • (X' k).Y) (n k)
  let E_hat_seq : ℕ → ℕ → ℝ × ℝ := fun k m =>
    matApp (scheduleLiftDerivIter (B k).X_sec.label.scale d_bar i_bar.val m
      (canonicalRadianLift (B k).X_sec.point.2)) ((B k).X_sec.label.multiplier • (B k).X_sec.E)
  let Y_hat_seq : ℕ → ℕ → ℝ × ℝ := fun k m =>
    matApp (scheduleLiftDerivIter (B k).X_sec.label.scale d_bar i_bar.val m
      (canonicalRadianLift (B k).X_sec.point.2)) (B k).X_sec.Y
  have hC0_nn : 0 ≤ C_0 := (norm2_nonneg _).trans (hY'_b 0)
  have hEH_tend : Tendsto (fun k => det2 (E_hat_seq k j) (H_seq k j)) atTop (𝓝 1) := by
    have hdiff0 : Tendsto (fun k => det2 (E_hat_seq k j) (H_seq k j) - 1) atTop (𝓝 0) := by
      have hle : ∀ᶠ k in atTop, |det2 (E_hat_seq k j) (H_seq k j) - 1| ≤
          (C * C_0) * norm2 ((X' k).Y - (X k).Y) := by
        filter_upwards [hn_inf.eventually_ge_atTop j] with k hjn
        have hδk : 0 < δ k := (B k).hδ
        have h4 := det2_backward_linear_eq (ΔA := 0)
          (A := (B k).X_sec.label.scale) (d := d_bar) (i₀ := i_bar.val) (z := z0_seq k)
          (U := E_hat_seq k) (P := H_seq k) (n := n k)
          (fun t _ => by dsimp only [E_hat_seq, z0_seq, scheduleLiftDerivIter]; rw [matApp_mul_eq])
          (fun t ht => by simpa using bwdLinearForced_fwd (ΔA := 0) (z := z0_seq k) (fun _ _ => rfl) (δ k • (X' k).Y) ht) j hjn
        dsimp only [H_seq] at h4; rw [zero_mul, add_zero, bwdLinearForced_self] at h4
        have hEn : E_hat_seq k (n k) = (δ k)⁻¹ • ((X k).label.multiplier • (X k).E) := by
          have := (E_hat_and_sin_entry_eq (B k) (hsched_bar k) (hphase_bar k) le_rfl).1
          simpa [shiftDate_zero, smul_smul] using this
        rw [h4, hEn]
        have h1 : det2 ((δ k)⁻¹ • ((X k).label.multiplier • (X k).E)) (δ k • (X' k).Y) - 1 =
            det2 ((X k).label.multiplier • (X k).E) ((X' k).Y - (X k).Y) := by
          have hbr := (X k).bracket_one
          unfold det2 at hbr ⊢; simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          have hne : δ k ≠ 0 := hδk.ne'
          field_simp [hne]; linear_combination hbr
        rw [h1]
        calc _ ≤ norm2 ((X k).label.multiplier • (X k).E) * norm2 ((X' k).Y - (X k).Y) := abs_det2_le _ _
          _ ≤ (C * C_0) * norm2 ((X' k).Y - (X k).Y) := by
              rw [norm2_smul]
              exact mul_le_mul_of_nonneg_right (mul_le_mul (B k).hd₀_hi (hE_b k) (norm2_nonneg _) hCpos.le) (norm2_nonneg _)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
          (hle.mono fun k hk => (Real.norm_eq_abs _).le.trans hk)
          (by simpa using herr_Y.const_mul (C * C_0)))
    have hadd := hdiff0.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [sub_add_cancel, zero_add] using hadd
  have hHY_zero : Tendsto (fun k => det2 (H_seq k j) (Y_hat_seq k j) • E_hat_seq k j) atTop (𝓝 (0 : ℝ × ℝ)) := by
    refine tendsto_zero_of_norm2_tendsto_zero ?_
    let C_hy : ℝ := C ^ 2 * C_0 * L ^ ((1002 / 1000 : ℝ) * (j : ℝ))
    have hle : ∀ᶠ k in atTop,
        norm2 (det2 (H_seq k j) (Y_hat_seq k j) • E_hat_seq k j) ≤ C_hy * δ k := by
      filter_upwards [hn_inf.eventually_ge_atTop j] with k hjn
      have hδk : 0 < δ k := (B k).hδ
      have hYH := det2_backward_linear_eq (ΔA := 0)
        (A := (B k).X_sec.label.scale) (d := d_bar) (i₀ := i_bar.val) (z := z0_seq k)
        (U := Y_hat_seq k) (P := H_seq k) (n := n k)
        (fun t _ => by dsimp only [Y_hat_seq, z0_seq, scheduleLiftDerivIter]; rw [matApp_mul_eq])
        (fun t ht => by simpa using bwdLinearForced_fwd (ΔA := 0) (z := z0_seq k) (fun _ _ => rfl) (δ k • (X' k).Y) ht) j hjn
      dsimp only [H_seq] at hYH; rw [zero_mul, add_zero, bwdLinearForced_self] at hYH
      have hE_j : norm2 (E_hat_seq k j) ≤ C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)) := by
        have hgen : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d_bar) (i₁ : ℕ) (hi₁ : i₁ = i_bar.val),
            norm2 (matApp (scheduleLiftDerivIter (B k).X_sec.label.scale d₁ i₁ j
              (canonicalRadianLift (B k).X_sec.point.2)) ((B k).X_sec.label.multiplier • (B k).X_sec.E)) ≤
              C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)) →
            norm2 (E_hat_seq k j) ≤ C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ)) := by intro d₁ hd₁ i₁ hi₁ h; subst hd₁ hi₁; exact h
        exact hgen _ (hsched_bar k) _ (hphase_bar k) ((B k).hE_sec_fwd j)
      have hYn : norm2 (Y_hat_seq k (n k)) ≤ C := by
        have hgen : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d_bar) (i₁ : ℕ) (hi₁ : i₁ = i_bar.val),
            norm2 (matApp (scheduleLiftDerivIter (B k).X_sec.label.scale d₁ i₁ (n k)
              (canonicalRadianLift (B k).X_sec.point.2)) (B k).X_sec.Y) ≤
              C * L ^ (-(999 / 1000 : ℝ) * (n k : ℝ)) →
            norm2 (Y_hat_seq k (n k)) ≤ C := by
          intro d₁ hd₁ i₁ hi₁ h; subst hd₁ hi₁
          exact h.trans (by
            have hle1 : L ^ (-(999 / 1000 : ℝ) * (n k : ℝ)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hL.le (by nlinarith [Nat.cast_nonneg (α := ℝ) (n k)])
            nlinarith)
        exact hgen _ (hsched_bar k) _ (hphase_bar k) ((B k).hY_sec_fwd (n k))
      have hdet_le : |det2 (H_seq k j) (Y_hat_seq k j)| ≤ C * C_0 * δ k := by
        have hanti : det2 (H_seq k j) (Y_hat_seq k j) = -det2 (Y_hat_seq k j) (H_seq k j) := by unfold det2; ring
        rw [hanti, abs_neg, hYH]
        calc _ ≤ norm2 (Y_hat_seq k (n k)) * norm2 (δ k • (X' k).Y) := abs_det2_le _ _
          _ = norm2 (Y_hat_seq k (n k)) * (δ k * norm2 (X' k).Y) := by rw [norm2_smul, abs_of_pos hδk]
          _ ≤ C * (δ k * C_0) := mul_le_mul hYn (mul_le_mul_of_nonneg_left (hY'_b k) hδk.le)
                (mul_nonneg hδk.le (norm2_nonneg _)) hCpos.le
          _ = _ := by ring
      rw [norm2_smul]
      exact (mul_le_mul hdet_le hE_j (norm2_nonneg _) (by positivity)).trans_eq (by dsimp [C_hy]; ring)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm2_nonneg _) hle (by simpa using hδ0.const_mul C_hy)
  have hexp_H : ∀ k, H_seq k j = det2 (H_seq k j) (Y_hat_seq k j) • E_hat_seq k j +
      det2 (E_hat_seq k j) (H_seq k j) • Y_hat_seq k j := fun k =>
    basis_expand_of_det2_eq_one (det2_E_hat_Y_hat_eq_one (B k) j) (H_seq k j)
  simpa [zero_add, one_smul] using (hHY_zero.add (hEH_tend.smul hYhat_tend)).congr fun k => (hexp_H k).symm

end SmallParameterStandardMap.R27.Step6
