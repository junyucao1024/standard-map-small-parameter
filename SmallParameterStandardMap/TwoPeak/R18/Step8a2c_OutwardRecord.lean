module

public import SmallParameterStandardMap.TwoPeak.R18.Step8a2a_OutwardDrop

@[expose] public section

/-!
# `R18` Step 8a2c: Outward Record Predicate `IsOutwardRecordAt` (`R12` eq. (4), `R17` L75–86)

Deduces the exact `IsOutwardRecordAt F k_s orb (e o_start) o_start goNeg ℓ_n C_out` predicate
for `o_end` and ANY bounded date shift `|o_start - o_end| ≤ K_shift` (`R12` eq. (4) &
`R17` L75–86), combining the outward drop & `(4/3)`-time bounds (`Step8a2a`, `Step8a2b`)
with the height-frame shear bound `eucOpNorm_transferMat_le_of_stepMax`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- One-step height change bound `|h (t + 1) - h t| ≤ log (2 * stepBound (orb t))` along a
consistent section orbit. -/
private lemma abs_h_step_le_log_two_stepBound {d_plus d_minus h_mult b : ℝ → ℝ} {C k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k_s orb h e) (t : ℤ) :
    |h (t + 1) - h t| ≤ Real.log (2 * (F.sec k_s).stepBound (orb t)) := by
  have hnorm_le : eucOpNorm ((F.sec k_s).returnDeriv (orb t)) ≤ 2 * (F.sec k_s).stepBound (orb t) := by
    simpa only [eucOpNorm, sl2OpNorm] using returnDeriv_opNorm_le_two_stepBound_of_cons hcons t
  have hMe : matApp ((F.sec k_s).returnDeriv (orb t)) (e t) = Real.exp (h (t + 1) - h t) • e (t + 1) :=
    (hcons.2 t).2.2.2.2.2.1
  have hup : Real.exp (h (t + 1) - h t) ≤ 2 * (F.sec k_s).stepBound (orb t) := by
    have h1 : norm2 (matApp ((F.sec k_s).returnDeriv (orb t)) (e t)) = Real.exp (h (t + 1) - h t) := by
      rw [hMe, norm2_smul_eq, abs_of_pos (Real.exp_pos _), (hcons.2 (t + 1)).2.2.2.2.1, mul_one]
    have h2 := norm2_matApp_le_eucOpNorm ((F.sec k_s).returnDeriv (orb t)) (e t)
    rw [h1, (hcons.2 t).2.2.2.2.1, mul_one] at h2
    exact h2.trans hnorm_le
  have hlo : Real.exp (h t - h (t + 1)) ≤ 2 * (F.sec k_s).stepBound (orb t) := by
    have hMinv : matApp ((F.sec k_s).returnDeriv (orb t))⁻¹ (e (t + 1)) = Real.exp (h t - h (t + 1)) • e t := by
      have h1 := transferMat_app_e hcons (t + 1) t
      have hinv : transferMat (F.sec k_s).returnDeriv orb (t + 1) t = ((F.sec k_s).returnDeriv (orb t))⁻¹ := by
        rw [transferMat_inv_eq (fun u => (hcons.2 u).2.2.2.1) t (t + 1)]
        have hstep1 : transferMat (F.sec k_s).returnDeriv orb t (t + 1) = (F.sec k_s).returnDeriv (orb t) := by
          simp [transferMat, forwardTransfer]
        rw [hstep1]
      rwa [hinv] at h1
    have h1 : norm2 (matApp ((F.sec k_s).returnDeriv (orb t))⁻¹ (e (t + 1))) = Real.exp (h t - h (t + 1)) := by
      rw [hMinv, norm2_smul_eq, abs_of_pos (Real.exp_pos _), (hcons.2 t).2.2.2.2.1, mul_one]
    have h2 := norm2_matApp_le_eucOpNorm ((F.sec k_s).returnDeriv (orb t))⁻¹ (e (t + 1))
    rw [h1, (hcons.2 (t + 1)).2.2.2.2.1, mul_one] at h2
    rw [eucOpNorm_inv_of_det_one (hcons.2 t).2.2.2.1] at h2
    exact h2.trans hnorm_le
  rw [abs_le]; constructor
  · have := Real.log_le_log (Real.exp_pos _) hlo; rw [Real.log_exp] at this; linarith
  · have := Real.log_le_log (Real.exp_pos _) hup; rw [Real.log_exp] at this; linarith

/-- Height variation bound `|h t - h o_end| ≤ K_shift * log (2 C_B (2 + K_shift)^{C_B})` for any
date `t` within `K_shift` of `o_end`. -/
private lemma abs_h_sub_le_of_near {d_plus d_minus h_mult b : ℝ → ℝ} {C k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k_s orb h e)
    {C_B : ℝ} (hCB1 : 1 ≤ C_B) {o_end : ℤ} {K_shift : ℕ}
    (hstep_poly : ∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤ C_B * (2 + ((t - o_end).natAbs : ℝ)) ^ C_B)
    {t : ℤ} (ht : (t - o_end).natAbs ≤ K_shift) :
    |h t - h o_end| ≤ (K_shift : ℝ) * Real.log (2 * C_B * (2 + (K_shift : ℝ)) ^ C_B) := by
  have hsb_pos : ∀ u : ℤ, 0 < 2 * (F.sec k_s).stepBound (orb u) := fun u => by
    have h2 : 2 ≤ (F.sec k_s).stepBound (orb u) := (hcons.2 u).2.2.2.2.2.2.1; linarith
  have hlog_sh_nn : 0 ≤ Real.log (2 * C_B * (2 + (K_shift : ℝ)) ^ C_B) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ (2 + (K_shift : ℝ)) ^ C_B :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K_shift]) (by linarith)
      nlinarith)
  have hind : ∀ d : ℕ, d ≤ K_shift → ∀ sgn : ℤ, (sgn = -1 ∨ sgn = 1) →
      |h (o_end + sgn * (d : ℤ)) - h o_end| ≤ (d : ℝ) * Real.log (2 * C_B * (2 + (K_shift : ℝ)) ^ C_B) := fun d hd sgn hsgn => by
    induction d with
    | zero => simp
    | succ m ih =>
      have hstep_m : |h (o_end + sgn * ((m + 1 : ℕ) : ℤ)) - h (o_end + sgn * (m : ℤ))| ≤
          Real.log (2 * C_B * (2 + (K_shift : ℝ)) ^ C_B) := by
        rcases hsgn with rfl | rfl
        · have heq : o_end + (-1 : ℤ) * (m : ℤ) = (o_end + (-1 : ℤ) * ((m + 1 : ℕ) : ℤ)) + 1 := by omega
          rw [abs_sub_comm, heq]
          refine (abs_h_step_le_log_two_stepBound hcons _).trans (Real.log_le_log (hsb_pos _) ?_)
          have h1 := hstep_poly (o_end + (-1 : ℤ) * ((m + 1 : ℕ) : ℤ))
          have hnat : ((o_end + (-1 : ℤ) * ((m + 1 : ℕ) : ℤ) - o_end).natAbs : ℝ) ≤ (K_shift : ℝ) := by
            exact_mod_cast (show (o_end + (-1 : ℤ) * ((m + 1 : ℕ) : ℤ) - o_end).natAbs ≤ K_shift by omega)
          have hpow := Real.rpow_le_rpow (by positivity)
            (by linarith : 2 + ((o_end + (-1 : ℤ) * ((m + 1 : ℕ) : ℤ) - o_end).natAbs : ℝ) ≤ 2 + (K_shift : ℝ)) (by linarith : 0 ≤ C_B)
          nlinarith
        · have heq : o_end + (1 : ℤ) * ((m + 1 : ℕ) : ℤ) = (o_end + (1 : ℤ) * (m : ℤ)) + 1 := by omega
          rw [heq]
          refine (abs_h_step_le_log_two_stepBound hcons _).trans (Real.log_le_log (hsb_pos _) ?_)
          have h1 := hstep_poly (o_end + (1 : ℤ) * (m : ℤ))
          have hnat : ((o_end + (1 : ℤ) * (m : ℤ) - o_end).natAbs : ℝ) ≤ (K_shift : ℝ) := by
            exact_mod_cast (show (o_end + (1 : ℤ) * (m : ℤ) - o_end).natAbs ≤ K_shift by omega)
          have hpow := Real.rpow_le_rpow (by positivity)
            (by linarith : 2 + ((o_end + (1 : ℤ) * (m : ℤ) - o_end).natAbs : ℝ) ≤ 2 + (K_shift : ℝ)) (by linarith : 0 ≤ C_B)
          nlinarith
      have htri := abs_add_le (h (o_end + sgn * ((m + 1 : ℕ) : ℤ)) - h (o_end + sgn * (m : ℤ)))
        (h (o_end + sgn * (m : ℤ)) - h o_end)
      rw [sub_add_sub_cancel] at htri
      have hprev := ih (Nat.le_of_succ_le hd)
      push_cast at hstep_m htri ⊢; linarith
  by_cases hle : o_end ≤ t
  · have h1 := hind (t - o_end).natAbs ht 1 (Or.inr rfl)
    rw [show o_end + (1 : ℤ) * ((t - o_end).natAbs : ℤ) = t by omega] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hlog_sh_nn)
  · have h1 := hind (t - o_end).natAbs ht (-1) (Or.inl rfl)
    rw [show o_end + (-1 : ℤ) * ((t - o_end).natAbs : ℤ) = t by omega] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hlog_sh_nn)

/-- Outward transfer matrix operator norm bound (`R12` L119–123): turns the height-frame shear
bound + `(4/3)`-time bound + drop bound into `eucOpNorm T_out ≤ C_out * exp((1005/1000) * P_rec)`. -/
private lemma outward_transfer_norm_bound {d_plus d_minus h_mult b : ℝ → ℝ} {C k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k_s orb h e)
    {C_B C₃ M_sh C_t P_u : ℝ} (hCB1 : 1 ≤ C_B) (_hC3 : 0 ≤ C₃) (_hM_sh : 1 ≤ M_sh) (hCt1 : 1 ≤ C_t)
    (hP_nn : 0 ≤ P_u)
    {o_end o_start : ℤ} {K_shift : ℕ} (goNeg : Bool) (u : ℕ)
    (hstep_poly : ∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤ C_B * (2 + ((t - o_end).natAbs : ℝ)) ^ C_B)
    (hshift : (o_start - o_end).natAbs ≤ K_shift)
    (hdrop_u : P_u - (h o_start - h (if goNeg then o_start - (u : ℤ) else o_start + (u : ℤ))) ≤
      (1 / 1000 : ℝ) * P_u + (C₃ + 5 * M_sh))
    (htime_u : (u : ℝ) ≤ C_t * (2 + P_u) ^ (4 / 3 : ℝ))
    (hm₀ : ∀ t : ℤ, min o_start (if goNeg then o_start - (u : ℤ) else o_start + (u : ℤ)) ≤ t →
      t ≤ max o_start (if goNeg then o_start - (u : ℤ) else o_start + (u : ℤ)) → h o_start - P_u ≤ h t) :
    let A_poly : ℝ := (2 * C_t + 2) * (C_B * (2 + (K_shift : ℝ) + C_t) ^ C_B)
    let P_poly : ℝ := (4 / 3 : ℝ) * (C_B + 1)
    let T_pe : ℝ := polyExpThresh A_poly P_poly (1 / 1000 : ℝ)
    eucOpNorm (transferMat (F.sec k_s).returnDeriv orb o_start (if goNeg then o_start - (u : ℤ) else o_start + (u : ℤ))) ≤
      (A_poly * (2 + T_pe) ^ P_poly * Real.exp (C₃ + 5 * M_sh + 2)) *
        Real.exp ((1005 / 1000 : ℝ) * P_u) := by
  intro A_poly P_poly T_pe
  let d_u : ℤ := if goNeg then o_start - (u : ℤ) else o_start + (u : ℤ)
  let m₀ : ℝ := h o_start - P_u
  let M_step : ℝ := C_B * (2 + (K_shift : ℝ) + (u : ℝ)) ^ C_B
  have hM1 : 1 ≤ M_step := by
    have : (1 : ℝ) ≤ (2 + (K_shift : ℝ) + (u : ℝ)) ^ C_B :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K_shift, Nat.cast_nonneg (α := ℝ) u]) (by linarith)
    dsimp only [M_step]; nlinarith
  have hstep_M : ∀ t : ℤ, min o_start d_u ≤ t → t < max o_start d_u → (F.sec k_s).stepBound (orb t) ≤ M_step := fun t ht1 ht2 => by
    have hdist : ((t - o_end).natAbs : ℝ) ≤ (K_shift : ℝ) + (u : ℝ) := by
      have : (t - o_end).natAbs ≤ K_shift + u := by dsimp only [d_u] at ht1 ht2; cases goNeg <;> simp at ht1 ht2 <;> omega
      exact_mod_cast this
    exact (hstep_poly t).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by linarith))
  have hT_raw := eucOpNorm_transferMat_le_of_stepMax hcons o_start d_u hM1 hm₀ hstep_M
  have hnat_u : ((d_u - o_start).natAbs : ℝ) = (u : ℝ) := by
    have : (d_u - o_start).natAbs = u := by dsimp only [d_u]; cases goNeg <;> simp
    exact_mod_cast this
  rw [hnat_u] at hT_raw
  have hpow1 : (1 : ℝ) ≤ (2 + P_u) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hu2_le : 2 * ((u : ℝ) + 1) ≤ (2 * C_t + 2) * (2 + P_u) ^ (4 / 3 : ℝ) := by nlinarith
  have hM_le : M_step ≤ (C_B * (2 + (K_shift : ℝ) + C_t) ^ C_B) * (2 + P_u) ^ ((4 / 3 : ℝ) * C_B) := by
    have hbase : 2 + (K_shift : ℝ) + (u : ℝ) ≤ (2 + (K_shift : ℝ) + C_t) * (2 + P_u) ^ (4 / 3 : ℝ) := by nlinarith
    calc M_step ≤ C_B * ((2 + (K_shift : ℝ) + C_t) * (2 + P_u) ^ (4 / 3 : ℝ)) ^ C_B :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase (by linarith)) (by linarith)
      _ = C_B * ((2 + (K_shift : ℝ) + C_t) ^ C_B * ((2 + P_u) ^ (4 / 3 : ℝ)) ^ C_B) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = (C_B * (2 + (K_shift : ℝ) + C_t) ^ C_B) * (2 + P_u) ^ ((4 / 3 : ℝ) * C_B) := by
          rw [← Real.rpow_mul (by linarith), mul_assoc]
  have hpoly_le : 2 * ((u : ℝ) + 1) * M_step ≤ A_poly * (2 + P_u) ^ P_poly := by
    calc 2 * ((u : ℝ) + 1) * M_step
        ≤ ((2 * C_t + 2) * (2 + P_u) ^ (4 / 3 : ℝ)) *
            ((C_B * (2 + (K_shift : ℝ) + C_t) ^ C_B) * (2 + P_u) ^ ((4 / 3 : ℝ) * C_B)) :=
          mul_le_mul hu2_le hM_le (by linarith) (by positivity)
      _ = A_poly * ((2 + P_u) ^ (4 / 3 : ℝ) * (2 + P_u) ^ ((4 / 3 : ℝ) * C_B)) := by dsimp only [A_poly]; ring
      _ = A_poly * (2 + P_u) ^ P_poly := by
          rw [← Real.rpow_add (by linarith)]; congr 2; dsimp only [P_poly]; ring
  have hT0 : 0 ≤ T_pe := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hAT_nn : 0 ≤ A_poly * (2 + T_pe) ^ P_poly :=
    mul_nonneg (by dsimp only [A_poly]; positivity) (Real.rpow_nonneg (by linarith) _)
  have hpoly_exp : A_poly * (2 + P_u) ^ P_poly ≤
      (A_poly * (2 + T_pe) ^ P_poly) * Real.exp ((1 / 1000 : ℝ) * P_u) := by
    have hA_ge1 : 1 ≤ A_poly := by
      have h1 : (1 : ℝ) ≤ (2 + (K_shift : ℝ) + C_t) ^ C_B :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K_shift]) (by linarith)
      have h2 : 1 ≤ C_B * (2 + (K_shift : ℝ) + C_t) ^ C_B := by nlinarith
      dsimp only [A_poly]; nlinarith
    have hP_pos : 0 < P_poly := by dsimp only [P_poly]; positivity
    by_cases hbigP : T_pe ≤ P_u
    · have hpe := poly_le_exp_of_ge (A := A_poly) (P := P_poly) (c := 1 / 1000) (by linarith) hP_pos.le (by norm_num) hbigP
      have hcoef : 1 ≤ A_poly * (2 + T_pe) ^ P_poly := by
        have : (1 : ℝ) ≤ (2 + T_pe) ^ P_poly := Real.one_le_rpow (by linarith) hP_pos.le
        nlinarith
      exact hpe.trans (le_mul_of_one_le_left (Real.exp_pos _).le hcoef)
    · push Not at hbigP
      have h1 : (2 + P_u) ^ P_poly ≤ (2 + T_pe) ^ P_poly := Real.rpow_le_rpow (by linarith) (by linarith) hP_pos.le
      have h2 : (1 : ℝ) ≤ Real.exp ((1 / 1000 : ℝ) * P_u) := Real.one_le_exp (by positivity)
      calc A_poly * (2 + P_u) ^ P_poly ≤ A_poly * (2 + T_pe) ^ P_poly := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ (A_poly * (2 + T_pe) ^ P_poly) * Real.exp ((1 / 1000 : ℝ) * P_u) := le_mul_of_one_le_right hAT_nn h2
  have hexp_h : Real.exp (h o_start + h d_u - 2 * m₀) ≤
      Real.exp (C₃ + 5 * M_sh + 2) * Real.exp ((1001 / 1000 : ℝ) * P_u) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; dsimp only [m₀]; linarith
  calc eucOpNorm (transferMat (F.sec k_s).returnDeriv orb o_start d_u)
      ≤ 2 * ((u : ℝ) + 1) * M_step * Real.exp (h o_start + h d_u - 2 * m₀) := hT_raw
    _ ≤ (A_poly * (2 + T_pe) ^ P_poly * Real.exp ((1 / 1000 : ℝ) * P_u)) *
          (Real.exp (C₃ + 5 * M_sh + 2) * Real.exp ((1001 / 1000 : ℝ) * P_u)) :=
        mul_le_mul (hpoly_le.trans hpoly_exp) hexp_h (Real.exp_pos _).le (mul_nonneg hAT_nn (Real.exp_pos _).le)
    _ = (A_poly * (2 + T_pe) ^ P_poly * Real.exp (C₃ + 5 * M_sh + 2)) *
          (Real.exp ((1 / 1000 : ℝ) * P_u) * Real.exp ((1001 / 1000 : ℝ) * P_u)) := by ring
    _ = (A_poly * (2 + T_pe) ^ P_poly * Real.exp (C₃ + 5 * M_sh + 2)) *
          Real.exp ((1002 / 1000 : ℝ) * P_u) := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ (A_poly * (2 + T_pe) ^ P_poly * Real.exp (C₃ + 5 * M_sh + 2)) *
          Real.exp ((1005 / 1000 : ℝ) * P_u) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg hAT_nn (Real.exp_pos _).le)

/-- Explicit deduction of `IsOutwardRecordAt F k_s orb (e o_start) o_start goNeg ℓ_n C_out` for
`o_end` and ANY bounded date shift `|o_start - o_end| ≤ K_shift` (`R12` eq. (4), `R17` L75–86). -/
theorem isOutwardRecordAt_of_outward_good {d_plus d_minus h_mult b : ℝ → ℝ} {C k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k_s orb h e)
    {x_off b₀ ℓ_n C_B C₃ C_time : ℝ} (hCB1 : 1 ≤ C_B) (hC3 : 0 ≤ C₃) (hCt1 : 1 ≤ C_time)
    (hℓ_pos : 0 < ℓ_n) (hℓ_close : |b₀ - x_off - ℓ_n| ≤ 1)
    (hb_le_ℓ : b₀ ≤ 32 * ℓ_n)
    {o_end o_start : ℤ} {K_shift : ℕ} (hshift : (o_start - o_end).natAbs ≤ K_shift)
    (goNeg : Bool) {i_stop : ℕ}
    (hstep_poly : ∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤ C_B * (2 + ((t - o_end).natAbs : ℝ)) ^ C_B)
    (ha0_nn : 0 ≤ -x_off - h o_end)
    (ha0_bd : -x_off - h o_end ≤ C_B)
    (hstop_ge : b₀ - x_off - (1 / 6400 : ℝ) * b₀ ≤ -x_off - h (if goNeg then o_end - (i_stop : ℤ) else o_end + (i_stop : ℤ)))
    (hdrop : ∀ u ≤ i_stop,
      let dateE (v : ℕ) : ℤ := if goNeg then o_end - (v : ℤ) else o_end + (v : ℤ)
      let aE (v : ℕ) : ℝ := -x_off - h (dateE v)
      let RE (v : ℕ) : ℝ := Finset.sup' (Finset.range (v + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩ aE
      0 ≤ RE u - aE u ∧ RE u - aE u ≤ (1 / 1000 : ℝ) * RE u + C₃ ∧
      (u : ℝ) ≤ C_time * (2 + RE u) ^ (4 / 3 : ℝ)) :
    let Δ_sh : ℝ := (K_shift : ℝ) * Real.log (2 * C_B * (2 + (K_shift : ℝ)) ^ C_B)
    let M_sh : ℝ := C_B + Δ_sh
    let C_t : ℝ := C_time * (M_sh + 1) ^ 2 + (K_shift : ℝ) + 2
    let A_poly : ℝ := (2 * C_t + 2) * (C_B * (2 + (K_shift : ℝ) + C_t) ^ C_B)
    let P_poly : ℝ := (4 / 3 : ℝ) * (C_B + 1)
    let T_pe : ℝ := polyExpThresh A_poly P_poly (1 / 1000 : ℝ)
    let T_step : ℝ := polyExpThresh (2 * C_B * (2 + (K_shift : ℝ) + C_t + 1) ^ C_B) ((4 / 3 : ℝ) * C_B) (1 / 100 : ℝ)
    let C_out : ℝ := max (C_B * (2 + (K_shift : ℝ)) ^ C_B)
      (max C_t
        (max (Real.exp (C₃ + 5 * M_sh + 2))
          (A_poly * (2 + T_pe) ^ P_poly * Real.exp (C₃ + 5 * M_sh + 2))))
    (max (100 * (C₃ + 5 * M_sh + 10)) (max (2 * T_step + 10) 100) ≤ ℓ_n) →
    IsOutwardRecordAt F k_s orb (e o_start) o_start goNeg ℓ_n C_out := by
  intro Δ_sh M_sh C_t A_poly P_poly T_pe T_step C_out hℓ_big
  have ha0_abs : |-x_off - h o_end| ≤ C_B := abs_le.mpr ⟨by linarith, ha0_bd⟩
  have hsb_pos : ∀ t : ℤ, 0 < 2 * (F.sec k_s).stepBound (orb t) := fun t => by
    have h2 : 2 ≤ (F.sec k_s).stepBound (orb t) := (hcons.2 t).2.2.2.2.2.2.1; linarith
  -- Step 1: Shift height difference `|h t - h o_end| ≤ Δ_sh` for any `t` within `K_shift` of `o_end`.
  have hlog_sh_nn : 0 ≤ Real.log (2 * C_B * (2 + (K_shift : ℝ)) ^ C_B) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ (2 + (K_shift : ℝ)) ^ C_B :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K_shift]) (by linarith)
      nlinarith)
  have hΔ_sh_nn : 0 ≤ Δ_sh := mul_nonneg (Nat.cast_nonneg _) hlog_sh_nn
  have hM_sh_pos : 1 ≤ M_sh := by dsimp only [M_sh]; linarith
  have hH_near : ∀ t : ℤ, (t - o_end).natAbs ≤ K_shift → |h t - h o_end| ≤ Δ_sh := fun t ht =>
    abs_h_sub_le_of_near hcons hCB1 hstep_poly ht
  -- Step 2: Set up `IsOutwardRecordAt` quantities from `o_start`.
  let dateS (u : ℕ) : ℤ := if goNeg then o_start - (u : ℤ) else o_start + (u : ℤ)
  let dateE (u : ℕ) : ℤ := if goNeg then o_end - (u : ℤ) else o_end + (u : ℤ)
  let aE (u : ℕ) : ℝ := -x_off - h (dateE u)
  let RE (u : ℕ) : ℝ := Finset.sup' (Finset.range (u + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos u)⟩ aE
  let T_out (u : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := transferMat (F.sec k_s).returnDeriv orb o_start (dateS u)
  let E_out (u : ℕ) : ℝ × ℝ := matApp (T_out u) (e o_start)
  let P_rec (u : ℕ) : ℝ := Finset.sup' (Finset.range (u + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos u)⟩
    (fun v => -Real.log (norm2 (E_out v)))
  have hE_norm : ∀ u : ℕ, norm2 (E_out u) = Real.exp (h (dateS u) - h o_start) := fun u => by
    dsimp only [E_out, T_out]
    rw [transferMat_app_e hcons o_start (dateS u), norm2_smul_eq, abs_of_pos (Real.exp_pos _),
      (hcons.2 (dateS u)).2.2.2.2.1, mul_one]
  have hlogE : ∀ u : ℕ, -Real.log (norm2 (E_out u)) = h o_start - h (dateS u) := fun u => by
    rw [hE_norm u, Real.log_exp]; ring
  let s_off : ℤ := if goNeg then o_end - o_start else o_start - o_end
  have hs_off_abs : s_off.natAbs ≤ K_shift := by dsimp only [s_off]; cases goNeg <;> simp <;> omega
  have hdateS_eq : ∀ u : ℕ, (0 : ℤ) ≤ (u : ℤ) + s_off → dateS u = dateE ((u : ℤ) + s_off).toNat := fun u hu => by
    dsimp only [dateS, dateE, s_off] at hu ⊢; cases goNeg <;> simp at hu ⊢ <;> omega
  have ha_o_start : |-x_off - h o_start| ≤ M_sh := by
    have htri := abs_add_le (-x_off - h o_end) (h o_end - h o_start)
    rw [show -x_off - h o_end + (h o_end - h o_start) = -x_off - h o_start by ring, abs_sub_comm (h o_end)] at htri
    linarith [hH_near o_start hshift, ha0_abs]
  have hP_near_zero : ∀ u : ℕ, ((u : ℤ) + s_off ≤ 0) → |h o_start - h (dateS u)| ≤ 2 * M_sh := fun u hu => by
    have hdist : (dateS u - o_end).natAbs ≤ K_shift := by
      dsimp only [dateS, s_off] at hu ⊢; cases goNeg <;> simp at hu ⊢ <;> omega
    have htri := abs_add_le (h o_start - h o_end) (h o_end - h (dateS u))
    rw [sub_add_sub_cancel, abs_sub_comm (h o_end)] at htri
    linarith [hH_near o_start hshift, hH_near (dateS u) hdist]
  -- Core comparison between `P_rec u` and `RE ((u + s_off).toNat)`.
  have hP_bounds : ∀ u : ℕ, (u : ℤ) + s_off ≤ (i_stop : ℤ) →
      let v : ℕ := ((u : ℤ) + s_off).toNat
      v ≤ i_stop ∧
      P_rec u - (h o_start - h (dateS u)) ≤ (1 / 1000 : ℝ) * P_rec u + (C₃ + 5 * M_sh) ∧
      (u : ℝ) ≤ C_t * (2 + P_rec u) ^ (4 / 3 : ℝ) ∧
      0 ≤ P_rec u := fun u hu => by
    intro v
    have hv_le : v ≤ i_stop := by dsimp only [v]; omega
    have hP_nn : 0 ≤ P_rec u := by
      have h0 := Finset.le_sup' (fun w => -Real.log (norm2 (E_out w))) (Finset.mem_range.mpr (Nat.succ_pos u))
      rw [hlogE 0] at h0; dsimp only [dateS] at h0; simp at h0; exact h0
    have hRE_nn : 0 ≤ RE v := by
      have := Finset.le_sup' aE (Finset.mem_range.mpr (Nat.succ_pos v))
      have h0 : aE 0 = -x_off - h o_end := by dsimp only [aE, dateE]; cases goNeg <;> simp
      rw [h0] at this; linarith
    have hP_le_RE : P_rec u ≤ RE v + 2 * M_sh := by
      refine Finset.sup'_le _ _ fun w hw => ?_
      have hwu : w ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
      rw [hlogE w]
      by_cases hws : (0 : ℤ) ≤ (w : ℤ) + s_off
      · let wE : ℕ := ((w : ℤ) + s_off).toNat
        have hwE_le : wE ≤ v := by dsimp only [wE, v]; omega
        have h1 : aE wE ≤ RE v := Finset.le_sup' aE (Finset.mem_range.mpr (Nat.lt_succ_of_le hwE_le))
        have hde := hdateS_eq w hws
        dsimp only [aE] at h1; rw [← hde] at h1
        have h2 := (abs_le.mp ha_o_start).1; linarith
      · have h1 := (abs_le.mp (hP_near_zero w (by omega))).2; linarith
    have hRE_le_P : RE v ≤ P_rec u + 2 * M_sh := by
      refine Finset.sup'_le _ _ fun wE hwE => ?_
      have hwEv : wE ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hwE)
      by_cases hbig : s_off ≤ (wE : ℤ) ∧ (0 : ℤ) ≤ (u : ℤ) + s_off
      · let w : ℕ := ((wE : ℤ) - s_off).toNat
        have hwu : w ≤ u := by dsimp only [w, v] at hwEv ⊢; omega
        have hw_s : (0 : ℤ) ≤ (w : ℤ) + s_off := by dsimp only [w]; omega
        have hw_eq : ((w : ℤ) + s_off).toNat = wE := by dsimp only [w]; omega
        have h1 := Finset.le_sup' (fun z => -Real.log (norm2 (E_out z))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hwu))
        rw [hlogE w, hdateS_eq w hw_s, hw_eq] at h1
        dsimp only [aE]; linarith [(abs_le.mp ha_o_start).2]
      · have hwE_le_K : wE ≤ K_shift := by
          by_cases hus : (0 : ℤ) ≤ (u : ℤ) + s_off
          · have : (wE : ℤ) < s_off := by omega
            dsimp only [s_off] at this hs_off_abs; omega
          · have hv0 : v = 0 := by dsimp only [v]; omega
            omega
        have hdist : (dateE wE - o_end).natAbs ≤ K_shift := by
          dsimp only [dateE]; cases goNeg <;> simp <;> omega
        have htri := abs_add_le (-x_off - h o_end) (h o_end - h (dateE wE))
        rw [show -x_off - h o_end + (h o_end - h (dateE wE)) = aE wE by dsimp only [aE]; ring, abs_sub_comm (h o_end)] at htri
        linarith [hH_near (dateE wE) hdist, (abs_le.mp htri).2, ha0_abs]
    have hdrop_u : P_rec u - (h o_start - h (dateS u)) ≤ (1 / 1000 : ℝ) * P_rec u + (C₃ + 5 * M_sh) := by
      by_cases hus : (0 : ℤ) ≤ (u : ℤ) + s_off
      · have hde : dateE v = dateS u := (hdateS_eq u hus).symm
        have hdr : RE v - (-x_off - h (dateE v)) ≤ (1 / 1000 : ℝ) * RE v + C₃ := (hdrop v hv_le).2.1
        rw [hde] at hdr
        have h1 := (abs_le.mp ha_o_start).2
        linarith only [hdr, hP_le_RE, hRE_le_P, h1, hM_sh_pos, hP_nn]
      · have h1 := (abs_le.mp (hP_near_zero u (by omega))).1
        have hv0 : v = 0 := by dsimp only [v]; omega
        have hRE0 : RE 0 ≤ C_B := by
          have : RE 0 = aE 0 := by simp [RE]
          rw [this]; dsimp only [aE, dateE]; cases goNeg <;> simp <;> linarith only [ha0_bd]
        rw [hv0] at hP_le_RE
        have hCB_le_M : C_B ≤ M_sh := by dsimp only [M_sh]; linarith only [hΔ_sh_nn]
        linarith only [hP_le_RE, hRE0, h1, hCB_le_M, hC3, hP_nn]
    have htime_u : (u : ℝ) ≤ C_t * (2 + P_rec u) ^ (4 / 3 : ℝ) := by
      have htv := (hdrop v hv_le).2.2
      have huv : (u : ℝ) ≤ (v : ℝ) + (K_shift : ℝ) := by exact_mod_cast (show u ≤ v + K_shift by dsimp only [v]; omega)
      have h2_le : 2 + RE v ≤ (M_sh + 1) * (2 + P_rec u) := by nlinarith
      have hpow_le : (2 + RE v) ^ (4 / 3 : ℝ) ≤ (M_sh + 1) ^ 2 * (2 + P_rec u) ^ (4 / 3 : ℝ) := by
        calc (2 + RE v) ^ (4 / 3 : ℝ) ≤ ((M_sh + 1) * (2 + P_rec u)) ^ (4 / 3 : ℝ) :=
              Real.rpow_le_rpow (by linarith) h2_le (by norm_num)
          _ = (M_sh + 1) ^ (4 / 3 : ℝ) * (2 + P_rec u) ^ (4 / 3 : ℝ) :=
              Real.mul_rpow (by linarith) (by linarith)
          _ ≤ (M_sh + 1) ^ (2 : ℝ) * (2 + P_rec u) ^ (4 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
          _ = (M_sh + 1) ^ 2 * (2 + P_rec u) ^ (4 / 3 : ℝ) := by rw [Real.rpow_two]
      have h1_le : (1 : ℝ) ≤ (2 + P_rec u) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hv_bd : (v : ℝ) ≤ C_time * (M_sh + 1) ^ 2 * (2 + P_rec u) ^ (4 / 3 : ℝ) := by
        calc (v : ℝ) ≤ C_time * (2 + RE v) ^ (4 / 3 : ℝ) := htv
          _ ≤ C_time * ((M_sh + 1) ^ 2 * (2 + P_rec u) ^ (4 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hpow_le (by linarith)
          _ = C_time * (M_sh + 1) ^ 2 * (2 + P_rec u) ^ (4 / 3 : ℝ) := by ring
      dsimp only [C_t]; nlinarith
    exact ⟨hv_le, hdrop_u, htime_u, hP_nn⟩
  -- Step 3: Find the first stop `n_stop` with `P_rec n_stop ≥ (98 / 100) * ℓ_n`.
  have hℓ_100 : 100 * (C₃ + 5 * M_sh + 10) ≤ ℓ_n := (le_max_left _ _).trans hℓ_big
  have hℓ_step : 2 * T_step + 10 ≤ ℓ_n := ((le_max_left _ _).trans (le_max_right _ _)).trans hℓ_big
  have hℓ_ge100 : 100 ≤ ℓ_n := ((le_max_right _ _).trans (le_max_right _ _)).trans hℓ_big
  let u_top : ℕ := ((i_stop : ℤ) - s_off).toNat
  have hP_top_ge : (98 / 100 : ℝ) * ℓ_n ≤ P_rec u_top := by
    by_cases hbig : s_off ≤ (i_stop : ℤ)
    · have hus : (0 : ℤ) ≤ (u_top : ℤ) + s_off := by dsimp only [u_top]; omega
      have hde : dateS u_top = dateE i_stop := by
        rw [hdateS_eq u_top hus]; congr 1; dsimp only [u_top]; omega
      have h1 : h o_start - h (dateE i_stop) ≤ P_rec u_top := by
        have h0 := Finset.le_sup' (fun w => -Real.log (norm2 (E_out w))) (Finset.mem_range.mpr (Nat.lt_succ_self u_top))
        rwa [hlogE u_top, hde] at h0
      have h2 := (abs_le.mp ha_o_start).2; have h3 := (abs_le.mp hℓ_close).1
      dsimp only [dateE] at h1
      linarith only [h1, h2, h3, hstop_ge, hb_le_ℓ, hℓ_100, hC3, hM_sh_pos]
    · exfalso
      have hdist : (dateE i_stop - o_end).natAbs ≤ K_shift := by
        dsimp only [dateE]; cases goNeg <;> simp <;> omega
      have htri := abs_add_le (-x_off - h o_end) (h o_end - h (dateE i_stop))
      rw [show -x_off - h o_end + (h o_end - h (dateE i_stop)) = -x_off - h (dateE i_stop) by ring, abs_sub_comm (h o_end)] at htri
      have hbd : -x_off - h (dateE i_stop) ≤ M_sh := (abs_le.mp htri).2.trans (by linarith only [hH_near (dateE i_stop) hdist, ha0_abs])
      have h3 := (abs_le.mp hℓ_close).1
      dsimp only [dateE] at hbd
      linarith only [hbd, h3, hstop_ge, hb_le_ℓ, hℓ_100, hC3, hM_sh_pos]
  have hex_n : ∃ u : ℕ, (98 / 100 : ℝ) * ℓ_n ≤ P_rec u := ⟨u_top, hP_top_ge⟩
  classical
  let n_stop : ℕ := Nat.find hex_n
  have hn_ge : (98 / 100 : ℝ) * ℓ_n ≤ P_rec n_stop := Nat.find_spec hex_n
  have hn_le_top : n_stop ≤ u_top := Nat.find_min' hex_n hP_top_ge
  have hn_pos : 1 ≤ n_stop := by
    by_contra h0; push Not at h0
    have h0' : n_stop = 0 := Nat.eq_zero_of_le_zero (by omega)
    rw [h0'] at hn_ge
    have hP0 : P_rec 0 = 0 := by simp [P_rec, hlogE, dateS]
    linarith
  have hn_cond : (n_stop : ℤ) + s_off ≤ (i_stop : ℤ) := by dsimp only [u_top] at hn_le_top; omega
  have hn_prev_lt : P_rec (n_stop - 1) < (98 / 100 : ℝ) * ℓ_n := not_le.mp (Nat.find_min hex_n (by omega))
  have hjump : P_rec n_stop - P_rec (n_stop - 1) ≤ (4 / 100 : ℝ) * ℓ_n := by
    have hstep_rec : P_rec n_stop = max (P_rec (n_stop - 1)) (h o_start - h (dateS n_stop)) := by
      refine le_antisymm ?_ (max_le ?_ ?_)
      · refine Finset.sup'_le _ _ fun v hv => ?_
        have hvl : v ≤ n_stop := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        rcases eq_or_lt_of_le hvl with rfl | hlt
        · rw [hlogE n_stop]; exact le_max_right _ _
        · exact (Finset.le_sup' (fun w => -Real.log (norm2 (E_out w)))
            (Finset.mem_range.mpr (by omega : v < (n_stop - 1) + 1))).trans (le_max_left _ _)
      · exact Finset.sup'_mono _ (Finset.range_mono (by omega : (n_stop - 1) + 1 ≤ n_stop + 1)) _
      · rw [← hlogE n_stop]
        exact Finset.le_sup' (fun w => -Real.log (norm2 (E_out w))) (Finset.mem_range.mpr (Nat.lt_succ_self n_stop))
    rw [hstep_rec]
    by_cases hle : h o_start - h (dateS n_stop) ≤ P_rec (n_stop - 1)
    · rw [max_eq_left hle, sub_self]; positivity
    · rw [max_eq_right (le_of_not_ge hle)]
      have hprev_ge : h o_start - h (dateS (n_stop - 1)) ≤ P_rec (n_stop - 1) := by
        have := Finset.le_sup' (fun v => -Real.log (norm2 (E_out v))) (Finset.mem_range.mpr (Nat.lt_succ_self (n_stop - 1)))
        rwa [hlogE (n_stop - 1)] at this
      have hdiff_le : (h o_start - h (dateS n_stop)) - P_rec (n_stop - 1) ≤ |h (dateS (n_stop - 1)) - h (dateS n_stop)| := by
        linarith [le_abs_self (h (dateS (n_stop - 1)) - h (dateS n_stop))]
      have hprev_bds := hP_bounds (n_stop - 1) (by omega)
      have hprev_u : ((n_stop - 1 : ℕ) : ℝ) ≤ C_t * (2 + ℓ_n) ^ (4 / 3 : ℝ) :=
        hprev_bds.2.2.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hprev_bds.2.2.2]) (by linarith) (by norm_num)) (by dsimp only [C_t]; positivity))
      let t_st : ℤ := if goNeg then dateS n_stop else dateS (n_stop - 1)
      have hst_abs : |h (dateS (n_stop - 1)) - h (dateS n_stop)| ≤ Real.log (2 * (F.sec k_s).stepBound (orb t_st)) := by
        dsimp only [t_st, dateS]; cases goNeg
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [abs_sub_comm, show o_start + (n_stop : ℤ) = (o_start + ((n_stop - 1 : ℕ) : ℤ)) + 1 by omega]
          exact abs_h_step_le_log_two_stepBound hcons _
        · simp only [↓reduceIte]
          rw [show o_start - ((n_stop - 1 : ℕ) : ℤ) = (o_start - (n_stop : ℤ)) + 1 by omega]
          exact abs_h_step_le_log_two_stepBound hcons _
      have hdist_st : ((t_st - o_end).natAbs : ℝ) ≤ (K_shift : ℝ) + ((n_stop - 1 : ℕ) : ℝ) + 1 := by
        have : (t_st - o_end).natAbs ≤ K_shift + (n_stop - 1) + 1 := by
          dsimp only [t_st, dateS]; cases goNeg <;> simp <;> omega
        exact_mod_cast this
      have hsb_le : 2 * (F.sec k_s).stepBound (orb t_st) ≤
          (2 * C_B * (2 + (K_shift : ℝ) + C_t + 1) ^ C_B) * (2 + ℓ_n) ^ ((4 / 3 : ℝ) * C_B) := by
        have h1 : 2 + ((t_st - o_end).natAbs : ℝ) ≤ (2 + (K_shift : ℝ) + C_t + 1) * (2 + ℓ_n) ^ (4 / 3 : ℝ) := by
          have hpow1 : (1 : ℝ) ≤ (2 + ℓ_n) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by linarith only [hℓ_pos]) (by norm_num)
          have hK0 : (0 : ℝ) ≤ (K_shift : ℝ) := Nat.cast_nonneg _
          nlinarith only [hdist_st, hprev_u, hpow1, hK0]
        calc 2 * (F.sec k_s).stepBound (orb t_st)
            ≤ 2 * (C_B * (2 + ((t_st - o_end).natAbs : ℝ)) ^ C_B) := mul_le_mul_of_nonneg_left (hstep_poly t_st) zero_le_two
          _ ≤ 2 * (C_B * ((2 + (K_shift : ℝ) + C_t + 1) * (2 + ℓ_n) ^ (4 / 3 : ℝ)) ^ C_B) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1 (by linarith only [hCB1])) (by linarith only [hCB1])) zero_le_two
          _ = 2 * (C_B * ((2 + (K_shift : ℝ) + C_t + 1) ^ C_B * ((2 + ℓ_n) ^ (4 / 3 : ℝ)) ^ C_B)) := by
                rw [Real.mul_rpow (by dsimp only [C_t]; positivity) (by positivity)]
          _ = (2 * C_B * (2 + (K_shift : ℝ) + C_t + 1) ^ C_B) * (2 + ℓ_n) ^ ((4 / 3 : ℝ) * C_B) := by
                rw [← Real.rpow_mul (by linarith only [hℓ_pos])]; ring
      have hpe_st := poly_le_exp_of_ge (A := 2 * C_B * (2 + (K_shift : ℝ) + C_t + 1) ^ C_B)
        (P := (4 / 3 : ℝ) * C_B) (c := 1 / 100) (by dsimp only [C_t]; positivity) (by positivity) (by norm_num)
        (show T_step ≤ ℓ_n by linarith only [hℓ_step, hℓ_pos])
      have hlog_le : Real.log (2 * (F.sec k_s).stepBound (orb t_st)) ≤ (1 / 100 : ℝ) * ℓ_n := by
        have := Real.log_le_log (hsb_pos t_st) (hsb_le.trans hpe_st)
        rwa [Real.log_exp] at this
      linarith only [hdiff_le, hst_abs, hlog_le, hℓ_pos]
  refine ⟨n_stop, by linarith only [hn_ge, hℓ_pos], by linarith only [hn_prev_lt, hjump], fun u hu => ?_⟩
  have hbds := hP_bounds u (by omega)
  have hdrop_u := hbds.2.1; have htime_u := hbds.2.2.1; have hP_nn := hbds.2.2.2
  have hC_step : C_B * (2 + (K_shift : ℝ)) ^ C_B ≤ C_out := le_max_left _ _
  have hC_t : C_t ≤ C_out := (le_max_left _ _).trans (le_max_right _ _)
  have hC_exp : Real.exp (C₃ + 5 * M_sh + 2) ≤ C_out :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC_tr : A_poly * (2 + T_pe) ^ P_poly * Real.exp (C₃ + 5 * M_sh + 2) ≤ C_out :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `norm2 (E_out u) ≤ C_out * exp(-(995 / 1000) * P_rec u)`
    rw [hE_norm u]
    calc Real.exp (h (dateS u) - h o_start)
        ≤ Real.exp (-(999 / 1000 : ℝ) * P_rec u + (C₃ + 5 * M_sh)) := Real.exp_le_exp.mpr (by linarith only [hdrop_u])
      _ = Real.exp (C₃ + 5 * M_sh) * Real.exp (-(999 / 1000 : ℝ) * P_rec u) := by rw [add_comm, Real.exp_add]
      _ ≤ Real.exp (C₃ + 5 * M_sh + 2) * Real.exp (-(995 / 1000 : ℝ) * P_rec u) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith only [])) (Real.exp_le_exp.mpr (by linarith only [hP_nn])) (Real.exp_pos _).le (Real.exp_pos _).le
      _ ≤ C_out * Real.exp (-(995 / 1000 : ℝ) * P_rec u) := mul_le_mul_of_nonneg_right hC_exp (Real.exp_pos _).le
  · -- (2) `eucOpNorm (T_out u) ≤ C_out * exp((1005 / 1000) * P_rec u)` via height-frame shear!
    have hm₀ : ∀ t : ℤ, min o_start (dateS u) ≤ t → t ≤ max o_start (dateS u) → h o_start - P_rec u ≤ h t := fun t ht1 ht2 => by
      let w : ℕ := (t - o_start).natAbs
      have hwu : w ≤ u := by
        cases goNeg <;> dsimp only [w, dateS] at ht1 ht2 ⊢ <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht1 ht2 ⊢ <;> omega
      have hdw : dateS w = t := by
        cases goNeg <;> dsimp only [w, dateS] at ht1 ht2 ⊢ <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht1 ht2 ⊢ <;> omega
      have h1 := Finset.le_sup' (fun z => -Real.log (norm2 (E_out z))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hwu))
      rw [hlogE w, hdw] at h1; linarith only [h1]
    have hCt_ge1 : 1 ≤ C_t := by dsimp only [C_t]; nlinarith only [hCt1, hM_sh_pos, Nat.cast_nonneg (α := ℝ) K_shift]
    exact (outward_transfer_norm_bound hcons hCB1 hC3 hM_sh_pos hCt_ge1 hP_nn goNeg u hstep_poly hshift hdrop_u htime_u hm₀).trans
      (mul_le_mul_of_nonneg_right hC_tr (Real.exp_pos _).le)
  · -- (3) `(u : ℝ) ≤ C_out * (2 + P_rec u) ^ (4 / 3 : ℝ)`
    exact htime_u.trans (mul_le_mul_of_nonneg_right hC_t (Real.rpow_nonneg (by linarith only [hP_nn]) _))
  · -- (4) `(F.sec k_s).stepBound (orb (dateS u)) ≤ C_out * (2 + (u : ℝ)) ^ C_out`
    have hdist : ((dateS u - o_end).natAbs : ℝ) ≤ (K_shift : ℝ) + (u : ℝ) := by
      have : (dateS u - o_end).natAbs ≤ K_shift + u := by
        cases goNeg <;> dsimp only [dateS] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      exact_mod_cast this
    have hK0 : (0 : ℝ) ≤ (K_shift : ℝ) := Nat.cast_nonneg _
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg _
    have hbase : 2 + ((dateS u - o_end).natAbs : ℝ) ≤ (2 + (K_shift : ℝ)) * (2 + (u : ℝ)) := by
      nlinarith only [hdist, hK0, hu0]
    have hCB_le_Cout : C_B ≤ C_out := by
      have h1 : (1 : ℝ) ≤ (2 + (K_shift : ℝ)) ^ C_B := Real.one_le_rpow (by linarith only [hK0]) (by linarith only [hCB1])
      exact (le_mul_of_one_le_right (by linarith only [hCB1]) h1).trans hC_step
    have hC_step_nn : 0 ≤ C_B * (2 + (K_shift : ℝ)) ^ C_B := mul_nonneg (by linarith only [hCB1]) (Real.rpow_nonneg (by linarith only [hK0]) _)
    calc (F.sec k_s).stepBound (orb (dateS u))
        ≤ C_B * (2 + ((dateS u - o_end).natAbs : ℝ)) ^ C_B := hstep_poly (dateS u)
      _ ≤ C_B * ((2 + (K_shift : ℝ)) * (2 + (u : ℝ))) ^ C_B :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase (by linarith only [hCB1])) (by linarith only [hCB1])
      _ = (C_B * (2 + (K_shift : ℝ)) ^ C_B) * (2 + (u : ℝ)) ^ C_B := by
          rw [Real.mul_rpow (by linarith only [hK0]) (by linarith only [hu0]), mul_assoc]
      _ ≤ C_out * (2 + (u : ℝ)) ^ C_out :=
          mul_le_mul hC_step (Real.rpow_le_rpow_of_exponent_le (by linarith only [hu0]) hCB_le_Cout)
            (Real.rpow_nonneg (by linarith only [hu0]) _) (hC_step_nn.trans hC_step)

end

end SmallParameterStandardMap.TwoPeak.R18
