module

public import SmallParameterStandardMap.TwoPeak.R18.Step8a1b_RefShapeUpgrade

@[expose] public section

/-!
# `R18` Step 8a2a: Height-Frame Shear Transfer Bound & Outward Drop Estimate (`R12` L115, L119–123)

1. `eucOpNorm_transferMat_le_of_stepMax`: orthonormal height-frame shear bound (`R12` L119–123),
   giving `eucOpNorm (transferMat orb a b) ≤ (|b - a| + 2) * M_step * exp (h a + h b - 2 m₀)` for
   any consistent section orbit in either forward or backward reading.
2. `outward_drop_bound_of_aux_and_no_overlap` (`R12` L115 & L117): using an auxiliary lower pair at
   `x_aux ∈ ((1 - 3θ/4) b₀, (1 - θ/2) b₀)` and `¬ HasOverlapViolation SL θ β C₃ q`, proves:
   - existence of the first outward stop `i_stop` with `a_{i_stop} ≥ b₀ - x_off - θ b₀`;
   - `0 ≤ R_u - a_u ≤ β * R_u + C₃` for all `u ≤ i_stop`;
   - `((q_len / 2 : ℕ) : ℝ)^{4/5} / C_B - C_B - C₃ ≤ b₀` whenever `q_len < i_stop` and the auxiliary
     pair satisfies `(7)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Orthonormal Height-Frame Shear Bound (`R12` L119–123) -/

/-- Direct operator norm bound `sl2OpNorm (returnDeriv (orb t)) ≤ 2 * stepBound (orb t)` from the
complex germ data inside `IsConsistentSectionOrbit`. -/
lemma returnDeriv_opNorm_le_two_stepBound_of_cons {d_plus d_minus h_mult b : ℝ → ℝ} {C k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k_s orb h e) (t : ℤ) :
    sl2OpNorm ((F.sec k_s).returnDeriv (orb t)) ≤ 2 * (F.sec k_s).stepBound (orb t) := by
  obtain ⟨_, _, _, _, _, _, hB2, _, _, germFwd, _, _, _, _, _, _, _, _, hfderiv_le,
    hfderiv_eq, _⟩ := hcons.2 t
  set Bz := (F.sec k_s).stepBound (orb t)
  have hB_nn : 0 ≤ 2 * Bz := by linarith
  have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Bz⁻¹) ^ 2 } := by
    simp only [mem_ofPred_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]; exact sq_pos_of_pos (inv_pos.mpr (by linarith))
  have h0_le : ‖fderiv ℂ germFwd (0, 0)‖ ≤ Bz := (hfderiv_le (0, 0) h0_mem).1
  refine sl2OpNorm_le_of_bound hB_nn fun v => ?_
  let w := matApp ((F.sec k_s).returnDeriv (orb t)) v
  have hnorm_w : ‖((w.1 : ℂ), (w.2 : ℂ))‖ ≤ Bz * ‖((v.1 : ℂ), (v.2 : ℂ))‖ := by
    rw [← hfderiv_eq v.1 v.2]
    exact (ContinuousLinearMap.le_opNorm (fderiv ℂ germFwd (0, 0)) ((v.1 : ℂ), (v.2 : ℂ))).trans
      (mul_le_mul_of_nonneg_right h0_le (norm_nonneg _))
  have hv_max : ‖((v.1 : ℂ), (v.2 : ℂ))‖ ≤ sl2Norm2 v := by
    rw [Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_ <;>
      (rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp [sl2NormSq2]; nlinarith))
  have hw_max : max |w.1| |w.2| ≤ Bz * sl2Norm2 v := by
    have h1 : ‖((w.1 : ℂ), (w.2 : ℂ))‖ = max |w.1| |w.2| := by
      rw [Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [← h1]; exact hnorm_w.trans (mul_le_mul_of_nonneg_left hv_max (by linarith))
  rw [← Real.sqrt_sq (mul_nonneg hB_nn (sl2Norm2_nonneg v))]
  refine Real.sqrt_le_sqrt ?_
  have hsq : w.1 ^ 2 + w.2 ^ 2 ≤ (2 * Bz * sl2Norm2 v) ^ 2 := by
    nlinarith [(le_max_left |w.1| |w.2|).trans hw_max, (le_max_right |w.1| |w.2|).trans hw_max,
      sq_abs w.1, sq_abs w.2, abs_nonneg w.1, abs_nonneg w.2,
      mul_nonneg (by linarith : 0 ≤ Bz) (sl2Norm2_nonneg v)]
  exact hsq

/-- Two-sided orthonormal height-frame shear bound (`R12` L119–123): for ANY `a, b' : ℤ`,
`eucOpNorm (transferMat orb a b') ≤ 2 * (|b' - a| + 1) * M_step * exp (h a + h b' - 2 m₀)`. -/
lemma eucOpNorm_transferMat_le_of_stepMax {d_plus d_minus h_mult b : ℝ → ℝ} {C k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k_s orb h e)
    (a b' : ℤ) {m₀ M_step : ℝ} (hM1 : 1 ≤ M_step)
    (hm₀ : ∀ t : ℤ, min a b' ≤ t → t ≤ max a b' → m₀ ≤ h t)
    (hstep : ∀ t : ℤ, min a b' ≤ t → t < max a b' → (F.sec k_s).stepBound (orb t) ≤ M_step) :
    eucOpNorm (transferMat (F.sec k_s).returnDeriv orb a b') ≤
      2 * (((b' - a).natAbs : ℝ) + 1) * M_step * Real.exp (h a + h b' - 2 * m₀) := by
  have hfwd : ∀ (s : ℤ) (k : ℕ),
      (∀ j ≤ k, m₀ ≤ h (s + (j : ℤ))) →
      (∀ j < k, (F.sec k_s).stepBound (orb (s + (j : ℤ))) ≤ M_step) →
      eucOpNorm (transferMat (F.sec k_s).returnDeriv orb s (s + (k : ℤ))) ≤
        2 * ((k : ℝ) + 1) * M_step * Real.exp (h s + h (s + (k : ℤ)) - 2 * m₀) := fun s k hmk hsk => by
    have hsh := transferMat_unipotent_shear_sum hcons 0 s k
    simp only [sub_zero] at hsh
    have hms : m₀ ≤ h s := by simpa using hmk 0 (Nat.zero_le k)
    have hme : m₀ ≤ h (s + (k : ℤ)) := hmk k le_rfl
    have hd1 : Real.exp (h (s + (k : ℤ)) - h s) ≤ M_step * Real.exp (h s + h (s + (k : ℤ)) - 2 * m₀) :=
      (Real.exp_le_exp.mpr (by linarith)).trans (le_mul_of_one_le_left (Real.exp_pos _).le hM1)
    have hd2 : Real.exp (h s - h (s + (k : ℤ))) ≤ M_step * Real.exp (h s + h (s + (k : ℤ)) - 2 * m₀) :=
      (Real.exp_le_exp.mpr (by linarith)).trans (le_mul_of_one_le_left (Real.exp_pos _).le hM1)
    have hsum : ∑ r ∈ Finset.range k,
        sl2OpNorm ((F.sec k_s).returnDeriv (orb (s + (r : ℤ)))) *
          Real.exp (-h (s + (r : ℤ)) - h (s + (r : ℤ) + 1)) ≤
        (k : ℝ) * (2 * M_step * Real.exp (-(2 * m₀))) := by
      calc ∑ r ∈ Finset.range k, _
          ≤ ∑ _r ∈ Finset.range k, (2 * M_step * Real.exp (-(2 * m₀))) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hrk : r < k := Finset.mem_range.mp hr
              have h1 : sl2OpNorm ((F.sec k_s).returnDeriv (orb (s + (r : ℤ)))) ≤ 2 * M_step :=
                (returnDeriv_opNorm_le_two_stepBound_of_cons hcons (s + (r : ℤ))).trans
                  (mul_le_mul_of_nonneg_left (hsk r hrk) zero_le_two)
              have h2 : Real.exp (-h (s + (r : ℤ)) - h (s + (r : ℤ) + 1)) ≤ Real.exp (-(2 * m₀)) := by
                refine Real.exp_le_exp.mpr ?_
                have ha1 := hmk r hrk.le
                have ha2 := hmk (r + 1) hrk
                rw [show s + ((r + 1 : ℕ) : ℤ) = s + (r : ℤ) + 1 by omega] at ha2; linarith
              exact mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
        _ = (k : ℝ) * (2 * M_step * Real.exp (-(2 * m₀))) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hprod : Real.exp (h s + h (s + (k : ℤ))) *
        ∑ r ∈ Finset.range k,
          sl2OpNorm ((F.sec k_s).returnDeriv (orb (s + (r : ℤ)))) *
            Real.exp (-h (s + (r : ℤ)) - h (s + (r : ℤ) + 1)) ≤
        2 * (k : ℝ) * M_step * Real.exp (h s + h (s + (k : ℤ)) - 2 * m₀) := by
      calc _ ≤ Real.exp (h s + h (s + (k : ℤ))) * ((k : ℝ) * (2 * M_step * Real.exp (-(2 * m₀)))) :=
            mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
        _ = 2 * (k : ℝ) * M_step * (Real.exp (h s + h (s + (k : ℤ))) * Real.exp (-(2 * m₀))) := by ring
        _ = 2 * (k : ℝ) * M_step * Real.exp (h s + h (s + (k : ℤ)) - 2 * m₀) := by
            rw [← Real.exp_add, sub_eq_add_neg]
    linarith
  by_cases hab : a ≤ b'
  · let k : ℕ := (b' - a).natAbs
    have hb_eq : b' = a + (k : ℤ) := by dsimp only [k]; omega
    rw [hb_eq, show ((a + (k : ℤ) - a).natAbs : ℝ) = (k : ℝ) by simp]
    exact hfwd a k
      (fun j hj => hm₀ (a + (j : ℤ)) (by rw [min_eq_left hab]; omega) (by rw [max_eq_right hab, hb_eq]; omega))
      (fun j hj => hstep (a + (j : ℤ)) (by rw [min_eq_left hab]; omega) (by rw [max_eq_right hab, hb_eq]; omega))
  · push Not at hab
    let k : ℕ := (a - b').natAbs
    have ha_eq : a = b' + (k : ℤ) := by dsimp only [k]; omega
    rw [eucOpNorm_transferMat_symm (fun t => (hcons.2 t).2.2.2.1) a b',
      show ((b' - a).natAbs : ℝ) = (k : ℝ) by dsimp only [k]; congr 1; omega,
      add_comm (h a) (h b'), ha_eq]
    exact hfwd b' k
      (fun j hj => hm₀ (b' + (j : ℤ)) (by rw [min_eq_right hab.le]; omega) (by rw [max_eq_left hab.le, ha_eq]; omega))
      (fun j hj => hstep (b' + (j : ℤ)) (by rw [min_eq_right hab.le]; omega) (by rw [max_eq_left hab.le, ha_eq]; omega))

/-! ## 2. Outward Drop Bound & Stop Existence (`R12` L115 & L117) -/

/-- Core overlap-exclusion step for `outward_drop_bound_of_aux_and_no_overlap`:
at any `u < i_stop` with `R_rec u - a_val u > β * R_rec u`, the lex-minimum `w` between `P`
and `dateOf u` produces an `IsOverlapWitness`, forcing `R_rec u - a_val u ≤ C₃`. -/
private lemma outward_drop_single_step {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D θ β C₃ x_off x_aux : ℝ} (hD : 0 < D) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 8)
    (hβ0 : 0 < β) (hC₃ : 0 ≤ C₃)
    {x_path : LiftState Torus} (hrinj : Function.Injective x_path.2.2)
    (hDom : (x_path, x_off) ∈ valleyDom SL D)
    (hx_lo : 2 * θ * (valleySmallerRise (SL.H x_path) x_path.2.2).toReal ≤ x_off)
    (hDom_aux : (x_path, x_aux) ∈ valleyDom SL D)
    (hfin_aux : lowerPairFinite SL (x_path, x_aux))
    (hno_aux : ∀ t : ℤ, SL.H x_path t ≠ -x_aux)
    (hN1_aux : valleyCount SL 1 D (lowerPairMap SL (x_path, x_aux)) = 1)
    (haux_lo : (1 - 3 * θ / 4) * (valleySmallerRise (SL.H x_path) x_path.2.2).toReal < x_aux)
    (hno_ov : ¬ HasOverlapViolation SL θ β C₃ (x_path, x_off))
    (goNeg : Bool) (u : ℕ)
    (hl_le : firstDropSide (SL.H x_path) (-1) x_off ≤ firstDropSide (SL.H x_path) (-1) x_aux)
    (hr_le : firstDropSide (SL.H x_path) 1 x_off ≤ firstDropSide (SL.H x_path) 1 x_aux)
    (hH_auxL : SL.H x_path (-(firstDropSide (SL.H x_path) (-1) x_aux : ℤ)) < -x_aux)
    (hH_auxR : SL.H x_path (firstDropSide (SL.H x_path) 1 x_aux : ℤ) < -x_aux)
    (hH_int_orig : ∀ t : ℤ, -(firstDropSide (SL.H x_path) (-1) x_off : ℤ) < t →
      t < (firstDropSide (SL.H x_path) 1 x_off : ℤ) → -x_off < SL.H x_path t)
    (hP_in_orig : -(firstDropSide (SL.H x_path) (-1) x_off : ℤ) < valleyPDate (SL.H x_path) x_path.2.2 ∧
      valleyPDate (SL.H x_path) x_path.2.2 < (firstDropSide (SL.H x_path) 1 x_off : ℤ)) :
    let b₀ : ℝ := (valleySmallerRise (SL.H x_path) x_path.2.2).toReal
    let l_orig : ℕ := firstDropSide (SL.H x_path) (-1) x_off
    let r_orig : ℕ := firstDropSide (SL.H x_path) 1 x_off
    let l_aux : ℕ := firstDropSide (SL.H x_path) (-1) x_aux
    let r_aux : ℕ := firstDropSide (SL.H x_path) 1 x_aux
    let o_end : ℤ := if goNeg then -(l_orig : ℤ) else (r_orig : ℤ)
    let dateOf (v : ℕ) : ℤ := if goNeg then o_end - (v : ℤ) else o_end + (v : ℤ)
    let a_val (v : ℕ) : ℝ := -x_off - SL.H x_path (dateOf v)
    let R_rec (v : ℕ) : ℝ := Finset.sup' (Finset.range (v + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩ a_val
    a_val u < R_rec u →
    R_rec u < b₀ - x_off - θ * b₀ →
    0 < R_rec u →
    β * R_rec u < R_rec u - a_val u →
    -(l_aux : ℤ) < dateOf u ∧ dateOf u < (r_aux : ℤ) →
    R_rec u - a_val u ≤ β * R_rec u + C₃ := by
  intro b₀ l_orig r_orig l_aux r_aux o_end dateOf a_val R_rec hRa_lt hR_lt_thr hR_pos hsmall hdu_strict
  let P := valleyPDate (SL.H x_path) x_path.2.2
  have hP_in_aux : -(l_aux : ℤ) < P ∧ P < (r_aux : ℤ) := by dsimp only [P, l_aux, r_aux]; omega
  let a0 : ℕ := (min P (dateOf u) + (l_aux : ℤ)).toNat
  let b0 : ℕ := (max P (dateOf u) + (l_aux : ℤ)).toNat
  have ha0_eq : (a0 : ℤ) = min P (dateOf u) + (l_aux : ℤ) := by dsimp only [a0]; omega
  have hb0_eq : (b0 : ℤ) = max P (dateOf u) + (l_aux : ℤ) := by dsimp only [b0]; omega
  have hab_ne : (Finset.Icc a0 b0).Nonempty := ⟨a0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hrinj_aux : Function.Injective (lowerPairMap SL (x_path, x_aux)).1.2.2 := fun t₁ t₂ h => by have := hrinj h; omega
  obtain ⟨w_nat, hw_mem, hw_min⟩ := exists_lexMin_finset (H := SL.H (lowerPairMap SL (x_path, x_aux)).1) hrinj_aux hab_ne
  let w : ℤ := (w_nat : ℤ) - (l_aux : ℤ)
  have hw_lo : min P (dateOf u) ≤ w := by have := (Finset.mem_Icc.mp hw_mem).1; dsimp only [w]; omega
  have hw_hi : w ≤ max P (dateOf u) := by have := (Finset.mem_Icc.mp hw_mem).2; dsimp only [w]; omega
  have hw_in_aux : -(l_aux : ℤ) < w ∧ w < (r_aux : ℤ) := by omega
  have hw_min_lex : ∀ t : ℤ, min P (dateOf u) ≤ t → t ≤ max P (dateOf u) → t ≠ w →
      lexLt (SL.H x_path) x_path.2.2 w t := fun t ht1 ht2 htw => by
    let t_nat : ℕ := (t + (l_aux : ℤ)).toNat
    have ht_eq : (t_nat : ℤ) = t + (l_aux : ℤ) := by dsimp only [t_nat]; omega
    have hlex := hw_min t_nat (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    change lexLt (SL.H (liftShiftZ (-(l_aux : ℤ)) x_path)) (liftShiftZ (-(l_aux : ℤ)) x_path).2.2 _ _ at hlex
    rw [lexLt_shiftZ] at hlex
    rwa [show (w_nat : ℤ) + -(l_aux : ℤ) = w by dsimp only [w]; omega,
      show (t_nat : ℤ) + -(l_aux : ℤ) = t by omega] at hlex
  have hw_min_H : ∀ t : ℤ, min P (dateOf u) ≤ t → t ≤ max P (dateOf u) → SL.H x_path w ≤ SL.H x_path t := fun t ht1 ht2 => by
    by_cases htw : t = w
    · exact htw ▸ le_rfl
    · rcases hw_min_lex t ht1 ht2 htw with hlt | ⟨heq, _⟩; exact hlt.le; exact heq.le
  have hHw_eq : SL.H x_path w = -x_off - R_rec u := by
    obtain ⟨v_max, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos u)⟩ a_val
    have hv_le : v_max ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv_mem)
    have hdv_in : min P (dateOf u) ≤ dateOf v_max ∧ dateOf v_max ≤ max P (dateOf u) := by
      dsimp only [dateOf, o_end, P, l_orig, r_orig] at hP_in_orig ⊢; cases goNeg <;> simp at * <;> omega
    have hle1 : SL.H x_path w ≤ -x_off - R_rec u := by
      have := hw_min_H (dateOf v_max) hdv_in.1 hdv_in.2
      dsimp only [a_val] at hv_eq; linarith
    have hge1 : -x_off - R_rec u ≤ SL.H x_path w := by
      by_cases hwo : ∃ v ≤ u, dateOf v = w
      · obtain ⟨v, hvu, hvw⟩ := hwo
        have := Finset.le_sup' a_val (Finset.mem_range.mpr (Nat.lt_succ_of_le hvu))
        dsimp only [a_val] at this; rw [hvw] at this; linarith
      · have hw_orig : -(l_orig : ℤ) < w ∧ w < (r_orig : ℤ) := by
          dsimp only [dateOf, o_end, P, l_orig, r_orig] at hw_lo hw_hi hwo hP_in_orig ⊢
          cases goNeg
          · simp at hw_lo hw_hi hwo
            constructor; · omega
            · by_contra hle; push Not at hle
              exact hwo (w - (firstDropSide (SL.H x_path) 1 x_off : ℤ)).toNat (by omega) (by omega)
          · simp at hw_lo hw_hi hwo
            constructor
            · by_contra hle; push Not at hle
              exact hwo (-(firstDropSide (SL.H x_path) (-1) x_off : ℤ) - w).toNat (by omega) (by omega)
            · omega
        linarith [hH_int_orig w hw_orig.1 hw_orig.2]
    exact le_antisymm hle1 hge1
  obtain ⟨hP_pos, hP_max_aux⟩ := lowerPair_valleyPDate_lexMax SL hD.le hDom_aux hrinj hfin_aux hno_aux hN1_aux
  dsimp only at hP_pos hP_max_aux
  have hHw_lt_du : SL.H x_path w < SL.H x_path (dateOf u) := by dsimp only [a_val] at hRa_lt; linarith [hHw_eq]
  have hHw_lt_P : SL.H x_path w < SL.H x_path P := by linarith [hDom.2.1]
  have hw_ne_P : w ≠ P := fun h => by rw [h] at hHw_lt_P; linarith
  have hw_ne_du : w ≠ dateOf u := fun h => by rw [h] at hHw_lt_du; linarith
  have hw_min_lo : min P (dateOf u) ≤ min w P := by omega
  have hw_max_hi : max w P ≤ max P (dateOf u) := by omega
  have hw_P : w + valleyPDate (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 = P :=
    valleyPDate_shift_eq_of_rank_conn SL hrinj hw_in_aux.1 hw_in_aux.2 hP_in_aux.1 hP_in_aux.2
      (by nlinarith [hH_auxL, hHw_eq, hR_lt_thr, haux_lo])
      (by nlinarith [hH_auxR, hHw_eq, hR_lt_thr, haux_lo])
      hHw_lt_P hP_max_aux (fun t ht1 ht2 htw => hw_min_lex t (hw_min_lo.trans ht1) (ht2.trans hw_max_hi) htw)
  have hbw_ge : ENNReal.ofReal (R_rec u - a_val u) ≤ valleyRiseAt SL x_path w := by
    have h1 := valleyRiseAt_ge_of_lexMin SL (lowerPairMap SL (x_path, x_aux)).1 (u := a0) (v := b0) (w := w_nat)
      (by have := (Finset.mem_Icc.mp hw_mem).1; dsimp only [w] at *; omega)
      (by have := (Finset.mem_Icc.mp hw_mem).2; dsimp only [w] at *; omega)
      (fun t ht1 ht2 htw => hw_min t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩) htw)
    have hsh : liftShiftZ (w_nat : ℤ) (lowerPairMap SL (x_path, x_aux)).1 = liftShiftZ w x_path := by
      change liftShiftZ (w_nat : ℤ) (liftShiftZ (-(l_aux : ℤ)) x_path) = liftShiftZ w x_path
      rw [liftShiftZ_add, ← sub_eq_add_neg]
    have hrise_eq : valleyRiseAt SL (lowerPairMap SL (x_path, x_aux)).1 (w_nat : ℤ) = valleyRiseAt SL x_path w := by
      unfold valleyRiseAt; rw [hsh]
    rw [hrise_eq] at h1
    refine (ENNReal.ofReal_le_ofReal ?_).trans h1
    have haH : SL.H (lowerPairMap SL (x_path, x_aux)).1 (a0 : ℤ) - SL.H (lowerPairMap SL (x_path, x_aux)).1 (w_nat : ℤ) =
        SL.H x_path (min P (dateOf u)) - SL.H x_path w := by
      have hA := lowerPairMap_H_sub SL (x_path, x_aux) (a0 : ℤ)
      have hW := lowerPairMap_H_sub SL (x_path, x_aux) (w_nat : ℤ)
      rw [show (a0 : ℤ) - (l_aux : ℤ) = min P (dateOf u) by omega] at hA
      change SL.H (lowerPairMap SL (x_path, x_aux)).1 (w_nat : ℤ) - (lowerPairMap SL (x_path, x_aux)).2 =
        SL.H x_path w + x_aux at hW
      linarith
    have hbH : SL.H (lowerPairMap SL (x_path, x_aux)).1 (b0 : ℤ) - SL.H (lowerPairMap SL (x_path, x_aux)).1 (w_nat : ℤ) =
        SL.H x_path (max P (dateOf u)) - SL.H x_path w := by
      have hB := lowerPairMap_H_sub SL (x_path, x_aux) (b0 : ℤ)
      have hW := lowerPairMap_H_sub SL (x_path, x_aux) (w_nat : ℤ)
      rw [show (b0 : ℤ) - (l_aux : ℤ) = max P (dateOf u) by omega] at hB
      change SL.H (lowerPairMap SL (x_path, x_aux)).1 (w_nat : ℤ) - (lowerPairMap SL (x_path, x_aux)).2 =
        SL.H x_path w + x_aux at hW
      linarith
    rw [← min_sub_sub_right, haH, hbH]
    have hdu_lt_P : SL.H x_path (dateOf u) ≤ SL.H x_path P := by
      have hne_du : dateOf u ≠ P := by
        dsimp only [dateOf, o_end, P, l_orig, r_orig] at hP_in_orig ⊢; cases goNeg <;> simp <;> omega
      rcases hP_max_aux (dateOf u) hdu_strict.1 hdu_strict.2 hne_du with hlt | ⟨heq', _⟩; exact hlt.le; exact heq'.le
    have hRa_eq : R_rec u - a_val u = SL.H x_path (dateOf u) - SL.H x_path w := by dsimp only [a_val]; linarith
    rw [hRa_eq]
    rcases le_total P (dateOf u) with hPd | hdP
    · rw [min_eq_left hPd, max_eq_right hPd]; exact le_min (by linarith) le_rfl
    · rw [min_eq_right hdP, max_eq_left hdP]; exact le_min le_rfl (by linarith)
  have hw_ov : IsOverlapWitness SL θ β (x_path, x_off) w := by
    refine ⟨hw_P, by nlinarith [hHw_eq, hR_lt_thr], by nlinarith [hHw_eq, hx_lo, hR_pos], ?_⟩
    have habs : |SL.H x_path w + x_off| = R_rec u := by rw [hHw_eq, show -x_off - R_rec u + x_off = -R_rec u by ring, abs_neg, abs_of_pos hR_pos]
    rw [habs]; exact (ENNReal.ofReal_le_ofReal hsmall.le).trans hbw_ge
  have hbw_le : valleyRiseAt SL x_path w ≤ ENNReal.ofReal C₃ := by
    by_contra hgt; push Not at hgt; exact hno_ov ⟨w, hw_ov, hgt⟩
  have hle_C3 : R_rec u - a_val u ≤ C₃ := (ENNReal.ofReal_le_ofReal_iff hC₃).mp (hbw_ge.trans hbw_le)
  nlinarith

/-- Outward stop existence, drop bound `0 ≤ R_u - a_u ≤ β R_u + C₃`, and `b₀` lower bound from `(7)`
(`R12` L115 & L117) for a valley offset `x_off ∈ [2θ b₀, (1 - 2θ) b₀]` equipped with a good auxiliary
lower pair at `x_aux ∈ ((1 - 3θ/4) b₀, (1 - θ/2) b₀)` and no overlap violation at `(θ, β, C₃)`. -/
theorem outward_drop_bound_of_aux_and_no_overlap {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D θ β C₃ x_off x_aux : ℝ} (hD : 0 < D) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 8)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hC₃ : 0 ≤ C₃)
    {x_path : LiftState Torus} (hrinj : Function.Injective x_path.2.2)
    (hDom : (x_path, x_off) ∈ valleyDom SL D)
    (hfin : lowerPairFinite SL (x_path, x_off))
    (hno : ∀ t : ℤ, SL.H x_path t ≠ -x_off)
    (_hN1 : valleyCount SL 1 D (lowerPairMap SL (x_path, x_off)) = 1)
    (hx_lo : 2 * θ * (valleySmallerRise (SL.H x_path) x_path.2.2).toReal ≤ x_off)
    (hx_hi : x_off ≤ (1 - 2 * θ) * (valleySmallerRise (SL.H x_path) x_path.2.2).toReal)
    (hDom_aux : (x_path, x_aux) ∈ valleyDom SL D)
    (hfin_aux : lowerPairFinite SL (x_path, x_aux))
    (hno_aux : ∀ t : ℤ, SL.H x_path t ≠ -x_aux)
    (hN1_aux : valleyCount SL 1 D (lowerPairMap SL (x_path, x_aux)) = 1)
    (haux_lo : (1 - 3 * θ / 4) * (valleySmallerRise (SL.H x_path) x_path.2.2).toReal < x_aux)
    (haux_hi : x_aux < (1 - θ / 2) * (valleySmallerRise (SL.H x_path) x_path.2.2).toReal)
    (hno_ov : ¬ HasOverlapViolation SL θ β C₃ (x_path, x_off))
    (goNeg : Bool) :
    let b₀ := (valleySmallerRise (SL.H x_path) x_path.2.2).toReal
    let l_orig := firstDropSide (SL.H x_path) (-1) x_off
    let r_orig := firstDropSide (SL.H x_path) 1 x_off
    let l_aux := firstDropSide (SL.H x_path) (-1) x_aux
    let r_aux := firstDropSide (SL.H x_path) 1 x_aux
    let o_end : ℤ := if goNeg then -(l_orig : ℤ) else (r_orig : ℤ)
    let dateOf (u : ℕ) : ℤ := if goNeg then o_end - (u : ℤ) else o_end + (u : ℤ)
    let a_val (u : ℕ) : ℝ := -x_off - SL.H x_path (dateOf u)
    let R_rec (u : ℕ) : ℝ := Finset.sup' (Finset.range (u + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos u)⟩ a_val
    ∃ i_stop : ℕ,
      b₀ - x_off - θ * b₀ ≤ a_val i_stop ∧
      (∀ u < i_stop, a_val u < b₀ - x_off - θ * b₀) ∧
      (∀ u ≤ i_stop, -(l_aux : ℤ) ≤ dateOf u ∧ dateOf u ≤ (r_aux : ℤ)) ∧
      (∀ u ≤ i_stop, 0 ≤ R_rec u - a_val u ∧ R_rec u - a_val u ≤ β * R_rec u + C₃) ∧
      (∀ C_B : ℝ, 1 ≤ C_B →
        (∀ i ≤ pairLag (SL.H (lowerPairMap SL (x_path, x_aux)).1) (lowerPairMap SL (x_path, x_aux)).2,
          ((min (i : ℝ) ((pairLag (SL.H (lowerPairMap SL (x_path, x_aux)).1) (lowerPairMap SL (x_path, x_aux)).2 : ℝ) - (i : ℝ))) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
            SL.H (lowerPairMap SL (x_path, x_aux)).1 (i : ℤ) - (lowerPairMap SL (x_path, x_aux)).2) →
        ∀ q_len : ℕ, q_len < i_stop →
          (((q_len / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B - C₃ ≤ b₀) := by
  intro b₀ l_orig r_orig l_aux r_aux o_end dateOf a_val R_rec
  have hsp := lowerPairMap_spec SL hD.le hDom hfin hno; dsimp only at hsp
  have hsp_aux := lowerPairMap_spec SL hD.le hDom_aux hfin_aux hno_aux; dsimp only at hsp_aux
  have hlag_ge2 : 2 ≤ pairLag (SL.H (lowerPairMap SL (x_path, x_off)).1) (lowerPairMap SL (x_path, x_off)).2 := by
    have := hsp.1; have := hsp.2.1; have := hsp.2.2.1; omega
  have hlag_aux_ge2 : 2 ≤ pairLag (SL.H (lowerPairMap SL (x_path, x_aux)).1) (lowerPairMap SL (x_path, x_aux)).2 := by
    have := hsp_aux.1; have := hsp_aux.2.1; have := hsp_aux.2.2.1; omega
  have hfp := isFinitePair_pairLag hlag_ge2
  have hfp_aux := isFinitePair_pairLag hlag_aux_ge2
  have hb0_pos : 0 < b₀ := by
    have h1 : 0 < x_off := hDom.2.1
    by_contra hle; push Not at hle
    have h0 : (valleySmallerRise (SL.H x_path) x_path.2.2).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    rw [h0, mul_zero] at hx_hi; linarith
  have hx_lt_aux : x_off < x_aux := by nlinarith
  have hH_endL : SL.H x_path (-(l_orig : ℤ)) < -x_off := by
    have h0 := lowerPairMap_H_sub SL (x_path, x_off) 0; rw [SL.H_zero, zero_sub, zero_sub] at h0; linarith [hfp.2.1]
  have hH_endR : SL.H x_path (r_orig : ℤ) < -x_off := by
    have h0 := lowerPairMap_H_sub SL (x_path, x_off) (pairLag (SL.H (lowerPairMap SL (x_path, x_off)).1) (lowerPairMap SL (x_path, x_off)).2 : ℤ)
    have hsub : (pairLag (SL.H (lowerPairMap SL (x_path, x_off)).1) (lowerPairMap SL (x_path, x_off)).2 : ℤ) - (l_orig : ℤ) = (r_orig : ℤ) := by
      have := hsp.2.2.1; dsimp only [l_orig, r_orig]; omega
    rw [hsub] at h0; linarith [hfp.2.2.1]
  have hH_auxL : SL.H x_path (-(l_aux : ℤ)) < -x_aux := by
    have h0 := lowerPairMap_H_sub SL (x_path, x_aux) 0; rw [SL.H_zero, zero_sub, zero_sub] at h0; linarith [hfp_aux.2.1]
  have hH_auxR : SL.H x_path (r_aux : ℤ) < -x_aux := by
    have h0 := lowerPairMap_H_sub SL (x_path, x_aux) (pairLag (SL.H (lowerPairMap SL (x_path, x_aux)).1) (lowerPairMap SL (x_path, x_aux)).2 : ℤ)
    have hsub : (pairLag (SL.H (lowerPairMap SL (x_path, x_aux)).1) (lowerPairMap SL (x_path, x_aux)).2 : ℤ) - (l_aux : ℤ) = (r_aux : ℤ) := by
      have := hsp_aux.2.2.1; dsimp only [l_aux, r_aux]; omega
    rw [hsub] at h0; linarith [hfp_aux.2.2.1]
  have hl_le : l_orig ≤ l_aux := by
    by_contra hgt; push Not at hgt
    have hpos_int : 0 < x_off + SL.H x_path (-(l_aux : ℤ)) := by
      let idx : ℕ := l_orig - l_aux
      have h1 := hfp.2.2.2 idx (by dsimp only [idx]; omega) (by have := hsp.2.2.1; have := hsp.2.1; dsimp only [idx, l_orig, r_orig]; omega)
      have h0 := lowerPairMap_H_sub SL (x_path, x_off) (idx : ℤ)
      rw [show (idx : ℤ) - (l_orig : ℤ) = -(l_aux : ℤ) by dsimp only [idx]; omega] at h0; linarith
    linarith
  have hr_le : r_orig ≤ r_aux := by
    by_contra hgt; push Not at hgt
    have hpos_int : 0 < x_off + SL.H x_path (r_aux : ℤ) := by
      let idx : ℕ := l_orig + r_aux
      have h1 := hfp.2.2.2 idx (by have := hsp.1; dsimp only [idx, l_orig]; omega) (by have := hsp.2.2.1; dsimp only [idx, l_orig, r_orig]; omega)
      have h0 := lowerPairMap_H_sub SL (x_path, x_off) (idx : ℤ)
      rw [show (idx : ℤ) - (l_orig : ℤ) = (r_aux : ℤ) by dsimp only [idx]; omega] at h0; linarith
    linarith
  have hH_int_orig : ∀ t : ℤ, -(l_orig : ℤ) < t → t < (r_orig : ℤ) → -x_off < SL.H x_path t := fun t ht1 ht2 => by
    let idx : ℕ := (t + (l_orig : ℤ)).toNat
    have h1 := hfp.2.2.2 idx (by dsimp only [idx]; omega) (by have := hsp.2.2.1; dsimp only [idx, l_orig, r_orig]; omega)
    have h0 := lowerPairMap_H_sub SL (x_path, x_off) (idx : ℤ)
    rw [show (idx : ℤ) - (l_orig : ℤ) = t by dsimp only [idx]; omega] at h0; linarith
  have ha0_pos : 0 < a_val 0 := by
    dsimp only [a_val, dateOf, o_end]; cases goNeg <;> simp <;> linarith
  -- At the auxiliary exterior end `u_aux = |o_aux - o_end|`, `a_val u_aux > b₀ - x_off - θ b₀`!
  let u_aux : ℕ := if goNeg then l_aux - l_orig else r_aux - r_orig
  have hdate_aux : dateOf u_aux = if goNeg then -(l_aux : ℤ) else (r_aux : ℤ) := by
    dsimp only [dateOf, o_end, u_aux]; cases goNeg <;> simp <;> omega
  have ha_aux_ge : b₀ - x_off - θ * b₀ ≤ a_val u_aux := by
    dsimp only [a_val]; rw [hdate_aux]
    cases goNeg <;> simp <;> nlinarith
  have hex_stop : ∃ u : ℕ, b₀ - x_off - θ * b₀ ≤ a_val u := ⟨u_aux, ha_aux_ge⟩
  classical
  let i_stop : ℕ := Nat.find hex_stop
  have hi_stop_ge : b₀ - x_off - θ * b₀ ≤ a_val i_stop := Nat.find_spec hex_stop
  have hi_stop_min : ∀ u < i_stop, a_val u < b₀ - x_off - θ * b₀ := fun u hu => not_le.mp (Nat.find_min hex_stop hu)
  have hi_stop_le_aux : i_stop ≤ u_aux := Nat.find_min' hex_stop ha_aux_ge
  have hdate_in_aux : ∀ u ≤ i_stop, -(l_aux : ℤ) ≤ dateOf u ∧ dateOf u ≤ (r_aux : ℤ) := fun u hu => by
    dsimp only [dateOf, o_end, u_aux] at hi_stop_le_aux ⊢
    cases goNeg <;> simp at hi_stop_le_aux ⊢ <;> have := hsp.1 <;> have := hsp.2.1 <;> omega
  -- Drop bound `0 ≤ R_rec u - a_val u ≤ β * R_rec u + C₃` for all `u ≤ i_stop`!
  have hdrop : ∀ u ≤ i_stop, 0 ≤ R_rec u - a_val u ∧ R_rec u - a_val u ≤ β * R_rec u + C₃ := by
    intro u hu
    have hRa : a_val u ≤ R_rec u := Finset.le_sup' a_val (Finset.mem_range.mpr (Nat.lt_succ_self u))
    refine ⟨by linarith, ?_⟩
    by_cases heq : a_val u = R_rec u
    · have hR0 : 0 ≤ R_rec u := le_trans ha0_pos.le (Finset.le_sup' a_val (Finset.mem_range.mpr (Nat.succ_pos u)))
      rw [heq, sub_self]; positivity
    · have hu_lt : u < i_stop := by
        by_contra hge; push Not at hge
        have hui : u = i_stop := le_antisymm hu hge
        rw [hui] at heq; apply heq
        refine le_antisymm (Finset.le_sup' a_val (Finset.mem_range.mpr (Nat.lt_succ_self i_stop))) ?_
        refine Finset.sup'_le _ _ fun v hv => ?_
        have hvl : v ≤ i_stop := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        rcases eq_or_lt_of_le hvl with rfl | hlt
        · exact le_rfl
        · exact (hi_stop_min v hlt).le.trans hi_stop_ge
      have hR_lt_thr : R_rec u < b₀ - x_off - θ * b₀ :=
        (Finset.sup'_lt_iff _).mpr fun v hv => hi_stop_min v (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)) hu_lt)
      have hR_pos : 0 < R_rec u := lt_of_lt_of_le ha0_pos (Finset.le_sup' a_val (Finset.mem_range.mpr (Nat.succ_pos u)))
      by_cases hsmall : R_rec u - a_val u ≤ β * R_rec u
      · linarith
      · push Not at hsmall
        have hP_in_orig := valleyPDate_mem_lowerPair SL hD.le hDom hrinj hfin hno
        dsimp only at hP_in_orig
        have hdu_strict : -(l_aux : ℤ) < dateOf u ∧ dateOf u < (r_aux : ℤ) := by
          have h1 := hdate_in_aux u hu
          have hH_du_gt : -x_aux < SL.H x_path (dateOf u) := by
            have := hi_stop_min u hu_lt; dsimp only [a_val] at this; nlinarith
          constructor
          · by_contra hle; push Not at hle
            have : dateOf u = -(l_aux : ℤ) := le_antisymm hle h1.1; rw [this] at hH_du_gt; linarith [hH_auxL]
          · by_contra hle; push Not at hle
            have : dateOf u = (r_aux : ℤ) := le_antisymm h1.2 hle; rw [this] at hH_du_gt; linarith [hH_auxR]
        exact outward_drop_single_step SL hD hθ0 hθ1 hβ0 hC₃ hrinj hDom hx_lo hDom_aux hfin_aux hno_aux
          hN1_aux haux_lo hno_ov goNeg u hl_le hr_le hH_auxL hH_auxR hH_int_orig hP_in_orig
          (lt_of_le_of_ne hRa heq) hR_lt_thr hR_pos hsmall hdu_strict
  refine ⟨i_stop, hi_stop_ge, hi_stop_min, hdate_in_aux, hdrop, ?_⟩
  -- Finally, the `b₀` lower bound from `(7)` on `[o_end, dateOf q_len]` (`R12` L117)!
  intro C_B hCB1 hdepth_aux q_len hq_lt
  -- Among the `q_len + 1` distinct dates `dateOf 0, ..., dateOf q_len` in `[-l_aux, r_aux]`,
  -- at least one date `dateOf u` lies at distance `≥ q_len / 2` from BOTH `-l_aux` and `r_aux`!
  let idxOf (u : ℕ) : ℕ := (dateOf u + (l_aux : ℤ)).toNat
  let lag_aux : ℕ := pairLag (SL.H (lowerPairMap SL (x_path, x_aux)).1) (lowerPairMap SL (x_path, x_aux)).2
  have hlag_eq : lag_aux = l_aux + r_aux := hsp_aux.2.2.1
  have hidx_le : ∀ u ≤ q_len, idxOf u ≤ lag_aux := fun u hu => by
    have h1 := hdate_in_aux u (le_trans hu hq_lt.le); dsimp only [idxOf]; omega
  have hmid_ex : ∃ u ≤ q_len, q_len / 2 ≤ idxOf u ∧ q_len / 2 ≤ lag_aux - idxOf u := by
    let u0 : ℕ := q_len / 2
    by_cases hL : q_len / 2 ≤ idxOf u0
    · by_cases hR : q_len / 2 ≤ lag_aux - idxOf u0
      · exact ⟨u0, Nat.div_le_self _ _, hL, hR⟩
      · -- `idxOf u0 > lag_aux - q_len / 2`, so shift toward the other end (`u = 0` or `u = q_len`)!
        refine ⟨if goNeg then q_len else 0, by split_ifs <;> omega, ?_, ?_⟩ <;>
        · have h0 := hdate_in_aux 0 (Nat.zero_le _); have hq := hdate_in_aux q_len hq_lt.le
          dsimp only [idxOf, dateOf, o_end, u0] at h0 hq hL hR ⊢
          cases goNeg <;> simp at h0 hq hL hR ⊢ <;> omega
    · refine ⟨if goNeg then 0 else q_len, by split_ifs <;> omega, ?_, ?_⟩ <;>
      · have h0 := hdate_in_aux 0 (Nat.zero_le _); have hq := hdate_in_aux q_len hq_lt.le
        dsimp only [idxOf, dateOf, o_end, u0] at h0 hq hL ⊢
        cases goNeg <;> simp at h0 hq hL ⊢ <;> omega
  obtain ⟨u, hu_le, hdu_L, hdu_R⟩ := hmid_ex
  have hmin_ge : ((q_len / 2 : ℕ) : ℝ) ≤ min (idxOf u : ℝ) ((lag_aux : ℝ) - (idxOf u : ℝ)) := by
    refine le_min (by exact_mod_cast hdu_L) ?_
    have h1 : ((q_len / 2 : ℕ) : ℝ) ≤ ((lag_aux - idxOf u : ℕ) : ℝ) := by exact_mod_cast hdu_R
    rw [Nat.cast_sub (hidx_le u hu_le)] at h1; exact h1
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hmin_ge (by norm_num : (0 : ℝ) ≤ 4 / 5)
  have hdep := hdepth_aux (idxOf u) (hidx_le u hu_le)
  have hΔ_eq : SL.H (lowerPairMap SL (x_path, x_aux)).1 (idxOf u : ℤ) - (lowerPairMap SL (x_path, x_aux)).2 =
      x_aux + SL.H x_path (dateOf u) := by
    have h0 := lowerPairMap_H_sub SL (x_path, x_aux) (idxOf u : ℤ)
    have h1 := hdate_in_aux u (le_trans hu_le hq_lt.le)
    rw [show (idxOf u : ℤ) - (l_aux : ℤ) = dateOf u by dsimp only [idxOf]; omega] at h0; linarith
  have hΔ_le : x_aux + SL.H x_path (dateOf u) ≤ b₀ + C₃ := by
    have hdr := (hdrop u (le_trans hu_le hq_lt.le)).2
    have hR0 : 0 ≤ R_rec u := le_trans ha0_pos.le (Finset.le_sup' a_val (Finset.mem_range.mpr (Nat.succ_pos u)))
    have ha_ge : -C₃ ≤ a_val u := by nlinarith only [hdr, hR0, hβ1]
    have hx_pos : 0 < x_off := hDom.2.1
    have haux_hi' : x_aux < (1 - θ / 2) * b₀ := haux_hi
    dsimp only [a_val] at ha_ge
    nlinarith only [ha_ge, haux_hi', hx_pos, hθ0, hb0_pos]
  have hdiv := div_le_div_of_nonneg_right hpow (by linarith only [hCB1] : (0 : ℝ) ≤ C_B)
  linarith only [hdep, hΔ_eq, hΔ_le, hdiv]

end

end SmallParameterStandardMap.TwoPeak.R18
