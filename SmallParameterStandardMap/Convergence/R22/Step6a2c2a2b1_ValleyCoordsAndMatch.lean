module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2a2a_ArcHelpers
public import SmallParameterStandardMap.Convergence.R22.Step6a2b1b2c_AnchorOuterShear

@[expose] public section

/-!
# R22 Step 6a2c2a2b1: Canonical Valley Coordinates, Axis Anchor Closeness & `u_a = u_ext` Match

Exports:
1. Canonical valley displacement `valleyDisp` and scaled coordinate `valleyCoord` (using `round`),
   with `round_eq_of_abs_sub_lt_half`, `valleyDisp_eq_of_norm2_lt`, `valleyCoord_zero_zero`,
   `valleyDisp_sub_eq_of_norm2_lt`, and `valleyU_inv_e0`.
2. `anchor_valleyCoord_close`: exponentially fast convergence of row anchors `(i+1, 0)` to
   `(0, s_move n (i+1) 0 ω)` and column anchors `(0, j+1)` to `(t_move n 0 (j+1) ω, 0)`.
3. `out_u_arm_eq_u_ext_at_sa`: matches `out_out.u_arm a` with `u_ext (a - o).natAbs` on `ball 0 R_arm`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Canonical Valley Displacement & Coordinates -/

/-- Canonical valley displacement from entry `(0, 0)` to entry `(r, c)` at index `n`,
selecting the unique integer phase turn via `round`. -/
def valleyDisp {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n r c : ℕ) : ℝ × ℝ :=
  let k := ks (T.sub n)
  let z0 := T.mainOrb n 0 0 ω 0
  let z := T.mainOrb n r c ω 0
  let m : ℤ := round (F.phaseLift k z0 - F.phaseLift k z)
  (F.phaseLift k z + (m : ℝ) - F.phaseLift k z0, (F.sec k).energy z - (F.sec k).energy z0)

/-- Scaled valley coordinate `y(r, c) = exp (x_n) * U_*⁻¹ (valleyDisp (r, c))`. -/
def valleyCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n r c : ℕ) : ℝ × ℝ :=
  matApp (valleyU T ω n)⁻¹ (Real.exp (T.x_off n ω) • valleyDisp T ω n r c)

lemma round_eq_of_abs_sub_lt_half {a : ℝ} {m : ℤ} (h : |a - (m : ℝ)| < 1 / 2) :
    round a = m := by
  have hr : |a - (round a : ℝ)| ≤ 1 / 2 := abs_sub_round a
  have h1 : |((round a - m : ℤ) : ℝ)| < 1 := by
    push_cast
    have htri := abs_sub_le (round a : ℝ) a (m : ℝ)
    rw [abs_sub_comm (round a : ℝ) a] at htri
    linarith
  have h2 : |round a - m| < (1 : ℤ) := by exact_mod_cast h1
  have h3 := abs_lt.mp h2
  omega

lemma valleyDisp_eq_of_norm2_lt {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    {ω : T.Ω} {n r c : ℕ} {m : ℤ}
    (hm : norm2 (F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m : ℝ) -
        F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0),
      (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0) -
        (F.sec (ks (T.sub n))).energy (T.mainOrb n 0 0 ω 0)) < 1 / 2) :
    valleyDisp T ω n r c =
      (F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m : ℝ) -
        F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0),
       (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0) -
        (F.sec (ks (T.sub n))).energy (T.mainOrb n 0 0 ω 0)) := by
  have habs : |F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0) -
      F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) - (m : ℝ)| < 1 / 2 := by
    have h1 : |F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m : ℝ) -
        F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0)| ≤
        norm2 (F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m : ℝ) -
          F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0),
        (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0) -
          (F.sec (ks (T.sub n))).energy (T.mainOrb n 0 0 ω 0)) := by
      calc |F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m : ℝ) -
              F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0)|
          = Real.sqrt ((F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m : ℝ) -
              F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by unfold normSq2; linarith [sq_nonneg ((F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0) - (F.sec (ks (T.sub n))).energy (T.mainOrb n 0 0 ω 0))])
    rw [show F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0) -
        F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) - (m : ℝ) =
      -(F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m : ℝ) -
        F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0)) by ring, abs_neg]
    exact h1.trans_lt hm
  unfold valleyDisp; dsimp only
  rw [round_eq_of_abs_sub_lt_half habs]

lemma valleyCoord_zero_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n : ℕ) : valleyCoord T ω n 0 0 = (0, 0) := by
  have hd : valleyDisp T ω n 0 0 = (0, 0) := by unfold valleyDisp; simp
  simp [valleyCoord, hd, matApp]

lemma valleyDisp_sub_eq_of_norm2_lt {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    {ω : T.Ω} {n r₀ c₀ r c : ℕ} {m_rel : ℤ}
    (h0 : norm2 (valleyDisp T ω n r₀ c₀) < 1 / 4)
    (h1 : norm2 (valleyDisp T ω n r c) < 1 / 4)
    (hrel : norm2 (F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m_rel : ℝ) -
        F.phaseLift (ks (T.sub n)) (T.mainOrb n r₀ c₀ ω 0),
      (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0) -
        (F.sec (ks (T.sub n))).energy (T.mainOrb n r₀ c₀ ω 0)) < 1 / 4) :
    valleyDisp T ω n r c - valleyDisp T ω n r₀ c₀ =
      (F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m_rel : ℝ) -
        F.phaseLift (ks (T.sub n)) (T.mainOrb n r₀ c₀ ω 0),
       (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0) -
        (F.sec (ks (T.sub n))).energy (T.mainOrb n r₀ c₀ ω 0)) := by
  let k := ks (T.sub n)
  let m0 := round (F.phaseLift k (T.mainOrb n 0 0 ω 0) - F.phaseLift k (T.mainOrb n r₀ c₀ ω 0))
  let m1 := round (F.phaseLift k (T.mainOrb n 0 0 ω 0) - F.phaseLift k (T.mainOrb n r c ω 0))
  have hfst : ∀ u : ℝ × ℝ, |u.1| ≤ norm2 u := fun u => by
    calc |u.1| = Real.sqrt (u.1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ norm2 u := Real.sqrt_le_sqrt (by unfold normSq2; linarith [sq_nonneg u.2])
  have ha0 : |(valleyDisp T ω n r₀ c₀).1| < 1 / 4 := (hfst _).trans_lt h0
  have ha1 : |(valleyDisp T ω n r c).1| < 1 / 4 := (hfst _).trans_lt h1
  have har : |F.phaseLift k (T.mainOrb n r c ω 0) + (m_rel : ℝ) - F.phaseLift k (T.mainOrb n r₀ c₀ ω 0)| < 1 / 4 :=
    (hfst _).trans_lt hrel
  have hm_eq : m1 - m0 = m_rel := by
    have hdiff : |((m1 - m0 - m_rel : ℤ) : ℝ)| < 1 := by
      have hrew : ((m1 - m0 - m_rel : ℤ) : ℝ) =
          (valleyDisp T ω n r c).1 - (valleyDisp T ω n r₀ c₀).1 -
          (F.phaseLift k (T.mainOrb n r c ω 0) + (m_rel : ℝ) - F.phaseLift k (T.mainOrb n r₀ c₀ ω 0)) := by
        unfold valleyDisp; push_cast; ring
      rw [hrew]
      have h1' := abs_sub_le ((valleyDisp T ω n r c).1 - (valleyDisp T ω n r₀ c₀).1) 0
        (F.phaseLift k (T.mainOrb n r c ω 0) + (m_rel : ℝ) - F.phaseLift k (T.mainOrb n r₀ c₀ ω 0))
      have h2' := abs_sub_le (valleyDisp T ω n r c).1 0 (valleyDisp T ω n r₀ c₀).1
      simp only [sub_zero, zero_sub, abs_neg] at h1' h2'
      linarith
    have hzi : |m1 - m0 - m_rel| < (1 : ℤ) := by exact_mod_cast hdiff
    have hzi' := abs_lt.mp hzi
    omega
  ext
  · simp only [Prod.fst_sub, valleyDisp]
    have hm_r : (m1 : ℝ) - (m0 : ℝ) = (m_rel : ℝ) := by exact_mod_cast hm_eq
    linarith
  · simp only [Prod.snd_sub, valleyDisp]; ring

/-- Identity `U_* (1, -1) = σ_* • e_*`, i.e., `σ_* • U_*⁻¹ e_* = (1, -1)` whenever `σ_* ≠ 0`. -/
lemma valleyU_inv_e0 {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    {ω : T.Ω} {n : ℕ}
    (hP : det2 (valleyE0 T ω n) (valleyWP T ω n 0 0) = 1)
    (hQ : det2 (valleyE0 T ω n) (valleyWQ T ω n 0 0) = 1)
    (hσ : valleySigma T ω n ≠ 0) :
    valleySigma T ω n • matApp (valleyU T ω n)⁻¹ (valleyE0 T ω n) = (1, -1) := by
  have hU1m1 : matApp (valleyU T ω n) (1, -1) = valleySigma T ω n • valleyE0 T ω n := by
    unfold valleyU colMat valleySigma
    have h1 := hP; have h2 := hQ; unfold det2 at h1 h2
    ext
    · simp only [matApp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Prod.smul_fst, smul_eq_mul, det2]
      linear_combination -(valleyWP T ω n 0 0).1 * h2 + (valleyWQ T ω n 0 0).1 * h1
    · simp only [matApp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Prod.smul_snd, smul_eq_mul, det2]
      linear_combination -(valleyWP T ω n 0 0).2 * h2 + (valleyWQ T ω n 0 0).2 * h1
  have hdetU : (valleyU T ω n).det ≠ 0 := by rw [valleyU, colMat_det]; exact hσ
  have hinv := congrArg (matApp (valleyU T ω n)⁻¹) hU1m1
  rw [← matApp_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetU), matApp_one, matApp_smul] at hinv
  exact hinv.symm

/-! ## 2. Uniqueness of Inner-Arm & Outer-Arm Curves via Local Injectivity -/

/-- Local injectivity of `centeredSectionLiftStep` from `F.analytic_germs`. -/
lemma centeredSectionLiftStep_local_inj {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {z : Torus}
    (hBz2 : 2 ≤ (F.sec k).stepBound z)
    (hgerm : ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      (∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z)⁻¹ ^ 2 →
        germFwd ζ = centeredSectionLiftStep F k z ζ) ∧
      (∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * (F.sec k).stepBound z ^ 2)⁻¹ ^ 2 →
        germInv (germFwd ζ) = ζ)) :
    ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ,
      ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 → ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
      centeredSectionLiftStep F k z ζ₁ = centeredSectionLiftStep F k z ζ₂ → ζ₁ = ζ₂ := by
  obtain ⟨gF, gI, hg_eq, hg_inv⟩ := hgerm
  set Bz := (F.sec k).stepBound z
  have hBp : 0 < Bz := by linarith
  refine ⟨min Bz⁻¹ (2 * Bz ^ 2)⁻¹, lt_min (inv_pos.mpr hBp) (inv_pos.mpr (by positivity)),
    fun ζ₁ ζ₂ h1 h2 heq => ?_⟩
  have hm1 : ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < Bz⁻¹ ^ 2 := h1.trans_le (pow_le_pow_left₀ (by positivity) (min_le_left _ _) 2)
  have hm2 : ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < Bz⁻¹ ^ 2 := h2.trans_le (pow_le_pow_left₀ (by positivity) (min_le_left _ _) 2)
  have hi1 : ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 := h1.trans_le (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2)
  have hi2 : ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 := h2.trans_le (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2)
  have hgi1 := hg_inv ζ₁ hi1; have hgi2 := hg_inv ζ₂ hi2
  rw [hg_eq ζ₁ hm1] at hgi1; rw [hg_eq ζ₂ hm2] at hgi2
  rw [← hgi1, ← hgi2, heq]

/-- Two `DeepArmMotionOutput`s on the same inner arm `[min 0 J, max 0 J]` agree at `0`
on `ball 0 R_w` (`R_w ≤ exp (2 * κ * (x / 6))`), using only local step injectivity. -/
lemma inner_u_arm_eq_on_ball {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k x κ C_tr₁ C_adj₁ M₁ C_tr₂ C_adj₂ M₂ R_w : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {J : ℤ} {goNeg : Bool} {v : ℝ × ℝ} {d_J : ℝ}
    (hκ : 0 < κ) (hx : 0 < x) (hRw_pos : 0 < R_w) (hRw_le : R_w ≤ Real.exp (2 * κ * (x / 6)))
    (hcons : IsConsistentSectionOrbit F k orb h e)
    (h0_eq : (if goNeg then J - (J.natAbs : ℤ) else J + (J.natAbs : ℤ)) = 0)
    (hstep_inj : ∀ t : ℤ, ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ,
      ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 → ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
      centeredSectionLiftStep F k (orb t) ζ₁ = centeredSectionLiftStep F k (orb t) ζ₂ → ζ₁ = ζ₂)
    (o₁ : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg J.natAbs 0 v d_J κ C_tr₁ C_adj₁ M₁)
    (o₂ : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg J.natAbs 0 v d_J κ C_tr₂ C_adj₂ M₂)
    (hl₁ : o₁.idx (Fin.last o₁.numBlocks) = J.natAbs)
    (hl₂ : o₂.idx (Fin.last o₂.numBlocks) = J.natAbs) :
    ∀ w ∈ ball (0 : ℂ) R_w, o₁.u_arm 0 w = o₂.u_arm 0 w := by
  have hJ_inw : inwardDate 0 goNeg J.natAbs = J := by
    cases goNeg <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] at h0_eq ⊢ <;> omega
  have hblk_props : ∀ {C_tr C_adj M_cut : ℝ}
      (o : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg J.natAbs 0 v d_J κ C_tr C_adj M_cut),
      o.idx (Fin.last o.numBlocks) = J.natAbs →
      (∀ m ≤ J.natAbs, DifferentiableOn ℂ (o.u_arm (inwardDate 0 goNeg m)) (ball (0 : ℂ) R_w) ∧
        o.u_arm (inwardDate 0 goNeg m) 0 = (0, 0)) ∧
      (∀ m < J.natAbs, ∀ w ∈ ball (0 : ℂ) R_w,
        if goNeg then
          centeredSectionLiftStep F k (orb (inwardDate 0 true m)) (o.u_arm (inwardDate 0 true m) w) =
            o.u_arm (inwardDate 0 true (m + 1)) w
        else
          o.u_arm (inwardDate 0 false m) w =
            centeredSectionLiftStep F k (orb (inwardDate 0 false (m + 1))) (o.u_arm (inwardDate 0 false (m + 1)) w)) := by
    intro _ _ _ o hlast
    have hR_sub : ∀ r' : Fin o.numBlocks,
        ball (0 : ℂ) R_w ⊆ ball (0 : ℂ) (Real.exp (8 * κ *
          (h (if goNeg then J - (o.idx r'.castSucc : ℤ) else J + (o.idx r'.castSucc : ℤ)) + x / 6))) := fun r' => by
      have hmin := o.boundary_running_min (Fin.last o.numBlocks) (o.idx r'.castSucc) (o.idx_strictMono.monotone (Fin.le_last _))
      rw [hlast, h0_eq, hcons.1, zero_add] at hmin
      exact ball_subset_ball (hRw_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hκ, hx, hmin])))
    refine ⟨fun m hm => ?_, fun m hm w hw => ?_⟩
    · by_cases hJ0 : J.natAbs = 0
      · have hm0 : m = 0 := by omega
        have hJ_zero : J = 0 := by omega
        subst hm0; subst hJ_zero
        simp only [inwardDate, Nat.cast_zero, add_zero, sub_zero, ite_self]
        have hu : o.u_arm 0 = fun t => t • ofReal2 (centralVel (F.sec k).returnDeriv orb (fun t => h t + x / 6) 0 v d_J 0) :=
          funext o.u_arm_peak
        rw [hu]; exact ⟨(differentiable_id.smul_const _).differentiableOn, by ext <;> simp⟩
      · have hnp : 0 < o.numBlocks := by
          by_contra h0; have : Fin.last o.numBlocks = 0 := Fin.ext (by simp; omega)
          rw [this, o.idx_zero] at hlast; omega
        obtain ⟨r', hr1, hr2⟩ := exists_covering_block o.idx_zero o.idx_strictMono (show J.natAbs - m ≤ o.idx (Fin.last o.numBlocks) by rw [hlast]; omega) hnp
        have hmem : inwardDate 0 goNeg m ∈ Finset.Icc
            (min (if goNeg then J - (o.idx r'.castSucc : ℤ) else J + (o.idx r'.castSucc : ℤ))
                 (if goNeg then J - (o.idx r'.succ : ℤ) else J + (o.idx r'.succ : ℤ)))
            (max (if goNeg then J - (o.idx r'.castSucc : ℤ) else J + (o.idx r'.castSucc : ℤ))
                 (if goNeg then J - (o.idx r'.succ : ℤ) else J + (o.idx r'.succ : ℤ))) := by
          rw [Finset.mem_Icc]
          cases goNeg <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] at h0_eq ⊢ <;> omega
        exact ⟨((o.block_bounds r').1 _ hmem).2.1.mono (hR_sub r'), ((o.block_bounds r').1 _ hmem).1⟩
    · obtain ⟨r', _, hr1, hr2⟩ := exists_block_covering_idx o.idx_zero o.idx_strictMono (Fin.last o.numBlocks) (m := J.natAbs - 1 - m) (by rw [hlast]; omega)
      have hw_r := hR_sub r' hw
      cases goNeg
      · simp only [Bool.false_eq_true, ↓reduceIte] at h0_eq hw_r ⊢
        have hrec := ((o.block_bounds r').2 (inwardDate 0 false (m + 1)) (by simp [inwardDate]; omega) (by simp [inwardDate]; omega) w hw_r).2
        have hrew : inwardDate 0 false (m + 1) + 1 = inwardDate 0 false m := by simp [inwardDate]
        rw [hrew] at hrec; exact hrec
      · simp only [↓reduceIte] at h0_eq hw_r ⊢
        have hrec := ((o.block_bounds r').2 (inwardDate 0 true m) (by simp [inwardDate]; omega) (by simp [inwardDate]; omega) w hw_r).2
        have hrew : inwardDate 0 true m + 1 = inwardDate 0 true (m + 1) := by simp [inwardDate]
        rw [hrew] at hrec; exact hrec.symm
  have hp1 := hblk_props o₁ hl₁; have hp2 := hblk_props o₂ hl₂
  have heq := eqOn_ball_of_arm_recurrence F (k := k) (orb := orb) (o_ext := 0) (inwardFwd := goNeg)
    (armLen := J.natAbs) hRw_pos (f := o₁.u_arm) (g := o₂.u_arm)
    (fun j _ => hstep_inj _)
    (fun w _ => by rw [hJ_inw, o₁.u_arm_peak, o₂.u_arm_peak])
    (fun m hm => (hp1.1 m hm).1) (fun m hm => (hp2.1 m hm).1)
    (fun m hm => (hp1.1 m hm).2) (fun m hm => (hp2.1 m hm).2)
    hp1.2 hp2.2
  intro w hw
  simpa only [inwardDate, Nat.cast_zero, add_zero, sub_zero, ite_self] using heq 0 (Nat.zero_le _) w hw

/-! ## 3. Anchor Valley Coordinates on Axes (`(i+1, 0)` and `(0, j+1)`) -/

/-- Along the origin row `(0, 0) → (0, j+1)` and origin column `(0, 0) → (i+1, 0)`, the scaled
valley coordinates converge exponentially fast to `(t_move n 0 (j+1) ω, 0)` and `(0, s_move n (i+1) 0 ω)`. -/
theorem anchor_valleyCoord_close {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx) :
    (∀ i < M_idx, ∀ᶠ n in atTop,
      norm2 (valleyCoord T ω n (i + 1) 0 - (0, T.s_move n (i + 1) 0 ω)) ≤
        Real.exp (-(4 / 1000 : ℝ) * T.x_off n ω)) ∧
    (∀ j < M_idx, ∀ᶠ n in atTop,
      norm2 (valleyCoord T ω n 0 (j + 1) - (T.t_move n 0 (j + 1) ω, 0)) ≤
        Real.exp (-(4 / 1000 : ℝ) * T.x_off n ω)) := by
  have hone : ∀ (isP : Bool) (idx : ℕ), idx < M_idx → ∀ᶠ n in atTop,
      let r := if isP then 0 else idx + 1
      let c := if isP then idx + 1 else 0
      let param := if isP then T.t_move n r c ω else T.s_move n r c ω
      let e_dir : ℝ × ℝ := if isP then (1, 0) else (0, 1)
      norm2 (valleyCoord T ω n r c - param • e_dir) ≤ Real.exp (-(4 / 1000 : ℝ) * T.x_off n ω) := fun isP idx hidx => by
    let r := if isP then 0 else idx + 1
    let c := if isP then idx + 1 else 0
    have hr : r ≤ M_idx := by dsimp [r]; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hc : c ≤ M_idx := by dsimp [c]; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    obtain ⟨C_tr_o, C_adj_o, M_cut_o, C_tr_i, C_adj_i, M_cut_i, C_W, C_B,
      hCtro1, _, _, hCtri1, _, _, _, _, hgm⟩ :=
      global_motion_at_a_and_N T hks_pos hks_lim hω deg (Nat.zero_le M_idx) (Nat.zero_le M_idx) isP
        (fun _ _ => 0)
        (Eventually.of_forall fun _ => differentiableOn_const 0)
        (Eventually.of_forall fun _ _ _ => Complex.zero_im)
        (Eventually.of_forall fun _ _ _ _ _ _ => by simp; positivity)
    obtain ⟨C_Win, C_tr_in2, C_adj_in2, M_cut_in2, Z_in_seq, hCWin1, _, _, _, hinner⟩ :=
      inner_arm_B_z_bounds T hks_pos hks_lim hω (Nat.zero_le M_idx) (Nat.zero_le M_idx) isP
    have hrc_ev := row_col_valley_match_at_anchor hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le
      hr hc isP C_tr_o C_adj_o M_cut_o C_tr_i C_adj_i M_cut_i C_B (by linarith) (by linarith)
    have hfr_ev := (valley_frame_and_velocity_limits hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le).1
    have hth_ev := (goodOmega_x_off_top hω).1.eventually (arc_thresholds hCWin1 deg.hc_pos deg.hc_lt deg.hqc_lt)
    have h8_ev : ∀ᶠ n in atTop, (8 : ℝ) ≤ Real.exp (deg.c_disk * T.x_off n ω) / 2 := by
      have ht := (Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop deg.hc_pos).comp (goodOmega_x_off_top hω).1)).eventually (eventually_ge_atTop (16 : ℝ))
      exact ht.mono fun n hn => by simp only [Function.comp_def, id] at hn; linarith
    have hpar_ev : ∀ᶠ n in atTop, |(if isP then T.t_move n r c ω else T.s_move n r c ω)| ≤ 4 := by
      have hm := hω.moves r hr c hc; have hint := hω.intervals
      cases isP
      · have hlim := hm.1 (by dsimp [r]; omega)
        have hlt3 : |T.s_pos idx ω| < 3 := abs_lt.mpr ⟨by linarith [(hint.2.2.2.2.2.2.1 idx).1, hint.1],
          by linarith [(hint.2.2.2.2.2.2.1 idx).2, hint.2.2.1]⟩
        filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
        rw [Real.dist_eq] at hn; simp only [r, c, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hn ⊢
        have := abs_sub_abs_le_abs_sub (T.s_move n (idx + 1) 0 ω) (T.s_pos idx ω); linarith
      · have hlim := hm.2.1 (by dsimp [c]; omega)
        have hlt3 : |T.t_pos idx ω| < 3 := abs_lt.mpr ⟨by linarith [(hint.2.2.2.2.2.2.2 idx).1, hint.2.2.2.1],
          by linarith [(hint.2.2.2.2.2.2.2 idx).2, hint.2.2.2.2.2.1]⟩
        filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
        rw [Real.dist_eq] at hn; simp only [r, c, ↓reduceIte, Nat.add_sub_cancel] at hn ⊢
        have := abs_sub_abs_le_abs_sub (T.t_move n 0 (idx + 1) ω) (T.t_pos idx ω); linarith
    obtain ⟨_, _, n₀, _, _, hlaw⟩ := hω.array_laws
    have hks_sub_lim : Tendsto (fun n => ks (T.sub n)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hks_lim.comp T.strictMono_sub.tendsto_atTop)
        (Eventually.of_forall fun n => hks_pos (T.sub n))
    obtain ⟨_, _, _, _, _, hgerm_ev⟩ := F.analytic_germs
    filter_upwards [eventually_ge_atTop n₀, hgm, hinner, hrc_ev, hfr_ev, hth_ev, h8_ev, hpar_ev,
      hks_sub_lim.eventually hgerm_ev] with
      n hn hgm_n hinner_n hrc_n hfr_n hth_n h8_n hpar_n hgerm_n
    set x := T.x_off n ω; set D := T.D_band n ω
    have hL := hlaw n hn
    have hD_ge_x2 : x / 2 ≤ D := by
      have := hL.2.2.2.1
      linarith only [this, min_le_right (T.x_off n ω) (T.b_edge n ω - T.x_off n ω), hL.2.2.2.2.1, hL.2.1]
    obtain ⟨out_out, s_a, out_in, L_aJ, L_Jz, U_az, _, hsa_eq, hin_last, _, _, _, hZin_d, _, _, hreal,
      hpt, _, _, hblk⟩ := hgm_n
    obtain ⟨_, hZ0, _, hZ_im2, _, _, hBz_lip, out_in2, hin2_last, hZ_eq2⟩ := hinner_n
    have hcons0 := (hL.2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) 0 (Nat.zero_le _)).1
    have hstep_inj : ∀ t : ℤ, ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ,
        ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 → ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
        centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n 0 0 ω t) ζ₁ =
          centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n 0 0 ω t) ζ₂ → ζ₁ = ζ₂ := fun t => by
      rcases hgerm_n.2.2.2.2.2 (T.mainOrb n 0 0 ω t) (hcons0.2 t).1 with
        ⟨_, _, _, _, _, _, hBz2, _, _, _, gF, gI, _, _, hg_eq, _, _, hg_inv, _⟩
      exact centeredSectionLiftStep_local_inj hBz2 ⟨gF, gI, fun ζ hζ => hg_eq ζ hζ, fun ζ hζ => (hg_inv ζ hζ).2.1⟩
    have hZ_eq : ∀ w ∈ closedBall (0 : ℂ) (Real.exp ((4 / 5 : ℝ) * x)),
        out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * w) = Z_in_seq n w := fun w hw => by
      rw [hZ_eq2 w]
      have hbw : (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * w ∈ ball (0 : ℂ) (Real.exp (2 * ((2 - T.lam) / 1000) * (x / 6))) := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hw' : ‖w‖ ≤ Real.exp ((4 / 5 : ℝ) * x) := by simpa [mem_closedBall, dist_zero_right] using hw
        calc Real.exp (-(5 / 6 : ℝ) * x) * ‖w‖ ≤ Real.exp (-(5 / 6 : ℝ) * x) * Real.exp ((4 / 5 : ℝ) * x) :=
              mul_le_mul_of_nonneg_left hw' (Real.exp_pos _).le
          _ = Real.exp (-(1 / 30 : ℝ) * x) := by rw [← Real.exp_add]; congr 1; ring
          _ < Real.exp (2 * ((2 - T.lam) / 1000) * (x / 6)) :=
              Real.exp_lt_exp.mpr (by nlinarith [T.lam_lt_two, hth_n.1])
      have hord0 := (hL.2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) 0 (Nat.zero_le _)).2.2.1
      have h0_in : (if (if isP then !T.pOnLeft else T.pOnLeft) then
            (if isP then T.dateP n 0 0 ω else T.dateQ n 0 0 ω) - ((if isP then T.dateP n 0 0 ω else T.dateQ n 0 0 ω).natAbs : ℤ)
          else (if isP then T.dateP n 0 0 ω else T.dateQ n 0 0 ω) + ((if isP then T.dateP n 0 0 ω else T.dateQ n 0 0 ω).natAbs : ℤ)) = 0 := by
        cases isP <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;>
          simp only [hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord0 ⊢ <;> omega
      exact inner_u_arm_eq_on_ball (by linarith [T.lam_lt_two]) (by linarith only [hth_n.1])
        (Real.exp_pos _) le_rfl hcons0 h0_in hstep_inj out_in out_in2 hin_last hin2_last _ hbw
    have hR_lt : Real.exp (deg.c_disk * x) / 2 < Real.exp (deg.c_disk * x) := by linarith [Real.exp_pos (deg.c_disk * x)]
    have hR_le_45 : Real.exp (deg.c_disk * x) ≤ Real.exp ((4 / 5 : ℝ) * x) :=
      Real.exp_le_exp.mpr (by nlinarith only [deg.hc_lt, hth_n.1])
    have hR_le_56 : Real.exp (deg.c_disk * x) ≤ Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * deg.κ * x) :=
      Real.exp_le_exp.mpr (by nlinarith only [deg.hc_lt, deg.hκ_pos, hth_n.1])
    have hB_close : ∀ w ∈ closedBall (0 : ℂ) (Real.exp (deg.c_disk * x) / 2),
        norm2C (matAppComplex (valleyU T ω n)⁻¹
          ((Real.exp x : ℂ) • deriv (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) w -
            ofReal2 (if isP then valleyWP T ω n 0 0 else valleyWQ T ω n 0 0))) ≤ Real.exp (-(55 / 10000 : ℝ) * x) := fun w hw => by
      have hw_ball : w ∈ ball (0 : ℂ) (Real.exp (deg.c_disk * x)) := closedBall_subset_ball hR_lt hw
      have hev : (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) =ᶠ[𝓝 w] Z_in_seq n :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hw_ball) fun z hz =>
          hZ_eq z (ball_subset_closedBall (ball_subset_ball hR_le_45 hz))
      rw [hev.deriv_eq]
      have hlip := hBz_lip w (closedBall_subset_closedBall (le_trans hR_lt.le hR_le_45) hw)
      have hW_eq : (if isP then valleyWP T ω n 0 0 else valleyWQ T ω n 0 0) =
          matApp (transferMat (F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n 0 0 ω)
            (if isP then T.dateP n 0 0 ω else T.dateQ n 0 0 ω) 0)
            ((Real.exp (-(T.mainH n 0 0 ω (if isP then T.dateP n 0 0 ω else T.dateQ n 0 0 ω))) /
              det2 (T.mainVec n 0 0 ω (if isP then T.dateP n 0 0 ω else T.dateQ n 0 0 ω))
                (if isP then T.axisP n ω else T.axisQ n ω)) • (if isP then T.axisP n ω else T.axisQ n ω)) := by
        cases isP <;> rfl
      rw [hW_eq]
      have hw_norm : ‖w‖ ≤ Real.exp (deg.c_disk * x) := by
        have : ‖w‖ ≤ Real.exp (deg.c_disk * x) / 2 := by simpa [mem_closedBall, dist_zero_right] using hw
        linarith [Real.exp_pos (deg.c_disk * x)]
      have h1 : norm2C ((Real.exp x : ℂ) • deriv (Z_in_seq n) w - ofReal2 _) ≤
          4 * Real.exp (deg.c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x) :=
        hlip.trans (by gcongr)
      calc norm2C (matAppComplex (valleyU T ω n)⁻¹ _)
          ≤ Real.sqrt 2 * eucOpNorm (valleyU T ω n)⁻¹ * norm2C _ := norm2C_matAppComplex_le _ _
        _ ≤ Real.sqrt 2 * Real.exp (x / 400) * (Real.exp (-(85 / 10000 : ℝ) * x) + 4 * Real.exp (deg.c_disk * x) * Real.exp (-(5 / 6 : ℝ) * x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfr_n.2.2.2.2.1 (Real.sqrt_nonneg _))
              (h1.trans (by linarith [Real.exp_pos (-(85 / 10000 : ℝ) * x)])) (norm2C_nonneg _) (by positivity)
        _ ≤ Real.exp (-(55 / 10000 : ℝ) * x) := hth_n.2.2.2.2.2.1
    have hU_e : matApp (valleyU T ω n)⁻¹ (if isP then valleyWP T ω n 0 0 else valleyWQ T ω n 0 0) =
        (if isP then (1, 0) else (0, 1)) := by
      cases isP
      · exact colMat_inv_matApp_snd hfr_n.1
      · exact colMat_inv_matApp_fst hfr_n.1
    have hint_arc := integrate_Z_in_to_valley_arc (U_inv := (valleyU T ω n)⁻¹)
      (Z_in := fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))
      (W00 := if isP then valleyWP T ω n 0 0 else valleyWQ T ω n 0 0) (y_anchor := (0, 0))
      (e_dir := if isP then (1, 0) else (0, 1)) (x := x)
      (R := Real.exp (deg.c_disk * x) / 2) (R_big := Real.exp (deg.c_disk * x))
      (err_v := Real.exp (-(55 / 10000 : ℝ) * x))
      (by positivity) hR_lt (Real.exp_pos _).le
      (by rw [hZ_eq 0 (mem_closedBall_self (Real.exp_pos _).le), hZ0])
      (hZin_d.mono (ball_subset_ball hR_le_56)) hU_e hB_close
    have hr0_eq : (if isP then r else 0) = 0 := by dsimp [r]; cases isP <;> rfl
    have hc0_eq : (if isP then 0 else c) = 0 := by dsimp [c]; cases isP <;> rfl
    have hrc_n' := hrc_n
    dsimp only [RowColValleyMatchAt] at hrc_n'
    rw [hr0_eq, hc0_eq] at hrc_n'
    have hrc_inst := hrc_n' out_out s_a out_in L_aJ L_Jz U_az
      hsa_eq hin_last
      (fun y hy => ⟨(hreal y hy).2.2.1, (hreal y hy).2.2.2.1, (hreal y hy).2.2.2.2.2.2.1⟩)
      (fun t ht => by
        have hp := hpt t ht; have hb := hblk t ht
        refine ⟨hp.1, hp.2.1, hp.2.2.2.2.1, ?_, hp.2.2.2.2.2.2, hb.1, hb.2⟩
        have h0 := hp.2.2.2.2.2.1; simp only [zero_smul, add_zero] at h0; exact h0)
    obtain ⟨m_z, hm_z, hm_bd⟩ := hrc_inst.2.1
    have hm_lt : norm2 (F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m_z : ℝ) -
        F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0),
      (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0) -
        (F.sec (ks (T.sub n))).energy (T.mainOrb n 0 0 ω 0)) < 1 / 2 := by
      refine hm_bd.trans_lt ?_
      have := Real.add_one_le_exp ((9994 / 10000 : ℝ) * x)
      rw [show -(9994 / 10000 : ℝ) * x = -((9994 / 10000 : ℝ) * x) by ring, Real.exp_neg, inv_eq_one_div,
        div_lt_iff₀ (Real.exp_pos _)]
      linarith only [this, hth_n.1]
    have hdisp_eq : valleyDisp T ω n r c =
        (F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m_z : ℝ) -
          F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0),
         (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0) -
          (F.sec (ks (T.sub n))).energy (T.mainOrb n 0 0 ω 0)) :=
      valleyDisp_eq_of_norm2_lt T hm_lt
    set param := if isP then T.t_move n r c ω else T.s_move n r c ω
    have hpar_mem : (param : ℂ) ∈ closedBall (0 : ℂ) (Real.exp (deg.c_disk * x) / 2) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith only [hpar_n, hth_n.2.1]
    have harc_p := hint_arc (param : ℂ) hpar_mem
    have hpar_im : (out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).1.im = 0 ∧
        (out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).2.im = 0 := by
      have h1 := hZ_eq (param : ℂ) (closedBall_subset_closedBall (le_trans hR_lt.le hR_le_45) hpar_mem)
      rw [h1]
      exact hZ_im2 param (by rw [← deg.hκ_eq]; linarith only [hpar_n, hth_n.2.1, hR_lt, hR_le_56])
    let z_re : ℝ × ℝ := ((out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).1.re,
      (out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).2.re)
    let Y_p : ℂ × ℂ := ofReal2 (0, 0) + (Real.exp x : ℂ) • matAppComplex (valleyU T ω n)⁻¹
      (out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)))
    have hY_re : matApp (valleyU T ω n)⁻¹ (Real.exp x • z_re) = (Y_p.1.re, Y_p.2.re) := by
      ext <;> dsimp only [Y_p, z_re] <;>
        simp only [matApp, matAppComplex, ofReal2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, zero_add, hpar_im.1, hpar_im.2] <;> ring
    have ht1 : norm2 (valleyCoord T ω n r c - matApp (valleyU T ω n)⁻¹ (Real.exp x • z_re)) ≤
        Real.exp (-(1 / 2 : ℝ) * x) := by
      unfold valleyCoord; rw [← matApp_sub, ← smul_sub, matApp_smul, norm2_smul, abs_of_pos (Real.exp_pos _)]
      have hle_hm : norm2 (valleyDisp T ω n r c - z_re) ≤ Real.exp (-187 * D) := by
        rw [hdisp_eq]; refine hm_z.trans ?_; cases isP <;> [exact le_rfl; exact (Real.exp_pos _).le]
      have hpos_term : 0 ≤ Real.sqrt 2 * Real.exp (x / 400) * (16 * Real.exp (-(5 / 6 : ℝ) * x)) * 4 * Real.sqrt 2 := by positivity
      calc Real.exp x * norm2 (matApp (valleyU T ω n)⁻¹ (valleyDisp T ω n r c - z_re))
          ≤ Real.exp x * (eucOpNorm (valleyU T ω n)⁻¹ * norm2 (valleyDisp T ω n r c - z_re)) :=
            mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm _ _) (Real.exp_pos _).le
        _ ≤ Real.exp x * (Real.exp (x / 400) * Real.exp (-187 * (x / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hfr_n.2.2.2.2.1 (hle_hm.trans (Real.exp_le_exp.mpr (by linarith only [hD_ge_x2])))
              (Real.sqrt_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp x * Real.exp (x / 400) * Real.exp (-187 * (x / 2)) := by ring
        _ ≤ Real.exp (-(1 / 2 : ℝ) * x) := by linarith only [hth_n.2.2.2.2.2.2.2.2, hpos_term]
    let u_vec : ℝ × ℝ := matApp (valleyU T ω n)⁻¹ (Real.exp x • z_re) - param • (if isP then (1, 0) else (0, 1))
    have ht2 : norm2 u_vec ≤ Real.exp (-(55 / 10000 : ℝ) * x) * (Real.exp (deg.c_disk * x) / 2) := by
      have ha1 : |u_vec.1| ≤ Real.exp (-(55 / 10000 : ℝ) * x) * |param| := by
        have hrew : u_vec.1 =
            (Y_p.1 - ((0 : ℝ) : ℂ) - (((if isP then (1 : ℝ) else 0) : ℝ) : ℂ) * (param : ℂ)).re := by
          dsimp only [u_vec]; rw [hY_re]; cases isP <;> simp
        rw [hrew]; refine (Complex.abs_re_le_norm _).trans ?_
        have h1 := harc_p.1; rw [Complex.norm_real, Real.norm_eq_abs] at h1
        cases isP <;> simpa only [Y_p, Bool.false_eq_true, ↓reduceIte] using h1
      have ha2 : |u_vec.2| ≤ Real.exp (-(55 / 10000 : ℝ) * x) * |param| := by
        have hrew : u_vec.2 =
            (Y_p.2 - ((0 : ℝ) : ℂ) - (((if isP then (0 : ℝ) else 1) : ℝ) : ℂ) * (param : ℂ)).re := by
          dsimp only [u_vec]; rw [hY_re]; cases isP <;> simp
        rw [hrew]; refine (Complex.abs_re_le_norm _).trans ?_
        have h2 := harc_p.2; rw [Complex.norm_real, Real.norm_eq_abs] at h2
        cases isP <;> simpa only [Y_p, Bool.false_eq_true, ↓reduceIte] using h2
      have hsq : norm2 u_vec ≤ Real.sqrt 2 * (Real.exp (-(55 / 10000 : ℝ) * x) * |param|) := by
        have hle := Real.sqrt_le_sqrt (show normSq2 u_vec ≤ 2 * (Real.exp (-(55 / 10000 : ℝ) * x) * |param|) ^ 2 by
          unfold normSq2
          have s1 := pow_le_pow_left₀ (abs_nonneg _) ha1 2
          have s2 := pow_le_pow_left₀ (abs_nonneg _) ha2 2
          rw [sq_abs] at s1 s2; linarith only [s1, s2])
        rwa [Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)] at hle
      have h4_le : Real.sqrt 2 * |param| ≤ Real.exp (deg.c_disk * x) / 2 := by
        have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith only [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
        nlinarith only [hsq2, abs_nonneg param, hpar_n, h8_n]
      calc norm2 u_vec ≤ Real.sqrt 2 * (Real.exp (-(55 / 10000 : ℝ) * x) * |param|) := hsq
        _ = Real.exp (-(55 / 10000 : ℝ) * x) * (Real.sqrt 2 * |param|) := by ring
        _ ≤ Real.exp (-(55 / 10000 : ℝ) * x) * (Real.exp (deg.c_disk * x) / 2) :=
            mul_le_mul_of_nonneg_left h4_le (Real.exp_pos _).le
    have htri : norm2 (valleyCoord T ω n r c - param • (if isP then (1, 0) else (0, 1))) ≤
        norm2 (valleyCoord T ω n r c - matApp (valleyU T ω n)⁻¹ (Real.exp x • z_re)) + norm2 u_vec := by
      have := norm2_add_le (valleyCoord T ω n r c - matApp (valleyU T ω n)⁻¹ (Real.exp x • z_re)) u_vec
      simpa only [u_vec, sub_add_sub_cancel] using this
    exact (htri.trans (add_le_add ht1 ht2)).trans hth_n.2.2.2.2.2.2.2.1
  refine ⟨fun i hi => (hone false i hi).mono fun n hn => ?_, fun j hj => (hone true j hj).mono fun n hn => ?_⟩
  · simpa only [Bool.false_eq_true, ↓reduceIte, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one] using hn
  · simpa only [↓reduceIte, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one] using hn

/-! ## 3. Matching `out_out.u_arm a_n` With `u_ext (k_a n)` on `ball 0 R_arm` -/

lemma out_u_arm_eq_u_ext_at_sa {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {H : ℤ → ℝ} {J a o : ℤ} {goNeg : Bool}
    {v_J : ℝ × ℝ} {d_J κ C_tr C_adj M_cut R_arm : ℝ} (hκ : 0 < κ) (hR : 0 < R_arm)
    (hord : if goNeg then o ≤ a ∧ a < J else J < a ∧ a ≤ o)
    (out : DeepArmMotionOutput F k orb H J goNeg (J - o).natAbs (J - a).natAbs v_J d_J κ C_tr C_adj M_cut)
    (s_a : Fin (out.numBlocks + 1))
    (hsa_idx : out.idx s_a = (J - a).natAbs)
    (hH_sa_nn : 0 ≤ H a)
    (hR_le : R_arm ≤ Real.exp (4 * κ * H a))
    {u_ext : ℕ → ℂ → ℂ × ℂ}
    (hstep_inj : ∀ t : ℤ, ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ,
      ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 → ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
      centeredSectionLiftStep F k (orb t) ζ₁ = centeredSectionLiftStep F k (orb t) ζ₂ → ζ₁ = ζ₂)
    (hu_peak : ∀ t ∈ ball (0 : ℂ) R_arm,
      u_ext (J - o).natAbs t = t • ofReal2 (centralVel (F.sec k).returnDeriv orb H J v_J d_J J))
    (hu_diff : ∀ j ≤ (J - o).natAbs, DifferentiableOn ℂ (u_ext j) (ball (0 : ℂ) R_arm) ∧ u_ext j 0 = (0, 0))
    (hu_rec : ∀ j < (J - o).natAbs, ∀ w ∈ ball (0 : ℂ) R_arm,
      if goNeg then
        centeredSectionLiftStep F k (orb (inwardDate o true j)) (u_ext j w) = u_ext (j + 1) w
      else
        u_ext j w = centeredSectionLiftStep F k (orb (inwardDate o false (j + 1))) (u_ext (j + 1) w)) :
    ∀ w ∈ ball (0 : ℂ) R_arm, out.u_arm a w = u_ext (a - o).natAbs w := by
  let L' := (J - a).natAbs
  let K_a := (a - o).natAbs
  have hsa_le : s_a.val ≤ out.numBlocks := Nat.lt_succ_iff.mp s_a.isLt
  have hL'_pos : 0 < L' := by dsimp [L']; cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord <;> omega
  have hshift : ∀ m : ℕ, inwardDate a goNeg m = inwardDate o goNeg (K_a + m) := fun m => by
    dsimp [K_a]; cases goNeg <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have hJ_eq : inwardDate a goNeg L' = J := by
    dsimp [L']; cases goNeg <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have ha_eq : (if goNeg then J - (out.idx s_a : ℤ) else J + (out.idx s_a : ℤ)) = a := by
    rw [hsa_idx]; cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have hR_in_r : ∀ r : Fin out.numBlocks, r.val < s_a.val →
      ball (0 : ℂ) R_arm ⊆ ball (0 : ℂ) (Real.exp (8 * κ * H (if goNeg then
        J - (out.idx r.castSucc : ℤ) else J + (out.idx r.castSucc : ℤ)))) := fun r hr => by
    have hle_sa : r.castSucc ≤ s_a := Fin.le_iff_val_le_val.mpr (by simp; omega)
    have hHr := out.boundary_running_min s_a (out.idx r.castSucc) (out.idx_strictMono.monotone hle_sa)
    rw [ha_eq] at hHr
    exact ball_subset_ball (hR_le.trans (Real.exp_le_exp.mpr (by nlinarith)))
  have hmem_blk : ∀ m : ℕ, m ≤ L' → ∃ r : Fin out.numBlocks, r.val < s_a.val ∧
      inwardDate a goNeg m ∈ Finset.Icc
        (min (if goNeg then J - (out.idx r.castSucc : ℤ) else J + (out.idx r.castSucc : ℤ))
             (if goNeg then J - (out.idx r.succ : ℤ) else J + (out.idx r.succ : ℤ)))
        (max (if goNeg then J - (out.idx r.castSucc : ℤ) else J + (out.idx r.castSucc : ℤ))
             (if goNeg then J - (out.idx r.succ : ℤ) else J + (out.idx r.succ : ℤ))) := fun m hm => by
    have hsa_pos : 0 < s_a.val := by
      by_contra h0; have : s_a = 0 := Fin.ext (by change s_a.val = 0; omega)
      rw [this, out.idx_zero] at hsa_idx; dsimp [L'] at hL'_pos; omega
    by_cases hm0 : m = 0
    · refine ⟨⟨s_a.val - 1, by omega⟩, by dsimp; omega, Finset.mem_Icc.mpr ?_⟩
      have hsucc : (⟨s_a.val - 1, by omega⟩ : Fin out.numBlocks).succ = s_a := Fin.ext (by simp; omega)
      rw [hsucc, ha_eq, hm0]
      have hle := out.idx_strictMono.monotone (Fin.castSucc_le_succ (⟨s_a.val - 1, by omega⟩ : Fin out.numBlocks))
      rw [hsucc, hsa_idx] at hle
      cases goNeg <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
    · have hlt : L' - m < out.idx s_a := by rw [hsa_idx]; dsimp [L']; omega
      obtain ⟨r, hr_lt, hr1, hr2⟩ := exists_block_covering_idx out.idx_zero out.idx_strictMono s_a hlt
      refine ⟨r, hr_lt, Finset.mem_Icc.mpr ?_⟩
      cases goNeg <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have hnat : ∀ k' : ℕ, (inwardDate a goNeg k' - o).natAbs = K_a + k' := fun k' => by
    rw [hshift k']; cases goNeg <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] <;> omega
  have heq := eqOn_ball_of_arm_recurrence F (k := k) (orb := orb) (o_ext := a) (inwardFwd := goNeg)
    (armLen := L') hR (f := out.u_arm) (g := fun t w => u_ext (t - o).natAbs w)
    (fun j _ => hstep_inj _)
    (fun w hw => by rw [hJ_eq, out.u_arm_peak, hu_peak w hw])
    (fun m hm => by
      obtain ⟨r, hr, hmem⟩ := hmem_blk m hm
      exact ((out.block_bounds r).1 _ hmem).2.1.mono (hR_in_r r hr))
    (fun m hm => by
      rw [hnat m]; exact (hu_diff (K_a + m) (by dsimp [K_a, L'] at hm ⊢; cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord <;> omega)).1)
    (fun m hm => by
      obtain ⟨r, _, hmem⟩ := hmem_blk m hm; exact ((out.block_bounds r).1 _ hmem).1)
    (fun m hm => by
      rw [hnat m]; exact (hu_diff (K_a + m) (by dsimp [K_a, L'] at hm ⊢; cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord <;> omega)).2)
    (fun m hm w hw => by
      have hlt : L' - (m + 1) < out.idx s_a := by rw [hsa_idx]; dsimp [L']; omega
      obtain ⟨r, hr_lt, hr1, hr2⟩ := exists_block_covering_idx out.idx_zero out.idx_strictMono s_a hlt
      have hw_r := hR_in_r r hr_lt hw
      cases goNeg
      · simp only [Bool.false_eq_true, ↓reduceIte] at hord hw_r ⊢
        have hhi : min (J + (out.idx r.castSucc : ℤ)) (J + (out.idx r.succ : ℤ)) ≤ inwardDate a false (m + 1) ∧
            inwardDate a false (m + 1) < max (J + (out.idx r.castSucc : ℤ)) (J + (out.idx r.succ : ℤ)) := by
          simp only [inwardDate, Bool.false_eq_true, ↓reduceIte]; omega
        have hstep := ((out.block_bounds r).2 (inwardDate a false (m + 1)) hhi.1 hhi.2 w hw_r).2
        have hrew : inwardDate a false (m + 1) + 1 = inwardDate a false m := by simp [inwardDate]; omega
        rw [hrew] at hstep; exact hstep
      · simp only [↓reduceIte] at hord hw_r ⊢
        have hhi : min (J - (out.idx r.castSucc : ℤ)) (J - (out.idx r.succ : ℤ)) ≤ inwardDate a true m ∧
            inwardDate a true m < max (J - (out.idx r.castSucc : ℤ)) (J - (out.idx r.succ : ℤ)) := by
          simp only [inwardDate, ↓reduceIte]; omega
        have hstep := ((out.block_bounds r).2 (inwardDate a true m) hhi.1 hhi.2 w hw_r).2
        have hrew : inwardDate a true m + 1 = inwardDate a true (m + 1) := by simp [inwardDate]; omega
        rw [hrew] at hstep; exact hstep.symm)
    (fun m hm w hw => by
      have hrec_m := hu_rec (K_a + m) (by dsimp [K_a, L'] at hm ⊢; cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord <;> omega) w hw
      have hrew1 : K_a + m + 1 = K_a + (m + 1) := by omega
      cases goNeg
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrec_m ⊢
        rw [hnat m, hnat (m + 1), ← hrew1, hshift (m + 1)]; exact hrec_m
      · simp only [↓reduceIte] at hrec_m ⊢
        rw [hnat m, hnat (m + 1), ← hrew1, hshift m]; exact hrec_m)
  intro w hw
  have h0 := heq 0 (Nat.zero_le _) w hw
  simpa only [inwardDate, Nat.cast_zero, add_zero, sub_zero, ite_self] using h0

end

end SmallParameterStandardMap.R22.Step6
