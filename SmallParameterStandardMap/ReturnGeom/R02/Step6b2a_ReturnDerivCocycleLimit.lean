module

public import SmallParameterStandardMap.ReturnGeom.R02.Step6b1_CenteredGermLimit
public import SmallParameterStandardMap.Tower.R02

@[expose] public section

/-!
# `R02` Stage 6b2a: Physical-Frame Limiting Derivative Cocycle and Uniform `m`-Step Convergence

Builds on `Step6b1_CenteredGermLimit` and `SmallParameterStandardMap.Tower.R02` to establish:
1. `limPhysStepMat`: exact algebraic formula for `actionFrame x.1 * limitingAngleDeriv x * (actionFrame x.1)⁻¹`
   and its `r`-step cocycle product `actionFrame_conj_limitingAngleDerivProd`.
2. `returnDeriv_close_ev`: uniform entrywise convergence of `(pre.sec (ks n)).returnDeriv z`
   to `limPhysStepMat D_plus D_minus (pre.fastLift (ks n) z)` on `{ z ∈ goodCarrier | δ ≤ |s| ≤ B_s }`.
3. `cocycleProd_log_eucOpNorm_close_ev`: uniform convergence of the `(m + 1)`-step log operator norm
   on `{ z ∈ goodCarrier | δ ≤ |s| ≤ C + 1 }`.
-/

set_option autoImplicit false

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators Matrix ENNReal

/-! ## 1. Conjugated limiting derivative cocycle and elementary matrix bounds -/

/-- Limiting one-step Jacobian in the physical frame `actionFrame x.1`:
`B_s * limitingAngleDeriv(x) * B_s⁻¹ = !![1, s⁻¹; 0, 1] * !![1, 0; 2π (s/|s|) D_i cosRad q, 1]`. -/
noncomputable def limPhysStepMat (D_plus D_minus : ℝ) (x : SmallParameterStandardMap.LimitingState) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let s := x.1
  let i := x.2.1
  let q := x.2.2.1
  if s = 0 then 1
  else
    !![1 + 2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus i / |s|) * SmallParameterStandardMap.cosRad q, s⁻¹;
      2 * Real.pi * (s / |s|) * SmallParameterStandardMap.sheetD D_plus D_minus i * SmallParameterStandardMap.cosRad q, 1]

lemma limPhysStepMat_eq_mul (D_plus D_minus : ℝ) (x : SmallParameterStandardMap.LimitingState) (hx : x.1 ≠ 0) :
    limPhysStepMat D_plus D_minus x =
      !![1, x.1⁻¹; 0, 1] *
        !![1, 0; 2 * Real.pi * (x.1 / |x.1|) * SmallParameterStandardMap.sheetD D_plus D_minus x.2.1 *
          SmallParameterStandardMap.cosRad x.2.2.1, 1] := by
  have habs : |x.1| ≠ 0 := (abs_pos.mpr hx).ne'
  unfold limPhysStepMat; dsimp only; simp only [hx, ↓reduceIte]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [hx, habs]

lemma det_limPhysStepMat (D_plus D_minus : ℝ) (x : SmallParameterStandardMap.LimitingState) :
    (limPhysStepMat D_plus D_minus x).det = 1 := by
  by_cases hx : x.1 = 0
  · simp [limPhysStepMat, hx]
  · rw [limPhysStepMat_eq_mul D_plus D_minus x hx, Matrix.det_mul]
    simp [Matrix.det_fin_two]

lemma det_cocycleProdGen_one {α : Type*} (f : α → α) (A : α → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ x, (A x).det = 1) (x : α) (r : ℕ) :
    (SmallParameterStandardMap.cocycleProdGen f A x r).det = 1 := by
  induction r with
  | zero => simp [SmallParameterStandardMap.cocycleProdGen]
  | succ r ih =>
      simp only [SmallParameterStandardMap.cocycleProdGen, Matrix.det_mul, hA, ih, one_mul]

lemma actionFrame_conj_limitingAngleDeriv (D_plus D_minus : ℝ) (x : SmallParameterStandardMap.LimitingState)
    (hx : x.1 ≠ 0) :
    SmallParameterStandardMap.actionFrame x.1 * SmallParameterStandardMap.limitingAngleDeriv D_plus D_minus x *
        (SmallParameterStandardMap.actionFrame x.1)⁻¹ =
      limPhysStepMat D_plus D_minus x := by
  have habs : |x.1| ≠ 0 := (abs_pos.mpr hx).ne'
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  rw [actionFrame_inv_eq hx]
  unfold SmallParameterStandardMap.actionFrame SmallParameterStandardMap.limitingAngleDeriv limPhysStepMat
  dsimp only
  simp only [hx, ↓reduceIte]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hx, habs, hpi] <;> ring

lemma actionFrame_conj_limitingAngleDerivProd (D_plus D_minus : ℝ) (x : SmallParameterStandardMap.LimitingState)
    (hx : x.1 ≠ 0) (r : ℕ) :
    SmallParameterStandardMap.actionFrame x.1 * SmallParameterStandardMap.limitingAngleDerivProd D_plus D_minus x r *
        (SmallParameterStandardMap.actionFrame x.1)⁻¹ =
      SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
        (limPhysStepMat D_plus D_minus) x r := by
  have hunit : IsUnit (SmallParameterStandardMap.actionFrame x.1).det := by
    rw [actionFrame_det, isUnit_iff_ne_zero]
    have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    exact neg_ne_zero.mpr (div_ne_zero hx (pow_ne_zero 2 hpi))
  have hmul_inv : SmallParameterStandardMap.actionFrame x.1 * (SmallParameterStandardMap.actionFrame x.1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hinv_mul : (SmallParameterStandardMap.actionFrame x.1)⁻¹ * SmallParameterStandardMap.actionFrame x.1 = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  induction r with
  | zero =>
      simp only [SmallParameterStandardMap.limitingAngleDerivProd, SmallParameterStandardMap.cocycleProdGen, Matrix.mul_one, hmul_inv]
  | succ r ih =>
      unfold SmallParameterStandardMap.limitingAngleDerivProd at ih ⊢
      simp only [SmallParameterStandardMap.cocycleProdGen]
      set y := (SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] x
      have hy1 : y.1 = x.1 := limitingMap_iter_fst D_plus D_minus x r
      have hstep := actionFrame_conj_limitingAngleDeriv D_plus D_minus y (hy1 ▸ hx)
      rw [hy1] at hstep
      calc SmallParameterStandardMap.actionFrame x.1 *
              (SmallParameterStandardMap.limitingAngleDeriv D_plus D_minus y *
                SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
                  (SmallParameterStandardMap.limitingAngleDeriv D_plus D_minus) x r) *
              (SmallParameterStandardMap.actionFrame x.1)⁻¹
          = (SmallParameterStandardMap.actionFrame x.1 * SmallParameterStandardMap.limitingAngleDeriv D_plus D_minus y *
              (SmallParameterStandardMap.actionFrame x.1)⁻¹) *
              (SmallParameterStandardMap.actionFrame x.1 *
                SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
                  (SmallParameterStandardMap.limitingAngleDeriv D_plus D_minus) x r *
                (SmallParameterStandardMap.actionFrame x.1)⁻¹) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (SmallParameterStandardMap.actionFrame x.1)⁻¹ (SmallParameterStandardMap.actionFrame x.1),
              hinv_mul, Matrix.one_mul]
        _ = limPhysStepMat D_plus D_minus y *
              SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
                (limPhysStepMat D_plus D_minus) x r := by rw [hstep, ih]

lemma eucOpNorm_limPhysStepMat_le (D_plus D_minus : ℝ) (x : SmallParameterStandardMap.LimitingState)
    (hx : x.1 ≠ 0) :
    SmallParameterStandardMap.eucOpNorm (limPhysStepMat D_plus D_minus x) ≤
      2 * (2 + 2 * Real.pi * max |D_plus| |D_minus|) * (1 + |x.1|⁻¹) := by
  rw [limPhysStepMat_eq_mul D_plus D_minus x hx]
  set s := x.1
  set c := 2 * Real.pi * (s / |s|) * SmallParameterStandardMap.sheetD D_plus D_minus x.2.1 * SmallParameterStandardMap.cosRad x.2.2.1
  have hU : SmallParameterStandardMap.eucOpNorm !![1, s⁻¹; 0, 1] ≤ 2 * (1 + |s|⁻¹) := by
    have hf := SmallParameterStandardMap.eucOpNorm_le_frob !![1, s⁻¹; 0, 1]
    have hsq : (1 : ℝ) ^ 2 + (s⁻¹) ^ 2 + 0 ^ 2 + 1 ^ 2 ≤ (2 * (1 + |s|⁻¹)) ^ 2 := by
      rw [show (s⁻¹) ^ 2 = (|s|⁻¹) ^ 2 by rw [inv_pow, inv_pow, sq_abs]]
      nlinarith [inv_nonneg.mpr (abs_nonneg s)]
    exact hf.trans ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  have hc_abs : |c| ≤ 2 * Real.pi * max |D_plus| |D_minus| := by
    dsimp [c]
    have hs1 : abs (s / |s|) = 1 := by rw [abs_div, abs_abs, div_self (abs_pos.mpr hx).ne']
    have hD : |SmallParameterStandardMap.sheetD D_plus D_minus x.2.1| ≤ max |D_plus| |D_minus| := by
      cases x.2.1 <;> simp [SmallParameterStandardMap.sheetD]
    have hcos : |SmallParameterStandardMap.cosRad x.2.2.1| ≤ 1 := by
      induction x.2.2.1 using QuotientAddGroup.induction_on with
      | H θ => rw [cosRad_coe]; exact Real.abs_cos_le_one θ
    calc |2 * Real.pi * (s / |s|) * SmallParameterStandardMap.sheetD D_plus D_minus x.2.1 * SmallParameterStandardMap.cosRad x.2.2.1|
        = (2 * Real.pi) * abs (s / |s|) * |SmallParameterStandardMap.sheetD D_plus D_minus x.2.1| * |SmallParameterStandardMap.cosRad x.2.2.1| := by
            simp only [abs_mul, abs_of_pos Real.two_pi_pos]
      _ ≤ (2 * Real.pi) * 1 * max |D_plus| |D_minus| * 1 := by
            rw [hs1, mul_one]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hD Real.two_pi_pos.le) hcos (abs_nonneg _) (by positivity)
      _ = 2 * Real.pi * max |D_plus| |D_minus| := by ring
  have hL : SmallParameterStandardMap.eucOpNorm !![1, 0; c, 1] ≤ 2 + 2 * Real.pi * max |D_plus| |D_minus| := by
    have hf := SmallParameterStandardMap.eucOpNorm_le_frob !![1, 0; c, 1]
    have hsq : (1 : ℝ) ^ 2 + 0 ^ 2 + c ^ 2 + 1 ^ 2 ≤ (2 + 2 * Real.pi * max |D_plus| |D_minus|) ^ 2 := by
      have hc2 : c ^ 2 ≤ (2 * Real.pi * max |D_plus| |D_minus|) ^ 2 := by
        rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg c) hc_abs 2
      nlinarith [Real.two_pi_pos, le_max_left |D_plus| |D_minus|, abs_nonneg D_plus]
    exact hf.trans ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  calc SmallParameterStandardMap.eucOpNorm (!![1, s⁻¹; 0, 1] * !![1, 0; c, 1])
      ≤ SmallParameterStandardMap.eucOpNorm !![1, s⁻¹; 0, 1] * SmallParameterStandardMap.eucOpNorm !![1, 0; c, 1] :=
        SmallParameterStandardMap.eucOpNorm_mul_le _ _
    _ ≤ (2 * (1 + |s|⁻¹)) * (2 + 2 * Real.pi * max |D_plus| |D_minus|) :=
        mul_le_mul hU hL (SmallParameterStandardMap.eucOpNorm_nonneg _) (by positivity)
    _ = 2 * (2 + 2 * Real.pi * max |D_plus| |D_minus|) * (1 + |s|⁻¹) := by ring

lemma continuousOn_limPhysStepMat (D_plus D_minus : ℝ) :
    ContinuousOn (limPhysStepMat D_plus D_minus) { x : SmallParameterStandardMap.LimitingState | x.1 ≠ 0 } := by
  have hcont_entry : ∀ r c : Fin 2,
      ContinuousOn (fun x : SmallParameterStandardMap.LimitingState => limPhysStepMat D_plus D_minus x r c)
        { x : SmallParameterStandardMap.LimitingState | x.1 ≠ 0 } := by
    intro r c
    have hD : Continuous (fun x : SmallParameterStandardMap.LimitingState => SmallParameterStandardMap.sheetD D_plus D_minus x.2.1) :=
      (continuous_of_discreteTopology (f := SmallParameterStandardMap.sheetD D_plus D_minus)).comp
        (continuous_fst.comp continuous_snd)
    have hcos : Continuous (fun x : SmallParameterStandardMap.LimitingState => SmallParameterStandardMap.cosRad x.2.2.1) :=
      continuous_cosRad.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have hne : ∀ x ∈ { x : SmallParameterStandardMap.LimitingState | x.1 ≠ 0 }, x.1 ≠ 0 := fun _ hx => hx
    have habs_ne : ∀ x ∈ { x : SmallParameterStandardMap.LimitingState | x.1 ≠ 0 }, |x.1| ≠ 0 :=
      fun _ hx => (abs_pos.mpr hx).ne'
    fin_cases r <;> fin_cases c
    · refine ContinuousOn.congr (f := fun x : SmallParameterStandardMap.LimitingState =>
          1 + 2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus x.2.1 / |x.1|) * SmallParameterStandardMap.cosRad x.2.2.1) ?_ ?_
      · exact continuousOn_const.add ((continuousOn_const.mul
          (hD.continuousOn.div (continuous_abs.comp continuous_fst).continuousOn habs_ne)).mul hcos.continuousOn)
      · intro x hx; simp [limPhysStepMat, hne x hx]
    · refine ContinuousOn.congr (f := fun x : SmallParameterStandardMap.LimitingState => x.1⁻¹) ?_ ?_
      · exact continuous_fst.continuousOn.inv₀ hne
      · intro x hx; simp [limPhysStepMat, hne x hx]
    · refine ContinuousOn.congr (f := fun x : SmallParameterStandardMap.LimitingState =>
          2 * Real.pi * (x.1 / |x.1|) * SmallParameterStandardMap.sheetD D_plus D_minus x.2.1 * SmallParameterStandardMap.cosRad x.2.2.1) ?_ ?_
      · exact ((continuousOn_const.mul (continuous_fst.continuousOn.div
          (continuous_abs.comp continuous_fst).continuousOn habs_ne)).mul hD.continuousOn).mul hcos.continuousOn
      · intro x hx; simp [limPhysStepMat, hne x hx]
    · refine ContinuousOn.congr (f := fun _ : SmallParameterStandardMap.LimitingState => (1 : ℝ)) continuousOn_const ?_
      intro x hx; simp [limPhysStepMat, hne x hx]
  exact continuousOn_pi.mpr fun r => continuousOn_pi.mpr fun c => hcont_entry r c

lemma continuousOn_limPhysCocycle (D_plus D_minus : ℝ) (r : ℕ) :
    ContinuousOn (fun x : SmallParameterStandardMap.LimitingState =>
      SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
        (limPhysStepMat D_plus D_minus) x r)
      { x : SmallParameterStandardMap.LimitingState | x.1 ≠ 0 } := by
  induction r with
  | zero => simpa [SmallParameterStandardMap.cocycleProdGen] using continuousOn_const
  | succ r ih =>
      simp only [SmallParameterStandardMap.cocycleProdGen]
      have hiter := continuousOn_limitingMap_iter D_plus D_minus r
      have hmaps : MapsTo ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r])
          { x : SmallParameterStandardMap.LimitingState | x.1 ≠ 0 } { x : SmallParameterStandardMap.LimitingState | x.1 ≠ 0 } := by
        intro x hx; change ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] x).1 ≠ 0
        rw [limitingMap_iter_fst]; exact hx
      exact ((continuousOn_limPhysStepMat D_plus D_minus).comp hiter hmaps).mul ih

lemma abs_log_eucOpNorm_sub_le {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det = 1) (hB : B.det = 1) {η : ℝ} (hη : 0 ≤ η)
    (hsub : ∀ r c : Fin 2, |(A - B) r c| ≤ η) :
    |Real.log (SmallParameterStandardMap.eucOpNorm A) - Real.log (SmallParameterStandardMap.eucOpNorm B)| ≤ 2 * η := by
  have hA1 : 1 ≤ SmallParameterStandardMap.eucOpNorm A := SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one hA
  have hB1 : 1 ≤ SmallParameterStandardMap.eucOpNorm B := SmallParameterStandardMap.eucOpNorm_ge_one_of_det_eq_one hB
  have hnorm_sub : |SmallParameterStandardMap.eucOpNorm A - SmallParameterStandardMap.eucOpNorm B| ≤ 2 * η := by
    have htri : |SmallParameterStandardMap.eucOpNorm A - SmallParameterStandardMap.eucOpNorm B| ≤ SmallParameterStandardMap.eucOpNorm (A - B) := by
      unfold SmallParameterStandardMap.eucOpNorm
      have hmap : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A - B)) =
          LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) -
          LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B) := by
        ext v i; simp [Matrix.toEuclideanLin]
      rw [hmap]; exact abs_norm_sub_norm_le _ _
    have hf := SmallParameterStandardMap.eucOpNorm_le_frob (A - B)
    have hsq : (A - B) 0 0 ^ 2 + (A - B) 0 1 ^ 2 + (A - B) 1 0 ^ 2 + (A - B) 1 1 ^ 2 ≤ (2 * η) ^ 2 := by
      have h00 : (A - B) 0 0 ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsub 0 0) 2
      have h01 : (A - B) 0 1 ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsub 0 1) 2
      have h10 : (A - B) 1 0 ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsub 1 0) 2
      have h11 : (A - B) 1 1 ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsub 1 1) 2
      nlinarith
    exact htri.trans (hf.trans ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))))
  have hlog_lip : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → |Real.log a - Real.log b| ≤ |a - b| := by
    intro a b ha hb
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) hab)), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      rw [← Real.log_div (by linarith) (by linarith)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < b) (by linarith : 0 < a))
      have h2 : b / a - 1 ≤ b - a := by
        rw [div_sub_one (by linarith : a ≠ 0)]
        exact div_le_self (by linarith) ha
      exact h1.trans h2
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hba)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      rw [← Real.log_div (by linarith) (by linarith)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < a) (by linarith : 0 < b))
      have h2 : a / b - 1 ≤ a - b := by
        rw [div_sub_one (by linarith : b ≠ 0)]
        exact div_le_self (by linarith) hb
      exact h1.trans h2
  exact (hlog_lip _ _ hA1 hB1).trans hnorm_sub

lemma limPhysStepMat_stateClose_entry_le (D_plus D_minus : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hηδ : η ≤ δ / 2) {x y : SmallParameterStandardMap.LimitingState}
    (hx_ge : δ ≤ |x.1|) (hcl : stateClose η x y) :
    ∀ r c : Fin 2,
      |(limPhysStepMat D_plus D_minus x - limPhysStepMat D_plus D_minus y) r c| ≤
        (4 / δ ^ 2 + 2 * Real.pi * max |D_plus| |D_minus| * (1 + 2 / δ + 4 / δ ^ 2)) * η := by
  have hx0 : x.1 ≠ 0 := fun h => by rw [h, abs_zero] at hx_ge; linarith
  have hy_ge : δ / 2 ≤ |y.1| := by
    have h1 := abs_sub_abs_le_abs_sub x.1 y.1; linarith [hcl.1]
  have hy0 : y.1 ≠ 0 := fun h => by rw [h, abs_zero] at hy_ge; linarith
  have hsgn_eq : x.1 / |x.1| = y.1 / |y.1| := by
    rcases lt_or_gt_of_ne hx0 with hxn | hxp
    · have hyn : y.1 < 0 := by rw [abs_of_neg hxn] at hx_ge; linarith [(abs_lt.mp hcl.1).1]
      rw [abs_of_neg hxn, abs_of_neg hyn, div_neg_self hxn.ne, div_neg_self hyn.ne]
    · have hyp : 0 < y.1 := by rw [abs_of_pos hxp] at hx_ge; linarith [(abs_lt.mp hcl.1).2]
      rw [abs_of_pos hxp, abs_of_pos hyp, div_self hxp.ne', div_self hyp.ne']
  have hD : |SmallParameterStandardMap.sheetD D_plus D_minus x.2.1| ≤ max |D_plus| |D_minus| := by
    cases x.2.1 <;> simp [SmallParameterStandardMap.sheetD]
  have hcos_x : |SmallParameterStandardMap.cosRad x.2.2.1| ≤ 1 := by
    induction x.2.2.1 using QuotientAddGroup.induction_on with
    | H θ => rw [cosRad_coe]; exact Real.abs_cos_le_one θ
  have hcos_sub : |SmallParameterStandardMap.cosRad x.2.2.1 - SmallParameterStandardMap.cosRad y.2.2.1| ≤ η :=
    (abs_cosRad_sub_le_dist x.2.2.1 y.2.2.1).trans hcl.2.2.1.le
  have hinv_sub : |x.1⁻¹ - y.1⁻¹| ≤ (4 / δ ^ 2) * η := by
    rw [inv_sub_inv hx0 hy0, abs_div, abs_mul, abs_sub_comm]
    have hden : δ ^ 2 / 2 ≤ |x.1| * |y.1| := by nlinarith
    calc |x.1 - y.1| / (|x.1| * |y.1|)
        ≤ η / (δ ^ 2 / 2) := div_le_div₀ hη.le hcl.1.le (by positivity) hden
      _ = (2 / δ ^ 2) * η := by ring
      _ ≤ (4 / δ ^ 2) * η := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg δ)) hη.le
  have habs_inv_sub : abs (|x.1|⁻¹ - |y.1|⁻¹) ≤ (4 / δ ^ 2) * η := by
    rw [inv_sub_inv (abs_pos.mpr hx0).ne' (abs_pos.mpr hy0).ne', abs_div, abs_mul,
      abs_abs, abs_abs, abs_sub_comm]
    have hnum : abs (|x.1| - |y.1|) ≤ η := (abs_abs_sub_abs_le_abs_sub x.1 y.1).trans hcl.1.le
    have hden : δ ^ 2 / 2 ≤ |x.1| * |y.1| := by nlinarith
    calc abs (|x.1| - |y.1|) / (|x.1| * |y.1|)
        ≤ η / (δ ^ 2 / 2) := div_le_div₀ hη.le hnum (by positivity) hden
      _ = (2 / δ ^ 2) * η := by ring
      _ ≤ (4 / δ ^ 2) * η := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg δ)) hη.le
  set M := max |D_plus| |D_minus|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg D_plus) (le_max_left _ _)
  set D := SmallParameterStandardMap.sheetD D_plus D_minus y.2.1
  have hD' : |D| ≤ M := by dsimp [D]; rw [← hcl.2.1]; exact hD
  intro r c
  simp only [Matrix.sub_apply, limPhysStepMat, hx0, hy0, ↓reduceIte, hcl.2.1]
  fin_cases r <;> fin_cases c
  · change |(1 + 2 * Real.pi * (D / |x.1|) * SmallParameterStandardMap.cosRad x.2.2.1) -
        (1 + 2 * Real.pi * (D / |y.1|) * SmallParameterStandardMap.cosRad y.2.2.1)| ≤ _
    rw [add_sub_add_left_eq_sub]
    have hsplit : 2 * Real.pi * (D / |x.1|) * SmallParameterStandardMap.cosRad x.2.2.1 -
        2 * Real.pi * (D / |y.1|) * SmallParameterStandardMap.cosRad y.2.2.1 =
        2 * Real.pi * D * ((|x.1|⁻¹ - |y.1|⁻¹) * SmallParameterStandardMap.cosRad x.2.2.1 +
          |y.1|⁻¹ * (SmallParameterStandardMap.cosRad x.2.2.1 - SmallParameterStandardMap.cosRad y.2.2.1)) := by
      simp only [div_eq_mul_inv]; ring
    rw [hsplit, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
    have hinner : |(|x.1|⁻¹ - |y.1|⁻¹) * SmallParameterStandardMap.cosRad x.2.2.1 +
        |y.1|⁻¹ * (SmallParameterStandardMap.cosRad x.2.2.1 - SmallParameterStandardMap.cosRad y.2.2.1)| ≤
        (4 / δ ^ 2 + 2 / δ) * η := by
      have ht1 : |(|x.1|⁻¹ - |y.1|⁻¹) * SmallParameterStandardMap.cosRad x.2.2.1| ≤ (4 / δ ^ 2) * η := by
        rw [abs_mul]
        calc abs (|x.1|⁻¹ - |y.1|⁻¹) * |SmallParameterStandardMap.cosRad x.2.2.1|
            ≤ ((4 / δ ^ 2) * η) * 1 := mul_le_mul habs_inv_sub hcos_x (abs_nonneg _) (by positivity)
          _ = (4 / δ ^ 2) * η := mul_one _
      have ht2 : abs (|y.1|⁻¹ * (SmallParameterStandardMap.cosRad x.2.2.1 - SmallParameterStandardMap.cosRad y.2.2.1)) ≤ (2 / δ) * η := by
        rw [abs_mul, abs_inv, abs_abs]
        have hyinv : |y.1|⁻¹ ≤ 2 / δ := by
          rw [show (2 / δ : ℝ) = (δ / 2)⁻¹ by field_simp [hδ.ne']]
          exact inv_anti₀ (by positivity) hy_ge
        exact mul_le_mul hyinv hcos_sub (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (by linarith)
    have hprod : 2 * Real.pi * |D| * |(|x.1|⁻¹ - |y.1|⁻¹) * SmallParameterStandardMap.cosRad x.2.2.1 +
        |y.1|⁻¹ * (SmallParameterStandardMap.cosRad x.2.2.1 - SmallParameterStandardMap.cosRad y.2.2.1)| ≤
        2 * Real.pi * M * ((4 / δ ^ 2 + 2 / δ) * η) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD' Real.two_pi_pos.le) hinner (abs_nonneg _) (by positivity)
    have hcoeff : 2 * Real.pi * M * (4 / δ ^ 2 + 2 / δ) ≤
        4 / δ ^ 2 + 2 * Real.pi * M * (1 + 2 / δ + 4 / δ ^ 2) := by
      have h1 : 0 ≤ 4 / δ ^ 2 := by positivity
      have h2 : 0 ≤ 2 * Real.pi * M := by positivity
      nlinarith
    exact hprod.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff hη.le)
  · change |x.1⁻¹ - y.1⁻¹| ≤ _
    exact hinv_sub.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hη.le)
  · change |2 * Real.pi * (x.1 / |x.1|) * D * SmallParameterStandardMap.cosRad x.2.2.1 -
        2 * Real.pi * (y.1 / |y.1|) * D * SmallParameterStandardMap.cosRad y.2.2.1| ≤ _
    rw [hsgn_eq]
    have hfac : 2 * Real.pi * (y.1 / |y.1|) * D * SmallParameterStandardMap.cosRad x.2.2.1 -
        2 * Real.pi * (y.1 / |y.1|) * D * SmallParameterStandardMap.cosRad y.2.2.1 =
        2 * Real.pi * (y.1 / |y.1|) * D * (SmallParameterStandardMap.cosRad x.2.2.1 - SmallParameterStandardMap.cosRad y.2.2.1) := by ring
    rw [hfac, abs_mul, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos,
      abs_div, abs_abs, div_self (abs_pos.mpr hy0).ne', mul_one]
    have h1 : 2 * Real.pi * |D| * |SmallParameterStandardMap.cosRad x.2.2.1 - SmallParameterStandardMap.cosRad y.2.2.1| ≤
        2 * Real.pi * M * η :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD' Real.two_pi_pos.le) hcos_sub (abs_nonneg _) (by positivity)
    have hcoeff : 2 * Real.pi * M ≤ 4 / δ ^ 2 + 2 * Real.pi * M * (1 + 2 / δ + 4 / δ ^ 2) := by
      have h1' : 0 ≤ 4 / δ ^ 2 := by positivity
      have h2' : 0 ≤ 2 / δ := by positivity
      have h3' : 0 ≤ 2 * Real.pi * M := by positivity
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff hη.le)
  · change |(1 : ℝ) - 1| ≤ _
    rw [sub_self, abs_zero]; positivity

/-! ## 2. Uniform pre-limit Jacobian and `m`-step cocycle convergence on `δ ≤ |s| ≤ C + 1` -/

lemma jacMat_kickModel (α : ℝ) (p : ℂ × ℂ) :
    jacMat (fun q : ℂ × ℂ => (q.1, q.2 + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1))) p =
      !![1, 0; 2 * (Real.pi : ℂ) * (α : ℂ) * Complex.cos (2 * (Real.pi : ℂ) * p.1), 1] := by
  set c : ℂ := 2 * (Real.pi : ℂ) * (α : ℂ) * Complex.cos (2 * (Real.pi : ℂ) * p.1)
  have hsin : HasDerivAt (fun z : ℂ => (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * z)) c p.1 := by
    have h1 : HasDerivAt (fun z : ℂ => 2 * (Real.pi : ℂ) * z) (2 * (Real.pi : ℂ)) p.1 := by
      simpa using (hasDerivAt_id p.1).const_mul (2 * (Real.pi : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => Complex.sin (2 * (Real.pi : ℂ) * z))
        (Complex.cos (2 * (Real.pi : ℂ) * p.1) * (2 * (Real.pi : ℂ))) p.1 :=
      (Complex.hasDerivAt_sin (2 * (Real.pi : ℂ) * p.1)).comp p.1 h1
    have h3 := h2.const_mul (α : ℂ)
    convert h3 using 1; dsimp [c]; ring
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have h2 := (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p)).add
    (hsin.hasFDerivAt.comp p hasFDerivAt_fst)
  exact jacMat_eq_of_hasFDerivAt (h1.prodMk h2) (by simp [c]) (by simp)

lemma jacMat_delayMap {pack : SaddleChartsPack} {ρ₂_s : ℝ} {loc : FlightMapLocalData pack ρ₂_s}
    {K b_k : ℝ} {i : Bool} {p : ℂ × ℂ}
    (hd : DifferentiableAt ℂ (delayHolo pack ρ₂_s loc K b_k i) p.2) :
    jacMat (delayMap pack ρ₂_s loc K b_k i) p =
      !![1, deriv (delayHolo pack ρ₂_s loc K b_k i) p.2; 0, 1] := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p)).add
    (hd.hasDerivAt.hasFDerivAt.comp p hasFDerivAt_snd)
  exact jacMat_eq_of_hasFDerivAt (h1.prodMk hasFDerivAt_snd) (by simp) (by simp)

lemma jacMat_add_eq {F G : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ}
    (hF : DifferentiableAt ℂ F p) (hG : DifferentiableAt ℂ G p) :
    jacMat (fun q => F q + G q) p = jacMat F p + jacMat G p := by
  unfold jacMat; dsimp only
  rw [fderiv_fun_add hF hG]
  ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma mat_mul_re_sub_lt {A B : Matrix (Fin 2) (Fin 2) ℂ}
    {D_ref K_ref : Matrix (Fin 2) (Fin 2) ℝ} {M_ref η ε : ℝ}
    (hMref : 1 ≤ M_ref) (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hηε : 8 * M_ref * η ≤ ε)
    (hD_cl : ∀ r c : Fin 2, ‖A r c - (D_ref r c : ℂ)‖ < η)
    (hK_cl : ∀ r c : Fin 2, ‖B r c - (K_ref r c : ℂ)‖ < η)
    (hD_bd : ∀ r c : Fin 2, |D_ref r c| ≤ M_ref)
    (hK_bd : ∀ r c : Fin 2, |K_ref r c| ≤ M_ref) (r c : Fin 2) :
    |((A * B) r c).re - (D_ref * K_ref) r c| < ε := by
  have hre_cast : (D_ref * K_ref) r c =
      (((D_ref.map Complex.ofReal * K_ref.map Complex.ofReal) r c)).re := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hre_cast, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans_lt ?_
  set A₀ := D_ref.map Complex.ofReal
  set B₀ := K_ref.map Complex.ofReal
  have hterm : ∀ j : Fin 2, ‖A r j * B j c - A₀ r j * B₀ j c‖ < ε / 2 := fun j => by
    have hid : A r j * B j c - A₀ r j * B₀ j c =
        (A r j - A₀ r j) * (B j c - B₀ j c) + (A r j - A₀ r j) * B₀ j c + A₀ r j * (B j c - B₀ j c) := by ring
    rw [hid]
    have hA_j : ‖A r j - A₀ r j‖ < η := hD_cl r j
    have hB_j : ‖B j c - B₀ j c‖ < η := hK_cl j c
    have hA0_j : ‖A₀ r j‖ ≤ M_ref := by simpa [A₀, Complex.norm_real, Real.norm_eq_abs] using hD_bd r j
    have hB0_j : ‖B₀ j c‖ ≤ M_ref := by simpa [B₀, Complex.norm_real, Real.norm_eq_abs] using hK_bd j c
    have h1 : ‖(A r j - A₀ r j) * (B j c - B₀ j c)‖ ≤ η * η := by
      rw [norm_mul]; exact mul_le_mul hA_j.le hB_j.le (norm_nonneg _) hη.le
    have h2 : ‖(A r j - A₀ r j) * B₀ j c‖ ≤ η * M_ref := by
      rw [norm_mul]; exact mul_le_mul hA_j.le hB0_j (norm_nonneg _) hη.le
    have h3 : ‖A₀ r j * (B j c - B₀ j c)‖ ≤ M_ref * η := by
      rw [norm_mul]; exact mul_le_mul hA0_j hB_j.le (norm_nonneg _) (by linarith)
    have htri := (norm_add_le
      ((A r j - A₀ r j) * (B j c - B₀ j c) + (A r j - A₀ r j) * B₀ j c)
      (A₀ r j * (B j c - B₀ j c))).trans (add_le_add (norm_add_le _ _) le_rfl)
    nlinarith only [hMref, hη, hη1, hηε, h1, h2, h3, htri]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [show A r 0 * B 0 c + A r 1 * B 1 c - (A₀ r 0 * B₀ 0 c + A₀ r 1 * B₀ 1 c) =
      (A r 0 * B 0 c - A₀ r 0 * B₀ 0 c) + (A r 1 * B 1 c - A₀ r 1 * B₀ 1 c) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith only [hterm 0, hterm 1])

/-- Uniform entrywise convergence of `(pre.sec (ks n)).returnDeriv z` to
`limPhysStepMat D_plus D_minus (pre.fastLift (ks n) z)` on `{ z ∈ goodCarrier | δ ≤ |s| ≤ B_s }`. -/
lemma returnDeriv_close_ev {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C)
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_zero : Tendsto ks atTop (𝓝 0))
    {D_plus D_minus : ℝ}
    (hDp : Tendsto (fun n => SmallParameterStandardMap.normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => SmallParameterStandardMap.normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {δ B_s ε : ℝ} (hδ : 0 < δ) (hBs : δ ≤ B_s) (hBsC : B_s < (3 / 2 : ℝ) * C) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∀ z ∈ pre.goodCarrier (ks n),
        δ ≤ |(pre.sec (ks n)).action (h_mult (ks n)) z| →
        |(pre.sec (ks n)).action (h_mult (ks n)) z| ≤ B_s →
        ∀ r c : Fin 2,
          |((pre.sec (ks n)).returnDeriv z -
              limPhysStepMat D_plus D_minus (pre.fastLift (ks n) z)) r c| < ε := by
  have hks_gt : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_zero (Eventually.of_forall hks_pos)
  have hKt : Tendsto (fun n => SmallParameterStandardMap.K (ks n)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      have h0 : SmallParameterStandardMap.K 0 = 0 := by unfold SmallParameterStandardMap.K; ring
      simpa [h0, Function.comp_def] using (hc.tendsto 0).comp hks_zero
    · exact Eventually.of_forall fun n => by
        change 0 < 2 * Real.pi * ks n; have := hks_pos n; positivity
  have hh_lim : Tendsto (fun n => Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n))) atTop (𝓝 0) :=
    Splitting.R01.tendsto_hSaddle_zero.comp hKt
  set D_bd : ℝ := max |D_plus| |D_minus| + 1
  have hDbd_pos : 0 < D_bd := by dsimp [D_bd]; positivity
  set M_ref : ℝ := 2 + δ⁻¹ + 2 * Real.pi * D_bd
  have hMref_pos : 0 < M_ref := by dsimp [M_ref]; positivity
  set η : ℝ := min (1 / 4) (ε / (8 * M_ref))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨M_del, hMdel0, hdel_ev⟩ :=
    delayHolo_exp_asymp_and_deriv hρ_pos hρ_lt loc hsplit (B_s := 2 * (B_s + 1)) (by linarith)
  have hkick_ev :=
    kickMap_holo_asymp hρ_pos hρ_lt loc hsplit hβ_lt hb_lower (L := 1) (B_s := B_s + 1)
      (by norm_num) (by linarith) (η / 4) (by positivity)
  obtain ⟨_, _, _, _, _, hgerms_ev⟩ := pre.analytic_germs
  have hslope_close : ∀ᶠ n in atTop,
      2 * Real.pi * |SmallParameterStandardMap.normSlope d_plus b (ks n) - D_plus| < η / 2 ∧
      2 * Real.pi * |SmallParameterStandardMap.normSlope d_minus b (ks n) - D_minus| < η / 2 ∧
      max |SmallParameterStandardMap.normSlope d_plus b (ks n)| |SmallParameterStandardMap.normSlope d_minus b (ks n)| ≤ D_bd := by
    have h1 := (Metric.tendsto_atTop.mp hDp) (min (η / (4 * Real.pi)) 1) (by positivity)
    have h2 := (Metric.tendsto_atTop.mp hDm) (min (η / (4 * Real.pi)) 1) (by positivity)
    obtain ⟨N1, hN1⟩ := h1; obtain ⟨N2, hN2⟩ := h2
    refine eventually_atTop.mpr ⟨max N1 N2, fun n hn => ?_⟩
    have hp : |SmallParameterStandardMap.normSlope d_plus b (ks n) - D_plus| < min (η / (4 * Real.pi)) 1 := by
      simpa [Real.dist_eq] using hN1 n (le_trans (le_max_left _ _) hn)
    have hm : |SmallParameterStandardMap.normSlope d_minus b (ks n) - D_minus| < min (η / (4 * Real.pi)) 1 := by
      simpa [Real.dist_eq] using hN2 n (le_trans (le_max_right _ _) hn)
    have hp1 : |SmallParameterStandardMap.normSlope d_plus b (ks n) - D_plus| < η / (4 * Real.pi) :=
      hp.trans_le (min_le_left _ _)
    have hm1 : |SmallParameterStandardMap.normSlope d_minus b (ks n) - D_minus| < η / (4 * Real.pi) :=
      hm.trans_le (min_le_left _ _)
    have hp2 : |SmallParameterStandardMap.normSlope d_plus b (ks n)| ≤ D_bd := by
      have := abs_sub_abs_le_abs_sub (SmallParameterStandardMap.normSlope d_plus b (ks n)) D_plus
      have := hp.trans_le (min_le_right _ _)
      dsimp [D_bd]; linarith [le_max_left |D_plus| |D_minus|]
    have hm2 : |SmallParameterStandardMap.normSlope d_minus b (ks n)| ≤ D_bd := by
      have := abs_sub_abs_le_abs_sub (SmallParameterStandardMap.normSlope d_minus b (ks n)) D_minus
      have := hm.trans_le (min_le_right _ _)
      dsimp [D_bd]; linarith [le_max_right |D_plus| |D_minus|]
    refine ⟨?_, ?_, max_le hp2 hm2⟩
    · calc 2 * Real.pi * |SmallParameterStandardMap.normSlope d_plus b (ks n) - D_plus|
          < 2 * Real.pi * (η / (4 * Real.pi)) := mul_lt_mul_of_pos_left hp1 Real.two_pi_pos
        _ = η / 2 := by field_simp [Real.pi_pos.ne']; ring
    · calc 2 * Real.pi * |SmallParameterStandardMap.normSlope d_minus b (ks n) - D_minus|
          < 2 * Real.pi * (η / (4 * Real.pi)) := mul_lt_mul_of_pos_left hm1 Real.two_pi_pos
        _ = η / 2 := by field_simp [Real.pi_pos.ne']; ring
  have hh_sm : ∀ᶠ n in atTop,
      0 < Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n)) ∧
      Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n)) * (D_bd + 1) < min (δ / 2) 1 ∧
      Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n)) * (D_bd + 1) / (δ ^ 2 / 2) < η / 2 ∧
      (8 * M_del / δ) * Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n)) < η / 2 := by
    have hpos := hks_gt.eventually hsplit.pos_h
    have hsm1 := hh_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < min (δ / 2) 1 / (D_bd + 1) by positivity))
    have hsm2 := hh_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < (η / 2) * (δ ^ 2 / 2) / (D_bd + 1) by positivity))
    have hsm3 := hh_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < (η / 2) / (8 * M_del / δ + 1) by positivity))
    filter_upwards [hpos, hks_gt.eventually hdel_ev, hsm1, hsm2, hsm3] with n hhp hdel_n h1 h2 h3
    have hh_eq : h_mult (ks n) = Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n)) := hdel_n.2.2.1
    have hhp' : 0 < Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n)) := hh_eq ▸ hhp
    refine ⟨hhp', ?_, ?_, ?_⟩
    · exact (lt_div_iff₀ (by positivity : 0 < D_bd + 1)).mp h1
    · rw [div_lt_iff₀ (by positivity : 0 < δ ^ 2 / 2)]
      exact (lt_div_iff₀ (by positivity : 0 < D_bd + 1)).mp h2
    · have h3' : (8 * M_del / δ + 1) * Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n)) < η / 2 := by
        rw [mul_comm]; exact (lt_div_iff₀ (by positivity : 0 < 8 * M_del / δ + 1)).mp h3
      nlinarith
  filter_upwards [hks_gt.eventually pre.good_return_step, hks_gt.eventually hkick_ev,
    hks_gt.eventually hdel_ev, hks_gt.eventually hgerms_ev, hslope_close, hh_sm] with
      n hstep_n hkick_n hdel_n hgm_n hsl_n hh_n
  intro z hz hs_ge hs_le
  set k := ks n
  set K := SmallParameterStandardMap.K k
  set h := Splitting.R01.hSaddle K
  have hh_eq : h_mult k = h := hdel_n.2.2.1
  have hh_pos : 0 < h := hh_n.1
  set x₀ : ℝ := pre.phaseLift k z
  set w₀ : ℝ := (pre.sec k).energy z
  set sh₀ : Bool := (pre.sec k).sheet z
  set s₀ : ℝ := (pre.sec k).action (h_mult k) z
  have hs₀_eq : s₀ = h * w₀ := by dsimp [s₀, SmallParameterStandardMap.ReturnSection.action]; rw [hh_eq]
  have hs₀_ne : s₀ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hs_ge; linarith
  set p₀ : ℂ × ℂ := ((x₀ : ℂ), (w₀ : ℂ))
  set W := kickMap pack ρ₂_s loc K (sheetSign sh₀) (b k)
  set α_k : ℝ := SmallParameterStandardMap.normSlope (if sh₀ then d_plus else d_minus) b k
  set M_kick : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, q.2 + (α_k : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1))
  -- 1. Cauchy derivative bound on `W - M_kick` on `closedBall p₀ (1 / 2)`
  have hkick_ball : ∀ q ∈ closedBall p₀ (1 / 2),
      DifferentiableAt ℂ W q ∧ ‖W q - M_kick q‖ ≤ η / 4 := by
    intro q hq
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Complex.dist_eq, Complex.dist_eq] at hq
    have him : |q.1.im| ≤ 1 := by
      have h1 : |q.1.im| ≤ ‖q.1 - (x₀ : ℂ)‖ := by
        simpa [Complex.sub_im, Complex.ofReal_im] using Complex.abs_im_le_norm (q.1 - (x₀ : ℂ))
      linarith [hq.1]
    have hhw : ‖(h : ℂ) * q.2‖ ≤ B_s + 1 := by
      have hsplit_q : (h : ℂ) * q.2 = (h : ℂ) * (w₀ : ℂ) + (h : ℂ) * (q.2 - (w₀ : ℂ)) := by ring
      rw [hsplit_q]
      have h1 : ‖(h : ℂ) * (w₀ : ℂ)‖ = |s₀| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, ← abs_mul, hs₀_eq]
      have h2 : ‖(h : ℂ) * (q.2 - (w₀ : ℂ))‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos]
        have hh14 : h ≤ 1 / 4 := hkick_n.2.2.2.1
        nlinarith [hq.2]
      exact (norm_add_le _ _).trans (by linarith)
    have hk_q := (hkick_n.2.2.2.2.2.2 sh₀).2 q him hhw
    refine ⟨hk_q.2.1, ?_⟩
    rw [Prod.norm_def, max_le_iff]
    exact ⟨hk_q.2.2.2.1.le, hk_q.2.2.2.2.le⟩
  have hM_diff : ∀ q : ℂ × ℂ, DifferentiableAt ℂ M_kick q := fun q =>
    differentiableAt_fst.prodMk (differentiableAt_snd.add
      ((differentiableAt_const _).mul (Complex.differentiable_sin.differentiableAt.comp q
        ((differentiableAt_const _).mul differentiableAt_fst))))
  have hE_jac : ∀ r c : Fin 2, ‖jacMat (fun q => W q - M_kick q) p₀ r c‖ ≤ η / 2 := by
    have hcb := jacMat_cauchy_bound_ball (F := fun q => W q - M_kick q) (p := p₀)
      (r := 1 / 2) (M := η / 4) (by norm_num)
      (fun q hq => (hkick_ball q hq).1.sub (hM_diff q))
      (fun q hq => (hkick_ball q hq).2)
    intro r c; exact (hcb r c).trans_eq (by ring)
  have hW_jac_eq : jacMat W p₀ = jacMat (fun q => W q - M_kick q) p₀ + jacMat M_kick p₀ := by
    have hfn : W = fun q => (W q - M_kick q) + M_kick q := by funext q; simp
    conv_lhs => rw [hfn]
    exact jacMat_add_eq ((hkick_ball p₀ (mem_closedBall_self (by norm_num))).1.sub (hM_diff p₀)) (hM_diff p₀)
  -- Real reference matrix for `W` at `p₀`
  have hcos_id : Real.cos (2 * Real.pi * x₀) =
      (s₀ / |s₀|) * SmallParameterStandardMap.cosRad (pre.fastLift k z).2.2.1 := by
    change Real.cos (2 * Real.pi * x₀) =
      (s₀ / |s₀|) * SmallParameterStandardMap.cosRad ((2 * Real.pi * (x₀ + if s₀ < 0 then (1 / 2 : ℝ) else 0) : ℝ) : SmallParameterStandardMap.RadianCircle)
    rw [cosRad_coe]
    rcases lt_or_gt_of_ne hs₀_ne with hneg | hpos
    · simp only [hneg, ↓reduceIte, abs_of_neg hneg, div_neg_self hneg.ne]
      rw [show 2 * Real.pi * (x₀ + 1 / 2) = 2 * Real.pi * x₀ + Real.pi by ring, Real.cos_add_pi]; ring
    · simp only [not_lt.mpr hpos.le, ↓reduceIte, abs_of_pos hpos, div_self hpos.ne', add_zero, one_mul]
  set c_ref : ℝ := 2 * Real.pi * (s₀ / |s₀|) * SmallParameterStandardMap.sheetD D_plus D_minus sh₀ *
    SmallParameterStandardMap.cosRad (pre.fastLift k z).2.2.1
  have hc_ref_eq : c_ref = 2 * Real.pi * SmallParameterStandardMap.sheetD D_plus D_minus sh₀ * Real.cos (2 * Real.pi * x₀) := by
    dsimp [c_ref]; rw [hcos_id]; ring
  set K_ref : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; c_ref, 1]
  have hW_close : ∀ r c : Fin 2, ‖jacMat W p₀ r c - (K_ref r c : ℂ)‖ < η := by
    intro r c
    rw [hW_jac_eq, Matrix.add_apply, jacMat_kickModel]
    have he := hE_jac r c
    have hrem : ‖(!![(1 : ℂ), 0; 2 * (Real.pi : ℂ) * (α_k : ℂ) * Complex.cos (2 * (Real.pi : ℂ) * (x₀ : ℂ)), 1] r c) -
        (K_ref r c : ℂ)‖ < η / 2 := by
      fin_cases r <;> fin_cases c
      · simp [K_ref, hη_pos]
      · simp [K_ref, hη_pos]
      · change ‖(2 : ℂ) * (Real.pi : ℂ) * (α_k : ℂ) * Complex.cos (2 * (Real.pi : ℂ) * (x₀ : ℂ)) - (c_ref : ℂ)‖ < η / 2
        have hcos_c : Complex.cos (2 * (Real.pi : ℂ) * (x₀ : ℂ)) = ((Real.cos (2 * Real.pi * x₀) : ℝ) : ℂ) := by
          rw [show (2 : ℂ) * (Real.pi : ℂ) * (x₀ : ℂ) = ((2 * Real.pi * x₀ : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_cos]
        rw [hcos_c]
        have hreal_diff :
            (2 : ℂ) * (Real.pi : ℂ) * (α_k : ℂ) * ((Real.cos (2 * Real.pi * x₀) : ℝ) : ℂ) - (c_ref : ℂ) =
              (((2 * Real.pi * (α_k - SmallParameterStandardMap.sheetD D_plus D_minus sh₀) * Real.cos (2 * Real.pi * x₀)) : ℝ) : ℂ) := by
          rw [hc_ref_eq]; push_cast; ring
        rw [hreal_diff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
        have hα_lt : 2 * Real.pi * |α_k - SmallParameterStandardMap.sheetD D_plus D_minus sh₀| < η / 2 := by
          cases hsh : sh₀ <;> simp only [α_k, hsh, SmallParameterStandardMap.sheetD, ↓reduceIte, Bool.false_eq_true]
          · exact hsl_n.2.1
          · exact hsl_n.1
        calc 2 * Real.pi * |α_k - SmallParameterStandardMap.sheetD D_plus D_minus sh₀| * |Real.cos (2 * Real.pi * x₀)|
            ≤ 2 * Real.pi * |α_k - SmallParameterStandardMap.sheetD D_plus D_minus sh₀| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
          _ = 2 * Real.pi * |α_k - SmallParameterStandardMap.sheetD D_plus D_minus sh₀| := mul_one _
          _ < η / 2 := hα_lt
      · simp [K_ref, hη_pos]
    have htri := norm_add_le (jacMat (fun q => W q - M_kick q) p₀ r c)
      ((!![(1 : ℂ), 0; 2 * (Real.pi : ℂ) * (α_k : ℂ) * Complex.cos (2 * (Real.pi : ℂ) * (x₀ : ℂ)), 1] r c) -
        (K_ref r c : ℂ))
    rw [show jacMat (fun q => W q - M_kick q) p₀ r c +
        !![(1 : ℂ), 0; 2 * (Real.pi : ℂ) * (α_k : ℂ) * Complex.cos (2 * (Real.pi : ℂ) * (x₀ : ℂ)), 1] r c -
        (K_ref r c : ℂ) = jacMat (fun q => W q - M_kick q) p₀ r c +
        (!![(1 : ℂ), 0; 2 * (Real.pi : ℂ) * (α_k : ℂ) * Complex.cos (2 * (Real.pi : ℂ) * (x₀ : ℂ)), 1] r c -
          (K_ref r c : ℂ)) by ring]
    exact htri.trans_lt (by linarith)
  -- 2. Derivative of `delayMap` at `W p₀`
  have hw0_lt : |h_mult k * w₀| < (3 / 2 : ℝ) * C := by
    rw [hh_eq, ← hs₀_eq]; exact hs_le.trans_lt hBsC
  have hW_im : (W p₀).2.im = 0 := by
    have h2 := (hgm_n.2.2.1 sh₀ x₀ w₀ hw0_lt).1
    rw [pre.sectionLiftStep_eq] at h2
    simpa [sectionLiftStep, delayMap, W, p₀] using h2
  set w₁ : ℝ := (W p₀).2.re
  have hW2_eq : (W p₀).2 = (w₁ : ℂ) := Complex.ext rfl hW_im
  have hw1_diff : |w₁ - w₀| ≤ D_bd + 1 := by
    have hk0 := (hkick_ball p₀ (mem_closedBall_self (by norm_num))).2
    rw [Prod.norm_def, max_le_iff] at hk0
    have hre : |(W p₀ - M_kick p₀).2.re| ≤ η / 4 :=
      (Complex.abs_re_le_norm _).trans hk0.2
    have hM2_re : (M_kick p₀).2.re = w₀ + α_k * Real.sin (2 * Real.pi * x₀) := by
      dsimp [M_kick, p₀]
      rw [show (2 : ℂ) * (Real.pi : ℂ) * (x₀ : ℂ) = ((2 * Real.pi * x₀ : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hdiff_re : (W p₀ - M_kick p₀).2.re = w₁ - w₀ - α_k * Real.sin (2 * Real.pi * x₀) := by
      simp only [Prod.snd_sub, Complex.sub_re, hM2_re]; ring
    rw [hdiff_re] at hre
    have hmax_le : max |SmallParameterStandardMap.normSlope d_plus b k| |SmallParameterStandardMap.normSlope d_minus b k| ≤ D_bd := hsl_n.2.2
    have hα_le : |α_k| ≤ D_bd := by
      cases hsh : sh₀ <;> simp only [α_k, hsh, ↓reduceIte, Bool.false_eq_true]
      · exact (le_max_right _ _).trans hmax_le
      · exact (le_max_left _ _).trans hmax_le
    have hsin_le : |α_k * Real.sin (2 * Real.pi * x₀)| ≤ D_bd := by
      rw [abs_mul]
      calc |α_k| * |Real.sin (2 * Real.pi * x₀)| ≤ D_bd * 1 :=
            mul_le_mul hα_le (Real.abs_sin_le_one _) (abs_nonneg _) hDbd_pos.le
        _ = D_bd := mul_one _
    have hη1 : η / 4 ≤ 1 := by have : η ≤ 1 / 4 := min_le_left _ _; linarith
    have htri := abs_add_le (w₁ - w₀ - α_k * Real.sin (2 * Real.pi * x₀)) (α_k * Real.sin (2 * Real.pi * x₀))
    rw [sub_add_cancel] at htri
    linarith
  have hs1_diff : |h * w₁ - s₀| ≤ h * (D_bd + 1) := by
    rw [hs₀_eq, ← mul_sub, abs_mul, abs_of_pos hh_pos]
    exact mul_le_mul_of_nonneg_left hw1_diff hh_pos.le
  have hs1_ge : δ / 2 ≤ |h * w₁| := by
    have h1 := abs_sub_abs_le_abs_sub s₀ (h * w₁); rw [abs_sub_comm] at h1
    have h2 : h * (D_bd + 1) < δ / 2 := hh_n.2.1.trans_le (min_le_left _ _)
    linarith
  have hs1_le : |h * w₁| ≤ B_s + 1 := by
    have h1 := abs_sub_abs_le_abs_sub (h * w₁) s₀
    have h2 : h * (D_bd + 1) < 1 := hh_n.2.1.trans_le (min_le_right _ _)
    linarith
  have hw1_ne : w₁ ≠ 0 := fun h0 => by rw [h0, mul_zero, abs_zero] at hs1_ge; linarith
  have hdel_diff : DifferentiableAt ℂ (delayHolo pack ρ₂_s loc K (b k) sh₀) (W p₀).2 := by
    rw [hW2_eq]
    set σ : ℝ := if 0 < w₁ then 1 else -1
    have hσ_or : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
    have hσ_pos : 0 < σ * (w₁ : ℂ).re := by
      rw [Complex.ofReal_re]; dsimp [σ]; rcases lt_or_gt_of_ne hw1_ne with hneg | hpos
      · simp [not_lt.mpr hneg.le]; linarith
      · simp [hpos]
    have him_lt : |(w₁ : ℂ).im| < σ * (w₁ : ℂ).re := by
      simpa [Complex.ofReal_im] using hσ_pos
    have hnorm_le : ‖(h : ℂ) * (w₁ : ℂ)‖ ≤ 2 * (B_s + 1) := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
      linarith
    exact (hdel_n.2.2.2.2.1 sh₀ σ hσ_or (w₁ : ℂ) hσ_pos him_lt hnorm_le).2.1
  have hdel_deriv_close : ‖deriv (delayHolo pack ρ₂_s loc K (b k) sh₀) (W p₀).2 - (s₀⁻¹ : ℂ)‖ < η := by
    rw [hW2_eq]
    have h1 := hdel_n.2.2.2.2.2.2 sh₀ w₁ hw1_ne (by linarith) (w₁ : ℂ)
      (mem_ball_self (div_pos (abs_pos.mpr hw1_ne) (by norm_num)))
    have hexp_le1 : Real.exp (-(Real.pi * ρ₂_s / 2) / h) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hh_pos.le)
    have hterm1 : ‖deriv (delayHolo pack ρ₂_s loc K (b k) sh₀) (w₁ : ℂ) - ((h : ℂ) * (w₁ : ℂ))⁻¹‖ < η / 2 := by
      have hw1_ge : δ / (2 * h) ≤ |w₁| := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * h)]
        rw [abs_mul, abs_of_pos hh_pos] at hs1_ge; linarith
      have hdiv_le : 4 * M_del / |w₁| ≤ (8 * M_del / δ) * h := by
        calc 4 * M_del / |w₁| ≤ 4 * M_del / (δ / (2 * h)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hw1_ge
          _ = (8 * M_del / δ) * h := by field_simp [hδ.ne', hh_pos.ne']; ring
      calc ‖deriv (delayHolo pack ρ₂_s loc K (b k) sh₀) (w₁ : ℂ) - ((h : ℂ) * (w₁ : ℂ))⁻¹‖
          ≤ (4 * M_del / |w₁|) * Real.exp (-(Real.pi * ρ₂_s / 2) / h) := h1
        _ ≤ (4 * M_del / |w₁|) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
        _ = 4 * M_del / |w₁| := mul_one _
        _ ≤ (8 * M_del / δ) * h := hdiv_le
        _ < η / 2 := hh_n.2.2.2
    have hterm2 : ‖((h : ℂ) * (w₁ : ℂ))⁻¹ - (s₀⁻¹ : ℂ)‖ < η / 2 := by
      have hcast : ((h : ℂ) * (w₁ : ℂ))⁻¹ - (s₀⁻¹ : ℂ) = (((h * w₁)⁻¹ - s₀⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs,
        inv_sub_inv (mul_ne_zero hh_pos.ne' hw1_ne) hs₀_ne, abs_div, abs_mul, abs_sub_comm]
      have hden : δ ^ 2 / 2 ≤ |h * w₁| * |s₀| := by nlinarith
      calc |h * w₁ - s₀| / (|h * w₁| * |s₀|)
          ≤ h * (D_bd + 1) / (δ ^ 2 / 2) := div_le_div₀ (by positivity) hs1_diff (by positivity) hden
        _ < η / 2 := hh_n.2.2.1
    have htri := norm_add_le
      (deriv (delayHolo pack ρ₂_s loc K (b k) sh₀) (w₁ : ℂ) - ((h : ℂ) * (w₁ : ℂ))⁻¹)
      (((h : ℂ) * (w₁ : ℂ))⁻¹ - (s₀⁻¹ : ℂ))
    rw [sub_add_sub_cancel] at htri
    exact htri.trans_lt (by linarith)
  -- 3. Multiply the two Jacobian approximations via `jacMat_comp`
  have hcomp : jacMat (sectionLiftStep pack ρ₂_s loc K (b k) sh₀) p₀ =
      jacMat (delayMap pack ρ₂_s loc K (b k) sh₀) (W p₀) * jacMat W p₀ := by
    have hfn : sectionLiftStep pack ρ₂_s loc K (b k) sh₀ =
        delayMap pack ρ₂_s loc K (b k) sh₀ ∘ W := rfl
    rw [hfn]
    have hdm_diff : DifferentiableAt ℂ (delayMap pack ρ₂_s loc K (b k) sh₀) (W p₀) :=
      (differentiableAt_fst.add (hdel_diff.comp (W p₀) differentiableAt_snd)).prodMk differentiableAt_snd
    exact jacMat_comp hdm_diff (hkick_ball p₀ (mem_closedBall_self (by norm_num))).1
  have hret_eq := (hstep_n z hz).2.2
  set D_ref : Matrix (Fin 2) (Fin 2) ℝ := !![1, s₀⁻¹; 0, 1]
  have hlim_eq : limPhysStepMat D_plus D_minus (pre.fastLift k z) = D_ref * K_ref :=
    limPhysStepMat_eq_mul D_plus D_minus (pre.fastLift k z) hs₀_ne
  have hD_close : ∀ r c : Fin 2, ‖jacMat (delayMap pack ρ₂_s loc K (b k) sh₀) (W p₀) r c - (D_ref r c : ℂ)‖ < η := by
    rw [jacMat_delayMap hdel_diff]
    intro r c; fin_cases r <;> fin_cases c <;> simp [D_ref, hη_pos, hdel_deriv_close]
  have hMref_ge1 : 1 ≤ M_ref := by
    dsimp [M_ref]; nlinarith only [inv_pos.mpr hδ, Real.two_pi_pos, hDbd_pos]
  have hD_bd : ∀ r c : Fin 2, |D_ref r c| ≤ M_ref := by
    have hinv : |s₀|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hs_ge
    intro r c; fin_cases r <;> fin_cases c
    · change |(1 : ℝ)| ≤ M_ref; rw [abs_one]; exact hMref_ge1
    · change |s₀⁻¹| ≤ M_ref; rw [abs_inv]
      have hpos_p : 0 ≤ 2 * Real.pi * D_bd := by positivity
      dsimp [M_ref]; linarith only [hinv, hpos_p]
    · change |(0 : ℝ)| ≤ M_ref; rw [abs_zero]; exact hMref_pos.le
    · change |(1 : ℝ)| ≤ M_ref; rw [abs_one]; exact hMref_ge1
  have hK_bd : ∀ r c : Fin 2, |K_ref r c| ≤ M_ref := by
    have hc_le : |c_ref| ≤ 2 * Real.pi * D_bd := by
      rw [hc_ref_eq, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
      have hD : |SmallParameterStandardMap.sheetD D_plus D_minus sh₀| ≤ D_bd := by
        dsimp [D_bd]; cases sh₀ <;> simp [SmallParameterStandardMap.sheetD] <;>
          linarith only [le_max_left |D_plus| |D_minus|, le_max_right |D_plus| |D_minus|]
      calc 2 * Real.pi * |SmallParameterStandardMap.sheetD D_plus D_minus sh₀| * |Real.cos (2 * Real.pi * x₀)|
          ≤ 2 * Real.pi * D_bd * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hD Real.two_pi_pos.le)
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = 2 * Real.pi * D_bd := mul_one _
    intro r c; fin_cases r <;> fin_cases c
    · change |(1 : ℝ)| ≤ M_ref; rw [abs_one]; exact hMref_ge1
    · change |(0 : ℝ)| ≤ M_ref; rw [abs_zero]; exact hMref_pos.le
    · change |c_ref| ≤ M_ref
      dsimp [M_ref]; linarith only [inv_pos.mpr hδ, hc_le]
    · change |(1 : ℝ)| ≤ M_ref; rw [abs_one]; exact hMref_ge1
  have hηε : 8 * M_ref * η ≤ ε := by
    have hle : η ≤ ε / (8 * M_ref) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 8 * M_ref)
    rwa [mul_div_cancel₀ _ (by positivity : (8 * M_ref) ≠ 0)] at this
  intro r c
  rw [Matrix.sub_apply, hret_eq, hlim_eq]
  change |(jacMat (sectionLiftStep pack ρ₂_s loc K (b k) sh₀) p₀ r c).re - (D_ref * K_ref) r c| < ε
  rw [hcomp]
  exact mat_mul_re_sub_lt hMref_ge1 hη_pos (min_le_left _ _) hηε hD_close hW_close hD_bd hK_bd r c

lemma matrix_prod_entry_sub_le (m : ℕ) {M η : ℝ} (hM : 1 ≤ M) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (A B : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (hB : ∀ r < m, ∀ i j : Fin 2, |B r i j| ≤ M)
    (hAB : ∀ r < m, ∀ i j : Fin 2, |(A r - B r) i j| ≤ η) :
    ∀ i j : Fin 2,
      |(List.foldl (fun acc r => A r * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ) (List.range m) -
        List.foldl (fun acc r => B r * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ) (List.range m)) i j| ≤
        (m : ℝ) * (4 * M) ^ m * η := by
  have haux : ∀ n : ℕ, n ≤ m →
      (∀ i j : Fin 2, |List.foldl (fun acc r => B r * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ) (List.range n) i j| ≤ (2 * M) ^ n) ∧
      (∀ i j : Fin 2,
        |(List.foldl (fun acc r => A r * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ) (List.range n) -
          List.foldl (fun acc r => B r * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ) (List.range n)) i j| ≤
          (n : ℝ) * (4 * M) ^ n * η) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨fun i j => ?_, fun i j => ?_⟩
        · fin_cases i <;> fin_cases j <;> simp
        · simp
    | succ n ih =>
        intro hn
        obtain ⟨hPn, hDn⟩ := ih (Nat.le_of_succ_le hn)
        have hfoldA : List.foldl (fun acc r => A r * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ) (List.range (n + 1)) =
            A n * List.foldl (fun acc r => A r * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ) (List.range n) := by
          rw [List.range_succ, List.foldl_append]; simp
        have hfoldB : List.foldl (fun acc r => B r * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ) (List.range (n + 1)) =
            B n * List.foldl (fun acc r => B r * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ) (List.range n) := by
          rw [List.range_succ, List.foldl_append]; simp
        set PA := List.foldl (fun acc r => A r * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ) (List.range n)
        set PB := List.foldl (fun acc r => B r * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ) (List.range n)
        rw [hfoldA, hfoldB]
        have hBn : ∀ i j : Fin 2, |B n i j| ≤ M := hB n hn
        have hABn : ∀ i j : Fin 2, |A n i j - B n i j| ≤ η := hAB n hn
        have hAn : ∀ i j : Fin 2, |A n i j| ≤ 2 * M := fun i j => by
          have h1 := abs_add_le (A n i j - B n i j) (B n i j); rw [sub_add_cancel] at h1
          linarith [hABn i j, hBn i j]
        refine ⟨fun i j => ?_, fun i j => ?_⟩
        · simp only [Matrix.mul_apply, Fin.sum_univ_two]
          have h0 : |B n i 0 * PB 0 j| ≤ M * (2 * M) ^ n := by
            rw [abs_mul]; exact mul_le_mul (hBn i 0) (hPn 0 j) (abs_nonneg _) (by positivity)
          have h1 : |B n i 1 * PB 1 j| ≤ M * (2 * M) ^ n := by
            rw [abs_mul]; exact mul_le_mul (hBn i 1) (hPn 1 j) (abs_nonneg _) (by positivity)
          exact (abs_add_le _ _).trans (by rw [pow_succ']; linarith)
        · have hsub_mat : A n * PA - B n * PB = A n * (PA - PB) + (A n - B n) * PB := by
            rw [Matrix.mul_sub, Matrix.sub_mul]; abel
          rw [hsub_mat, Matrix.add_apply]
          have ht1 : |(A n * (PA - PB)) i j| ≤ 4 * M * ((n : ℝ) * (4 * M) ^ n * η) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_two]
            have h0 : |A n i 0 * (PA - PB) 0 j| ≤ 2 * M * ((n : ℝ) * (4 * M) ^ n * η) := by
              rw [abs_mul]; exact mul_le_mul (hAn i 0) (hDn 0 j) (abs_nonneg _) (by positivity)
            have h1 : |A n i 1 * (PA - PB) 1 j| ≤ 2 * M * ((n : ℝ) * (4 * M) ^ n * η) := by
              rw [abs_mul]; exact mul_le_mul (hAn i 1) (hDn 1 j) (abs_nonneg _) (by positivity)
            exact (abs_add_le _ _).trans (by linarith)
          have ht2 : |((A n - B n) * PB) i j| ≤ (4 * M) ^ (n + 1) * η := by
            simp only [Matrix.mul_apply, Fin.sum_univ_two]
            have h0 : |(A n - B n) i 0 * PB 0 j| ≤ η * (2 * M) ^ n := by
              rw [abs_mul]; exact mul_le_mul (hABn i 0) (hPn 0 j) (abs_nonneg _) hη
            have h1 : |(A n - B n) i 1 * PB 1 j| ≤ η * (2 * M) ^ n := by
              rw [abs_mul]; exact mul_le_mul (hABn i 1) (hPn 1 j) (abs_nonneg _) hη
            have hpow : 2 * (2 * M) ^ n ≤ (4 * M) ^ (n + 1) := by
              have hle : (2 * M) ^ n ≤ (4 * M) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
              rw [pow_succ']; nlinarith [pow_nonneg (show 0 ≤ 4 * M by positivity) n]
            calc |(A n - B n) i 0 * PB 0 j + (A n - B n) i 1 * PB 1 j|
                ≤ 2 * (2 * M) ^ n * η := (abs_add_le _ _).trans (by linarith)
              _ ≤ (4 * M) ^ (n + 1) * η := mul_le_mul_of_nonneg_right hpow hη
          calc |(A n * (PA - PB)) i j + ((A n - B n) * PB) i j|
              ≤ 4 * M * ((n : ℝ) * (4 * M) ^ n * η) + (4 * M) ^ (n + 1) * η :=
                (abs_add_le _ _).trans (add_le_add ht1 ht2)
            _ = (((n + 1 : ℕ) : ℝ)) * (4 * M) ^ (n + 1) * η := by push_cast; rw [pow_succ']; ring
  exact (haux m le_rfl).2

lemma cocycleProdGen_eq_foldl {α : Type*} (f : α → α) (A : α → Matrix (Fin 2) (Fin 2) ℝ)
    (x : α) (m : ℕ) :
    SmallParameterStandardMap.cocycleProdGen f A x m =
      List.foldl (fun acc r => A (f^[r] x) * acc) (1 : Matrix (Fin 2) (Fin 2) ℝ) (List.range m) := by
  induction m with
  | zero => simp [SmallParameterStandardMap.cocycleProdGen]
  | succ m ih =>
      rw [List.range_succ, List.foldl_append]; simp [SmallParameterStandardMap.cocycleProdGen, ih]

/-- Uniform convergence of `m`-step log operator norm on `{ z ∈ goodCarrier | δ ≤ |s| ≤ C + 1 }`. -/
lemma cocycleProd_log_eucOpNorm_close_ev {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C)
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_zero : Tendsto ks atTop (𝓝 0))
    {D_plus D_minus : ℝ}
    (hDp : Tendsto (fun n => SmallParameterStandardMap.normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => SmallParameterStandardMap.normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hC4 : 4 ≤ C) (m : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hδC : δ ≤ C / 2) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∀ z ∈ pre.goodCarrier (ks n),
        δ ≤ |(pre.sec (ks n)).action (h_mult (ks n)) z| →
        |(pre.sec (ks n)).action (h_mult (ks n)) z| ≤ C + 1 →
        |Real.log (SmallParameterStandardMap.eucOpNorm
            (SmallParameterStandardMap.cocycleProd (pre.sec (ks n)).returnMap (pre.sec (ks n)).returnDeriv z (m + 1))) -
          Real.log (SmallParameterStandardMap.eucOpNorm
            (SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
              (limPhysStepMat D_plus D_minus) (pre.fastLift (ks n) z) (m + 1)))| < ε := by
  have hks_gt : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_zero (Eventually.of_forall hks_pos)
  obtain ⟨_, _, _, _, _, hgerms_ev⟩ := pre.analytic_germs
  set M_lim : ℝ := 1 + δ⁻¹ + 2 * Real.pi * max |D_plus| |D_minus| * (1 + δ⁻¹)
  have hMlim1 : 1 ≤ M_lim := by
    dsimp [M_lim]
    have h1 : 0 ≤ δ⁻¹ := by positivity
    have h2 : 0 ≤ 2 * Real.pi * max |D_plus| |D_minus| * (1 + δ⁻¹) := by
      have : 0 ≤ max |D_plus| |D_minus| := le_trans (abs_nonneg D_plus) (le_max_left _ _)
      positivity
    linarith
  set K_lip : ℝ := 4 / δ ^ 2 + 2 * Real.pi * max |D_plus| |D_minus| * (1 + 2 / δ + 4 / δ ^ 2)
  have hKlip_pos : 0 < K_lip := by
    dsimp [K_lip]
    have : 0 ≤ max |D_plus| |D_minus| := le_trans (abs_nonneg D_plus) (le_max_left _ _)
    positivity
  set η_mat : ℝ := min 1 (ε / (4 * ((m + 1 : ℕ) : ℝ) * (4 * M_lim) ^ (m + 1)))
  have hη_mat_pos : 0 < η_mat := lt_min zero_lt_one (by positivity)
  set η_st : ℝ := min (min (δ / 2) (1 / 2)) (η_mat / (2 * K_lip))
  have hη_st_pos : 0 < η_st := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hmulti := multiStep_fastLift_stateClose_ev hρ_pos hρ_lt loc pre hsplit hβ_lt hb_lower
    hks_pos hks_zero hDp hDm hC4 m hδ hδC hη_st_pos
  have hderiv := returnDeriv_close_ev hρ_pos hρ_lt loc pre hsplit hβ_lt hb_lower
    hks_pos hks_zero hDp hDm (δ := δ / 2) (B_s := C + 3 / 2) (ε := η_mat / 2)
    (by positivity) (by linarith) (by linarith) (half_pos hη_mat_pos)
  filter_upwards [hmulti, hderiv, hks_gt.eventually hgerms_ev] with n hmult_n hder_n hgm_n
  intro z hz hs_ge hs_le
  set k := ks n
  set A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun r =>
    (pre.sec k).returnDeriv (((pre.sec k).returnMap)^[r] z)
  set B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun r =>
    limPhysStepMat D_plus D_minus ((SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] (pre.fastLift k z))
  have hB_bd : ∀ r < m + 1, ∀ i j : Fin 2, |B r i j| ≤ M_lim := fun r _ i j => by
    set yr := (SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] (pre.fastLift k z)
    have hyr1 : yr.1 = (pre.sec k).action (h_mult k) z := limitingMap_iter_fst D_plus D_minus _ r
    have hyr0 : yr.1 ≠ 0 := fun h0 => by rw [hyr1] at h0; rw [h0, abs_zero] at hs_ge; linarith
    have hinv : |yr.1|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by rw [hyr1]; exact hs_ge)
    have hD : |SmallParameterStandardMap.sheetD D_plus D_minus yr.2.1| ≤ max |D_plus| |D_minus| := by
      cases yr.2.1 <;> simp [SmallParameterStandardMap.sheetD]
    have hcos : |SmallParameterStandardMap.cosRad yr.2.2.1| ≤ 1 := by
      induction yr.2.2.1 using QuotientAddGroup.induction_on with
      | H θ => rw [cosRad_coe]; exact Real.abs_cos_le_one θ
    have hMmax0 : 0 ≤ max |D_plus| |D_minus| := le_trans (abs_nonneg D_plus) (le_max_left _ _)
    change |limPhysStepMat D_plus D_minus yr i j| ≤ M_lim
    simp only [limPhysStepMat, hyr0, ↓reduceIte]
    fin_cases i <;> fin_cases j
    · change |1 + 2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus yr.2.1 / |yr.1|) * SmallParameterStandardMap.cosRad yr.2.2.1| ≤ M_lim
      have hterm : |2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus yr.2.1 / |yr.1|) * SmallParameterStandardMap.cosRad yr.2.2.1| ≤
          2 * Real.pi * max |D_plus| |D_minus| * δ⁻¹ := by
        simp only [div_eq_mul_inv, abs_mul, abs_inv, abs_abs, abs_of_pos Real.two_pi_pos]
        calc 2 * Real.pi * (|SmallParameterStandardMap.sheetD D_plus D_minus yr.2.1| * |yr.1|⁻¹) * |SmallParameterStandardMap.cosRad yr.2.2.1|
            ≤ 2 * Real.pi * (max |D_plus| |D_minus| * δ⁻¹) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hD hinv (by positivity) hMmax0)
                Real.two_pi_pos.le) hcos (abs_nonneg _) (by positivity)
          _ = 2 * Real.pi * max |D_plus| |D_minus| * δ⁻¹ := by ring
      have htri := abs_add_le 1 (2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus yr.2.1 / |yr.1|) * SmallParameterStandardMap.cosRad yr.2.2.1)
      rw [abs_one] at htri
      dsimp [M_lim]; nlinarith only [Real.two_pi_pos, inv_pos.mpr hδ, hMmax0, hterm, htri]
    · change |yr.1⁻¹| ≤ M_lim
      rw [abs_inv]
      have hprod0 : 0 ≤ 2 * Real.pi * max |D_plus| |D_minus| * (1 + δ⁻¹) := by positivity
      dsimp [M_lim]; linarith only [hinv, hprod0]
    · change |2 * Real.pi * (yr.1 / |yr.1|) * SmallParameterStandardMap.sheetD D_plus D_minus yr.2.1 * SmallParameterStandardMap.cosRad yr.2.2.1| ≤ M_lim
      have hs1 : abs (yr.1 / |yr.1|) = 1 := by rw [abs_div, abs_abs, div_self (abs_pos.mpr hyr0).ne']
      simp only [abs_mul, abs_of_pos Real.two_pi_pos, hs1, mul_one]
      have hterm : 2 * Real.pi * |SmallParameterStandardMap.sheetD D_plus D_minus yr.2.1| * |SmallParameterStandardMap.cosRad yr.2.2.1| ≤
          2 * Real.pi * max |D_plus| |D_minus| := by
        calc 2 * Real.pi * |SmallParameterStandardMap.sheetD D_plus D_minus yr.2.1| * |SmallParameterStandardMap.cosRad yr.2.2.1|
            ≤ 2 * Real.pi * max |D_plus| |D_minus| * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hD Real.two_pi_pos.le) hcos (abs_nonneg _) (by positivity)
          _ = 2 * Real.pi * max |D_plus| |D_minus| := mul_one _
      have hprod1 : 0 ≤ 2 * Real.pi * max |D_plus| |D_minus| * δ⁻¹ := by positivity
      dsimp [M_lim]; linarith only [inv_pos.mpr hδ, hterm, hprod1]
    · change |(1 : ℝ)| ≤ M_lim; rw [abs_one]; exact hMlim1
  have hAB_bd : ∀ r < m + 1, ∀ i j : Fin 2, |(A r - B r) i j| ≤ η_mat := fun r hr i j => by
    obtain ⟨hgc_r, hcl_r⟩ := hmult_n z hz hs_ge hs_le r (Nat.le_of_lt_succ hr)
    set zr := ((pre.sec k).returnMap)^[r] z
    set yr := (SmallParameterStandardMap.limitingMap D_plus D_minus)^[r] (pre.fastLift k z)
    have hyr1 : yr.1 = (pre.sec k).action (h_mult k) z := limitingMap_iter_fst D_plus D_minus _ r
    have hs_diff : |(pre.sec k).action (h_mult k) zr - (pre.sec k).action (h_mult k) z| < η_st := by
      have h1 := hcl_r.1; rwa [hyr1] at h1
    have hzr_ge : δ / 2 ≤ |(pre.sec k).action (h_mult k) zr| := by
      have h1 := abs_sub_abs_le_abs_sub ((pre.sec k).action (h_mult k) z) ((pre.sec k).action (h_mult k) zr)
      rw [abs_sub_comm] at h1
      have h2 : η_st ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hzr_le : |(pre.sec k).action (h_mult k) zr| ≤ C + 3 / 2 := by
      have h1 := abs_sub_abs_le_abs_sub ((pre.sec k).action (h_mult k) zr) ((pre.sec k).action (h_mult k) z)
      have h2 : η_st ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have h1' : |(A r - limPhysStepMat D_plus D_minus (pre.fastLift k zr)) i j| < η_mat / 2 :=
      hder_n zr hgc_r hzr_ge hzr_le i j
    have h2' : |(limPhysStepMat D_plus D_minus (pre.fastLift k zr) - B r) i j| ≤ K_lip * η_st := by
      rw [Matrix.sub_apply, abs_sub_comm]
      exact limPhysStepMat_stateClose_entry_le D_plus D_minus hδ hη_st_pos
        ((min_le_left _ _).trans (min_le_left _ _)) (by rw [hyr1]; exact hs_ge) (stateClose_symm hcl_r) i j
    have hKη : K_lip * η_st ≤ η_mat / 2 := by
      have hle : η_st ≤ η_mat / (2 * K_lip) := min_le_right _ _
      have := mul_le_mul_of_nonneg_left hle hKlip_pos.le
      calc K_lip * η_st ≤ K_lip * (η_mat / (2 * K_lip)) := this
        _ = η_mat / 2 := by field_simp [hKlip_pos.ne']
    have htri := abs_add_le ((A r - limPhysStepMat D_plus D_minus (pre.fastLift k zr)) i j)
      ((limPhysStepMat D_plus D_minus (pre.fastLift k zr) - B r) i j)
    rw [show (A r - limPhysStepMat D_plus D_minus (pre.fastLift k zr)) i j +
        (limPhysStepMat D_plus D_minus (pre.fastLift k zr) - B r) i j = (A r - B r) i j by
      simp [Matrix.sub_apply]] at htri
    linarith only [h1', h2', hKη, htri]
  have hdetA : (SmallParameterStandardMap.cocycleProd (pre.sec k).returnMap (pre.sec k).returnDeriv z (m + 1)).det = 1 := by
    have hdet_r : ∀ r : ℕ, r ≤ m + 1 →
        (SmallParameterStandardMap.cocycleProd (pre.sec k).returnMap (pre.sec k).returnDeriv z r).det = 1 := by
      intro r
      induction r with
      | zero => intro _; simp [SmallParameterStandardMap.cocycleProd, SmallParameterStandardMap.cocycleProdGen]
      | succ r ih =>
          intro hr
          unfold SmallParameterStandardMap.cocycleProd at ih ⊢
          simp only [SmallParameterStandardMap.cocycleProdGen, Matrix.det_mul]
          have hgc_r := (hmult_n z hz hs_ge hs_le r (Nat.le_of_lt_succ hr)).1
          have hdet1 := (hgm_n.2.2.2.2.2 (((pre.sec k).returnMap)^[r] z) hgc_r).2.2.2.2.1
          rw [hdet1, ih (Nat.le_of_succ_le hr), one_mul]
    exact hdet_r (m + 1) le_rfl
  have hdetB : (SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
      (limPhysStepMat D_plus D_minus) (pre.fastLift k z) (m + 1)).det = 1 :=
    det_cocycleProdGen_one _ _ (det_limPhysStepMat D_plus D_minus) _ _
  have hprod_sub := matrix_prod_entry_sub_le (m + 1) hMlim1 hη_mat_pos.le (min_le_left _ _) A B hB_bd hAB_bd
  have heqA := cocycleProdGen_eq_foldl (pre.sec k).returnMap (pre.sec k).returnDeriv z (m + 1)
  have heqB := cocycleProdGen_eq_foldl (SmallParameterStandardMap.limitingMap D_plus D_minus)
    (limPhysStepMat D_plus D_minus) (pre.fastLift k z) (m + 1)
  have hlog_le := abs_log_eucOpNorm_sub_le hdetA hdetB
    (η := ((m + 1 : ℕ) : ℝ) * (4 * M_lim) ^ (m + 1) * η_mat) (by positivity) (fun i j => by
    change |(SmallParameterStandardMap.cocycleProdGen (pre.sec k).returnMap (pre.sec k).returnDeriv z (m + 1) -
      SmallParameterStandardMap.cocycleProdGen (SmallParameterStandardMap.limitingMap D_plus D_minus)
        (limPhysStepMat D_plus D_minus) (pre.fastLift k z) (m + 1)) i j| ≤ _
    rw [heqA, heqB]; exact hprod_sub i j)
  have hη_bound : 2 * (((m + 1 : ℕ) : ℝ) * (4 * M_lim) ^ (m + 1) * η_mat) < ε := by
    have hle : η_mat ≤ ε / (4 * ((m + 1 : ℕ) : ℝ) * (4 * M_lim) ^ (m + 1)) := min_le_right _ _
    have hc : 0 < ((m + 1 : ℕ) : ℝ) * (4 * M_lim) ^ (m + 1) := by positivity
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * (((m + 1 : ℕ) : ℝ) * (4 * M_lim) ^ (m + 1)))
    have hsimp : 2 * (((m + 1 : ℕ) : ℝ) * (4 * M_lim) ^ (m + 1)) *
        (ε / (4 * ((m + 1 : ℕ) : ℝ) * (4 * M_lim) ^ (m + 1))) = ε / 2 := by
      field_simp [hc.ne']; ring
    linarith
  exact hlog_le.trans_lt hη_bound

end SmallParameterStandardMap.ReturnGeom.R02
