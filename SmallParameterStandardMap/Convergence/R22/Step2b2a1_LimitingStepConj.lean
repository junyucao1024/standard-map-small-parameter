module

public import SmallParameterStandardMap.Convergence.R22.Step2b1b_DeepArmMotion
public import SmallParameterStandardMap.Convergence.R22.Step5a1_TaylorAndVandermonde

@[expose] public section

/-!
# R22 Step 2b2a: Large-Ball Centered Inverses & Bounded Terminal Extension (`R22` L99)

Establishes the analytic continuation infrastructure for the exterior convergence step of `R22`
(`30f2d9e1504c6aea`, L99–107):
1. **Limiting inverse and `scheduleLift` conjugacy:**
   defines `limitingCenteredPhysicalStepInv`, proves left/right inverse identities, entire
   holomorphy, real-valuedness, and exact conjugacy with `scheduleLift` for both
   `inwardFwd = true` (`B_in = actionFrame s`) and `inwardFwd = false`
   (`B_in = actionFrame s * reversalFrame`).
2. **Large-ball holomorphic inverse (`exists_largeBall_centeredInv`):**
   given a sequence `f_n : ℂ × ℂ → ℂ × ℂ` holomorphic on every fixed polydisk `ball (0, 0) R`
   converging uniformly on compact balls to an entire biholomorphism `f_∞` with inverse `g_∞`,
   constructs a holomorphic inverse `centeredInv n` on `ball (0, 0) R` converging uniformly to
   `g_∞`, preserving `ℝ × ℝ`, and with unit complex Jacobian determinant.
3. **Bounded terminal-segment extension (`bounded_terminal_extension`):**
   propagates a sequence of holomorphic curves `u_start n : ℂ → ℂ × ℂ` across `K` steps (either
   forward via `f_n` or backward via `centeredInv n`), yielding uniformly bounded holomorphic
   curves on `closedBall 0 R_t` satisfying the exact one-step recurrence.
-/

namespace SmallParameterStandardMap.R22.Step2b2

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. `limitingCenteredPhysicalStepInv` & `scheduleLift` Conjugacy -/

lemma actionFrame_det_val (s : ℝ) : (actionFrame s).det = -s / (2 * Real.pi) ^ 2 := by
  simp only [actionFrame, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

lemma actionFrame_det_ne_zero {s : ℝ} (hs : s ≠ 0) : (actionFrame s).det ≠ 0 := by
  rw [actionFrame_det_val]
  exact div_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero 2 Real.two_pi_pos.ne')

lemma reversalFrame_mul_self : reversalFrame * reversalFrame = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [reversalFrame, Matrix.mul_apply, Fin.sum_univ_two]

lemma reversalFrame_det : reversalFrame.det = -1 := by
  simp [reversalFrame, Matrix.det_fin_two]

lemma matAppComplex_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) :
    matAppComplex (A * B) z = matAppComplex A (matAppComplex B z) := by
  ext <;> simp only [matAppComplex, Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring

lemma matAppComplex_one (z : ℂ × ℂ) : matAppComplex (1 : Matrix (Fin 2) (Fin 2) ℝ) z = z := by
  ext <;> simp [matAppComplex]

lemma matAppComplex_ofReal (A : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matAppComplex A ((v.1 : ℂ), (v.2 : ℂ)) = (((matApp A v).1 : ℂ), ((matApp A v).2 : ℂ)) := by
  ext <;> simp [matAppComplex, matApp]

/-- Explicit entire inverse of `limitingCenteredPhysicalStep D_plus D_minus s i q₀ p₀` on `ℂ × ℂ`. -/
def limitingCenteredPhysicalStepInv (D_plus D_minus s : ℝ) (i : Bool)
    (q₀ _p₀ : ℝ) (ζ : ℂ × ℂ) : ℂ × ℂ :=
  let B := actionFrame s
  let w := matAppComplex B⁻¹ ζ
  let K : ℝ := 2 * Real.pi * (sheetD D_plus D_minus i / |s|)
  matAppComplex B (w.2, 2 * w.2 - w.1 + (K : ℂ) * (Complex.sin ((q₀ : ℂ) + w.2) - Complex.sin (q₀ : ℂ)))

lemma limitingCenteredPhysicalStep_left_inv (D_plus D_minus : ℝ) {s : ℝ} (hs : s ≠ 0)
    (i : Bool) (q₀ p₀ : ℝ) (ζ : ℂ × ℂ) :
    limitingCenteredPhysicalStepInv D_plus D_minus s i q₀ p₀
      (limitingCenteredPhysicalStep D_plus D_minus s i q₀ p₀ ζ) = ζ := by
  have hdet := actionFrame_det_ne_zero hs
  have hL : (actionFrame s)⁻¹ * actionFrame s = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hR : actionFrame s * (actionFrame s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  dsimp only [limitingCenteredPhysicalStepInv, limitingCenteredPhysicalStep, limitingComplexStep]
  rw [← matAppComplex_mul, hL, matAppComplex_one]
  set w := matAppComplex (actionFrame s)⁻¹ ζ
  have hpair :
      (((2 * ((q₀ : ℂ) + w.1) - ((p₀ : ℂ) + w.2) +
            (2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℂ) * Complex.sin ((q₀ : ℂ) + w.1) -
          (2 * (q₀ : ℂ) - (p₀ : ℂ) +
            (2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℂ) * Complex.sin (q₀ : ℂ)),
        (q₀ : ℂ) + w.1 - (q₀ : ℂ)).2),
       2 * ((2 * ((q₀ : ℂ) + w.1) - ((p₀ : ℂ) + w.2) +
            (2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℂ) * Complex.sin ((q₀ : ℂ) + w.1) -
          (2 * (q₀ : ℂ) - (p₀ : ℂ) +
            (2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℂ) * Complex.sin (q₀ : ℂ)),
        (q₀ : ℂ) + w.1 - (q₀ : ℂ)).2) -
       ((2 * ((q₀ : ℂ) + w.1) - ((p₀ : ℂ) + w.2) +
            (2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℂ) * Complex.sin ((q₀ : ℂ) + w.1) -
          (2 * (q₀ : ℂ) - (p₀ : ℂ) +
            (2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℂ) * Complex.sin (q₀ : ℂ)),
        (q₀ : ℂ) + w.1 - (q₀ : ℂ)).1) +
       ((2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℝ) : ℂ) *
         (Complex.sin ((q₀ : ℂ) + ((2 * ((q₀ : ℂ) + w.1) - ((p₀ : ℂ) + w.2) +
            (2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℂ) * Complex.sin ((q₀ : ℂ) + w.1) -
          (2 * (q₀ : ℂ) - (p₀ : ℂ) +
            (2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℂ) * Complex.sin (q₀ : ℂ)),
        (q₀ : ℂ) + w.1 - (q₀ : ℂ)).2)) - Complex.sin (q₀ : ℂ))) = w := by
    ext
    · dsimp only; simp only [add_sub_cancel_left]
    · dsimp only; simp only [add_sub_cancel_left]; push_cast; ring
  rw [hpair, ← matAppComplex_mul, hR, matAppComplex_one]

lemma limitingCenteredPhysicalStep_right_inv (D_plus D_minus : ℝ) {s : ℝ} (hs : s ≠ 0)
    (i : Bool) (q₀ p₀ : ℝ) (ζ : ℂ × ℂ) :
    limitingCenteredPhysicalStep D_plus D_minus s i q₀ p₀
      (limitingCenteredPhysicalStepInv D_plus D_minus s i q₀ p₀ ζ) = ζ := by
  have hdet := actionFrame_det_ne_zero hs
  have hL : (actionFrame s)⁻¹ * actionFrame s = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hR : actionFrame s * (actionFrame s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  dsimp only [limitingCenteredPhysicalStep, limitingCenteredPhysicalStepInv, limitingComplexStep]
  rw [← matAppComplex_mul, hL, matAppComplex_one]
  set w := matAppComplex (actionFrame s)⁻¹ ζ
  set u := (w.2, 2 * w.2 - w.1 + ((2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℝ) : ℂ) *
    (Complex.sin ((q₀ : ℂ) + w.2) - Complex.sin (q₀ : ℂ)))
  have hpair :
      (2 * ((q₀ : ℂ) + u.1) - ((p₀ : ℂ) + u.2) +
          (2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℂ) * Complex.sin ((q₀ : ℂ) + u.1) -
        (2 * (q₀ : ℂ) - (p₀ : ℂ) +
          (2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℂ) * Complex.sin (q₀ : ℂ)),
       (q₀ : ℂ) + u.1 - (q₀ : ℂ)) = w := by
    ext <;> dsimp only [u] <;> push_cast <;> ring
  rw [hpair, ← matAppComplex_mul, hR, matAppComplex_one]

lemma differentiable_limitingCenteredPhysicalStep (D_plus D_minus s : ℝ) (i : Bool) (q₀ p₀ : ℝ) :
    Differentiable ℂ (limitingCenteredPhysicalStep D_plus D_minus s i q₀ p₀) := by
  unfold limitingCenteredPhysicalStep limitingComplexStep matAppComplex; fun_prop

lemma differentiable_limitingCenteredPhysicalStepInv (D_plus D_minus s : ℝ) (i : Bool) (q₀ p₀ : ℝ) :
    Differentiable ℂ (limitingCenteredPhysicalStepInv D_plus D_minus s i q₀ p₀) := by
  unfold limitingCenteredPhysicalStepInv matAppComplex; fun_prop

lemma limitingCenteredPhysicalStep_real (D_plus D_minus s : ℝ) (i : Bool) (q₀ p₀ u v : ℝ) :
    (limitingCenteredPhysicalStep D_plus D_minus s i q₀ p₀ ((u : ℂ), (v : ℂ))).1.im = 0 ∧
    (limitingCenteredPhysicalStep D_plus D_minus s i q₀ p₀ ((u : ℂ), (v : ℂ))).2.im = 0 := by
  set d := matApp (actionFrame s)⁻¹ (u, v)
  have h1 : matAppComplex (actionFrame s)⁻¹ ((u : ℂ), (v : ℂ)) = ((d.1 : ℂ), (d.2 : ℂ)) :=
    matAppComplex_ofReal (actionFrame s)⁻¹ (u, v)
  dsimp only [limitingCenteredPhysicalStep]
  rw [h1]
  set K : ℝ := 2 * Real.pi * (sheetD D_plus D_minus i / |s|)
  have hstep :
      let base := limitingComplexStep D_plus D_minus s i ((q₀ : ℂ), (p₀ : ℂ))
      let shifted := limitingComplexStep D_plus D_minus s i ((q₀ : ℂ) + (d.1 : ℂ), (p₀ : ℂ) + (d.2 : ℂ))
      (shifted.1 - base.1, shifted.2 - base.2) =
        (((2 * d.1 - d.2 + K * (Real.sin (q₀ + d.1) - Real.sin q₀) : ℝ) : ℂ), ((d.1 : ℝ) : ℂ)) := by
    dsimp only [limitingComplexStep, K]
    ext
    · rw [← Complex.ofReal_add, ← Complex.ofReal_sin, ← Complex.ofReal_sin]; push_cast; ring
    · push_cast; ring
  rw [hstep, matAppComplex_ofReal (actionFrame s) (2 * d.1 - d.2 + K * (Real.sin (q₀ + d.1) - Real.sin q₀), d.1)]
  exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩

lemma limitingCenteredPhysicalStepInv_real (D_plus D_minus s : ℝ) (i : Bool) (q₀ p₀ u v : ℝ) :
    (limitingCenteredPhysicalStepInv D_plus D_minus s i q₀ p₀ ((u : ℂ), (v : ℂ))).1.im = 0 ∧
    (limitingCenteredPhysicalStepInv D_plus D_minus s i q₀ p₀ ((u : ℂ), (v : ℂ))).2.im = 0 := by
  set d := matApp (actionFrame s)⁻¹ (u, v)
  have h1 : matAppComplex (actionFrame s)⁻¹ ((u : ℂ), (v : ℂ)) = ((d.1 : ℂ), (d.2 : ℂ)) :=
    matAppComplex_ofReal (actionFrame s)⁻¹ (u, v)
  dsimp only [limitingCenteredPhysicalStepInv]
  rw [h1]
  set K : ℝ := 2 * Real.pi * (sheetD D_plus D_minus i / |s|)
  have hstep :
      ((d.2 : ℂ), 2 * (d.2 : ℂ) - (d.1 : ℂ) + (K : ℂ) * (Complex.sin ((q₀ : ℂ) + (d.2 : ℂ)) - Complex.sin (q₀ : ℂ))) =
        (((d.2 : ℝ) : ℂ), ((2 * d.2 - d.1 + K * (Real.sin (q₀ + d.2) - Real.sin q₀) : ℝ) : ℂ)) := by
    ext
    · rfl
    · rw [← Complex.ofReal_add, ← Complex.ofReal_sin, ← Complex.ofReal_sin]; push_cast; ring
  rw [hstep, matAppComplex_ofReal (actionFrame s) (d.2, 2 * d.2 - d.1 + K * (Real.sin (q₀ + d.2) - Real.sin q₀))]
  exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩

/-- Forward conjugacy (`inwardFwd = true`): `u₁ = limitingCenteredPhysicalStep (u₀)` in frame
`actionFrame s` corresponds to `(q₁, p₁) + B⁻¹ u₁ = scheduleLift ((q₀, p₀) + B⁻¹ u₀)`. -/
lemma limitingCenteredPhysicalStep_conj_fwd {D_plus D_minus s A : ℝ} {d : SineSchedule}
    {sh : Bool} {idx : ℤ} (hs : s ≠ 0)
    (hK : A * d.entry idx.natAbs = 2 * Real.pi * (sheetD D_plus D_minus sh / |s|))
    (z₀ Γ₀ : ℝ × ℝ) :
    let B := actionFrame s
    let z₁ := scheduleLift A d idx z₀
    let Γ₁ := scheduleLift A d idx Γ₀
    let u₀ := matApp B (Γ₀ - z₀)
    let u₁ := matApp B (Γ₁ - z₁)
    limitingCenteredPhysicalStep D_plus D_minus s sh z₀.1 z₀.2 ((u₀.1 : ℂ), (u₀.2 : ℂ)) =
      ((u₁.1 : ℂ), (u₁.2 : ℂ)) := by
  intro B z₁ Γ₁ u₀ u₁
  have hdet := actionFrame_det_ne_zero hs
  have hL : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hd : matAppComplex B⁻¹ ((u₀.1 : ℂ), (u₀.2 : ℂ)) = (((Γ₀.1 - z₀.1 : ℝ) : ℂ), ((Γ₀.2 - z₀.2 : ℝ) : ℂ)) := by
    rw [matAppComplex_ofReal]; dsimp only [u₀]; rw [← matApp_mul, hL, matApp_one]; rfl
  dsimp only [limitingCenteredPhysicalStep]
  change matAppComplex B _ = ((u₁.1 : ℂ), (u₁.2 : ℂ))
  rw [hd]
  have hdiff :
      let base := limitingComplexStep D_plus D_minus s sh ((z₀.1 : ℂ), (z₀.2 : ℂ))
      let shifted := limitingComplexStep D_plus D_minus s sh
        ((z₀.1 : ℂ) + ((Γ₀.1 - z₀.1 : ℝ) : ℂ), (z₀.2 : ℂ) + ((Γ₀.2 - z₀.2 : ℝ) : ℂ))
      (shifted.1 - base.1, shifted.2 - base.2) = (((Γ₁ - z₁).1 : ℂ), ((Γ₁ - z₁).2 : ℂ)) := by
    dsimp only [limitingComplexStep, Γ₁, z₁, scheduleLift]
    have hKc : (2 : ℂ) * (Real.pi : ℂ) * ((sheetD D_plus D_minus sh : ℂ) / ((|s| : ℝ) : ℂ)) =
        ((A * d.entry idx.natAbs : ℝ) : ℂ) := by
      rw [hK]; push_cast; rfl
    rw [hKc]
    ext
    · dsimp only [Prod.fst_sub]
      rw [show (z₀.1 : ℂ) + ((Γ₀.1 - z₀.1 : ℝ) : ℂ) = (Γ₀.1 : ℂ) by push_cast; ring,
        show (z₀.2 : ℂ) + ((Γ₀.2 - z₀.2 : ℝ) : ℂ) = (Γ₀.2 : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin]
      push_cast; ring
    · dsimp only [Prod.snd_sub]; push_cast; ring
  rw [hdiff, matAppComplex_ofReal]

/-- Backward conjugacy (`inwardFwd = false`): in frame `B_in = actionFrame s * reversalFrame`,
with `z_rev = reversalFrame z`, `u₀ = limitingCenteredPhysicalStep (u₁)` corresponds to
`Γ₁ = scheduleLift Γ₀` when `z₀ = scheduleLift z₁` in reversed coordinates. -/
lemma limitingCenteredPhysicalStep_conj_bwd {D_plus D_minus s A : ℝ} {d : SineSchedule}
    {sh₁ : Bool} {idx : ℤ} (hs : s ≠ 0)
    (hK : A * d.entry idx.natAbs = 2 * Real.pi * (sheetD D_plus D_minus sh₁ / |s|))
    (z_ang₀ Γ₀ : ℝ × ℝ) :
    let B_in := actionFrame s * reversalFrame
    let z_ang₁ := scheduleLift A d idx z_ang₀
    let Γ₁ := scheduleLift A d idx Γ₀
    let qp₁ := matApp reversalFrame z_ang₁
    let u₀ := matApp B_in (Γ₀ - z_ang₀)
    let u₁ := matApp B_in (Γ₁ - z_ang₁)
    limitingCenteredPhysicalStep D_plus D_minus s sh₁ qp₁.1 qp₁.2 ((u₁.1 : ℂ), (u₁.2 : ℂ)) =
      ((u₀.1 : ℂ), (u₀.2 : ℂ)) := by
  intro B_in z_ang₁ Γ₁ qp₁ u₀ u₁
  have hdet := actionFrame_det_ne_zero hs
  have hL : (actionFrame s)⁻¹ * actionFrame s = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hu1_eq : matApp (actionFrame s)⁻¹ u₁ = matApp reversalFrame (Γ₁ - z_ang₁) := by
    dsimp only [u₁, B_in]; rw [← matApp_mul, ← Matrix.mul_assoc, hL, Matrix.one_mul]
  have hd : matAppComplex (actionFrame s)⁻¹ ((u₁.1 : ℂ), (u₁.2 : ℂ)) =
      (((matApp reversalFrame (Γ₁ - z_ang₁)).1 : ℂ), ((matApp reversalFrame (Γ₁ - z_ang₁)).2 : ℂ)) := by
    rw [matAppComplex_ofReal, hu1_eq]
  dsimp only [limitingCenteredPhysicalStep]
  change matAppComplex (actionFrame s) _ = ((u₀.1 : ℂ), (u₀.2 : ℂ))
  rw [hd]
  have hrev_step : ∀ w : ℝ × ℝ,
      let w' := scheduleLift A d idx w
      let p' := matApp reversalFrame w'
      let p := matApp reversalFrame w
      (2 * p'.1 - p'.2 + (A * d.entry idx.natAbs) * Real.sin p'.1, p'.1) = p := fun w => by
    dsimp only [scheduleLift, reversalFrame, matApp]
    ext
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (0 : ℝ) * (2 * w.1 + A * d.entry idx.natAbs * Real.sin w.1 - w.2) + -1 * w.1 = -w.1 by ring,
        Real.sin_neg]
      ring
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  have hdiff :
      let base := limitingComplexStep D_plus D_minus s sh₁ ((qp₁.1 : ℂ), (qp₁.2 : ℂ))
      let shifted := limitingComplexStep D_plus D_minus s sh₁
        ((qp₁.1 : ℂ) + ((matApp reversalFrame (Γ₁ - z_ang₁)).1 : ℂ),
         (qp₁.2 : ℂ) + ((matApp reversalFrame (Γ₁ - z_ang₁)).2 : ℂ))
      (shifted.1 - base.1, shifted.2 - base.2) =
        (((matApp reversalFrame (Γ₀ - z_ang₀)).1 : ℂ), ((matApp reversalFrame (Γ₀ - z_ang₀)).2 : ℂ)) := by
    have hadd : qp₁ + matApp reversalFrame (Γ₁ - z_ang₁) = matApp reversalFrame Γ₁ := by
      dsimp only [qp₁]; rw [← matApp_add]; congr 1; ext <;> simp
    have h1 : qp₁.1 + (matApp reversalFrame (Γ₁ - z_ang₁)).1 = (matApp reversalFrame Γ₁).1 :=
      congrArg Prod.fst hadd
    have h2 : qp₁.2 + (matApp reversalFrame (Γ₁ - z_ang₁)).2 = (matApp reversalFrame Γ₁).2 :=
      congrArg Prod.snd hadd
    have hrG := hrev_step Γ₀
    have hrz := hrev_step z_ang₀
    dsimp only [limitingComplexStep]
    have hKc : (2 : ℂ) * (Real.pi : ℂ) * ((sheetD D_plus D_minus sh₁ : ℂ) / ((|s| : ℝ) : ℂ)) =
        ((A * d.entry idx.natAbs : ℝ) : ℂ) := by
      rw [hK]; push_cast; rfl
    rw [hKc]
    ext
    · rw [← Complex.ofReal_add, ← Complex.ofReal_add, h1, h2, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
      have hG1 := congrArg Prod.fst hrG
      have hz1 := congrArg Prod.fst hrz
      dsimp only [Γ₁, z_ang₁, qp₁] at hG1 hz1 ⊢
      have hlin : (matApp reversalFrame (Γ₀ - z_ang₀)).1 =
          (matApp reversalFrame Γ₀).1 - (matApp reversalFrame z_ang₀).1 := by
        dsimp [matApp, reversalFrame]; ring
      rw [hlin, ← hG1, ← hz1]; push_cast; ring
    · rw [← Complex.ofReal_add, h1]
      have hG2 := congrArg Prod.snd hrG
      have hz2 := congrArg Prod.snd hrz
      dsimp only [Γ₁, z_ang₁, qp₁] at hG2 hz2 ⊢
      have hlin : (matApp reversalFrame (Γ₀ - z_ang₀)).2 =
          (matApp reversalFrame Γ₀).2 - (matApp reversalFrame z_ang₀).2 := by
        dsimp [matApp, reversalFrame]; ring
      rw [hlin, ← hG2, ← hz2]; push_cast; ring
  rw [hdiff, matAppComplex_ofReal]
  dsimp only [u₀, B_in]; rw [matApp_mul]


/-! ## 3. Real-Valuedness of Centered `sectionLiftStep` on Large Balls -/

/-- Along a converging good-carrier sequence with nonzero limiting action `|s₀| ≤ C`, the centered
`sectionLiftStep` forward map preserves `ℝ × ℝ` on `closedBall 0 R` for all large `n`. -/
lemma centeredSectionLiftStep_real_eventually {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus : ℝ}
    (hC : 0 < C) {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {zs : ℕ → Torus} {s₀ q₀ p₀ : ℝ} {i₀ : Bool} (hs₀ : s₀ ≠ 0) (hs₀_le : |s₀| ≤ C)
    (hzs : ∀ n, zs n ∈ F.goodCarrier (ks n))
    (hsh : ∀ n, (F.sec (ks n)).sheet (zs n) = i₀)
    (hs_lim : Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 s₀))
    (hq_lim : Tendsto (fun n =>
      let s := (F.sec (ks n)).action (h_mult (ks n)) (zs n)
      ((2 * Real.pi * (F.phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle))
      atTop (𝓝 (q₀ : RadianCircle)))
    (hp_lim : Tendsto (fun n =>
      let s := (F.sec (ks n)).action (h_mult (ks n)) (zs n)
      let q_r := 2 * Real.pi * (F.phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0)
      ((q_r - 2 * Real.pi * F.delay (ks n) i₀ ((F.sec (ks n)).energy (zs n)) : ℝ) : RadianCircle))
      atTop (𝓝 (p₀ : RadianCircle)))
    (R : ℝ) (hR : 0 < R) :
    ∀ᶠ n in atTop, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R →
      let k := ks n
      let x₀ : ℂ := (F.phaseLift k (zs n) : ℂ)
      let w₀ : ℂ := ((F.sec k).energy (zs n) : ℂ)
      let base := F.sectionLiftStep k i₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k i₀ (x₀ + (u : ℂ), w₀ + (v : ℂ))
      (shifted.1 - base.1).im = 0 ∧ (shifted.2 - base.2).im = 0 := by
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  have hks_nhds : Tendsto ks atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_lim (Eventually.of_forall hks_pos)
  obtain ⟨hunif, hprop⟩ := F.centered_germ_limit ks D_plus D_minus hks_pos hks_lim hDp hDm
    zs s₀ q₀ p₀ i₀ hs₀ hs₀_le hsh hs_lim hq_lim hp_lim
  have hs_next := (hprop hzs).2.1
  obtain ⟨M_l, hMl⟩ := (isCompact_closedBall ((0 : ℂ), (0 : ℂ)) R).exists_bound_of_continuousOn
    (differentiable_limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀).continuous.continuousOn
  have h_unif_1 := (Metric.tendstoUniformlyOn_iff.mp (hunif R hR)) 1 zero_lt_one
  have hs_small : ∀ᶠ n in atTop, |(F.sec (ks n)).action (h_mult (ks n)) (zs n)| < (5 / 4 : ℝ) * C :=
    hs_lim.abs.eventually (Iio_mem_nhds (by linarith))
  have hs_next_pos : ∀ᶠ n in atTop, |s₀| / 2 < |(F.sec (ks n)).action (h_mult (ks n)) ((F.sec (ks n)).returnMap (zs n))| :=
    hs_next.abs.eventually (Ioi_mem_nhds (by linarith [abs_pos.mpr hs₀]))
  have hh_small : ∀ᶠ n in atTop, |h_mult (ks n)| * (R + M_l + 2) < min ((1 / 4 : ℝ) * C) (|s₀| / 2) := by
    have hpos : 0 < min ((1 / 4 : ℝ) * C) (|s₀| / 2) := lt_min (by linarith) (half_pos (abs_pos.mpr hs₀))
    have hlim : Tendsto (fun n => |h_mult (ks n)| * (R + M_l + 2)) atTop (𝓝 0) := by
      simpa using (hh_lim.abs).mul_const (R + M_l + 2)
    exact hlim.eventually (Iio_mem_nhds hpos)
  filter_upwards [hks_nhds.eventually hgerms, h_unif_1, hs_small, hs_next_pos, hh_small] with
    n hg h1 hss hsn hh
  intro u v huv
  have huv_le : |u| ≤ R ∧ |v| ≤ R := by
    rw [mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at huv
    exact max_le_iff.mp huv
  have hM_nn : 0 ≤ M_l := le_trans (norm_nonneg _) (hMl (0, 0) (mem_closedBall_self hR.le))
  have hhw : |h_mult (ks n) * ((F.sec (ks n)).energy (zs n) + v)| < (3 / 2 : ℝ) * C := by
    rw [mul_add]
    have h1' : |h_mult (ks n) * v| < (1 / 4 : ℝ) * C := by
      rw [abs_mul]
      calc |h_mult (ks n)| * |v| ≤ |h_mult (ks n)| * (R + M_l + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (1 / 4 : ℝ) * C := lt_of_lt_of_le hh (min_le_left _ _)
    have hss' : |h_mult (ks n) * (F.sec (ks n)).energy (zs n)| < (5 / 4 : ℝ) * C := hss
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hreal_sh := hg.2.2.1 i₀ (F.phaseLift (ks n) (zs n) + u) ((F.sec (ks n)).energy (zs n) + v) hhw
  have hbase_eq := (hg.2.2.2.2.2 (zs n) (hzs n)).2.2.2.2.2.2.2.2.1
  rw [hsh n] at hbase_eq
  obtain ⟨m_step, hm_step⟩ := hbase_eq
  have hshift_re_ne : (F.sectionLiftStep (ks n) i₀
      ((F.phaseLift (ks n) (zs n) : ℂ) + (u : ℂ), ((F.sec (ks n)).energy (zs n) : ℂ) + (v : ℂ))).2.re ≠ 0 := by
    intro h0
    have hdist := h1 ((u : ℂ), (v : ℂ)) huv
    rw [dist_comm, dist_eq_norm] at hdist
    set diff_v : ℂ × ℂ :=
      ((F.sectionLiftStep (ks n) i₀ ((F.phaseLift (ks n) (zs n) : ℂ) + (u : ℂ), ((F.sec (ks n)).energy (zs n) : ℂ) + (v : ℂ))).1 -
        (F.sectionLiftStep (ks n) i₀ ((F.phaseLift (ks n) (zs n) : ℂ), ((F.sec (ks n)).energy (zs n) : ℂ))).1,
       (F.sectionLiftStep (ks n) i₀ ((F.phaseLift (ks n) (zs n) : ℂ) + (u : ℂ), ((F.sec (ks n)).energy (zs n) : ℂ) + (v : ℂ))).2 -
        (F.sectionLiftStep (ks n) i₀ ((F.phaseLift (ks n) (zs n) : ℂ), ((F.sec (ks n)).energy (zs n) : ℂ))).2)
    have hbd_2 : ‖diff_v.2‖ ≤ M_l + 1 := by
      have hsub : ‖diff_v.2‖ ≤ ‖diff_v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      have htri := norm_add_le (diff_v - limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ ((u : ℂ), (v : ℂ)))
        (limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ ((u : ℂ), (v : ℂ)))
      simp only [sub_add_cancel] at htri
      have hdist' : ‖diff_v - limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ ((u : ℂ), (v : ℂ))‖ < 1 := hdist
      linarith [hMl ((u : ℂ), (v : ℂ)) huv]
    dsimp only [diff_v] at hbd_2
    rw [hm_step] at hbd_2
    have hre_le : |(F.sec (ks n)).energy ((F.sec (ks n)).returnMap (zs n))| ≤ M_l + 1 := by
      have h1' := Complex.abs_re_le_norm
        ((F.sectionLiftStep (ks n) i₀ ((F.phaseLift (ks n) (zs n) : ℂ) + (u : ℂ),
            ((F.sec (ks n)).energy (zs n) : ℂ) + (v : ℂ))).2 -
          (((F.sec (ks n)).energy ((F.sec (ks n)).returnMap (zs n)) : ℝ) : ℂ))
      rw [Complex.sub_re, h0, Complex.ofReal_re, zero_sub, abs_neg] at h1'
      exact h1'.trans hbd_2
    have hact_le : |(F.sec (ks n)).action (h_mult (ks n)) ((F.sec (ks n)).returnMap (zs n))| < |s₀| / 2 := by
      dsimp only [ReturnSection.action]; rw [abs_mul]
      calc |h_mult (ks n)| * |(F.sec (ks n)).energy ((F.sec (ks n)).returnMap (zs n))|
          ≤ |h_mult (ks n)| * (R + M_l + 2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < |s₀| / 2 := lt_of_lt_of_le hh (min_le_right _ _)
    linarith
  rw [Complex.ofReal_add, Complex.ofReal_add] at hreal_sh
  have hsh1 := (hreal_sh.2 hshift_re_ne).1
  have hsh2 := hreal_sh.1
  dsimp only; rw [hm_step]
  exact ⟨by simp [Complex.sub_im, hsh1], by simp [Complex.sub_im, hsh2]⟩

end

end SmallParameterStandardMap.R22.Step2b2
