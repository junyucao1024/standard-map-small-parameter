module

public import SmallParameterStandardMap.Convergence.R27.Step0_VariationCore
public import SmallParameterStandardMap.Convergence.R26

@[expose] public section

/-!
# R27 Step 6b1a (`R26` Deterministic Backward Magnification Estimates `(3)`–`(6)`)

Pure deterministic estimates underlying `R26` eq. `(1)` (`R26` L116–162):
1. Lifted inverse standard map `scheduleLiftInv`, its derivative `scheduleLiftInvDeriv`, exact
   inverse identities, and quadratic one-step Taylor remainder bounds for lifted displacements
   `D*` and velocities `H*`.
2. Inverse transport matrix `bwdTransportMat` and norm bound `(3)`
   `‖T_{l → j} v‖ ≤ 2 C² L^{1.002(l - j) + 0.003 j} ‖v‖`.
3. Backward linear sequences `linDispSeq`, `linVelSeq`, determinant telescoping formulas `(4)`,
   and exponential decay `(5)` (`‖P_j‖ + ‖H_j‖ ≤ C_lin L^{-0.95 j}`).
4. Downward induction theorem `(6)` from `n` down to `J₀`:
   `‖D*_j‖ + ‖H*_j‖ ≤ C₁ L^{-0.85 j}` and `‖D*_j - P_j‖ + ‖H*_j - H_j‖ ≤ C_quad L^{-1.697 j}`.
-/

namespace SmallParameterStandardMap.R27.Step6

open Filter Set Metric Topology Finset
open scoped BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

/-! ## 1. Elementary `norm2`, `det2`, and trigonometric Taylor helpers -/

lemma norm2_nonneg (v : ℝ × ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

lemma abs_fst_le_norm2 (v : ℝ × ℝ) : |v.1| ≤ norm2 v := by
  unfold norm2 normSq2
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v.2])

lemma abs_snd_le_norm2 (v : ℝ × ℝ) : |v.2| ≤ norm2 v := by
  unfold norm2 normSq2
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v.1])

lemma norm2_le_abs_add_abs (v : ℝ × ℝ) : norm2 v ≤ |v.1| + |v.2| := by
  unfold norm2 normSq2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : |v.1| ^ 2 = v.1 ^ 2 := sq_abs v.1
  have h2 : |v.2| ^ 2 = v.2 ^ 2 := sq_abs v.2
  nlinarith [abs_nonneg v.1, abs_nonneg v.2]

lemma norm2_zero_pair : norm2 ((0 : ℝ), (0 : ℝ)) = 0 := by simp [norm2, normSq2]

lemma norm2_mk_zero_left (y : ℝ) : norm2 ((0 : ℝ), y) = |y| := by
  simp [norm2, normSq2, Real.sqrt_sq_eq_abs]

lemma norm2_mk_zero_right (x : ℝ) : norm2 (x, (0 : ℝ)) = |x| := by
  simp [norm2, normSq2, Real.sqrt_sq_eq_abs]

lemma norm2_smul (c : ℝ) (v : ℝ × ℝ) : norm2 (c • v) = |c| * norm2 v := by
  unfold norm2 normSq2
  change Real.sqrt ((c * v.1) ^ 2 + (c * v.2) ^ 2) = |c| * Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  rw [show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma norm2_add_le (u v : ℝ × ℝ) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  unfold norm2 normSq2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : u.1 * v.1 + u.2 * v.2 ≤
      Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
  have hu : Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hv : Real.sqrt (v.1 ^ 2 + v.2 ^ 2) ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by positivity)
  change (u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2 ≤ _
  nlinarith

lemma norm2_sub_le (u v : ℝ × ℝ) : norm2 (u - v) ≤ norm2 u + norm2 v := by
  have hneg : norm2 (-v) = norm2 v := by
    unfold norm2 normSq2; change Real.sqrt ((-v.1) ^ 2 + (-v.2) ^ 2) = _; ring_nf
  rw [sub_eq_add_neg, ← hneg]; exact norm2_add_le u (-v)

lemma norm2_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    norm2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm2 (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [norm2, normSq2]
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (norm2_add_le _ _).trans (add_le_add le_rfl ih)

lemma abs_det2_le (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  unfold det2 norm2 normSq2
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt ?_
  nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]

lemma basis_expand_of_det2_eq_one {e y : ℝ × ℝ} (hdet : det2 e y = 1) (v : ℝ × ℝ) :
    v = det2 v y • e + det2 e v • y := by
  unfold det2 at hdet ⊢
  refine Prod.ext ?_ ?_ <;>
    dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -v.1 * hdet
  · linear_combination -v.2 * hdet

lemma det2_matApp_sl2 (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det = 1) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = det2 u v := by
  rw [Matrix.det_fin_two] at hdet
  unfold det2 matApp; dsimp only; linear_combination (u.1 * v.2 - u.2 * v.1) * hdet

lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin y - Real.sin x| ≤ |y - x| := by
  simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul y x

lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos y - Real.cos x| ≤ |y - x| := by
  simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul y x

/-- Quadratic remainder bound `|sin y - sin x - (y - x) cos x| ≤ (y - x)²`. -/
lemma abs_sin_taylor_rem_le (x y : ℝ) :
    |Real.sin y - Real.sin x - (y - x) * Real.cos x| ≤ (y - x) ^ 2 := by
  let g : ℝ → ℝ := fun t => Real.sin t - Real.cos x * t
  have hg_deriv : ∀ t, HasDerivAt g (Real.cos t - Real.cos x) t := fun t =>
    (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).const_mul (Real.cos x) |>.congr_deriv (by ring))
  have h1 : Real.sin y - Real.sin x - (y - x) * Real.cos x = g y - g x := by simp only [g]; ring
  rw [h1]
  by_cases hxy : x ≤ y
  · have hbound : ∀ t ∈ Set.Icc x y, ‖Real.cos t - Real.cos x‖ ≤ |y - x| := fun t ht => by
      rw [Real.norm_eq_abs]
      refine (abs_cos_sub_cos_le x t).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith [ht.2]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hg_deriv t).hasDerivWithinAt) hbound (convex_Icc x y)
      (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |g y - g x| ≤ |y - x| * |y - x| := hmvt
      _ = (y - x) ^ 2 := by rw [← sq, sq_abs]
  · push Not at hxy
    have hbound : ∀ t ∈ Set.Icc y x, ‖Real.cos t - Real.cos x‖ ≤ |x - y| := fun t ht => by
      rw [Real.norm_eq_abs]
      refine (abs_cos_sub_cos_le x t).trans ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg (sub_nonneg.mpr hxy.le)]
      linarith [ht.1]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hg_deriv t).hasDerivWithinAt) hbound (convex_Icc y x)
      (Set.left_mem_Icc.mpr hxy.le) (Set.right_mem_Icc.mpr hxy.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (g x) (g y)] at hmvt
    calc |g y - g x| ≤ |x - y| * |x - y| := hmvt
      _ = (y - x) ^ 2 := by rw [← sq, sq_abs]; ring

/-- Uniform bound on `|d.entry n|` for a `SineSchedule`. -/
def scheduleEntryBound : SineSchedule → ℝ
  | .constant => 1
  | .alternating γ => 1 + |γ|

lemma scheduleEntryBound_nonneg (d : SineSchedule) : 0 ≤ scheduleEntryBound d := by
  cases d <;> simp [scheduleEntryBound]; positivity

lemma sineSchedule_entry_abs_le (d : SineSchedule) (n : ℕ) : |d.entry n| ≤ scheduleEntryBound d := by
  cases d with
  | constant => simp [SineSchedule.entry, scheduleEntryBound]
  | alternating γ =>
      simp only [SineSchedule.entry, scheduleEntryBound]
      split_ifs
      · linarith [abs_nonneg γ, show |(1 : ℝ)| = 1 by norm_num]
      · linarith [abs_nonneg γ]

/-! ## 2. Lifted inverse standard map and one-step quadratic error bounds -/

/-- Exact lifted inverse of `scheduleLift A d i`: `(q', p') ↦ (p', 2 p' + A d_i sin p' - q')`. -/
noncomputable def scheduleLiftInv (A : ℝ) (d : SineSchedule) (i : ℤ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.2, 2 * w.2 + A * d.entry i.natAbs * Real.sin w.2 - w.1)

/-- Derivative matrix of `scheduleLiftInv A d i` at `w = (q', p')`. -/
noncomputable def scheduleLiftInvDeriv (A : ℝ) (d : SineSchedule) (i : ℤ) (w : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 2 + A * d.entry i.natAbs * Real.cos w.2]

lemma scheduleLiftInv_scheduleLift (A : ℝ) (d : SineSchedule) (i : ℤ) (w : ℝ × ℝ) :
    scheduleLiftInv A d i (scheduleLift A d i w) = w := by
  refine Prod.ext ?_ ?_ <;> simp [scheduleLiftInv, scheduleLift]

lemma scheduleLift_scheduleLiftInv (A : ℝ) (d : SineSchedule) (i : ℤ) (w : ℝ × ℝ) :
    scheduleLift A d i (scheduleLiftInv A d i w) = w := by
  refine Prod.ext ?_ ?_ <;> simp [scheduleLiftInv, scheduleLift]

lemma scheduleLiftDeriv_det (A : ℝ) (d : SineSchedule) (i : ℤ) (w : ℝ × ℝ) :
    (scheduleLiftDeriv A d i w).det = 1 := by
  simp [scheduleLiftDeriv, Matrix.det_fin_two]

lemma scheduleLiftInvDeriv_det (A : ℝ) (d : SineSchedule) (i : ℤ) (w : ℝ × ℝ) :
    (scheduleLiftInvDeriv A d i w).det = 1 := by
  simp [scheduleLiftInvDeriv, Matrix.det_fin_two]

lemma scheduleLiftInvDeriv_mul_deriv (A : ℝ) (d : SineSchedule) (i : ℤ) (w : ℝ × ℝ) :
    scheduleLiftInvDeriv A d i (scheduleLift A d i w) * scheduleLiftDeriv A d i w = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [scheduleLiftInvDeriv, scheduleLiftDeriv, scheduleLift, Matrix.mul_apply,
      Fin.sum_univ_two]

lemma scheduleLiftDeriv_mul_invDeriv (A : ℝ) (d : SineSchedule) (i : ℤ) (w : ℝ × ℝ) :
    scheduleLiftDeriv A d i (scheduleLiftInv A d i w) * scheduleLiftInvDeriv A d i w = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [scheduleLiftInvDeriv, scheduleLiftDeriv, scheduleLiftInv, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- One-step nonlinear Taylor remainder for backward lifted displacement `D₀ = z' - z`
(`R26` L151–155). -/
lemma oneStep_disp_rem_le (A A' : ℝ) (d : SineSchedule) (i : ℤ) (z₁ z'₁ : ℝ × ℝ) :
    let z := scheduleLiftInv A d i z₁
    let z' := scheduleLiftInv A' d i z'₁
    let D₁ := z'₁ - z₁
    let D₀ := z' - z
    let ΔA := A' - A
    let b : ℝ × ℝ := (d.entry i.natAbs * Real.sin z.1, 0)
    let M_inv := scheduleLiftInvDeriv A d i z₁
    norm2 (D₀ - matApp M_inv (D₁ - ΔA • b)) ≤
      |d.entry i.natAbs| * (|A| + 1) * (norm2 D₁ + |ΔA|) ^ 2 := by
  intro z z' D₁ D₀ ΔA b M_inv
  have h1 : (D₀ - matApp M_inv (D₁ - ΔA • b)).1 = 0 := by
    simp [D₀, D₁, z, z', M_inv, b, scheduleLiftInv, scheduleLiftInvDeriv, matApp]
  have h2 : (D₀ - matApp M_inv (D₁ - ΔA • b)).2 =
      A * d.entry i.natAbs * (Real.sin z'₁.2 - Real.sin z₁.2 - (z'₁.2 - z₁.2) * Real.cos z₁.2) +
      ΔA * d.entry i.natAbs * (Real.sin z'₁.2 - Real.sin z₁.2) := by
    simp only [D₀, D₁, ΔA, z, z', M_inv, b, scheduleLiftInv, scheduleLiftInvDeriv, matApp,
      Prod.snd_sub, Prod.fst_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hnorm : norm2 (D₀ - matApp M_inv (D₁ - ΔA • b)) = |(D₀ - matApp M_inv (D₁ - ΔA • b)).2| := by
    have hpair : D₀ - matApp M_inv (D₁ - ΔA • b) = (0, (D₀ - matApp M_inv (D₁ - ΔA • b)).2) :=
      Prod.ext h1 rfl
    rw [hpair, norm2_mk_zero_left]
  rw [hnorm, h2]
  have hd₂ : |z'₁.2 - z₁.2| ≤ norm2 D₁ := abs_snd_le_norm2 D₁
  have ht1 : |Real.sin z'₁.2 - Real.sin z₁.2 - (z'₁.2 - z₁.2) * Real.cos z₁.2| ≤ (norm2 D₁) ^ 2 := by
    calc _ ≤ (z'₁.2 - z₁.2) ^ 2 := abs_sin_taylor_rem_le z₁.2 z'₁.2
      _ = |z'₁.2 - z₁.2| ^ 2 := (sq_abs _).symm
      _ ≤ (norm2 D₁) ^ 2 := by gcongr
  have ht2 : |Real.sin z'₁.2 - Real.sin z₁.2| ≤ norm2 D₁ :=
    (abs_sin_sub_sin_le z₁.2 z'₁.2).trans hd₂
  calc |A * d.entry i.natAbs * (Real.sin z'₁.2 - Real.sin z₁.2 - (z'₁.2 - z₁.2) * Real.cos z₁.2) +
        ΔA * d.entry i.natAbs * (Real.sin z'₁.2 - Real.sin z₁.2)|
      ≤ |A * d.entry i.natAbs * (Real.sin z'₁.2 - Real.sin z₁.2 - (z'₁.2 - z₁.2) * Real.cos z₁.2)| +
        |ΔA * d.entry i.natAbs * (Real.sin z'₁.2 - Real.sin z₁.2)| := abs_add_le _ _
    _ = |A| * |d.entry i.natAbs| * |Real.sin z'₁.2 - Real.sin z₁.2 - (z'₁.2 - z₁.2) * Real.cos z₁.2| +
        |ΔA| * |d.entry i.natAbs| * |Real.sin z'₁.2 - Real.sin z₁.2| := by simp only [abs_mul]
    _ ≤ |A| * |d.entry i.natAbs| * (norm2 D₁) ^ 2 + |ΔA| * |d.entry i.natAbs| * norm2 D₁ := by
        gcongr
    _ = |d.entry i.natAbs| * (|A| * (norm2 D₁) ^ 2 + |ΔA| * norm2 D₁) := by ring
    _ ≤ |d.entry i.natAbs| * ((|A| + 1) * (norm2 D₁ + |ΔA|) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 : norm2 D₁ ^ 2 ≤ (norm2 D₁ + |ΔA|) ^ 2 := by nlinarith [norm2_nonneg D₁, abs_nonneg ΔA]
        have h2 : |ΔA| * norm2 D₁ ≤ (norm2 D₁ + |ΔA|) ^ 2 := by nlinarith [norm2_nonneg D₁, abs_nonneg ΔA]
        nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg A)]
    _ = |d.entry i.natAbs| * (|A| + 1) * (norm2 D₁ + |ΔA|) ^ 2 := by ring

/-- One-step nonlinear error for backward lifted velocity `H₀ = (M'_i)⁻¹ H₁` (`R26` L155). -/
lemma oneStep_vel_rem_le (A A' : ℝ) (d : SineSchedule) (i : ℤ) (z₁ z'₁ H₁ : ℝ × ℝ) :
    let D₁ := z'₁ - z₁
    let ΔA := A' - A
    let H₀ := matApp (scheduleLiftInvDeriv A' d i z'₁) H₁
    let H₀_lin := matApp (scheduleLiftInvDeriv A d i z₁) H₁
    norm2 (H₀ - H₀_lin) ≤
      |d.entry i.natAbs| * (|A| + 1) * (norm2 D₁ + norm2 H₁ + |ΔA|) ^ 2 := by
  intro D₁ ΔA H₀ H₀_lin
  have h1 : (H₀ - H₀_lin).1 = 0 := by
    simp [H₀, H₀_lin, scheduleLiftInvDeriv, matApp]
  have h2 : (H₀ - H₀_lin).2 =
      d.entry i.natAbs * (A * (Real.cos z'₁.2 - Real.cos z₁.2) + ΔA * Real.cos z'₁.2) * H₁.2 := by
    simp only [H₀, H₀_lin, ΔA, scheduleLiftInvDeriv, matApp, Prod.snd_sub,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hnorm : norm2 (H₀ - H₀_lin) = |(H₀ - H₀_lin).2| := by
    have hpair : H₀ - H₀_lin = (0, (H₀ - H₀_lin).2) := Prod.ext h1 rfl
    rw [hpair, norm2_mk_zero_left]
  rw [hnorm, h2]
  have hc1 : |Real.cos z'₁.2 - Real.cos z₁.2| ≤ norm2 D₁ :=
    (abs_cos_sub_cos_le z₁.2 z'₁.2).trans (abs_snd_le_norm2 D₁)
  have hc2 : |Real.cos z'₁.2| ≤ 1 := Real.abs_cos_le_one z'₁.2
  have hh2 : |H₁.2| ≤ norm2 H₁ := abs_snd_le_norm2 H₁
  have hmid : |A * (Real.cos z'₁.2 - Real.cos z₁.2) + ΔA * Real.cos z'₁.2| ≤
      |A| * norm2 D₁ + |ΔA| := by
    calc _ ≤ |A * (Real.cos z'₁.2 - Real.cos z₁.2)| + |ΔA * Real.cos z'₁.2| := abs_add_le _ _
      _ = |A| * |Real.cos z'₁.2 - Real.cos z₁.2| + |ΔA| * |Real.cos z'₁.2| := by simp only [abs_mul]
      _ ≤ |A| * norm2 D₁ + |ΔA| * 1 := by gcongr
      _ = |A| * norm2 D₁ + |ΔA| := by ring
  calc |d.entry i.natAbs * (A * (Real.cos z'₁.2 - Real.cos z₁.2) + ΔA * Real.cos z'₁.2) * H₁.2|
      = |d.entry i.natAbs| * |A * (Real.cos z'₁.2 - Real.cos z₁.2) + ΔA * Real.cos z'₁.2| * |H₁.2| := by
        simp only [abs_mul]
    _ ≤ |d.entry i.natAbs| * (|A| * norm2 D₁ + |ΔA|) * norm2 H₁ := by
        have hnn : 0 ≤ |A| * norm2 D₁ + |ΔA| := add_nonneg (mul_nonneg (abs_nonneg A) (norm2_nonneg D₁)) (abs_nonneg ΔA)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hmid (abs_nonneg _)) hh2 (abs_nonneg _) (mul_nonneg (abs_nonneg _) hnn)
    _ = |d.entry i.natAbs| * ((|A| * norm2 D₁ + |ΔA|) * norm2 H₁) := by ring
    _ ≤ |d.entry i.natAbs| * ((|A| + 1) * (norm2 D₁ + norm2 H₁ + |ΔA|) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 : norm2 D₁ * norm2 H₁ ≤ (norm2 D₁ + norm2 H₁ + |ΔA|) ^ 2 := by
          nlinarith [norm2_nonneg D₁, norm2_nonneg H₁, abs_nonneg ΔA]
        have h2 : |ΔA| * norm2 H₁ ≤ (norm2 D₁ + norm2 H₁ + |ΔA|) ^ 2 := by
          nlinarith [norm2_nonneg D₁, norm2_nonneg H₁, abs_nonneg ΔA]
        nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg A)]
    _ = |d.entry i.natAbs| * (|A| + 1) * (norm2 D₁ + norm2 H₁ + |ΔA|) ^ 2 := by ring

/-! ## 3. Inverse transport bound `(3)` and linear backward bounds `(4)`–`(5)` -/

/-- Backward tangent transport matrix from index `l` to index `j` (`j ≤ l`) along lifted orbit `z`. -/
noncomputable def bwdTransportMat (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z : ℕ → ℝ × ℝ) :
    ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | l + 1, j =>
      if j ≤ l then bwdTransportMat A d i₀ z l j * scheduleLiftInvDeriv A d (i₀ + (l : ℤ)) (z (l + 1))
      else 1

lemma bwdTransportMat_self (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z : ℕ → ℝ × ℝ) (j : ℕ) :
    bwdTransportMat A d i₀ z j j = 1 := by
  cases j with
  | zero => rfl
  | succ k => simp [bwdTransportMat]

lemma bwdTransportMat_step_left (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z : ℕ → ℝ × ℝ)
    {j l : ℕ} (hjl : j ≤ l) :
    bwdTransportMat A d i₀ z (l + 1) j =
      bwdTransportMat A d i₀ z l j * scheduleLiftInvDeriv A d (i₀ + (l : ℤ)) (z (l + 1)) := by
  simp [bwdTransportMat, hjl]

lemma bwdTransportMat_step_right (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z : ℕ → ℝ × ℝ)
    {j l : ℕ} (hjl : j ≤ l) :
    bwdTransportMat A d i₀ z (l + 1) j =
      scheduleLiftInvDeriv A d (i₀ + (j : ℤ)) (z (j + 1)) *
        bwdTransportMat A d i₀ z (l + 1) (j + 1) := by
  induction l with
  | zero =>
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjl
      subst hj0; simp [bwdTransportMat]
  | succ m ih =>
      by_cases hjm : j ≤ m
      · rw [bwdTransportMat_step_left A d i₀ z (Nat.le_succ_of_le hjm),
          bwdTransportMat_step_left A d i₀ z (Nat.succ_le_succ hjm), ih hjm, Matrix.mul_assoc]
      · have hj : j = m + 1 := by omega
        subst hj; simp [bwdTransportMat]

lemma bwdTransportMat_apply_fwd {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z v : ℕ → ℝ × ℝ}
    (hz : ∀ k, z (k + 1) = scheduleLift A d (i₀ + (k : ℤ)) (z k))
    (hv : ∀ k, v (k + 1) = matApp (scheduleLiftDeriv A d (i₀ + (k : ℤ)) (z k)) (v k))
    {j l : ℕ} (hjl : j ≤ l) :
    matApp (bwdTransportMat A d i₀ z l j) (v l) = v j := by
  induction l with
  | zero =>
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjl
      subst hj0; simp [bwdTransportMat, matApp_one_eq]
  | succ m ih =>
      by_cases hjm : j ≤ m
      · rw [bwdTransportMat_step_left A d i₀ z hjm, hv m, hz m,
          ← matApp_mul_eq, Matrix.mul_assoc, scheduleLiftInvDeriv_mul_deriv, Matrix.mul_one, ih hjm]
      · have hj : j = m + 1 := by omega
        subst hj; simp [bwdTransportMat, matApp_one_eq]

/-- **Inverse transport norm bound `(3)` (`R26` L125–129):**
`‖T_{l → j} v‖ ≤ 2 C² L^{1.002 (l - j) + 0.003 j} ‖v‖` for `0 ≤ j ≤ l ≤ n`. -/
theorem bwdTransportMat_norm_le {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z E_hat Y_hat : ℕ → ℝ × ℝ} {n : ℕ} {C L : ℝ}
    (hC : 0 ≤ C) (hL : 1 < L)
    (hz : ∀ k < n, z (k + 1) = scheduleLift A d (i₀ + (k : ℤ)) (z k))
    (hE_tr : ∀ k < n, E_hat (k + 1) = matApp (scheduleLiftDeriv A d (i₀ + (k : ℤ)) (z k)) (E_hat k))
    (hY_tr : ∀ k < n, Y_hat (k + 1) = matApp (scheduleLiftDeriv A d (i₀ + (k : ℤ)) (z k)) (Y_hat k))
    (hdet0 : det2 (E_hat 0) (Y_hat 0) = 1)
    (hY_bd : ∀ k ≤ n, norm2 (Y_hat k) ≤ C * L ^ (-(999 / 1000 : ℝ) * (k : ℝ)))
    (hE_bd : ∀ k ≤ n, norm2 (E_hat k) ≤ C * L ^ ((1002 / 1000 : ℝ) * (k : ℝ)))
    {j l : ℕ} (hjl : j ≤ l) (hln : l ≤ n) (v : ℝ × ℝ) :
    norm2 (matApp (bwdTransportMat A d i₀ z l j) v) ≤
      (2 * C ^ 2) * L ^ ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) + (3 / 1000 : ℝ) * (j : ℝ)) *
        norm2 v := by
  have hdet_k : ∀ k ≤ n, det2 (E_hat k) (Y_hat k) = 1 := by
    intro k hk; induction k with
    | zero => exact hdet0
    | succ m ih =>
        rw [hE_tr m (by omega), hY_tr m (by omega),
          det2_matApp_sl2 _ (scheduleLiftDeriv_det _ _ _ _), ih (by omega)]
  have hT_vec : ∀ (u : ℕ → ℝ × ℝ),
      (∀ k < n, u (k + 1) = matApp (scheduleLiftDeriv A d (i₀ + (k : ℤ)) (z k)) (u k)) →
      ∀ k ≤ n, j ≤ k → matApp (bwdTransportMat A d i₀ z k j) (u k) = u j := by
    intro u hu k hk hjk; induction k with
    | zero =>
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
        subst hj0; simp [bwdTransportMat, matApp_one_eq]
    | succ m ih =>
        by_cases hjm : j ≤ m
        · rw [bwdTransportMat_step_left A d i₀ z hjm, hu m (by omega),
            hz m (by omega), ← matApp_mul_eq, Matrix.mul_assoc, scheduleLiftInvDeriv_mul_deriv,
            Matrix.mul_one, ih (by omega) hjm]
        · have hj : j = m + 1 := by omega
          subst hj; simp [bwdTransportMat, matApp_one_eq]
  have hlin : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (u w : ℝ × ℝ),
      matApp M (a • u + b • w) = a • matApp M u + b • matApp M w := fun M a b u w => by
    ext <;> simp [matApp] <;> ring
  have hexp : matApp (bwdTransportMat A d i₀ z l j) v =
      det2 v (Y_hat l) • E_hat j + det2 (E_hat l) v • Y_hat j := by
    conv_lhs => rw [basis_expand_of_det2_eq_one (hdet_k l hln) v]
    rw [hlin, hT_vec E_hat hE_tr l hln hjl, hT_vec Y_hat hY_tr l hln hjl]
  rw [hexp]
  have h1 : norm2 (det2 v (Y_hat l) • E_hat j + det2 (E_hat l) v • Y_hat j) ≤
      (norm2 (E_hat j) * norm2 (Y_hat l) + norm2 (Y_hat j) * norm2 (E_hat l)) * norm2 v := by
    calc _ ≤ norm2 (det2 v (Y_hat l) • E_hat j) + norm2 (det2 (E_hat l) v • Y_hat j) := norm2_add_le _ _
      _ = |det2 v (Y_hat l)| * norm2 (E_hat j) + |det2 (E_hat l) v| * norm2 (Y_hat j) := by
          rw [norm2_smul, norm2_smul]
      _ ≤ (norm2 v * norm2 (Y_hat l)) * norm2 (E_hat j) +
          (norm2 (E_hat l) * norm2 v) * norm2 (Y_hat j) :=
          add_le_add (mul_le_mul_of_nonneg_right (abs_det2_le v (Y_hat l)) (norm2_nonneg _))
            (mul_le_mul_of_nonneg_right (abs_det2_le (E_hat l) v) (norm2_nonneg _))
      _ = _ := by ring
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hexp1 : norm2 (E_hat j) * norm2 (Y_hat l) ≤
      C ^ 2 * L ^ ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) + (3 / 1000 : ℝ) * (j : ℝ)) := by
    calc norm2 (E_hat j) * norm2 (Y_hat l)
        ≤ (C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ))) * (C * L ^ (-(999 / 1000 : ℝ) * (l : ℝ))) :=
          mul_le_mul (hE_bd j (hjl.trans hln)) (hY_bd l hln) (norm2_nonneg _) (by positivity)
      _ = C ^ 2 * (L ^ ((1002 / 1000 : ℝ) * (j : ℝ)) * L ^ (-(999 / 1000 : ℝ) * (l : ℝ))) := by ring
      _ = C ^ 2 * L ^ ((1002 / 1000 : ℝ) * (j : ℝ) + -(999 / 1000 : ℝ) * (l : ℝ)) := by
          rw [← Real.rpow_add hLpos]
      _ ≤ C ^ 2 * L ^ ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) + (3 / 1000 : ℝ) * (j : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL.le ?_) (sq_nonneg C)
          have hjlR : (j : ℝ) ≤ (l : ℝ) := by exact_mod_cast hjl
          linarith
  have hexp2 : norm2 (Y_hat j) * norm2 (E_hat l) ≤
      C ^ 2 * L ^ ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) + (3 / 1000 : ℝ) * (j : ℝ)) := by
    calc norm2 (Y_hat j) * norm2 (E_hat l)
        ≤ (C * L ^ (-(999 / 1000 : ℝ) * (j : ℝ))) * (C * L ^ ((1002 / 1000 : ℝ) * (l : ℝ))) :=
          mul_le_mul (hY_bd j (hjl.trans hln)) (hE_bd l hln) (norm2_nonneg _) (by positivity)
      _ = C ^ 2 * (L ^ (-(999 / 1000 : ℝ) * (j : ℝ)) * L ^ ((1002 / 1000 : ℝ) * (l : ℝ))) := by ring
      _ = C ^ 2 * L ^ (-(999 / 1000 : ℝ) * (j : ℝ) + (1002 / 1000 : ℝ) * (l : ℝ)) := by
          rw [← Real.rpow_add hLpos]
      _ = C ^ 2 * L ^ ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) + (3 / 1000 : ℝ) * (j : ℝ)) := by
          congr 2; ring
  calc norm2 (det2 v (Y_hat l) • E_hat j + det2 (E_hat l) v • Y_hat j)
      ≤ (norm2 (E_hat j) * norm2 (Y_hat l) + norm2 (Y_hat j) * norm2 (E_hat l)) * norm2 v := h1
    _ ≤ (C ^ 2 * L ^ ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) + (3 / 1000 : ℝ) * (j : ℝ)) +
         C ^ 2 * L ^ ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) + (3 / 1000 : ℝ) * (j : ℝ))) *
        norm2 v := mul_le_mul_of_nonneg_right (add_le_add hexp1 hexp2) (norm2_nonneg v)
    _ = _ := by ring


end SmallParameterStandardMap.R27.Step6
