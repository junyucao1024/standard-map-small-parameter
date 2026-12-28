module

public import SmallParameterStandardMap.Rigidity.R23

@[expose] public section

/-!
# Track 5 (`R09`, Stage 4c1): Past-Orbit Duhamel Bounds & Uniform Secant-Term Lipschitz Estimate

Proves the deterministic past-orbit transition-matrix, Duhamel, and termwise Lipschitz estimates
for `scheduleSecantTerm A d i₀ z₀ e₀ V₀ 0 l` along pairs `(z_t, e_t, y_t, V_t)` and
`(z_τ, e_τ, y_τ, V_τ)` satisfying uniform backward exponential frame bounds with `V_t = α • e_t`.
Exports `past_secantTerm_diff_bound`: an `l`-uniform, `τ`-uniform summable dominating bound
`|T_l(τ) - T_l(t)| / ρ ≤ C_dom * (Real.exp (-(997 / 1000) * χ_p)) ^ l`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Elementary `sin` Taylor bound, `a = 0` reduction, and `norm2` helpers -/

lemma sin_taylor1_bound (x y : ℝ) :
    |Real.sin y - Real.sin x - Real.cos x * (y - x)| ≤ (y - x) ^ 2 := by
  let g : ℝ → ℝ := fun s => Real.sin s - Real.sin x - Real.cos x * (s - x)
  have hderiv : ∀ s : ℝ, HasDerivAt g (Real.cos s - Real.cos x) s := fun s => by
    have h1 : HasDerivAt (fun t => Real.sin t - Real.sin x) (Real.cos s) s :=
      (Real.hasDerivAt_sin s).sub_const (Real.sin x)
    have h2 : HasDerivAt (fun t => Real.cos x * (t - x)) (Real.cos x * 1) s :=
      ((hasDerivAt_id s).sub_const x).const_mul (Real.cos x)
    have h3 : HasDerivAt (fun t => (Real.sin t - Real.sin x) - Real.cos x * (t - x)) (Real.cos s - Real.cos x * 1) s :=
      h1.sub h2
    simpa only [mul_one] using h3
  have hbound : ∀ s ∈ segment ℝ x y, ‖Real.cos s - Real.cos x‖ ≤ |y - x| := by
    intro s hs
    rw [Real.norm_eq_abs]
    have hcos : |Real.cos s - Real.cos x| ≤ |s - x| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul s x
    rw [segment_eq_image] at hs
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hs
    have hsub : (1 - θ) • x + θ • y - x = θ * (y - x) := by simp [smul_eq_mul]; ring
    rw [hsub, abs_mul, abs_of_nonneg hθ0] at hcos
    exact hcos.trans (mul_le_of_le_one_left (abs_nonneg _) hθ1)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun s => Real.cos s - Real.cos x) (s := segment ℝ x y) (C := |y - x|)
    (fun s _ => (hderiv s).hasDerivWithinAt) hbound (convex_segment x y)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hgx : g x = 0 := by simp [g]
  rw [hgx, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  simpa only [sq, abs_mul_abs_self] using hmv

lemma scheduleVarPast_zero_eq_vecPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z₀ V₀ : ℝ × ℝ) (k : ℕ) :
    scheduleVarPast A d i₀ z₀ V₀ 0 k = scheduleVecPast A d i₀ z₀ V₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scheduleVarPast, scheduleVecPast, zero_mul, Prod.mk_zero_zero, sub_zero, ih]

lemma scheduleSecantTerm_zero_eq (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z₀ e₀ V₀ : ℝ × ℝ) (k : ℕ) :
    scheduleSecantTerm A d i₀ z₀ e₀ V₀ 0 k =
      A * d.entry (i₀ + -((k + 1 : ℕ) : ℤ)).natAbs *
        Real.sin (scheduleLiftPast A d i₀ (k + 1) z₀).1 *
        (scheduleVecPast A d i₀ z₀ e₀ k).2 *
        (scheduleVecPast A d i₀ z₀ e₀ (k + 1)).1 *
        (scheduleVecPast A d i₀ z₀ V₀ (k + 1)).1 := by
  unfold scheduleSecantTerm scheduleLiftDeriv2 det2; dsimp only
  rw [scheduleVarPast_zero_eq_vecPast]
  have hz : scheduleTwoSidedOrb A d i₀ z₀ (-((k + 1 : ℕ) : ℤ)) =
      scheduleLiftPast A d i₀ (k + 1) z₀ := rfl
  rw [hz]; simp only [zero_mul, Prod.mk_zero_zero, add_zero]; ring

private lemma abs_fst_le_norm2 (v : ℝ × ℝ) : |v.1| ≤ norm2 v := by
  unfold norm2 normSq2
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg v.2])

private lemma abs_snd_le_norm2 (v : ℝ × ℝ) : |v.2| ≤ norm2 v := by
  unfold norm2 normSq2
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg v.1])

private lemma abs_det2_le_norm2 (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have hnn : 0 ≤ norm2 u * norm2 v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((det2 u v) ^ 2)
      ≤ Real.sqrt (normSq2 u * normSq2 v) := Real.sqrt_le_sqrt hsq
    _ = norm2 u * norm2 v := Real.sqrt_mul (by unfold normSq2; positivity) _

private lemma norm2_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    norm2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm2 (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [norm2, normSq2]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (norm2_add_le _ _).trans (add_le_add le_rfl ih)

private lemma geom_partial_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, q ^ m ≤ (1 - q)⁻¹ := by
  have hne : q ≠ 1 := hq1.ne
  rw [geom_sum_eq hne]
  have h1 : 0 < 1 - q := sub_pos.mpr hq1
  rw [show (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) by
    have : q - 1 = -(1 - q) := by ring
    rw [this, div_neg]; ring]
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr h1.le) (by linarith [pow_nonneg hq0 n])

/-! ### 2. Backward transition matrices `pastStepProd`, Duhamel identity, and hyperbolic norm bound -/

private def pastInvMat (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) (m : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (scheduleLiftDeriv A d (i₀ + -((m + 1 : ℕ) : ℤ))
    (scheduleTwoSidedOrb A d i₀ z₀ (-((m + 1 : ℕ) : ℤ))))⁻¹

private def pastStepProd (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) (m : ℕ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => pastInvMat A d i₀ z₀ (m + k) * pastStepProd A d i₀ z₀ m k

private lemma pastStepProd_vecPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ v₀ : ℝ × ℝ)
    (m k : ℕ) :
    matApp (pastStepProd A d i₀ z₀ m k) (scheduleVecPast A d i₀ z₀ v₀ m) =
      scheduleVecPast A d i₀ z₀ v₀ (m + k) := by
  induction k with
  | zero => simp [pastStepProd, matApp]
  | succ k ih =>
    rw [pastStepProd, matApp_mul, ih, show m + (k + 1) = (m + k) + 1 by omega]
    rfl

private lemma past_duhamel_eq (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ)
    (u f : ℕ → ℝ × ℝ)
    (hrec : ∀ m : ℕ, u (m + 1) = matApp (pastInvMat A d i₀ z₀ m) (u m) + f m) (j : ℕ) :
    u j = matApp (pastStepProd A d i₀ z₀ 0 j) (u 0) +
      ∑ m ∈ Finset.range j, matApp (pastStepProd A d i₀ z₀ (m + 1) (j - (m + 1))) (f m) := by
  induction j with
  | zero => simp [pastStepProd, matApp]
  | succ j ih =>
    rw [hrec j, ih, Finset.sum_range_succ]
    have hM_add : ∀ a b : ℝ × ℝ, matApp (pastInvMat A d i₀ z₀ j) (a + b) =
        matApp (pastInvMat A d i₀ z₀ j) a + matApp (pastInvMat A d i₀ z₀ j) b := fun a b => by
      apply Prod.ext <;> (simp [matApp]; ring)
    have hM_sum : ∀ (s : Finset ℕ) (g : ℕ → ℝ × ℝ),
        matApp (pastInvMat A d i₀ z₀ j) (∑ m ∈ s, g m) =
        ∑ m ∈ s, matApp (pastInvMat A d i₀ z₀ j) (g m) := fun s g => by
      induction s using Finset.cons_induction with
      | empty => simp [matApp]
      | cons a s ha ihs => rw [Finset.sum_cons, Finset.sum_cons, hM_add, ihs]
    rw [hM_add, hM_sum, ← matApp_mul]
    have h0 : pastInvMat A d i₀ z₀ j * pastStepProd A d i₀ z₀ 0 j =
        pastStepProd A d i₀ z₀ 0 (j + 1) := by
      simp only [pastStepProd, zero_add]
    rw [h0, Nat.sub_self, show matApp (pastStepProd A d i₀ z₀ (j + 1) 0) (f j) = f j by
      simp [pastStepProd, matApp]]
    have hsum_eq : ∑ m ∈ Finset.range j,
          matApp (pastInvMat A d i₀ z₀ j) (matApp (pastStepProd A d i₀ z₀ (m + 1) (j - (m + 1))) (f m)) =
        ∑ m ∈ Finset.range j,
          matApp (pastStepProd A d i₀ z₀ (m + 1) (j + 1 - (m + 1))) (f m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmj : m + 1 ≤ j := Finset.mem_range.mp hm
      rw [← matApp_mul]
      have hsub : j + 1 - (m + 1) = (j - (m + 1)) + 1 := by omega
      have hidx : (m + 1) + (j - (m + 1)) = j := by omega
      rw [hsub, pastStepProd, hidx]
    rw [hsum_eq]; abel

private lemma pastStepProd_norm_bound {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ e₀ y₀ : ℝ × ℝ}
    {d_B χ_p K_p : ℝ} (hχ : 0 < χ_p) (hKp : 0 ≤ K_p)
    (hbr : d_B * det2 e₀ y₀ = 1)
    (he_bd : ∀ k : ℕ, norm2 (scheduleVecPast A d i₀ z₀ e₀ k) ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (k : ℝ)))
    (hy_bd : ∀ k : ℕ, norm2 (scheduleVecPast A d i₀ z₀ y₀ k) ≤ K_p * Real.exp ((1001 / 1000) * χ_p * (k : ℝ)))
    {m j : ℕ} (hmj : m ≤ j) (w : ℝ × ℝ) :
    norm2 (matApp (pastStepProd A d i₀ z₀ m (j - m)) w) ≤
      (2 * |d_B| * K_p ^ 2) * norm2 w *
        Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ)) := by
  set e_m := scheduleVecPast A d i₀ z₀ e₀ m
  set y_m := scheduleVecPast A d i₀ z₀ y₀ m
  have hdet_m : d_B * det2 e_m y_m = 1 := by
    have hall : ∀ k : ℕ, d_B * det2 (scheduleVecPast A d i₀ z₀ e₀ k) (scheduleVecPast A d i₀ z₀ y₀ k) = 1 := by
      intro k; induction k with
      | zero => exact hbr
      | succ k ih =>
        dsimp only [scheduleVecPast]
        rw [det2_matApp, det_inv_of_det_ne_zero (by rw [det_scheduleLiftDeriv]; exact one_ne_zero),
          det_scheduleLiftDeriv, inv_one, one_mul]; exact ih
    exact hall m
  have hcramer : w = (d_B * det2 w y_m) • e_m + (d_B * det2 e_m w) • y_m := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2] at hdet_m ⊢
      linear_combination -w.1 * hdet_m
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, det2] at hdet_m ⊢
      linear_combination -w.2 * hdet_m
  set Φ := pastStepProd A d i₀ z₀ m (j - m)
  have hΦ_e : matApp Φ e_m = scheduleVecPast A d i₀ z₀ e₀ j := by
    have h := pastStepProd_vecPast A d i₀ z₀ e₀ m (j - m)
    rwa [Nat.add_sub_of_le hmj] at h
  have hΦ_y : matApp Φ y_m = scheduleVecPast A d i₀ z₀ y₀ j := by
    have h := pastStepProd_vecPast A d i₀ z₀ y₀ m (j - m)
    rwa [Nat.add_sub_of_le hmj] at h
  have hΦ_w : matApp Φ w =
      (d_B * det2 w y_m) • scheduleVecPast A d i₀ z₀ e₀ j +
      (d_B * det2 e_m w) • scheduleVecPast A d i₀ z₀ y₀ j := by
    conv_lhs => rw [hcramer]
    have hlin : ∀ (a b : ℝ) (u v : ℝ × ℝ), matApp Φ (a • u + b • v) = a • matApp Φ u + b • matApp Φ v :=
      fun a b u v => by apply Prod.ext <;> (simp [matApp]; ring)
    rw [hlin, hΦ_e, hΦ_y]
  rw [hΦ_w]
  have hnorm_w : 0 ≤ norm2 w := Real.sqrt_nonneg _
  have h1 : norm2 ((d_B * det2 w y_m) • scheduleVecPast A d i₀ z₀ e₀ j) ≤
      (|d_B| * K_p ^ 2) * norm2 w *
        Real.exp ((1001 / 1000) * χ_p * (m : ℝ) - (999 / 1000) * χ_p * (j : ℝ)) := by
    rw [norm2_smul, abs_mul]
    have ha : |det2 w y_m| ≤ norm2 w * (K_p * Real.exp ((1001 / 1000) * χ_p * (m : ℝ))) :=
      (abs_det2_le_norm2 w y_m).trans (mul_le_mul_of_nonneg_left (hy_bd m) hnorm_w)
    have hb := he_bd j
    calc |d_B| * |det2 w y_m| * norm2 (scheduleVecPast A d i₀ z₀ e₀ j)
        ≤ |d_B| * (norm2 w * (K_p * Real.exp ((1001 / 1000) * χ_p * (m : ℝ)))) *
            (K_p * Real.exp (-(999 / 1000) * χ_p * (j : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hb (Real.sqrt_nonneg _)
            (mul_nonneg (abs_nonneg _) (mul_nonneg hnorm_w (mul_nonneg hKp (Real.exp_nonneg _))))
      _ = (|d_B| * K_p ^ 2) * norm2 w *
            (Real.exp ((1001 / 1000) * χ_p * (m : ℝ)) * Real.exp (-(999 / 1000) * χ_p * (j : ℝ))) := by ring
      _ = (|d_B| * K_p ^ 2) * norm2 w *
            Real.exp ((1001 / 1000) * χ_p * (m : ℝ) - (999 / 1000) * χ_p * (j : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
  have h2 : norm2 ((d_B * det2 e_m w) • scheduleVecPast A d i₀ z₀ y₀ j) ≤
      (|d_B| * K_p ^ 2) * norm2 w *
        Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ)) := by
    rw [norm2_smul, abs_mul]
    have ha : |det2 e_m w| ≤ (K_p * Real.exp (-(999 / 1000) * χ_p * (m : ℝ))) * norm2 w :=
      (abs_det2_le_norm2 e_m w).trans (mul_le_mul_of_nonneg_right (he_bd m) hnorm_w)
    have hb := hy_bd j
    calc |d_B| * |det2 e_m w| * norm2 (scheduleVecPast A d i₀ z₀ y₀ j)
        ≤ |d_B| * ((K_p * Real.exp (-(999 / 1000) * χ_p * (m : ℝ))) * norm2 w) *
            (K_p * Real.exp ((1001 / 1000) * χ_p * (j : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hb (Real.sqrt_nonneg _)
            (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hKp (Real.exp_nonneg _)) hnorm_w))
      _ = (|d_B| * K_p ^ 2) * norm2 w *
            (Real.exp (-(999 / 1000) * χ_p * (m : ℝ)) * Real.exp ((1001 / 1000) * χ_p * (j : ℝ))) := by ring
      _ = (|d_B| * K_p ^ 2) * norm2 w *
            Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hmj_r : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hmj
  have hexp_le : Real.exp ((1001 / 1000) * χ_p * (m : ℝ) - (999 / 1000) * χ_p * (j : ℝ)) ≤
      Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hχ, hmj_r])
  have h1' : norm2 ((d_B * det2 w y_m) • scheduleVecPast A d i₀ z₀ e₀ j) ≤
      (|d_B| * K_p ^ 2) * norm2 w *
        Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ)) :=
    h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  exact (norm2_add_le _ _).trans ((add_le_add h1' h2).trans_eq (by ring))

/-! ### 3. Perturbed past-orbit and tangent-vector Duhamel bounds (Case 1: `ρ ≤ δ₀ exp (-1.05 χ_p l)`) -/

private lemma past_orbit_diff_step (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_t z_τ : ℝ × ℝ) (m : ℕ) :
    let z_tm := scheduleLiftPast A d i₀ m z_t
    let z_τm := scheduleLiftPast A d i₀ m z_τ
    let c_m := d.entry (i₀ + -((m + 1 : ℕ) : ℤ)).natAbs
    scheduleLiftPast A d i₀ (m + 1) z_τ - scheduleLiftPast A d i₀ (m + 1) z_t =
      matApp (pastInvMat A d i₀ z_t m) (z_τm - z_tm) +
        (0, A * c_m * (Real.sin z_τm.2 - Real.sin z_tm.2 - Real.cos z_tm.2 * (z_τm.2 - z_tm.2))) := by
  intro z_tm z_τm c_m
  have hsub : i₀ - ((m + 1 : ℕ) : ℤ) = i₀ + -((m + 1 : ℕ) : ℤ) := sub_eq_add_neg _ _
  have hzfst : (scheduleTwoSidedOrb A d i₀ z_t (-((m + 1 : ℕ) : ℤ))).1 = z_tm.2 := rfl
  unfold pastInvMat
  rw [Matrix.inv_def, det_scheduleLiftDeriv, Ring.inverse_one, one_smul]
  simp only [scheduleLiftPast, scheduleLiftInv, hsub, Matrix.adjugate_fin_two, scheduleLiftDeriv, matApp, hzfst]
  apply Prod.ext
  · simp [z_tm, z_τm, c_m]
  · simp [z_tm, z_τm, c_m]; ring

private lemma past_vec_diff_step (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z_t z_τ u_t u_τ : ℝ × ℝ) (m : ℕ) :
    let z_tm := scheduleLiftPast A d i₀ m z_t
    let z_τm := scheduleLiftPast A d i₀ m z_τ
    let u_tm := scheduleVecPast A d i₀ z_t u_t m
    let u_τm := scheduleVecPast A d i₀ z_τ u_τ m
    let c_m := d.entry (i₀ + -((m + 1 : ℕ) : ℤ)).natAbs
    scheduleVecPast A d i₀ z_τ u_τ (m + 1) - scheduleVecPast A d i₀ z_t u_t (m + 1) =
      matApp (pastInvMat A d i₀ z_t m) (u_τm - u_tm) +
        (0, A * c_m * (Real.cos z_τm.2 - Real.cos z_tm.2) * u_τm.2) := by
  intro z_tm z_τm u_tm u_τm c_m
  have hzfst_t : (scheduleTwoSidedOrb A d i₀ z_t (-((m + 1 : ℕ) : ℤ))).1 = z_tm.2 := rfl
  have hzfst_τ : (scheduleTwoSidedOrb A d i₀ z_τ (-((m + 1 : ℕ) : ℤ))).1 = z_τm.2 := rfl
  dsimp only [scheduleVecPast, pastInvMat]
  rw [Matrix.inv_def, det_scheduleLiftDeriv, Ring.inverse_one, one_smul,
      Matrix.inv_def, det_scheduleLiftDeriv, Ring.inverse_one, one_smul]
  simp only [Matrix.adjugate_fin_two, scheduleLiftDeriv, matApp, hzfst_t, hzfst_τ]
  apply Prod.ext
  · simp [u_tm, u_τm, c_m]
  · simp [u_tm, u_τm, c_m]; ring

private lemma past_orbit_head_bound {A : ℝ} (hA : 0 < A) {d : SineSchedule} {i₀ : ℤ}
    {z_t e_t y_t z_τ : ℝ × ℝ} {d_B χ_p K_p C_Γ ρ : ℝ}
    (hχ : 0 < χ_p) (hKp : 0 ≤ K_p) (hCΓ : 0 ≤ C_Γ) (hρ : 0 < ρ)
    (hbr : d_B * det2 e_t y_t = 1)
    (he_bd : ∀ k : ℕ, norm2 (scheduleVecPast A d i₀ z_t e_t k) ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (k : ℝ)))
    (hy_bd : ∀ k : ℕ, norm2 (scheduleVecPast A d i₀ z_t y_t k) ≤ K_p * Real.exp ((1001 / 1000) * χ_p * (k : ℝ)))
    (hz0 : norm2 (z_τ - z_t) ≤ C_Γ * ρ)
    {l : ℕ}
    (hsmall : ρ ≤ (1 + 2 * (2 * |d_B| * K_p ^ 2) * (A * schedEntryMax d) *
        (2 * (2 * |d_B| * K_p ^ 2) * (C_Γ + 1)) * (1 - Real.exp (-(47 / 1000) * χ_p))⁻¹)⁻¹ *
        Real.exp (-(105 / 100) * χ_p * (l : ℝ))) :
    ∀ j : ℕ, j ≤ l + 1 →
      norm2 (scheduleLiftPast A d i₀ j z_τ - scheduleLiftPast A d i₀ j z_t) ≤
        (2 * (2 * |d_B| * K_p ^ 2) * (C_Γ + 1)) * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) := by
  set C_Φ := 2 * |d_B| * K_p ^ 2
  set C_z := 2 * C_Φ * (C_Γ + 1)
  set d_max := schedEntryMax d
  set q := Real.exp (-(47 / 1000) * χ_p)
  have hCΦ_nn : 0 ≤ C_Φ := by positivity
  have hCz_nn : 0 ≤ C_z := by positivity
  have hd_pos : 0 < d_max := lt_of_lt_of_le zero_lt_one (one_le_schedEntryMax d)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχ])
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  set denom := 1 + 2 * C_Φ * (A * d_max) * C_z * (1 - q)⁻¹
  have hdenom_pos : 0 < denom := by positivity
  set δ₀ := denom⁻¹
  have hδ0_pos : 0 < δ₀ := inv_pos.mpr hdenom_pos
  have hδ_contr : C_Φ * (A * d_max) * C_z * δ₀ * (1 - q)⁻¹ ≤ 1 / 2 := by
    have hmul : 2 * C_Φ * (A * d_max) * C_z * (1 - q)⁻¹ ≤ denom := by
      dsimp only [denom]; linarith
    have h1 := mul_le_mul_of_nonneg_right hmul hδ0_pos.le
    rw [show denom * δ₀ = 1 from mul_inv_cancel₀ hdenom_pos.ne'] at h1
    linarith only [h1]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    let u : ℕ → ℝ × ℝ := fun m => scheduleLiftPast A d i₀ m z_τ - scheduleLiftPast A d i₀ m z_t
    let f : ℕ → ℝ × ℝ := fun m =>
      let z_tm := scheduleLiftPast A d i₀ m z_t
      let z_τm := scheduleLiftPast A d i₀ m z_τ
      let c_m := d.entry (i₀ + -((m + 1 : ℕ) : ℤ)).natAbs
      (0, A * c_m * (Real.sin z_τm.2 - Real.sin z_tm.2 - Real.cos z_tm.2 * (z_τm.2 - z_tm.2)))
    have hduh := past_duhamel_eq A d i₀ z_t u f (fun m => past_orbit_diff_step A d i₀ z_t z_τ m) j
    have hfirst : norm2 (matApp (pastStepProd A d i₀ z_t 0 j) (u 0)) ≤
        (C_z / 2) * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) := by
      have hΦ := pastStepProd_norm_bound hχ hKp hbr he_bd hy_bd (Nat.zero_le j) (u 0)
      simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, sub_zero] at hΦ
      have hu0 : norm2 (u 0) ≤ (C_Γ + 1) * ρ := hz0.trans (by nlinarith only [hρ])
      calc norm2 (matApp (pastStepProd A d i₀ z_t 0 j) (u 0))
          ≤ C_Φ * ((C_Γ + 1) * ρ) * Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) :=
            hΦ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu0 hCΦ_nn) (Real.exp_nonneg _))
        _ = (C_z / 2) * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) := by dsimp only [C_z]; ring
    have hterm : ∀ m ∈ Finset.range j,
        norm2 (matApp (pastStepProd A d i₀ z_t (m + 1) (j - (m + 1))) (f m)) ≤
          (C_Φ * (A * d_max) * C_z * δ₀) * C_z * ρ *
            Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * q ^ m := by
      intro m hm
      have hmj : m < j := Finset.mem_range.mp hm
      have hm1j : m + 1 ≤ j := hmj
      have hml : m ≤ l := by omega
      have hΦ := pastStepProd_norm_bound hχ hKp hbr he_bd hy_bd hm1j (f m)
      have hfm : norm2 (f m) ≤ (A * d_max) * (norm2 (u m)) ^ 2 := by
        dsimp only [f, norm2, normSq2]
        rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_mul, abs_mul, abs_of_pos hA]
        have hc : |d.entry (i₀ + -((m + 1 : ℕ) : ℤ)).natAbs| ≤ d_max := abs_entry_le_schedEntryMax d _
        have hsin := sin_taylor1_bound (scheduleLiftPast A d i₀ m z_t).2 (scheduleLiftPast A d i₀ m z_τ).2
        have hsq : ((scheduleLiftPast A d i₀ m z_τ).2 - (scheduleLiftPast A d i₀ m z_t).2) ^ 2 ≤ (norm2 (u m)) ^ 2 := by
          have habs := abs_snd_le_norm2 (u m)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc A * |d.entry (i₀ + -((m + 1 : ℕ) : ℤ)).natAbs| *
              |Real.sin (scheduleLiftPast A d i₀ m z_τ).2 - Real.sin (scheduleLiftPast A d i₀ m z_t).2 -
                Real.cos (scheduleLiftPast A d i₀ m z_t).2 * ((scheduleLiftPast A d i₀ m z_τ).2 - (scheduleLiftPast A d i₀ m z_t).2)|
            ≤ (A * d_max) * ((scheduleLiftPast A d i₀ m z_τ).2 - (scheduleLiftPast A d i₀ m z_t).2) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hc hA.le) hsin (abs_nonneg _) (by positivity)
          _ ≤ (A * d_max) * (norm2 (u m)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      have hum := ih m hmj (by omega)
      have hρ_m : ρ ≤ δ₀ * Real.exp (-(105 / 100) * χ_p * (m : ℝ)) := by
        refine hsmall.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hδ0_pos.le)
        have hml_r : (m : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hml
        nlinarith only [hχ, hml_r]
      have hum_sq : (norm2 (u m)) ^ 2 ≤ C_z ^ 2 * δ₀ * ρ * Real.exp ((952 / 1000) * χ_p * (m : ℝ)) := by
        have hsq1 : (norm2 (u m)) ^ 2 ≤ (C_z * ρ * Real.exp ((1001 / 1000) * χ_p * (m : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hum 2
        have hsq2 : (C_z * ρ * Real.exp ((1001 / 1000) * χ_p * (m : ℝ))) ^ 2 =
            C_z ^ 2 * ρ * (ρ * Real.exp ((2002 / 1000) * χ_p * (m : ℝ))) := by
          rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf
        rw [hsq2] at hsq1
        have hmul_ρ : ρ * Real.exp ((2002 / 1000) * χ_p * (m : ℝ)) ≤
            δ₀ * Real.exp ((952 / 1000) * χ_p * (m : ℝ)) := by
          calc ρ * Real.exp ((2002 / 1000) * χ_p * (m : ℝ))
              ≤ (δ₀ * Real.exp (-(105 / 100) * χ_p * (m : ℝ))) * Real.exp ((2002 / 1000) * χ_p * (m : ℝ)) :=
                mul_le_mul_of_nonneg_right hρ_m (Real.exp_nonneg _)
            _ = δ₀ * Real.exp ((952 / 1000) * χ_p * (m : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        exact hsq1.trans ((mul_le_mul_of_nonneg_left hmul_ρ (by positivity)).trans_eq (by ring))
      have hexp_m : Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * ((m + 1 : ℕ) : ℝ)) ≤
          Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ)) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith only [hχ])
      have hqm : Real.exp ((952 / 1000) * χ_p * (m : ℝ)) *
          Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ)) =
          Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * q ^ m := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
      calc norm2 (matApp (pastStepProd A d i₀ z_t (m + 1) (j - (m + 1))) (f m))
          ≤ C_Φ * ((A * d_max) * (C_z ^ 2 * δ₀ * ρ * Real.exp ((952 / 1000) * χ_p * (m : ℝ)))) *
              Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ)) :=
            hΦ.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hfm.trans (mul_le_mul_of_nonneg_left hum_sq (by positivity))) hCΦ_nn)
              hexp_m (Real.exp_nonneg _) (by positivity))
        _ = (C_Φ * (A * d_max) * C_z * δ₀) * C_z * ρ *
              (Real.exp ((952 / 1000) * χ_p * (m : ℝ)) *
                Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ))) := by ring
        _ = (C_Φ * (A * d_max) * C_z * δ₀) * C_z * ρ *
              Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * q ^ m := by rw [hqm]; ring
    have hsum_bd : norm2 (∑ m ∈ Finset.range j, matApp (pastStepProd A d i₀ z_t (m + 1) (j - (m + 1))) (f m)) ≤
        (C_z / 2) * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) := by
      calc norm2 (∑ m ∈ Finset.range j, matApp (pastStepProd A d i₀ z_t (m + 1) (j - (m + 1))) (f m))
          ≤ ∑ m ∈ Finset.range j, norm2 (matApp (pastStepProd A d i₀ z_t (m + 1) (j - (m + 1))) (f m)) :=
            norm2_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range j, ((C_Φ * (A * d_max) * C_z * δ₀) * C_z * ρ *
              Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * q ^ m) :=
            Finset.sum_le_sum hterm
        _ = (C_Φ * (A * d_max) * C_z * δ₀) * C_z * ρ *
              Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * (∑ m ∈ Finset.range j, q ^ m) := by
            rw [← Finset.mul_sum]
        _ ≤ (C_Φ * (A * d_max) * C_z * δ₀) * C_z * ρ *
              Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * (1 - q)⁻¹ :=
            mul_le_mul_of_nonneg_left (geom_partial_sum_le hq0 hq1 j) (by positivity)
        _ = (C_Φ * (A * d_max) * C_z * δ₀ * (1 - q)⁻¹) * (C_z * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ))) := by ring
        _ ≤ (1 / 2) * (C_z * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ))) :=
            mul_le_mul_of_nonneg_right hδ_contr (by positivity)
        _ = (C_z / 2) * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) := by ring
    change norm2 (u j) ≤ C_z * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ))
    rw [hduh]
    exact (norm2_add_le _ _).trans ((add_le_add hfirst hsum_bd).trans_eq (by ring))

/-- General Duhamel head bound for `scheduleVecPast ... z_τ u_τ j - scheduleVecPast ... z_t u_t j`
when `norm2 (u_τ m) ≤ C_u0 * exp (-(49 / 1000) * χ_p * m)` for `m ≤ l`. -/
private lemma past_vec_head_bound {A : ℝ} (hA : 0 < A) {d : SineSchedule} {i₀ : ℤ}
    {z_t e_t y_t z_τ u_t u_τ : ℝ × ℝ} {d_B χ_p K_p C_z C_uL C_u0 ρ : ℝ}
    (hχ : 0 < χ_p) (hKp : 0 ≤ K_p) (hCz : 0 ≤ C_z) (_hCuL : 0 ≤ C_uL) (hCu0 : 0 ≤ C_u0) (hρ : 0 < ρ)
    (hbr : d_B * det2 e_t y_t = 1)
    (he_bd : ∀ k : ℕ, norm2 (scheduleVecPast A d i₀ z_t e_t k) ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (k : ℝ)))
    (hy_bd : ∀ k : ℕ, norm2 (scheduleVecPast A d i₀ z_t y_t k) ≤ K_p * Real.exp ((1001 / 1000) * χ_p * (k : ℝ)))
    (hu0 : norm2 (u_τ - u_t) ≤ C_uL * ρ)
    {l : ℕ}
    (hz_bd : ∀ m : ℕ, m ≤ l →
      norm2 (scheduleLiftPast A d i₀ m z_τ - scheduleLiftPast A d i₀ m z_t) ≤
        C_z * ρ * Real.exp ((1001 / 1000) * χ_p * (m : ℝ)))
    (hu_bd : ∀ m : ℕ, m ≤ l →
      norm2 (scheduleVecPast A d i₀ z_τ u_τ m) ≤ C_u0 * Real.exp (-(49 / 1000) * χ_p * (m : ℝ)))
    {j : ℕ} (hj : j ≤ l + 1) :
    norm2 (scheduleVecPast A d i₀ z_τ u_τ j - scheduleVecPast A d i₀ z_t u_t j) ≤
      (2 * |d_B| * K_p ^ 2) * (C_uL + A * schedEntryMax d * C_z * C_u0 * (1 - Real.exp (-(47 / 1000) * χ_p))⁻¹) *
        ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) := by
  set C_Φ := 2 * |d_B| * K_p ^ 2
  set d_max := schedEntryMax d
  set q := Real.exp (-(47 / 1000) * χ_p)
  have hCΦ_nn : 0 ≤ C_Φ := by positivity
  have hd_pos : 0 < d_max := lt_of_lt_of_le zero_lt_one (one_le_schedEntryMax d)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχ])
  let u : ℕ → ℝ × ℝ := fun m => scheduleVecPast A d i₀ z_τ u_τ m - scheduleVecPast A d i₀ z_t u_t m
  let f : ℕ → ℝ × ℝ := fun m =>
    let z_tm := scheduleLiftPast A d i₀ m z_t
    let z_τm := scheduleLiftPast A d i₀ m z_τ
    let c_m := d.entry (i₀ + -((m + 1 : ℕ) : ℤ)).natAbs
    (0, A * c_m * (Real.cos z_τm.2 - Real.cos z_tm.2) * (scheduleVecPast A d i₀ z_τ u_τ m).2)
  have hduh := past_duhamel_eq A d i₀ z_t u f (fun m => past_vec_diff_step A d i₀ z_t z_τ u_t u_τ m) j
  have hfirst : norm2 (matApp (pastStepProd A d i₀ z_t 0 j) (u 0)) ≤
      C_Φ * C_uL * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) := by
    have hΦ := pastStepProd_norm_bound hχ hKp hbr he_bd hy_bd (Nat.zero_le j) (u 0)
    simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, sub_zero] at hΦ
    exact hΦ.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu0 hCΦ_nn) (Real.exp_nonneg _)).trans_eq (by ring))
  have hterm : ∀ m ∈ Finset.range j,
      norm2 (matApp (pastStepProd A d i₀ z_t (m + 1) (j - (m + 1))) (f m)) ≤
        C_Φ * (A * d_max * C_z * C_u0) * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * q ^ m := by
    intro m hm
    have hmj : m < j := Finset.mem_range.mp hm
    have hml : m ≤ l := by omega
    have hΦ := pastStepProd_norm_bound hχ hKp hbr he_bd hy_bd hmj (f m)
    have hfm : norm2 (f m) ≤ (A * d_max * C_z * C_u0) * ρ * Real.exp ((952 / 1000) * χ_p * (m : ℝ)) := by
      dsimp only [f, norm2, normSq2]
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hA]
      have hc : |d.entry (i₀ + -((m + 1 : ℕ) : ℤ)).natAbs| ≤ d_max := abs_entry_le_schedEntryMax d _
      have hcos : |Real.cos (scheduleLiftPast A d i₀ m z_τ).2 - Real.cos (scheduleLiftPast A d i₀ m z_t).2| ≤
          C_z * ρ * Real.exp ((1001 / 1000) * χ_p * (m : ℝ)) := by
        have h1 : |Real.cos (scheduleLiftPast A d i₀ m z_τ).2 - Real.cos (scheduleLiftPast A d i₀ m z_t).2| ≤
            |(scheduleLiftPast A d i₀ m z_τ).2 - (scheduleLiftPast A d i₀ m z_t).2| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul _ _
        exact h1.trans ((abs_snd_le_norm2 (scheduleLiftPast A d i₀ m z_τ - scheduleLiftPast A d i₀ m z_t)).trans (hz_bd m hml))
      have hu2 : |(scheduleVecPast A d i₀ z_τ u_τ m).2| ≤ C_u0 * Real.exp (-(49 / 1000) * χ_p * (m : ℝ)) :=
        (abs_snd_le_norm2 _).trans (hu_bd m hml)
      calc A * |d.entry (i₀ + -((m + 1 : ℕ) : ℤ)).natAbs| *
            |Real.cos (scheduleLiftPast A d i₀ m z_τ).2 - Real.cos (scheduleLiftPast A d i₀ m z_t).2| *
            |(scheduleVecPast A d i₀ z_τ u_τ m).2|
          ≤ (A * d_max) * (C_z * ρ * Real.exp ((1001 / 1000) * χ_p * (m : ℝ))) *
              (C_u0 * Real.exp (-(49 / 1000) * χ_p * (m : ℝ))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc hA.le) hcos (abs_nonneg _) (by positivity))
              hu2 (abs_nonneg _) (by positivity)
        _ = (A * d_max * C_z * C_u0) * ρ *
              (Real.exp ((1001 / 1000) * χ_p * (m : ℝ)) * Real.exp (-(49 / 1000) * χ_p * (m : ℝ))) := by ring
        _ = (A * d_max * C_z * C_u0) * ρ * Real.exp ((952 / 1000) * χ_p * (m : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    have hexp_m : Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * ((m + 1 : ℕ) : ℝ)) ≤
        Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by push_cast; nlinarith only [hχ])
    have hqm : Real.exp ((952 / 1000) * χ_p * (m : ℝ)) *
        Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ)) =
        Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * q ^ m := by
      rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    calc norm2 (matApp (pastStepProd A d i₀ z_t (m + 1) (j - (m + 1))) (f m))
        ≤ C_Φ * ((A * d_max * C_z * C_u0) * ρ * Real.exp ((952 / 1000) * χ_p * (m : ℝ))) *
            Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ)) :=
          hΦ.trans (mul_le_mul (mul_le_mul_of_nonneg_left hfm hCΦ_nn) hexp_m (Real.exp_nonneg _) (by positivity))
      _ = C_Φ * (A * d_max * C_z * C_u0) * ρ *
            (Real.exp ((952 / 1000) * χ_p * (m : ℝ)) *
              Real.exp ((1001 / 1000) * χ_p * (j : ℝ) - (999 / 1000) * χ_p * (m : ℝ))) := by ring
      _ = C_Φ * (A * d_max * C_z * C_u0) * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * q ^ m := by
          rw [hqm]; ring
  change norm2 (u j) ≤ _
  rw [hduh]
  have hsum_bd : norm2 (∑ m ∈ Finset.range j, matApp (pastStepProd A d i₀ z_t (m + 1) (j - (m + 1))) (f m)) ≤
      C_Φ * (A * d_max * C_z * C_u0) * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * (1 - q)⁻¹ := by
    calc norm2 (∑ m ∈ Finset.range j, matApp (pastStepProd A d i₀ z_t (m + 1) (j - (m + 1))) (f m))
        ≤ ∑ m ∈ Finset.range j, norm2 (matApp (pastStepProd A d i₀ z_t (m + 1) (j - (m + 1))) (f m)) :=
          norm2_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range j, (C_Φ * (A * d_max * C_z * C_u0) * ρ *
            Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * q ^ m) :=
          Finset.sum_le_sum hterm
      _ = C_Φ * (A * d_max * C_z * C_u0) * ρ *
            Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * (∑ m ∈ Finset.range j, q ^ m) := by
          rw [← Finset.mul_sum]
      _ ≤ C_Φ * (A * d_max * C_z * C_u0) * ρ *
            Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_partial_sum_le hq0 hq1 j) (by positivity)
  exact (norm2_add_le _ _).trans ((add_le_add hfirst hsum_bd).trans_eq (by ring))

/-! ### 4. Main Stage 4c1 theorem: uniform summable dominating bound for `(T_l(τ) - T_l(t)) / ρ` -/

/-- Explicit dominating constant for `past_secantTerm_diff_bound` (depends only on uniform
parameters, NOT on `τ`, `ρ`, or `l`). -/
def pastSecantDomConst (A : ℝ) (d : SineSchedule)
    (d_B χ_p K_p C_Γ C_V L_lip a_abs C_α C_β : ℝ) : ℝ :=
  let d_max := schedEntryMax d
  let C_Φ := 2 * |d_B| * K_p ^ 2
  let C_z := 2 * C_Φ * (C_Γ + 1)
  let q_inv := (1 - Real.exp (-(47 / 1000) * χ_p))⁻¹
  let denom := 1 + 2 * C_Φ * (A * d_max) * C_z * q_inv
  let C_e := C_Φ * (L_lip + A * d_max * C_z * K_p * q_inv)
  let C_v0 := (C_α + C_β * denom⁻¹) * K_p
  let C_v := C_Φ * (C_V + A * d_max * C_z * C_v0 * q_inv)
  let E_step := Real.exp ((1001 / 1000) * χ_p)
  let C_head := A * d_max * E_step *
    (C_z * K_p ^ 3 * a_abs + C_e * K_p ^ 2 * a_abs + C_e * K_p ^ 2 * a_abs + C_v * K_p ^ 2)
  let C_tail := A * d_max * K_p ^ 3 * ((a_abs + C_α) * denom + C_β * E_step)
  max C_head C_tail

theorem past_secantTerm_diff_bound {A : ℝ} (hA : 0 < A) {d : SineSchedule} {i₀ : ℤ}
    {z_t e_t y_t V_t z_τ e_τ y_τ V_τ : ℝ × ℝ}
    {d_B χ_p K_p C_Γ C_V L_lip α α_τ β_τ C_α C_β ρ : ℝ}
    (hχ : 0 < χ_p) (hKp : 0 ≤ K_p) (hCΓ : 0 ≤ C_Γ) (hCV : 0 ≤ C_V) (hLlip : 0 ≤ L_lip)
    (hCα : 0 ≤ C_α) (hCβ : 0 ≤ C_β) (hρ : 0 < ρ)
    (hbr_t : d_B * det2 e_t y_t = 1)
    (het_bd : ∀ k : ℕ, norm2 (scheduleVecPast A d i₀ z_t e_t k) ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (k : ℝ)))
    (hyt_bd : ∀ k : ℕ, norm2 (scheduleVecPast A d i₀ z_t y_t k) ≤ K_p * Real.exp ((1001 / 1000) * χ_p * (k : ℝ)))
    (heτ_bd : ∀ k : ℕ, norm2 (scheduleVecPast A d i₀ z_τ e_τ k) ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (k : ℝ)))
    (hyτ_bd : ∀ k : ℕ, norm2 (scheduleVecPast A d i₀ z_τ y_τ k) ≤ K_p * Real.exp ((1001 / 1000) * χ_p * (k : ℝ)))
    (hVt_eq : V_t = α • e_t)
    (hVτ_eq : V_τ = α_τ • e_τ + β_τ • y_τ)
    (hατ_bd : |α_τ| ≤ C_α) (hβτ_bd : |β_τ| ≤ C_β * ρ)
    (hz0 : norm2 (z_τ - z_t) ≤ C_Γ * ρ)
    (he0 : norm2 (e_τ - e_t) ≤ L_lip * ρ)
    (hV0 : norm2 (V_τ - V_t) ≤ C_V * ρ) (l : ℕ) :
    |scheduleSecantTerm A d i₀ z_τ e_τ V_τ 0 l - scheduleSecantTerm A d i₀ z_t e_t V_t 0 l| / ρ ≤
      pastSecantDomConst A d d_B χ_p K_p C_Γ C_V L_lip |α| C_α C_β *
        (Real.exp (-(997 / 1000) * χ_p)) ^ l := by
  set d_max := schedEntryMax d
  set C_Φ := 2 * |d_B| * K_p ^ 2
  set C_z := 2 * C_Φ * (C_Γ + 1)
  set q := Real.exp (-(47 / 1000) * χ_p)
  set q_inv := (1 - q)⁻¹
  set denom := 1 + 2 * C_Φ * (A * d_max) * C_z * q_inv
  set δ₀ := denom⁻¹
  set C_e := C_Φ * (L_lip + A * d_max * C_z * K_p * q_inv)
  set C_v0 := (C_α + C_β * δ₀) * K_p
  set C_v := C_Φ * (C_V + A * d_max * C_z * C_v0 * q_inv)
  set E_step := Real.exp ((1001 / 1000) * χ_p)
  have hd_pos : 0 < d_max := lt_of_lt_of_le zero_lt_one (one_le_schedEntryMax d)
  have hCΦ_nn : 0 ≤ C_Φ := by positivity
  have hCz_nn : 0 ≤ C_z := by positivity
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχ])
  have hqinv_pos : 0 < q_inv := inv_pos.mpr (sub_pos.mpr hq1)
  have hdenom_pos : 0 < denom := by positivity
  have hδ0_pos : 0 < δ₀ := inv_pos.mpr hdenom_pos
  have hCe_nn : 0 ≤ C_e := by positivity
  have hCv0_nn : 0 ≤ C_v0 := by positivity
  have hCv_nn : 0 ≤ C_v := by positivity
  have hEstep_ge : 1 ≤ E_step := Real.one_le_exp (by positivity)
  have hEstep_pos : 0 < E_step := Real.exp_pos _
  -- Uniform bounds on `scheduleVecPast ... V_t k` and `scheduleVecPast ... V_τ k`
  have hvt_bd : ∀ k : ℕ, norm2 (scheduleVecPast A d i₀ z_t V_t k) ≤
      |α| * K_p * Real.exp (-(999 / 1000) * χ_p * (k : ℝ)) := fun k => by
    have hlin : scheduleVecPast A d i₀ z_t V_t k = α • scheduleVecPast A d i₀ z_t e_t k := by
      have h := scheduleVecPast_linear A d i₀ z_t α 0 e_t 0 k
      simpa only [zero_smul, add_zero, ← hVt_eq] using h
    rw [hlin, norm2_smul]
    exact (mul_le_mul_of_nonneg_left (het_bd k) (abs_nonneg _)).trans_eq (by ring)
  have hvτ_bd : ∀ k : ℕ, norm2 (scheduleVecPast A d i₀ z_τ V_τ k) ≤
      C_α * K_p * Real.exp (-(999 / 1000) * χ_p * (k : ℝ)) +
      C_β * ρ * K_p * Real.exp ((1001 / 1000) * χ_p * (k : ℝ)) := fun k => by
    rw [hVτ_eq, scheduleVecPast_linear]
    refine (norm2_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm2_smul]
      exact (mul_le_mul hατ_bd (heτ_bd k) (Real.sqrt_nonneg _) hCα).trans_eq (by ring)
    · rw [norm2_smul]
      exact (mul_le_mul hβτ_bd (hyτ_bd k) (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  -- Useful exponential identities at `l` and `l + 1`
  have hexp_l1_neg : Real.exp (-(999 / 1000) * χ_p * ((l + 1 : ℕ) : ℝ)) ≤
      Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) :=
    Real.exp_le_exp.mpr (by push_cast; nlinarith only [hχ])
  have hexp_l1_pos : Real.exp ((1001 / 1000) * χ_p * ((l + 1 : ℕ) : ℝ)) =
      E_step * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) := by
    dsimp only [E_step]; rw [← Real.exp_add]; congr 1; push_cast; ring
  have hrl : (Real.exp (-(997 / 1000) * χ_p)) ^ l = Real.exp (-(997 / 1000) * χ_p * (l : ℝ)) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have hc_l : |d.entry (i₀ + -((l + 1 : ℕ) : ℤ)).natAbs| ≤ d_max := abs_entry_le_schedEntryMax d _
  rw [scheduleSecantTerm_zero_eq, scheduleSecantTerm_zero_eq]
  set c_l := d.entry (i₀ + -((l + 1 : ℕ) : ℤ)).natAbs
  set s_τ := Real.sin (scheduleLiftPast A d i₀ (l + 1) z_τ).1
  set s_t := Real.sin (scheduleLiftPast A d i₀ (l + 1) z_t).1
  set a_τ := (scheduleVecPast A d i₀ z_τ e_τ l).2
  set a_t := (scheduleVecPast A d i₀ z_t e_t l).2
  set b_τ := (scheduleVecPast A d i₀ z_τ e_τ (l + 1)).1
  set b_t := (scheduleVecPast A d i₀ z_t e_t (l + 1)).1
  set v_τ := (scheduleVecPast A d i₀ z_τ V_τ (l + 1)).1
  set v_t := (scheduleVecPast A d i₀ z_t V_t (l + 1)).1
  have haτ : |a_τ| ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) := (abs_snd_le_norm2 _).trans (heτ_bd l)
  have hat : |a_t| ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) := (abs_snd_le_norm2 _).trans (het_bd l)
  have hbτ : |b_τ| ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) :=
    (abs_fst_le_norm2 _).trans ((heτ_bd (l + 1)).trans (mul_le_mul_of_nonneg_left hexp_l1_neg hKp))
  have hbt : |b_t| ≤ K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) :=
    (abs_fst_le_norm2 _).trans ((het_bd (l + 1)).trans (mul_le_mul_of_nonneg_left hexp_l1_neg hKp))
  have hvt : |v_t| ≤ |α| * K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) :=
    (abs_fst_le_norm2 _).trans ((hvt_bd (l + 1)).trans (mul_le_mul_of_nonneg_left hexp_l1_neg (by positivity)))
  by_cases hcase : ρ ≤ δ₀ * Real.exp (-(105 / 100) * χ_p * (l : ℝ))
  · -- Case 1 (Head): Duhamel bounds for `Δz, Δe, Δv` up to `l + 1`
    have hz_head := past_orbit_head_bound hA hχ hKp hCΓ hρ hbr_t het_bd hyt_bd hz0 hcase
    have he_head : ∀ j ≤ l + 1,
        norm2 (scheduleVecPast A d i₀ z_τ e_τ j - scheduleVecPast A d i₀ z_t e_t j) ≤
          C_e * ρ * Real.exp ((1001 / 1000) * χ_p * (j : ℝ)) := fun j hj =>
      past_vec_head_bound hA hχ hKp hCz_nn hLlip hKp hρ hbr_t het_bd hyt_bd he0
        (fun m hm => hz_head m (by omega))
        (fun m _ => (heτ_bd m).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith only [hχ, Nat.cast_nonneg (α := ℝ) m])) hKp)) hj
    have hv_m_bd : ∀ m : ℕ, m ≤ l →
        norm2 (scheduleVecPast A d i₀ z_τ V_τ m) ≤ C_v0 * Real.exp (-(49 / 1000) * χ_p * (m : ℝ)) := by
      intro m hml
      have hρm : ρ ≤ δ₀ * Real.exp (-(105 / 100) * χ_p * (m : ℝ)) :=
        hcase.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have : (m : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hml; nlinarith only [hχ, this])) hδ0_pos.le)
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : Real.exp (-(999 / 1000) * χ_p * (m : ℝ)) ≤ Real.exp (-(49 / 1000) * χ_p * (m : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hχ, hm_nn])
      have h2 : ρ * Real.exp ((1001 / 1000) * χ_p * (m : ℝ)) ≤
          δ₀ * Real.exp (-(49 / 1000) * χ_p * (m : ℝ)) := by
        calc ρ * Real.exp ((1001 / 1000) * χ_p * (m : ℝ))
            ≤ (δ₀ * Real.exp (-(105 / 100) * χ_p * (m : ℝ))) * Real.exp ((1001 / 1000) * χ_p * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hρm (Real.exp_nonneg _)
          _ = δ₀ * Real.exp (-(49 / 1000) * χ_p * (m : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      calc norm2 (scheduleVecPast A d i₀ z_τ V_τ m)
          ≤ C_α * K_p * Real.exp (-(49 / 1000) * χ_p * (m : ℝ)) +
              C_β * K_p * (δ₀ * Real.exp (-(49 / 1000) * χ_p * (m : ℝ))) :=
            (hvτ_bd m).trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
              ((by ring : C_β * ρ * K_p * Real.exp ((1001 / 1000) * χ_p * (m : ℝ)) =
                C_β * K_p * (ρ * Real.exp ((1001 / 1000) * χ_p * (m : ℝ)))) ▸
                mul_le_mul_of_nonneg_left h2 (by positivity)))
        _ = C_v0 * Real.exp (-(49 / 1000) * χ_p * (m : ℝ)) := by dsimp only [C_v0]; ring
    have hv_head := past_vec_head_bound hA hχ hKp hCz_nn hCV hCv0_nn hρ hbr_t het_bd hyt_bd hV0
      (fun m hm => hz_head m (by omega)) hv_m_bd (le_refl (l + 1))
    -- 4-factor telescoping bound
    have hds : |s_τ - s_t| ≤ C_z * E_step * ρ * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) := by
      have h1 : |s_τ - s_t| ≤ |(scheduleLiftPast A d i₀ (l + 1) z_τ).1 - (scheduleLiftPast A d i₀ (l + 1) z_t).1| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul _ _
      exact h1.trans ((abs_fst_le_norm2 (scheduleLiftPast A d i₀ (l + 1) z_τ - scheduleLiftPast A d i₀ (l + 1) z_t)).trans
        ((hz_head (l + 1) le_rfl).trans_eq (by rw [hexp_l1_pos]; ring)))
    have hda : |a_τ - a_t| ≤ C_e * E_step * ρ * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) := by
      have h1 := (abs_snd_le_norm2 (scheduleVecPast A d i₀ z_τ e_τ l - scheduleVecPast A d i₀ z_t e_t l)).trans
        (he_head l (by omega))
      exact h1.trans (by
        have hle := mul_le_mul_of_nonneg_left hEstep_ge (show 0 ≤ C_e * ρ * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) by positivity)
        linarith only [hle])
    have hdb : |b_τ - b_t| ≤ C_e * E_step * ρ * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) :=
      (abs_fst_le_norm2 (scheduleVecPast A d i₀ z_τ e_τ (l + 1) - scheduleVecPast A d i₀ z_t e_t (l + 1))).trans
        ((he_head (l + 1) le_rfl).trans_eq (by rw [hexp_l1_pos]; ring))
    have hdv : |v_τ - v_t| ≤ C_v * E_step * ρ * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) :=
      (abs_fst_le_norm2 (scheduleVecPast A d i₀ z_τ V_τ (l + 1) - scheduleVecPast A d i₀ z_t V_t (l + 1))).trans
        (hv_head.trans_eq (by rw [hexp_l1_pos]; ring))
    have htel : A * c_l * s_τ * a_τ * b_τ * v_τ - A * c_l * s_t * a_t * b_t * v_t =
        (A * c_l) * ((s_τ - s_t) * a_t * b_t * v_t + s_τ * (a_τ - a_t) * b_t * v_t +
          s_τ * a_τ * (b_τ - b_t) * v_t + s_τ * a_τ * b_τ * (v_τ - v_t)) := by ring
    have hsτ1 : |s_τ| ≤ 1 := Real.abs_sin_le_one _
    set en := Real.exp (-(999 / 1000) * χ_p * (l : ℝ))
    set ep := Real.exp ((1001 / 1000) * χ_p * (l : ℝ))
    set e97 := Real.exp (-(997 / 1000) * χ_p * (l : ℝ))
    have hE_comb1 : ep * en * en * en ≤ e97 := by
      dsimp only [en, ep, e97]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [hχ, Nat.cast_nonneg (α := ℝ) l])
    have hE_comb2 : ep * en * en = e97 := by
      dsimp only [en, ep, e97]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have ht1 : |(s_τ - s_t) * a_t * b_t * v_t| ≤ (C_z * K_p ^ 3 * |α|) * E_step * ρ * e97 := by
      rw [abs_mul, abs_mul, abs_mul]
      have h1 := (mul_le_mul (mul_le_mul (mul_le_mul hds hat (abs_nonneg _) (by positivity)) hbt (abs_nonneg _) (by positivity))
        hvt (abs_nonneg _) (by positivity)).trans_eq (by ring :
          C_z * E_step * ρ * ep * (K_p * en) * (K_p * en) * (|α| * K_p * en) =
          (C_z * K_p ^ 3 * |α|) * E_step * ρ * (ep * en * en * en))
      exact h1.trans (mul_le_mul_of_nonneg_left hE_comb1 (by positivity))
    have ht2 : |s_τ * (a_τ - a_t) * b_t * v_t| ≤ (C_e * K_p ^ 2 * |α|) * E_step * ρ * e97 := by
      rw [abs_mul, abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul (mul_le_mul hsτ1 hda (abs_nonneg _) zero_le_one) hbt (abs_nonneg _) (by positivity))
        hvt (abs_nonneg _) (by positivity)).trans_eq (by rw [← hE_comb2]; ring)
    have ht3 : |s_τ * a_τ * (b_τ - b_t) * v_t| ≤ (C_e * K_p ^ 2 * |α|) * E_step * ρ * e97 := by
      rw [abs_mul, abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul (mul_le_mul hsτ1 haτ (abs_nonneg _) zero_le_one) hdb (abs_nonneg _) (by positivity))
        hvt (abs_nonneg _) (by positivity)).trans_eq (by rw [← hE_comb2]; ring)
    have ht4 : |s_τ * a_τ * b_τ * (v_τ - v_t)| ≤ (C_v * K_p ^ 2) * E_step * ρ * e97 := by
      rw [abs_mul, abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul (mul_le_mul hsτ1 haτ (abs_nonneg _) zero_le_one) hbτ (abs_nonneg _) (by positivity))
        hdv (abs_nonneg _) (by positivity)).trans_eq (by rw [← hE_comb2]; ring)
    have hcomb : |A * c_l * s_τ * a_τ * b_τ * v_τ - A * c_l * s_t * a_t * b_t * v_t| ≤
        (A * d_max * E_step * (C_z * K_p ^ 3 * |α| + C_e * K_p ^ 2 * |α| + C_e * K_p ^ 2 * |α| + C_v * K_p ^ 2)) *
          ρ * e97 := by
      rw [htel, abs_mul, abs_mul, abs_of_pos hA]
      have hsum4 : |(s_τ - s_t) * a_t * b_t * v_t + s_τ * (a_τ - a_t) * b_t * v_t +
            s_τ * a_τ * (b_τ - b_t) * v_t + s_τ * a_τ * b_τ * (v_τ - v_t)| ≤
          (C_z * K_p ^ 3 * |α| + C_e * K_p ^ 2 * |α| + C_e * K_p ^ 2 * |α| + C_v * K_p ^ 2) *
            E_step * ρ * e97 := by
        have h1 := abs_add_le ((s_τ - s_t) * a_t * b_t * v_t + s_τ * (a_τ - a_t) * b_t * v_t + s_τ * a_τ * (b_τ - b_t) * v_t) (s_τ * a_τ * b_τ * (v_τ - v_t))
        have h2 := abs_add_le ((s_τ - s_t) * a_t * b_t * v_t + s_τ * (a_τ - a_t) * b_t * v_t) (s_τ * a_τ * (b_τ - b_t) * v_t)
        have h3 := abs_add_le ((s_τ - s_t) * a_t * b_t * v_t) (s_τ * (a_τ - a_t) * b_t * v_t)
        linarith only [h1, h2, h3, ht1, ht2, ht3, ht4]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hc_l hA.le) hsum4 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [div_le_iff₀ hρ, hrl]
    have hmax : A * d_max * E_step * (C_z * K_p ^ 3 * |α| + C_e * K_p ^ 2 * |α| + C_e * K_p ^ 2 * |α| + C_v * K_p ^ 2) ≤
        pastSecantDomConst A d d_B χ_p K_p C_Γ C_V L_lip |α| C_α C_β := le_max_left _ _
    exact (hcomb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax hρ.le) (Real.exp_nonneg _))).trans_eq (by ring)
  · -- Case 2 (Tail): `δ₀ * exp (-1.05 χ_p l) < ρ` — bound `|T_l(τ)| + |T_l(t)|` directly!
    push Not at hcase
    set en := Real.exp (-(999 / 1000) * χ_p * (l : ℝ))
    set ep := Real.exp ((1001 / 1000) * χ_p * (l : ℝ))
    set e97 := Real.exp (-(997 / 1000) * χ_p * (l : ℝ))
    have hinv_ρ : Real.exp (-(105 / 100) * χ_p * (l : ℝ)) ≤ denom * ρ := by
      have h1 := mul_le_mul_of_nonneg_left hcase.le hdenom_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hdenom_pos.ne', one_mul] at h1
    have hvτ : |v_τ| ≤ C_α * K_p * en + C_β * ρ * K_p * E_step * ep := by
      refine (abs_fst_le_norm2 _).trans ((hvτ_bd (l + 1)).trans (add_le_add ?_ ?_))
      · exact mul_le_mul_of_nonneg_left hexp_l1_neg (by positivity)
      · rw [hexp_l1_pos]; exact le_of_eq (by ring)
    have hE3 : en * en * en ≤ denom * ρ * e97 := by
      have hsplit : en * en * en = Real.exp (-(105 / 100) * χ_p * (l : ℝ)) * Real.exp (-(1947 / 1000) * χ_p * (l : ℝ)) := by
        dsimp only [en]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hle2 : Real.exp (-(1947 / 1000) * χ_p * (l : ℝ)) ≤ e97 :=
        Real.exp_le_exp.mpr (by nlinarith only [hχ, Nat.cast_nonneg (α := ℝ) l])
      rw [hsplit]; exact mul_le_mul hinv_ρ hle2 (Real.exp_nonneg _) (by positivity)
    have hE_mix : en * en * ep = e97 := by
      dsimp only [en, ep, e97]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hT_t : |A * c_l * s_t * a_t * b_t * v_t| ≤ (A * d_max * K_p ^ 3 * |α| * denom) * ρ * e97 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hA]
      have h1 : A * |c_l| * |s_t| * |a_t| * |b_t| * |v_t| ≤ (A * d_max * K_p ^ 3 * |α|) * (en * en * en) :=
        (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc_l hA.le)
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)) hat (abs_nonneg _) (by positivity))
          hbt (abs_nonneg _) (by positivity)) hvt (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact h1.trans ((mul_le_mul_of_nonneg_left hE3 (by positivity)).trans_eq (by ring))
    have hT_τ : |A * c_l * s_τ * a_τ * b_τ * v_τ| ≤ (A * d_max * K_p ^ 3 * (C_α * denom + C_β * E_step)) * ρ * e97 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hA]
      have h1 : A * |c_l| * |s_τ| * |a_τ| * |b_τ| * |v_τ| ≤
          (A * d_max * K_p ^ 3 * C_α) * (en * en * en) + (A * d_max * K_p ^ 3 * C_β * E_step) * ρ * (en * en * ep) :=
        (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc_l hA.le)
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)) haτ (abs_nonneg _) (by positivity))
          hbτ (abs_nonneg _) (by positivity)) hvτ (abs_nonneg _) (by positivity)).trans_eq (by ring)
      rw [hE_mix] at h1
      exact h1.trans ((add_le_add (mul_le_mul_of_nonneg_left hE3 (by positivity)) le_rfl).trans_eq (by ring))
    have htri := ((abs_sub _ _).trans (add_le_add hT_τ hT_t)).trans_eq (by ring :
      (A * d_max * K_p ^ 3 * (C_α * denom + C_β * E_step)) * ρ * e97 + (A * d_max * K_p ^ 3 * |α| * denom) * ρ * e97 =
      (A * d_max * K_p ^ 3 * ((|α| + C_α) * denom + C_β * E_step)) * ρ * e97)
    rw [div_le_iff₀ hρ, hrl]
    have hmax : A * d_max * K_p ^ 3 * ((|α| + C_α) * denom + C_β * E_step) ≤
        pastSecantDomConst A d d_B χ_p K_p C_Γ C_V L_lip |α| C_α C_β := le_max_right _ _
    exact (htri.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax hρ.le) (Real.exp_nonneg _))).trans_eq (by ring)

end SmallParameterStandardMap.Rigidity.R09
