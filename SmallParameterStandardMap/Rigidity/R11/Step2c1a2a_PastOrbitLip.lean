module

public import SmallParameterStandardMap.Rigidity.R11.Step2b2b_CompensatedPoly4

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1a2a): Pointwise Past-Bin Backward-Orbit Lipschitz Bound

Exports:
- `pastOrbLipConst`: explicit backward-orbit Lipschitz constant depending only on `(A, d, a, χ_p, K_p)`.
- `past_orbit_linear_lip_of_bin`: pointwise backward-orbit Lipschitz bound on `cos q_{-l-1}`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R23

lemma norm2_nonneg_r11 (v : ℝ × ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

lemma abs_det2_le_r11 (u v : ℝ × ℝ) : |det2 u v| ≤ 2 * norm2 u * norm2 v := by
  have hu1 : |u.1| ≤ norm2 u := by
    rw [norm2, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [normSq2]; linarith [sq_nonneg u.2])
  have hu2 : |u.2| ≤ norm2 u := by
    rw [norm2, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [normSq2]; linarith [sq_nonneg u.1])
  have hv1 : |v.1| ≤ norm2 v := by
    rw [norm2, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [normSq2]; linarith [sq_nonneg v.2])
  have hv2 : |v.2| ≤ norm2 v := by
    rw [norm2, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [normSq2]; linarith [sq_nonneg v.1])
  unfold det2
  calc |u.1 * v.2 - u.2 * v.1| ≤ |u.1 * v.2| + |u.2 * v.1| := abs_sub _ _
    _ = |u.1| * |v.2| + |u.2| * |v.1| := by rw [abs_mul, abs_mul]
    _ ≤ norm2 u * norm2 v + norm2 u * norm2 v :=
        add_le_add (mul_le_mul hu1 hv2 (abs_nonneg _) (norm2_nonneg_r11 _))
          (mul_le_mul hu2 hv1 (abs_nonneg _) (norm2_nonneg_r11 _))
    _ = 2 * norm2 u * norm2 v := by ring

private lemma abs_sin_sub_sin_sub_cos_mul_le (x y : ℝ) :
    |Real.sin y - Real.sin x - Real.cos x * (y - x)| ≤ (y - x) ^ 2 := by
  let g : ℝ → ℝ := fun t => Real.sin t - Real.sin x - Real.cos x * (t - x)
  have hg_der : ∀ t ∈ uIcc x y, HasDerivWithinAt g (Real.cos t - Real.cos x) (uIcc x y) t := fun t _ => by
    have h1 := ((Real.hasDerivAt_sin t).fun_sub (hasDerivAt_const t (Real.sin x))).fun_sub
      (((hasDerivAt_id' t).fun_sub (hasDerivAt_const t x)).const_mul (Real.cos x))
    have hder : Real.cos t - 0 - Real.cos x * (1 - 0) = Real.cos t - Real.cos x := by ring
    rw [hder] at h1
    exact h1.hasDerivWithinAt
  have hg_bd : ∀ t ∈ uIcc x y, ‖Real.cos t - Real.cos x‖ ≤ |y - x| := fun t ht => by
    rw [Real.norm_eq_abs]
    have h1 : |Real.cos t - Real.cos x| ≤ |t - x| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul t x
    have h2 : |t - x| ≤ |y - x| := by
      rcases le_total x y with hxy | hyx
      · rw [uIcc_of_le hxy] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith [ht.2]
      · rw [uIcc_of_ge hyx] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hyx)]; linarith [ht.1]
    exact h1.trans h2
  have hmv := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hg_der hg_bd
    left_mem_uIcc right_mem_uIcc
  have hgx : g x = 0 := by simp [g]
  rw [hgx, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ← sq, sq_abs] at hmv
  exact hmv

/-- Explicit past-orbit Lipschitz constant depending only on `(A, d, a, χ_p, K_p)`. -/
def pastOrbLipConst (A : ℝ) (d : SineSchedule) (a χ_p K_p : ℝ) : ℝ :=
  let d_max := schedEntryMax d
  let C_0 : ℝ := 4 * |a| * K_p ^ 2
  let C_nl : ℝ := 2 * |a| * A * d_max * K_p * Real.exp ((1001 / 1000) * χ_p)
  let S_α : ℝ := 1 / (Real.exp ((3003 / 1000) * χ_p) - 1)
  let S_β : ℝ := 1 / (Real.exp ((1003 / 1000) * χ_p) - 1)
  let δ₀ : ℝ := min 1 ((C_0 / 4) / (C_nl * (4 * C_0 * K_p) ^ 2 * (1 + S_α + S_β) + 1))
  max (2 / δ₀) (4 * C_0 * K_p * Real.exp ((1010 / 1000) * χ_p))

lemma pastOrbLipConst_pos {A a χ_p K_p : ℝ} {d : SineSchedule}
    (ha : a ≠ 0) (hKp : 1 ≤ K_p) :
    0 < pastOrbLipConst A d a χ_p K_p := by
  unfold pastOrbLipConst
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- Pointwise backward-orbit linear Lipschitz bound on `cos q_{-l-1}` under a past bin `(χ_p, K_p)`. -/
lemma past_orbit_linear_lip_of_bin {A χ_p K_p : ℝ} {d : SineSchedule} {i₀ : ℤ}
    (hA : 0 < A) (hχp : 0 < χ_p) (hKp : 1 ≤ K_p)
    {z_x z_x' e_x y_x : ℝ × ℝ} {a : ℝ} (ha : a ≠ 0)
    (hbr : a * det2 e_x y_x = 1)
    (he : ∀ l : ℕ, norm2 (scheduleVecPast A d i₀ z_x e_x l) ≤
      K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)))
    (hy : ∀ l : ℕ, norm2 (scheduleVecPast A d i₀ z_x y_x l) ≤
      K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ))) (l : ℕ) :
    |Real.cos (scheduleTwoSidedOrb A d i₀ z_x' (-((l + 1 : ℕ) : ℤ))).1 -
      Real.cos (scheduleTwoSidedOrb A d i₀ z_x (-((l + 1 : ℕ) : ℤ))).1| ≤
    pastOrbLipConst A d a χ_p K_p * norm2 (z_x' - z_x) * Real.exp ((1010 / 1000) * χ_p * (l : ℝ)) := by
  let d_max := schedEntryMax d
  have hd1 : 1 ≤ d_max := one_le_schedEntryMax d
  let e_s := scheduleVecPast A d i₀ z_x e_x
  let y_s := scheduleVecPast A d i₀ z_x y_x
  have hdet_s : ∀ l : ℕ, a * det2 (e_s l) (y_s l) = 1 := fun l => by
    induction l with
    | zero => exact hbr
    | succ l ih =>
      dsimp only [e_s, y_s, scheduleVecPast]
      rw [det2_matApp, Matrix.det_nonsing_inv, det_scheduleLiftDeriv, Ring.inverse_one, one_mul]
      exact ih
  let Δ : ℕ → ℝ × ℝ := fun l => scheduleLiftPast A d i₀ l z_x' - scheduleLiftPast A d i₀ l z_x
  let α : ℕ → ℝ := fun l => a * det2 (Δ l) (y_s l)
  let β : ℕ → ℝ := fun l => a * det2 (e_s l) (Δ l)
  have hres : ∀ l : ℕ, Δ l = α l • e_s l + β l • y_s l := fun l => by
    have h1 := hdet_s l
    ext <;> dsimp [α, β, det2] at h1 ⊢
    · linear_combination -(Δ l).1 * h1
    · linear_combination -(Δ l).2 * h1
  have hstep_ab : ∀ l : ℕ,
      |α (l + 1) - α l| ≤ (2 * |a| * A * d_max * K_p) * Real.exp ((1001 / 1000) * χ_p * ((l + 1 : ℕ) : ℝ)) * (norm2 (Δ l)) ^ 2 ∧
      |β (l + 1) - β l| ≤ (2 * |a| * A * d_max * K_p) * Real.exp (-(999 / 1000) * χ_p * ((l + 1 : ℕ) : ℝ)) * (norm2 (Δ l)) ^ 2 := by
    intro l
    let w := scheduleLiftPast A d i₀ l z_x
    let w' := scheduleLiftPast A d i₀ l z_x'
    let j_neg : ℤ := -((l + 1 : ℕ) : ℤ)
    let j : ℤ := i₀ + j_neg
    let c_l : ℝ := d.entry j.natAbs
    let M := scheduleLiftDeriv A d j (scheduleTwoSidedOrb A d i₀ z_x j_neg)
    have hM_det : M.det = 1 := det_scheduleLiftDeriv A d j _
    have hzq : (scheduleTwoSidedOrb A d i₀ z_x j_neg).1 = w.2 := rfl
    have hj_sub : i₀ - ((l + 1 : ℕ) : ℤ) = j := by dsimp [j, j_neg]; omega
    let rem : ℝ := A * c_l * (Real.sin w'.2 - Real.sin w.2 - Real.cos w.2 * (w'.2 - w.2))
    have hΔ_step : Δ (l + 1) = matApp M⁻¹ (Δ l) + (0, rem) := by
      have hMinv : M⁻¹ = sl2Inv M := scheduleLiftDeriv_inv_eq_sl2Inv A d j _
      rw [hMinv]
      have hM_eq : M = !![2 + A * c_l * Real.cos w.2, -1; 1, 0] := by
        dsimp only [M, scheduleLiftDeriv, c_l]; rw [hzq]
      rw [hM_eq]
      have hΔ1 : Δ (l + 1) = scheduleLiftInv A d j w' - scheduleLiftInv A d j w := by
        dsimp only [Δ, scheduleLiftPast, w, w']; rw [hj_sub]
      rw [hΔ1]
      ext <;> dsimp [scheduleLiftInv, sl2Inv, matApp, rem, Δ, w, w', c_l] <;> ring
    have hrem_bd : |rem| ≤ A * d_max * (norm2 (Δ l)) ^ 2 := by
      have hsin_tay := abs_sin_sub_sin_sub_cos_mul_le w.2 w'.2
      have hsq_le : (w'.2 - w.2) ^ 2 ≤ (norm2 (Δ l)) ^ 2 := by
        rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)]
        dsimp [normSq2, Δ, w, w']; linarith [sq_nonneg (w'.1 - w.1)]
      dsimp only [rem]
      rw [abs_mul, abs_mul, abs_of_pos hA]
      calc A * |c_l| * |Real.sin w'.2 - Real.sin w.2 - Real.cos w.2 * (w'.2 - w.2)|
          ≤ A * d_max * (w'.2 - w.2) ^ 2 := by
            gcongr; exact abs_entry_le_schedEntryMax d _
        _ ≤ A * d_max * (norm2 (Δ l)) ^ 2 := by gcongr
    have hα_diff : α (l + 1) - α l = a * det2 (0, rem) (y_s (l + 1)) := by
      have hy_step : y_s (l + 1) = matApp M⁻¹ (y_s l) := rfl
      have hdet_eq : det2 (matApp M⁻¹ (Δ l)) (y_s (l + 1)) = det2 (Δ l) (y_s l) := by
        rw [hy_step, det2_matApp, Matrix.det_nonsing_inv, hM_det, Ring.inverse_one, one_mul]
      have hlin : det2 (matApp M⁻¹ (Δ l) + (0, rem)) (y_s (l + 1)) =
          det2 (matApp M⁻¹ (Δ l)) (y_s (l + 1)) + det2 (0, rem) (y_s (l + 1)) := by
        simp only [det2, Prod.fst_add, Prod.snd_add]; ring
      dsimp only [α]; rw [hΔ_step, hlin, hdet_eq]; ring
    have hβ_diff : β (l + 1) - β l = a * det2 (e_s (l + 1)) (0, rem) := by
      have he_step : e_s (l + 1) = matApp M⁻¹ (e_s l) := rfl
      have hdet_eq : det2 (e_s (l + 1)) (matApp M⁻¹ (Δ l)) = det2 (e_s l) (Δ l) := by
        rw [he_step, det2_matApp, Matrix.det_nonsing_inv, hM_det, Ring.inverse_one, one_mul]
      have hlin : det2 (e_s (l + 1)) (matApp M⁻¹ (Δ l) + (0, rem)) =
          det2 (e_s (l + 1)) (matApp M⁻¹ (Δ l)) + det2 (e_s (l + 1)) (0, rem) := by
        simp only [det2, Prod.fst_add, Prod.snd_add]; ring
      dsimp only [β]; rw [hΔ_step, hlin, hdet_eq]; ring
    have hnorm_rem : norm2 (0, rem) = |rem| := by
      rw [norm2, normSq2, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    refine ⟨?_, ?_⟩
    · rw [hα_diff, abs_mul]
      have h1 : |det2 (0, rem) (y_s (l + 1))| ≤ 2 * |rem| * norm2 (y_s (l + 1)) := by
        simpa [hnorm_rem] using abs_det2_le_r11 (0, rem) (y_s (l + 1))
      have h2 : 2 * |rem| * norm2 (y_s (l + 1)) ≤
          2 * (A * d_max * (norm2 (Δ l)) ^ 2) * (K_p * Real.exp ((1001 / 1000) * χ_p * ((l + 1 : ℕ) : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrem_bd zero_le_two) (hy (l + 1)) (norm2_nonneg_r11 _) (by positivity)
      calc |a| * |det2 (0, rem) (y_s (l + 1))|
          ≤ |a| * (2 * (A * d_max * (norm2 (Δ l)) ^ 2) *
              (K_p * Real.exp ((1001 / 1000) * χ_p * ((l + 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg a)
        _ = _ := by ring
    · rw [hβ_diff, abs_mul]
      have h1 : |det2 (e_s (l + 1)) (0, rem)| ≤ 2 * norm2 (e_s (l + 1)) * |rem| := by
        simpa [hnorm_rem] using abs_det2_le_r11 (e_s (l + 1)) (0, rem)
      have h2 : 2 * norm2 (e_s (l + 1)) * |rem| ≤
          2 * (K_p * Real.exp (-(999 / 1000) * χ_p * ((l + 1 : ℕ) : ℝ))) * (A * d_max * (norm2 (Δ l)) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (he (l + 1)) zero_le_two) hrem_bd (abs_nonneg _) (by positivity)
      calc |a| * |det2 (e_s (l + 1)) (0, rem)|
          ≤ |a| * (2 * (K_p * Real.exp (-(999 / 1000) * χ_p * ((l + 1 : ℕ) : ℝ))) *
              (A * d_max * (norm2 (Δ l)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg a)
        _ = _ := by ring
  let C_0 : ℝ := 4 * |a| * K_p ^ 2
  have hC0_pos : 0 < C_0 := by have : 0 < |a| := abs_pos.mpr ha; dsimp [C_0]; positivity
  let C_nl : ℝ := 2 * |a| * A * d_max * K_p * Real.exp ((1001 / 1000) * χ_p)
  let S_α : ℝ := 1 / (Real.exp ((3003 / 1000) * χ_p) - 1)
  let S_β : ℝ := 1 / (Real.exp ((1003 / 1000) * χ_p) - 1)
  let δ₀ : ℝ := min 1 ((C_0 / 4) / (C_nl * (4 * C_0 * K_p) ^ 2 * (1 + S_α + S_β) + 1))
  have hSα_pos : 0 < S_α := div_pos one_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
  have hSβ_pos : 0 < S_β := div_pos one_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
  have hCnl_pos : 0 < C_nl := by have : 0 < |a| := abs_pos.mpr ha; dsimp [C_nl]; positivity
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  change |Real.cos _ - Real.cos _| ≤
    max (2 / δ₀) (4 * C_0 * K_p * Real.exp ((1010 / 1000) * χ_p)) *
      norm2 (z_x' - z_x) * Real.exp ((1010 / 1000) * χ_p * (l : ℝ))
  have hdz_nn : 0 ≤ norm2 (z_x' - z_x) := norm2_nonneg_r11 _
  by_cases hbig : δ₀ ≤ norm2 (z_x' - z_x) * Real.exp ((1010 / 1000) * χ_p * (l : ℝ))
  · have hcos2 : |Real.cos (scheduleTwoSidedOrb A d i₀ z_x' (-((l + 1 : ℕ) : ℤ))).1 -
        Real.cos (scheduleTwoSidedOrb A d i₀ z_x (-((l + 1 : ℕ) : ℤ))).1| ≤ 2 :=
      (abs_sub _ _).trans (by
        linarith [Real.abs_cos_le_one (scheduleTwoSidedOrb A d i₀ z_x' (-((l + 1 : ℕ) : ℤ))).1,
          Real.abs_cos_le_one (scheduleTwoSidedOrb A d i₀ z_x (-((l + 1 : ℕ) : ℤ))).1])
    calc |Real.cos _ - Real.cos _| ≤ 2 := hcos2
      _ = (2 / δ₀) * δ₀ := by field_simp [hδ₀_pos.ne']
      _ ≤ (2 / δ₀) * (norm2 (z_x' - z_x) * Real.exp ((1010 / 1000) * χ_p * (l : ℝ))) :=
          mul_le_mul_of_nonneg_left hbig (by positivity)
      _ ≤ max (2 / δ₀) (4 * C_0 * K_p * Real.exp ((1010 / 1000) * χ_p)) *
            norm2 (z_x' - z_x) * Real.exp ((1010 / 1000) * χ_p * (l : ℝ)) := by
          rw [mul_assoc (max _ _)]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hdz_nn (Real.exp_nonneg _))
  · push Not at hbig
    have hΔ0_eq : Δ 0 = z_x' - z_x := rfl
    have hα0 : |α 0| ≤ (C_0 / 2) * norm2 (z_x' - z_x) := by
      dsimp only [α]; rw [abs_mul, hΔ0_eq]
      have hy0 : norm2 (y_s 0) ≤ K_p := by simpa using hy 0
      have h1 : |det2 (z_x' - z_x) (y_s 0)| ≤ 2 * norm2 (z_x' - z_x) * K_p :=
        (abs_det2_le_r11 _ _).trans (mul_le_mul_of_nonneg_left hy0 (by positivity))
      calc |a| * |det2 (z_x' - z_x) (y_s 0)| ≤ |a| * (2 * norm2 (z_x' - z_x) * K_p) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
        _ ≤ (4 * |a| * K_p ^ 2 / 2) * norm2 (z_x' - z_x) := by
            have : K_p ≤ K_p ^ 2 := by nlinarith
            have : 0 ≤ |a| * norm2 (z_x' - z_x) := by positivity
            nlinarith
    have hβ0 : |β 0| ≤ (C_0 / 2) * norm2 (z_x' - z_x) := by
      dsimp only [β]; rw [abs_mul, hΔ0_eq]
      have he0 : norm2 (e_s 0) ≤ K_p := by simpa using he 0
      have h1 : |det2 (e_s 0) (z_x' - z_x)| ≤ 2 * K_p * norm2 (z_x' - z_x) :=
        (abs_det2_le_r11 _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he0 zero_le_two) hdz_nn)
      calc |a| * |det2 (e_s 0) (z_x' - z_x)| ≤ |a| * (2 * K_p * norm2 (z_x' - z_x)) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
        _ ≤ (4 * |a| * K_p ^ 2 / 2) * norm2 (z_x' - z_x) := by
            have : K_p ≤ K_p ^ 2 := by nlinarith
            have : 0 ≤ |a| * norm2 (z_x' - z_x) := by positivity
            nlinarith
    have hstrong : ∀ k : ℕ, k ≤ l →
        |α k - α 0| ≤ C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
          (Real.exp ((3003 / 1000) * χ_p * (k : ℝ)) - 1) * S_α ∧
        |β k - β 0| ≤ C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
          (Real.exp ((1003 / 1000) * χ_p * (k : ℝ)) - 1) * S_β ∧
        norm2 (Δ k) ≤ 2 * C_0 * K_p * norm2 (z_x' - z_x) * Real.exp ((1001 / 1000) * χ_p * (k : ℝ)) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨by simp, by simp, ?_⟩
        have hΔ0 : norm2 (Δ 0) = norm2 (z_x' - z_x) := rfl
        rw [hΔ0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
        have h1 : norm2 (Δ 0) ≤ |α 0| * norm2 (e_s 0) + |β 0| * norm2 (y_s 0) := by
          rw [hres 0]
          calc norm2 (α 0 • e_s 0 + β 0 • y_s 0) ≤ norm2 (α 0 • e_s 0) + norm2 (β 0 • y_s 0) := norm2_add_le _ _
            _ = |α 0| * norm2 (e_s 0) + |β 0| * norm2 (y_s 0) := by rw [norm2_smul, norm2_smul]
        have he0 : norm2 (e_s 0) ≤ K_p := by simpa using he 0
        have hy0 : norm2 (y_s 0) ≤ K_p := by simpa using hy 0
        calc norm2 (z_x' - z_x) ≤ |α 0| * norm2 (e_s 0) + |β 0| * norm2 (y_s 0) := h1
          _ ≤ (C_0 / 2) * norm2 (z_x' - z_x) * K_p + (C_0 / 2) * norm2 (z_x' - z_x) * K_p :=
              add_le_add (mul_le_mul hα0 he0 (norm2_nonneg_r11 _) (by positivity))
                (mul_le_mul hβ0 hy0 (norm2_nonneg_r11 _) (by positivity))
          _ ≤ 2 * C_0 * K_p * norm2 (z_x' - z_x) := by
              have hnn : 0 ≤ C_0 * K_p * norm2 (z_x' - z_x) := by positivity
              linarith only [hnn]
      | succ k ihk =>
        intro hkl
        obtain ⟨ihα, ihβ, ihΔ⟩ := ihk (Nat.le_of_succ_le hkl)
        obtain ⟨hstep_α, hstep_β⟩ := hstep_ab k
        have hΔk_sq : (norm2 (Δ k)) ^ 2 ≤
            (2 * C_0 * K_p * norm2 (z_x' - z_x) * Real.exp ((1001 / 1000) * χ_p * (k : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm2_nonneg_r11 _) ihΔ 2
        have hα_s : |α (k + 1) - α 0| ≤ C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
            (Real.exp ((3003 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) - 1) * S_α := by
          have hstep1 : |α (k + 1) - α k| ≤ C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
              Real.exp ((3003 / 1000) * χ_p * (k : ℝ)) := by
            calc |α (k + 1) - α k|
                ≤ (2 * |a| * A * d_max * K_p) * Real.exp ((1001 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) * (norm2 (Δ k)) ^ 2 := hstep_α
              _ ≤ (2 * |a| * A * d_max * K_p) * Real.exp ((1001 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) *
                    (2 * C_0 * K_p * norm2 (z_x' - z_x) * Real.exp ((1001 / 1000) * χ_p * (k : ℝ))) ^ 2 :=
                  mul_le_mul_of_nonneg_left hΔk_sq (by positivity)
              _ = C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
                    Real.exp ((3003 / 1000) * χ_p * (k : ℝ)) := by
                  dsimp only [C_nl]
                  rw [mul_pow, ← Real.exp_natCast_mul]
                  have hexp : Real.exp ((1001 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) *
                      Real.exp ((2 : ℕ) * ((1001 / 1000) * χ_p * (k : ℝ))) =
                      Real.exp ((1001 / 1000) * χ_p) * Real.exp ((3003 / 1000) * χ_p * (k : ℝ)) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
                  calc 2 * |a| * A * d_max * K_p * Real.exp ((1001 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) *
                        ((2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 * Real.exp ((2 : ℕ) * ((1001 / 1000) * χ_p * (k : ℝ))))
                      = 2 * |a| * A * d_max * K_p * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
                          (Real.exp ((1001 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) *
                            Real.exp ((2 : ℕ) * ((1001 / 1000) * χ_p * (k : ℝ)))) := by ring
                    _ = _ := by rw [hexp]; ring
          have htri : |α (k + 1) - α 0| ≤ |α (k + 1) - α k| + |α k - α 0| := by
            simpa [sub_add_sub_cancel] using abs_add_le (α (k + 1) - α k) (α k - α 0)
          have hgeom : Real.exp ((3003 / 1000) * χ_p * (k : ℝ)) +
              (Real.exp ((3003 / 1000) * χ_p * (k : ℝ)) - 1) * S_α =
              (Real.exp ((3003 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) - 1) * S_α := by
            have hne : Real.exp ((3003 / 1000) * χ_p) - 1 ≠ 0 :=
              (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith only [hχp]))).ne'
            have hSmul : (Real.exp ((3003 / 1000) * χ_p) - 1) * S_α = 1 := by
              dsimp only [S_α]; rw [mul_one_div, div_self hne]
            have hexp : Real.exp ((3003 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) =
                Real.exp ((3003 / 1000) * χ_p * (k : ℝ)) * Real.exp ((3003 / 1000) * χ_p) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            rw [hexp]
            linear_combination -Real.exp ((3003 / 1000) * χ_p * (k : ℝ)) * hSmul
          calc |α (k + 1) - α 0| ≤ |α (k + 1) - α k| + |α k - α 0| := htri
            _ ≤ C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
                  (Real.exp ((3003 / 1000) * χ_p * (k : ℝ)) +
                    (Real.exp ((3003 / 1000) * χ_p * (k : ℝ)) - 1) * S_α) := by linarith
            _ = _ := by rw [hgeom]; ring
        have hβ_s : |β (k + 1) - β 0| ≤ C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
            (Real.exp ((1003 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) - 1) * S_β := by
          have hstep1 : |β (k + 1) - β k| ≤ C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
              Real.exp ((1003 / 1000) * χ_p * (k : ℝ)) := by
            have hexp_le : Real.exp (-(999 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) ≤
                Real.exp ((1001 / 1000) * χ_p) * Real.exp (-(999 / 1000) * χ_p * (k : ℝ)) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
            have hcoef_le : (2 * |a| * A * d_max * K_p) * Real.exp (-(999 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) ≤
                (2 * |a| * A * d_max * K_p) * (Real.exp ((1001 / 1000) * χ_p) * Real.exp (-(999 / 1000) * χ_p * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
            calc |β (k + 1) - β k|
                ≤ (2 * |a| * A * d_max * K_p) * Real.exp (-(999 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) * (norm2 (Δ k)) ^ 2 := hstep_β
              _ ≤ (2 * |a| * A * d_max * K_p) * (Real.exp ((1001 / 1000) * χ_p) * Real.exp (-(999 / 1000) * χ_p * (k : ℝ))) *
                    (2 * C_0 * K_p * norm2 (z_x' - z_x) * Real.exp ((1001 / 1000) * χ_p * (k : ℝ))) ^ 2 :=
                  mul_le_mul hcoef_le hΔk_sq (sq_nonneg _) (by positivity)
              _ = C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
                    Real.exp ((1003 / 1000) * χ_p * (k : ℝ)) := by
                  dsimp only [C_nl]
                  rw [mul_pow, ← Real.exp_natCast_mul]
                  have hmul_e : Real.exp (-(999 / 1000) * χ_p * (k : ℝ)) *
                      Real.exp ((2 : ℕ) * ((1001 / 1000) * χ_p * (k : ℝ))) =
                      Real.exp ((1003 / 1000) * χ_p * (k : ℝ)) := by
                    rw [← Real.exp_add]; congr 1; push_cast; ring
                  calc 2 * |a| * A * d_max * K_p * (Real.exp ((1001 / 1000) * χ_p) * Real.exp (-(999 / 1000) * χ_p * (k : ℝ))) *
                        ((2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 * Real.exp ((2 : ℕ) * ((1001 / 1000) * χ_p * (k : ℝ))))
                      = (2 * |a| * A * d_max * K_p * Real.exp ((1001 / 1000) * χ_p)) *
                          (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
                          (Real.exp (-(999 / 1000) * χ_p * (k : ℝ)) * Real.exp ((2 : ℕ) * ((1001 / 1000) * χ_p * (k : ℝ)))) := by ring
                    _ = _ := by rw [hmul_e]
          have htri : |β (k + 1) - β 0| ≤ |β (k + 1) - β k| + |β k - β 0| := by
            simpa [sub_add_sub_cancel] using abs_add_le (β (k + 1) - β k) (β k - β 0)
          have hgeom : Real.exp ((1003 / 1000) * χ_p * (k : ℝ)) +
              (Real.exp ((1003 / 1000) * χ_p * (k : ℝ)) - 1) * S_β =
              (Real.exp ((1003 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) - 1) * S_β := by
            have hne : Real.exp ((1003 / 1000) * χ_p) - 1 ≠ 0 :=
              (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith only [hχp]))).ne'
            have hSmul : (Real.exp ((1003 / 1000) * χ_p) - 1) * S_β = 1 := by
              dsimp only [S_β]; rw [mul_one_div, div_self hne]
            have hexp : Real.exp ((1003 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) =
                Real.exp ((1003 / 1000) * χ_p * (k : ℝ)) * Real.exp ((1003 / 1000) * χ_p) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            rw [hexp]
            linear_combination -Real.exp ((1003 / 1000) * χ_p * (k : ℝ)) * hSmul
          calc |β (k + 1) - β 0| ≤ |β (k + 1) - β k| + |β k - β 0| := htri
            _ ≤ C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
                  (Real.exp ((1003 / 1000) * χ_p * (k : ℝ)) +
                    (Real.exp ((1003 / 1000) * χ_p * (k : ℝ)) - 1) * S_β) := by linarith
            _ = _ := by rw [hgeom]; ring
        have hsmall : norm2 (z_x' - z_x) * Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) ≤ δ₀ := by
          have hle_exp : Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) ≤
              Real.exp ((1010 / 1000) * χ_p * (l : ℝ)) := by
            have hkl_r : ((k + 1 : ℕ) : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hkl
            exact Real.exp_le_exp.mpr (by nlinarith only [hχp, hkl_r])
          exact (mul_le_mul_of_nonneg_left hle_exp hdz_nn).trans hbig.le
        have hδ_bound : C_nl * (4 * C_0 * K_p) ^ 2 * (1 + S_α + S_β) * δ₀ ≤ C_0 / 4 := by
          have hden_pos : 0 < C_nl * (4 * C_0 * K_p) ^ 2 * (1 + S_α + S_β) + 1 := by positivity
          have h1 : δ₀ * (C_nl * (4 * C_0 * K_p) ^ 2 * (1 + S_α + S_β) + 1) ≤ C_0 / 4 :=
            (le_div_iff₀ hden_pos).mp (min_le_right 1 _)
          linarith only [h1, hδ₀_pos]
        have hkp_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hα_bd : |α (k + 1)| ≤ C_0 * norm2 (z_x' - z_x) * Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) := by
          have htri : |α (k + 1)| ≤ |α 0| + |α (k + 1) - α 0| := by
            simpa [add_sub_cancel] using abs_add_le (α 0) (α (k + 1) - α 0)
          have hexp_ge1 : 1 ≤ Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) := Real.one_le_exp (by positivity)
          have hexp_split : Real.exp ((3003 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) - 1 ≤
              Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) *
              Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]
            have hle1 : Real.exp ((3003 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) ≤
                Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ) + (2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith only [hχp, hkp_nn])
            linarith only [hle1]
          have h2 : |α (k + 1) - α 0| ≤ (C_0 / 4) * norm2 (z_x' - z_x) * Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) := by
            have hstep_a : C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
                (Real.exp ((3003 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) - 1) * S_α ≤
                C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
                (Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) *
                  Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ))) * S_α :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_split (by positivity)) hSα_pos.le
            have h4 : (2 * C_0 * K_p) ^ 2 ≤ (4 * C_0 * K_p) ^ 2 := by
              have hck : 0 ≤ C_0 * K_p := by positivity
              nlinarith only [hck]
            have hS : S_α ≤ 1 + S_α + S_β := by linarith only [hSβ_pos]
            have hcoef : C_nl * (2 * C_0 * K_p) ^ 2 * S_α ≤ C_nl * (4 * C_0 * K_p) ^ 2 * (1 + S_α + S_β) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h4 hCnl_pos.le) hS hSα_pos.le (by positivity)
            have hnn : 0 ≤ norm2 (z_x' - z_x) ^ 2 * Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) *
                Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) := by positivity
            have hmul := mul_le_mul_of_nonneg_right hcoef hnn
            have h1 : C_nl * (4 * C_0 * K_p) ^ 2 * (1 + S_α + S_β) *
                (norm2 (z_x' - z_x) * Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ))) ≤ C_0 / 4 :=
              (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans hδ_bound
            have hfin := mul_le_mul_of_nonneg_right h1
              (mul_nonneg hdz_nn (Real.exp_nonneg ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ))))
            calc |α (k + 1) - α 0|
                ≤ C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
                    (Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) *
                      Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ))) * S_α := hα_s.trans hstep_a
              _ ≤ C_nl * (4 * C_0 * K_p) ^ 2 * (1 + S_α + S_β) *
                    (norm2 (z_x' - z_x) * Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ))) *
                    (norm2 (z_x' - z_x) * Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ))) := by linarith only [hmul]
              _ ≤ (C_0 / 4) * (norm2 (z_x' - z_x) * Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ))) := hfin
              _ = (C_0 / 4) * norm2 (z_x' - z_x) * Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) := by ring
          have hnn_e : 0 ≤ C_0 * norm2 (z_x' - z_x) * Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) := by positivity
          have hα0' : |α 0| ≤ (C_0 / 2) * norm2 (z_x' - z_x) * Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) :=
            hα0.trans (le_mul_of_one_le_right (by positivity) hexp_ge1)
          linarith only [htri, hα0', h2, hnn_e]
        have hβ_bd : |β (k + 1)| ≤ C_0 * norm2 (z_x' - z_x) := by
          have htri : |β (k + 1)| ≤ |β 0| + |β (k + 1) - β 0| := by
            simpa [add_sub_cancel] using abs_add_le (β 0) (β (k + 1) - β 0)
          have hexp_le : Real.exp ((1003 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) - 1 ≤
              Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) := by
            have hle1 : Real.exp ((1003 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) ≤
                Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith only [hχp, hkp_nn])
            linarith only [hle1]
          have h2 : |β (k + 1) - β 0| ≤ (C_0 / 4) * norm2 (z_x' - z_x) := by
            have hstep_b : C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
                (Real.exp ((1003 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) - 1) * S_β ≤
                C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
                Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) * S_β :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hSβ_pos.le
            have h4 : (2 * C_0 * K_p) ^ 2 ≤ (4 * C_0 * K_p) ^ 2 := by
              have hck : 0 ≤ C_0 * K_p := by positivity
              nlinarith only [hck]
            have hS : S_β ≤ 1 + S_α + S_β := by linarith only [hSα_pos]
            have hcoef : C_nl * (2 * C_0 * K_p) ^ 2 * S_β ≤ C_nl * (4 * C_0 * K_p) ^ 2 * (1 + S_α + S_β) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h4 hCnl_pos.le) hS hSβ_pos.le (by positivity)
            have hnn : 0 ≤ norm2 (z_x' - z_x) ^ 2 * Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) := by positivity
            have hmul := mul_le_mul_of_nonneg_right hcoef hnn
            have h1 : C_nl * (4 * C_0 * K_p) ^ 2 * (1 + S_α + S_β) *
                (norm2 (z_x' - z_x) * Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ))) ≤ C_0 / 4 :=
              (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans hδ_bound
            calc |β (k + 1) - β 0|
                ≤ C_nl * (2 * C_0 * K_p * norm2 (z_x' - z_x)) ^ 2 *
                    Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) * S_β := hβ_s.trans hstep_b
              _ ≤ C_nl * (4 * C_0 * K_p) ^ 2 * (1 + S_α + S_β) *
                    (norm2 (z_x' - z_x) * Real.exp ((1010 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ))) *
                    norm2 (z_x' - z_x) := by linarith only [hmul]
              _ ≤ (C_0 / 4) * norm2 (z_x' - z_x) := mul_le_mul_of_nonneg_right h1 hdz_nn
          have hnn_c : 0 ≤ C_0 * norm2 (z_x' - z_x) := by positivity
          linarith only [htri, hβ0, h2, hnn_c]
        refine ⟨hα_s, hβ_s, ?_⟩
        rw [hres (k + 1)]
        have ht1 := mul_le_mul hα_bd (he (k + 1)) (norm2_nonneg_r11 _) (by positivity)
        have ht2 := mul_le_mul hβ_bd (hy (k + 1)) (norm2_nonneg_r11 _) (by positivity)
        calc norm2 (α (k + 1) • e_s (k + 1) + β (k + 1) • y_s (k + 1))
            ≤ |α (k + 1)| * norm2 (e_s (k + 1)) + |β (k + 1)| * norm2 (y_s (k + 1)) := by
              calc _ ≤ norm2 (α (k + 1) • e_s (k + 1)) + norm2 (β (k + 1) • y_s (k + 1)) := norm2_add_le _ _
                _ = _ := by rw [norm2_smul, norm2_smul]
          _ ≤ C_0 * norm2 (z_x' - z_x) * Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) *
                (K_p * Real.exp (-(999 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ))) +
              C_0 * norm2 (z_x' - z_x) *
                (K_p * Real.exp ((1001 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ))) := add_le_add ht1 ht2
          _ = 2 * C_0 * K_p * norm2 (z_x' - z_x) * Real.exp ((1001 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) := by
              have hexp : Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) *
                  Real.exp (-(999 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) =
                  Real.exp ((1001 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
              calc _ = C_0 * K_p * norm2 (z_x' - z_x) *
                    (Real.exp ((2000 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) *
                      Real.exp (-(999 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ))) +
                  C_0 * K_p * norm2 (z_x' - z_x) * Real.exp ((1001 / 1000) * χ_p * ((k + 1 : ℕ) : ℝ)) := by ring
                _ = _ := by rw [hexp]; ring
    have hΔl := (hstrong l le_rfl).2.2
    have hcos_lip : |Real.cos (scheduleTwoSidedOrb A d i₀ z_x' (-((l + 1 : ℕ) : ℤ))).1 -
        Real.cos (scheduleTwoSidedOrb A d i₀ z_x (-((l + 1 : ℕ) : ℤ))).1| ≤ norm2 (Δ l) := by
      have h1 : |Real.cos (scheduleLiftPast A d i₀ l z_x').2 - Real.cos (scheduleLiftPast A d i₀ l z_x).2| ≤
          |(scheduleLiftPast A d i₀ l z_x').2 - (scheduleLiftPast A d i₀ l z_x).2| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul _ _
      have h2 : |(Δ l).2| ≤ norm2 (Δ l) := by
        rw [norm2, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (Δ l).1])
      exact h1.trans h2
    calc |Real.cos _ - Real.cos _|
        ≤ 2 * C_0 * K_p * norm2 (z_x' - z_x) * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) := hcos_lip.trans hΔl
      _ ≤ 4 * C_0 * K_p * Real.exp ((1010 / 1000) * χ_p) * norm2 (z_x' - z_x) *
            Real.exp ((1010 / 1000) * χ_p * (l : ℝ)) := by
          have hexp1 : 1 ≤ Real.exp ((1010 / 1000) * χ_p) := Real.one_le_exp (by positivity)
          have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
          have hexp2 : Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) ≤ Real.exp ((1010 / 1000) * χ_p * (l : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith only [hχp, hl_nn])
          have hnn : 0 ≤ C_0 * K_p * norm2 (z_x' - z_x) := by positivity
          have : 2 * C_0 * K_p * norm2 (z_x' - z_x) ≤ 4 * C_0 * K_p * Real.exp ((1010 / 1000) * χ_p) * norm2 (z_x' - z_x) := by
            nlinarith only [hexp1, hnn]
          exact mul_le_mul this hexp2 (Real.exp_nonneg _) (by positivity)
      _ ≤ max (2 / δ₀) (4 * C_0 * K_p * Real.exp ((1010 / 1000) * χ_p)) *
            norm2 (z_x' - z_x) * Real.exp ((1010 / 1000) * χ_p * (l : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hdz_nn) (Real.exp_nonneg _)


end SmallParameterStandardMap.Rigidity.R11
