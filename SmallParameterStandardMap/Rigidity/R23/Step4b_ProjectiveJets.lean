module

public import SmallParameterStandardMap.Rigidity.R23.Step4a_ProjectivePieces

@[expose] public section

/-! # Track 5 (`R23` Part 4, Stage 4b, `≤ 600` lines): Projective jet & cutoff displacement bounds. -/
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix
namespace SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap SmallParameterStandardMap.Rigidity.CanonicalCurve

private lemma abs_det2_le_norm2_mul (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  rw [← Real.sqrt_sq_eq_abs, norm2, norm2, ← Real.sqrt_mul (by dsimp [normSq2]; positivity)]
  refine Real.sqrt_le_sqrt ?_; dsimp [det2, normSq2]; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]

private lemma abs_fst_le_norm2 (v : ℝ × ℝ) : |v.1| ≤ norm2 v := by
  dsimp [norm2, normSq2]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v.2])

private lemma abs_coordProj_le_norm2 (idx : Bool) (v : ℝ × ℝ) : |coordProj idx v| ≤ norm2 v := by
  cases idx <;> { dsimp [coordProj, norm2, normSq2]; rw [← Real.sqrt_sq_eq_abs]
                  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v.1, sq_nonneg v.2]) }

private lemma norm2_fst_zero (x : ℝ) : norm2 (x, (0 : ℝ)) = |x| := by
  simp [norm2, normSq2, sq, Real.sqrt_mul_self_eq_abs]
private lemma exp_neg_mul_assoc (a x y : ℝ) : Real.exp (-a * x * y) = Real.exp (-(a * x) * y) := by
  congr 1; ring

private lemma mul_exp_mul_le {C₁ C₂ a b c χ t u v : ℝ}
    (h1 : u ≤ C₁ * Real.exp (a * χ * t)) (h2 : v ≤ C₂ * Real.exp (b * χ * t))
    (hv : 0 ≤ v) (hC₁ : 0 ≤ C₁) (hχt : 0 ≤ χ * t) (hab : a + b ≤ c) :
    u * v ≤ (C₁ * C₂) * Real.exp (c * χ * t) := by
  have hC₂ : 0 ≤ C₂ := nonneg_of_mul_nonneg_left (hv.trans h2) (Real.exp_pos _)
  calc u * v ≤ (C₁ * Real.exp (a * χ * t)) * (C₂ * Real.exp (b * χ * t)) :=
        mul_le_mul h1 h2 hv (mul_nonneg hC₁ (Real.exp_nonneg _))
    _ = (C₁ * C₂) * Real.exp ((a + b) * (χ * t)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ (C₁ * C₂) * Real.exp (c * χ * t) := by
        rw [show c * χ * t = c * (χ * t) by ring]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hχt)) (mul_nonneg hC₁ hC₂)

private lemma sum_range_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j ≤ (1 - q)⁻¹ := by
  have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne; have h2 : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  rw [geom_sum_eq hq1.ne, show (q ^ N - 1) / (q - 1) = (1 - q ^ N) * (1 - q)⁻¹ by
    rw [← div_eq_mul_inv]; field_simp [h1, h2]; ring]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (sub_le_self 1 (pow_nonneg hq0 N)) (inv_pos.mpr (sub_pos.mpr hq1)).le

private lemma telescope_abs_le_of_decay {f : ℕ → ℝ} {C r M : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (_hM : 0 ≤ M)
    (hstep : ∀ l : ℕ, |f (l + 1) - f l| ≤ C * Real.exp (-r * (l : ℝ)))
    (hdecay : ∀ N : ℕ, |f N| ≤ M * Real.exp (-r * (N : ℝ))) :
    |f 0| ≤ C * (1 - Real.exp (-r))⁻¹ := by
  have hq0 : 0 ≤ Real.exp (-r) := (Real.exp_pos _).le
  have hq1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hN_bd : ∀ N : ℕ, |f 0| ≤ M * Real.exp (-r * (N : ℝ)) + C * (1 - Real.exp (-r))⁻¹ := by
    intro N; have htel := (Finset.sum_range_sub f N).symm
    rw [show f 0 = f N - ∑ l ∈ Finset.range N, (f (l + 1) - f l) by linarith]
    refine (abs_sub _ _).trans (add_le_add (hdecay N) ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    have hsum : ∑ l ∈ Finset.range N, |f (l + 1) - f l| ≤
        C * ∑ l ∈ Finset.range N, (Real.exp (-r)) ^ l := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ => (hstep l).trans_eq ?_
      rw [← Real.exp_natCast_mul]; congr 2; ring
    exact hsum.trans (mul_le_mul_of_nonneg_left (sum_range_geom_le hq0 hq1 N) hC)
  have h0 : Tendsto (fun N : ℕ => M * Real.exp (-r * (N : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_exp_neg_mul_nat hr).const_mul M
    rw [mul_zero] at h1; exact h1.congr fun N => by ring_nf
  exact ge_of_tendsto' (by simpa only [zero_add] using h0.add tendsto_const_nhds) hN_bd

/-! ### 4B.1. Normalized velocity & projective quadratic jet Lipschitz bounds (`O(d_z)`) -/

lemma norm_Y_and_proj_w2_lip {c_seq : ℤ → ℝ} {A A_hi d_max K_f χ₀ C_w2 : ℝ} {idx : Bool}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) (hCw2 : 0 ≤ C_w2)
    (hc_bd : ∀ j : ℕ, |c_seq j| ≤ d_max) (hA_pos : 0 < A) (hA_hi : A ≤ A_hi)
    {z₀ z₀' E Y E' Y' : ℝ × ℝ}
    (hbr : (1 : ℝ) * det2 E Y = 1) (_hbr' : (1 : ℝ) * det2 E' Y' = 1)
    (hY_coord : coordProj idx Y = 1) (hY'_coord : coordProj idx Y' = 1)
    (hE : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (_hE' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) E') ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y') ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    {w2 w2' : ℕ → ℝ × ℝ}
    (hw2_step : ∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
        (sineOrbit (fun m => A * c_seq m) z₀ l)) (w2 l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀ l).1 *
        ((matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y).1) ^ 2, 0))
    (hw2'_step : ∀ l : ℕ, w2' (l + 1) =
      matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
        (sineOrbit (fun m => A * c_seq m) z₀' l)) (w2' l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀' l).1 *
        ((matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y').1) ^ 2, 0))
    (hw2_bd : ∀ l : ℕ, norm2 (w2 l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2'_bd : ∀ l : ℕ, norm2 (w2' l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) :
    let d_z := norm2 (z₀' - z₀)
    let b := -coordProj idx (w2 0); let b' := -coordProj idx (w2' 0)
    let C_Y := (A_hi * d_max * binCTrig 1 K_f A_hi d_max χ₀ * K_f ^ 2) *
      (1 - Real.exp (-(978 / 1000) * χ₀))⁻¹
    let C_DY := binCDY 1 K_f A_hi d_max χ₀ * (1 + C_Y)
    let C_trig := binCTrig 1 K_f A_hi d_max χ₀ * (1 + C_Y)
    let C_detw := A_hi * d_max * (C_trig * K_f ^ 3 + 3 * K_f ^ 2 * C_DY) *
      (1 - Real.exp (-(1968 / 1000) * χ₀))⁻¹
    let C_w0 := C_detw + C_Y * C_w2 * (2 + K_f)
    |b| ≤ C_w2 ∧ |b'| ≤ C_w2 ∧ norm2 (Y' - Y) ≤ C_Y * d_z ∧
    norm2 ((w2' 0 + (b' - b) • Y') - w2 0) ≤ C_w0 * d_z := by
  intro d_z b b' C_Y C_DY C_trig C_detw C_w0
  let K_s : ℤ → ℝ := fun m => A * c_seq m
  let z_s := sineOrbit K_s z₀; let z_s' := sineOrbit K_s z₀'
  let M_s : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m => sineDerivMat K_s (m : ℤ) (z_s m)
  let M_s' : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m => sineDerivMat K_s (m : ℤ) (z_s' m)
  let Y_s : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀ m) Y
  let Y_s' : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀' m) Y'
  have hdz_nn : 0 ≤ d_z := Real.sqrt_nonneg _
  have hCTrig_nn := (binCTrig_pos hχ₀ le_rfl hKf hAhi hd1).le
  have hCDY_nn := (binCDY_pos hχ₀ le_rfl hKf hAhi hd1).le
  have hb_bd : |b| ≤ C_w2 := by
    dsimp [b]; rw [abs_neg]; exact (abs_coordProj_le_norm2 idx (w2 0)).trans (by simpa using hw2_bd 0)
  have hb'_bd : |b'| ≤ C_w2 := by
    dsimp [b']; rw [abs_neg]; exact (abs_coordProj_le_norm2 idx (w2' 0)).trans (by simpa using hw2'_bd 0)
  have htrig0 : ∀ l : ℕ, |Real.cos (z_s' l).1 - Real.cos (z_s l).1| ≤
      (binCTrig 1 K_f A_hi d_max χ₀ * d_z) * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) := fun l => by
    have h := sineOrbit_trig_diff_bin (A' := A) hχ₀ hKf (K_B := 1) le_rfl hd1 hAhi hc_bd
      hA_pos hA_hi hA_hi z₀' one_ne_zero (by norm_num) hbr hE hY l
    rw [sub_self, abs_zero, zero_add] at h; exact (le_add_of_nonneg_left (abs_nonneg _)).trans h
  have hK_le : ∀ l : ℕ, |K_s (l : ℤ)| ≤ A_hi * d_max := fun l => by
    dsimp [K_s]; rw [abs_mul, abs_of_pos hA_pos]
    exact mul_le_mul hA_hi (hc_bd l) (abs_nonneg _) (by linarith)
  have hY_step : ∀ l : ℕ, Y_s (l + 1) = matApp (M_s l) (Y_s l) := fun l => by
    dsimp [Y_s, M_s, sineDerivProd]; rw [matApp_mul]
  have hY'_step : ∀ l : ℕ, Y_s' (l + 1) = matApp (M_s' l) (Y_s' l) := fun l => by
    dsimp [Y_s', M_s', sineDerivProd]; rw [matApp_mul]
  have hdetY_tel : |det2 Y Y'| ≤ C_Y * d_z := by
    rw [show det2 Y Y' = det2 (Y_s 0) (Y_s' 0) by simp [Y_s, Y_s', sineDerivProd, matApp_one]]
    have hinc : ∀ l : ℕ, |det2 (Y_s (l + 1)) (Y_s' (l + 1)) - det2 (Y_s l) (Y_s' l)| ≤
        (A_hi * d_max * binCTrig 1 K_f A_hi d_max χ₀ * K_f ^ 2 * d_z) *
          Real.exp (-((978 / 1000) * χ₀) * (l : ℝ)) := fun l => by
      have hm : det2 (Y_s l) (Y_s' l) = det2 (matApp (M_s l) (Y_s l)) (matApp (M_s l) (Y_s' l)) := by
        rw [det2_matApp, det_sineDerivMat, one_mul]
      rw [show det2 (Y_s (l + 1)) (Y_s' (l + 1)) - det2 (Y_s l) (Y_s' l) =
          det2 (Y_s (l + 1)) (matApp (M_s' l) (Y_s' l) - matApp (M_s l) (Y_s' l)) by
        rw [hm, hY_step l, hY'_step l]; dsimp [det2]; ring]
      have hM_sub : norm2 (matApp (M_s' l) (Y_s' l) - matApp (M_s l) (Y_s' l)) =
          |K_s (l : ℤ)| * (|Real.cos (z_s' l).1 - Real.cos (z_s l).1| * |(Y_s' l).1|) := by
        rw [show matApp (M_s' l) (Y_s' l) - matApp (M_s l) (Y_s' l) =
            (K_s (l : ℤ) * (Real.cos (z_s' l).1 - Real.cos (z_s l).1) * (Y_s' l).1, 0) by
          ext <;> simp [M_s', M_s, sineDerivMat, matApp]; ring,
          norm2_fst_zero, abs_mul, abs_mul, mul_assoc]
      have hχl : 0 ≤ χ₀ * (l : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg l)
      have hYn1 : norm2 (Y_s (l + 1)) ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) :=
        (hY (l + 1)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by push_cast; linarith)) (by linarith))
      have hp1 := mul_exp_mul_le (htrig0 l) ((abs_fst_le_norm2 _).trans (hY' l))
        (abs_nonneg _) (by positivity) hχl (by norm_num : (1020 / 1000 : ℝ) + -(999 / 1000) ≤ 21 / 1000)
      have hp2 : norm2 (matApp (M_s' l) (Y_s' l) - matApp (M_s l) (Y_s' l)) ≤
          ((A_hi * d_max) * (binCTrig 1 K_f A_hi d_max χ₀ * d_z * K_f)) *
            Real.exp ((21 / 1000) * χ₀ * (l : ℝ)) := by
        rw [hM_sub, mul_assoc (A_hi * d_max)]
        exact mul_le_mul (hK_le l) hp1 (by positivity) (by positivity)
      exact (abs_det2_le_norm2_mul _ _).trans
        ((mul_exp_mul_le hYn1 hp2 (Real.sqrt_nonneg _) (by linarith) hχl
          (by norm_num : -(999 / 1000 : ℝ) + 21 / 1000 ≤ -(978 / 1000))).trans_eq
          (by rw [exp_neg_mul_assoc]; ring))
    have hdec : ∀ N : ℕ, |det2 (Y_s N) (Y_s' N)| ≤
        K_f ^ 2 * Real.exp (-((978 / 1000) * χ₀) * (N : ℝ)) := fun N =>
      (abs_det2_le_norm2_mul _ _).trans
        ((mul_exp_mul_le (hY N) (hY' N) (Real.sqrt_nonneg _) (by linarith)
          (mul_nonneg hχ₀.le (Nat.cast_nonneg N))
          (by norm_num : -(999 / 1000 : ℝ) + -(999 / 1000) ≤ -(978 / 1000))).trans_eq
          (by rw [exp_neg_mul_assoc]; ring))
    exact (telescope_abs_le_of_decay (by linarith : 0 < (978 / 1000) * χ₀)
      (by positivity) (sq_nonneg K_f) hinc hdec).trans_eq
      (by rw [show -((978 / 1000 : ℝ) * χ₀) = -(978 / 1000) * χ₀ by ring]; dsimp [C_Y]; ring)
  have hY_diff : norm2 (Y' - Y) ≤ C_Y * d_z := by
    have hc0 : coordProj idx (Y' - Y) = 0 := by
      cases idx <;> simp [coordProj] at hY_coord hY'_coord ⊢ <;> linarith
    rw [norm2_eq_abs_det2_of_unit_zero hY_coord hc0,
      show det2 Y (Y' - Y) = det2 Y Y' by dsimp [det2]; ring]; exact hdetY_tel
  have hCY_nn : 0 ≤ C_Y := by
    have hlt : Real.exp (-(978 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hinv : 0 ≤ (1 - Real.exp (-(978 / 1000) * χ₀))⁻¹ := (inv_pos.mpr (sub_pos.mpr hlt)).le
    dsimp [C_Y]; positivity
  have hΔ1 : |A - A| + norm2 (z₀' - z₀) + norm2 (Y' - Y) ≤ (1 + C_Y) * d_z := by
    rw [sub_self, abs_zero, zero_add]; change d_z + norm2 (Y' - Y) ≤ _; linarith
  have hY_all := fun l => two_curve_Y_diff_bound hχ₀ (K_B := 1) le_rfl hKf hAhi hd1 hc_bd
    hA_pos hA_hi hA_pos.le hA_hi one_ne_zero (by norm_num) hbr hE hY hY' hΔ1 l
  have hdetw_tel : |det2 Y' (w2' 0) - det2 Y (w2 0)| ≤ C_detw * d_z := by
    let f_dw : ℕ → ℝ := fun l => det2 (Y_s' l) (w2' l) - det2 (Y_s l) (w2 l)
    rw [show det2 Y' (w2' 0) - det2 Y (w2 0) = f_dw 0 by
      simp [f_dw, Y_s', Y_s, sineDerivProd, matApp_one]]
    have hstep_single : ∀ (z_b Y_b : ℝ × ℝ) (w_b : ℕ → ℝ × ℝ)
        (hw_s : ∀ l : ℕ, w_b (l + 1) =
          matApp (sineDerivMat K_s (l : ℤ) (sineOrbit K_s z_b l)) (w_b l) +
          (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit K_s z_b l).1 *
            ((matApp (sineDerivProd K_s z_b l) Y_b).1) ^ 2, 0)) (l : ℕ),
        det2 (matApp (sineDerivProd K_s z_b (l + 1)) Y_b) (w_b (l + 1)) -
          det2 (matApp (sineDerivProd K_s z_b l) Y_b) (w_b l) =
        (1 / 2 : ℝ) * K_s (l : ℤ) * Real.sin (sineOrbit K_s z_b l).1 *
          ((matApp (sineDerivProd K_s z_b l) Y_b).1) ^ 3 := by
      intro z_b Y_b w_b hw_s l
      set y_l := matApp (sineDerivProd K_s z_b l) Y_b
      set M_l := sineDerivMat K_s (l : ℤ) (sineOrbit K_s z_b l)
      have hy_next : matApp (sineDerivProd K_s z_b (l + 1)) Y_b = matApp M_l y_l := by
        dsimp [y_l, M_l, sineDerivProd]; rw [matApp_mul]
      have hdet_M : det2 y_l (w_b l) = det2 (matApp M_l y_l) (matApp M_l (w_b l)) := by
        rw [det2_matApp, det_sineDerivMat, one_mul]
      rw [hy_next, hw_s l, hdet_M]; dsimp [det2, K_s]
      rw [show (matApp M_l y_l).2 = y_l.1 by simp [M_l, sineDerivMat, matApp]]; ring
    have hinc : ∀ l : ℕ, |f_dw (l + 1) - f_dw l| ≤
        (A_hi * d_max * (C_trig * K_f ^ 3 + 3 * K_f ^ 2 * C_DY) * d_z) *
          Real.exp (-((1968 / 1000) * χ₀) * (l : ℝ)) := fun l => by
      rw [show f_dw (l + 1) - f_dw l = (1 / 2 : ℝ) * K_s (l : ℤ) *
            (Real.sin (z_s' l).1 * ((Y_s' l).1) ^ 3 - Real.sin (z_s l).1 * ((Y_s l).1) ^ 3) by
        dsimp [f_dw, Y_s', Y_s, z_s', z_s]
        linarith [hstep_single z₀' Y' w2' hw2'_step l, hstep_single z₀ Y w2 hw2_step l],
        abs_mul, abs_mul]
      have hχl : 0 ≤ χ₀ * (l : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg l)
      have hsin_diff : |Real.sin (z_s' l).1 - Real.sin (z_s l).1| ≤
          (C_trig * d_z) * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) :=
        ((le_add_of_nonneg_right (abs_nonneg _)).trans (hY_all l).1).trans_eq (by dsimp [C_trig]; ring)
      have hy_diff : |(Y_s' l).1 - (Y_s l).1| ≤
          (C_DY * d_z) * Real.exp ((30 / 1000) * χ₀ * (l : ℝ)) :=
        ((abs_fst_le_norm2 (Y_s' l - Y_s l)).trans (hY_all l).2).trans_eq (by dsimp [C_DY]; ring)
      have hy_bd := (abs_fst_le_norm2 _).trans (hY l)
      have hy'_bd := (abs_fst_le_norm2 _).trans (hY' l)
      have hp3 : |((Y_s' l).1) ^ 3| ≤ K_f ^ 3 * Real.exp (-(2997 / 1000) * χ₀ * (l : ℝ)) := by
        rw [abs_pow]; refine (pow_le_pow_left₀ (abs_nonneg _) hy'_bd 3).trans_eq ?_
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
      have hp2 : |((Y_s' l).1) ^ 2 + (Y_s' l).1 * (Y_s l).1 + ((Y_s l).1) ^ 2| ≤
          (3 * K_f ^ 2) * Real.exp (-(1998 / 1000) * χ₀ * (l : ℝ)) := by
        set E1 := K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))
        have hE1_sq : E1 ^ 2 = K_f ^ 2 * Real.exp (-(1998 / 1000) * χ₀ * (l : ℝ)) := by
          dsimp [E1]; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
        have ha1 : |((Y_s' l).1) ^ 2| ≤ E1 ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy'_bd 2
        have ha2 : |(Y_s' l).1 * (Y_s l).1| ≤ E1 ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul hy'_bd hy_bd (abs_nonneg _) (by positivity)
        have ha3 : |((Y_s l).1) ^ 2| ≤ E1 ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy_bd 2
        have htri := (abs_add_le (((Y_s' l).1) ^ 2 + (Y_s' l).1 * (Y_s l).1) (((Y_s l).1) ^ 2)).trans
          (add_le_add (abs_add_le _ _) le_rfl)
        linarith
      have ht1 := mul_exp_mul_le hsin_diff hp3 (abs_nonneg _) (by dsimp [C_trig]; positivity) hχl
        (by norm_num : (1020 / 1000 : ℝ) + -(2997 / 1000) ≤ -(1968 / 1000))
      have ht2_in := mul_exp_mul_le hy_diff hp2 (abs_nonneg _) (by dsimp [C_DY]; positivity) hχl
        (by norm_num : (30 / 1000 : ℝ) + -(1998 / 1000) ≤ -(1968 / 1000))
      have ht2 : |Real.sin (z_s l).1| * (|(Y_s' l).1 - (Y_s l).1| *
            |((Y_s' l).1) ^ 2 + (Y_s' l).1 * (Y_s l).1 + ((Y_s l).1) ^ 2|) ≤
          ((C_DY * d_z) * (3 * K_f ^ 2)) * Real.exp (-(1968 / 1000) * χ₀ * (l : ℝ)) := by
        simpa only [one_mul] using mul_le_mul (Real.abs_sin_le_one (z_s l).1) ht2_in
          (by positivity) zero_le_one
      have hcube : |Real.sin (z_s' l).1 * ((Y_s' l).1) ^ 3 -
            Real.sin (z_s l).1 * ((Y_s l).1) ^ 3| ≤
          ((C_trig * K_f ^ 3 + 3 * K_f ^ 2 * C_DY) * d_z) *
            Real.exp (-((1968 / 1000) * χ₀) * (l : ℝ)) := by
        rw [show Real.sin (z_s' l).1 * ((Y_s' l).1) ^ 3 - Real.sin (z_s l).1 * ((Y_s l).1) ^ 3 =
            (Real.sin (z_s' l).1 - Real.sin (z_s l).1) * ((Y_s' l).1) ^ 3 +
            Real.sin (z_s l).1 * (((Y_s' l).1 - (Y_s l).1) *
              (((Y_s' l).1) ^ 2 + (Y_s' l).1 * (Y_s l).1 + ((Y_s l).1) ^ 2)) by ring]
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_mul]
        exact (add_le_add ht1 ht2).trans_eq (by rw [exp_neg_mul_assoc]; ring)
      have hhalf_K : |(1 / 2 : ℝ)| * |K_s (l : ℤ)| ≤ A_hi * d_max :=
        (mul_le_mul (by norm_num : |(1 / 2 : ℝ)| ≤ 1) (hK_le l) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      exact (mul_le_mul hhalf_K hcube (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hdec : ∀ N : ℕ, |f_dw N| ≤
        (2 * K_f * C_w2) * Real.exp (-((1968 / 1000) * χ₀) * (N : ℝ)) := fun N => by
      have hχN : 0 ≤ χ₀ * (N : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg N)
      have hb_one : ∀ {y w : ℝ × ℝ},
          norm2 y ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * (N : ℝ)) →
          norm2 w ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (N : ℝ)) →
          |det2 y w| ≤ (K_f * C_w2) * Real.exp (-((1968 / 1000) * χ₀) * (N : ℝ)) :=
        fun hy hw => (abs_det2_le_norm2_mul _ _).trans
          ((mul_exp_mul_le hy hw (Real.sqrt_nonneg _) (by linarith) hχN
            (by norm_num : -(999 / 1000 : ℝ) + -(1996 / 1000) ≤ -(1968 / 1000))).trans_eq
            (by rw [exp_neg_mul_assoc]))
      refine (abs_sub _ _).trans ?_; linarith [hb_one (hY' N) (hw2'_bd N), hb_one (hY N) (hw2_bd N)]
    exact (telescope_abs_le_of_decay (by linarith : 0 < (1968 / 1000) * χ₀)
      (by dsimp [C_trig, C_DY]; positivity) (by positivity) hinc hdec).trans_eq
      (by rw [show -((1968 / 1000 : ℝ) * χ₀) = -(1968 / 1000) * χ₀ by ring]; dsimp [C_detw]; ring)
  let wp := w2 0 + b • Y; let wp' := w2' 0 + b' • Y'
  have hwp_coord : coordProj idx (wp' - wp) = 0 := by
    cases idx <;> simp [coordProj, wp, wp', b, b'] at hY_coord hY'_coord ⊢ <;>
      { rw [hY_coord, hY'_coord]; ring }
  have hwp'_bd : norm2 wp' ≤ C_w2 * (1 + K_f) := by
    refine (norm2_add_le _ _).trans ?_; rw [norm2_smul]
    have hY'0 : norm2 Y' ≤ K_f := by simpa [sineDerivProd, matApp_one] using hY' 0
    have hw2'0 : norm2 (w2' 0) ≤ C_w2 := by simpa using hw2'_bd 0
    linarith [mul_le_mul hb'_bd hY'0 (Real.sqrt_nonneg _) hCw2]
  have hwp_diff : norm2 (wp' - wp) ≤ (C_detw + C_Y * C_w2 * (1 + K_f)) * d_z := by
    rw [norm2_eq_abs_det2_of_unit_zero hY_coord hwp_coord,
      show det2 Y (wp' - wp) = (det2 Y' (w2' 0) - det2 Y (w2 0)) - det2 (Y' - Y) wp' by
        dsimp [wp, wp', det2]; ring]
    refine (abs_sub _ _).trans ?_
    linarith [(abs_det2_le_norm2_mul (Y' - Y) wp').trans
      (mul_le_mul hY_diff hwp'_bd (Real.sqrt_nonneg _) (by positivity))]
  refine ⟨hb_bd, hb'_bd, hY_diff, ?_⟩
  rw [show (w2' 0 + (b' - b) • Y') - w2 0 = (wp' - wp) + (-b) • (Y' - Y) by
    dsimp [wp, wp']; ext <;> simp <;> ring]
  refine (norm2_add_le _ _).trans ?_; rw [norm2_smul, abs_neg]
  exact (add_le_add hwp_diff (mul_le_mul hb_bd hY_diff (Real.sqrt_nonneg _) hCw2)).trans_eq
    (by dsimp [C_w0]; ring)

/-! ### 4B.2. Second-jet difference & relative parameter `|b' - b|` exponential decay -/

private lemma extract_rel_param_from_w2_diff {K_f χ₀ C_w2 C_Dw2 d_z h : ℝ}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hCw2 : 0 ≤ C_w2) (hCDw2_nn : 0 ≤ C_Dw2)
    (hdz_pos : 0 < d_z) (hdz_le1 : d_z ≤ 1) {E_s' Y_s' w2 w2' : ℕ → ℝ × ℝ}
    (hbr_k_all : ∀ k : ℕ, det2 (E_s' k) (Y_s' k) = 1)
    (hE' : ∀ k : ℕ, norm2 (E_s' k) ≤ K_f * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)))
    (hw2_bd : ∀ k : ℕ, norm2 (w2 k) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (k : ℝ)))
    (hw2'_bd : ∀ k : ℕ, norm2 (w2' k) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (k : ℝ)))
    (hw2_diff : ∀ k : ℕ, norm2 ((w2' k + h • Y_s' k) - w2 k) ≤
      C_Dw2 * d_z * Real.exp (-(941 / 1000) * χ₀ * (k : ℝ))) :
    let n : ℕ := ⌊(93 / 100 : ℝ) * Real.log (1 / d_z) / χ₀⌋₊
    Real.exp (-(1100 / 1000) * χ₀ * (n : ℝ)) ≤ Real.exp ((1100 / 1000) * χ₀) * d_z ∧
    ∀ m ≤ n, |h| ≤ (K_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)) *
      Real.exp (-(997 / 1000) * χ₀ * (m : ℝ)) := by
  intro n; set L_log := Real.log (1 / d_z)
  have hL_nn : 0 ≤ L_log := Real.log_nonneg ((one_le_div hdz_pos).mpr hdz_le1)
  have hexp_negL : Real.exp (-L_log) = d_z := by
    rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_one hdz_pos), one_div, inv_inv]
  have hn_hi : (n : ℝ) ≤ (93 / 100 : ℝ) * L_log / χ₀ :=
    Nat.floor_le (div_nonneg (by positivity) hχ₀.le)
  have hn_lo : (93 / 100 : ℝ) * L_log / χ₀ - 1 ≤ (n : ℝ) := by
    have hlt : (93 / 100 : ℝ) * L_log / χ₀ ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    linarith only [hlt]
  have hterm_n : Real.exp (-(1100 / 1000) * χ₀ * (n : ℝ)) ≤
      Real.exp ((1100 / 1000) * χ₀) * d_z := by
    have hm := mul_le_mul_of_nonneg_left hn_lo hχ₀.le
    rw [mul_sub, mul_div_cancel₀ _ hχ₀.ne', mul_one] at hm
    rw [← hexp_negL, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hm, hL_nn])
  set k : ℕ := ⌊(94 / 100 : ℝ) * L_log / χ₀⌋₊
  have hk_hi : χ₀ * (k : ℝ) ≤ (94 / 100 : ℝ) * L_log := by
    have hm := mul_le_mul_of_nonneg_left
      (Nat.floor_le (div_nonneg (by positivity) hχ₀.le) : (k : ℝ) ≤ _) hχ₀.le
    rwa [mul_div_cancel₀ _ hχ₀.ne'] at hm
  have hk_lo : (94 / 100 : ℝ) * L_log - χ₀ ≤ χ₀ * (k : ℝ) := by
    have hlt : (94 / 100 : ℝ) * L_log / χ₀ ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hm := mul_le_mul_of_nonneg_left
      (by linarith only [hlt] : (94 / 100 : ℝ) * L_log / χ₀ - 1 ≤ (k : ℝ)) hχ₀.le
    rwa [mul_sub, mul_div_cancel₀ _ hχ₀.ne', mul_one] at hm
  have hlhs : |h| ≤ (K_f * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ))) * (|h| * norm2 (Y_s' k)) := by
    have h1 : (1 : ℝ) ≤ (K_f * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ))) * norm2 (Y_s' k) := by
      calc (1 : ℝ) = |det2 (E_s' k) (Y_s' k)| := by rw [hbr_k_all k, abs_one]
        _ ≤ norm2 (E_s' k) * norm2 (Y_s' k) := abs_det2_le_norm2_mul _ _
        _ ≤ (K_f * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ))) * norm2 (Y_s' k) :=
            mul_le_mul_of_nonneg_right (hE' k) (Real.sqrt_nonneg _)
    exact (mul_one |h|).symm.trans_le
      ((mul_le_mul_of_nonneg_left h1 (abs_nonneg h)).trans_eq (by ring))
  have hh_norm : |h| * norm2 (Y_s' k) ≤
      C_Dw2 * d_z * Real.exp (-(941 / 1000) * χ₀ * (k : ℝ)) +
        2 * C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (k : ℝ)) := by
    rw [← norm2_smul, show h • Y_s' k = ((w2' k + h • Y_s' k) - w2 k) + (w2 k - w2' k) by
      ext <;> dsimp <;> ring]
    exact ((norm2_add_le _ _).trans (add_le_add (hw2_diff k)
      ((norm2_sub_le _ _).trans (add_le_add (hw2_bd k) (hw2'_bd k))))).trans_eq (by ring)
  have hh_L : |h| ≤ (K_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)) *
      Real.exp (-(935 / 1000) * L_log) := by
    have hmul := mul_le_mul_of_nonneg_left hh_norm
      (by positivity : 0 ≤ K_f * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)))
    have he1 : d_z * (Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)) *
        Real.exp (-(941 / 1000) * χ₀ * (k : ℝ))) ≤ Real.exp (-(935 / 1000) * L_log) := by
      rw [← hexp_negL, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hk_hi, hL_nn])
    have he2 : Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)) *
        Real.exp (-(1996 / 1000) * χ₀ * (k : ℝ)) ≤
        Real.exp χ₀ * Real.exp (-(935 / 1000) * L_log) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hk_lo, hL_nn, hχ₀])
    calc |h| ≤ (K_f * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ))) *
            (C_Dw2 * d_z * Real.exp (-(941 / 1000) * χ₀ * (k : ℝ)) +
              2 * C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (k : ℝ))) := hlhs.trans hmul
      _ = K_f * C_Dw2 * (d_z * (Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)) *
            Real.exp (-(941 / 1000) * χ₀ * (k : ℝ)))) +
          K_f * (2 * C_w2) * (Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)) *
            Real.exp (-(1996 / 1000) * χ₀ * (k : ℝ))) := by ring
      _ ≤ K_f * C_Dw2 * Real.exp (-(935 / 1000) * L_log) +
          K_f * (2 * C_w2) * (Real.exp χ₀ * Real.exp (-(935 / 1000) * L_log)) :=
          add_le_add (mul_le_mul_of_nonneg_left he1 (by positivity))
            (mul_le_mul_of_nonneg_left he2 (by positivity))
      _ = (K_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)) * Real.exp (-(935 / 1000) * L_log) := by ring
  refine ⟨hterm_n, fun m hm => hh_L.trans ?_⟩
  have hm_hi : χ₀ * (m : ℝ) ≤ (93 / 100 : ℝ) * L_log := by
    have hm1 := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hm).trans hn_hi) hχ₀.le
    rwa [mul_div_cancel₀ _ hχ₀.ne'] at hm1
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hm_hi, hL_nn])) (by positivity)

lemma rel_proj_param_exp_bound {c_seq : ℤ → ℝ} {A A_hi d_max K_f χ₀ C_w2 C_Y C_w0 : ℝ}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCw2 : 0 ≤ C_w2) (hCY : 0 ≤ C_Y) (hCw0 : 0 ≤ C_w0)
    (hc_bd : ∀ j : ℕ, |c_seq j| ≤ d_max) (hA_pos : 0 < A) (hA_hi : A ≤ A_hi)
    {z₀ z₀' E Y E' Y' : ℝ × ℝ} {h : ℝ}
    (_hbr : (1 : ℝ) * det2 E Y = 1) (hbr' : (1 : ℝ) * det2 E' Y' = 1)
    (_hE : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hE' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) E') ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y') ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    {w2 w2' : ℕ → ℝ × ℝ}
    (hw2_step : ∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
        (sineOrbit (fun m => A * c_seq m) z₀ l)) (w2 l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀ l).1 *
        ((matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y).1) ^ 2, 0))
    (hw2'_step : ∀ l : ℕ, w2' (l + 1) =
      matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
        (sineOrbit (fun m => A * c_seq m) z₀' l)) (w2' l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀' l).1 *
        ((matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y').1) ^ 2, 0))
    (hw2_bd : ∀ l : ℕ, norm2 (w2 l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2'_bd : ∀ l : ℕ, norm2 (w2' l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hY_lip : norm2 (Y' - Y) ≤ C_Y * norm2 (z₀' - z₀))
    (hw0_lip : norm2 ((w2' 0 + h • Y') - w2 0) ≤ C_w0 * norm2 (z₀' - z₀)) :
    let d_z := norm2 (z₀' - z₀); let Δ_0 := (1 + C_Y + C_w0) * d_z
    let C_Dw2 := binCDw2 1 K_f A_hi d_max χ₀ C_w2 * (1 + C_Y + C_w0)
    let C_h := K_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)
    (∀ l : ℕ,
      (w2' (l + 1) + h • matApp (sineDerivProd (fun m => A * c_seq m) z₀' (l + 1)) Y') =
        matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
          (sineOrbit (fun m => A * c_seq m) z₀' l))
          (w2' l + h • matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y') +
        (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀' l).1 *
          ((matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y').1) ^ 2, 0)) ∧
    (∀ l : ℕ,
      norm2 ((w2' l + h • matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y') - w2 l) ≤
        binCDw2 1 K_f A_hi d_max χ₀ C_w2 * Δ_0 * Real.exp (-(941 / 1000) * χ₀ * (l : ℝ))) ∧
    (0 < d_z → d_z ≤ 1 →
      let n : ℕ := ⌊(93 / 100 : ℝ) * Real.log (1 / d_z) / χ₀⌋₊
      Real.exp (-(1100 / 1000) * χ₀ * (n : ℝ)) ≤ Real.exp ((1100 / 1000) * χ₀) * d_z ∧
      ∀ m ≤ n, |h| ≤ C_h * Real.exp (-(997 / 1000) * χ₀ * (m : ℝ))) := by
  intro d_z Δ_0 C_Dw2 C_h
  let K_s : ℤ → ℝ := fun m => A * c_seq m
  let z_s := sineOrbit K_s z₀; let z_s' := sineOrbit K_s z₀'
  let M_s : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m => sineDerivMat K_s (m : ℤ) (z_s m)
  let M_s' : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m => sineDerivMat K_s (m : ℤ) (z_s' m)
  let E_s' : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀' m) E'
  let Y_s : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀ m) Y
  let Y_s' : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀' m) Y'
  let w2_tilde : ℕ → ℝ × ℝ := fun m => w2' m + h • Y_s' m
  have hw2t_step : ∀ l : ℕ, w2_tilde (l + 1) = matApp (M_s' l) (w2_tilde l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (z_s' l).1 * ((Y_s' l).1) ^ 2, 0) := fun l => by
    have hy' : Y_s' (l + 1) = matApp (M_s' l) (Y_s' l) := by
      dsimp [Y_s', M_s', sineDerivProd]; rw [matApp_mul]
    have hw' : w2' (l + 1) = matApp (M_s' l) (w2' l) +
        (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (z_s' l).1 * ((Y_s' l).1) ^ 2, 0) := hw2'_step l
    dsimp only [w2_tilde]; rw [hw', hy']; ext <;> simp [matApp] <;> ring
  have hdz_nn : 0 ≤ d_z := Real.sqrt_nonneg _
  have hΔ0_nn : 0 ≤ Δ_0 := by dsimp [Δ_0]; positivity
  have hΔ1_swap : |A - A| + norm2 (z₀ - z₀') + norm2 (Y - Y') ≤ Δ_0 := by
    rw [sub_self, abs_zero, zero_add,
      show z₀ - z₀' = -(z₀' - z₀) by abel, norm2_neg,
      show Y - Y' = -(Y' - Y) by abel, norm2_neg]
    dsimp [Δ_0, d_z] at hY_lip ⊢; nlinarith
  have hY_swap := fun m => two_curve_Y_diff_bound hχ₀ (K_B := 1) le_rfl hKf hAhi hd1 hc_bd
    hA_pos hA_hi hA_pos.le hA_hi one_ne_zero (by norm_num) hbr' hE' hY' hY hΔ1_swap m
  let v : ℕ → ℝ × ℝ := fun m => w2 m - w2_tilde m
  let g2 : ℕ → ℝ × ℝ := fun m =>
    (matApp (M_s m) (w2 m) - matApp (M_s' m) (w2 m)) +
      (-(1 / 2 : ℝ) * (K_s m * Real.sin (z_s m).1 * ((Y_s m).1) ^ 2 -
        K_s m * Real.sin (z_s' m).1 * ((Y_s' m).1) ^ 2), 0)
  have hv_step : ∀ m : ℕ, v (m + 1) = matApp (M_s' m) (v m) + g2 m := fun m => by
    have hw : w2 (m + 1) = matApp (M_s m) (w2 m) +
        (-(1 / 2 : ℝ) * (K_s m) * Real.sin (z_s m).1 * ((Y_s m).1) ^ 2, 0) := hw2_step m
    dsimp only [v, g2]; rw [hw, hw2t_step m]; ext <;> simp [K_s, matApp] <;> ring
  have hv_zero : Tendsto (fun m : ℕ => norm2 (v m)) atTop (𝓝 0) := by
    have hbd : ∀ m : ℕ, norm2 (v m) ≤
        (2 * C_w2 + |h| * K_f) * Real.exp (-((999 / 1000) * χ₀) * (m : ℝ)) := fun m => by
      have hχm : 0 ≤ χ₀ * (m : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg m)
      have hex : Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)) ≤
          Real.exp (-((999 / 1000) * χ₀) * (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have h1 := (hw2_bd m).trans (mul_le_mul_of_nonneg_left hex hCw2)
      have h2 := (hw2'_bd m).trans (mul_le_mul_of_nonneg_left hex hCw2)
      have h3 : norm2 (h • Y_s' m) ≤ (|h| * K_f) * Real.exp (-((999 / 1000) * χ₀) * (m : ℝ)) := by
        rw [norm2_smul]
        exact (mul_le_mul_of_nonneg_left (hY' m) (abs_nonneg h)).trans_eq
          (by rw [exp_neg_mul_assoc]; ring)
      have htri := (norm2_sub_le (w2 m) (w2_tilde m)).trans (add_le_add le_rfl (norm2_add_le _ _))
      dsimp only [v]; linarith only [htri, h1, h2, h3]
    have hz := (tendsto_exp_neg_mul_nat (c := (999 / 1000) * χ₀) (by linarith)).const_mul
      (2 * C_w2 + |h| * K_f)
    rw [mul_zero] at hz; exact squeeze_zero (fun _ => Real.sqrt_nonneg _) hbd hz
  have hg2_bd : ∀ m : ℕ, norm2 (g2 m) ≤
      ((binCM 1 K_f A_hi d_max χ₀ * (C_w2 + K_f ^ 2) +
          A_hi * d_max * K_f * binCDY 1 K_f A_hi d_max χ₀) * Δ_0) *
        Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := fun m => by
    have hχm : 0 ≤ χ₀ * (m : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg m)
    have hCM_nn := (binCM_pos hχ₀ le_rfl hKf hAhi hd1).le
    have hCDY_nn := (binCDY_pos hχ₀ le_rfl hKf hAhi hd1).le
    have hK_le : |K_s m| ≤ A_hi * d_max := by
      dsimp [K_s]; rw [abs_mul, abs_of_pos hA_pos]
      exact mul_le_mul hA_hi (hc_bd m) (abs_nonneg _) (by linarith)
    have hcos_k := kick_trig_diff_le hχ₀ (K_B := 1) le_rfl hKf hAhi hd1 hΔ0_nn (hc_bd m)
      hA_pos hA_hi (by rw [sub_self, abs_zero]; exact hΔ0_nn) m Real.cos Real.abs_cos_le_one
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hY_swap m).1)
    have hsin_k := kick_trig_diff_le hχ₀ (K_B := 1) le_rfl hKf hAhi hd1 hΔ0_nn (hc_bd m)
      hA_pos hA_hi (by rw [sub_self, abs_zero]; exact hΔ0_nn) m Real.sin Real.abs_sin_le_one
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (hY_swap m).1)
    have hp1 : norm2 (matApp (M_s m) (w2 m) - matApp (M_s' m) (w2 m)) ≤
        (binCM 1 K_f A_hi d_max χ₀ * C_w2 * Δ_0) * Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
      rw [show matApp (M_s m) (w2 m) - matApp (M_s' m) (w2 m) =
          ((A * c_seq m * Real.cos (z_s m).1 - A * c_seq m * Real.cos (z_s' m).1) * (w2 m).1, 0) by
        ext <;> simp [M_s, M_s', K_s, sineDerivMat, matApp]; ring, norm2_fst_zero, abs_mul]
      exact (mul_exp_mul_le hcos_k ((abs_fst_le_norm2 (w2 m)).trans (hw2_bd m))
        (abs_nonneg _) (by positivity) hχm
        (by norm_num : (1020 / 1000 : ℝ) + -(1996 / 1000) ≤ -(950 / 1000))).trans_eq (by ring)
    have hp2 : norm2 (-(1 / 2 : ℝ) * (K_s m * Real.sin (z_s m).1 * ((Y_s m).1) ^ 2 -
          K_s m * Real.sin (z_s' m).1 * ((Y_s' m).1) ^ 2), (0 : ℝ)) ≤
        ((binCM 1 K_f A_hi d_max χ₀ * K_f ^ 2 +
            A_hi * d_max * K_f * binCDY 1 K_f A_hi d_max χ₀) * Δ_0) *
          Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
      rw [norm2_fst_zero, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num,
        show K_s m * Real.sin (z_s m).1 * ((Y_s m).1) ^ 2 -
            K_s m * Real.sin (z_s' m).1 * ((Y_s' m).1) ^ 2 =
          (A * c_seq m * Real.sin (z_s m).1 - A * c_seq m * Real.sin (z_s' m).1) * ((Y_s m).1) ^ 2 +
          K_s m * Real.sin (z_s' m).1 * (((Y_s m).1 - (Y_s' m).1) * ((Y_s m).1 + (Y_s' m).1)) by
          dsimp [K_s]; ring]
      have hy_m := (abs_fst_le_norm2 _).trans (hY m)
      have hy'_m := (abs_fst_le_norm2 _).trans (hY' m)
      have hysq : |((Y_s m).1) ^ 2| ≤ K_f ^ 2 * Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) := by
        rw [abs_pow]; refine (pow_le_pow_left₀ (abs_nonneg _) hy_m 2).trans_eq ?_
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
      have hysum : |(Y_s m).1 + (Y_s' m).1| ≤ (2 * K_f) * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) :=
        ((abs_add_le _ _).trans (add_le_add hy_m hy'_m)).trans_eq (by ring)
      have hydiff := (abs_fst_le_norm2 (Y_s m - Y_s' m)).trans (hY_swap m).2
      have ha1 : |(A * c_seq m * Real.sin (z_s m).1 - A * c_seq m * Real.sin (z_s' m).1) *
            ((Y_s m).1) ^ 2| ≤
          (binCM 1 K_f A_hi d_max χ₀ * K_f ^ 2 * Δ_0) *
            Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
        rw [abs_mul]
        exact (mul_exp_mul_le hsin_k hysq (abs_nonneg _) (by positivity) hχm
          (by norm_num : (1020 / 1000 : ℝ) + -(1998 / 1000) ≤ -(950 / 1000))).trans_eq (by ring)
      have hprod_y := mul_exp_mul_le hydiff hysum (abs_nonneg _) (by positivity) hχm
        (by norm_num : (30 / 1000 : ℝ) + -(999 / 1000) ≤ -(950 / 1000))
      have hks : |K_s m| * |Real.sin (z_s' m).1| ≤ A_hi * d_max :=
        (mul_le_mul hK_le (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have ha2 : |K_s m * Real.sin (z_s' m).1 *
            (((Y_s m).1 - (Y_s' m).1) * ((Y_s m).1 + (Y_s' m).1))| ≤
          2 * ((A_hi * d_max * K_f * binCDY 1 K_f A_hi d_max χ₀ * Δ_0) *
            Real.exp (-(950 / 1000) * χ₀ * (m : ℝ))) := by
        have habs : |K_s m * Real.sin (z_s' m).1 *
              (((Y_s m).1 - (Y_s' m).1) * ((Y_s m).1 + (Y_s' m).1))| =
            (|K_s m| * |Real.sin (z_s' m).1|) * (|(Y_s m - Y_s' m).1| * |(Y_s m).1 + (Y_s' m).1|) := by
          change |(K_s m * Real.sin (z_s' m).1) * ((Y_s m - Y_s' m).1 * ((Y_s m).1 + (Y_s' m).1))| = _
          simp only [abs_mul, mul_assoc]
        rw [habs]; exact (mul_le_mul hks hprod_y (by positivity) (by positivity)).trans_eq (by ring)
      have htri := (abs_add_le _ _).trans (add_le_add ha1 ha2)
      have hU : 0 ≤ (binCM 1 K_f A_hi d_max χ₀ * K_f ^ 2 * Δ_0) *
          Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by positivity
      rw [show ((binCM 1 K_f A_hi d_max χ₀ * K_f ^ 2 +
            A_hi * d_max * K_f * binCDY 1 K_f A_hi d_max χ₀) * Δ_0) *
          Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) =
        (binCM 1 K_f A_hi d_max χ₀ * K_f ^ 2 * Δ_0) * Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) +
        (A_hi * d_max * K_f * binCDY 1 K_f A_hi d_max χ₀ * Δ_0) *
          Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) by ring]
      linarith only [htri, hU]
    exact (norm2_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
  have hw2_diff_all : ∀ l : ℕ, norm2 (w2_tilde l - w2 l) ≤
      binCDw2 1 K_f A_hi d_max χ₀ C_w2 * Δ_0 * Real.exp (-(941 / 1000) * χ₀ * (l : ℝ)) := fun l => by
    have hCM_nn := (binCM_pos hχ₀ le_rfl hKf hAhi hd1).le
    have hCDY_nn := (binCDY_pos hχ₀ le_rfl hKf hAhi hd1).le
    have hgr := green_kernel_inhomog_bound (M_seq := M_s') (E_seq := E_s') (Y_seq := Y_s')
      (d₀ := 1) hχ₀ hKf (by positivity) (by norm_num : |-(950 / 1000 : ℝ)| ≤ 95 / 100)
      (fun m => det_sineDerivMat K_s (m : ℤ) (z_s' m))
      (fun m => by dsimp [E_s', M_s', sineDerivProd]; rw [matApp_mul])
      (fun m => by dsimp [Y_s', M_s', sineDerivProd]; rw [matApp_mul])
      (by simpa [E_s', Y_s', sineDerivProd, matApp_one] using hbr')
      hE' hY' hv_step hv_zero hg2_bd l
    rw [show max (-(950 / 1000 : ℝ) + 9 / 1000) (-(990 / 1000)) = -(941 / 1000) by norm_num] at hgr
    have hv0_le : norm2 (v 0) ≤ Δ_0 := by
      rw [show v 0 = -((w2' 0 + h • Y') - w2 0) by
        dsimp [v, w2_tilde, Y_s', sineDerivProd]; rw [matApp_one]; abel, norm2_neg]
      exact hw0_lip.trans (by dsimp [Δ_0, d_z]; nlinarith)
    have hCG_le : 8 * |(1 : ℝ)| * K_f ^ 2 *
        (1 + (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀)) ≤ binCGreen 1 K_f χ₀ := by
      unfold binCGreen; rw [abs_one]
    have hCG_nn := (binCGreen_pos hχ₀ le_rfl hKf).le
    rw [show w2_tilde l - w2 l = -(v l) by dsimp [v]; abel, norm2_neg]
    refine hgr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    exact (mul_le_mul hCG_le (add_le_add hv0_le le_rfl)
      (add_nonneg (Real.sqrt_nonneg _) (by positivity)) hCG_nn).trans_eq (by unfold binCDw2; ring)
  refine ⟨hw2t_step, hw2_diff_all, fun hdz_pos hdz_le1 => ?_⟩
  exact extract_rel_param_from_w2_diff hχ₀ hKf hCw2
    (mul_nonneg (binCDw2_pos hχ₀ le_rfl hKf hAhi hd1 hCw2).le (by positivity))
    hdz_pos hdz_le1
    (fun k => by rw [det2_matApp, det_sineDerivProd]; linarith only [hbr'])
    hE' hw2_bd hw2'_bd
    (fun k => (hw2_diff_all k).trans_eq (show
      binCDw2 1 K_f A_hi d_max χ₀ C_w2 * ((1 + C_Y + C_w0) * d_z) * _ =
      (binCDw2 1 K_f A_hi d_max χ₀ C_w2 * (1 + C_Y + C_w0)) * d_z * _ by ring))

end SmallParameterStandardMap.Rigidity.R23
