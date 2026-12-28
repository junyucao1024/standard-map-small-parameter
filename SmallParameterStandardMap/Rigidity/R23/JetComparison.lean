module

public import SmallParameterStandardMap.Rigidity.R23.StripBounds

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix

namespace SmallParameterStandardMap.Rigidity.R23

open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 5e. Two-curve jet & displacement comparison without `E' - E` or `log(1/d_jet)` cutoff -/

/-- Uniform schedule kick magnitude bound `max 1 |γ|` (or `1` for `.constant`). -/
noncomputable def schedEntryMax : SineSchedule → ℝ
  | .constant => 1
  | .alternating γ => max 1 |γ|

lemma one_le_schedEntryMax (d : SineSchedule) : 1 ≤ schedEntryMax d := by
  cases d with
  | constant => norm_num [schedEntryMax]
  | alternating γ => exact le_max_left 1 |γ|

lemma abs_entry_le_schedEntryMax (d : SineSchedule) (k : ℕ) :
    |d.entry k| ≤ schedEntryMax d := by
  cases d with
  | constant => simp [SineSchedule.entry, schedEntryMax]
  | alternating γ =>
    simp only [SineSchedule.entry, schedEntryMax]
    split_ifs
    · rw [abs_one]; exact le_max_left 1 |γ|
    · exact le_max_right 1 |γ|

noncomputable def binCw2All (K_max K_f C_q χ₀ : ℝ) (i_cut : ℕ) : ℝ :=
  (6 * K_max + 1) ^ i_cut * (100 * C_q + 6 * K_max ^ 2 * K_f ^ 2) *
    Real.exp ((1996 / 1000) * χ₀ * (i_cut : ℝ))

/-- Extends the late second-jet bound `norm2 (w2 l) ≤ 100 * C_q * exp (-1.996 * χ₀ * l)` (`l ≥ i_cut`)
to ALL `l : ℕ` by `i_cut - l` backward linear steps. -/
lemma w2_all_bound {K_seq : ℤ → ℝ} {z₀ Y : ℝ × ℝ} {w2 : ℕ → ℝ × ℝ}
    {K_max K_f C_q χ₀ : ℝ} {i_cut : ℕ}
    (hχ₀ : 0 < χ₀) (hKm : 1 ≤ K_max) (hKf : 1 ≤ K_f) (hCq : 0 ≤ C_q)
    (hK_bd : ∀ l : ℕ, |K_seq (l : ℤ)| ≤ K_max)
    (hY_bd : ∀ l : ℕ, norm2 (matApp (sineDerivProd K_seq z₀ l) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hw2_step : ∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat K_seq (l : ℤ) (sineOrbit K_seq z₀ l)) (w2 l) +
        (-(1 / 2 : ℝ) * K_seq (l : ℤ) * Real.sin (sineOrbit K_seq z₀ l).1 *
          ((matApp (sineDerivProd K_seq z₀ l) Y).1) ^ 2, 0))
    (hw2_late : ∀ l ≥ i_cut, norm2 (w2 l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) :
    ∀ l : ℕ, norm2 (w2 l) ≤
      binCw2All K_max K_f C_q χ₀ i_cut * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by
  have hback_one : ∀ m : ℕ,
      norm2 (w2 m) ≤ 6 * K_max * norm2 (w2 (m + 1)) + 6 * K_max * (K_max * K_f ^ 2) := by
    intro m
    set M_m := sineDerivMat K_seq (m : ℤ) (sineOrbit K_seq z₀ m)
    set g_m : ℝ × ℝ := (-(1 / 2 : ℝ) * K_seq (m : ℤ) * Real.sin (sineOrbit K_seq z₀ m).1 *
      ((matApp (sineDerivProd K_seq z₀ m) Y).1) ^ 2, 0)
    have hinv_m : w2 m = matApp (sl2Inv M_m) (w2 (m + 1) - g_m) := by
      have hsub : w2 (m + 1) - g_m = matApp M_m (w2 m) := by rw [hw2_step m]; abel
      rw [hsub, ← matApp_mul, sl2Inv_mul (det_sineDerivMat K_seq (m : ℤ) _), matApp_one]
    have hgm_bd : norm2 g_m ≤ K_max * K_f ^ 2 := by
      have hy1 : |(matApp (sineDerivProd K_seq z₀ m) Y).1| ≤ K_f := by
        have h1 : |(matApp (sineDerivProd K_seq z₀ m) Y).1| ≤
            norm2 (matApp (sineDerivProd K_seq z₀ m) Y) := by
          rw [norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by
            dsimp [normSq2]; nlinarith [sq_nonneg (matApp (sineDerivProd K_seq z₀ m) Y).2])
        have hex1 : Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := mul_nonneg hχ₀.le (Nat.cast_nonneg m); linarith)
        exact h1.trans ((hY_bd m).trans (by nlinarith))
      dsimp [g_m]
      simp only [norm2, normSq2, sq, zero_mul, add_zero, Real.sqrt_mul_self_eq_abs, abs_mul,
        abs_neg]
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [hhalf]
      have hsin1 := Real.abs_sin_le_one (sineOrbit K_seq z₀ m).1
      have h1 : (1 / 2 : ℝ) * |K_seq (m : ℤ)| * |Real.sin (sineOrbit K_seq z₀ m).1| ≤ K_max := by
        calc (1 / 2 : ℝ) * |K_seq (m : ℤ)| * |Real.sin (sineOrbit K_seq z₀ m).1|
            ≤ (1 / 2 : ℝ) * K_max * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hK_bd m) (by norm_num)) hsin1
                (abs_nonneg _) (by linarith)
          _ ≤ K_max := by linarith
      exact mul_le_mul h1 (mul_self_le_mul_self (abs_nonneg _) hy1)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith)
    have hsl2_op : ∀ v : ℝ × ℝ, norm2 (matApp (sl2Inv M_m) v) ≤ 6 * K_max * norm2 v := fun v => by
      have hv1 : |v.1| ≤ norm2 v := by
        rw [norm2, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg v.2])
      have hv2 : |v.2| ≤ norm2 v := by
        rw [norm2, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg v.1])
      have h2K : |2 + K_seq (m : ℤ) * Real.cos (sineOrbit K_seq z₀ m).1| ≤ 3 * K_max := by
        have hc := Real.abs_cos_le_one (sineOrbit K_seq z₀ m).1
        have hkc : |K_seq (m : ℤ) * Real.cos (sineOrbit K_seq z₀ m).1| ≤ K_max := by
          rw [abs_mul]
          calc |K_seq (m : ℤ)| * |Real.cos (sineOrbit K_seq z₀ m).1|
              ≤ K_max * 1 := mul_le_mul (hK_bd m) hc (abs_nonneg _) (by linarith)
            _ = K_max := mul_one _
        have h2abs : |(2 : ℝ)| = 2 := by norm_num
        have htri := abs_add_le (2 : ℝ) (K_seq (m : ℤ) * Real.cos (sineOrbit K_seq z₀ m).1)
        rw [h2abs] at htri
        linarith
      have hc1 : |(matApp (sl2Inv M_m) v).1| ≤ 3 * K_max * norm2 v := by
        have heq1 : (matApp (sl2Inv M_m) v).1 = v.2 := by
          simp [M_m, sl2Inv, sineDerivMat, matApp]
        rw [heq1]
        calc |v.2| ≤ 1 * norm2 v := by simpa using hv2
          _ ≤ (3 * K_max) * norm2 v := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have hc2 : |(matApp (sl2Inv M_m) v).2| ≤ 4 * K_max * norm2 v := by
        simp only [M_m, sl2Inv, sineDerivMat, matApp, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, neg_mul, one_mul]
        calc |-v.1 + (2 + K_seq (m : ℤ) * Real.cos (sineOrbit K_seq z₀ m).1) * v.2|
            ≤ |-v.1| + |(2 + K_seq (m : ℤ) * Real.cos (sineOrbit K_seq z₀ m).1) * v.2| := abs_add_le _ _
          _ = |v.1| + |2 + K_seq (m : ℤ) * Real.cos (sineOrbit K_seq z₀ m).1| * |v.2| := by
              rw [abs_neg, abs_mul]
          _ ≤ norm2 v + (3 * K_max) * norm2 v := add_le_add hv1
              (mul_le_mul h2K hv2 (abs_nonneg _) (by linarith))
          _ ≤ 4 * K_max * norm2 v := by
              have : 0 ≤ norm2 v := Real.sqrt_nonneg _; nlinarith
      have h6nn : 0 ≤ 6 * K_max * norm2 v := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
      rw [norm2, ← Real.sqrt_sq h6nn]
      apply Real.sqrt_le_sqrt
      dsimp [normSq2]
      have hsq1 : ((matApp (sl2Inv M_m) v).1) ^ 2 ≤ (3 * K_max * norm2 v) ^ 2 := by
        rw [← sq_abs ((matApp (sl2Inv M_m) v).1), sq, sq]
        exact mul_self_le_mul_self (abs_nonneg _) hc1
      have hsq2 : ((matApp (sl2Inv M_m) v).2) ^ 2 ≤ (4 * K_max * norm2 v) ^ 2 := by
        rw [← sq_abs ((matApp (sl2Inv M_m) v).2), sq, sq]
        exact mul_self_le_mul_self (abs_nonneg _) hc2
      nlinarith [sq_nonneg (K_max * norm2 v)]
    rw [hinv_m]
    calc norm2 (matApp (sl2Inv M_m) (w2 (m + 1) - g_m))
        ≤ 6 * K_max * norm2 (w2 (m + 1) - g_m) := hsl2_op _
      _ ≤ 6 * K_max * (norm2 (w2 (m + 1)) + norm2 g_m) :=
          mul_le_mul_of_nonneg_left (norm2_sub_le _ _) (by positivity)
      _ ≤ 6 * K_max * (norm2 (w2 (m + 1)) + K_max * K_f ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hgm_bd) (by positivity)
      _ = _ := by ring
  set B_w2 := 100 * C_q + 6 * K_max ^ 2 * K_f ^ 2
  have hB_nn : 0 ≤ B_w2 := by dsimp [B_w2]; positivity
  have hhead : ∀ s ≤ i_cut,
      norm2 (w2 (i_cut - s)) ≤ (6 * K_max + 1) ^ s * B_w2 := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [Nat.sub_zero, pow_zero, one_mul]
      have hex1 : Real.exp (-(1996 / 1000) * χ₀ * (i_cut : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := mul_nonneg hχ₀.le (Nat.cast_nonneg i_cut); linarith)
      have h0 : norm2 (w2 i_cut) ≤ 100 * C_q := (hw2_late i_cut le_rfl).trans (by nlinarith)
      have : 0 ≤ 6 * K_max ^ 2 * K_f ^ 2 := by positivity
      dsimp [B_w2]; linarith
    | succ s ih =>
      intro hs
      have hsucc : i_cut - (s + 1) + 1 = i_cut - s := by omega
      have hprev := ih (by omega)
      have hb := hback_one (i_cut - (s + 1))
      rw [hsucc] at hb
      have h1 : 1 ≤ (6 * K_max + 1) ^ s := one_le_pow₀ (by linarith)
      have hinh : 6 * K_max * (K_max * K_f ^ 2) ≤ (6 * K_max + 1) ^ s * B_w2 := by
        calc 6 * K_max * (K_max * K_f ^ 2)
            ≤ 1 * B_w2 := by dsimp [B_w2]; linarith
          _ ≤ (6 * K_max + 1) ^ s * B_w2 := mul_le_mul_of_nonneg_right h1 hB_nn
      calc norm2 (w2 (i_cut - (s + 1)))
          ≤ 6 * K_max * ((6 * K_max + 1) ^ s * B_w2) + (6 * K_max + 1) ^ s * B_w2 :=
            hb.trans (add_le_add (mul_le_mul_of_nonneg_left hprev (by positivity)) hinh)
        _ = (6 * K_max + 1) ^ (s + 1) * B_w2 := by rw [pow_succ]; ring
  intro l
  by_cases hl : i_cut ≤ l
  · refine (hw2_late l hl).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    dsimp [binCw2All]
    have h1 : 1 ≤ (6 * K_max + 1) ^ i_cut := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ Real.exp ((1996 / 1000) * χ₀ * (i_cut : ℝ)) :=
      Real.one_le_exp (by positivity)
    have h3 : 100 * C_q ≤ (6 * K_max + 1) ^ i_cut * B_w2 := by
      calc 100 * C_q ≤ 1 * B_w2 := by
            have : 0 ≤ 6 * K_max ^ 2 * K_f ^ 2 := by positivity
            dsimp [B_w2]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hB_nn
    dsimp [B_w2] at h3
    calc 100 * C_q ≤ ((6 * K_max + 1) ^ i_cut * (100 * C_q + 6 * K_max ^ 2 * K_f ^ 2)) * 1 := by
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  · have hl_le : l ≤ i_cut := le_of_lt (not_le.mp hl)
    have hsub : i_cut - (i_cut - l) = l := Nat.sub_sub_self hl_le
    have h_l : norm2 (w2 l) ≤ (6 * K_max + 1) ^ i_cut * B_w2 := by
      rw [← hsub]
      refine (hhead (i_cut - l) (Nat.sub_le i_cut l)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (Nat.sub_le i_cut l)) hB_nn
    have hex_ge1 : 1 ≤ Real.exp ((1996 / 1000) * χ₀ * (i_cut : ℝ)) *
        Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have : (l : ℝ) ≤ (i_cut : ℝ) := Nat.cast_le.mpr hl_le
      nlinarith
    calc norm2 (w2 l)
        ≤ ((6 * K_max + 1) ^ i_cut * B_w2) * 1 := by linarith
      _ ≤ ((6 * K_max + 1) ^ i_cut * B_w2) *
            (Real.exp ((1996 / 1000) * χ₀ * (i_cut : ℝ)) *
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) :=
          mul_le_mul_of_nonneg_left hex_ge1 (by positivity)
      _ = _ := by dsimp [binCw2All, B_w2]; ring

/-- Global `l`-step Lipschitz bound on `sineOrbit` in `(A, z₀)`. -/
lemma sineOrbit_global_lip {c_seq : ℤ → ℝ} {d_max A_hi : ℝ}
    (hd1 : 1 ≤ d_max) (hAhi : 1 ≤ A_hi) (hc_bd : ∀ j : ℕ, |c_seq j| ≤ d_max)
    {A A' : ℝ} (hA0 : 0 ≤ A) (hA_hi : A ≤ A_hi) (z₀ z₀' : ℝ × ℝ) (l : ℕ) :
    norm2 (sineOrbit (fun m => A' * c_seq m) z₀' l - sineOrbit (fun m => A * c_seq m) z₀ l) ≤
      (5 + A_hi * d_max) ^ l * (d_max * |A' - A| + norm2 (z₀' - z₀)) := by
  let K_s : ℤ → ℝ := fun m => A * c_seq m
  let K_s' : ℤ → ℝ := fun m => A' * c_seq m
  induction l with
  | zero =>
    simp only [sineOrbit, pow_zero, one_mul]
    have : 0 ≤ d_max * |A' - A| := by positivity
    linarith
  | succ l ih =>
    set z_l := sineOrbit K_s z₀ l
    set z_l' := sineOrbit K_s' z₀' l
    have hK : |K_s l| ≤ A_hi * d_max := by
      dsimp [K_s]; rw [abs_mul, abs_of_nonneg hA0]
      exact mul_le_mul hA_hi (hc_bd l) (abs_nonneg _) (by linarith)
    have hKd : |K_s' l - K_s l| ≤ d_max * |A' - A| := by
      dsimp [K_s', K_s]; rw [← sub_mul, abs_mul]
      calc |A' - A| * |c_seq l| ≤ |A' - A| * d_max :=
            mul_le_mul_of_nonneg_left (hc_bd l) (abs_nonneg _)
        _ = d_max * |A' - A| := by ring
    have hv1 : |z_l'.1 - z_l.1| ≤ norm2 (z_l' - z_l) := by
      rw [norm2, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (z_l'.2 - z_l.2)])
    have hv2 : |z_l'.2 - z_l.2| ≤ norm2 (z_l' - z_l) := by
      rw [norm2, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (z_l'.1 - z_l.1)])
    have hsin_lip : |Real.sin z_l'.1 - Real.sin z_l.1| ≤ |z_l'.1 - z_l.1| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul z_l'.1 z_l.1
    have hfst : |(sineOrbit K_s' z₀' (l + 1) - sineOrbit K_s z₀ (l + 1)).1| ≤
        (3 + A_hi * d_max) * norm2 (z_l' - z_l) + d_max * |A' - A| := by
      have hEq : (sineOrbit K_s' z₀' (l + 1) - sineOrbit K_s z₀ (l + 1)).1 =
          (2 * (z_l'.1 - z_l.1) - (z_l'.2 - z_l.2)) +
            ((K_s' l - K_s l) * Real.sin z_l'.1 + K_s l * (Real.sin z_l'.1 - Real.sin z_l.1)) := by
        simp [sineOrbit, sineStepR, z_l', z_l]; ring
      rw [hEq]
      have h1 : |2 * (z_l'.1 - z_l.1) - (z_l'.2 - z_l.2)| ≤ 3 * norm2 (z_l' - z_l) := by
        calc |2 * (z_l'.1 - z_l.1) - (z_l'.2 - z_l.2)|
            ≤ |2 * (z_l'.1 - z_l.1)| + |z_l'.2 - z_l.2| := abs_sub _ _
          _ = 2 * |z_l'.1 - z_l.1| + |z_l'.2 - z_l.2| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * norm2 (z_l' - z_l) + norm2 (z_l' - z_l) := by linarith
          _ = 3 * norm2 (z_l' - z_l) := by ring
      have h2 : |(K_s' l - K_s l) * Real.sin z_l'.1| ≤ d_max * |A' - A| := by
        rw [abs_mul]
        calc |K_s' l - K_s l| * |Real.sin z_l'.1|
            ≤ (d_max * |A' - A|) * 1 :=
              mul_le_mul hKd (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ = d_max * |A' - A| := mul_one _
      have h3 : |K_s l * (Real.sin z_l'.1 - Real.sin z_l.1)| ≤
          (A_hi * d_max) * norm2 (z_l' - z_l) := by
        rw [abs_mul]
        exact mul_le_mul hK (hsin_lip.trans hv1) (abs_nonneg _) (by positivity)
      calc |_| ≤ |2 * (z_l'.1 - z_l.1) - (z_l'.2 - z_l.2)| +
            |(K_s' l - K_s l) * Real.sin z_l'.1 + K_s l * (Real.sin z_l'.1 - Real.sin z_l.1)| :=
            abs_add_le _ _
        _ ≤ 3 * norm2 (z_l' - z_l) + (d_max * |A' - A| + (A_hi * d_max) * norm2 (z_l' - z_l)) :=
            add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3))
        _ = _ := by ring
    have hsnd : |(sineOrbit K_s' z₀' (l + 1) - sineOrbit K_s z₀ (l + 1)).2| ≤ norm2 (z_l' - z_l) :=
      hv1
    have hstep : norm2 (sineOrbit K_s' z₀' (l + 1) - sineOrbit K_s z₀ (l + 1)) ≤
        (4 + A_hi * d_max) * norm2 (z_l' - z_l) + d_max * |A' - A| := by
      have hnn1 : 0 ≤ norm2 (z_l' - z_l) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ A_hi * d_max * norm2 (z_l' - z_l) := mul_nonneg (by positivity) hnn1
      have hnn3 : 0 ≤ d_max * |A' - A| := by positivity
      set B_rhs := (4 + A_hi * d_max) * norm2 (z_l' - z_l) + d_max * |A' - A|
      have hB_nn : 0 ≤ B_rhs := by dsimp [B_rhs]; linarith
      rw [norm2, ← Real.sqrt_sq hB_nn]
      apply Real.sqrt_le_sqrt
      dsimp [normSq2, B_rhs]
      have hsq1 : ((sineOrbit K_s' z₀' (l + 1) - sineOrbit K_s z₀ (l + 1)).1) ^ 2 ≤
          ((3 + A_hi * d_max) * norm2 (z_l' - z_l) + d_max * |A' - A|) ^ 2 := by
        rw [← sq_abs ((sineOrbit K_s' z₀' (l + 1) - sineOrbit K_s z₀ (l + 1)).1), sq, sq]
        exact mul_self_le_mul_self (abs_nonneg _) hfst
      have hsq2 : ((sineOrbit K_s' z₀' (l + 1) - sineOrbit K_s z₀ (l + 1)).2) ^ 2 ≤
          (norm2 (z_l' - z_l)) ^ 2 := by
        rw [← sq_abs ((sineOrbit K_s' z₀' (l + 1) - sineOrbit K_s z₀ (l + 1)).2), sq, sq]
        exact mul_self_le_mul_self (abs_nonneg _) hsnd
      simp only [Prod.fst_sub, Prod.snd_sub] at hsq1 hsq2 ⊢
      nlinarith
    have hpow1 : 1 ≤ (5 + A_hi * d_max) ^ l :=
      one_le_pow₀ (by have h0 : 0 ≤ A_hi * d_max := (by positivity); linarith)
    have hΔ_nn : 0 ≤ d_max * |A' - A| + norm2 (z₀' - z₀) :=
      add_nonneg (by positivity) (Real.sqrt_nonneg _)
    have hA_le : d_max * |A' - A| ≤ (5 + A_hi * d_max) ^ l * (d_max * |A' - A| + norm2 (z₀' - z₀)) := by
      calc d_max * |A' - A| ≤ 1 * (d_max * |A' - A| + norm2 (z₀' - z₀)) := by
            have := Real.sqrt_nonneg (normSq2 (z₀' - z₀)); dsimp [norm2]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow1 hΔ_nn
    rw [pow_succ]
    calc norm2 (sineOrbit K_s' z₀' (l + 1) - sineOrbit K_s z₀ (l + 1))
        ≤ (4 + A_hi * d_max) * ((5 + A_hi * d_max) ^ l * (d_max * |A' - A| + norm2 (z₀' - z₀))) +
            (5 + A_hi * d_max) ^ l * (d_max * |A' - A| + norm2 (z₀' - z₀)) :=
          hstep.trans (add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) hA_le)
      _ = _ := by ring

/-- Shifted Cauchy 1st and 2nd derivative bounds on `closedBall 0 R₀` from supremum `M` on `ball 0 (R₀ + r)`. -/
lemma cauchy_deriv_shifted_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ → E} {R₀ r M : ℝ}
    (_hR₀ : 0 ≤ R₀) (hr : 0 < r) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) (R₀ + r)))
    (hbd : ∀ z ∈ ball (0 : ℂ) (R₀ + r), ‖F z‖ ≤ M)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) R₀) :
    ‖deriv F w‖ ≤ (10 / r) * M ∧ ‖deriv (deriv F) w‖ ≤ (10 / r) ^ 2 * M := by
  have hw_le : ‖w‖ ≤ R₀ := by simpa using hw
  have hmaps : MapsTo (fun ζ : ℂ => w + ζ) (ball (0 : ℂ) r) (ball (0 : ℂ) (R₀ + r)) := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ ⊢
    exact (norm_add_le w ζ).trans_lt (by linarith)
  let G : ℂ → E := fun ζ => F (w + ζ)
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) r) :=
    hF.comp ((differentiable_id.const_add w).differentiableOn) hmaps
  have hG_bd : ∀ ζ ∈ ball (0 : ℂ) r, ‖G ζ‖ ≤ M := fun ζ hζ => hbd (w + ζ) (hmaps hζ)
  have hd1_eq : ∀ ζ ∈ ball (0 : ℂ) r, deriv G ζ = deriv F (w + ζ) := by
    intro ζ hζ
    have hwζ : w + ζ ∈ ball (0 : ℂ) (R₀ + r) := hmaps hζ
    have hdF : HasDerivAt F (deriv F (w + ζ)) (w + ζ) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds hwζ)).hasDerivAt
    have hdtr : HasDerivAt (fun z : ℂ => w + z) 1 ζ := (hasDerivAt_id ζ).const_add w
    have hcomp := hdF.scomp ζ hdtr
    rw [one_smul] at hcomp
    exact hcomp.deriv
  have hd2_eq : iteratedDeriv 2 G 0 = deriv (deriv F) w := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h0_r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
    have hev : deriv G =ᶠ[𝓝 (0 : ℂ)] fun ζ => deriv F (w + ζ) := by
      filter_upwards [isOpen_ball.mem_nhds h0_r] with ζ hζ using hd1_eq ζ hζ
    have hw_in : w ∈ ball (0 : ℂ) (R₀ + r) := by simpa using hmaps h0_r
    have hdF_all : DifferentiableOn ℂ (deriv F) (ball (0 : ℂ) (R₀ + r)) :=
      hF.deriv isOpen_ball
    have hdF' : HasDerivAt (deriv F) (deriv (deriv F) w) (w + 0) := by
      rw [add_zero]
      exact (hdF_all.differentiableAt (isOpen_ball.mem_nhds hw_in)).hasDerivAt
    have hdtr : HasDerivAt (fun z : ℂ => w + z) 1 0 := (hasDerivAt_id 0).const_add w
    have hcomp := hdF'.scomp 0 hdtr
    rw [one_smul] at hcomp
    exact (hcomp.congr_of_eventuallyEq hev).deriv
  have h1 := (norm_iteratedDeriv_le_of_ball hr hM hG_diff hG_bd 1).2 (by decide) 0
    (by rw [mem_ball, dist_zero_right, norm_zero]; push_cast; linarith)
  have h2 := (norm_iteratedDeriv_le_of_ball hr hM hG_diff hG_bd 2).2 (by decide) 0
    (by rw [mem_ball, dist_zero_right, norm_zero]; push_cast; linarith)
  rw [iteratedDeriv_one, hd1_eq 0 (mem_ball_self hr), add_zero] at h1
  rw [hd2_eq] at h2
  exact ⟨by simpa using h1, h2⟩

/-- Linearity of `iteratedDeriv k` and `tay4C` for holomorphic functions on `ball 0 δ`. -/
lemma iteratedDeriv_sub_on_ball {F₁ F₂ : ℂ → ℂ} {δ : ℝ} (_hδ : 0 < δ)
    (hF₁ : DifferentiableOn ℂ F₁ (ball (0 : ℂ) δ))
    (hF₂ : DifferentiableOn ℂ F₂ (ball (0 : ℂ) δ)) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k F₁) (ball (0 : ℂ) δ) ∧
    DifferentiableOn ℂ (iteratedDeriv k F₂) (ball (0 : ℂ) δ) ∧
    ∀ ζ ∈ ball (0 : ℂ) δ,
      iteratedDeriv k (fun z => F₁ z - F₂ z) ζ = iteratedDeriv k F₁ ζ - iteratedDeriv k F₂ ζ := by
  induction k with
  | zero =>
    exact ⟨hF₁, hF₂, fun _ _ => rfl⟩
  | succ k ih =>
    rcases ih with ⟨hd1, hd2, heq⟩
    refine ⟨by rw [iteratedDeriv_succ]; exact hd1.deriv isOpen_ball,
      by rw [iteratedDeriv_succ]; exact hd2.deriv isOpen_ball, fun ζ hζ => ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun z => F₁ z - F₂ z) =ᶠ[𝓝 ζ]
        fun z => iteratedDeriv k F₁ z - iteratedDeriv k F₂ z := by
      filter_upwards [isOpen_ball.mem_nhds hζ] with z hz using heq z hz
    have h1 := (hd1.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
    have h2 := (hd2.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
    exact ((h1.sub h2).congr_of_eventuallyEq hev).deriv

lemma tay4C_sub_on_ball {F₁ F₂ : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hF₁ : DifferentiableOn ℂ F₁ (ball (0 : ℂ) δ))
    (hF₂ : DifferentiableOn ℂ F₂ (ball (0 : ℂ) δ)) (w : ℂ) :
    tay4C (fun z => F₁ z - F₂ z) w = tay4C F₁ w - tay4C F₂ w := by
  dsimp [tay4C]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(iteratedDeriv_sub_on_ball hδ hF₁ hF₂ k).2.2 0 (mem_ball_self hδ)]
  ring

noncomputable def binCTrig (K_B K_f A_hi d_max χ₀ : ℝ) : ℝ :=
  let C_T := 8 * K_B * K_f ^ 2
  let S_g := (1 - Real.exp (-(7 / 1000) * χ₀))⁻¹
  let C_0 := C_T * (1 + d_max * S_g)
  let C_2 := 4 * C_T * A_hi * d_max * C_0 ^ 2 * S_g
  let δ_orb := C_0 / (C_2 + 1)
  4 * C_0 + 4 / δ_orb

lemma binCTrig_pos {K_B K_f A_hi d_max χ₀ : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) :
    0 < binCTrig K_B K_f A_hi d_max χ₀ := by
  dsimp [binCTrig]
  have hrat7 : Real.exp (-(7 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : 0 < (1 - Real.exp (-(7 / 1000) * χ₀))⁻¹ := inv_pos.mpr (sub_pos.mpr hrat7)
  positivity

lemma sineOrbit_trig_diff_bin {c_seq : ℤ → ℝ} {d_max A_hi K_B K_f χ₀ : ℝ}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hKB : 1 ≤ K_B) (hd1 : 1 ≤ d_max) (hAhi : 1 ≤ A_hi)
    (hc_bd : ∀ j : ℕ, |c_seq j| ≤ d_max)
    {A A' : ℝ} (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (hA'_hi : A' ≤ A_hi)
    {z₀ : ℝ × ℝ} (z₀' : ℝ × ℝ) {E₀ Y₀ : ℝ × ℝ} {d₀ : ℝ}
    (hd₀_ne : d₀ ≠ 0) (hd₀_hi : |d₀| ≤ K_B) (hbr : d₀ * det2 E₀ Y₀ = 1)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd (fun j => A * c_seq j) z₀ n) E₀) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd (fun j => A * c_seq j) z₀ n) Y₀) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) (l : ℕ) :
    |Real.sin (sineOrbit (fun j => A' * c_seq j) z₀' l).1 -
        Real.sin (sineOrbit (fun j => A * c_seq j) z₀ l).1| +
      |Real.cos (sineOrbit (fun j => A' * c_seq j) z₀' l).1 -
        Real.cos (sineOrbit (fun j => A * c_seq j) z₀ l).1| ≤
      binCTrig K_B K_f A_hi d_max χ₀ * (|A' - A| + norm2 (z₀' - z₀)) *
        Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) :=
  sineOrbit_trig_diff_bound (z₀' := z₀') hχ₀ hKf hKB hd1 hAhi hc_bd
    hA_pos hA_hi hA'_hi hd₀_ne hd₀_hi hbr hE hY l

attribute [irreducible] binCTrig

noncomputable def binCM (K_B K_f A_hi d_max χ₀ : ℝ) : ℝ :=
  d_max * (1 + A_hi * binCTrig K_B K_f A_hi d_max χ₀)

lemma binCM_pos {K_B K_f A_hi d_max χ₀ : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) :
    0 < binCM K_B K_f A_hi d_max χ₀ := by
  have := binCTrig_pos hχ₀ hKB hKf hAhi hd1
  dsimp [binCM]; positivity

lemma kick_trig_diff_le {K_B K_f A_hi d_max χ₀ Δ_jet : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hΔ : 0 ≤ Δ_jet) {c_m A A' q q' : ℝ} (hc_m : |c_m| ≤ d_max)
    (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (hA_lip : |A' - A| ≤ Δ_jet)
    (m : ℕ) (f : ℝ → ℝ) (hf1 : ∀ x, |f x| ≤ 1)
    (hfd : |f q' - f q| ≤
      binCTrig K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ))) :
    |A' * c_m * f q' - A * c_m * f q| ≤
      binCM K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) := by
  have hCTrig_pos := binCTrig_pos hχ₀ hKB hKf hAhi hd1
  have hEq : A' * c_m * f q' - A * c_m * f q =
      (A' - A) * c_m * f q' + A * c_m * (f q' - f q) := by ring
  rw [hEq]
  have hex1 : 1 ≤ Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) :=
    Real.one_le_exp (by have := mul_nonneg hχ₀.le (Nat.cast_nonneg m); linarith)
  have h1 : |(A' - A) * c_m * f q'| ≤
      d_max * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) := by
    rw [abs_mul, abs_mul]
    calc |A' - A| * |c_m| * |f q'|
        ≤ Δ_jet * d_max * 1 :=
          mul_le_mul (mul_le_mul hA_lip hc_m (abs_nonneg _) hΔ)
            (hf1 q') (abs_nonneg _) (by positivity)
      _ = (d_max * Δ_jet) * 1 := by ring
      _ ≤ d_max * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hex1 (by positivity)
  have h2 : |A * c_m * (f q' - f q)| ≤
      (A_hi * d_max * binCTrig K_B K_f A_hi d_max χ₀) * Δ_jet *
        Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_pos hA_pos]
    calc A * |c_m| * |f q' - f q|
        ≤ (A_hi * d_max) *
            (binCTrig K_B K_f A_hi d_max χ₀ * Δ_jet *
              Real.exp ((1020 / 1000) * χ₀ * (m : ℝ))) :=
          mul_le_mul (mul_le_mul hA_hi hc_m (abs_nonneg _) (by linarith)) hfd
            (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  dsimp [binCM]; ring

attribute [irreducible] binCM

noncomputable def binCGreen (K_B K_f χ₀ : ℝ) : ℝ :=
  8 * K_B * K_f ^ 2 * (1 + (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀))

lemma binCGreen_pos {K_B K_f χ₀ : ℝ} (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) :
    0 < binCGreen K_B K_f χ₀ := by
  have hrat40 : Real.exp (-(40 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : 0 < (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ := inv_pos.mpr (sub_pos.mpr hrat40)
  dsimp [binCGreen]; positivity

noncomputable def binCDY (K_B K_f A_hi d_max χ₀ : ℝ) : ℝ :=
  binCGreen K_B K_f χ₀ * (1 + binCM K_B K_f A_hi d_max χ₀ * K_f)

lemma binCDY_pos {K_B K_f A_hi d_max χ₀ : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) :
    0 < binCDY K_B K_f A_hi d_max χ₀ := by
  have := binCGreen_pos hχ₀ hKB hKf
  have := binCM_pos hχ₀ hKB hKf hAhi hd1
  dsimp [binCDY]; positivity

noncomputable def binCDw2 (K_B K_f A_hi d_max χ₀ C_w2 : ℝ) : ℝ :=
  binCGreen K_B K_f χ₀ *
    (1 + binCM K_B K_f A_hi d_max χ₀ * (C_w2 + K_f ^ 2) +
      A_hi * d_max * K_f * binCDY K_B K_f A_hi d_max χ₀)

lemma binCDw2_pos {K_B K_f A_hi d_max χ₀ C_w2 : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCw2 : 0 ≤ C_w2) :
    0 < binCDw2 K_B K_f A_hi d_max χ₀ C_w2 := by
  have := binCGreen_pos hχ₀ hKB hKf
  have := binCM_pos hχ₀ hKB hKf hAhi hd1
  have := binCDY_pos hχ₀ hKB hKf hAhi hd1
  dsimp [binCDw2]; positivity

/-- Unconditional two-curve trig and first-jet (`ΔY_l`) difference bounds resolved in the
UNPRIMED frame `(E_l, Y_l)` (zero `E' - E` dependence!). -/
lemma two_curve_Y_diff_bound {c_seq : ℤ → ℝ} {d_max A_hi K_B K_f χ₀ Δ_jet : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hc_bd : ∀ j : ℕ, |c_seq j| ≤ d_max)
    {A A' : ℝ} (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (_hA'0 : 0 ≤ A') (hA'_hi : A' ≤ A_hi)
    {z₀ z₀' E Y Y' : ℝ × ℝ} {d₀ : ℝ} (hd₀_ne : d₀ ≠ 0) (hd₀_hi : |d₀| ≤ K_B)
    (hbr : d₀ * det2 E Y = 1)
    (hE : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hY' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A' * c_seq m) z₀' l) Y') ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hΔ1 : |A' - A| + norm2 (z₀' - z₀) + norm2 (Y' - Y) ≤ Δ_jet) (l : ℕ) :
    |Real.sin (sineOrbit (fun m => A' * c_seq m) z₀' l).1 -
        Real.sin (sineOrbit (fun m => A * c_seq m) z₀ l).1| +
      |Real.cos (sineOrbit (fun m => A' * c_seq m) z₀' l).1 -
        Real.cos (sineOrbit (fun m => A * c_seq m) z₀ l).1| ≤
      binCTrig K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) ∧
    norm2 (matApp (sineDerivProd (fun m => A' * c_seq m) z₀' l) Y' -
        matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y) ≤
      binCDY K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((30 / 1000) * χ₀ * (l : ℝ)) := by
  let K_s : ℤ → ℝ := fun m => A * c_seq m
  let K_s' : ℤ → ℝ := fun m => A' * c_seq m
  let z_s := sineOrbit K_s z₀
  let z_s' := sineOrbit K_s' z₀'
  let M_s : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m => sineDerivMat K_s (m : ℤ) (z_s m)
  let M_s' : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m => sineDerivMat K_s' (m : ℤ) (z_s' m)
  let E_s : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀ m) E
  let Y_s : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀ m) Y
  let Y_s' : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s' z₀' m) Y'
  have hrat40 : Real.exp (-(40 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hCTrig_pos := binCTrig_pos hχ₀ hKB hKf hAhi hd1
  have hCM_pos := binCM_pos hχ₀ hKB hKf hAhi hd1
  have hCG_pos := binCGreen_pos hχ₀ hKB hKf
  have hΔ_nn : 0 ≤ Δ_jet :=
    le_trans (add_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hΔ1
  have hA_le : |A' - A| ≤ Δ_jet := by
    have := Real.sqrt_nonneg (normSq2 (z₀' - z₀))
    have := Real.sqrt_nonneg (normSq2 (Y' - Y))
    dsimp [norm2] at hΔ1; linarith
  have htrig : ∀ m : ℕ,
      |Real.sin (z_s' m).1 - Real.sin (z_s m).1| + |Real.cos (z_s' m).1 - Real.cos (z_s m).1| ≤
        binCTrig K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) := by
    intro m
    have hΔ0_le : |A' - A| + norm2 (z₀' - z₀) ≤ Δ_jet := by
      have := Real.sqrt_nonneg (normSq2 (Y' - Y))
      dsimp [norm2] at hΔ1 ⊢; linarith
    refine (sineOrbit_trig_diff_bin hχ₀ hKf hKB hd1 hAhi hc_bd hA_pos hA_hi hA'_hi z₀'
      hd₀_ne hd₀_hi hbr hE hY m).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΔ0_le hCTrig_pos.le) (Real.exp_nonneg _)
  have hM_diff_op : ∀ (m : ℕ) (v : ℝ × ℝ),
      norm2 (matApp (M_s' m) v - matApp (M_s m) v) ≤
        binCM K_B K_f A_hi d_max χ₀ * Δ_jet *
          Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) * norm2 v := by
    intro m v
    have hEq : matApp (M_s' m) v - matApp (M_s m) v =
        ((K_s' m * Real.cos (z_s' m).1 - K_s m * Real.cos (z_s m).1) * v.1, 0) := by
      ext <;> (simp [M_s', M_s, sineDerivMat, matApp]; try ring)
    have hfst_norm : norm2 ((K_s' m * Real.cos (z_s' m).1 - K_s m * Real.cos (z_s m).1) * v.1,
        (0 : ℝ)) = |K_s' m * Real.cos (z_s' m).1 - K_s m * Real.cos (z_s m).1| * |v.1| := by
      simp [norm2, normSq2, sq, Real.sqrt_mul_self_eq_abs, abs_mul]
    rw [hEq, hfst_norm]
    have hv1 : |v.1| ≤ norm2 v := by
      rw [norm2, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg v.2])
    have hc_bd1 := kick_trig_diff_le hχ₀ hKB hKf hAhi hd1 hΔ_nn (hc_bd m) hA_pos hA_hi hA_le
      m Real.cos Real.abs_cos_le_one ((le_add_of_nonneg_left (abs_nonneg _)).trans (htrig m))
    exact mul_le_mul hc_bd1 hv1 (abs_nonneg _) (by positivity)
  have hdetM : ∀ m : ℕ, (M_s m).det = 1 := fun m => det_sineDerivMat K_s (m : ℤ) (z_s m)
  have hE_step : ∀ m : ℕ, E_s (m + 1) = matApp (M_s m) (E_s m) := fun m => by
    dsimp [E_s, M_s, sineDerivProd]; rw [matApp_mul]
  have hY_step : ∀ m : ℕ, Y_s (m + 1) = matApp (M_s m) (Y_s m) := fun m => by
    dsimp [Y_s, M_s, sineDerivProd]; rw [matApp_mul]
  have hbr0 : d₀ * det2 (E_s 0) (Y_s 0) = 1 := by simpa [E_s, Y_s, sineDerivProd, matApp_one] using hbr
  have hCG_le : 8 * |d₀| * K_f ^ 2 *
      (1 + (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀)) ≤
      binCGreen K_B K_f χ₀ := by
    dsimp [binCGreen]
    have : 0 ≤ (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ := le_of_lt (inv_pos.mpr (sub_pos.mpr hrat40))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd₀_hi (by norm_num)) (sq_nonneg _))
      (by positivity)
  let ΔY : ℕ → ℝ × ℝ := fun m => Y_s' m - Y_s m
  let g1 : ℕ → ℝ × ℝ := fun m => matApp (M_s' m) (Y_s' m) - matApp (M_s m) (Y_s' m)
  have hΔY_step : ∀ m : ℕ, ΔY (m + 1) = matApp (M_s m) (ΔY m) + g1 m := fun m => by
    have hy' : Y_s' (m + 1) = matApp (M_s' m) (Y_s' m) := by
      dsimp [Y_s', M_s', sineDerivProd]; rw [matApp_mul]
    dsimp [ΔY, g1]; rw [hy', hY_step m]
    ext <;> simp [matApp] <;> ring
  have hΔY_zero : Tendsto (fun m : ℕ => norm2 (ΔY m)) atTop (𝓝 0) := by
    have hbd : ∀ m : ℕ, norm2 (ΔY m) ≤ (2 * K_f) * Real.exp (-((999 / 1000) * χ₀) * (m : ℝ)) := by
      intro m
      refine (norm2_sub_le _ _).trans ?_
      have h1 := hY' m; have h2 := hY m
      change norm2 (Y_s' m) ≤ _ at h1; change norm2 (Y_s m) ≤ _ at h2
      have hex : Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) =
          Real.exp (-((999 / 1000) * χ₀) * (m : ℝ)) := by ring_nf
      rw [← hex]; linarith
    have hz := (tendsto_exp_neg_mul_nat (c := (999 / 1000) * χ₀) (by linarith)).const_mul (2 * K_f)
    rw [mul_zero] at hz
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _) hbd hz
  have hg1_bd : ∀ m : ℕ, norm2 (g1 m) ≤
      (binCM K_B K_f A_hi d_max χ₀ * K_f * Δ_jet) *
        Real.exp ((21 / 1000) * χ₀ * (m : ℝ)) := fun m => by
    calc norm2 (g1 m)
        ≤ binCM K_B K_f A_hi d_max χ₀ * Δ_jet *
            Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) * norm2 (Y_s' m) := hM_diff_op m (Y_s' m)
      _ ≤ binCM K_B K_f A_hi d_max χ₀ * Δ_jet *
            Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) *
            (K_f * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (hY' m) (by positivity)
      _ = (binCM K_B K_f A_hi d_max χ₀ * K_f * Δ_jet) *
            (Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) *
              Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  refine ⟨htrig l, ?_⟩
  have hgr := green_kernel_inhomog_bound hχ₀ hKf (by positivity)
    (by norm_num : |(21 / 1000 : ℝ)| ≤ 95 / 100) hdetM hE_step hY_step hbr0 hE hY
    hΔY_step hΔY_zero hg1_bd l
  have hmax : max ((21 / 1000 : ℝ) + 9 / 1000) (-(990 / 1000)) = 30 / 1000 := by norm_num
  rw [hmax] at hgr
  have h0_le : norm2 (ΔY 0) ≤ Δ_jet := by
    have h0eq : ΔY 0 = Y' - Y := by simp [ΔY, Y_s', Y_s, sineDerivProd, matApp_one]
    rw [h0eq]
    have := abs_nonneg (A' - A)
    have := Real.sqrt_nonneg (normSq2 (z₀' - z₀))
    dsimp [norm2] at hΔ1 ⊢; linarith
  refine hgr.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  calc _ ≤ binCGreen K_B K_f χ₀ * (Δ_jet + binCM K_B K_f A_hi d_max χ₀ * K_f * Δ_jet) :=
        mul_le_mul hCG_le (add_le_add h0_le le_rfl)
          (add_nonneg (Real.sqrt_nonneg _) (by positivity)) hCG_pos.le
    _ = binCDY K_B K_f A_hi d_max χ₀ * Δ_jet := by dsimp [binCDY]; ring

/-- Unconditional two-curve first-jet (`ΔY_l`) and second-jet (`Δw2_l`) difference bounds
resolved in the UNPRIMED frame `(E_l, Y_l)` (zero `E' - E` dependence!). -/
lemma two_curve_jet_diff_bound {c_seq : ℤ → ℝ} {d_max A_hi K_B K_f χ₀ C_w2 Δ_jet : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCw2 : 0 ≤ C_w2) (hc_bd : ∀ j : ℕ, |c_seq j| ≤ d_max)
    {A A' : ℝ} (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (hA'0 : 0 ≤ A') (hA'_hi : A' ≤ A_hi)
    {z₀ z₀' E Y Y' : ℝ × ℝ} {d₀ : ℝ} (hd₀_ne : d₀ ≠ 0) (hd₀_hi : |d₀| ≤ K_B)
    (hbr : d₀ * det2 E Y = 1)
    (hE : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hY' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A' * c_seq m) z₀' l) Y') ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    {w2 w2' : ℕ → ℝ × ℝ}
    (hw2_step : ∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
          (sineOrbit (fun m => A * c_seq m) z₀ l)) (w2 l) +
        (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀ l).1 *
          ((matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y).1) ^ 2, 0))
    (hw2'_step : ∀ l : ℕ, w2' (l + 1) =
      matApp (sineDerivMat (fun m => A' * c_seq m) (l : ℤ)
          (sineOrbit (fun m => A' * c_seq m) z₀' l)) (w2' l) +
        (-(1 / 2 : ℝ) * (A' * c_seq l) * Real.sin (sineOrbit (fun m => A' * c_seq m) z₀' l).1 *
          ((matApp (sineDerivProd (fun m => A' * c_seq m) z₀' l) Y').1) ^ 2, 0))
    (hw2_bd : ∀ l : ℕ, norm2 (w2 l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2'_bd : ∀ l : ℕ, norm2 (w2' l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hΔ_jet : |A' - A| + norm2 (z₀' - z₀) + norm2 (Y' - Y) + norm2 (w2' 0 - w2 0) ≤ Δ_jet)
    (l : ℕ) :
    |Real.sin (sineOrbit (fun m => A' * c_seq m) z₀' l).1 -
        Real.sin (sineOrbit (fun m => A * c_seq m) z₀ l).1| +
      |Real.cos (sineOrbit (fun m => A' * c_seq m) z₀' l).1 -
        Real.cos (sineOrbit (fun m => A * c_seq m) z₀ l).1| ≤
      binCTrig K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (l : ℝ)) ∧
    norm2 (matApp (sineDerivProd (fun m => A' * c_seq m) z₀' l) Y' -
        matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y) ≤
      binCDY K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((30 / 1000) * χ₀ * (l : ℝ)) ∧
    norm2 (w2' l - w2 l) ≤
      binCDw2 K_B K_f A_hi d_max χ₀ C_w2 * Δ_jet *
        Real.exp (-(941 / 1000) * χ₀ * (l : ℝ)) := by
  have hΔ1 : |A' - A| + norm2 (z₀' - z₀) + norm2 (Y' - Y) ≤ Δ_jet :=
    le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hΔ_jet
  have hY_all := fun m => two_curve_Y_diff_bound hχ₀ hKB hKf hAhi hd1 hc_bd
    hA_pos hA_hi hA'0 hA'_hi hd₀_ne hd₀_hi hbr hE hY hY' hΔ1 m
  refine ⟨(hY_all l).1, (hY_all l).2, ?_⟩
  let K_s : ℤ → ℝ := fun m => A * c_seq m
  let K_s' : ℤ → ℝ := fun m => A' * c_seq m
  let z_s := sineOrbit K_s z₀
  let z_s' := sineOrbit K_s' z₀'
  let M_s : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m => sineDerivMat K_s (m : ℤ) (z_s m)
  let M_s' : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m => sineDerivMat K_s' (m : ℤ) (z_s' m)
  let E_s : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀ m) E
  let Y_s : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀ m) Y
  let Y_s' : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s' z₀' m) Y'
  have hrat40 : Real.exp (-(40 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hCM_pos := binCM_pos hχ₀ hKB hKf hAhi hd1
  have hCG_pos := binCGreen_pos hχ₀ hKB hKf
  have hCDY_pos := binCDY_pos hχ₀ hKB hKf hAhi hd1
  have hΔ_nn : 0 ≤ Δ_jet :=
    le_trans (add_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hΔ1
  have hA_le : |A' - A| ≤ Δ_jet := by
    have := Real.sqrt_nonneg (normSq2 (z₀' - z₀))
    have := Real.sqrt_nonneg (normSq2 (Y' - Y))
    dsimp [norm2] at hΔ1; linarith
  have hdetM : ∀ m : ℕ, (M_s m).det = 1 := fun m => det_sineDerivMat K_s (m : ℤ) (z_s m)
  have hE_step : ∀ m : ℕ, E_s (m + 1) = matApp (M_s m) (E_s m) := fun m => by
    dsimp [E_s, M_s, sineDerivProd]; rw [matApp_mul]
  have hY_step : ∀ m : ℕ, Y_s (m + 1) = matApp (M_s m) (Y_s m) := fun m => by
    dsimp [Y_s, M_s, sineDerivProd]; rw [matApp_mul]
  have hbr0 : d₀ * det2 (E_s 0) (Y_s 0) = 1 := by simpa [E_s, Y_s, sineDerivProd, matApp_one] using hbr
  have hCG_le : 8 * |d₀| * K_f ^ 2 *
      (1 + (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀)) ≤
      binCGreen K_B K_f χ₀ := by
    dsimp [binCGreen]
    have : 0 ≤ (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ := le_of_lt (inv_pos.mpr (sub_pos.mpr hrat40))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd₀_hi (by norm_num)) (sq_nonneg _))
      (by positivity)
  let Δw2 : ℕ → ℝ × ℝ := fun m => w2' m - w2 m
  let g2 : ℕ → ℝ × ℝ := fun m =>
    (matApp (M_s' m) (w2' m) - matApp (M_s m) (w2' m)) +
      (-(1 / 2 : ℝ) * (K_s' m * Real.sin (z_s' m).1 * ((Y_s' m).1) ^ 2 -
        K_s m * Real.sin (z_s m).1 * ((Y_s m).1) ^ 2), 0)
  have hΔw2_step : ∀ m : ℕ, Δw2 (m + 1) = matApp (M_s m) (Δw2 m) + g2 m := fun m => by
    dsimp [Δw2, g2]
    rw [hw2'_step m, hw2_step m]
    ext <;> simp [M_s', M_s, K_s', K_s, z_s', z_s, Y_s', Y_s, matApp] <;> ring
  have hΔw2_zero : Tendsto (fun m : ℕ => norm2 (Δw2 m)) atTop (𝓝 0) := by
    have hbd : ∀ m : ℕ, norm2 (Δw2 m) ≤ (2 * C_w2) * Real.exp (-((1996 / 1000) * χ₀) * (m : ℝ)) := by
      intro m
      refine (norm2_sub_le _ _).trans ?_
      have h1 := hw2'_bd m; have h2 := hw2_bd m
      have hex : Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)) =
          Real.exp (-((1996 / 1000) * χ₀) * (m : ℝ)) := by ring_nf
      rw [← hex]; linarith
    have hz := (tendsto_exp_neg_mul_nat (c := (1996 / 1000) * χ₀) (by linarith)).const_mul (2 * C_w2)
    rw [mul_zero] at hz
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _) hbd hz
  have hg2_bd : ∀ m : ℕ, norm2 (g2 m) ≤
      ((binCM K_B K_f A_hi d_max χ₀ * (C_w2 + K_f ^ 2) +
          A_hi * d_max * K_f * binCDY K_B K_f A_hi d_max χ₀) * Δ_jet) *
        Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := fun m => by
    have hχm : 0 ≤ χ₀ * (m : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg m)
    have hp1 : norm2 (matApp (M_s' m) (w2' m) - matApp (M_s m) (w2' m)) ≤
        (binCM K_B K_f A_hi d_max χ₀ * C_w2 * Δ_jet) *
          Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
      have hEq : matApp (M_s' m) (w2' m) - matApp (M_s m) (w2' m) =
          ((K_s' m * Real.cos (z_s' m).1 - K_s m * Real.cos (z_s m).1) * (w2' m).1, 0) := by
        ext <;> (simp [M_s', M_s, sineDerivMat, matApp]; try ring)
      have hfst_norm : norm2 ((K_s' m * Real.cos (z_s' m).1 - K_s m * Real.cos (z_s m).1) *
          (w2' m).1, (0 : ℝ)) =
          |K_s' m * Real.cos (z_s' m).1 - K_s m * Real.cos (z_s m).1| * |(w2' m).1| := by
        simp [norm2, normSq2, sq, Real.sqrt_mul_self_eq_abs, abs_mul]
      rw [hEq, hfst_norm]
      have hw1 : |(w2' m).1| ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)) := by
        have h1 : |(w2' m).1| ≤ norm2 (w2' m) := by
          rw [norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (w2' m).2])
        exact h1.trans (hw2'_bd m)
      have hc_bd1 := kick_trig_diff_le hχ₀ hKB hKf hAhi hd1 hΔ_nn (hc_bd m) hA_pos hA_hi hA_le
        m Real.cos Real.abs_cos_le_one
        ((le_add_of_nonneg_left (abs_nonneg _)).trans (hY_all m).1)
      have hex : Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) *
          Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)) ≤
          Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc |K_s' m * Real.cos (z_s' m).1 - K_s m * Real.cos (z_s m).1| * |(w2' m).1|
          ≤ (binCM K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ))) *
              (C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))) :=
            mul_le_mul hc_bd1 hw1 (abs_nonneg _) (by positivity)
        _ = (binCM K_B K_f A_hi d_max χ₀ * C_w2 * Δ_jet) *
              (Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) *
                Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
    have hp2 : norm2 (-(1 / 2 : ℝ) * (K_s' m * Real.sin (z_s' m).1 * ((Y_s' m).1) ^ 2 -
          K_s m * Real.sin (z_s m).1 * ((Y_s m).1) ^ 2), (0 : ℝ)) ≤
        ((binCM K_B K_f A_hi d_max χ₀ * K_f ^ 2 +
            A_hi * d_max * K_f * binCDY K_B K_f A_hi d_max χ₀) * Δ_jet) *
          Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
      simp only [norm2, normSq2, sq, zero_mul, add_zero, Real.sqrt_mul_self_eq_abs, abs_mul,
        abs_neg]
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [hhalf, ← sq ((Y_s' m).1), ← sq ((Y_s m).1)]
      have hsplit : K_s' m * Real.sin (z_s' m).1 * ((Y_s' m).1) ^ 2 -
          K_s m * Real.sin (z_s m).1 * ((Y_s m).1) ^ 2 =
          (K_s' m * Real.sin (z_s' m).1 - K_s m * Real.sin (z_s m).1) * ((Y_s' m).1) ^ 2 +
          K_s m * Real.sin (z_s m).1 * (((Y_s' m).1 + (Y_s m).1) * ((Y_s' m).1 - (Y_s m).1)) := by
        ring
      rw [hsplit]
      have hy'_1 : |(Y_s' m).1| ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) := by
        have h1 : |(Y_s' m).1| ≤ norm2 (Y_s' m) := by
          rw [norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (Y_s' m).2])
        exact h1.trans (hY' m)
      have hy_1 : |(Y_s m).1| ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) := by
        have h1 : |(Y_s m).1| ≤ norm2 (Y_s m) := by
          rw [norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (Y_s m).2])
        exact h1.trans (hY m)
      have hΔy_1 : |(Y_s' m).1 - (Y_s m).1| ≤
          binCDY K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((30 / 1000) * χ₀ * (m : ℝ)) := by
        have h1 : |(Y_s' m).1 - (Y_s m).1| ≤ norm2 (Y_s' m - Y_s m) := by
          rw [norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg ((Y_s' m - Y_s m).2)])
        exact h1.trans (hY_all m).2
      have hs_bd := kick_trig_diff_le hχ₀ hKB hKf hAhi hd1 hΔ_nn (hc_bd m) hA_pos hA_hi hA_le
        m Real.sin Real.abs_sin_le_one
        ((le_add_of_nonneg_right (abs_nonneg _)).trans (hY_all m).1)
      have ha : |(K_s' m * Real.sin (z_s' m).1 - K_s m * Real.sin (z_s m).1) * ((Y_s' m).1) ^ 2| ≤
          (binCM K_B K_f A_hi d_max χ₀ * K_f ^ 2 * Δ_jet) *
            Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ((Y_s' m).1))]
        have hsq : ((Y_s' m).1) ^ 2 ≤ K_f ^ 2 * Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) := by
          calc ((Y_s' m).1) ^ 2 = |(Y_s' m).1| * |(Y_s' m).1| := by rw [← sq, sq_abs]
            _ ≤ (K_f * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) *
                  (K_f * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) :=
                mul_self_le_mul_self (abs_nonneg _) hy'_1
            _ = K_f ^ 2 * (Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) *
                  Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 2; ring
        have hex : Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) *
            Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) ≤
            Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc |K_s' m * Real.sin (z_s' m).1 - K_s m * Real.sin (z_s m).1| * ((Y_s' m).1) ^ 2
            ≤ (binCM K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ))) *
                (K_f ^ 2 * Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ))) :=
              mul_le_mul hs_bd hsq (sq_nonneg _) (by positivity)
          _ = (binCM K_B K_f A_hi d_max χ₀ * K_f ^ 2 * Δ_jet) *
                (Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) *
                  Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
      have hb : |K_s m * Real.sin (z_s m).1 * (((Y_s' m).1 + (Y_s m).1) * ((Y_s' m).1 - (Y_s m).1))| ≤
          (2 * A_hi * d_max * K_f * binCDY K_B K_f A_hi d_max χ₀ * Δ_jet) *
            Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
        rw [abs_mul _ (_ * _), abs_mul (K_s m) _, abs_mul ((Y_s' m).1 + _) _]
        have hKm : |K_s m| ≤ A_hi * d_max := by
          dsimp [K_s]; rw [abs_mul, abs_of_pos hA_pos]
          exact mul_le_mul hA_hi (hc_bd m) (abs_nonneg _) (by linarith)
        have hsum_y : |(Y_s' m).1 + (Y_s m).1| ≤
            2 * K_f * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) :=
          (abs_add_le _ _).trans (by linarith)
        have hex : Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) *
            Real.exp ((30 / 1000) * χ₀ * (m : ℝ)) ≤
            Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc |K_s m| * |Real.sin (z_s m).1| * (|(Y_s' m).1 + (Y_s m).1| * |(Y_s' m).1 - (Y_s m).1|)
            ≤ (A_hi * d_max * 1) *
                ((2 * K_f * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) *
                  (binCDY K_B K_f A_hi d_max χ₀ * Δ_jet *
                    Real.exp ((30 / 1000) * χ₀ * (m : ℝ)))) :=
              mul_le_mul (mul_le_mul hKm (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
                (mul_le_mul hsum_y hΔy_1 (abs_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = (2 * A_hi * d_max * K_f * binCDY K_B K_f A_hi d_max χ₀ * Δ_jet) *
                (Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) *
                  Real.exp ((30 / 1000) * χ₀ * (m : ℝ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
      have htri := abs_add_le
        ((K_s' m * Real.sin (z_s' m).1 - K_s m * Real.sin (z_s m).1) * ((Y_s' m).1) ^ 2)
        (K_s m * Real.sin (z_s m).1 * (((Y_s' m).1 + (Y_s m).1) * ((Y_s' m).1 - (Y_s m).1)))
      have : 0 ≤ binCM K_B K_f A_hi d_max χ₀ * K_f ^ 2 * Δ_jet *
          Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by positivity
      linarith
    refine (norm2_add_le _ _).trans ((add_le_add hp1 hp2).trans (le_of_eq ?_))
    ring
  have hgr := green_kernel_inhomog_bound hχ₀ hKf (by positivity)
    (by norm_num : |-(950 / 1000 : ℝ)| ≤ 95 / 100) hdetM hE_step hY_step hbr0 hE hY
    hΔw2_step hΔw2_zero hg2_bd l
  have hmax : max (-(950 / 1000 : ℝ) + 9 / 1000) (-(990 / 1000)) = -(941 / 1000) := by norm_num
  rw [hmax] at hgr
  have h0_le : norm2 (Δw2 0) ≤ Δ_jet := by
    have := abs_nonneg (A' - A)
    have := Real.sqrt_nonneg (normSq2 (z₀' - z₀))
    have := Real.sqrt_nonneg (normSq2 (Y' - Y))
    dsimp [Δw2, norm2] at hΔ_jet ⊢; linarith
  refine hgr.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  calc _ ≤ binCGreen K_B K_f χ₀ *
          (Δ_jet + (binCM K_B K_f A_hi d_max χ₀ * (C_w2 + K_f ^ 2) +
            A_hi * d_max * K_f * binCDY K_B K_f A_hi d_max χ₀) * Δ_jet) :=
        mul_le_mul hCG_le (add_le_add h0_le le_rfl)
          (add_nonneg (Real.sqrt_nonneg _) (by positivity)) hCG_pos.le
    _ = binCDw2 K_B K_f A_hi d_max χ₀ C_w2 * Δ_jet := by dsimp [binCDw2]; ring

attribute [irreducible] binCGreen binCDY binCDw2

noncomputable def binCS3 (K_f A_hi d_max C_q : ℝ) : ℝ :=
  (A_hi * d_max) * (8 * Real.exp 1 * K_f ^ 3 + 2 * K_f * C_q)

noncomputable def binC3 (K_B K_f A_hi d_max χ₀ C_q : ℝ) : ℝ :=
  binCT K_B K_f * binCS3 K_f A_hi d_max C_q * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹

lemma binC3_nonneg {K_B K_f A_hi d_max χ₀ C_q : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) :
    0 ≤ binC3 K_B K_f A_hi d_max χ₀ C_q := by
  have hrat3 : Real.exp (-(1994 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : 0 < (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ := inv_pos.mpr (sub_pos.mpr hrat3)
  dsimp [binC3, binCT, binCS3]; positivity

lemma single_curve_Z3_bound_bin {K_s : ℤ → ℝ} {z₀ Y : ℝ × ℝ}
    {K_B K_f A_hi d_max χ₀ C_q : ℝ} {i_cut i : ℕ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) (hi : i_cut ≤ i)
    (hK_bd : ∀ l : ℕ, |K_s (l : ℤ)| ≤ A_hi * d_max)
    (hY : ∀ l : ℕ, norm2 (matApp (sineDerivProd K_s z₀ l) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hTb : ∀ {a b : ℕ}, a ≤ b → ∀ v : ℂ × ℂ,
      ‖matAppC (sineDerivProd K_s z₀ a * sl2Inv (sineDerivProd K_s z₀ b)) v‖ ≤
        binCT K_B K_f * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) +
          (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖)
    {Z_c : ℕ → ℂ → ℂ × ℂ} {w2 : ℕ → ℝ × ℝ}
    (hZ_step : ∀ l : ℕ, ∀ w : ℂ,
      toC2 (sineOrbit K_s z₀ (l + 1)) + Z_c (l + 1) w =
        sineStepC K_s (l : ℤ) (toC2 (sineOrbit K_s z₀ l) + Z_c l w))
    (hw2_step : ∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat K_s (l : ℤ) (sineOrbit K_s z₀ l)) (w2 l) +
        (-(1 / 2 : ℝ) * K_s (l : ℤ) * Real.sin (sineOrbit K_s z₀ l).1 *
          ((matApp (sineDerivProd K_s z₀ l) Y).1) ^ 2, 0))
    (hw2_bd : ∀ l ≥ i_cut, norm2 (w2 l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hZ_bd : ∀ m ≥ i, ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ))),
      ‖Z_c m w‖ ≤ 1 ∧
      ‖Z_c m w‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) ∧
      ‖Z_c m w - w • toC2 (matApp (sineDerivProd K_s z₀ m) Y)‖ ≤
        C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))) :
    ∀ l ≥ i, ∀ w ∈ ball (0 : ℂ) (3 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
      ‖Z_c l w - w • toC2 (matApp (sineDerivProd K_s z₀ l) Y) - w ^ 2 • toC2 (w2 l)‖ ≤
        binC3 K_B K_f A_hi d_max χ₀ C_q * ‖w‖ ^ 3 *
          Real.exp (-(2993 / 1000) * χ₀ * (l : ℝ)) :=
  single_curve_Z3_bound hχ₀ hKB hKf hAhi hd1 hCq hi hK_bd hY hTb hZ_step hw2_step hw2_bd hZ_bd

attribute [irreducible] binCS3 binC3

noncomputable def binCDZ3Inhom (K_B K_f A_hi d_max χ₀ C_q C_w2 : ℝ) : ℝ :=
  let K_max := A_hi * d_max
  let C_trig := binCTrig K_B K_f A_hi d_max χ₀
  let C_M := binCM K_B K_f A_hi d_max χ₀
  let C_3 := binC3 K_B K_f A_hi d_max χ₀ C_q
  let C_DY1 := binCDY K_B K_f A_hi d_max χ₀ * Real.exp ((30 / 1000) * χ₀)
  let C_Dw2 := binCDw2 K_B K_f A_hi d_max χ₀ C_w2
  C_M * C_3 + 8 * Real.exp 1 * d_max * K_f ^ 3 + 8 * Real.exp 1 * K_max * C_trig * K_f ^ 3 +
    4 * Real.exp 1 * K_max * K_f ^ 2 * (C_DY1 + 3 * C_Dw2) + 2 * C_M * K_f * C_q +
    K_max * C_DY1 * C_q + K_max * (K_f + 3 * C_q) * C_Dw2

lemma binCDZ3Inhom_nonneg {K_B K_f A_hi d_max χ₀ C_q C_w2 : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2) :
    0 ≤ binCDZ3Inhom K_B K_f A_hi d_max χ₀ C_q C_w2 := by
  have := binCTrig_pos hχ₀ hKB hKf hAhi hd1
  have := binCM_pos hχ₀ hKB hKf hAhi hd1
  have := binC3_nonneg hχ₀ hKB hKf hAhi hd1 hCq
  have := binCDY_pos hχ₀ hKB hKf hAhi hd1
  have := binCDw2_pos hχ₀ hKB hKf hAhi hd1 hCw2
  dsimp [binCDZ3Inhom]; positivity

noncomputable def binCDZ3Hom (K_f A_hi d_max C_q : ℝ) : ℝ :=
  (A_hi * d_max) * (36 * Real.exp 1 * K_f ^ 2 + 3 * (K_f + 3 * C_q))

lemma binCDZ3Hom_pos {K_f A_hi d_max C_q : ℝ}
    (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) (hCq : 0 ≤ C_q) :
    0 < binCDZ3Hom K_f A_hi d_max C_q := by
  dsimp [binCDZ3Hom]; positivity

noncomputable def binCutoffZ (K_B K_f A_hi d_max χ₀ R C_q : ℝ) : ℕ :=
  let B_hom := 2 * binCT K_B K_f * binCDZ3Hom K_f A_hi d_max C_q *
    (1 - Real.exp (-(1136 / 1000) * χ₀))⁻¹
  max (binCutoff K_B K_f A_hi d_max χ₀ R)
    (⌈Real.log (max 1 B_hom) / ((197 / 1000) * χ₀)⌉₊ + 1)

noncomputable def binCDZ3 (K_B K_f A_hi d_max χ₀ C_q C_w2 : ℝ) : ℝ :=
  2 * binCT K_B K_f * binCDZ3Inhom K_B K_f A_hi d_max χ₀ C_q C_w2 *
    (1 - Real.exp (-(939 / 1000) * χ₀))⁻¹

lemma binCDZ3_nonneg {K_B K_f A_hi d_max χ₀ C_q C_w2 : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2) :
    0 ≤ binCDZ3 K_B K_f A_hi d_max χ₀ C_q C_w2 := by
  have := binCDZ3Inhom_nonneg hχ₀ hKB hKf hAhi hd1 hCq hCw2
  have hrat939 : Real.exp (-(939 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : 0 < (1 - Real.exp (-(939 / 1000) * χ₀))⁻¹ := inv_pos.mpr (sub_pos.mpr hrat939)
  dsimp [binCDZ3, binCT]; positivity

noncomputable def binCDZ (K_B K_f A_hi d_max χ₀ C_q C_w2 : ℝ) : ℝ :=
  3 * binCDY K_B K_f A_hi d_max χ₀ + 9 * binCDw2 K_B K_f A_hi d_max χ₀ C_w2 +
    27 * binCDZ3 K_B K_f A_hi d_max χ₀ C_q C_w2

/-- Cubic source vector `S3_m` in `Z3_backward_step_eq`. -/
noncomputable def z3SourceVec (K q : ℝ) (w : ℂ) (Y_next : ℝ × ℝ) (Z_next : ℂ × ℂ) : ℂ × ℂ :=
  ((0 : ℂ), (K : ℂ) *
    (sinRem3 q Z_next.2 - ((1 / 2 : ℂ) * Complex.sin (q : ℂ)) *
      (Z_next.2 ^ 2 - (w * (Y_next.2 : ℂ)) ^ 2)))

/-- Part I (`sinRem3`) of `z3SourceVec` difference bound at date `m`. -/
lemma norm_Z3_sinRem3_diff_le {K_B K_f A_hi d_max χ₀ C_w2 Δ_jet : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCw2 : 0 ≤ C_w2) (hΔ : 0 ≤ Δ_jet)
    {c_m A A' q q' : ℝ} (hc_m : |c_m| ≤ d_max)
    (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (hA_lip : |A' - A| ≤ Δ_jet)
    (m : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 3 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ)))
    (htrig : |Real.sin q' - Real.sin q| + |Real.cos q' - Real.cos q| ≤
      binCTrig K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)))
    {u u' ΔL ΔQ2 : ℂ} {ΔZ3 : ℂ × ℂ}
    (hu_one : ‖u‖ ≤ 1) (hu'_one : ‖u'‖ ≤ 1)
    (hu_lin : ‖u‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)))
    (hu'_lin : ‖u'‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)))
    (hΔu_eq : u' - u = ΔL + (ΔQ2 + ΔZ3.2))
    (hΔL_bd : ‖ΔL‖ ≤ (binCDY K_B K_f A_hi d_max χ₀ * Real.exp ((30 / 1000) * χ₀)) * Δ_jet * ‖w‖ *
      Real.exp ((30 / 1000) * χ₀ * (m : ℝ)))
    (hΔQ2_bd : ‖ΔQ2‖ ≤ binCDw2 K_B K_f A_hi d_max χ₀ C_w2 * Δ_jet * ‖w‖ ^ 2 *
      Real.exp (-(941 / 1000) * χ₀ * (m : ℝ))) :
    ‖(((A' * c_m - A * c_m : ℝ) : ℂ) * sinRem3 q' u' +
        ((A * c_m : ℝ) : ℂ) * (sinRem3 q' u' - sinRem3 q u') +
        ((A * c_m : ℝ) : ℂ) * (sinRem3 q u' - sinRem3 q u))‖ ≤
      (8 * Real.exp 1 * d_max * K_f ^ 3 +
        8 * Real.exp 1 * (A_hi * d_max) * binCTrig K_B K_f A_hi d_max χ₀ * K_f ^ 3 +
        4 * Real.exp 1 * (A_hi * d_max) * K_f ^ 2 *
          (binCDY K_B K_f A_hi d_max χ₀ * Real.exp ((30 / 1000) * χ₀) +
            3 * binCDw2 K_B K_f A_hi d_max χ₀ C_w2)) *
        Δ_jet * ‖w‖ ^ 3 * Real.exp (-(1940 / 1000) * χ₀ * (m : ℝ)) +
      (36 * Real.exp 1 * (A_hi * d_max) * K_f ^ 2) *
        Real.exp (-(199 / 1000) * χ₀ * (m : ℝ)) * ‖ΔZ3‖ := by
  have hχm : 0 ≤ χ₀ * (m : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg m)
  have hCTrig_nn : 0 ≤ binCTrig K_B K_f A_hi d_max χ₀ := (binCTrig_pos hχ₀ hKB hKf hAhi hd1).le
  have hCDY_nn : 0 ≤ binCDY K_B K_f A_hi d_max χ₀ := (binCDY_pos hχ₀ hKB hKf hAhi hd1).le
  have hCDw2_nn : 0 ≤ binCDw2 K_B K_f A_hi d_max χ₀ C_w2 :=
    (binCDw2_pos hχ₀ hKB hKf hAhi hd1 hCw2).le
  set K_max := A_hi * d_max
  set C_trig := binCTrig K_B K_f A_hi d_max χ₀
  set C_DY1 := binCDY K_B K_f A_hi d_max χ₀ * Real.exp ((30 / 1000) * χ₀)
  set C_Dw2 := binCDw2 K_B K_f A_hi d_max χ₀ C_w2
  set E_inh := Real.exp (-(1940 / 1000) * χ₀ * (m : ℝ))
  set E_hom := Real.exp (-(199 / 1000) * χ₀ * (m : ℝ))
  have hK_bd : |A * c_m| ≤ K_max := by
    dsimp [K_max]; rw [abs_mul, abs_of_pos hA_pos]
    exact mul_le_mul hA_hi hc_m (abs_nonneg _) (by linarith)
  have hKd : |A' * c_m - A * c_m| ≤ d_max * Δ_jet := by
    rw [← sub_mul, abs_mul]
    calc |A' - A| * |c_m| ≤ Δ_jet * d_max := mul_le_mul hA_lip hc_m (abs_nonneg _) hΔ
      _ = d_max * Δ_jet := by ring
  have hu'3_bd : ‖u'‖ ^ 3 ≤ 8 * K_f ^ 3 * ‖w‖ ^ 3 * Real.exp (-(2997 / 1000) * χ₀ * (m : ℝ)) := by
    calc ‖u'‖ ^ 3 ≤ (2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hu'_lin 3
      _ = 8 * K_f ^ 3 * ‖w‖ ^ 3 * (Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) ^ 3 := by ring
      _ = _ := by congr 1; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hIa : ‖((A' * c_m - A * c_m : ℝ) : ℂ) * sinRem3 q' u'‖ ≤
      (8 * Real.exp 1 * d_max * K_f ^ 3) * Δ_jet * ‖w‖ ^ 3 * E_inh := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsr := (norm_sinRem3_le q' hu'_one).trans
      (mul_le_mul_of_nonneg_left hu'3_bd (Real.exp_nonneg 1))
    have hex : Real.exp (-(2997 / 1000) * χ₀ * (m : ℝ)) ≤ E_inh := by
      dsimp [E_inh]; exact Real.exp_le_exp.mpr (by linarith)
    calc |A' * c_m - A * c_m| * ‖sinRem3 q' u'‖
        ≤ (d_max * Δ_jet) * (Real.exp 1 * (8 * K_f ^ 3 * ‖w‖ ^ 3 *
            Real.exp (-(2997 / 1000) * χ₀ * (m : ℝ)))) :=
          mul_le_mul hKd hsr (norm_nonneg _) (by positivity)
      _ = (8 * Real.exp 1 * d_max * K_f ^ 3 * Δ_jet * ‖w‖ ^ 3) *
            Real.exp (-(2997 / 1000) * χ₀ * (m : ℝ)) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hex
            (by positivity : 0 ≤ 8 * Real.exp 1 * d_max * K_f ^ 3 * Δ_jet * ‖w‖ ^ 3)
          linarith
  have hIb : ‖((A * c_m : ℝ) : ℂ) * (sinRem3 q' u' - sinRem3 q u')‖ ≤
      (8 * Real.exp 1 * K_max * C_trig * K_f ^ 3) * Δ_jet * ‖w‖ ^ 3 * E_inh := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsr := (norm_sinRem3_sub_q_le q q' hu'_one).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left htrig (Real.exp_nonneg 1)) hu'3_bd
        (by positivity) (by positivity))
    have hex : Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) *
        Real.exp (-(2997 / 1000) * χ₀ * (m : ℝ)) ≤ E_inh := by
      dsimp [E_inh]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc |A * c_m| * ‖sinRem3 q' u' - sinRem3 q u'‖
        ≤ K_max * ((Real.exp 1 * (C_trig * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)))) *
            (8 * K_f ^ 3 * ‖w‖ ^ 3 * Real.exp (-(2997 / 1000) * χ₀ * (m : ℝ)))) :=
          mul_le_mul hK_bd hsr (norm_nonneg _) (by positivity)
      _ = (8 * Real.exp 1 * K_max * C_trig * K_f ^ 3 * Δ_jet * ‖w‖ ^ 3) *
            (Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) *
              Real.exp (-(2997 / 1000) * χ₀ * (m : ℝ))) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hex
            (by positivity : 0 ≤ 8 * Real.exp 1 * K_max * C_trig * K_f ^ 3 * Δ_jet * ‖w‖ ^ 3)
          linarith
  have hIc : ‖((A * c_m : ℝ) : ℂ) * (sinRem3 q u' - sinRem3 q u)‖ ≤
      (4 * Real.exp 1 * K_max * K_f ^ 2 * (C_DY1 + 3 * C_Dw2)) * Δ_jet * ‖w‖ ^ 3 * E_inh +
        (36 * Real.exp 1 * K_max * K_f ^ 2) * E_hom * ‖ΔZ3‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmax_sq : (max ‖u'‖ ‖u‖) ^ 2 ≤
        4 * K_f ^ 2 * ‖w‖ ^ 2 * Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) := by
      have hm : max ‖u'‖ ‖u‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) :=
        max_le hu'_lin hu_lin
      calc (max ‖u'‖ ‖u‖) ^ 2
          ≤ (2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) ^ 2 := by
            rw [sq, sq]; exact mul_self_le_mul_self (le_trans (norm_nonneg _) (le_max_left _ _)) hm
        _ = 4 * K_f ^ 2 * ‖w‖ ^ 2 *
              (Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) *
                Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hΔu_bd : ‖u' - u‖ ≤ ‖ΔL‖ + ‖ΔQ2‖ + ‖ΔZ3‖ := by
      rw [hΔu_eq]
      have h2 : ‖ΔZ3.2‖ ≤ ‖ΔZ3‖ := le_max_right _ _
      refine (norm_add_le _ _).trans ?_
      linarith [norm_add_le ΔQ2 ΔZ3.2]
    have hbase : |A * c_m| * ‖sinRem3 q u' - sinRem3 q u‖ ≤
        (4 * Real.exp 1 * K_max * K_f ^ 2 * ‖w‖ ^ 2 *
          Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ))) *
          (‖ΔL‖ + ‖ΔQ2‖ + ‖ΔZ3‖) := by
      calc |A * c_m| * ‖sinRem3 q u' - sinRem3 q u‖
          ≤ K_max * (Real.exp 1 * (max ‖u'‖ ‖u‖) ^ 2 * ‖u' - u‖) :=
            mul_le_mul hK_bd (norm_sinRem3_sub_u_le q hu'_one hu_one)
              (norm_nonneg _) (by positivity)
        _ ≤ K_max * (Real.exp 1 *
              (4 * K_f ^ 2 * ‖w‖ ^ 2 * Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ))) *
              (‖ΔL‖ + ‖ΔQ2‖ + ‖ΔZ3‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hmax_sq (Real.exp_nonneg 1)) hΔu_bd
                (norm_nonneg _) (by positivity)) (by positivity)
        _ = _ := by ring
    have ht1 : (4 * Real.exp 1 * K_max * K_f ^ 2 * ‖w‖ ^ 2 *
          Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ))) * ‖ΔL‖ ≤
        (4 * Real.exp 1 * K_max * K_f ^ 2 * C_DY1) * Δ_jet * ‖w‖ ^ 3 * E_inh := by
      have hex : Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) *
          Real.exp ((30 / 1000) * χ₀ * (m : ℝ)) ≤ E_inh := by
        dsimp [E_inh]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc _ ≤ (4 * Real.exp 1 * K_max * K_f ^ 2 * ‖w‖ ^ 2 *
                Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ))) *
              (C_DY1 * Δ_jet * ‖w‖ * Real.exp ((30 / 1000) * χ₀ * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hΔL_bd (by positivity)
        _ = (4 * Real.exp 1 * K_max * K_f ^ 2 * C_DY1 * Δ_jet * ‖w‖ ^ 3) *
              (Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) *
                Real.exp ((30 / 1000) * χ₀ * (m : ℝ))) := by ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hex
              (by positivity : 0 ≤ 4 * Real.exp 1 * K_max * K_f ^ 2 * C_DY1 * Δ_jet * ‖w‖ ^ 3)
            linarith
    have ht2 : (4 * Real.exp 1 * K_max * K_f ^ 2 * ‖w‖ ^ 2 *
          Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ))) * ‖ΔQ2‖ ≤
        (12 * Real.exp 1 * K_max * K_f ^ 2 * C_Dw2) * Δ_jet * ‖w‖ ^ 3 * E_inh := by
      have hw4 : ‖w‖ ^ 2 * ‖w‖ ^ 2 ≤ 3 * ‖w‖ ^ 3 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) := by
        calc ‖w‖ ^ 2 * ‖w‖ ^ 2 = ‖w‖ ^ 3 * ‖w‖ := by ring
          _ ≤ ‖w‖ ^ 3 * (3 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hw (by positivity)
          _ = _ := by ring
      have hex : Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) *
          Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) *
          Real.exp (-(941 / 1000) * χ₀ * (m : ℝ)) ≤ E_inh := by
        dsimp [E_inh]; rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc _ ≤ (4 * Real.exp 1 * K_max * K_f ^ 2 * ‖w‖ ^ 2 *
                Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ))) *
              (C_Dw2 * Δ_jet * ‖w‖ ^ 2 * Real.exp (-(941 / 1000) * χ₀ * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hΔQ2_bd (by positivity)
        _ = (4 * Real.exp 1 * K_max * K_f ^ 2 * C_Dw2 * Δ_jet *
              Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) *
              Real.exp (-(941 / 1000) * χ₀ * (m : ℝ))) * (‖w‖ ^ 2 * ‖w‖ ^ 2) := by ring
        _ ≤ (4 * Real.exp 1 * K_max * K_f ^ 2 * C_Dw2 * Δ_jet *
              Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) *
              Real.exp (-(941 / 1000) * χ₀ * (m : ℝ))) *
              (3 * ‖w‖ ^ 3 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hw4 (by positivity)
        _ = (12 * Real.exp 1 * K_max * K_f ^ 2 * C_Dw2 * Δ_jet * ‖w‖ ^ 3) *
              (Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) *
                Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) *
                Real.exp (-(941 / 1000) * χ₀ * (m : ℝ))) := by ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hex
              (by positivity : 0 ≤ 12 * Real.exp 1 * K_max * K_f ^ 2 * C_Dw2 * Δ_jet * ‖w‖ ^ 3)
            linarith
    have ht3 : (4 * Real.exp 1 * K_max * K_f ^ 2 * ‖w‖ ^ 2 *
          Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ))) * ‖ΔZ3‖ ≤
        (36 * Real.exp 1 * K_max * K_f ^ 2) * E_hom * ‖ΔZ3‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hw2 : ‖w‖ ^ 2 ≤ 9 * Real.exp ((1600 / 1000) * χ₀ * (m : ℝ)) := by
        calc ‖w‖ ^ 2 ≤ (3 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ))) ^ 2 := by
              rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) hw
          _ = 9 * (Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) *
                Real.exp ((800 / 1000) * χ₀ * (m : ℝ))) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
      have hex : Real.exp ((1600 / 1000) * χ₀ * (m : ℝ)) *
          Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) ≤ E_hom := by
        dsimp [E_hom]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc 4 * Real.exp 1 * K_max * K_f ^ 2 * ‖w‖ ^ 2 *
              Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ))
          ≤ 4 * Real.exp 1 * K_max * K_f ^ 2 *
              (9 * Real.exp ((1600 / 1000) * χ₀ * (m : ℝ))) *
              Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw2 (by positivity)) (Real.exp_nonneg _)
        _ = (36 * Real.exp 1 * K_max * K_f ^ 2) *
              (Real.exp ((1600 / 1000) * χ₀ * (m : ℝ)) *
                Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
    linarith
  have ht1 := norm_add_le
    (((A' * c_m - A * c_m : ℝ) : ℂ) * sinRem3 q' u' +
      ((A * c_m : ℝ) : ℂ) * (sinRem3 q' u' - sinRem3 q u'))
    (((A * c_m : ℝ) : ℂ) * (sinRem3 q u' - sinRem3 q u))
  have ht2 := norm_add_le (((A' * c_m - A * c_m : ℝ) : ℂ) * sinRem3 q' u')
    (((A * c_m : ℝ) : ℂ) * (sinRem3 q' u' - sinRem3 q u'))
  linarith

/-- Part II (`(1 / 2) * sin * (u^2 - L^2)`) of `z3SourceVec` difference bound at date `m`. -/
lemma norm_Z3_quad_diff_le {K_B K_f A_hi d_max χ₀ C_q C_w2 Δ_jet : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2) (hΔ : 0 ≤ Δ_jet)
    {c_m A A' q q' : ℝ} (hc_m : |c_m| ≤ d_max)
    (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (hA_lip : |A' - A| ≤ Δ_jet)
    (m : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 3 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ)))
    (htrig : |Real.sin q' - Real.sin q| + |Real.cos q' - Real.cos q| ≤
      binCTrig K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)))
    {u u' L L' ΔQ2 : ℂ} {ΔZ3 : ℂ × ℂ}
    (hu'_lin : ‖u'‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)))
    (hL_bd : ‖L‖ ≤ K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)))
    (hL'_bd : ‖L'‖ ≤ K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)))
    (hQ_bd : ‖u - L‖ ≤ C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)))
    (hQ'_bd : ‖u' - L'‖ ≤ C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)))
    (hΔQ_eq : (u' - L') - (u - L) = ΔQ2 + ΔZ3.2)
    (hΔL_bd : ‖L' - L‖ ≤ (binCDY K_B K_f A_hi d_max χ₀ * Real.exp ((30 / 1000) * χ₀)) *
      Δ_jet * ‖w‖ * Real.exp ((30 / 1000) * χ₀ * (m : ℝ)))
    (hΔQ2_bd : ‖ΔQ2‖ ≤ binCDw2 K_B K_f A_hi d_max χ₀ C_w2 * Δ_jet * ‖w‖ ^ 2 *
      Real.exp (-(941 / 1000) * χ₀ * (m : ℝ))) :
    ‖(1 / 2 : ℂ) * ((A' * c_m * Real.sin q' - A * c_m * Real.sin q : ℝ) : ℂ) * (u' ^ 2 - L' ^ 2) +
        (1 / 2 : ℂ) * ((A * c_m * Real.sin q : ℝ) : ℂ) *
          (2 * (L' - L) * (u' - L') +
            (2 * L + (u' - L') + (u - L)) * ((u' - L') - (u - L)))‖ ≤
      (2 * binCM K_B K_f A_hi d_max χ₀ * K_f * C_q +
        (A_hi * d_max) * (binCDY K_B K_f A_hi d_max χ₀ * Real.exp ((30 / 1000) * χ₀)) * C_q +
        (A_hi * d_max) * (K_f + 3 * C_q) * binCDw2 K_B K_f A_hi d_max χ₀ C_w2) *
        Δ_jet * ‖w‖ ^ 3 * Real.exp (-(1940 / 1000) * χ₀ * (m : ℝ)) +
      (3 * (A_hi * d_max) * (K_f + 3 * C_q)) *
        Real.exp (-(199 / 1000) * χ₀ * (m : ℝ)) * ‖ΔZ3‖ := by
  have hχm : 0 ≤ χ₀ * (m : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg m)
  have hCM_nn : 0 ≤ binCM K_B K_f A_hi d_max χ₀ := (binCM_pos hχ₀ hKB hKf hAhi hd1).le
  have hCDY_nn : 0 ≤ binCDY K_B K_f A_hi d_max χ₀ := (binCDY_pos hχ₀ hKB hKf hAhi hd1).le
  have hCDw2_nn : 0 ≤ binCDw2 K_B K_f A_hi d_max χ₀ C_w2 :=
    (binCDw2_pos hχ₀ hKB hKf hAhi hd1 hCw2).le
  set K_max := A_hi * d_max
  set C_M := binCM K_B K_f A_hi d_max χ₀
  set C_DY1 := binCDY K_B K_f A_hi d_max χ₀ * Real.exp ((30 / 1000) * χ₀)
  set C_Dw2 := binCDw2 K_B K_f A_hi d_max χ₀ C_w2
  set E_inh := Real.exp (-(1940 / 1000) * χ₀ * (m : ℝ))
  set E_hom := Real.exp (-(199 / 1000) * χ₀ * (m : ℝ))
  have hK_bd : |A * c_m| ≤ K_max := by
    dsimp [K_max]; rw [abs_mul, abs_of_pos hA_pos]
    exact mul_le_mul hA_hi hc_m (abs_nonneg _) (by linarith)
  have hKsin := kick_trig_diff_le hχ₀ hKB hKf hAhi hd1 hΔ hc_m hA_pos hA_hi hA_lip
    m Real.sin Real.abs_sin_le_one ((le_add_of_nonneg_right (abs_nonneg _)).trans htrig)
  have hIIa : ‖(1 / 2 : ℂ) * ((A' * c_m * Real.sin q' - A * c_m * Real.sin q : ℝ) : ℂ) *
        (u' ^ 2 - L' ^ 2)‖ ≤
      (2 * C_M * K_f * C_q) * Δ_jet * ‖w‖ ^ 3 * E_inh := by
    have hfac : u' ^ 2 - L' ^ 2 = (u' + L') * (u' - L') := by ring
    have hsum_uL : ‖u' + L'‖ ≤ 3 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) :=
      (norm_add_le _ _).trans (by linarith)
    have hprod_uL : ‖u' ^ 2 - L' ^ 2‖ ≤
        3 * K_f * C_q * ‖w‖ ^ 3 * Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ)) := by
      rw [hfac, norm_mul]
      calc ‖u' + L'‖ * ‖u' - L'‖
          ≤ (3 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) *
              (C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))) :=
            mul_le_mul hsum_uL hQ'_bd (norm_nonneg _) (by positivity)
        _ = 3 * K_f * C_q * ‖w‖ ^ 3 *
              (Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) *
                Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hhalfC : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_mul, norm_mul, hhalfC, Complex.norm_real, Real.norm_eq_abs]
    have hex : Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) *
        Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ)) ≤ E_inh := by
      dsimp [E_inh]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hnn_m : 0 ≤ C_M * K_f * C_q * Δ_jet * ‖w‖ ^ 3 * E_inh := by
      dsimp [E_inh]; positivity
    calc (1 / 2 : ℝ) * |A' * c_m * Real.sin q' - A * c_m * Real.sin q| * ‖u' ^ 2 - L' ^ 2‖
        ≤ (1 / 2 : ℝ) * (C_M * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ))) *
            (3 * K_f * C_q * ‖w‖ ^ 3 * Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKsin (by norm_num)) hprod_uL
            (norm_nonneg _) (by positivity)
      _ = ((3 / 2 : ℝ) * C_M * K_f * C_q * Δ_jet * ‖w‖ ^ 3) *
            (Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) *
              Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ))) := by ring
      _ ≤ (3 / 2 : ℝ) * C_M * K_f * C_q * Δ_jet * ‖w‖ ^ 3 * E_inh := by
          have := mul_le_mul_of_nonneg_left hex
            (by positivity : 0 ≤ (3 / 2 : ℝ) * C_M * K_f * C_q * Δ_jet * ‖w‖ ^ 3)
          linarith
      _ ≤ _ := by linarith
  have hIIb : ‖(1 / 2 : ℂ) * ((A * c_m * Real.sin q : ℝ) : ℂ) *
        (2 * (L' - L) * (u' - L') +
          (2 * L + (u' - L') + (u - L)) * ((u' - L') - (u - L)))‖ ≤
      (K_max * C_DY1 * C_q + K_max * (K_f + 3 * C_q) * C_Dw2) * Δ_jet * ‖w‖ ^ 3 * E_inh +
        (3 * K_max * (K_f + 3 * C_q)) * E_hom * ‖ΔZ3‖ := by
    have hpre : ‖(1 / 2 : ℂ) * ((A * c_m * Real.sin q : ℝ) : ℂ)‖ ≤ (1 / 2 : ℝ) * K_max := by
      have hhalfC : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [norm_mul, hhalfC, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc (1 / 2 : ℝ) * (|A * c_m| * |Real.sin q|) ≤ (1 / 2 : ℝ) * (K_max * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hK_bd (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
              (by norm_num)
        _ = _ := by ring
    have h2LQ : ‖2 * L + (u' - L') + (u - L)‖ ≤
        2 * (K_f + 3 * C_q) * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) := by
      have h2L : ‖(2 : ℂ) * L‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) := by
        rw [norm_mul, Complex.norm_ofNat]; linarith
      have hw_1996 : ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)) ≤
          3 * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) := by
        have hex : Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) *
            Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)) ≤
            Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))
            = ‖w‖ * (‖w‖ * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))) := by ring
          _ ≤ ‖w‖ * ((3 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ))) *
                Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hw (Real.exp_nonneg _)) (norm_nonneg _)
          _ = 3 * ‖w‖ * (Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) *
                Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
      have hQ1 : ‖u' - L'‖ ≤ 3 * C_q * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) :=
        hQ'_bd.trans (by
          calc C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))
              = C_q * (‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))) := by ring
            _ ≤ C_q * (3 * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) :=
                mul_le_mul_of_nonneg_left hw_1996 hCq
            _ = _ := by ring)
      have hQ2 : ‖u - L‖ ≤ 3 * C_q * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) :=
        hQ_bd.trans (by
          calc C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))
              = C_q * (‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))) := by ring
            _ ≤ C_q * (3 * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) :=
                mul_le_mul_of_nonneg_left hw_1996 hCq
            _ = _ := by ring)
      have htri1 := norm_add_le ((2 : ℂ) * L + (u' - L')) (u - L)
      have htri2 := norm_add_le ((2 : ℂ) * L) (u' - L')
      linarith
    have ha : ((1 / 2 : ℝ) * K_max) * ‖(2 : ℂ) * (L' - L) * (u' - L')‖ ≤
        (K_max * C_DY1 * C_q) * Δ_jet * ‖w‖ ^ 3 * E_inh := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hex : Real.exp ((30 / 1000) * χ₀ * (m : ℝ)) *
          Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)) ≤ E_inh := by
        dsimp [E_inh]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc ((1 / 2 : ℝ) * K_max) * (2 * ‖L' - L‖ * ‖u' - L'‖)
          ≤ ((1 / 2 : ℝ) * K_max) *
              (2 * (C_DY1 * Δ_jet * ‖w‖ * Real.exp ((30 / 1000) * χ₀ * (m : ℝ))) *
                (C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hΔL_bd (by norm_num)) hQ'_bd
                (norm_nonneg _) (by positivity)) (by positivity)
        _ = (K_max * C_DY1 * C_q * Δ_jet * ‖w‖ ^ 3) *
              (Real.exp ((30 / 1000) * χ₀ * (m : ℝ)) *
                Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))) := by ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hex
              (by positivity : 0 ≤ K_max * C_DY1 * C_q * Δ_jet * ‖w‖ ^ 3)
            linarith
    have hb : ((1 / 2 : ℝ) * K_max) * ‖(2 * L + (u' - L') + (u - L)) * ((u' - L') - (u - L))‖ ≤
        (K_max * (K_f + 3 * C_q) * C_Dw2) * Δ_jet * ‖w‖ ^ 3 * E_inh +
          (3 * K_max * (K_f + 3 * C_q)) * E_hom * ‖ΔZ3‖ := by
      rw [norm_mul, hΔQ_eq]
      have hΔQ_le : ‖ΔQ2 + ΔZ3.2‖ ≤ ‖ΔQ2‖ + ‖ΔZ3‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (le_max_right _ _))
      have h1 : ((1 / 2 : ℝ) * K_max) *
            (2 * (K_f + 3 * C_q) * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) *
            ‖ΔQ2‖ ≤
          (K_max * (K_f + 3 * C_q) * C_Dw2) * Δ_jet * ‖w‖ ^ 3 * E_inh := by
        have hex : Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) *
            Real.exp (-(941 / 1000) * χ₀ * (m : ℝ)) = E_inh := by
          dsimp [E_inh]; rw [← Real.exp_add]; congr 1; ring
        calc _ ≤ ((1 / 2 : ℝ) * K_max) *
                (2 * (K_f + 3 * C_q) * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) *
                (C_Dw2 * Δ_jet * ‖w‖ ^ 2 * Real.exp (-(941 / 1000) * χ₀ * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hΔQ2_bd (by positivity)
          _ = (K_max * (K_f + 3 * C_q) * C_Dw2 * Δ_jet * ‖w‖ ^ 3) *
                (Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) *
                  Real.exp (-(941 / 1000) * χ₀ * (m : ℝ))) := by ring
          _ = _ := by rw [hex]
      have h2 : ((1 / 2 : ℝ) * K_max) *
            (2 * (K_f + 3 * C_q) * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) *
            ‖ΔZ3‖ ≤
          (3 * K_max * (K_f + 3 * C_q)) * E_hom * ‖ΔZ3‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hex : Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) *
            Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) = E_hom := by
          dsimp [E_hom]; rw [← Real.exp_add]; congr 1; ring
        calc ((1 / 2 : ℝ) * K_max) *
              (2 * (K_f + 3 * C_q) * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)))
            ≤ ((1 / 2 : ℝ) * K_max) *
                (2 * (K_f + 3 * C_q) * (3 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ))) *
                  Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hw (by positivity)) (Real.exp_nonneg _))
                (by positivity)
          _ = (3 * K_max * (K_f + 3 * C_q)) *
                (Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) *
                  Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) := by ring
          _ = _ := by rw [hex]
      have hprod := mul_le_mul_of_nonneg_left
        (mul_le_mul h2LQ hΔQ_le (norm_nonneg _) (by positivity))
        (by positivity : 0 ≤ (1 / 2 : ℝ) * K_max)
      linarith
    rw [norm_mul]
    have hsum_in := norm_add_le ((2 : ℂ) * (L' - L) * (u' - L'))
      ((2 * L + (u' - L') + (u - L)) * ((u' - L') - (u - L)))
    have h1 := mul_le_mul hpre hsum_in (norm_nonneg _) (by positivity)
    linarith
  have ht3 := norm_add_le
    ((1 / 2 : ℂ) * ((A' * c_m * Real.sin q' - A * c_m * Real.sin q : ℝ) : ℂ) * (u' ^ 2 - L' ^ 2))
    ((1 / 2 : ℂ) * ((A * c_m * Real.sin q : ℝ) : ℂ) *
      (2 * (L' - L) * (u' - L') +
        (2 * L + (u' - L') + (u - L)) * ((u' - L') - (u - L))))
  linarith

/-- Single-step algebraic bound on the `ΔZ3` backward source `T_mat + (S3' - S3)` at date `m`. -/
lemma norm_Z3_diff_source_le {K_B K_f A_hi d_max χ₀ C_q C_w2 Δ_jet : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2) (hΔ : 0 ≤ Δ_jet)
    {c_m A A' q q' : ℝ} (hc_m : |c_m| ≤ d_max)
    (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (hA_lip : |A' - A| ≤ Δ_jet)
    (m : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 3 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ)))
    (htrig : |Real.sin q' - Real.sin q| + |Real.cos q' - Real.cos q| ≤
      binCTrig K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)))
    {Y_next Y_next' w2_next w2_next' : ℝ × ℝ} {Z_next Z_next' : ℂ × ℂ}
    (hu_one : ‖Z_next.2‖ ≤ 1) (hu'_one : ‖Z_next'.2‖ ≤ 1)
    (hu_lin : ‖Z_next.2‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)))
    (hu'_lin : ‖Z_next'.2‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)))
    (hL_bd : ‖w * (Y_next.2 : ℂ)‖ ≤ K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)))
    (hL'_bd : ‖w * (Y_next'.2 : ℂ)‖ ≤ K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)))
    (hQ_bd : ‖Z_next.2 - w * (Y_next.2 : ℂ)‖ ≤
      C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)))
    (hQ'_bd : ‖Z_next'.2 - w * (Y_next'.2 : ℂ)‖ ≤
      C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)))
    (hZ3'_bd : ‖Z_next' - w • toC2 Y_next' - w ^ 2 • toC2 w2_next'‖ ≤
      binC3 K_B K_f A_hi d_max χ₀ C_q * ‖w‖ ^ 3 * Real.exp (-(2993 / 1000) * χ₀ * (m : ℝ)))
    (hΔL_bd : ‖w * (Y_next'.2 : ℂ) - w * (Y_next.2 : ℂ)‖ ≤
      (binCDY K_B K_f A_hi d_max χ₀ * Real.exp ((30 / 1000) * χ₀)) * Δ_jet * ‖w‖ *
        Real.exp ((30 / 1000) * χ₀ * (m : ℝ)))
    (hΔQ2_bd : ‖w ^ 2 * (w2_next'.2 : ℂ) - w ^ 2 * (w2_next.2 : ℂ)‖ ≤
      binCDw2 K_B K_f A_hi d_max χ₀ C_w2 * Δ_jet * ‖w‖ ^ 2 *
        Real.exp (-(941 / 1000) * χ₀ * (m : ℝ))) :
    ‖(matAppC (sl2Inv !![2 + A' * c_m * Real.cos q', -1; 1, 0])
          (Z_next' - w • toC2 Y_next' - w ^ 2 • toC2 w2_next') -
        matAppC (sl2Inv !![2 + A * c_m * Real.cos q, -1; 1, 0])
          (Z_next' - w • toC2 Y_next' - w ^ 2 • toC2 w2_next')) +
      (z3SourceVec (A' * c_m) q' w Y_next' Z_next' -
        z3SourceVec (A * c_m) q w Y_next Z_next)‖ ≤
      binCDZ3Inhom K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet * ‖w‖ ^ 3 *
        Real.exp (-(1940 / 1000) * χ₀ * (m : ℝ)) +
      binCDZ3Hom K_f A_hi d_max C_q * Real.exp (-(199 / 1000) * χ₀ * (m : ℝ)) *
        ‖(Z_next' - w • toC2 Y_next' - w ^ 2 • toC2 w2_next') -
          (Z_next - w • toC2 Y_next - w ^ 2 • toC2 w2_next)‖ := by
  have hχm : 0 ≤ χ₀ * (m : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg m)
  have hCM_nn : 0 ≤ binCM K_B K_f A_hi d_max χ₀ := (binCM_pos hχ₀ hKB hKf hAhi hd1).le
  have hC3_nn : 0 ≤ binC3 K_B K_f A_hi d_max χ₀ C_q := binC3_nonneg hχ₀ hKB hKf hAhi hd1 hCq
  set Z3_next := Z_next - w • toC2 Y_next - w ^ 2 • toC2 w2_next
  set Z3_next' := Z_next' - w • toC2 Y_next' - w ^ 2 • toC2 w2_next'
  set E_inh := Real.exp (-(1940 / 1000) * χ₀ * (m : ℝ))
  have hKcos := kick_trig_diff_le hχ₀ hKB hKf hAhi hd1 hΔ hc_m hA_pos hA_hi hA_lip
    m Real.cos Real.abs_cos_le_one ((le_add_of_nonneg_left (abs_nonneg _)).trans htrig)
  have hTmat : ‖matAppC (sl2Inv !![2 + A' * c_m * Real.cos q', -1; 1, 0]) Z3_next' -
        matAppC (sl2Inv !![2 + A * c_m * Real.cos q, -1; 1, 0]) Z3_next'‖ ≤
      (binCM K_B K_f A_hi d_max χ₀ * binC3 K_B K_f A_hi d_max χ₀ C_q) *
        Δ_jet * ‖w‖ ^ 3 * E_inh := by
    have hEq : matAppC (sl2Inv !![2 + A' * c_m * Real.cos q', -1; 1, 0]) Z3_next' -
        matAppC (sl2Inv !![2 + A * c_m * Real.cos q, -1; 1, 0]) Z3_next' =
        ((0 : ℂ), ((A' * c_m * Real.cos q' - A * c_m * Real.cos q : ℝ) : ℂ) * Z3_next'.2) := by
      ext <;> (simp [sl2Inv, matAppC]; try ring)
    rw [hEq, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hex : Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) *
        Real.exp (-(2993 / 1000) * χ₀ * (m : ℝ)) ≤ E_inh := by
      dsimp [E_inh]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc |A' * c_m * Real.cos q' - A * c_m * Real.cos q| * ‖Z3_next'.2‖
        ≤ (binCM K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (m : ℝ))) *
            (binC3 K_B K_f A_hi d_max χ₀ C_q * ‖w‖ ^ 3 *
              Real.exp (-(2993 / 1000) * χ₀ * (m : ℝ))) :=
          mul_le_mul hKcos ((le_max_right _ _).trans hZ3'_bd) (norm_nonneg _) (by positivity)
      _ = (binCM K_B K_f A_hi d_max χ₀ * binC3 K_B K_f A_hi d_max χ₀ C_q * Δ_jet * ‖w‖ ^ 3) *
            (Real.exp ((1020 / 1000) * χ₀ * (m : ℝ)) *
              Real.exp (-(2993 / 1000) * χ₀ * (m : ℝ))) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hex
            (by positivity : 0 ≤ binCM K_B K_f A_hi d_max χ₀ *
              binC3 K_B K_f A_hi d_max χ₀ C_q * Δ_jet * ‖w‖ ^ 3)
          linarith
  set u := Z_next.2; set u' := Z_next'.2
  set L := w * (Y_next.2 : ℂ); set L' := w * (Y_next'.2 : ℂ)
  set Q2 := w ^ 2 * (w2_next.2 : ℂ); set Q2' := w ^ 2 * (w2_next'.2 : ℂ)
  have hS3_eq : (z3SourceVec (A' * c_m) q' w Y_next' Z_next' -
        z3SourceVec (A * c_m) q w Y_next Z_next).1 = 0 ∧
      (z3SourceVec (A' * c_m) q' w Y_next' Z_next' -
        z3SourceVec (A * c_m) q w Y_next Z_next).2 =
        (((A' * c_m - A * c_m : ℝ) : ℂ) * sinRem3 q' u' +
          ((A * c_m : ℝ) : ℂ) * (sinRem3 q' u' - sinRem3 q u') +
          ((A * c_m : ℝ) : ℂ) * (sinRem3 q u' - sinRem3 q u)) -
        ((1 / 2 : ℂ) * ((A' * c_m * Real.sin q' - A * c_m * Real.sin q : ℝ) : ℂ) *
            (u' ^ 2 - L' ^ 2) +
          (1 / 2 : ℂ) * ((A * c_m * Real.sin q : ℝ) : ℂ) *
            (2 * (L' - L) * (u' - L') +
              (2 * L + (u' - L') + (u - L)) * ((u' - L') - (u - L)))) := by
    refine ⟨by simp [z3SourceVec], ?_⟩
    simp only [z3SourceVec, u, u', L, L', Prod.snd_sub, ← Complex.ofReal_sin,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hΔQ_eq : (u' - L') - (u - L) = (Q2' - Q2) + (Z3_next' - Z3_next).2 := by
    dsimp [u', u, L', L, Q2', Q2, Z3_next', Z3_next]; simp [toC2]; ring
  have hΔu_eq : u' - u = (L' - L) + ((Q2' - Q2) + (Z3_next' - Z3_next).2) := by
    rw [← hΔQ_eq]; ring
  have hpartI := norm_Z3_sinRem3_diff_le hχ₀ hKB hKf hAhi hd1 hCw2 hΔ hc_m
    hA_pos hA_hi hA_lip m w hw htrig hu_one hu'_one hu_lin hu'_lin hΔu_eq hΔL_bd hΔQ2_bd
  have hpartII := norm_Z3_quad_diff_le hχ₀ hKB hKf hAhi hd1 hCq hCw2 hΔ hc_m
    hA_pos hA_hi hA_lip m w hw htrig hu'_lin hL_bd hL'_bd hQ_bd hQ'_bd hΔQ_eq hΔL_bd hΔQ2_bd
  have hS3_norm : ‖z3SourceVec (A' * c_m) q' w Y_next' Z_next' -
        z3SourceVec (A * c_m) q w Y_next Z_next‖ ≤
      (8 * Real.exp 1 * d_max * K_f ^ 3 +
          8 * Real.exp 1 * (A_hi * d_max) * binCTrig K_B K_f A_hi d_max χ₀ * K_f ^ 3 +
          4 * Real.exp 1 * (A_hi * d_max) * K_f ^ 2 *
            (binCDY K_B K_f A_hi d_max χ₀ * Real.exp ((30 / 1000) * χ₀) +
              3 * binCDw2 K_B K_f A_hi d_max χ₀ C_w2) +
          2 * binCM K_B K_f A_hi d_max χ₀ * K_f * C_q +
          (A_hi * d_max) * (binCDY K_B K_f A_hi d_max χ₀ * Real.exp ((30 / 1000) * χ₀)) * C_q +
          (A_hi * d_max) * (K_f + 3 * C_q) * binCDw2 K_B K_f A_hi d_max χ₀ C_w2) *
        Δ_jet * ‖w‖ ^ 3 * E_inh +
      binCDZ3Hom K_f A_hi d_max C_q *
        Real.exp (-(199 / 1000) * χ₀ * (m : ℝ)) * ‖Z3_next' - Z3_next‖ := by
    rw [Prod.norm_def, hS3_eq.1, hS3_eq.2, norm_zero, max_eq_right (norm_nonneg _)]
    have ht0 := norm_sub_le
      (((A' * c_m - A * c_m : ℝ) : ℂ) * sinRem3 q' u' +
        ((A * c_m : ℝ) : ℂ) * (sinRem3 q' u' - sinRem3 q u') +
        ((A * c_m : ℝ) : ℂ) * (sinRem3 q u' - sinRem3 q u))
      ((1 / 2 : ℂ) * ((A' * c_m * Real.sin q' - A * c_m * Real.sin q : ℝ) : ℂ) *
          (u' ^ 2 - L' ^ 2) +
        (1 / 2 : ℂ) * ((A * c_m * Real.sin q : ℝ) : ℂ) *
          (2 * (L' - L) * (u' - L') +
            (2 * L + (u' - L') + (u - L)) * ((u' - L') - (u - L))))
    dsimp [binCDZ3Hom]
    dsimp [E_inh] at ht0 hpartI hpartII ⊢
    linarith
  refine (norm_add_le _ _).trans ((add_le_add hTmat hS3_norm).trans (le_of_eq ?_))
  dsimp [binCDZ3Inhom, E_inh]
  ring

attribute [irreducible] binCDZ3Inhom binCDZ3Hom

/-- Telescoping and contraction bootstrap (`r → ∞`) for a backward cubic difference `ΔZ3`. -/
lemma two_curve_Z3_bootstrap_bound {K_s : ℤ → ℝ} {z₀ : ℝ × ℝ}
    {K_B K_f A_hi d_max χ₀ C_q C_w2 Δ_jet : ℝ} {i : ℕ} {w : ℂ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2) (hΔ : 0 ≤ Δ_jet)
    (hTb : ∀ {a b : ℕ}, a ≤ b → ∀ v : ℂ × ℂ,
      ‖matAppC (sineDerivProd K_s z₀ a * sl2Inv (sineDerivProd K_s z₀ b)) v‖ ≤
        binCT K_B K_f * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) +
          (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖)
    (hhom_half : ∀ l ≥ i,
      binCT K_B K_f * binCDZ3Hom K_f A_hi d_max C_q *
        (1 - Real.exp (-(1136 / 1000) * χ₀))⁻¹ *
        Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) ≤ 1 / 2)
    {ΔZ3 ΔS : ℕ → ℂ × ℂ}
    (hΔZ3_step : ∀ m : ℕ,
      ΔZ3 m = matAppC (sl2Inv (sineDerivMat K_s (m : ℤ) (sineOrbit K_s z₀ m))) (ΔZ3 (m + 1)) +
        ΔS m)
    (hΔZ3_apriori : ∀ l ≥ i,
      ‖ΔZ3 l‖ ≤ 2 * binC3 K_B K_f A_hi d_max χ₀ C_q * ‖w‖ ^ 3 *
        Real.exp (-(2993 / 1000) * χ₀ * (l : ℝ)))
    (hΔS_bd : ∀ m ≥ i,
      ‖ΔS m‖ ≤ binCDZ3Inhom K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet * ‖w‖ ^ 3 *
          Real.exp (-(1940 / 1000) * χ₀ * (m : ℝ)) +
        binCDZ3Hom K_f A_hi d_max C_q * Real.exp (-(199 / 1000) * χ₀ * (m : ℝ)) *
          ‖ΔZ3 (m + 1)‖) :
    ‖ΔZ3 i‖ ≤ binCDZ3 K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet * ‖w‖ ^ 3 *
      Real.exp (-(1938 / 1000) * χ₀ * (i : ℝ)) := by
  have htel : ∀ (l K : ℕ),
      ΔZ3 l = matAppC (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (l + K)))
          (ΔZ3 (l + K)) +
        ∑ j ∈ Finset.range K,
          matAppC (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (l + j)))
            (ΔS (l + j)) := by
    intro l K
    induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero,
        mul_sl2Inv (det_sineDerivProd K_s z₀ l)]
      ext <;> simp [matAppC]
    | succ K ihK =>
      rw [ihK, Finset.sum_range_succ, hΔZ3_step (l + K)]
      have hlin_add : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℂ × ℂ),
          matAppC M (u + v) = matAppC M u + matAppC M v := by
        intro M u v; ext <;> simp [matAppC] <;> ring
      have hsl2_mul : ∀ A_m B_m : Matrix (Fin 2) (Fin 2) ℝ,
          sl2Inv (A_m * B_m) = sl2Inv B_m * sl2Inv A_m := by
        intro A_m B_m; ext a b
        rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
          simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have hmul_id : (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (l + K))) *
          sl2Inv (sineDerivMat K_s ((l + K : ℕ) : ℤ) (sineOrbit K_s z₀ (l + K))) =
          sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (l + (K + 1))) := by
        have hidx : l + (K + 1) = (l + K) + 1 := by omega
        rw [hidx]
        have hP : sineDerivProd K_s z₀ ((l + K) + 1) =
            sineDerivMat K_s ((l + K : ℕ) : ℤ) (sineOrbit K_s z₀ (l + K)) *
              sineDerivProd K_s z₀ (l + K) := rfl
        rw [hP, hsl2_mul, Matrix.mul_assoc]
      rw [hlin_add, ← matAppC_mul, hmul_id]; abel
  have hrat939 : Real.exp (-(939 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrat1136 : Real.exp (-(1136 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hHom_pos := binCDZ3Hom_pos hKf hAhi hd1 hCq
  have hInh_nn := binCDZ3Inhom_nonneg hχ₀ hKB hKf hAhi hd1 hCq hCw2
  have hC3_nn := binC3_nonneg hχ₀ hKB hKf hAhi hd1 hCq
  have hCDZ3_nn := binCDZ3_nonneg hχ₀ hKB hKf hAhi hd1 hCq hCw2
  set F_0 := (1 / 2 : ℝ) * binCDZ3 K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet * ‖w‖ ^ 3
  set M_0 := 2 * binC3 K_B K_f A_hi d_max χ₀ C_q * ‖w‖ ^ 3
  have hM0_nn : 0 ≤ M_0 := by dsimp [M_0]; positivity
  have hF0_nn : 0 ≤ F_0 := by dsimp [F_0]; positivity
  have hterm_zero : ∀ l ≥ i,
      Tendsto (fun K : ℕ =>
        ‖matAppC (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (l + K)))
          (ΔZ3 (l + K))‖) atTop (𝓝 0) := by
    intro l hl
    let C_t := binCT K_B K_f * M_0 * Real.exp (-(2991 / 1000) * χ₀ * (l : ℝ))
    have hbd : ∀ K : ℕ, ‖matAppC (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (l + K)))
          (ΔZ3 (l + K))‖ ≤ C_t * Real.exp (-((1992 / 1000) * χ₀) * (K : ℝ)) := fun K => by
      have hlK : i ≤ l + K := le_trans hl (Nat.le_add_right l K)
      have hΔK : ‖ΔZ3 (l + K)‖ ≤ M_0 * Real.exp (-(2993 / 1000) * χ₀ * ((l + K : ℕ) : ℝ)) :=
        hΔZ3_apriori (l + K) hlK
      have hex : Real.exp ((1001 / 1000) * χ₀ * (((l + K : ℕ) : ℝ) - (l : ℝ)) +
            (2 / 1000) * χ₀ * (l : ℝ)) *
          Real.exp (-(2993 / 1000) * χ₀ * ((l + K : ℕ) : ℝ)) =
          Real.exp (-(2991 / 1000) * χ₀ * (l : ℝ)) *
            Real.exp (-((1992 / 1000) * χ₀) * (K : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      refine (hTb (Nat.le_add_right l K) _).trans ?_
      refine (mul_le_mul_of_nonneg_left hΔK (by dsimp [binCT]; positivity)).trans (le_of_eq ?_)
      dsimp [C_t]; linear_combination (binCT K_B K_f * M_0) * hex
    have hzero := (tendsto_exp_neg_mul_nat (c := (1992 / 1000) * χ₀) (by linarith)).const_mul C_t
    rw [mul_zero] at hzero
    exact squeeze_zero (fun _ => norm_nonneg _) hbd hzero
  have hboot : ∀ r : ℕ, ∀ l ≥ i,
      ‖ΔZ3 l‖ ≤ (2 * F_0 + (1 / 2 : ℝ) ^ r * M_0) *
        Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ)) := by
    intro r
    induction r with
    | zero =>
      intro l hl
      have hex : Real.exp (-(2993 / 1000) * χ₀ * (l : ℝ)) ≤
          Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ)) :=
        Real.exp_le_exp.mpr (by have := mul_nonneg hχ₀.le (Nat.cast_nonneg l); linarith)
      refine ((hΔZ3_apriori l hl).trans (mul_le_mul_of_nonneg_left hex hM0_nn)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      simp only [pow_zero, one_mul]; linarith
    | succ r ihr =>
      intro l hl
      set A_r := 2 * F_0 + (1 / 2 : ℝ) ^ r * M_0
      have hAr_nn : 0 ≤ A_r := by dsimp [A_r]; positivity
      have hK_le : ∀ K : ℕ, ‖ΔZ3 l‖ ≤
          ‖matAppC (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (l + K)))
            (ΔZ3 (l + K))‖ +
          (F_0 + (1 / 2 : ℝ) * A_r) * Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ)) := by
        intro K
        rw [htel l K]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sum_le _ _).trans ?_
        have hterm_j : ∀ j ∈ Finset.range K,
            ‖matAppC (sineDerivProd K_s z₀ l * sl2Inv (sineDerivProd K_s z₀ (l + j)))
              (ΔS (l + j))‖ ≤
            (binCT K_B K_f * binCDZ3Inhom K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet * ‖w‖ ^ 3 *
              Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ))) *
              (Real.exp (-(939 / 1000) * χ₀)) ^ j +
            (binCT K_B K_f * binCDZ3Hom K_f A_hi d_max C_q *
              Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) * A_r *
              Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ))) *
              (Real.exp (-(1136 / 1000) * χ₀)) ^ j := by
          intro j _
          have hlj : i ≤ l + j := le_trans hl (Nat.le_add_right l j)
          have hsrc := hΔS_bd (l + j) hlj
          have hih1 : ‖ΔZ3 (l + j + 1)‖ ≤
              A_r * Real.exp (-(1938 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) := by
            refine (ihr (l + j + 1) (le_trans hlj (Nat.le_succ _))).trans ?_
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by push_cast; linarith)) hAr_nn
          have hex1 : Real.exp ((1001 / 1000) * χ₀ * (((l + j : ℕ) : ℝ) - (l : ℝ)) +
                (2 / 1000) * χ₀ * (l : ℝ)) *
              Real.exp (-(1940 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) =
              Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ)) *
                (Real.exp (-(939 / 1000) * χ₀)) ^ j := by
            rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
            congr 1; push_cast; ring
          have hex2 : Real.exp ((1001 / 1000) * χ₀ * (((l + j : ℕ) : ℝ) - (l : ℝ)) +
                (2 / 1000) * χ₀ * (l : ℝ)) *
              (Real.exp (-(199 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) *
                Real.exp (-(1938 / 1000) * χ₀ * ((l + j : ℕ) : ℝ))) =
              Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) *
                Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ)) *
                (Real.exp (-(1136 / 1000) * χ₀)) ^ j := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul,
              ← Real.exp_add, ← Real.exp_add]
            congr 1; push_cast; ring
          have hsrc2 : ‖ΔS (l + j)‖ ≤
              binCDZ3Inhom K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet * ‖w‖ ^ 3 *
                Real.exp (-(1940 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) +
              binCDZ3Hom K_f A_hi d_max C_q *
                Real.exp (-(199 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) *
                (A_r * Real.exp (-(1938 / 1000) * χ₀ * ((l + j : ℕ) : ℝ))) :=
            hsrc.trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hih1 (by positivity)))
          refine (hTb (Nat.le_add_right l j) _).trans ?_
          refine (mul_le_mul_of_nonneg_left hsrc2 (by dsimp [binCT]; positivity)).trans (le_of_eq ?_)
          linear_combination
            (binCT K_B K_f * binCDZ3Inhom K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet * ‖w‖ ^ 3) * hex1 +
            (binCT K_B K_f * binCDZ3Hom K_f A_hi d_max C_q * A_r) * hex2
        refine (Finset.sum_le_sum hterm_j).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hg1 : ∑ j ∈ Finset.range K, (Real.exp (-(939 / 1000) * χ₀)) ^ j ≤
            (1 - Real.exp (-(939 / 1000) * χ₀))⁻¹ := by
          rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat939]
          exact Summable.sum_le_tsum (Finset.range K)
            (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)
            (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat939)
        have hg2 : ∑ j ∈ Finset.range K, (Real.exp (-(1136 / 1000) * χ₀)) ^ j ≤
            (1 - Real.exp (-(1136 / 1000) * χ₀))⁻¹ := by
          rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat1136]
          exact Summable.sum_le_tsum (Finset.range K)
            (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)
            (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat1136)
        have hs1 : (binCT K_B K_f * binCDZ3Inhom K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet * ‖w‖ ^ 3 *
              Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ))) *
              ∑ j ∈ Finset.range K, (Real.exp (-(939 / 1000) * χ₀)) ^ j ≤
            F_0 * Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ)) := by
          refine (mul_le_mul_of_nonneg_left hg1 (by dsimp [binCT]; positivity)).trans (le_of_eq ?_)
          dsimp [F_0, binCDZ3]; ring
        have hs2 : (binCT K_B K_f * binCDZ3Hom K_f A_hi d_max C_q *
              Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) * A_r *
              Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ))) *
              ∑ j ∈ Finset.range K, (Real.exp (-(1136 / 1000) * χ₀)) ^ j ≤
            ((1 / 2 : ℝ) * A_r) * Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ)) := by
          refine (mul_le_mul_of_nonneg_left hg2 (by dsimp [binCT]; positivity)).trans ?_
          have hrearr : (binCT K_B K_f * binCDZ3Hom K_f A_hi d_max C_q *
                Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) * A_r *
                Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ))) *
              (1 - Real.exp (-(1136 / 1000) * χ₀))⁻¹ =
              (binCT K_B K_f * binCDZ3Hom K_f A_hi d_max C_q *
                (1 - Real.exp (-(1136 / 1000) * χ₀))⁻¹ *
                Real.exp (-(197 / 1000) * χ₀ * (l : ℝ))) *
                (A_r * Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ))) := by ring
          rw [hrearr]
          refine (mul_le_mul_of_nonneg_right (hhom_half l hl) (by positivity)).trans (le_of_eq (by ring))
        linarith
      have hlim := (hterm_zero l hl).add
        (tendsto_const_nhds (x := (F_0 + (1 / 2 : ℝ) * A_r) *
          Real.exp (-(1938 / 1000) * χ₀ * (l : ℝ))))
      have hle := ge_of_tendsto' hlim hK_le
      rw [zero_add] at hle
      exact hle.trans (le_of_eq (by dsimp [A_r]; rw [pow_succ]; ring))
  have ht : Tendsto (fun r : ℕ =>
      (2 * F_0 + (1 / 2 : ℝ) ^ r * M_0) * Real.exp (-(1938 / 1000) * χ₀ * (i : ℝ)))
      atTop (𝓝 ((2 * F_0 + 0) * Real.exp (-(1938 / 1000) * χ₀ * (i : ℝ)))) := by
    have hp0 : Tendsto (fun r : ℕ => (1 / 2 : ℝ) ^ r * M_0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const M_0
    exact (tendsto_const_nhds.add hp0).mul_const _
  have hle := ge_of_tendsto' ht (fun r => hboot r i le_rfl)
  rw [add_zero] at hle
  exact hle.trans (le_of_eq (by dsimp [F_0]; ring))

/-- Two-curve `ΔZ3` contraction bootstrap (`r → ∞`) and displacement difference bound
`‖Z_c' i w - Z_c i w‖ ≤ binCDZ * Δ_jet * exp (0.830 * χ₀ * i)` on `ball 0 (3 * R_i)`
for `i ≥ binCutoffZ` (zero `E' - E` and zero `log(1/d_jet)` cutoff!). -/
lemma two_curve_Z_diff_bound {c_seq : ℤ → ℝ} {d_max A_hi K_B K_f χ₀ R C_q C_w2 Δ_jet : ℝ}
    {i_cut i : ℕ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (_hR : 0 < R) (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2)
    (hi_cut : i_cut ≤ binCutoff K_B K_f A_hi d_max χ₀ R)
    (hi : binCutoffZ K_B K_f A_hi d_max χ₀ R C_q ≤ i)
    (hc_bd : ∀ j : ℕ, |c_seq j| ≤ d_max)
    {A A' : ℝ} (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (hA'_pos : 0 < A') (hA'_hi : A' ≤ A_hi)
    {z₀ z₀' E Y E' Y' : ℝ × ℝ} {d₀ d₀' : ℝ}
    (hd₀_ne : d₀ ≠ 0) (hd₀_hi : |d₀| ≤ K_B) (hbr : d₀ * det2 E Y = 1)
    (hd₀'_ne : d₀' ≠ 0) (hd₀'_hi : |d₀'| ≤ K_B) (hbr' : d₀' * det2 E' Y' = 1)
    (hE : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hE' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A' * c_seq m) z₀' l) E') ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A' * c_seq m) z₀' l) Y') ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    {w2 w2' : ℕ → ℝ × ℝ} {Z_c Z_c' : ℕ → ℂ → ℂ × ℂ}
    (hZ_step : ∀ l : ℕ, ∀ w : ℂ,
      toC2 (sineOrbit (fun m => A * c_seq m) z₀ (l + 1)) + Z_c (l + 1) w =
        sineStepC (fun m => A * c_seq m) (l : ℤ)
          (toC2 (sineOrbit (fun m => A * c_seq m) z₀ l) + Z_c l w))
    (hZ'_step : ∀ l : ℕ, ∀ w : ℂ,
      toC2 (sineOrbit (fun m => A' * c_seq m) z₀' (l + 1)) + Z_c' (l + 1) w =
        sineStepC (fun m => A' * c_seq m) (l : ℤ)
          (toC2 (sineOrbit (fun m => A' * c_seq m) z₀' l) + Z_c' l w))
    (hw2_step : ∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
          (sineOrbit (fun m => A * c_seq m) z₀ l)) (w2 l) +
        (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀ l).1 *
          ((matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y).1) ^ 2, 0))
    (hw2'_step : ∀ l : ℕ, w2' (l + 1) =
      matApp (sineDerivMat (fun m => A' * c_seq m) (l : ℤ)
          (sineOrbit (fun m => A' * c_seq m) z₀' l)) (w2' l) +
        (-(1 / 2 : ℝ) * (A' * c_seq l) * Real.sin (sineOrbit (fun m => A' * c_seq m) z₀' l).1 *
          ((matApp (sineDerivProd (fun m => A' * c_seq m) z₀' l) Y').1) ^ 2, 0))
    (hw2_late : ∀ l ≥ i_cut, norm2 (w2 l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2'_late : ∀ l ≥ i_cut, norm2 (w2' l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2_all : ∀ l : ℕ, norm2 (w2 l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2'_all : ∀ l : ℕ, norm2 (w2' l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hZ_bd : ∀ m ≥ i, ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ))),
      ‖Z_c m w‖ ≤ 1 ∧
      ‖Z_c m w‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) ∧
      ‖Z_c m w - w • toC2 (matApp (sineDerivProd (fun n => A * c_seq n) z₀ m) Y)‖ ≤
        C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)))
    (hZ'_bd : ∀ m ≥ i, ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ))),
      ‖Z_c' m w‖ ≤ 1 ∧
      ‖Z_c' m w‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) ∧
      ‖Z_c' m w - w • toC2 (matApp (sineDerivProd (fun n => A' * c_seq n) z₀' m) Y')‖ ≤
        C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)))
    (hΔ_jet : |A' - A| + norm2 (z₀' - z₀) + norm2 (Y' - Y) + norm2 (w2' 0 - w2 0) ≤ Δ_jet)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) (3 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ)))) :
    ‖Z_c' i w - Z_c i w‖ ≤
      binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet *
        Real.exp ((830 / 1000) * χ₀ * (i : ℝ)) := by
  let K_s : ℤ → ℝ := fun m => A * c_seq m
  let K_s' : ℤ → ℝ := fun m => A' * c_seq m
  have hi_ge_cut : i_cut ≤ i := le_trans hi_cut (le_trans (le_max_left _ _) hi)
  have hK_bd : ∀ l : ℕ, |K_s (l : ℤ)| ≤ A_hi * d_max := fun l => by
    dsimp [K_s]; rw [abs_mul, abs_of_pos hA_pos]
    exact mul_le_mul hA_hi (hc_bd l) (abs_nonneg _) (by linarith)
  have hK'_bd : ∀ l : ℕ, |K_s' (l : ℤ)| ≤ A_hi * d_max := fun l => by
    dsimp [K_s']; rw [abs_mul, abs_of_pos hA'_pos]
    exact mul_le_mul hA'_hi (hc_bd l) (abs_nonneg _) (by linarith)
  obtain ⟨_, hTb_raw⟩ := norm_transfer_bin_le hχ₀ hKf hd₀_ne hbr hE hY
  obtain ⟨_, hTb'_raw⟩ := norm_transfer_bin_le hχ₀ hKf hd₀'_ne hbr' hE' hY'
  have hTb : ∀ {a b : ℕ}, a ≤ b → ∀ v : ℂ × ℂ,
      ‖matAppC (sineDerivProd K_s z₀ a * sl2Inv (sineDerivProd K_s z₀ b)) v‖ ≤
        binCT K_B K_f * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) +
          (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖ := fun hab v =>
    (hTb_raw hab v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [binCT]; nlinarith [sq_nonneg K_f])
        (Real.exp_nonneg _)) (norm_nonneg v))
  have hTb' : ∀ {a b : ℕ}, a ≤ b → ∀ v : ℂ × ℂ,
      ‖matAppC (sineDerivProd K_s' z₀' a * sl2Inv (sineDerivProd K_s' z₀' b)) v‖ ≤
        binCT K_B K_f * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) +
          (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖ := fun hab v =>
    (hTb'_raw hab v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [binCT]; nlinarith [sq_nonneg K_f])
        (Real.exp_nonneg _)) (norm_nonneg v))
  have hZ3_single := fun l hl =>
    single_curve_Z3_bound_bin hχ₀ hKB hKf hAhi hd1 hCq hi_ge_cut hK_bd hY hTb
      hZ_step hw2_step hw2_late hZ_bd l hl w hw
  have hZ3'_single := fun l hl =>
    single_curve_Z3_bound_bin hχ₀ hKB hKf hAhi hd1 hCq hi_ge_cut hK'_bd hY' hTb'
      hZ'_step hw2'_step hw2'_late hZ'_bd l hl w hw
  have hjet := fun m => two_curve_jet_diff_bound hχ₀ hKB hKf hAhi hd1 hCw2 hc_bd
    hA_pos hA_hi hA'_pos.le hA'_hi hd₀_ne hd₀_hi hbr hE hY hY'
    hw2_step hw2'_step hw2_all hw2'_all hΔ_jet m
  let Y_s : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀ m) Y
  let Y_s' : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s' z₀' m) Y'
  let Z3 : ℕ → ℂ × ℂ := fun m => Z_c m w - w • toC2 (Y_s m) - w ^ 2 • toC2 (w2 m)
  let Z3' : ℕ → ℂ × ℂ := fun m => Z_c' m w - w • toC2 (Y_s' m) - w ^ 2 • toC2 (w2' m)
  let ΔZ3 : ℕ → ℂ × ℂ := fun m => Z3' m - Z3 m
  let M_s : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m =>
    sineDerivMat K_s (m : ℤ) (sineOrbit K_s z₀ m)
  let M_s' : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m =>
    sineDerivMat K_s' (m : ℤ) (sineOrbit K_s' z₀' m)
  let ΔS : ℕ → ℂ × ℂ := fun m =>
    (matAppC (sl2Inv (M_s' m)) (Z3' (m + 1)) - matAppC (sl2Inv (M_s m)) (Z3' (m + 1))) +
      (z3SourceVec (K_s' (m : ℤ)) (sineOrbit K_s' z₀' m).1 w (Y_s' (m + 1)) (Z_c' (m + 1) w) -
        z3SourceVec (K_s (m : ℤ)) (sineOrbit K_s z₀ m).1 w (Y_s (m + 1)) (Z_c (m + 1) w))
  have hΔZ3_step : ∀ m : ℕ, ΔZ3 m = matAppC (sl2Inv (M_s m)) (ΔZ3 (m + 1)) + ΔS m := fun m => by
    have hs1 : Z3 m = matAppC (sl2Inv (M_s m)) (Z3 (m + 1)) +
        z3SourceVec (K_s (m : ℤ)) (sineOrbit K_s z₀ m).1 w (Y_s (m + 1)) (Z_c (m + 1) w) :=
      Z3_backward_step_eq K_s z₀ m w (hZ_step m w)
        (by dsimp [Y_s, sineDerivProd]; rw [matApp_mul]) (hw2_step m)
    have hs2 : Z3' m = matAppC (sl2Inv (M_s' m)) (Z3' (m + 1)) +
        z3SourceVec (K_s' (m : ℤ)) (sineOrbit K_s' z₀' m).1 w (Y_s' (m + 1)) (Z_c' (m + 1) w) :=
      Z3_backward_step_eq K_s' z₀' m w (hZ'_step m w)
        (by dsimp [Y_s', sineDerivProd]; rw [matApp_mul]) (hw2'_step m)
    have hlin : matAppC (sl2Inv (M_s m)) (ΔZ3 (m + 1)) =
        matAppC (sl2Inv (M_s m)) (Z3' (m + 1)) - matAppC (sl2Inv (M_s m)) (Z3 (m + 1)) := by
      dsimp [ΔZ3]; ext <;> simp [matAppC] <;> ring
    dsimp [ΔZ3, ΔS]
    rw [hs1, hs2, hlin]; abel
  have hw_m : ∀ m ≥ i, ‖w‖ ≤ 3 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) ∧
      w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ))) := fun m hm => by
    have hw_lt : ‖w‖ < 3 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ)) := by simpa using hw
    have hex : Real.exp ((800 / 1000) * χ₀ * (i : ℝ)) ≤
        Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by have : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; nlinarith)
    have hpos : 0 < Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) := Real.exp_pos _
    exact ⟨by linarith, by rw [mem_ball, dist_zero_right]; linarith⟩
  have hΔ_nn : 0 ≤ Δ_jet :=
    le_trans (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hΔ_jet
  have hΔS_bd : ∀ m ≥ i,
      ‖ΔS m‖ ≤ binCDZ3Inhom K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet * ‖w‖ ^ 3 *
          Real.exp (-(1940 / 1000) * χ₀ * (m : ℝ)) +
        binCDZ3Hom K_f A_hi d_max C_q * Real.exp (-(199 / 1000) * χ₀ * (m : ℝ)) *
          ‖ΔZ3 (m + 1)‖ := by
    intro m hm
    have hm1 : i ≤ m + 1 := le_trans hm (Nat.le_succ m)
    obtain ⟨hb_one, hb_lin, hb_q⟩ := hZ_bd (m + 1) hm1 w (hw_m (m + 1) hm1).2
    obtain ⟨hb'_one, hb'_lin, hb'_q⟩ := hZ'_bd (m + 1) hm1 w (hw_m (m + 1) hm1).2
    have hex999 : Real.exp (-(999 / 1000) * χ₀ * ((m + 1 : ℕ) : ℝ)) ≤
        Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    have hex1996 : Real.exp (-(1996 / 1000) * χ₀ * ((m + 1 : ℕ) : ℝ)) ≤
        Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    have hex2993 : Real.exp (-(2993 / 1000) * χ₀ * ((m + 1 : ℕ) : ℝ)) ≤
        Real.exp (-(2993 / 1000) * χ₀ * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    have hex941 : Real.exp (-(941 / 1000) * χ₀ * ((m + 1 : ℕ) : ℝ)) ≤
        Real.exp (-(941 / 1000) * χ₀ * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    have hC3_nn := binC3_nonneg hχ₀ hKB hKf hAhi hd1 hCq
    have hCDw2_nn := (binCDw2_pos hχ₀ hKB hKf hAhi hd1 hCw2).le
    have hc_snd : ∀ v : ℝ × ℝ, |v.2| ≤ norm2 v := fun v => by
      rw [norm2, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg v.1])
    exact norm_Z3_diff_source_le hχ₀ hKB hKf hAhi hd1 hCq hCw2 hΔ_nn (hc_bd m) hA_pos hA_hi
      (by
        have := Real.sqrt_nonneg (normSq2 (z₀' - z₀))
        have := Real.sqrt_nonneg (normSq2 (Y' - Y))
        have := Real.sqrt_nonneg (normSq2 (w2' 0 - w2 0))
        dsimp [norm2] at hΔ_jet; linarith)
      m w (hw_m m hm).1 (hjet m).1
      ((le_max_right _ _).trans hb_one) ((le_max_right _ _).trans hb'_one)
      (((le_max_right _ _).trans hb_lin).trans (mul_le_mul_of_nonneg_left hex999 (by positivity)))
      (((le_max_right _ _).trans hb'_lin).trans (mul_le_mul_of_nonneg_left hex999 (by positivity)))
      (by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖w‖ * |(Y_s (m + 1)).2|
            ≤ ‖w‖ * (K_f * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left
                ((hc_snd _).trans ((hY (m + 1)).trans (mul_le_mul_of_nonneg_left hex999 (by positivity))))
                (norm_nonneg w)
          _ = _ := by ring)
      (by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖w‖ * |(Y_s' (m + 1)).2|
            ≤ ‖w‖ * (K_f * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left
                ((hc_snd _).trans ((hY' (m + 1)).trans (mul_le_mul_of_nonneg_left hex999 (by positivity))))
                (norm_nonneg w)
          _ = _ := by ring)
      (by
        have heq : (Z_c (m + 1) w - w • toC2 (Y_s (m + 1))).2 =
            (Z_c (m + 1) w).2 - w * ((Y_s (m + 1)).2 : ℂ) := by simp [toC2]
        rw [← heq]
        exact ((le_max_right _ _).trans hb_q).trans
          (mul_le_mul_of_nonneg_left hex1996 (by positivity)))
      (by
        have heq : (Z_c' (m + 1) w - w • toC2 (Y_s' (m + 1))).2 =
            (Z_c' (m + 1) w).2 - w * ((Y_s' (m + 1)).2 : ℂ) := by simp [toC2]
        rw [← heq]
        exact ((le_max_right _ _).trans hb'_q).trans
          (mul_le_mul_of_nonneg_left hex1996 (by positivity)))
      ((hZ3'_single (m + 1) hm1).trans (mul_le_mul_of_nonneg_left hex2993 (by positivity)))
      (by
        have heq : w * ((Y_s' (m + 1)).2 : ℂ) - w * ((Y_s (m + 1)).2 : ℂ) =
            w * (((Y_s' (m + 1) - Y_s (m + 1)).2 : ℝ) : ℂ) := by
          simp only [Prod.snd_sub, Complex.ofReal_sub]; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hex30 : Real.exp ((30 / 1000) * χ₀ * ((m + 1 : ℕ) : ℝ)) =
            Real.exp ((30 / 1000) * χ₀) * Real.exp ((30 / 1000) * χ₀ * (m : ℝ)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc ‖w‖ * |(Y_s' (m + 1) - Y_s (m + 1)).2|
            ≤ ‖w‖ * (binCDY K_B K_f A_hi d_max χ₀ * Δ_jet *
                Real.exp ((30 / 1000) * χ₀ * ((m + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left ((hc_snd _).trans (hjet (m + 1)).2.1) (norm_nonneg w)
          _ = _ := by rw [hex30]; ring)
      (by
        have heq : w ^ 2 * ((w2' (m + 1)).2 : ℂ) - w ^ 2 * ((w2 (m + 1)).2 : ℂ) =
            w ^ 2 * (((w2' (m + 1) - w2 (m + 1)).2 : ℝ) : ℂ) := by
          simp only [Prod.snd_sub, Complex.ofReal_sub]; ring
        rw [heq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        calc ‖w‖ ^ 2 * |(w2' (m + 1) - w2 (m + 1)).2|
            ≤ ‖w‖ ^ 2 * (binCDw2 K_B K_f A_hi d_max χ₀ C_w2 * Δ_jet *
                Real.exp (-(941 / 1000) * χ₀ * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left
                ((hc_snd _).trans ((hjet (m + 1)).2.2.trans
                  (mul_le_mul_of_nonneg_left hex941 (by positivity))))
                (by positivity)
          _ = _ := by ring)
  have hhom_half : ∀ l ≥ i,
      binCT K_B K_f * binCDZ3Hom K_f A_hi d_max C_q *
        (1 - Real.exp (-(1136 / 1000) * χ₀))⁻¹ *
        Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) ≤ 1 / 2 := by
    intro l hl
    set B_hom := 2 * binCT K_B K_f * binCDZ3Hom K_f A_hi d_max C_q *
      (1 - Real.exp (-(1136 / 1000) * χ₀))⁻¹
    have hi_hom : ⌈Real.log (max 1 B_hom) / ((197 / 1000) * χ₀)⌉₊ + 1 ≤ l :=
      le_trans (le_max_right _ _) (le_trans hi hl)
    have hlog1 : Real.log (max 1 B_hom) / ((197 / 1000) * χ₀) ≤ (l : ℝ) := by
      calc Real.log (max 1 B_hom) / ((197 / 1000) * χ₀)
          ≤ (⌈Real.log (max 1 B_hom) / ((197 / 1000) * χ₀)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((⌈Real.log (max 1 B_hom) / ((197 / 1000) * χ₀)⌉₊ + 1 : ℕ) : ℝ) := by
            push_cast; linarith
        _ ≤ (l : ℝ) := Nat.cast_le.mpr hi_hom
    have hlog2 : Real.log (max 1 B_hom) ≤ (197 / 1000) * χ₀ * (l : ℝ) := by
      rw [div_le_iff₀ (by linarith)] at hlog1; linarith
    have hex_ge : B_hom ≤ Real.exp ((197 / 1000) * χ₀ * (l : ℝ)) :=
      (le_max_right 1 B_hom).trans
        (by rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 B_hom))]
            exact Real.exp_le_exp.mpr hlog2)
    have hmul := mul_le_mul_of_nonneg_right hex_ge
      (Real.exp_nonneg (-(197 / 1000) * χ₀ * (l : ℝ)))
    rw [← Real.exp_add, show (197 / 1000) * χ₀ * (l : ℝ) + -(197 / 1000) * χ₀ * (l : ℝ) = 0 by ring,
      Real.exp_zero] at hmul
    dsimp [B_hom] at hmul; linarith
  have hΔZ3_apriori : ∀ l ≥ i,
      ‖ΔZ3 l‖ ≤ 2 * binC3 K_B K_f A_hi d_max χ₀ C_q * ‖w‖ ^ 3 *
        Real.exp (-(2993 / 1000) * χ₀ * (l : ℝ)) := fun l hl => by
    have h1 := hZ3_single l hl; have h2 := hZ3'_single l hl
    refine (norm_sub_le _ _).trans ?_; linarith
  have hΔZ3_i := two_curve_Z3_bootstrap_bound hχ₀ hKB hKf hAhi hd1 hCq hCw2 hΔ_nn
    hTb hhom_half hΔZ3_step hΔZ3_apriori hΔS_bd
  have hCDY_nn := (binCDY_pos hχ₀ hKB hKf hAhi hd1).le
  have hCDw2_nn := (binCDw2_pos hχ₀ hKB hKf hAhi hd1 hCw2).le
  have hCDZ3_nn := binCDZ3_nonneg hχ₀ hKB hKf hAhi hd1 hCq hCw2
  have hdecomp : Z_c' i w - Z_c i w =
      w • toC2 (Y_s' i - Y_s i) + w ^ 2 • toC2 (w2' i - w2 i) + ΔZ3 i := by
    dsimp [ΔZ3, Z3', Z3]; ext <;> simp [toC2] <;> ring
  rw [hdecomp]
  set R_i := Real.exp ((800 / 1000) * χ₀ * (i : ℝ))
  have hw_le : ‖w‖ ≤ 3 * R_i := (hw_m i le_rfl).1
  have hχi : 0 ≤ χ₀ * (i : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg i)
  have h1 : ‖w • toC2 (Y_s' i - Y_s i)‖ ≤
      (3 * binCDY K_B K_f A_hi d_max χ₀) * Δ_jet * Real.exp ((830 / 1000) * χ₀ * (i : ℝ)) := by
    rw [norm_smul]
    calc ‖w‖ * ‖toC2 (Y_s' i - Y_s i)‖
        ≤ (3 * R_i) * (binCDY K_B K_f A_hi d_max χ₀ * Δ_jet *
            Real.exp ((30 / 1000) * χ₀ * (i : ℝ))) :=
          mul_le_mul hw_le ((norm_toC2_le_eucNorm2 _).trans (hjet i).2.1)
            (norm_nonneg _) (by positivity)
      _ = (3 * binCDY K_B K_f A_hi d_max χ₀ * Δ_jet) *
            (R_i * Real.exp ((30 / 1000) * χ₀ * (i : ℝ))) := by ring
      _ = _ := by dsimp [R_i]; rw [← Real.exp_add]; congr 1; ring
  have h2 : ‖w ^ 2 • toC2 (w2' i - w2 i)‖ ≤
      (9 * binCDw2 K_B K_f A_hi d_max χ₀ C_w2) * Δ_jet *
        Real.exp ((830 / 1000) * χ₀ * (i : ℝ)) := by
    rw [norm_smul, norm_pow]
    have hw2_le : ‖w‖ ^ 2 ≤ 9 * Real.exp ((1600 / 1000) * χ₀ * (i : ℝ)) := by
      calc ‖w‖ ^ 2 ≤ (3 * R_i) ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) hw_le
        _ = 9 * (R_i * R_i) := by ring
        _ = _ := by dsimp [R_i]; rw [← Real.exp_add]; congr 2; ring
    have hex : Real.exp ((1600 / 1000) * χ₀ * (i : ℝ)) *
        Real.exp (-(941 / 1000) * χ₀ * (i : ℝ)) ≤
        Real.exp ((830 / 1000) * χ₀ * (i : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc ‖w‖ ^ 2 * ‖toC2 (w2' i - w2 i)‖
        ≤ (9 * Real.exp ((1600 / 1000) * χ₀ * (i : ℝ))) *
            (binCDw2 K_B K_f A_hi d_max χ₀ C_w2 * Δ_jet *
              Real.exp (-(941 / 1000) * χ₀ * (i : ℝ))) :=
          mul_le_mul hw2_le ((norm_toC2_le_eucNorm2 _).trans (hjet i).2.2)
            (norm_nonneg _) (by positivity)
      _ = (9 * binCDw2 K_B K_f A_hi d_max χ₀ C_w2 * Δ_jet) *
            (Real.exp ((1600 / 1000) * χ₀ * (i : ℝ)) *
              Real.exp (-(941 / 1000) * χ₀ * (i : ℝ))) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hex
            (by positivity : 0 ≤ 9 * binCDw2 K_B K_f A_hi d_max χ₀ C_w2 * Δ_jet)
          linarith
  have h3 : ‖ΔZ3 i‖ ≤ (27 * binCDZ3 K_B K_f A_hi d_max χ₀ C_q C_w2) * Δ_jet *
      Real.exp ((830 / 1000) * χ₀ * (i : ℝ)) := by
    have hw3_le : ‖w‖ ^ 3 ≤ 27 * Real.exp ((2400 / 1000) * χ₀ * (i : ℝ)) := by
      calc ‖w‖ ^ 3 ≤ (3 * R_i) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hw_le 3
        _ = 27 * R_i ^ 3 := by ring
        _ = _ := by dsimp [R_i]; rw [← Real.exp_natCast_mul]; congr 2; push_cast; ring
    have hex : Real.exp ((2400 / 1000) * χ₀ * (i : ℝ)) *
        Real.exp (-(1938 / 1000) * χ₀ * (i : ℝ)) ≤
        Real.exp ((830 / 1000) * χ₀ * (i : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc ‖ΔZ3 i‖ ≤ binCDZ3 K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet * ‖w‖ ^ 3 *
            Real.exp (-(1938 / 1000) * χ₀ * (i : ℝ)) := hΔZ3_i
      _ ≤ binCDZ3 K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet *
            (27 * Real.exp ((2400 / 1000) * χ₀ * (i : ℝ))) *
            Real.exp (-(1938 / 1000) * χ₀ * (i : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw3_le (by positivity)) (Real.exp_nonneg _)
      _ = (27 * binCDZ3 K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet) *
            (Real.exp ((2400 / 1000) * χ₀ * (i : ℝ)) *
              Real.exp (-(1938 / 1000) * χ₀ * (i : ℝ))) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hex
            (by positivity : 0 ≤ 27 * binCDZ3 K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet)
          linarith
  have htri1 := norm_add_le (w • toC2 (Y_s' i - Y_s i) + w ^ 2 • toC2 (w2' i - w2 i)) (ΔZ3 i)
  have htri2 := norm_add_le (w • toC2 (Y_s' i - Y_s i)) (w ^ 2 • toC2 (w2' i - w2 i))
  dsimp [binCDZ]
  linarith

lemma binCDZ_nonneg {K_B K_f A_hi d_max χ₀ C_q C_w2 : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2) :
    0 ≤ binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 := by
  have := binCDY_pos hχ₀ hKB hKf hAhi hd1
  have := binCDw2_pos hχ₀ hKB hKf hAhi hd1 hCw2
  have := binCDZ3_nonneg hχ₀ hKB hKf hAhi hd1 hCq hCw2
  dsimp [binCDZ]; positivity

attribute [irreducible] binCDZ3 binCDZ

end SmallParameterStandardMap.Rigidity.R23
