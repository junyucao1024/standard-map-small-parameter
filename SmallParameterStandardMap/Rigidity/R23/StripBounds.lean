module

public import SmallParameterStandardMap.Rigidity.R23.JetCharts

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix

namespace SmallParameterStandardMap.Rigidity.R23

open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 5c. Horizontal strip Lipschitz pullback & uniform single-curve bin bounds -/

lemma norm_complex_cos_le_exp_strip {z : ℂ} {M : ℝ} (hz : |z.im| ≤ M) :
    ‖Complex.cos z‖ ≤ Real.exp M := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp M := by
    rw [Complex.norm_exp]
    have hre : (z * Complex.I).re = -z.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans hz)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp M := by
    rw [Complex.norm_exp]
    have hre : (-z * Complex.I).re = z.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hz)
  calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
      = ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 := by simp
    _ ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ (Real.exp M + Real.exp M) / 2 :=
        div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)
    _ = Real.exp M := by ring

lemma norm_complex_sin_le_exp_strip {z : ℂ} {M : ℝ} (hz : |z.im| ≤ M) :
    ‖Complex.sin z‖ ≤ Real.exp M := by
  have hcos : Complex.sin z = Complex.cos (z - (Real.pi / 2 : ℝ)) := by
    rw [Complex.cos_sub]
    have hc : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    have hs : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    rw [hc, hs]; ring
  rw [hcos]
  apply norm_complex_cos_le_exp_strip
  simpa using hz

lemma convex_im_strip (M : ℝ) : Convex ℝ {z : ℂ | |z.im| ≤ M} := by
  have hEq : {z : ℂ | |z.im| ≤ M} = Complex.imCLM ⁻¹' Icc (-M) M := by
    ext z; simp [abs_le]
  rw [hEq]
  exact (convex_Icc (-M) M).linear_preimage Complex.imCLM.toLinearMap

lemma norm_complex_sin_sub_le_strip {a b : ℂ} {M : ℝ}
    (ha : |a.im| ≤ M) (hb : |b.im| ≤ M) :
    ‖Complex.sin a - Complex.sin b‖ ≤ Real.exp M * ‖a - b‖ := by
  refine (convex_im_strip M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := Complex.cos)
    (fun z _ => (Complex.hasDerivAt_sin z).hasDerivWithinAt)
    (fun z hz => norm_complex_cos_le_exp_strip hz) hb ha

lemma norm_complex_cos_sub_le_strip {a b : ℂ} {M : ℝ}
    (ha : |a.im| ≤ M) (hb : |b.im| ≤ M) :
    ‖Complex.cos a - Complex.cos b‖ ≤ Real.exp M * ‖a - b‖ := by
  refine (convex_im_strip M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun z => -Complex.sin z)
    (fun z _ => (Complex.hasDerivAt_cos z).hasDerivWithinAt)
    (fun z hz => by rw [norm_neg]; exact norm_complex_sin_le_exp_strip hz) hb ha

/-- Explicit recursive imaginary-part strip bound after `s` backward steps of `sineStepInvC`
starting from `|u.1.im| ≤ 1 ∧ |u.2.im| ≤ 1`, when `|K_j| ≤ K_max`. -/
noncomputable def pullbackImBound (K_max : ℝ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => 3 * pullbackImBound K_max s + K_max * Real.exp (pullbackImBound K_max s)

lemma pullbackImBound_ge_one {K_max : ℝ} (hK : 0 ≤ K_max) (s : ℕ) :
    1 ≤ pullbackImBound K_max s := by
  induction s with
  | zero => simp [pullbackImBound]
  | succ s ih =>
    simp only [pullbackImBound]
    have : 0 ≤ K_max * Real.exp (pullbackImBound K_max s) := by positivity
    linarith

/-- Explicit recursive Lipschitz constant in `(K_diff, u)` for `s`-step `pullbackInvC`. -/
noncomputable def pullbackLipConst (K_max : ℝ) : ℕ → ℝ
  | 0 => 1
  | s + 1 =>
    let M_s := pullbackImBound K_max s
    pullbackLipConst K_max s * (4 + K_max * Real.exp M_s + Real.exp M_s)

lemma pullbackLipConst_ge_one {K_max : ℝ} (hK : 0 ≤ K_max) (s : ℕ) :
    1 ≤ pullbackLipConst K_max s := by
  induction s with
  | zero => simp [pullbackLipConst]
  | succ s ih =>
    simp only [pullbackLipConst]
    have h1 : 1 ≤ 4 + K_max * Real.exp (pullbackImBound K_max s) +
        Real.exp (pullbackImBound K_max s) := by
      have : 0 ≤ K_max * Real.exp (pullbackImBound K_max s) := by positivity
      have : 0 ≤ Real.exp (pullbackImBound K_max s) := Real.exp_nonneg _
      linarith
    nlinarith

/-- Strip preservation and global Lipschitz bound for `pullbackInvC` under schedule kicks
`|A * d_j| ≤ K_max`, `|A' * d_j| ≤ K_max`, `|d_j| ≤ d_max`. -/
lemma pullbackInvC_strip_lip {c_seq : ℤ → ℝ} {d_max A_hi : ℝ}
    (hd1 : 1 ≤ d_max) (hAhi : 1 ≤ A_hi)
    (hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max)
    {A A' : ℝ} (hA0 : 0 ≤ A) (hA_hi : A ≤ A_hi) (hA'0 : 0 ≤ A') (hA'_hi : A' ≤ A_hi)
    (j s : ℕ) {u u' : ℂ × ℂ}
    (hu_im : |u.1.im| ≤ 1 ∧ |u.2.im| ≤ 1)
    (hu'_im : |u'.1.im| ≤ 1 ∧ |u'.2.im| ≤ 1) :
    let K_max : ℝ := A_hi * d_max
    let K_s : ℤ → ℝ := fun m => A * c_seq m
    let K_s' : ℤ → ℝ := fun m => A' * c_seq m
    let v := pullbackInvC K_s j s u
    let v' := pullbackInvC K_s' j s u'
    (|v.1.im| ≤ pullbackImBound K_max s ∧ |v.2.im| ≤ pullbackImBound K_max s) ∧
    (|v'.1.im| ≤ pullbackImBound K_max s ∧ |v'.2.im| ≤ pullbackImBound K_max s) ∧
    ‖v' - v‖ ≤ pullbackLipConst K_max s * (d_max * |A' - A| + ‖u' - u‖) := by
  set K_max : ℝ := A_hi * d_max
  have hKm_nn : 0 ≤ K_max := by dsimp [K_max]; positivity
  let K_s : ℤ → ℝ := fun m => A * c_seq m
  let K_s' : ℤ → ℝ := fun m => A' * c_seq m
  have hK_bd : ∀ n : ℕ, |K_s n| ≤ K_max := fun n => by
    dsimp [K_s, K_max]; rw [abs_mul, abs_of_nonneg hA0]
    exact mul_le_mul hA_hi (hc_bd n) (abs_nonneg _) (by linarith)
  have hK'_bd : ∀ n : ℕ, |K_s' n| ≤ K_max := fun n => by
    dsimp [K_s', K_max]; rw [abs_mul, abs_of_nonneg hA'0]
    exact mul_le_mul hA'_hi (hc_bd n) (abs_nonneg _) (by linarith)
  have hpull_head : ∀ (K : ℤ → ℝ) (m r : ℕ) (w : ℂ × ℂ),
      pullbackInvC K m (r + 1) w = sineStepInvC K (m : ℤ) (pullbackInvC K (m + 1) r w) := by
    intro K m r
    induction r generalizing m with
    | zero => intro w; simp [pullbackInvC]
    | succ r ihr =>
      intro w
      change pullbackInvC K m (r + 1) (sineStepInvC K ((m + (r + 1) : ℕ) : ℤ) w) =
        sineStepInvC K (m : ℤ) (pullbackInvC K (m + 1) r (sineStepInvC K (((m + 1) + r : ℕ) : ℤ) w))
      have hidx : m + (r + 1) = (m + 1) + r := by omega
      rw [hidx, ihr m]
  induction s generalizing j with
  | zero =>
    simp only [pullbackInvC, pullbackImBound, pullbackLipConst, one_mul]
    refine ⟨hu_im, hu'_im, ?_⟩
    have : 0 ≤ d_max * |A' - A| := by positivity
    linarith
  | succ s ih =>
    obtain ⟨hw_im, hw'_im, hw_diff⟩ := ih (j + 1)
    set w := pullbackInvC K_s (j + 1) s u
    set w' := pullbackInvC K_s' (j + 1) s u'
    set M_s := pullbackImBound K_max s
    have hstep_im : ∀ (K : ℤ → ℝ), (∀ n : ℕ, |K n| ≤ K_max) →
        ∀ z : ℂ × ℂ, |z.1.im| ≤ M_s → |z.2.im| ≤ M_s →
        |(sineStepInvC K (j : ℤ) z).1.im| ≤ pullbackImBound K_max (s + 1) ∧
        |(sineStepInvC K (j : ℤ) z).2.im| ≤ pullbackImBound K_max (s + 1) := by
      intro K hKb z hz1 hz2
      have hsin_im : |(Complex.sin z.2).im| ≤ Real.exp M_s :=
        (Complex.abs_im_le_norm _).trans (norm_complex_sin_le_exp_strip hz2)
      refine ⟨?_, ?_⟩
      · simp only [sineStepInvC, pullbackImBound]
        dsimp [M_s] at hz2 ⊢
        have : 0 ≤ K_max * Real.exp (pullbackImBound K_max s) := by positivity
        have := abs_nonneg z.2.im
        linarith
      · simp only [sineStepInvC, pullbackImBound, Complex.add_im, Complex.sub_im,
          Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        dsimp [M_s] at hz1 hz2 hsin_im
        have h1 : |2 * z.2.im + K (j : ℤ) * (Complex.sin z.2).im - z.1.im| ≤
            2 * |z.2.im| + |K (j : ℤ)| * |(Complex.sin z.2).im| + |z.1.im| := by
          calc |2 * z.2.im + K (j : ℤ) * (Complex.sin z.2).im - z.1.im|
              ≤ |2 * z.2.im + K (j : ℤ) * (Complex.sin z.2).im| + |z.1.im| := abs_sub _ _
            _ ≤ |2 * z.2.im| + |K (j : ℤ) * (Complex.sin z.2).im| + |z.1.im| :=
                add_le_add (abs_add_le _ _) le_rfl
            _ = 2 * |z.2.im| + |K (j : ℤ)| * |(Complex.sin z.2).im| + |z.1.im| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2 : |K (j : ℤ)| * |(Complex.sin z.2).im| ≤
            K_max * Real.exp (pullbackImBound K_max s) :=
          mul_le_mul (hKb j) hsin_im (abs_nonneg _) hKm_nn
        linarith
    simp only [hpull_head]
    refine ⟨hstep_im K_s hK_bd w hw_im.1 hw_im.2,
      hstep_im K_s' hK'_bd w' hw'_im.1 hw'_im.2, ?_⟩
    have hfst : ‖(sineStepInvC K_s' (j : ℤ) w' - sineStepInvC K_s (j : ℤ) w).1‖ ≤ ‖w' - w‖ :=
      le_max_right _ _
    have hsnd : ‖(sineStepInvC K_s' (j : ℤ) w' - sineStepInvC K_s (j : ℤ) w).2‖ ≤
        (3 + K_max * Real.exp M_s) * ‖w' - w‖ + Real.exp M_s * (d_max * |A' - A|) := by
      have hEq : (sineStepInvC K_s' (j : ℤ) w' - sineStepInvC K_s (j : ℤ) w).2 =
          2 * (w'.2 - w.2) - (w'.1 - w.1) +
            ((K_s' (j : ℤ) - K_s (j : ℤ) : ℝ) : ℂ) * Complex.sin w'.2 +
            (K_s (j : ℤ) : ℂ) * (Complex.sin w'.2 - Complex.sin w.2) := by
        simp [sineStepInvC]; ring
      rw [hEq]
      have h1 : ‖2 * (w'.2 - w.2) - (w'.1 - w.1)‖ ≤ 3 * ‖w' - w‖ := by
        calc ‖2 * (w'.2 - w.2) - (w'.1 - w.1)‖
            ≤ ‖(2 : ℂ) * (w'.2 - w.2)‖ + ‖w'.1 - w.1‖ := norm_sub_le _ _
          _ = 2 * ‖w'.2 - w.2‖ + ‖w'.1 - w.1‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ 2 * ‖w' - w‖ + ‖w' - w‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
                (le_max_left _ _)
          _ = 3 * ‖w' - w‖ := by ring
      have h2 : ‖((K_s' (j : ℤ) - K_s (j : ℤ) : ℝ) : ℂ) * Complex.sin w'.2‖ ≤
          Real.exp M_s * (d_max * |A' - A|) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hKd : |K_s' (j : ℤ) - K_s (j : ℤ)| ≤ d_max * |A' - A| := by
          dsimp [K_s', K_s]
          rw [← sub_mul, abs_mul]
          calc |A' - A| * |c_seq j| ≤ |A' - A| * d_max :=
                mul_le_mul_of_nonneg_left (hc_bd j) (abs_nonneg _)
            _ = d_max * |A' - A| := by ring
        calc |K_s' (j : ℤ) - K_s (j : ℤ)| * ‖Complex.sin w'.2‖
            ≤ (d_max * |A' - A|) * Real.exp M_s :=
              mul_le_mul hKd (norm_complex_sin_le_exp_strip hw'_im.2) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have h3 : ‖(K_s (j : ℤ) : ℂ) * (Complex.sin w'.2 - Complex.sin w.2)‖ ≤
          (K_max * Real.exp M_s) * ‖w' - w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |K_s (j : ℤ)| * ‖Complex.sin w'.2 - Complex.sin w.2‖
            ≤ K_max * (Real.exp M_s * ‖w'.2 - w.2‖) :=
              mul_le_mul (hK_bd j) (norm_complex_sin_sub_le_strip hw'_im.2 hw_im.2)
                (norm_nonneg _) hKm_nn
          _ ≤ K_max * (Real.exp M_s * ‖w' - w‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_nonneg _)) hKm_nn
          _ = _ := by ring
      calc ‖2 * (w'.2 - w.2) - (w'.1 - w.1) +
              ((K_s' (j : ℤ) - K_s (j : ℤ) : ℝ) : ℂ) * Complex.sin w'.2 +
              (K_s (j : ℤ) : ℂ) * (Complex.sin w'.2 - Complex.sin w.2)‖
          ≤ ‖2 * (w'.2 - w.2) - (w'.1 - w.1)‖ +
              ‖((K_s' (j : ℤ) - K_s (j : ℤ) : ℝ) : ℂ) * Complex.sin w'.2‖ +
              ‖(K_s (j : ℤ) : ℂ) * (Complex.sin w'.2 - Complex.sin w.2)‖ := by
            refine (norm_add_le _ _).trans ?_
            linarith [norm_add_le (2 * (w'.2 - w.2) - (w'.1 - w.1))
              (((K_s' (j : ℤ) - K_s (j : ℤ) : ℝ) : ℂ) * Complex.sin w'.2)]
        _ ≤ _ := by linarith
    have hmax_step : ‖sineStepInvC K_s' (j : ℤ) w' - sineStepInvC K_s (j : ℤ) w‖ ≤
        (3 + K_max * Real.exp M_s) * ‖w' - w‖ + Real.exp M_s * (d_max * |A' - A|) := by
      rw [Prod.norm_def]
      refine max_le (hfst.trans ?_) hsnd
      have : 0 ≤ K_max * Real.exp M_s * ‖w' - w‖ := by positivity
      have : 0 ≤ Real.exp M_s * (d_max * |A' - A|) := by positivity
      linarith [norm_nonneg (w' - w)]
    have hLs_ge1 : 1 ≤ pullbackLipConst K_max s := pullbackLipConst_ge_one hKm_nn s
    have hΔ_nn : 0 ≤ d_max * |A' - A| + ‖u' - u‖ := by positivity
    calc ‖sineStepInvC K_s' (j : ℤ) w' - sineStepInvC K_s (j : ℤ) w‖
        ≤ (3 + K_max * Real.exp M_s) *
            (pullbackLipConst K_max s * (d_max * |A' - A| + ‖u' - u‖)) +
          Real.exp M_s * (pullbackLipConst K_max s * (d_max * |A' - A| + ‖u' - u‖)) := by
          refine hmax_step.trans (add_le_add
            (mul_le_mul_of_nonneg_left hw_diff (by positivity))
            (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)))
          calc d_max * |A' - A| ≤ 1 * (d_max * |A' - A| + ‖u' - u‖) := by
                have := norm_nonneg (u' - u); linarith
            _ ≤ pullbackLipConst K_max s * (d_max * |A' - A| + ‖u' - u‖) :=
                mul_le_mul_of_nonneg_right hLs_ge1 hΔ_nn
      _ ≤ pullbackLipConst K_max (s + 1) * (d_max * |A' - A| + ‖u' - u‖) := by
          simp only [pullbackLipConst]
          have : 0 ≤ pullbackLipConst K_max s * (d_max * |A' - A| + ‖u' - u‖) := by positivity
          linarith

noncomputable def binCT (K_B K_f : ℝ) : ℝ := 8 * K_B * K_f ^ 2
noncomputable def binCNl (A_hi d_max : ℝ) : ℝ := Real.exp 1 * (A_hi * d_max)
noncomputable def binSm (χ₀ : ℝ) : ℝ := (1 - Real.exp (-(997 / 1000) * χ₀))⁻¹
noncomputable def binCQuad (K_B K_f A_hi d_max χ₀ : ℝ) : ℝ :=
  4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 * Real.exp ((1001 / 1000) * χ₀) * binSm χ₀
noncomputable def binQ (χ₀ : ℝ) : ℝ := max (3 / 4 : ℝ) (Real.exp (-(900 / 1000) * χ₀))

/-- Explicit uniform late-index cutoff `binCutoff K_B K_f A_hi d_max χ₀ R`. -/
noncomputable def binCutoff (K_B K_f A_hi d_max χ₀ R : ℝ) : ℕ :=
  let C_quad := binCQuad K_B K_f A_hi d_max χ₀
  let n1 : ℕ := ⌈Real.log (max 1 (R + 3)) / ((800 / 1000) * χ₀)⌉₊ + 1
  let n2 : ℕ := ⌈Real.log (max 1 (8 * K_f)) / ((199 / 1000) * χ₀)⌉₊ + 1
  let n3 : ℕ := ⌈Real.log (max 1 (32 * C_quad)) / ((196 / 1000) * χ₀)⌉₊ + 1
  max n1 (max n2 n3)

lemma binCutoff_spec {K_B K_f A_hi d_max χ₀ R : ℝ}
    (hχ₀ : 0 < χ₀) (_hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (_hAhi : 1 ≤ A_hi) (_hd1 : 1 ≤ d_max)
    (_hR : 0 < R) {i : ℕ} (hi : binCutoff K_B K_f A_hi d_max χ₀ R ≤ i) :
    R + 3 ≤ Real.exp ((800 / 1000) * χ₀ * (i : ℝ)) ∧
    8 * K_f * Real.exp (-(199 / 1000) * χ₀ * (i : ℝ)) ≤ 1 ∧
    32 * binCQuad K_B K_f A_hi d_max χ₀ * Real.exp (-(196 / 1000) * χ₀ * (i : ℝ)) ≤ K_f := by
  have hi1 : ⌈Real.log (max 1 (R + 3)) / ((800 / 1000) * χ₀)⌉₊ + 1 ≤ i :=
    le_trans (le_max_left _ _) hi
  have hi2 : ⌈Real.log (max 1 (8 * K_f)) / ((199 / 1000) * χ₀)⌉₊ + 1 ≤ i :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi
  have hi3 : ⌈Real.log (max 1 (32 * binCQuad K_B K_f A_hi d_max χ₀)) / ((196 / 1000) * χ₀)⌉₊ + 1 ≤ i :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hi
  have hlog_helper : ∀ {M c : ℝ}, 1 ≤ M → 0 < c →
      ⌈Real.log M / c⌉₊ + 1 ≤ i → M ≤ Real.exp (c * (i : ℝ)) := by
    intro M c hM1 hc hceil
    have h1 : Real.log M / c ≤ (i : ℝ) := by
      calc Real.log M / c ≤ (⌈Real.log M / c⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((⌈Real.log M / c⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ (i : ℝ) := Nat.cast_le.mpr hceil
    have h2 : Real.log M ≤ c * (i : ℝ) := by
      rw [div_le_iff₀ hc] at h1; linarith
    calc M = Real.exp (Real.log M) := (Real.exp_log (lt_of_lt_of_le zero_lt_one hM1)).symm
      _ ≤ Real.exp (c * (i : ℝ)) := Real.exp_le_exp.mpr h2
  refine ⟨?_, ?_, ?_⟩
  · exact (le_max_right 1 (R + 3)).trans
      (hlog_helper (le_max_left 1 _) (by linarith) hi1)
  · have hge := (le_max_right 1 (8 * K_f)).trans
      (hlog_helper (le_max_left 1 _) (by linarith) hi2)
    calc 8 * K_f * Real.exp (-(199 / 1000) * χ₀ * (i : ℝ))
        ≤ Real.exp ((199 / 1000) * χ₀ * (i : ℝ)) *
            Real.exp (-(199 / 1000) * χ₀ * (i : ℝ)) :=
          mul_le_mul_of_nonneg_right hge (Real.exp_nonneg _)
      _ = 1 := by
          rw [← Real.exp_add, show (199 / 1000) * χ₀ * (i : ℝ) +
            -(199 / 1000) * χ₀ * (i : ℝ) = 0 by ring, Real.exp_zero]
  · have hge := (le_max_right 1 (32 * binCQuad K_B K_f A_hi d_max χ₀)).trans
      (hlog_helper (le_max_left 1 _) (by linarith) hi3)
    calc 32 * binCQuad K_B K_f A_hi d_max χ₀ * Real.exp (-(196 / 1000) * χ₀ * (i : ℝ))
        ≤ Real.exp ((196 / 1000) * χ₀ * (i : ℝ)) *
            Real.exp (-(196 / 1000) * χ₀ * (i : ℝ)) :=
          mul_le_mul_of_nonneg_right hge (Real.exp_nonneg _)
      _ = 1 := by
          rw [← Real.exp_add, show (196 / 1000) * χ₀ * (i : ℝ) +
            -(196 / 1000) * χ₀ * (i : ℝ) = 0 by ring, Real.exp_zero]
      _ ≤ K_f := hKf

/-- Step A of `uniform_bin_single_curve`: uniform linear & quadratic remainder bounds on `picardFin`. -/
lemma picardFin_bin_bounds {K_seq : ℤ → ℝ} {z_lift Y : ℝ × ℝ}
    {K_B K_f A_hi d_max χ₀ : ℝ} {i : ℕ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hK_bd : ∀ j : ℕ, |K_seq j| ≤ A_hi * d_max)
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd K_seq z_lift n) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hTb : ∀ {a b : ℕ}, a ≤ b → ∀ v : ℂ × ℂ,
      ‖matAppC (sineDerivProd K_seq z_lift a * sl2Inv (sineDerivProd K_seq z_lift b)) v‖ ≤
        binCT K_B K_f * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) +
          (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖)
    (hB1_i : 8 * K_f * Real.exp (-(199 / 1000) * χ₀ * (i : ℝ)) ≤ 1)
    (hCq_i : 32 * binCQuad K_B K_f A_hi d_max χ₀ * Real.exp (-(196 / 1000) * χ₀ * (i : ℝ)) ≤ K_f) :
    ∀ k : ℕ, ∀ l ≥ i, ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
      ‖picardFin K_seq z_lift Y k l w‖ ≤
        2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ∧
      ‖picardFin K_seq z_lift Y k l w‖ ≤ 1 ∧
      (0 < k → ‖picardFin K_seq z_lift Y k l w -
          w • toC2 (matApp (sineDerivProd K_seq z_lift l) Y)‖ ≤
        binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) := by
  have hKm_nn : 0 ≤ A_hi * d_max := by positivity
  have hrat_m : Real.exp (-(997 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hSm_pos : 0 < binSm χ₀ := inv_pos.mpr (sub_pos.mpr hrat_m)
  have hCT_pos : 0 < binCT K_B K_f := by dsimp [binCT]; positivity
  have hCNl_pos : 0 < binCNl A_hi d_max := by dsimp [binCNl]; positivity
  have hCq_nn : 0 ≤ binCQuad K_B K_f A_hi d_max χ₀ := by dsimp [binCQuad]; positivity
  set R_i := Real.exp ((800 / 1000) * χ₀ * (i : ℝ))
  intro k
  induction k with
  | zero =>
    intro l _ w _
    simp only [picardFin, norm_zero]
    exact ⟨by positivity, zero_le_one, fun h => (lt_irrefl 0 h).elim⟩
  | succ k ih =>
    intro l hl w hw
    have hw_le : ‖w‖ ≤ 4 * R_i := le_of_lt (by simpa using hw)
    have hlin : ‖w • toC2 (matApp (sineDerivProd K_seq z_lift l) Y)‖ ≤
        K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) := by
      rw [norm_smul]
      calc ‖w‖ * ‖toC2 (matApp (sineDerivProd K_seq z_lift l) Y)‖
          ≤ ‖w‖ * (K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))) :=
            mul_le_mul_of_nonneg_left
              ((norm_toC2_le_eucNorm2 _).trans (hY l)) (norm_nonneg w)
        _ = _ := by ring
    have hsum_bd : ‖∑ m ∈ Finset.range (k + 1),
        matAppC (sineDerivProd K_seq z_lift l *
            sl2Inv (sineDerivProd K_seq z_lift (l + m + 1)))
          (sineNonlin K_seq z_lift (l + m) (picardFin K_seq z_lift Y k (l + m) w))‖ ≤
        binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 *
          Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ m ∈ Finset.range (k + 1),
          ‖matAppC (sineDerivProd K_seq z_lift l *
              sl2Inv (sineDerivProd K_seq z_lift (l + m + 1)))
            (sineNonlin K_seq z_lift (l + m) (picardFin K_seq z_lift Y k (l + m) w))‖ ≤
          (4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 *
            Real.exp ((1001 / 1000) * χ₀) * ‖w‖ ^ 2 *
            Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) *
            (Real.exp (-(997 / 1000) * χ₀)) ^ m := by
        intro m _
        have hlm : i ≤ l + m := le_trans hl (Nat.le_add_right l m)
        obtain ⟨h1_m, h1_one, _⟩ := ih (l + m) hlm w hw
        have hsq : ‖picardFin K_seq z_lift Y k (l + m) w‖ ^ 2 ≤
            (2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * ((l + m : ℕ) : ℝ))) ^ 2 := by
          rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) h1_m
        have hnl : ‖sineNonlin K_seq z_lift (l + m) (picardFin K_seq z_lift Y k (l + m) w)‖ ≤
            binCNl A_hi d_max *
              (2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * ((l + m : ℕ) : ℝ))) ^ 2 :=
          (norm_sineNonlin_le hK_bd hKm_nn z_lift (l + m) h1_one).trans
            (mul_le_mul_of_nonneg_left hsq hCNl_pos.le)
        have hex : Real.exp ((1001 / 1000) * χ₀ * (((l + m + 1 : ℕ) : ℝ) - (l : ℝ)) +
              (2 / 1000) * χ₀ * (l : ℝ)) *
            (Real.exp (-(999 / 1000) * χ₀ * ((l + m : ℕ) : ℝ)) *
              Real.exp (-(999 / 1000) * χ₀ * ((l + m : ℕ) : ℝ))) =
            Real.exp ((1001 / 1000) * χ₀) *
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) *
              (Real.exp (-(997 / 1000) * χ₀)) ^ m := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul,
            ← Real.exp_add, ← Real.exp_add]
          congr 1; push_cast; ring
        refine (hTb (Nat.le_add_right l (m + 1)) _).trans ?_
        refine (mul_le_mul_of_nonneg_left hnl (by positivity)).trans (le_of_eq ?_)
        linear_combination
          (4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 * ‖w‖ ^ 2) * hex
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hgeom : ∑ m ∈ Finset.range (k + 1), (Real.exp (-(997 / 1000) * χ₀)) ^ m ≤
          binSm χ₀ := by
        dsimp [binSm]
        rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat_m]
        exact Summable.sum_le_tsum (Finset.range (k + 1))
          (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)
          (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat_m)
      calc (4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 *
              Real.exp ((1001 / 1000) * χ₀) * ‖w‖ ^ 2 *
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) *
            ∑ m ∈ Finset.range (k + 1), (Real.exp (-(997 / 1000) * χ₀)) ^ m
          ≤ (4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 *
              Real.exp ((1001 / 1000) * χ₀) * ‖w‖ ^ 2 *
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) * binSm χ₀ :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = _ := by dsimp [binCQuad]; ring
    have hq_le_lin : binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 *
          Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) ≤
        K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) := by
      have hexp_li : Real.exp (-(997 / 1000) * χ₀ * (l : ℝ)) ≤
          Real.exp (-(996 / 1000) * χ₀ * (i : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have : (i : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hl
        nlinarith
      have hmerge_i : R_i * Real.exp (-(996 / 1000) * χ₀ * (i : ℝ)) =
          Real.exp (-(196 / 1000) * χ₀ * (i : ℝ)) := by
        dsimp [R_i]; rw [← Real.exp_add]; congr 1; ring
      have h1 : binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ *
          Real.exp (-(997 / 1000) * χ₀ * (l : ℝ)) ≤ K_f := by
        calc binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ * Real.exp (-(997 / 1000) * χ₀ * (l : ℝ))
            ≤ binCQuad K_B K_f A_hi d_max χ₀ * (4 * R_i) *
                Real.exp (-(996 / 1000) * χ₀ * (i : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hw_le hCq_nn) hexp_li
                (Real.exp_nonneg _) (by dsimp [R_i]; positivity)
          _ = 4 * binCQuad K_B K_f A_hi d_max χ₀ *
                Real.exp (-(196 / 1000) * χ₀ * (i : ℝ)) := by
              linear_combination (4 * binCQuad K_B K_f A_hi d_max χ₀) * hmerge_i
          _ ≤ 32 * binCQuad K_B K_f A_hi d_max χ₀ *
                Real.exp (-(196 / 1000) * χ₀ * (i : ℝ)) := by
              have : 0 ≤ binCQuad K_B K_f A_hi d_max χ₀ *
                  Real.exp (-(196 / 1000) * χ₀ * (i : ℝ)) := by positivity
              linarith
          _ ≤ K_f := hCq_i
      have hsp : Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) =
          Real.exp (-(997 / 1000) * χ₀ * (l : ℝ)) *
            Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 *
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))
          = (binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ *
              Real.exp (-(997 / 1000) * χ₀ * (l : ℝ))) *
              (‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))) := by
            rw [hsp]; ring
        _ ≤ K_f * (‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    have htot : ‖picardFin K_seq z_lift Y (k + 1) l w‖ ≤
        2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) := by
      simp only [picardFin]
      calc ‖w • toC2 (matApp (sineDerivProd K_seq z_lift l) Y) - _‖
          ≤ ‖w • toC2 (matApp (sineDerivProd K_seq z_lift l) Y)‖ +
              binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 *
                Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) :=
            (norm_sub_le _ _).trans (add_le_add le_rfl hsum_bd)
        _ ≤ _ := by linarith
    have hone : ‖picardFin K_seq z_lift Y (k + 1) l w‖ ≤ 1 := by
      refine htot.trans ?_
      have hexp_li : Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ≤
          Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have : (i : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hl
        nlinarith
      have hmerge_199 : R_i * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) =
          Real.exp (-(199 / 1000) * χ₀ * (i : ℝ)) := by
        dsimp [R_i]; rw [← Real.exp_add]; congr 1; ring
      calc 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))
          ≤ 2 * K_f * (4 * R_i) * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_le (by positivity)) hexp_li
              (Real.exp_nonneg _) (by dsimp [R_i]; positivity)
        _ = 8 * K_f * Real.exp (-(199 / 1000) * χ₀ * (i : ℝ)) := by
            linear_combination (8 * K_f) * hmerge_199
        _ ≤ 1 := hB1_i
    refine ⟨htot, hone, fun _ => ?_⟩
    simpa [picardFin, sub_add_cancel_left] using hsum_bd

/-- Step B of `uniform_bin_single_curve`: geometric contraction of consecutive `picardFin` steps. -/
lemma picardFin_bin_step_diff {K_seq : ℤ → ℝ} {z_lift Y : ℝ × ℝ}
    {K_B K_f A_hi d_max χ₀ : ℝ} {i : ℕ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hK_bd : ∀ j : ℕ, |K_seq j| ≤ A_hi * d_max)
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd K_seq z_lift n) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hTb : ∀ {a b : ℕ}, a ≤ b → ∀ v : ℂ × ℂ,
      ‖matAppC (sineDerivProd K_seq z_lift a * sl2Inv (sineDerivProd K_seq z_lift b)) v‖ ≤
        binCT K_B K_f * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) +
          (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖)
    (hB1_i : 8 * K_f * Real.exp (-(199 / 1000) * χ₀ * (i : ℝ)) ≤ 1)
    (hCq_i : 32 * binCQuad K_B K_f A_hi d_max χ₀ * Real.exp (-(196 / 1000) * χ₀ * (i : ℝ)) ≤ K_f) :
    ∀ k : ℕ, ∀ l ≥ i, ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
      ‖picardFin K_seq z_lift Y (k + 1) l w - picardFin K_seq z_lift Y k l w‖ ≤
        2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) * (binQ χ₀) ^ k := by
  have hpk_bd := picardFin_bin_bounds hχ₀ hKB hKf hAhi hd1 hK_bd hY hTb hB1_i hCq_i
  have hKm_nn : 0 ≤ A_hi * d_max := by positivity
  have hrat_m : Real.exp (-(997 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hSm_pos : 0 < binSm χ₀ := inv_pos.mpr (sub_pos.mpr hrat_m)
  have hCT_pos : 0 < binCT K_B K_f := by dsimp [binCT]; positivity
  have hCNl_pos : 0 < binCNl A_hi d_max := by dsimp [binCNl]; positivity
  have hCq_nn : 0 ≤ binCQuad K_B K_f A_hi d_max χ₀ := by dsimp [binCQuad]; positivity
  have hq_pos : 0 < binQ χ₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set R_i := Real.exp ((800 / 1000) * χ₀ * (i : ℝ))
  have hmerge_i : R_i * Real.exp (-(996 / 1000) * χ₀ * (i : ℝ)) =
      Real.exp (-(196 / 1000) * χ₀ * (i : ℝ)) := by
    dsimp [R_i]; rw [← Real.exp_add]; congr 1; ring
  intro k
  induction k with
  | zero =>
    intro l hl w hw
    simpa [picardFin] using (hpk_bd 1 l hl w hw).1
  | succ k ih =>
    intro l hl w hw
    have hw_le : ‖w‖ ≤ 4 * R_i := le_of_lt (by simpa using hw)
    have hdiff_eq : picardFin K_seq z_lift Y (k + 2) l w -
        picardFin K_seq z_lift Y (k + 1) l w =
        -(∑ m ∈ Finset.range (k + 1),
            matAppC (sineDerivProd K_seq z_lift l *
                sl2Inv (sineDerivProd K_seq z_lift (l + m + 1)))
              (sineNonlin K_seq z_lift (l + m) (picardFin K_seq z_lift Y (k + 1) (l + m) w) -
                sineNonlin K_seq z_lift (l + m) (picardFin K_seq z_lift Y k (l + m) w))) -
          matAppC (sineDerivProd K_seq z_lift l *
              sl2Inv (sineDerivProd K_seq z_lift (l + (k + 1) + 1)))
            (sineNonlin K_seq z_lift (l + (k + 1))
              (picardFin K_seq z_lift Y (k + 1) (l + (k + 1)) w)) := by
      simp only [picardFin, Finset.sum_range_succ, matAppC_sub, Finset.sum_sub_distrib]
      abel
    rw [hdiff_eq]
    have hsmall_half : binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ *
        Real.exp (-(997 / 1000) * χ₀ * (l : ℝ)) ≤ (1 / 2 : ℝ) * K_f := by
      have hexp_li : Real.exp (-(997 / 1000) * χ₀ * (l : ℝ)) ≤
          Real.exp (-(996 / 1000) * χ₀ * (i : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have : (i : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hl
        nlinarith
      calc binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ * Real.exp (-(997 / 1000) * χ₀ * (l : ℝ))
          ≤ binCQuad K_B K_f A_hi d_max χ₀ * (4 * R_i) *
              Real.exp (-(996 / 1000) * χ₀ * (i : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_le hCq_nn) hexp_li
              (Real.exp_nonneg _) (by dsimp [R_i]; positivity)
        _ = 4 * binCQuad K_B K_f A_hi d_max χ₀ *
              Real.exp (-(196 / 1000) * χ₀ * (i : ℝ)) := by
            linear_combination (4 * binCQuad K_B K_f A_hi d_max χ₀) * hmerge_i
        _ ≤ (1 / 2 : ℝ) * (32 * binCQuad K_B K_f A_hi d_max χ₀ *
              Real.exp (-(196 / 1000) * χ₀ * (i : ℝ))) := by
            have : 0 ≤ binCQuad K_B K_f A_hi d_max χ₀ *
                Real.exp (-(196 / 1000) * χ₀ * (i : ℝ)) := by positivity
            linarith
        _ ≤ (1 / 2 : ℝ) * K_f := mul_le_mul_of_nonneg_left hCq_i (by norm_num)
    have hpiece1 : ‖∑ m ∈ Finset.range (k + 1),
        matAppC (sineDerivProd K_seq z_lift l *
            sl2Inv (sineDerivProd K_seq z_lift (l + m + 1)))
          (sineNonlin K_seq z_lift (l + m) (picardFin K_seq z_lift Y (k + 1) (l + m) w) -
            sineNonlin K_seq z_lift (l + m) (picardFin K_seq z_lift Y k (l + m) w))‖ ≤
        (1 / 4 : ℝ) * (2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) *
          (binQ χ₀) ^ k) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ m ∈ Finset.range (k + 1),
          ‖matAppC (sineDerivProd K_seq z_lift l *
              sl2Inv (sineDerivProd K_seq z_lift (l + m + 1)))
            (sineNonlin K_seq z_lift (l + m) (picardFin K_seq z_lift Y (k + 1) (l + m) w) -
              sineNonlin K_seq z_lift (l + m) (picardFin K_seq z_lift Y k (l + m) w))‖ ≤
          (4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 *
            Real.exp ((1001 / 1000) * χ₀) * ‖w‖ ^ 2 *
            Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) * (binQ χ₀) ^ k) *
            (Real.exp (-(997 / 1000) * χ₀)) ^ m := by
        intro m _
        have hlm : i ≤ l + m := le_trans hl (Nat.le_add_right l m)
        obtain ⟨hb1, ho1, _⟩ := hpk_bd (k + 1) (l + m) hlm w hw
        obtain ⟨hb0, ho0, _⟩ := hpk_bd k (l + m) hlm w hw
        have hih_m := ih (l + m) hlm w hw
        have hnl_d : ‖sineNonlin K_seq z_lift (l + m)
              (picardFin K_seq z_lift Y (k + 1) (l + m) w) -
            sineNonlin K_seq z_lift (l + m)
              (picardFin K_seq z_lift Y k (l + m) w)‖ ≤
            binCNl A_hi d_max *
              (2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * ((l + m : ℕ) : ℝ))) *
              (2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * ((l + m : ℕ) : ℝ)) *
                (binQ χ₀) ^ k) :=
          (norm_sineNonlin_sub_le hK_bd hKm_nn z_lift (l + m) ho1 ho0).trans
            (mul_le_mul
              (mul_le_mul_of_nonneg_left (max_le hb1 hb0) hCNl_pos.le)
              hih_m (norm_nonneg _) (by positivity))
        have hex : Real.exp ((1001 / 1000) * χ₀ * (((l + m + 1 : ℕ) : ℝ) - (l : ℝ)) +
              (2 / 1000) * χ₀ * (l : ℝ)) *
            (Real.exp (-(999 / 1000) * χ₀ * ((l + m : ℕ) : ℝ)) *
              Real.exp (-(999 / 1000) * χ₀ * ((l + m : ℕ) : ℝ))) =
            Real.exp ((1001 / 1000) * χ₀) *
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) *
              (Real.exp (-(997 / 1000) * χ₀)) ^ m := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul,
            ← Real.exp_add, ← Real.exp_add]
          congr 1; push_cast; ring
        refine (hTb (Nat.le_add_right l (m + 1)) _).trans ?_
        refine (mul_le_mul_of_nonneg_left hnl_d (by positivity)).trans (le_of_eq ?_)
        linear_combination
          (4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 * ‖w‖ ^ 2 * (binQ χ₀) ^ k) * hex
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hgeom : ∑ m ∈ Finset.range (k + 1), (Real.exp (-(997 / 1000) * χ₀)) ^ m ≤
          binSm χ₀ := by
        dsimp [binSm]
        rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat_m]
        exact Summable.sum_le_tsum (Finset.range (k + 1))
          (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)
          (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat_m)
      have hsp : Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) =
          Real.exp (-(997 / 1000) * χ₀ * (l : ℝ)) *
            Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 *
              Real.exp ((1001 / 1000) * χ₀) * ‖w‖ ^ 2 *
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) * (binQ χ₀) ^ k) *
            ∑ m ∈ Finset.range (k + 1), (Real.exp (-(997 / 1000) * χ₀)) ^ m
          ≤ (4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 *
              Real.exp ((1001 / 1000) * χ₀) * ‖w‖ ^ 2 *
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) * (binQ χ₀) ^ k) * binSm χ₀ :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ *
              Real.exp (-(997 / 1000) * χ₀ * (l : ℝ))) *
            (‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) * (binQ χ₀) ^ k) := by
            dsimp [binCQuad]; rw [hsp]; ring
        _ ≤ ((1 / 2 : ℝ) * K_f) *
            (‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) * (binQ χ₀) ^ k) :=
            mul_le_mul_of_nonneg_right hsmall_half (by positivity)
        _ = _ := by ring
    have hpiece2 : ‖matAppC (sineDerivProd K_seq z_lift l *
          sl2Inv (sineDerivProd K_seq z_lift (l + (k + 1) + 1)))
        (sineNonlin K_seq z_lift (l + (k + 1))
          (picardFin K_seq z_lift Y (k + 1) (l + (k + 1)) w))‖ ≤
        (1 / 2 : ℝ) * (2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) *
          (binQ χ₀) ^ (k + 1)) := by
      have hlk : i ≤ l + (k + 1) := le_trans hl (Nat.le_add_right l (k + 1))
      obtain ⟨hb1, ho1, _⟩ := hpk_bd (k + 1) (l + (k + 1)) hlk w hw
      have hsq : ‖picardFin K_seq z_lift Y (k + 1) (l + (k + 1)) w‖ ^ 2 ≤
          (2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * ((l + (k + 1) : ℕ) : ℝ))) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) hb1
      have hnl : ‖sineNonlin K_seq z_lift (l + (k + 1))
            (picardFin K_seq z_lift Y (k + 1) (l + (k + 1)) w)‖ ≤
          binCNl A_hi d_max *
            (2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * ((l + (k + 1) : ℕ) : ℝ))) ^ 2 :=
        (norm_sineNonlin_le hK_bd hKm_nn z_lift (l + (k + 1)) ho1).trans
          (mul_le_mul_of_nonneg_left hsq hCNl_pos.le)
      have hSm_ge1 : 1 ≤ binSm χ₀ := by
        dsimp [binSm]
        rw [one_le_inv₀ (sub_pos.mpr hrat_m)]
        linarith [Real.exp_pos (-(997 / 1000) * χ₀)]
      have hpow_le : (Real.exp (-(997 / 1000) * χ₀)) ^ (k + 1) ≤ (binQ χ₀) ^ (k + 1) := by
        apply pow_le_pow_left₀ (Real.exp_nonneg _)
        refine (Real.exp_le_exp.mpr (by linarith)).trans (le_max_right _ _)
      have hsmall_l : binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ *
          Real.exp (-(997 / 1000) * χ₀ * (l : ℝ)) ≤ K_f :=
        hsmall_half.trans (by linarith)
      have hex : Real.exp ((1001 / 1000) * χ₀ * (((l + (k + 1) + 1 : ℕ) : ℝ) - (l : ℝ)) +
            (2 / 1000) * χ₀ * (l : ℝ)) *
          (Real.exp (-(999 / 1000) * χ₀ * ((l + (k + 1) : ℕ) : ℝ)) *
            Real.exp (-(999 / 1000) * χ₀ * ((l + (k + 1) : ℕ) : ℝ))) =
          Real.exp ((1001 / 1000) * χ₀) *
            Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) *
            (Real.exp (-(997 / 1000) * χ₀)) ^ (k + 1) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul,
          ← Real.exp_add, ← Real.exp_add]
        congr 1; push_cast; ring
      have hsp : Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) =
          Real.exp (-(997 / 1000) * χ₀ * (l : ℝ)) *
            Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      refine (hTb (Nat.le_add_right l (k + 1 + 1)) _).trans ?_
      refine (mul_le_mul_of_nonneg_left hnl (by positivity)).trans ?_
      calc binCT K_B K_f *
              Real.exp ((1001 / 1000) * χ₀ * (((l + (k + 1) + 1 : ℕ) : ℝ) - (l : ℝ)) +
                (2 / 1000) * χ₀ * (l : ℝ)) *
              (binCNl A_hi d_max *
                (2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * ((l + (k + 1) : ℕ) : ℝ))) ^ 2)
          = (4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 *
              Real.exp ((1001 / 1000) * χ₀) * ‖w‖ ^ 2 *
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) *
            (1 * (Real.exp (-(997 / 1000) * χ₀)) ^ (k + 1)) := by
            linear_combination
              (4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 * ‖w‖ ^ 2) * hex
        _ ≤ (4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 *
              Real.exp ((1001 / 1000) * χ₀) * ‖w‖ ^ 2 *
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) *
            (binSm χ₀ * (binQ χ₀) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hSm_ge1 hpow_le (pow_nonneg (Real.exp_nonneg _) _) hSm_pos.le)
              (by positivity)
        _ = (binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ *
              Real.exp (-(997 / 1000) * χ₀ * (l : ℝ))) *
            (‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) * (binQ χ₀) ^ (k + 1)) := by
            dsimp [binCQuad]; rw [hsp]; ring
        _ ≤ K_f * (‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) * (binQ χ₀) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right hsmall_l (by positivity)
        _ = _ := by ring
    have hq34 : (3 / 4 : ℝ) ≤ binQ χ₀ := le_max_left _ _
    have h14_le : (1 / 4 : ℝ) * (binQ χ₀) ^ k ≤ (1 / 3 : ℝ) * (binQ χ₀) ^ (k + 1) := by
      rw [pow_succ]
      have hpk_nn : 0 ≤ (binQ χ₀) ^ k := pow_nonneg hq_pos.le k
      nlinarith
    set E_lw := 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))
    have hElw_nn : 0 ≤ E_lw := by dsimp [E_lw]; positivity
    set S1 := ∑ m ∈ Finset.range (k + 1),
      matAppC (sineDerivProd K_seq z_lift l *
          sl2Inv (sineDerivProd K_seq z_lift (l + m + 1)))
        (sineNonlin K_seq z_lift (l + m)
            (picardFin K_seq z_lift Y (k + 1) (l + m) w) -
          sineNonlin K_seq z_lift (l + m)
            (picardFin K_seq z_lift Y k (l + m) w))
    set S2 := matAppC (sineDerivProd K_seq z_lift l *
        sl2Inv (sineDerivProd K_seq z_lift (l + (k + 1) + 1)))
      (sineNonlin K_seq z_lift (l + (k + 1))
        (picardFin K_seq z_lift Y (k + 1) (l + (k + 1)) w))
    calc ‖-S1 - S2‖
        ≤ ‖S1‖ + ‖S2‖ := by simpa [norm_neg] using norm_sub_le (-S1) S2
      _ ≤ (1 / 4 : ℝ) * (E_lw * (binQ χ₀) ^ k) + (1 / 2 : ℝ) * (E_lw * (binQ χ₀) ^ (k + 1)) :=
          add_le_add hpiece1 hpiece2
      _ = E_lw * ((1 / 4 : ℝ) * (binQ χ₀) ^ k + (1 / 2 : ℝ) * (binQ χ₀) ^ (k + 1)) := by ring
      _ ≤ E_lw * ((1 / 3 : ℝ) * (binQ χ₀) ^ (k + 1) + (1 / 2 : ℝ) * (binQ χ₀) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add h14_le le_rfl) hElw_nn
      _ ≤ E_lw * (binQ χ₀) ^ (k + 1) := by
          apply mul_le_mul_of_nonneg_left _ hElw_nn
          have : 0 ≤ (binQ χ₀) ^ (k + 1) := pow_nonneg hq_pos.le _
          linarith

/-- Step C of `uniform_bin_single_curve`: identify `picardFin` limit with `D.Γ_C (l : ℤ) w - toC2 z_l`. -/
lemma picardFin_limit_eq_Γ_C (D : RegularOrbitData)
    {K_B K_f A_hi d_max χ₀ : ℝ} {i : ℕ}
    (hχ₀ : 0 < χ₀) (hχ_lo : (999 / 1000) * χ₀ ≤ D.χ)
    (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hK_bd : ∀ j : ℕ, |D.K_seq j| ≤ A_hi * d_max)
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hTb : ∀ {a b : ℕ}, a ≤ b → ∀ v : ℂ × ℂ,
      ‖matAppC (sineDerivProd D.K_seq D.z₀ a * sl2Inv (sineDerivProd D.K_seq D.z₀ b)) v‖ ≤
        binCT K_B K_f * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) +
          (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖)
    (hB1_i : 8 * K_f * Real.exp (-(199 / 1000) * χ₀ * (i : ℝ)) ≤ 1)
    (hCq_i : 32 * binCQuad K_B K_f A_hi d_max χ₀ * Real.exp (-(196 / 1000) * χ₀ * (i : ℝ)) ≤ K_f)
    {l : ℕ} (hl : i ≤ l)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ)))) :
    let Z_l := D.Γ_C (l : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ l)
    ‖Z_l‖ ≤ 1 ∧
    ‖Z_l‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ∧
    ‖Z_l - w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ l) D.Y)‖ ≤
      binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) ∧
    ∀ k : ℕ,
      ‖picardFin D.K_seq D.z₀ D.Y k l w‖ ≤ 1 ∧
      ‖picardFin D.K_seq D.z₀ D.Y k l w - Z_l‖ ≤
        2 * K_f * (1 - binQ χ₀)⁻¹ * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) *
          (binQ χ₀) ^ k := by
  have hpk_bd := picardFin_bin_bounds hχ₀ hKB hKf hAhi hd1 hK_bd hY hTb hB1_i hCq_i
  have hpk_step := picardFin_bin_step_diff hχ₀ hKB hKf hAhi hd1 hK_bd hY hTb hB1_i hCq_i
  have hKm_nn : 0 ≤ A_hi * d_max := by positivity
  have hrat_m : Real.exp (-(997 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hCT_pos : 0 < binCT K_B K_f := by dsimp [binCT]; positivity
  have hCNl_pos : 0 < binCNl A_hi d_max := by dsimp [binCNl]; positivity
  have hCq_nn : 0 ≤ binCQuad K_B K_f A_hi d_max χ₀ := by
    have : 0 < binSm χ₀ := inv_pos.mpr (sub_pos.mpr hrat_m)
    dsimp [binCQuad]; positivity
  have hq_pos : 0 < binQ χ₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq_lt1 : binQ χ₀ < 1 :=
    max_lt (by norm_num) (Real.exp_lt_one_iff.mpr (by linarith))
  let Z_p : ℕ → ℂ × ℂ := fun n =>
    ∑' k : ℕ, (picardFin D.K_seq D.z₀ D.Y (k + 1) n w - picardFin D.K_seq D.z₀ D.Y k n w)
  have hZp_spec : ∀ n ≥ i,
      Tendsto (fun k => picardFin D.K_seq D.z₀ D.Y k n w) atTop (𝓝 (Z_p n)) ∧
      ‖Z_p n‖ ≤ 1 ∧
      ‖Z_p n‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) ∧
      ‖Z_p n - w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y)‖ ≤
        binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (n : ℝ)) ∧
      ∀ k : ℕ, ‖picardFin D.K_seq D.z₀ D.Y k n w - Z_p n‖ ≤
        2 * K_f * (1 - binQ χ₀)⁻¹ * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) *
          (binQ χ₀) ^ k := by
    intro n hn
    set E_nw := 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))
    let d_step : ℕ → ℂ × ℂ := fun k =>
      picardFin D.K_seq D.z₀ D.Y (k + 1) n w - picardFin D.K_seq D.z₀ D.Y k n w
    have hd_sum : Summable (fun k : ℕ => E_nw * (binQ χ₀) ^ k) :=
      (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left E_nw
    have hd_csum : Summable d_step :=
      Summable.of_norm_bounded hd_sum (fun k => hpk_step k n hn w hw)
    have htel : ∀ k : ℕ, ∑ j ∈ Finset.range k, d_step j = picardFin D.K_seq D.z₀ D.Y k n w := by
      intro k
      induction k with
      | zero => simp [picardFin]
      | succ k ihk => rw [Finset.sum_range_succ, ihk]; dsimp [d_step]; abel
    have htend_p : Tendsto (fun k => picardFin D.K_seq D.z₀ D.Y k n w) atTop (𝓝 (Z_p n)) := by
      simpa [htel, Z_p] using hd_csum.hasSum.tendsto_sum_nat
    have hZp_one : ‖Z_p n‖ ≤ 1 :=
      le_of_tendsto htend_p.norm (Eventually.of_forall fun k => (hpk_bd k n hn w hw).2.1)
    have hZp_lin : ‖Z_p n‖ ≤ E_nw :=
      le_of_tendsto htend_p.norm (Eventually.of_forall fun k => (hpk_bd k n hn w hw).1)
    have hZp_quad : ‖Z_p n - w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y)‖ ≤
        binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (n : ℝ)) := by
      have ht1 := ((htend_p.comp (tendsto_add_atTop_nat 1)).sub_const
        (w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y))).norm
      exact le_of_tendsto ht1
        (Eventually.of_forall fun k => (hpk_bd (k + 1) n hn w hw).2.2 (Nat.succ_pos k))
    refine ⟨htend_p, hZp_one, hZp_lin, hZp_quad, fun k => ?_⟩
    have hshift_eq := sum_range_add_tsum_nat_add hd_csum k
    rw [htel k] at hshift_eq
    have hdiff_tail : picardFin D.K_seq D.z₀ D.Y k n w - Z_p n =
        -(∑' m : ℕ, d_step (m + k)) := by
      dsimp [Z_p]; rw [← hshift_eq]; abel
    rw [hdiff_tail, norm_neg]
    have htail_bd : ∀ m : ℕ, ‖d_step (m + k)‖ ≤ (E_nw * (binQ χ₀) ^ k) * (binQ χ₀) ^ m :=
      fun m => by
        refine (hpk_step (m + k) n hn w hw).trans (le_of_eq ?_)
        rw [pow_add]; ring
    have hts := tsum_of_norm_bounded
      ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left (E_nw * (binQ χ₀) ^ k)).hasSum
      htail_bd
    refine hts.trans (le_of_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
    dsimp [E_nw]; ring
  have hZp_step : ∀ n ≥ i,
      sineStepC D.K_seq n (toC2 (sineOrbit D.K_seq D.z₀ n) + Z_p n) =
        toC2 (sineOrbit D.K_seq D.z₀ (n + 1)) + Z_p (n + 1) := by
    intro n hn
    set M_n := sineDerivMat D.K_seq n (sineOrbit D.K_seq D.z₀ n)
    have hfin_step : ∀ k : ℕ,
        matAppC M_n (picardFin D.K_seq D.z₀ D.Y (k + 2) n w) +
          sineNonlin D.K_seq D.z₀ n (picardFin D.K_seq D.z₀ D.Y (k + 1) n w) =
        picardFin D.K_seq D.z₀ D.Y (k + 2) (n + 1) w +
          matAppC (sineDerivProd D.K_seq D.z₀ (n + 1) *
              sl2Inv (sineDerivProd D.K_seq D.z₀ ((n + 1) + (k + 1) + 1)))
            (sineNonlin D.K_seq D.z₀ ((n + 1) + (k + 1))
              (picardFin D.K_seq D.z₀ D.Y (k + 1) ((n + 1) + (k + 1)) w)) := by
      intro k
      have hlin_sub : ∀ u v : ℂ × ℂ, matAppC M_n (u - v) = matAppC M_n u - matAppC M_n v := by
        intro u v; ext <;> simp [matAppC] <;> ring
      have hlin_sum : ∀ (s : Finset ℕ) (g : ℕ → ℂ × ℂ),
          matAppC M_n (∑ m ∈ s, g m) = ∑ m ∈ s, matAppC M_n (g m) := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp [matAppC]
        | cons a s ha ihs =>
          rw [Finset.sum_cons, Finset.sum_cons, ← ihs]
          ext <;> simp [matAppC] <;> ring
      have hP_succ : M_n * sineDerivProd D.K_seq D.z₀ n =
          sineDerivProd D.K_seq D.z₀ (n + 1) := rfl
      have hlin_Y : matAppC M_n (w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y)) =
          w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ (n + 1)) D.Y) := by
        have h1 : matApp M_n (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y) =
            matApp (sineDerivProd D.K_seq D.z₀ (n + 1)) D.Y := by
          rw [← matApp_mul, hP_succ]
        rw [← h1]
        ext <;> simp [matAppC, matApp, toC2] <;> ring
      conv_lhs => rw [picardFin, hlin_sub, hlin_Y, hlin_sum, Finset.sum_range_succ']
      have h0_id : matAppC M_n
          (matAppC (sineDerivProd D.K_seq D.z₀ n *
              sl2Inv (sineDerivProd D.K_seq D.z₀ (n + 0 + 1)))
            (sineNonlin D.K_seq D.z₀ (n + 0) (picardFin D.K_seq D.z₀ D.Y (k + 1) (n + 0) w))) =
          sineNonlin D.K_seq D.z₀ n (picardFin D.K_seq D.z₀ D.Y (k + 1) n w) := by
        simp only [Nat.add_zero]
        rw [← matAppC_mul, ← Matrix.mul_assoc, hP_succ,
          mul_sl2Inv (det_sineDerivProd D.K_seq D.z₀ (n + 1))]
        ext <;> simp [matAppC]
      have hm_id : ∀ m : ℕ, matAppC M_n
          (matAppC (sineDerivProd D.K_seq D.z₀ n *
              sl2Inv (sineDerivProd D.K_seq D.z₀ (n + (m + 1) + 1)))
            (sineNonlin D.K_seq D.z₀ (n + (m + 1))
              (picardFin D.K_seq D.z₀ D.Y (k + 1) (n + (m + 1)) w))) =
          matAppC (sineDerivProd D.K_seq D.z₀ (n + 1) *
              sl2Inv (sineDerivProd D.K_seq D.z₀ ((n + 1) + m + 1)))
            (sineNonlin D.K_seq D.z₀ ((n + 1) + m)
              (picardFin D.K_seq D.z₀ D.Y (k + 1) ((n + 1) + m) w)) := fun m => by
        have ha1 : n + (m + 1) = (n + 1) + m := by omega
        rw [ha1, ← matAppC_mul, ← Matrix.mul_assoc, hP_succ]
      rw [h0_id]
      simp_rw [hm_id]
      conv_rhs => rw [picardFin, Finset.sum_range_succ]
      abel
    have ht_n := (hZp_spec n hn).1
    have ht_n1 := (hZp_spec (n + 1) (le_trans hn (Nat.le_succ n))).1
    have hlhs_lim : Tendsto (fun k : ℕ =>
        matAppC M_n (picardFin D.K_seq D.z₀ D.Y (k + 2) n w) +
          sineNonlin D.K_seq D.z₀ n (picardFin D.K_seq D.z₀ D.Y (k + 1) n w))
        atTop (𝓝 (matAppC M_n (Z_p n) + sineNonlin D.K_seq D.z₀ n (Z_p n))) := by
      have h1 := ((matAppCLM M_n).continuous.tendsto (Z_p n)).comp
        (ht_n.comp (tendsto_add_atTop_nat 2))
      have hnl_cont : Continuous (sineNonlin D.K_seq D.z₀ n) := by
        unfold sineNonlin sinRem; fun_prop
      have h2 := (hnl_cont.tendsto (Z_p n)).comp (ht_n.comp (tendsto_add_atTop_nat 1))
      exact h1.add h2
    have hbnd_zero : Tendsto (fun k : ℕ =>
        matAppC (sineDerivProd D.K_seq D.z₀ (n + 1) *
            sl2Inv (sineDerivProd D.K_seq D.z₀ ((n + 1) + (k + 1) + 1)))
          (sineNonlin D.K_seq D.z₀ ((n + 1) + (k + 1))
            (picardFin D.K_seq D.z₀ D.Y (k + 1) ((n + 1) + (k + 1)) w)))
        atTop (𝓝 0) := by
      let C_b := 4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 *
        Real.exp ((1001 / 1000) * χ₀) * ‖w‖ ^ 2 *
        Real.exp (-(1996 / 1000) * χ₀ * ((n + 1 : ℕ) : ℝ))
      have hbd_k : ∀ k : ℕ, ‖matAppC (sineDerivProd D.K_seq D.z₀ (n + 1) *
            sl2Inv (sineDerivProd D.K_seq D.z₀ ((n + 1) + (k + 1) + 1)))
          (sineNonlin D.K_seq D.z₀ ((n + 1) + (k + 1))
            (picardFin D.K_seq D.z₀ D.Y (k + 1) ((n + 1) + (k + 1)) w))‖ ≤
          C_b * (Real.exp (-(997 / 1000) * χ₀)) ^ (k + 1) := by
        intro k
        have hnk : i ≤ (n + 1) + (k + 1) := le_trans hn (by omega)
        obtain ⟨hb1, ho1, _⟩ := hpk_bd (k + 1) ((n + 1) + (k + 1)) hnk w hw
        have hsq : ‖picardFin D.K_seq D.z₀ D.Y (k + 1) ((n + 1) + (k + 1)) w‖ ^ 2 ≤
            (2 * K_f * ‖w‖ *
              Real.exp (-(999 / 1000) * χ₀ * (((n + 1) + (k + 1) : ℕ) : ℝ))) ^ 2 := by
          rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) hb1
        have hnl : ‖sineNonlin D.K_seq D.z₀ ((n + 1) + (k + 1))
              (picardFin D.K_seq D.z₀ D.Y (k + 1) ((n + 1) + (k + 1)) w)‖ ≤
            binCNl A_hi d_max *
              (2 * K_f * ‖w‖ *
                Real.exp (-(999 / 1000) * χ₀ * (((n + 1) + (k + 1) : ℕ) : ℝ))) ^ 2 :=
          (norm_sineNonlin_le hK_bd hKm_nn D.z₀ ((n + 1) + (k + 1)) ho1).trans
            (mul_le_mul_of_nonneg_left hsq hCNl_pos.le)
        have hex : Real.exp ((1001 / 1000) * χ₀ *
                ((((n + 1) + (k + 1) + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) +
              (2 / 1000) * χ₀ * ((n + 1 : ℕ) : ℝ)) *
            (Real.exp (-(999 / 1000) * χ₀ * (((n + 1) + (k + 1) : ℕ) : ℝ)) *
              Real.exp (-(999 / 1000) * χ₀ * (((n + 1) + (k + 1) : ℕ) : ℝ))) =
            Real.exp ((1001 / 1000) * χ₀) *
              Real.exp (-(1996 / 1000) * χ₀ * ((n + 1 : ℕ) : ℝ)) *
              (Real.exp (-(997 / 1000) * χ₀)) ^ (k + 1) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul,
            ← Real.exp_add, ← Real.exp_add]
          congr 1; push_cast; ring
        refine (hTb (Nat.le_add_right (n + 1) (k + 1 + 1)) _).trans ?_
        refine (mul_le_mul_of_nonneg_left hnl (by positivity)).trans (le_of_eq ?_)
        dsimp [C_b]
        linear_combination (4 * binCT K_B K_f * binCNl A_hi d_max * K_f ^ 2 * ‖w‖ ^ 2) * hex
      have hg_zero : Tendsto (fun k : ℕ =>
          C_b * (Real.exp (-(997 / 1000) * χ₀)) ^ (k + 1)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) hrat_m).comp
          (tendsto_add_atTop_nat 1)).const_mul C_b
      exact squeeze_zero_norm hbd_k hg_zero
    have hrhs_lim : Tendsto (fun k : ℕ =>
        picardFin D.K_seq D.z₀ D.Y (k + 2) (n + 1) w +
          matAppC (sineDerivProd D.K_seq D.z₀ (n + 1) *
              sl2Inv (sineDerivProd D.K_seq D.z₀ ((n + 1) + (k + 1) + 1)))
            (sineNonlin D.K_seq D.z₀ ((n + 1) + (k + 1))
              (picardFin D.K_seq D.z₀ D.Y (k + 1) ((n + 1) + (k + 1)) w)))
        atTop (𝓝 (Z_p (n + 1) + 0)) :=
      (ht_n1.comp (tendsto_add_atTop_nat 2)).add hbnd_zero
    simp_rw [← hfin_step] at hrhs_lim
    rw [add_zero] at hrhs_lim
    have heq_step := tendsto_nhds_unique hlhs_lim hrhs_lim
    rw [sineStepC_centered, add_assoc, heq_step]
  let Z_t : ℕ → ℂ × ℂ := fun n => D.Γ_C (n : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ n)
  have hZt_step : ∀ n : ℕ,
      sineStepC D.K_seq n (toC2 (sineOrbit D.K_seq D.z₀ n) + Z_t n) =
        toC2 (sineOrbit D.K_seq D.z₀ (n + 1)) + Z_t (n + 1) := fun n => by
    dsimp [Z_t]
    rw [add_sub_cancel, ← D.Γ_C_step (n : ℤ) w]
    abel
  set m_w : ℕ := ⌈‖w‖⌉₊
  have hw_mw : w ∈ ball (0 : ℂ) ((m_w : ℝ) + 2) := by
    rw [mem_ball, dist_zero_right]; linarith [Nat.le_ceil ‖w‖]
  have h1_mw : (1 : ℝ) ≤ (m_w : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m_w]
  have hZt_late : ∀ n ≥ D.radAnchor m_w,
      Z_t n = D.Z_lim n w ∧
      ‖Z_t n - w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y)‖ ≤
        D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) ∧
      ‖Z_t n‖ ≤ ((m_w : ℝ) + 2) * K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) +
        D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) := by
    intro n hn
    have hcut_mw : D.cutoff ((m_w : ℝ) + 2) h1_mw ≤ n :=
      le_trans (D.cutoff_le_radAnchor m_w) hn
    have hΓeq : D.Γ_C (n : ℤ) w = toC2 (sineOrbit D.K_seq D.z₀ n) + D.Z_lim n w := by
      rw [D.Γ_C_eq_anchorCurve m_w (n : ℤ) hw_mw]
      exact D.anchorCurve_nat_ge h1_mw (D.cutoff_le_radAnchor m_w) hn hw_mw
    have hZeq : Z_t n = D.Z_lim n w := by dsimp [Z_t]; rw [hΓeq]; abel
    have hrem : ‖Z_t n - w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y)‖ ≤
        D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) := by
      rw [hZeq]
      exact D.norm_Z_lim_sub_linear_le h1_mw hcut_mw hw_mw
    refine ⟨hZeq, hrem, ?_⟩
    have hlin_n : ‖w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y)‖ ≤
        ((m_w : ℝ) + 2) * K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) := by
      rw [norm_smul]
      have hw_le_m : ‖w‖ ≤ (m_w : ℝ) + 2 := le_of_lt (by simpa using hw_mw)
      calc ‖w‖ * ‖toC2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y)‖
          ≤ ((m_w : ℝ) + 2) * (K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) :=
            mul_le_mul hw_le_m ((norm_toC2_le_eucNorm2 _).trans (hY n))
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have htri := norm_add_le
      (Z_t n - w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y))
      (w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y))
    have hEq_z : (Z_t n - w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y)) +
        w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y) = Z_t n := sub_add_cancel _ _
    rw [hEq_z] at htri
    linarith
  set C_w0 : ℝ := ((m_w : ℝ) + 2) * (2 * K_f) + D.opConst + 1
  have hCw0_pos : 0 < C_w0 := by have := D.opConst_nonneg; dsimp [C_w0]; positivity
  have hZt_95 : ∀ n ≥ D.radAnchor m_w,
      ‖Z_t n‖ ≤ C_w0 * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) := by
    intro n hn
    have h1 := (hZt_late n hn).2.2
    have hex1 : Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) ≤
        Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by have := mul_nonneg hχ₀.le (Nat.cast_nonneg n); linarith)
    have hex2 : Real.exp (-(194 / 100) * D.χ * (n : ℝ)) ≤
        Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have : (950 / 1000) * χ₀ ≤ (194 / 100) * D.χ := by linarith
      nlinarith
    refine h1.trans ?_
    calc ((m_w : ℝ) + 2) * K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) +
          D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ))
        ≤ ((m_w : ℝ) + 2) * K_f * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) +
            D.opConst * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hex1 (by positivity))
            (mul_le_mul_of_nonneg_left hex2 D.opConst_nonneg)
      _ ≤ C_w0 * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) := by
          rw [← add_mul]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          dsimp [C_w0]; nlinarith [Nat.cast_nonneg (α := ℝ) m_w]
  have hZp_95 : ∀ n ≥ i,
      ‖Z_p n‖ ≤ C_w0 * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) := by
    intro n hn
    have hw_le_m : ‖w‖ ≤ (m_w : ℝ) + 2 := le_of_lt (by simpa using hw_mw)
    have hex1 : Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) ≤
        Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by have := mul_nonneg hχ₀.le (Nat.cast_nonneg n); linarith)
    calc ‖Z_p n‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) :=
          (hZp_spec n hn).2.2.1
      _ ≤ 2 * K_f * ((m_w : ℝ) + 2) * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw_le_m (by positivity)) hex1
            (Real.exp_nonneg _) (by positivity)
      _ ≤ C_w0 * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          have := D.opConst_nonneg; dsimp [C_w0]; linarith
  set S_89 : ℝ := (1 - Real.exp (-(899 / 1000) * χ₀))⁻¹
  have hrat_89 : Real.exp (-(899 / 1000) * χ₀) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  set C_lip : ℝ := binCT K_B K_f * binCNl A_hi d_max * C_w0 *
    Real.exp ((1001 / 1000) * χ₀) * S_89
  have hlim_N1 : Tendsto (fun n : ℕ => C_w0 * Real.exp (-((950 / 1000) * χ₀) * (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (950 / 1000) * χ₀) (by linarith)).const_mul C_w0
  have hlim_N2 : Tendsto (fun n : ℕ => C_lip * Real.exp (-((948 / 1000) * χ₀) * (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (948 / 1000) * χ₀) (by linarith)).const_mul C_lip
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hlim_N1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hlim_N2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hN₁' : ∀ n ≥ N₁, C_w0 * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) < 1 := fun n hn => by
    simpa [neg_mul] using hN₁ n hn
  have hN₂' : ∀ n ≥ N₂, C_lip * Real.exp (-(948 / 1000) * χ₀ * (n : ℝ)) < 1 / 2 := fun n hn => by
    simpa [neg_mul] using hN₂ n hn
  set N₀ : ℕ := max (max l (D.radAnchor m_w)) (max N₁ N₂)
  have htel_Δ : ∀ n ≥ i, ∀ K : ℕ,
      Z_p n - Z_t n =
        matAppC (sineDerivProd D.K_seq D.z₀ n *
            sl2Inv (sineDerivProd D.K_seq D.z₀ (n + K)))
          (Z_p (n + K) - Z_t (n + K)) -
        ∑ m ∈ Finset.range K,
          matAppC (sineDerivProd D.K_seq D.z₀ n *
              sl2Inv (sineDerivProd D.K_seq D.z₀ (n + m + 1)))
            (sineNonlin D.K_seq D.z₀ (n + m) (Z_p (n + m)) -
              sineNonlin D.K_seq D.z₀ (n + m) (Z_t (n + m))) := by
    intro n hn K
    induction K with
    | zero =>
      simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, sub_zero,
        mul_sl2Inv (det_sineDerivProd D.K_seq D.z₀ n)]
      ext <;> simp [matAppC]
    | succ K ihK =>
      rw [ihK, Finset.sum_range_succ]
      set s := n + K
      have hs_ge_i : i ≤ s := le_trans hn (Nat.le_add_right n K)
      have h1 := hZp_step s hs_ge_i
      have h2 := hZt_step s
      rw [sineStepC_centered] at h1 h2
      have hstep_s : Z_p (s + 1) - Z_t (s + 1) =
          matAppC (sineDerivMat D.K_seq s (sineOrbit D.K_seq D.z₀ s)) (Z_p s - Z_t s) +
            (sineNonlin D.K_seq D.z₀ s (Z_p s) - sineNonlin D.K_seq D.z₀ s (Z_t s)) := by
        have ha : Z_p (s + 1) =
            matAppC (sineDerivMat D.K_seq s (sineOrbit D.K_seq D.z₀ s)) (Z_p s) +
              sineNonlin D.K_seq D.z₀ s (Z_p s) := by
          have := congrArg (fun u => u - toC2 (sineOrbit D.K_seq D.z₀ (s + 1))) h1.symm
          rw [add_sub_cancel_left] at this; rw [this]; abel
        have hb : Z_t (s + 1) =
            matAppC (sineDerivMat D.K_seq s (sineOrbit D.K_seq D.z₀ s)) (Z_t s) +
              sineNonlin D.K_seq D.z₀ s (Z_t s) := by
          have := congrArg (fun u => u - toC2 (sineOrbit D.K_seq D.z₀ (s + 1))) h2.symm
          rw [add_sub_cancel_left] at this; rw [this]; abel
        have hlin_sub : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℂ × ℂ),
            matAppC M (u - v) = matAppC M u - matAppC M v := by
          intro M u v; ext <;> simp [matAppC] <;> ring
        rw [ha, hb, hlin_sub _ (Z_p s) (Z_t s)]; abel
      have hmul_id : (sineDerivProd D.K_seq D.z₀ n *
            sl2Inv (sineDerivProd D.K_seq D.z₀ (s + 1))) *
          sineDerivMat D.K_seq s (sineOrbit D.K_seq D.z₀ s) =
          sineDerivProd D.K_seq D.z₀ n * sl2Inv (sineDerivProd D.K_seq D.z₀ s) := by
        have hP_s : sineDerivProd D.K_seq D.z₀ (s + 1) =
            sineDerivMat D.K_seq s (sineOrbit D.K_seq D.z₀ s) *
              sineDerivProd D.K_seq D.z₀ s := rfl
        have hsl2_mul : ∀ A_m B_m : Matrix (Fin 2) (Fin 2) ℝ,
            sl2Inv (A_m * B_m) = sl2Inv B_m * sl2Inv A_m := by
          intro A_m B_m
          ext a b
          rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
            rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
            simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        rw [hP_s, hsl2_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          sl2Inv_mul (det_sineDerivMat D.K_seq s _), Matrix.mul_one]
      have hlin_add : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℂ × ℂ),
          matAppC M (u + v) = matAppC M u + matAppC M v := by
        intro M u v; ext <;> simp [matAppC] <;> ring
      have hidx_s : n + (K + 1) = s + 1 := by omega
      rw [hidx_s, hstep_s, hlin_add, ← matAppC_mul, hmul_id]
      abel
  have hterm_K_zero : ∀ n ≥ N₀,
      Tendsto (fun K : ℕ =>
        ‖matAppC (sineDerivProd D.K_seq D.z₀ n *
            sl2Inv (sineDerivProd D.K_seq D.z₀ (n + K)))
          (Z_p (n + K) - Z_t (n + K))‖) atTop (𝓝 0) := by
    intro n hn
    let C_n := binCT K_B K_f * Real.exp ((2 / 1000) * χ₀ * (n : ℝ)) *
      (binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 + D.opConst)
    have hbd : ∀ K : ℕ, ‖matAppC (sineDerivProd D.K_seq D.z₀ n *
          sl2Inv (sineDerivProd D.K_seq D.z₀ (n + K)))
        (Z_p (n + K) - Z_t (n + K))‖ ≤
        C_n * Real.exp (-(935 / 1000) * χ₀ * (K : ℝ)) := by
      intro K
      have hnK_i : i ≤ n + K := le_trans hl
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_trans hn (Nat.le_add_right n K)))
      have hnK_r : D.radAnchor m_w ≤ n + K :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
          (le_trans hn (Nat.le_add_right n K))
      have hrem_p := (hZp_spec (n + K) hnK_i).2.2.2.1
      have hrem_t := (hZt_late (n + K) hnK_r).2.1
      have hcancel : Z_p (n + K) - Z_t (n + K) =
          (Z_p (n + K) - w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ (n + K)) D.Y)) -
            (Z_t (n + K) - w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ (n + K)) D.Y)) := by
        abel
      have hex1 : Real.exp (-(1996 / 1000) * χ₀ * ((n + K : ℕ) : ℝ)) ≤
          Real.exp (-(1936 / 1000) * χ₀ * (K : ℝ)) := by
        apply Real.exp_le_exp.mpr; push_cast
        have := mul_nonneg hχ₀.le (Nat.cast_nonneg n)
        have := mul_nonneg hχ₀.le (Nat.cast_nonneg K)
        linarith
      have hex2 : Real.exp (-(194 / 100) * D.χ * ((n + K : ℕ) : ℝ)) ≤
          Real.exp (-(1936 / 1000) * χ₀ * (K : ℝ)) := by
        apply Real.exp_le_exp.mpr; push_cast
        have hnK0 : (0 : ℝ) ≤ (n : ℝ) + (K : ℝ) := by positivity
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h1 : (1936 / 1000) * χ₀ ≤ (194 / 100) * D.χ := by linarith
        nlinarith
      have hΔ_bd : ‖Z_p (n + K) - Z_t (n + K)‖ ≤
          (binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 + D.opConst) *
            Real.exp (-(1936 / 1000) * χ₀ * (K : ℝ)) := by
        rw [hcancel]
        calc ‖_ - _‖ ≤ binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 *
                Real.exp (-(1996 / 1000) * χ₀ * ((n + K : ℕ) : ℝ)) +
              D.opConst * Real.exp (-(194 / 100) * D.χ * ((n + K : ℕ) : ℝ)) :=
            (norm_sub_le _ _).trans (add_le_add hrem_p hrem_t)
          _ ≤ binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 *
                Real.exp (-(1936 / 1000) * χ₀ * (K : ℝ)) +
              D.opConst * Real.exp (-(1936 / 1000) * χ₀ * (K : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hex1 (by positivity))
              (mul_le_mul_of_nonneg_left hex2 D.opConst_nonneg)
          _ = _ := by ring
      have hex3 : Real.exp ((1001 / 1000) * χ₀ * (((n + K : ℕ) : ℝ) - (n : ℝ)) +
            (2 / 1000) * χ₀ * (n : ℝ)) *
          Real.exp (-(1936 / 1000) * χ₀ * (K : ℝ)) =
          Real.exp ((2 / 1000) * χ₀ * (n : ℝ)) *
            Real.exp (-(935 / 1000) * χ₀ * (K : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      refine (hTb (Nat.le_add_right n K) _).trans ?_
      refine (mul_le_mul_of_nonneg_left hΔ_bd (by positivity)).trans (le_of_eq ?_)
      dsimp [C_n]
      linear_combination
        (binCT K_B K_f * (binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 + D.opConst)) * hex3
    have hzero : Tendsto (fun K : ℕ => C_n * Real.exp (-(935 / 1000) * χ₀ * (K : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_nat (c := (935 / 1000) * χ₀) (by linarith)).const_mul C_n
    exact squeeze_zero (fun _ => norm_nonneg _) hbd hzero
  have hcontract : ∀ r : ℕ, ∀ n ≥ N₀,
      ‖Z_p n - Z_t n‖ ≤ (1 / 2 : ℝ) ^ r * (2 * C_w0) *
        Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) := by
    intro r
    induction r with
    | zero =>
      intro n hn
      have hn_i : i ≤ n := le_trans hl
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
      have hn_r : D.radAnchor m_w ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      calc ‖Z_p n - Z_t n‖ ≤ ‖Z_p n‖ + ‖Z_t n‖ := norm_sub_le _ _
        _ ≤ C_w0 * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) +
            C_w0 * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) :=
          add_le_add (hZp_95 n hn_i) (hZt_95 n hn_r)
        _ = _ := by ring
    | succ r ihr =>
      intro n hn
      have hn_i : i ≤ n := le_trans hl
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
      set B_r := (1 / 2 : ℝ) ^ r * (2 * C_w0)
      have hK_le : ∀ K : ℕ, ‖Z_p n - Z_t n‖ ≤
          ‖matAppC (sineDerivProd D.K_seq D.z₀ n *
              sl2Inv (sineDerivProd D.K_seq D.z₀ (n + K)))
            (Z_p (n + K) - Z_t (n + K))‖ +
          (1 / 2 : ℝ) * B_r * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) := by
        intro K
        rw [htel_Δ n hn_i K]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sum_le _ _).trans ?_
        have hterm_m : ∀ m ∈ Finset.range K,
            ‖matAppC (sineDerivProd D.K_seq D.z₀ n *
                sl2Inv (sineDerivProd D.K_seq D.z₀ (n + m + 1)))
              (sineNonlin D.K_seq D.z₀ (n + m) (Z_p (n + m)) -
                sineNonlin D.K_seq D.z₀ (n + m) (Z_t (n + m)))‖ ≤
            (binCT K_B K_f * binCNl A_hi d_max * C_w0 *
              Real.exp ((1001 / 1000) * χ₀) * B_r *
              Real.exp (-(948 / 1000) * χ₀ * (n : ℝ)) *
              Real.exp (-(950 / 1000) * χ₀ * (n : ℝ))) *
              (Real.exp (-(899 / 1000) * χ₀)) ^ m := by
          intro m _
          have hnm : N₀ ≤ n + m := le_trans hn (Nat.le_add_right n m)
          have hnm_i : i ≤ n + m := le_trans hn_i (Nat.le_add_right n m)
          have hnm_r : D.radAnchor m_w ≤ n + m :=
            le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnm
          have hnm_N1 : N₁ ≤ n + m :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnm
          have hp_bd := hZp_95 (n + m) hnm_i
          have ht_bd := hZt_95 (n + m) hnm_r
          have hp_1 : ‖Z_p (n + m)‖ ≤ 1 := hp_bd.trans (le_of_lt (hN₁' (n + m) hnm_N1))
          have ht_1 : ‖Z_t (n + m)‖ ≤ 1 := ht_bd.trans (le_of_lt (hN₁' (n + m) hnm_N1))
          have hih_m := ihr (n + m) hnm
          have hnl : ‖sineNonlin D.K_seq D.z₀ (n + m) (Z_p (n + m)) -
                sineNonlin D.K_seq D.z₀ (n + m) (Z_t (n + m))‖ ≤
              binCNl A_hi d_max *
                (C_w0 * Real.exp (-(950 / 1000) * χ₀ * ((n + m : ℕ) : ℝ))) *
                (B_r * Real.exp (-(950 / 1000) * χ₀ * ((n + m : ℕ) : ℝ))) :=
            (norm_sineNonlin_sub_le hK_bd hKm_nn D.z₀ (n + m) hp_1 ht_1).trans
              (mul_le_mul
                (mul_le_mul_of_nonneg_left (max_le hp_bd ht_bd) hCNl_pos.le)
                hih_m (norm_nonneg _) (by positivity))
          have hex : Real.exp ((1001 / 1000) * χ₀ * (((n + m + 1 : ℕ) : ℝ) - (n : ℝ)) +
                (2 / 1000) * χ₀ * (n : ℝ)) *
              (Real.exp (-(950 / 1000) * χ₀ * ((n + m : ℕ) : ℝ)) *
                Real.exp (-(950 / 1000) * χ₀ * ((n + m : ℕ) : ℝ))) =
              Real.exp ((1001 / 1000) * χ₀) *
                Real.exp (-(948 / 1000) * χ₀ * (n : ℝ)) *
                Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)) *
                (Real.exp (-(899 / 1000) * χ₀)) ^ m := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul,
              ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; push_cast; ring
          refine (hTb (Nat.le_add_right n (m + 1)) _).trans ?_
          refine (mul_le_mul_of_nonneg_left hnl (by positivity)).trans (le_of_eq ?_)
          linear_combination
            (binCT K_B K_f * binCNl A_hi d_max * C_w0 * B_r) * hex
        refine (Finset.sum_le_sum hterm_m).trans ?_
        rw [← Finset.mul_sum]
        have hgeom : ∑ m ∈ Finset.range K, (Real.exp (-(899 / 1000) * χ₀)) ^ m ≤ S_89 := by
          dsimp [S_89]
          rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat_89]
          exact Summable.sum_le_tsum (Finset.range K)
            (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)
            (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat_89)
        have hn_N2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
        have hclip_le : C_lip * Real.exp (-(948 / 1000) * χ₀ * (n : ℝ)) ≤ 1 / 2 :=
          le_of_lt (hN₂' n hn_N2)
        calc (binCT K_B K_f * binCNl A_hi d_max * C_w0 *
                Real.exp ((1001 / 1000) * χ₀) * B_r *
                Real.exp (-(948 / 1000) * χ₀ * (n : ℝ)) *
                Real.exp (-(950 / 1000) * χ₀ * (n : ℝ))) *
              ∑ m ∈ Finset.range K, (Real.exp (-(899 / 1000) * χ₀)) ^ m
            ≤ (binCT K_B K_f * binCNl A_hi d_max * C_w0 *
                Real.exp ((1001 / 1000) * χ₀) * B_r *
                Real.exp (-(948 / 1000) * χ₀ * (n : ℝ)) *
                Real.exp (-(950 / 1000) * χ₀ * (n : ℝ))) * S_89 :=
              mul_le_mul_of_nonneg_left hgeom (by dsimp [B_r]; positivity)
          _ = (C_lip * Real.exp (-(948 / 1000) * χ₀ * (n : ℝ))) *
                (B_r * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ))) := by dsimp [C_lip]; ring
          _ ≤ (1 / 2 : ℝ) * (B_r * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hclip_le (by dsimp [B_r]; positivity)
          _ = _ := by ring
      have hlim_rhs : Tendsto (fun K : ℕ =>
          ‖matAppC (sineDerivProd D.K_seq D.z₀ n *
              sl2Inv (sineDerivProd D.K_seq D.z₀ (n + K)))
            (Z_p (n + K) - Z_t (n + K))‖ +
          (1 / 2 : ℝ) * B_r * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)))
          atTop (𝓝 (0 + (1 / 2 : ℝ) * B_r * Real.exp (-(950 / 1000) * χ₀ * (n : ℝ)))) :=
        (hterm_K_zero n hn).add tendsto_const_nhds
      have hle := ge_of_tendsto' hlim_rhs hK_le
      rw [zero_add] at hle
      exact hle.trans (le_of_eq (by dsimp [B_r]; rw [pow_succ]; ring))
  have heq_N0 : Z_p N₀ = Z_t N₀ := by
    have h0 : ‖Z_p N₀ - Z_t N₀‖ ≤ 0 := by
      have ht : Tendsto (fun r : ℕ => (1 / 2 : ℝ) ^ r * (2 * C_w0) *
          Real.exp (-(950 / 1000) * χ₀ * (N₀ : ℝ))) atTop (𝓝 0) := by
        simpa [mul_assoc] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_const
            ((2 * C_w0) * Real.exp (-(950 / 1000) * χ₀ * (N₀ : ℝ)))
      exact ge_of_tendsto' ht (fun r => hcontract r N₀ le_rfl)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hback_eq : ∀ s ≤ N₀ - i, Z_p (N₀ - s) = Z_t (N₀ - s) := by
    intro s
    induction s with
    | zero => intro _; simpa using heq_N0
    | succ s ihs =>
      intro hs_le
      have hi_le_N0 : i ≤ N₀ := le_trans hl (le_trans (le_max_left _ _) (le_max_left _ _))
      have hsucc_eq : N₀ - (s + 1) + 1 = N₀ - s := by omega
      have hprev := ihs (by omega)
      have hstep1 := hZp_step (N₀ - (s + 1)) (by omega)
      have hstep2 := hZt_step (N₀ - (s + 1))
      rw [hsucc_eq, hprev] at hstep1
      rw [hsucc_eq] at hstep2
      have hinj : toC2 (sineOrbit D.K_seq D.z₀ (N₀ - (s + 1))) + Z_p (N₀ - (s + 1)) =
          toC2 (sineOrbit D.K_seq D.z₀ (N₀ - (s + 1))) + Z_t (N₀ - (s + 1)) := by
        have := congrArg (sineStepInvC D.K_seq ((N₀ - (s + 1) : ℕ) : ℤ))
          (hstep1.trans hstep2.symm)
        simpa only [sineStepInvC_step] using this
      exact add_left_cancel hinj
  have hl_le_N0 : l ≤ N₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hsub : N₀ - (N₀ - l) = l := Nat.sub_sub_self hl_le_N0
  have heq_l : Z_p l = Z_t l := by
    rw [← hsub]
    exact hback_eq (N₀ - l) (Nat.sub_le_sub_left hl N₀)
  obtain ⟨_, h1, h2, h3, h4⟩ := hZp_spec l hl
  rw [heq_l] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, fun k => ⟨(hpk_bd k l hl w hw).2.1, h4 k⟩⟩

/-- Uniform single-curve Picard convergence, linear & quadratic remainder bounds on growing balls
`ball 0 (4 * exp (0.80 * χ₀ * i))` (`i ≥ binCutoff`), and finite-approximant convergence
`posFin → D.Γ`, `velFin → deriv (D.Γ)`. -/
lemma uniform_bin_single_curve {A : ℝ} {d : SineSchedule} {z : Fin d.period × RadianTorus}
    {z_lift E Y : ℝ × ℝ} {χ d₀ K_B K_f A_hi d_max χ₀ R : ℝ}
    (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (hd₀ : d₀ ≠ 0) (hd₀_hi : |d₀| ≤ K_B)
    (hχ₀ : 0 < χ₀) (hχ_lo : (999 / 1000) * χ₀ ≤ χ)
    (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hR : 0 < R) (hd_bd : ∀ n : ℕ, |d.entry (z.1.val + (n : ℤ)).natAbs| ≤ d_max)
    (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A d z.1.val) z_lift n) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A d z.1.val) z_lift n) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) :
    let D := mkRegularOrbitData hA_pos hd₀ hz hreg hbr
    let i_cut := binCutoff K_B K_f A_hi d_max χ₀ R
    (∀ i ≥ i_cut, ∀ l ≥ i, ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
      let Z_l := D.Γ_C (l : ℤ) w - toC2 (sineOrbit D.K_seq z_lift l)
      ‖Z_l‖ ≤ 1 ∧
      ‖Z_l‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ∧
      ‖Z_l - w • toC2 (matApp (sineDerivProd D.K_seq z_lift l) Y)‖ ≤
        binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) ∧
      ∀ k : ℕ,
        ‖picardFin D.K_seq z_lift Y k l w - Z_l‖ ≤
          2 * K_f * (1 - binQ χ₀)⁻¹ * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) *
            (binQ χ₀) ^ k) ∧
    (∀ i_ref ≥ i_cut, ∀ j ≤ i_ref, ∀ t ∈ Icc (-(R + 1)) (R + 1),
      Tendsto (fun k => posFin D.K_seq z_lift Y i_ref k j t) atTop (𝓝 (D.Γ (j : ℤ) t)) ∧
      Tendsto (fun k => velFin D.K_seq z_lift Y i_ref k j t) atTop
        (𝓝 (deriv (D.Γ (j : ℤ)) t))) := by
  set D := mkRegularOrbitData hA_pos hd₀ hz hreg hbr
  set i_cut := binCutoff K_B K_f A_hi d_max χ₀ R
  have hK_bd : ∀ j : ℕ, |D.K_seq j| ≤ A_hi * d_max := fun j => by
    change |A * d.entry (z.1.val + (j : ℤ)).natAbs| ≤ A_hi * d_max
    rw [abs_mul, abs_of_pos hA_pos]
    exact mul_le_mul hA_hi (hd_bd j) (abs_nonneg _) (by linarith)
  have hKm_nn : 0 ≤ A_hi * d_max := by positivity
  obtain ⟨_, hT_back⟩ := norm_transfer_bin_le hχ₀ hKf hd₀ hbr hE hY
  have hTb : ∀ {a b : ℕ}, a ≤ b → ∀ v : ℂ × ℂ,
      ‖matAppC (sineDerivProd D.K_seq D.z₀ a * sl2Inv (sineDerivProd D.K_seq D.z₀ b)) v‖ ≤
        binCT K_B K_f * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) +
          (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖ := by
    intro a b hab v
    refine (hT_back hab v).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    dsimp [binCT]
    have : 0 ≤ K_f ^ 2 := sq_nonneg K_f
    nlinarith
  have hpart1 : ∀ i ≥ i_cut, ∀ l ≥ i,
      ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
      let Z_l := D.Γ_C (l : ℤ) w - toC2 (sineOrbit D.K_seq z_lift l)
      ‖Z_l‖ ≤ 1 ∧
      ‖Z_l‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ∧
      ‖Z_l - w • toC2 (matApp (sineDerivProd D.K_seq z_lift l) Y)‖ ≤
        binCQuad K_B K_f A_hi d_max χ₀ * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) ∧
      ∀ k : ℕ,
        ‖picardFin D.K_seq z_lift Y k l w‖ ≤ 1 ∧
        ‖picardFin D.K_seq z_lift Y k l w - Z_l‖ ≤
          2 * K_f * (1 - binQ χ₀)⁻¹ * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) *
            (binQ χ₀) ^ k := by
    intro i hi l hl w hw
    obtain ⟨_, hB1_i, hCq_i⟩ := binCutoff_spec hχ₀ hKB hKf hAhi hd1 hR hi
    exact picardFin_limit_eq_Γ_C D hχ₀ hχ_lo hKB hKf hAhi hd1 hK_bd hY hTb hB1_i hCq_i hl hw
  refine ⟨fun i hi l hl w hw => ?_, fun i_ref hi_ref j hj t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hpart1 i hi l hl w hw
    exact ⟨h1, h2, h3, fun k => (h4 k).2⟩
  have hq_pos : 0 < binQ χ₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq_lt1 : binQ χ₀ < 1 :=
    max_lt (by norm_num) (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨hR3_cut, _, _⟩ := binCutoff_spec hχ₀ hKB hKf hAhi hd1 hR hi_ref
  set R_cut := Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))
  have ht_abs : |t| ≤ R + 1 := abs_le.mpr ht
  have hw1_le : ‖(t : ℂ)‖ ≤ R + 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hw1_ball : (t : ℂ) ∈ ball (0 : ℂ) (4 * R_cut) := by
    rw [mem_ball, dist_zero_right]
    have : 1 ≤ R_cut := by linarith
    linarith
  have hw2_le : ∀ k : ℕ, ‖((t + ((k + 1 : ℝ))⁻¹ : ℝ) : ℂ)‖ ≤ R + 2 := fun k => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hinv_le1 : ((k + 1 : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
    have hinv_nn : 0 ≤ ((k + 1 : ℝ))⁻¹ := by positivity
    calc |t + ((k + 1 : ℝ))⁻¹| ≤ |t| + |((k + 1 : ℝ))⁻¹| := abs_add_le _ _
      _ = |t| + ((k + 1 : ℝ))⁻¹ := by rw [abs_of_nonneg hinv_nn]
      _ ≤ (R + 1) + 1 := add_le_add ht_abs hinv_le1
      _ = R + 2 := by ring
  have hw2_ball : ∀ k : ℕ, ((t + ((k + 1 : ℝ))⁻¹ : ℝ) : ℂ) ∈ ball (0 : ℂ) (4 * R_cut) :=
    fun k => by
      rw [mem_ball, dist_zero_right]
      have : 1 ≤ R_cut := by linarith
      linarith [hw2_le k]
  set q_bin := binQ χ₀
  set L_p := pullbackLipConst (A_hi * d_max) (i_ref - j)
  set C_g := L_p * (2 * K_f * (1 - q_bin)⁻¹ * (R + 2))
  have hgamma_err : ∀ (w : ℂ) (k : ℕ), ‖w‖ ≤ R + 2 → w ∈ ball (0 : ℂ) (4 * R_cut) →
      ‖gammaFin D.K_seq z_lift Y i_ref k j w - D.Γ_C (j : ℤ) w‖ ≤ C_g * q_bin ^ k := by
    intro w k hw_r hw_b
    obtain ⟨hZ1, _, _, hZ_pic⟩ := hpart1 i_ref hi_ref i_ref le_rfl w hw_b
    obtain ⟨hPk1, hPk_err⟩ := hZ_pic k
    set z_cut := sineOrbit D.K_seq z_lift i_ref
    set u := D.Γ_C (i_ref : ℤ) w
    set u_k := toC2 z_cut + picardFin D.K_seq z_lift Y k i_ref w
    have hu_im : |u.1.im| ≤ 1 ∧ |u.2.im| ≤ 1 := by
      have heq1 : u.1.im = (u - toC2 z_cut).1.im := by simp [toC2]
      have heq2 : u.2.im = (u - toC2 z_cut).2.im := by simp [toC2]
      rw [heq1, heq2]
      exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans hZ1,
        ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans hZ1⟩
    have huk_im : |u_k.1.im| ≤ 1 ∧ |u_k.2.im| ≤ 1 := by
      have heq1 : u_k.1.im = (picardFin D.K_seq z_lift Y k i_ref w).1.im := by simp [u_k, toC2]
      have heq2 : u_k.2.im = (picardFin D.K_seq z_lift Y k i_ref w).2.im := by simp [u_k, toC2]
      rw [heq1, heq2]
      exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans hPk1,
        ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans hPk1⟩
    let c_seq : ℤ → ℝ := fun m => d.entry (z.1.val + m).natAbs
    have hpull := (pullbackInvC_strip_lip (c_seq := c_seq) hd1 hAhi hd_bd
      hA_pos.le hA_hi hA_pos.le hA_hi j (i_ref - j) hu_im huk_im).2.2
    have hpull_u : pullbackInvC D.K_seq j (i_ref - j) u = D.Γ_C (j : ℤ) w := by
      have hadd : j + (i_ref - j) = i_ref := Nat.add_sub_of_le hj
      have := pullbackInvC_Γ_C D j (i_ref - j) w
      rw [hadd] at this
      exact this
    have hK_eq : (fun m : ℤ => A * c_seq m) = D.K_seq := rfl
    rw [hK_eq, hpull_u, sub_self, abs_zero, mul_zero, zero_add] at hpull
    have hgf_eq : gammaFin D.K_seq z_lift Y i_ref k j w =
        pullbackInvC D.K_seq j (i_ref - j) u_k := rfl
    rw [← hgf_eq] at hpull
    have hu_diff : u_k - u = picardFin D.K_seq z_lift Y k i_ref w -
        (D.Γ_C (i_ref : ℤ) w - toC2 z_cut) := by
      dsimp [u_k, u]; abel
    rw [hu_diff] at hpull
    have hexp_le1 : Real.exp (-(999 / 1000) * χ₀ * (i_ref : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := mul_nonneg hχ₀.le (Nat.cast_nonneg i_ref); linarith)
    have herr_cut : ‖picardFin D.K_seq z_lift Y k i_ref w - (D.Γ_C (i_ref : ℤ) w - toC2 z_cut)‖ ≤
        (2 * K_f * (1 - q_bin)⁻¹ * (R + 2)) * q_bin ^ k := by
      refine hPk_err.trans ?_
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq_pos.le k)
      have h1mq_pos : 0 < (1 - q_bin)⁻¹ := inv_pos.mpr (sub_pos.mpr hq_lt1)
      calc 2 * K_f * (1 - q_bin)⁻¹ * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (i_ref : ℝ))
          ≤ 2 * K_f * (1 - q_bin)⁻¹ * (R + 2) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_r (by positivity)) hexp_le1
              (Real.exp_nonneg _) (by positivity)
        _ = _ := by ring
    have hLp_nn : 0 ≤ L_p := le_trans zero_le_one (pullbackLipConst_ge_one hKm_nn (i_ref - j))
    refine hpull.trans ?_
    calc L_p * ‖picardFin D.K_seq z_lift Y k i_ref w - (D.Γ_C (i_ref : ℤ) w - toC2 z_cut)‖
        ≤ L_p * ((2 * K_f * (1 - q_bin)⁻¹ * (R + 2)) * q_bin ^ k) :=
          mul_le_mul_of_nonneg_left herr_cut hLp_nn
      _ = C_g * q_bin ^ k := by dsimp [C_g]; ring
  have hre2_norm : ∀ v : ℂ × ℂ, ‖re2 v‖ ≤ ‖v‖ := fun v => by
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le ((Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm v.1).trans (le_max_left _ _))
      ((Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm v.2).trans (le_max_right _ _))
  have hpos_tend : Tendsto (fun k => posFin D.K_seq z_lift Y i_ref k j t)
      atTop (𝓝 (D.Γ (j : ℤ) t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ k : ℕ, ‖posFin D.K_seq z_lift Y i_ref k j t - D.Γ (j : ℤ) t‖ ≤
        C_g * q_bin ^ k := fun k => by
      have hre_sub : posFin D.K_seq z_lift Y i_ref k j t - D.Γ (j : ℤ) t =
          re2 (gammaFin D.K_seq z_lift Y i_ref k j (t : ℂ) - D.Γ_C (j : ℤ) (t : ℂ)) := by
        ext <;> simp [posFin, RegularOrbitData.Γ, re2]
      rw [hre_sub]
      exact (hre2_norm _).trans (hgamma_err (t : ℂ) k hw1_le hw1_ball)
    have hzero : Tendsto (fun k : ℕ => C_g * q_bin ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).const_mul C_g
    exact squeeze_zero (fun _ => norm_nonneg _) hbd hzero
  have hvel_tend : Tendsto (fun k => velFin D.K_seq z_lift Y i_ref k j t)
      atTop (𝓝 (deriv (D.Γ (j : ℤ)) t)) := by
    have hkq_zero : Tendsto (fun k : ℕ => ((k + 1 : ℝ)) * q_bin ^ k) atTop (𝓝 0) := by
      set δ : ℝ := (1 - q_bin) / (2 * q_bin)
      have hδ_pos : 0 < δ := by
        have : 0 < 1 - q_bin := sub_pos.mpr hq_lt1
        dsimp [δ]; positivity
      have hbern : ∀ k : ℕ, 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ]
          have h1 : (1 + (k : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
            mul_le_mul_of_nonneg_right ihk (by positivity)
          have h2 : 1 + ((k + 1 : ℕ) : ℝ) * δ ≤ (1 + (k : ℝ) * δ) * (1 + δ) := by
            push_cast
            have : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
            nlinarith
          exact h2.trans h1
      set r_mid : ℝ := (1 + q_bin) / 2
      have hr_nn : 0 ≤ r_mid := by dsimp [r_mid]; positivity
      have hr_lt1 : r_mid < 1 := by dsimp [r_mid]; linarith
      have hqr_eq : (1 + δ) * q_bin = r_mid := by
        dsimp [δ, r_mid]; field_simp [hq_pos.ne']; ring
      have hbd_kq : ∀ k : ℕ, ((k + 1 : ℝ)) * q_bin ^ k ≤
          ((1 + δ) / δ) * r_mid ^ k := fun k => by
        have hk1 : ((k + 1 : ℝ)) * δ ≤ (1 + δ) * (1 + δ) ^ k := by
          have hb := hbern k
          have : 1 ≤ (1 + δ) ^ k := one_le_pow₀ (by linarith)
          nlinarith
        have hk2 : ((k + 1 : ℝ)) ≤ ((1 + δ) / δ) * (1 + δ) ^ k := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]; linarith
        calc ((k + 1 : ℝ)) * q_bin ^ k
            ≤ (((1 + δ) / δ) * (1 + δ) ^ k) * q_bin ^ k :=
              mul_le_mul_of_nonneg_right hk2 (pow_nonneg hq_pos.le k)
          _ = ((1 + δ) / δ) * ((1 + δ) ^ k * q_bin ^ k) := by ring
          _ = ((1 + δ) / δ) * ((1 + δ) * q_bin) ^ k := by rw [← mul_pow]
          _ = ((1 + δ) / δ) * r_mid ^ k := by rw [hqr_eq]
      have hr_zero : Tendsto (fun k : ℕ => ((1 + δ) / δ) * r_mid ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).const_mul ((1 + δ) / δ)
      exact squeeze_zero (fun k => by positivity) hbd_kq hr_zero
    let sec : ℕ → ℝ × ℝ := fun k =>
      ((k + 1 : ℝ)) • (D.Γ (j : ℤ) (t + ((k + 1 : ℝ))⁻¹) - D.Γ (j : ℤ) t)
    have hvel_sub_sec : Tendsto (fun k => velFin D.K_seq z_lift Y i_ref k j t - sec k)
        atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      have hbd : ∀ k : ℕ, ‖velFin D.K_seq z_lift Y i_ref k j t - sec k‖ ≤
          2 * C_g * (((k + 1 : ℝ)) * q_bin ^ k) := fun k => by
        set w2 := ((t + ((k + 1 : ℝ))⁻¹ : ℝ) : ℂ)
        have hEq : velFin D.K_seq z_lift Y i_ref k j t - sec k =
            ((k + 1 : ℝ)) • re2
              ((gammaFin D.K_seq z_lift Y i_ref k j w2 - D.Γ_C (j : ℤ) w2) -
                (gammaFin D.K_seq z_lift Y i_ref k j (t : ℂ) - D.Γ_C (j : ℤ) (t : ℂ))) := by
          ext <;> simp [velFin, sec, RegularOrbitData.Γ, re2, w2] <;> ring
        rw [hEq, norm_smul, Real.norm_of_nonneg (by positivity)]
        have herr2 := hgamma_err w2 k (hw2_le k) (hw2_ball k)
        have herr1 := hgamma_err (t : ℂ) k hw1_le hw1_ball
        have hsum_err : ‖re2 ((gammaFin D.K_seq z_lift Y i_ref k j w2 - D.Γ_C (j : ℤ) w2) -
              (gammaFin D.K_seq z_lift Y i_ref k j (t : ℂ) - D.Γ_C (j : ℤ) (t : ℂ)))‖ ≤
            2 * C_g * q_bin ^ k := by
          refine (hre2_norm _).trans ((norm_sub_le _ _).trans ?_)
          linarith
        calc ((k + 1 : ℝ)) * ‖re2 _‖
            ≤ ((k + 1 : ℝ)) * (2 * C_g * q_bin ^ k) :=
              mul_le_mul_of_nonneg_left hsum_err (by positivity)
          _ = _ := by ring
      have hzero : Tendsto (fun k : ℕ => 2 * C_g * (((k + 1 : ℝ)) * q_bin ^ k)) atTop (𝓝 0) := by
        simpa using hkq_zero.const_mul (2 * C_g)
      exact squeeze_zero (fun _ => norm_nonneg _) hbd hzero
    have hsec_tend : Tendsto sec atTop (𝓝 (deriv (D.Γ (j : ℤ)) t)) := by
      have hd : HasDerivAt (D.Γ (j : ℤ)) (deriv (D.Γ (j : ℤ)) t) t :=
        (D.analytic_Γ (j : ℤ) t (mem_univ t)).differentiableAt.hasDerivAt
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hd
      rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      have hinv_zero : Tendsto (fun k : ℕ => ((k + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
        refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k => ?_
        rw [one_div]
      filter_upwards [hinv_zero.eventually (hd (half_pos hε))] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hk_pos : 0 < (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hEq : sec k - deriv (D.Γ (j : ℤ)) t =
          ((k + 1 : ℝ)) • (D.Γ (j : ℤ) (t + ((k + 1 : ℝ))⁻¹) - D.Γ (j : ℤ) t -
            ((k + 1 : ℝ))⁻¹ • deriv (D.Γ (j : ℤ)) t) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul]
      rw [hEq, norm_smul, Real.norm_of_nonneg hk_pos.le]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)] at hk
      have h1 : ((k + 1 : ℝ)) * ‖D.Γ (j : ℤ) (t + ((k + 1 : ℝ))⁻¹) - D.Γ (j : ℤ) t -
            ((k + 1 : ℝ))⁻¹ • deriv (D.Γ (j : ℤ)) t‖ ≤
          ((k + 1 : ℝ)) * ((ε / 2) * ((k + 1 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hk hk_pos.le
      have h2 : ((k + 1 : ℝ)) * ((ε / 2) * ((k + 1 : ℝ))⁻¹) = ε / 2 := by
        field_simp [hk_pos.ne']
      linarith
    have hsum := hvel_sub_sec.add hsec_tend
    rw [zero_add] at hsum
    exact hsum.congr fun k => by abel
  exact ⟨hpos_tend, hvel_tend⟩

/-! ### 5d. Pointwise cubic+ `Z3` backward recurrence, second-jet step, and single-curve `Z3` bound -/

/-- Exact pointwise algebraic backward step for the cubic+ displacement remainder
`Z3_l = Z_l - w • toC2 Y_l - w ^ 2 • toC2 w̃_l` whenever `z_{l+1} + Z_{l+1} = sineStepC K_l (z_l + Z_l)`,
`Y_{l+1} = M_l Y_l`, and `w̃_{l+1} = M_l w̃_l + (-(1/2) K_l sin(z_l.1) (Y_l.1)^2, 0)` (reused both for
canonical curves in Section 5 and projectively normalized curves in Section 7!). -/
lemma Z3_backward_step_eq (K_seq : ℤ → ℝ) (z₀ : ℝ × ℝ) (l : ℕ)
    {Y_l Y_next w2_l w2_next : ℝ × ℝ} {Z_l Z_next : ℂ × ℂ} (w : ℂ)
    (hZ_step : toC2 (sineOrbit K_seq z₀ (l + 1)) + Z_next =
      sineStepC K_seq (l : ℤ) (toC2 (sineOrbit K_seq z₀ l) + Z_l))
    (hY_step : Y_next = matApp (sineDerivMat K_seq (l : ℤ) (sineOrbit K_seq z₀ l)) Y_l)
    (hw2_step : w2_next = matApp (sineDerivMat K_seq (l : ℤ) (sineOrbit K_seq z₀ l)) w2_l +
      (-(1 / 2 : ℝ) * K_seq (l : ℤ) * Real.sin (sineOrbit K_seq z₀ l).1 * (Y_l.1) ^ 2, 0)) :
    let M_l := sineDerivMat K_seq (l : ℤ) (sineOrbit K_seq z₀ l)
    let Z3_l := Z_l - w • toC2 Y_l - w ^ 2 • toC2 w2_l
    let Z3_next := Z_next - w • toC2 Y_next - w ^ 2 • toC2 w2_next
    Z3_l = matAppC (sl2Inv M_l) Z3_next +
      ((0 : ℂ), (K_seq (l : ℤ) : ℂ) *
        (sinRem3 (sineOrbit K_seq z₀ l).1 Z_next.2 -
          ((1 / 2 : ℂ) * Complex.sin ((sineOrbit K_seq z₀ l).1 : ℂ)) *
            (Z_next.2 ^ 2 - (w * (Y_next.2 : ℂ)) ^ 2))) := by
  have hinv : toC2 (sineOrbit K_seq z₀ l) + Z_l =
      sineStepInvC K_seq (l : ℤ) (toC2 (sineOrbit K_seq z₀ (l + 1)) + Z_next) := by
    have := congrArg (sineStepInvC K_seq (l : ℤ)) hZ_step.symm
    simpa only [sineStepInvC_step] using this
  have hZl_eq : Z_l = sineStepInvC K_seq (l : ℤ)
      (toC2 (sineOrbit K_seq z₀ (l + 1)) + Z_next) - toC2 (sineOrbit K_seq z₀ l) := by
    rw [← hinv]; abel
  set z_l := sineOrbit K_seq z₀ l
  have hz_next : sineOrbit K_seq z₀ (l + 1) = sineStepR K_seq (l : ℤ) z_l := rfl
  intro M_l Z3_l Z3_next
  dsimp [Z3_l, Z3_next, M_l]
  rw [hZl_eq, hz_next, hY_step, hw2_step]
  apply Prod.ext
  · simp [sineStepInvC, sineStepR, matAppC, sl2Inv, sineDerivMat, matApp, toC2]
    try ring
  · simp only [sineStepInvC, sineStepR, matAppC, sl2Inv, sineDerivMat, matApp, toC2, sinRem3,
      sinRem, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.fst_add,
      Prod.fst_sub, Prod.smul_fst,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_pow, Complex.ofReal_sin, Complex.ofReal_cos]
    ring

/-- Forward recurrence and uniform exponential decay bound for the second-order real Taylor jet
`w̃_l = (1/2) • (Γ_l''(0))` of any analytic family `Γ_r l : ℝ → ℝ × ℝ` lifted to `Z_c l : ℂ → ℂ × ℂ`
on `ball 0 1` satisfying `Γ_r (l + 1) = sineStepR K_l ∘ Γ_r l`. -/
lemma second_jet_step_and_bound {K_seq : ℤ → ℝ} {z₀ Y : ℝ × ℝ}
    {K_max C_q χ₀ : ℝ} {i_cut : ℕ}
    (hχ₀ : 0 < χ₀) (_hKm : 1 ≤ K_max) (hCq : 0 ≤ C_q)
    (_hK_bd : ∀ l : ℕ, |K_seq (l : ℤ)| ≤ K_max)
    (_hY_bd : ∀ l : ℕ, norm2 (matApp (sineDerivProd K_seq z₀ l) Y) ≤
      K_max * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    {Γ_r : ℕ → ℝ → ℝ × ℝ} {Z_c : ℕ → ℂ → ℂ × ℂ}
    (hZc_diff : ∀ l : ℕ, DifferentiableOn ℂ (Z_c l) (ball (0 : ℂ) 1))
    (hZc_real : ∀ l : ℕ, ∀ s ∈ Ioo (-1 : ℝ) 1,
      toC2 (Γ_r l s) = toC2 (sineOrbit K_seq z₀ l) + Z_c l (s : ℂ))
    (hΓ_zero : ∀ l : ℕ, Γ_r l 0 = sineOrbit K_seq z₀ l)
    (hΓ_vel : ∀ l : ℕ, deriv (Γ_r l) 0 = matApp (sineDerivProd K_seq z₀ l) Y)
    (hΓ_step : ∀ l : ℕ, ∀ s : ℝ, Γ_r (l + 1) s = sineStepR K_seq (l : ℤ) (Γ_r l s))
    (hZc_quad : ∀ l ≥ i_cut, ∀ w ∈ ball (0 : ℂ) 1,
      ‖Z_c l w - w • toC2 (matApp (sineDerivProd K_seq z₀ l) Y)‖ ≤
        C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) :
    let w2 : ℕ → ℝ × ℝ := fun l =>
      ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (Γ_r l s).1) 0,
        (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (Γ_r l s).2) 0)
    (∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat K_seq (l : ℤ) (sineOrbit K_seq z₀ l)) (w2 l) +
        (-(1 / 2 : ℝ) * K_seq (l : ℤ) * Real.sin (sineOrbit K_seq z₀ l).1 *
          ((matApp (sineDerivProd K_seq z₀ l) Y).1) ^ 2, 0)) ∧
    (∀ l ≥ i_cut, norm2 (w2 l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) ∧
    Tendsto (fun l : ℕ => norm2 (w2 l)) atTop (𝓝 0) := by
  intro w2
  -- First, for every `l : ℕ`, `(Γ_r l ·).1` and `(Γ_r l ·).2` are `ContDiffOn ℝ ⊤` on `Ioo (-1) 1`!
  have hholo_coord : ∀ l : ℕ,
      let F1 : ℂ → ℂ := fun w => ((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l w).1
      let F2 : ℂ → ℂ := fun w => ((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l w).2
      (∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k F1) (ball (0 : ℂ) 1) ∧
        (∀ s ∈ Ioo (-1 : ℝ) 1, (iteratedDeriv k F1 (s : ℂ)).im = 0) ∧
        (∀ s ∈ Ioo (-1 : ℝ) 1, iteratedDeriv k (fun u => (Γ_r l u).1) s =
          (iteratedDeriv k F1 (s : ℂ)).re)) ∧
      (∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k F2) (ball (0 : ℂ) 1) ∧
        (∀ s ∈ Ioo (-1 : ℝ) 1, (iteratedDeriv k F2 (s : ℂ)).im = 0) ∧
        (∀ s ∈ Ioo (-1 : ℝ) 1, iteratedDeriv k (fun u => (Γ_r l u).2) s =
          (iteratedDeriv k F2 (s : ℂ)).re)) := by
    intro l
    have hF1_d : DifferentiableOn ℂ (fun w => ((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l w).1)
        (ball (0 : ℂ) 1) :=
      (differentiableOn_const _).add
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn (hZc_diff l))
    have hF2_d : DifferentiableOn ℂ (fun w => ((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l w).2)
        (ball (0 : ℂ) 1) :=
      (differentiableOn_const _).add
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn (hZc_diff l))
    have h01 : (0 : ℝ) - 1 = -1 ∧ (0 : ℝ) + 1 = 1 := ⟨by ring, by ring⟩
    have hIoo : Ioo ((0 : ℝ) - 1) ((0 : ℝ) + 1) = Ioo (-1 : ℝ) 1 := by rw [h01.1, h01.2]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have h := iteratedDeriv_real_of_holo
        (F := fun w => ((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l w).1)
        (f := fun u => (Γ_r l u).1) (t₀ := 0) (δ := 1) one_pos hF1_d
        (fun s hs => by
          rw [hIoo] at hs
          have := congrArg (fun u => u.1.im) (hZc_real l s hs).symm
          simpa [toC2] using this)
        (fun s hs => by
          rw [hIoo] at hs
          have := congrArg (fun u => u.1.re) (hZc_real l s hs)
          simpa [toC2] using this) k
      rw [hIoo] at h
      exact h
    · have h := iteratedDeriv_real_of_holo
        (F := fun w => ((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l w).2)
        (f := fun u => (Γ_r l u).2) (t₀ := 0) (δ := 1) one_pos hF2_d
        (fun s hs => by
          rw [hIoo] at hs
          have := congrArg (fun u => u.2.im) (hZc_real l s hs).symm
          simpa [toC2] using this)
        (fun s hs => by
          rw [hIoo] at hs
          have := congrArg (fun u => u.2.re) (hZc_real l s hs)
          simpa [toC2] using this) k
      rw [hIoo] at h
      exact h
  -- Step 1: Forward recurrence for `w2 l`
  have hw2_rec : ∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat K_seq (l : ℤ) (sineOrbit K_seq z₀ l)) (w2 l) +
        (-(1 / 2 : ℝ) * K_seq (l : ℤ) * Real.sin (sineOrbit K_seq z₀ l).1 *
          ((matApp (sineDerivProd K_seq z₀ l) Y).1) ^ 2, 0) := by
    intro l
    let q : ℝ → ℝ := fun s => (Γ_r l s).1
    let p : ℝ → ℝ := fun s => (Γ_r l s).2
    -- Differentiability of `q, p, deriv q, deriv p` on `Ioo (-1) 1`!
    have hdiff_iter : ∀ k : ℕ, ∀ s ∈ Ioo (-1 : ℝ) 1,
        DifferentiableAt ℝ (iteratedDeriv k q) s ∧ DifferentiableAt ℝ (iteratedDeriv k p) s := by
      intro k s hs
      have hs_ball : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hs
      obtain ⟨h1, h2⟩ := hholo_coord l
      have hd1C := ((h1 k).1.differentiableAt (isOpen_ball.mem_nhds hs_ball)).hasDerivAt
      have hd2C := ((h2 k).1.differentiableAt (isOpen_ball.mem_nhds hs_ball)).hasDerivAt
      have hd1R : HasDerivAt (fun u : ℝ => (iteratedDeriv k
            (fun w => ((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l w).1) (u : ℂ)).re)
          (deriv (iteratedDeriv k
            (fun w => ((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l w).1)) (s : ℂ)).re s := by
        have hc : HasDerivAt (fun u : ℝ => iteratedDeriv k
            (fun w => ((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l w).1) (u : ℂ))
            (deriv (iteratedDeriv k
              (fun w => ((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l w).1)) (s : ℂ)) s := by
          rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hd1C ⊢
          intro ε hε
          have hlim : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) :=
            Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)
          filter_upwards [hlim.eventually (hd1C hε)] with h hh
          have hcast : ((s + h : ℝ) : ℂ) = (s : ℂ) + (h : ℂ) := by push_cast; rfl
          rw [hcast]; simpa [Complex.coe_smul] using hh
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc
      have hd2R : HasDerivAt (fun u : ℝ => (iteratedDeriv k
            (fun w => ((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l w).2) (u : ℂ)).re)
          (deriv (iteratedDeriv k
            (fun w => ((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l w).2)) (s : ℂ)).re s := by
        have hc : HasDerivAt (fun u : ℝ => iteratedDeriv k
            (fun w => ((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l w).2) (u : ℂ))
            (deriv (iteratedDeriv k
              (fun w => ((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l w).2)) (s : ℂ)) s := by
          rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hd2C ⊢
          intro ε hε
          have hlim : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) :=
            Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)
          filter_upwards [hlim.eventually (hd2C hε)] with h hh
          have hcast : ((s + h : ℝ) : ℂ) = (s : ℂ) + (h : ℂ) := by push_cast; rfl
          rw [hcast]; simpa [Complex.coe_smul] using hh
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc
      have hev1 : iteratedDeriv k q =ᶠ[𝓝 s] fun u : ℝ =>
          (iteratedDeriv k (fun w => ((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l w).1) (u : ℂ)).re := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
        exact (h1 k).2.2 u hu
      have hev2 : iteratedDeriv k p =ᶠ[𝓝 s] fun u : ℝ =>
          (iteratedDeriv k (fun w => ((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l w).2) (u : ℂ)).re := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
        exact (h2 k).2.2 u hu
      exact ⟨(hd1R.congr_of_eventuallyEq hev1).differentiableAt,
        (hd2R.congr_of_eventuallyEq hev2).differentiableAt⟩
    have h0_in : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hq0 : q 0 = (sineOrbit K_seq z₀ l).1 := congrArg Prod.fst (hΓ_zero l)
    have hdq0 : deriv q 0 = (matApp (sineDerivProd K_seq z₀ l) Y).1 := by
      have hpair : HasDerivAt (Γ_r l) (deriv q 0, deriv p 0) 0 :=
        ((hdiff_iter 0 0 h0_in).1.hasDerivAt).prodMk ((hdiff_iter 0 0 h0_in).2.hasDerivAt)
      rw [← hΓ_vel l, hpair.deriv]
    have hq_next : (fun s => (Γ_r (l + 1) s).1) =
        fun s => 2 * q s + K_seq (l : ℤ) * Real.sin (q s) - p s := by
      funext s; simp [hΓ_step l s, sineStepR, q, p]
    have hp_next : (fun s => (Γ_r (l + 1) s).2) = q := by
      funext s; simp [hΓ_step l s, sineStepR, q]
    have hd1_eq : ∀ s ∈ Ioo (-1 : ℝ) 1,
        deriv (fun u => 2 * q u + K_seq (l : ℤ) * Real.sin (q u) - p u) s =
          (2 + K_seq (l : ℤ) * Real.cos (q s)) * deriv q s - deriv p s := by
      intro s hs
      have hqd : HasDerivAt q (deriv q s) s := (hdiff_iter 0 s hs).1.hasDerivAt
      have hpd : HasDerivAt p (deriv p s) s := (hdiff_iter 0 s hs).2.hasDerivAt
      have hsin : HasDerivAt (fun u => Real.sin (q u)) (Real.cos (q s) * deriv q s) s :=
        (Real.hasDerivAt_sin (q s)).comp s hqd
      have htot : HasDerivAt (fun u => 2 * q u + K_seq (l : ℤ) * Real.sin (q u) - p u)
          (2 * deriv q s + K_seq (l : ℤ) * (Real.cos (q s) * deriv q s) - deriv p s) s :=
        ((hqd.const_mul 2).add (hsin.const_mul (K_seq (l : ℤ)))).sub hpd
      rw [htot.deriv]; ring
    have hd2_1 : iteratedDeriv 2 (fun s => (Γ_r (l + 1) s).1) 0 =
        (2 + K_seq (l : ℤ) * Real.cos (q 0)) * iteratedDeriv 2 q 0 - iteratedDeriv 2 p 0 -
          K_seq (l : ℤ) * Real.sin (q 0) * (deriv q 0) ^ 2 := by
      rw [hq_next, iteratedDeriv_succ, iteratedDeriv_one]
      have hev : deriv (fun u => 2 * q u + K_seq (l : ℤ) * Real.sin (q u) - p u) =ᶠ[𝓝 0]
          fun s => (2 + K_seq (l : ℤ) * Real.cos (q s)) * deriv q s - deriv p s := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_in] with s hs using hd1_eq s hs
      have hqd0 : HasDerivAt q (deriv q 0) 0 := (hdiff_iter 0 0 h0_in).1.hasDerivAt
      have hdqd0 : HasDerivAt (deriv q) (iteratedDeriv 2 q 0) 0 := by
        rw [iteratedDeriv_succ]
        simpa only [iteratedDeriv_one] using (hdiff_iter 1 0 h0_in).1.hasDerivAt
      have hdpd0 : HasDerivAt (deriv p) (iteratedDeriv 2 p 0) 0 := by
        rw [iteratedDeriv_succ]
        simpa only [iteratedDeriv_one] using (hdiff_iter 1 0 h0_in).2.hasDerivAt
      have hcos0 : HasDerivAt (fun s => 2 + K_seq (l : ℤ) * Real.cos (q s))
          (0 + K_seq (l : ℤ) * (-Real.sin (q 0) * deriv q 0)) 0 :=
        (hasDerivAt_const 0 (2 : ℝ)).add
          (((Real.hasDerivAt_cos (q 0)).comp 0 hqd0).const_mul (K_seq (l : ℤ)))
      have hprod0 : HasDerivAt
          (fun s => (2 + K_seq (l : ℤ) * Real.cos (q s)) * deriv q s - deriv p s)
          ((0 + K_seq (l : ℤ) * (-Real.sin (q 0) * deriv q 0)) * deriv q 0 +
            (2 + K_seq (l : ℤ) * Real.cos (q 0)) * iteratedDeriv 2 q 0 - iteratedDeriv 2 p 0) 0 :=
        (hcos0.mul hdqd0).sub hdpd0
      rw [(hprod0.congr_of_eventuallyEq hev).deriv]
      ring
    have hd2_2 : iteratedDeriv 2 (fun s => (Γ_r (l + 1) s).2) 0 = iteratedDeriv 2 q 0 := by
      rw [hp_next]
    dsimp [w2]
    rw [hd2_1, hd2_2, hq0, hdq0]
    apply Prod.ext <;> (simp [matApp, sineDerivMat, q, p]; try ring)
  -- Step 2: Cauchy bound `norm2 (w2 l) ≤ 100 * C_q * exp (-1.996 * χ₀ * l)` for `l ≥ i_cut`
  have hw2_bd : ∀ l ≥ i_cut,
      norm2 (w2 l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by
    intro l hl
    set M_l := C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))
    have hMl_nn : 0 ≤ M_l := by dsimp [M_l]; positivity
    let f_l : ℂ → ℂ × ℂ := fun w => Z_c l w - w • toC2 (matApp (sineDerivProd K_seq z₀ l) Y)
    have hfl_d : DifferentiableOn ℂ f_l (ball (0 : ℂ) 1) :=
      (hZc_diff l).sub (differentiableOn_id.smul_const _)
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) (1 - (2 : ℝ) * (1 / 10)) := by
      rw [mem_ball, dist_zero_right]; norm_num
    -- Relate `iteratedDeriv 2 (Γ_r l ·).1 0` and `.2 0` to `iteratedDeriv 2 f_l 0`!
    set Y_l := matApp (sineDerivProd K_seq z₀ l) Y
    have h01 : (0 : ℝ) - 1 = -1 ∧ (0 : ℝ) + 1 = 1 := ⟨by ring, by ring⟩
    have hf1_d : DifferentiableOn ℂ (fun w => (f_l w).1) (ball (0 : ℂ) 1) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hfl_d
    have hf2_d : DifferentiableOn ℂ (fun w => (f_l w).2) (ball (0 : ℂ) 1) :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hfl_d
    let r1 : ℝ → ℝ := fun s => (Γ_r l s).1 - (sineOrbit K_seq z₀ l).1 - s * Y_l.1
    let r2 : ℝ → ℝ := fun s => (Γ_r l s).2 - (sineOrbit K_seq z₀ l).2 - s * Y_l.2
    have hr1_eq : ∀ s ∈ Ioo (-1 : ℝ) 1, ((f_l (s : ℂ)).1).im = 0 ∧ r1 s = ((f_l (s : ℂ)).1).re := by
      intro s hs
      have hz := congrArg Prod.fst (hZc_real l s hs)
      dsimp [f_l, r1, Y_l, toC2] at hz ⊢
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      simp at hre him ⊢
      exact ⟨by linarith, by linarith⟩
    have hr2_eq : ∀ s ∈ Ioo (-1 : ℝ) 1, ((f_l (s : ℂ)).2).im = 0 ∧ r2 s = ((f_l (s : ℂ)).2).re := by
      intro s hs
      have hz := congrArg Prod.snd (hZc_real l s hs)
      dsimp [f_l, r2, Y_l, toC2] at hz ⊢
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      simp at hre him ⊢
      exact ⟨by linarith, by linarith⟩
    have hit1 := (iteratedDeriv_real_of_holo (t₀ := 0) (δ := 1) one_pos hf1_d
      (fun s hs => (hr1_eq s (by simpa [h01.1, h01.2] using hs)).1)
      (fun s hs => (hr1_eq s (by simpa [h01.1, h01.2] using hs)).2) 2).2.2
      0 ⟨by norm_num, by norm_num⟩
    have hit2 := (iteratedDeriv_real_of_holo (t₀ := 0) (δ := 1) one_pos hf2_d
      (fun s hs => (hr2_eq s (by simpa [h01.1, h01.2] using hs)).1)
      (fun s hs => (hr2_eq s (by simpa [h01.1, h01.2] using hs)).2) 2).2.2
      0 ⟨by norm_num, by norm_num⟩
    -- Notice `iteratedDeriv 2 r1 0 = iteratedDeriv 2 (Γ_r l ·).1 0` because subtracting `c₀ + c₁ s` kills 2nd deriv!
    have hr1_d2 : iteratedDeriv 2 r1 0 = iteratedDeriv 2 (fun s => (Γ_r l s).1) 0 := by
      obtain ⟨h1, _⟩ := hholo_coord l
      have h0_in : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      -- Both `r1` and `(Γ_r l ·).1` have first derivative differing by constant `- Y_l.1` near `0`!
      have hd1_diff : ∀ s ∈ Ioo (-1 : ℝ) 1,
          deriv r1 s = deriv (fun u => (Γ_r l u).1) s - Y_l.1 := by
        intro s hs
        have hs_b : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hs
        have hdC := ((h1 0).1.differentiableAt (isOpen_ball.mem_nhds hs_b)).hasDerivAt
        have hdR : HasDerivAt (fun u : ℝ =>
              (((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l (u : ℂ)).1).re)
            (deriv (fun w => ((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l w).1) (s : ℂ)).re s := by
          have hc : HasDerivAt (fun u : ℝ => ((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l (u : ℂ)).1)
              (deriv (fun w => ((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l w).1) (s : ℂ)) s := by
            rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hdC ⊢
            intro ε hε
            have hlim : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) :=
              Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)
            filter_upwards [hlim.eventually (hdC hε)] with h hh
            have hcast : ((s + h : ℝ) : ℂ) = (s : ℂ) + (h : ℂ) := by push_cast; rfl
            rw [hcast]; simpa [Complex.coe_smul] using hh
          exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc
        have hev : (fun u => (Γ_r l u).1) =ᶠ[𝓝 s] fun u : ℝ =>
            (((sineOrbit K_seq z₀ l).1 : ℂ) + (Z_c l (u : ℂ)).1).re := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu using (h1 0).2.2 u hu
        have hda1 := hdR.congr_of_eventuallyEq hev
        have hlin : HasDerivAt (fun u : ℝ => u * Y_l.1) (1 * Y_l.1) s :=
          (hasDerivAt_id s).mul_const Y_l.1
        rw [one_mul] at hlin
        have hr1_da : HasDerivAt r1 (deriv (fun u => (Γ_r l u).1) s - Y_l.1) s := by
          rw [hda1.deriv]
          exact (hda1.sub_const (sineOrbit K_seq z₀ l).1).sub hlin
        exact hr1_da.deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      have hev_d : deriv r1 =ᶠ[𝓝 0] fun s => deriv (fun u => (Γ_r l u).1) s - Y_l.1 := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_in] with s hs using hd1_diff s hs
      rw [hev_d.deriv_eq, deriv_sub_const]
    have hr2_d2 : iteratedDeriv 2 r2 0 = iteratedDeriv 2 (fun s => (Γ_r l s).2) 0 := by
      obtain ⟨_, h2⟩ := hholo_coord l
      have h0_in : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hd1_diff : ∀ s ∈ Ioo (-1 : ℝ) 1,
          deriv r2 s = deriv (fun u => (Γ_r l u).2) s - Y_l.2 := by
        intro s hs
        have hs_b : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hs
        have hdC := ((h2 0).1.differentiableAt (isOpen_ball.mem_nhds hs_b)).hasDerivAt
        have hdR : HasDerivAt (fun u : ℝ =>
              (((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l (u : ℂ)).2).re)
            (deriv (fun w => ((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l w).2) (s : ℂ)).re s := by
          have hc : HasDerivAt (fun u : ℝ => ((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l (u : ℂ)).2)
              (deriv (fun w => ((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l w).2) (s : ℂ)) s := by
            rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hdC ⊢
            intro ε hε
            have hlim : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) :=
              Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)
            filter_upwards [hlim.eventually (hdC hε)] with h hh
            have hcast : ((s + h : ℝ) : ℂ) = (s : ℂ) + (h : ℂ) := by push_cast; rfl
            rw [hcast]; simpa [Complex.coe_smul] using hh
          exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc
        have hev : (fun u => (Γ_r l u).2) =ᶠ[𝓝 s] fun u : ℝ =>
            (((sineOrbit K_seq z₀ l).2 : ℂ) + (Z_c l (u : ℂ)).2).re := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu using (h2 0).2.2 u hu
        have hda2 := hdR.congr_of_eventuallyEq hev
        have hlin : HasDerivAt (fun u : ℝ => u * Y_l.2) (1 * Y_l.2) s :=
          (hasDerivAt_id s).mul_const Y_l.2
        rw [one_mul] at hlin
        have hr2_da : HasDerivAt r2 (deriv (fun u => (Γ_r l u).2) s - Y_l.2) s := by
          rw [hda2.deriv]
          exact (hda2.sub_const (sineOrbit K_seq z₀ l).2).sub hlin
        exact hr2_da.deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      have hev_d : deriv r2 =ᶠ[𝓝 0] fun s => deriv (fun u => (Γ_r l u).2) s - Y_l.2 := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_in] with s hs using hd1_diff s hs
      rw [hev_d.deriv_eq, deriv_sub_const]
    -- Bound `(f_l ·).1` and `(f_l ·).2` separately via `norm_iteratedDeriv_le_of_ball`!
    have hc1 := (norm_iteratedDeriv_le_of_ball one_pos hMl_nn hf1_d
      (fun ζ hζ => (le_max_left _ _).trans (hZc_quad l hl ζ hζ)) 2).2 (by decide) 0 h0_mem
    have hc2 := (norm_iteratedDeriv_le_of_ball one_pos hMl_nn hf2_d
      (fun ζ hζ => (le_max_right _ _).trans (hZc_quad l hl ζ hζ)) 2).2 (by decide) 0 h0_mem
    have habs1 : |iteratedDeriv 2 (fun s => (Γ_r l s).1) 0| ≤ 100 * M_l := by
      rw [← hr1_d2, hit1]
      exact (Complex.abs_re_le_norm _).trans (hc1.trans (le_of_eq (by norm_num)))
    have habs2 : |iteratedDeriv 2 (fun s => (Γ_r l s).2) 0| ≤ 100 * M_l := by
      rw [← hr2_d2, hit2]
      exact (Complex.abs_re_le_norm _).trans (hc2.trans (le_of_eq (by norm_num)))
    -- Combine into `norm2 (w2 l) ≤ 100 * M_l` (since `(1/2 * 100)^2 + (1/2 * 100)^2 = 5000 ≤ 10000`)!
    have hsq1 : ((w2 l).1) ^ 2 ≤ (50 * M_l) ^ 2 := by
      have : |(w2 l).1| ≤ 50 * M_l := by
        dsimp [w2]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      rw [← sq_abs ((w2 l).1), sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) this
    have hsq2 : ((w2 l).2) ^ 2 ≤ (50 * M_l) ^ 2 := by
      have : |(w2 l).2| ≤ 50 * M_l := by
        dsimp [w2]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      rw [← sq_abs ((w2 l).2), sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) this
    suffices h : norm2 (w2 l) ≤ 100 * M_l by
      exact h.trans (le_of_eq (by dsimp [M_l]; ring))
    rw [norm2, ← Real.sqrt_sq (by positivity : 0 ≤ 100 * M_l)]
    exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith)
  -- Step 3: `norm2 (w2 l) → 0` as `l → ∞`
  refine ⟨hw2_rec, hw2_bd, ?_⟩
  have hzero : Tendsto (fun l : ℕ =>
      (100 * C_q) * Real.exp (-((1996 / 1000) * χ₀) * (l : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (1996 / 1000) * χ₀) (by linarith)).const_mul
      (100 * C_q)
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop i_cut] with l hl
  simpa [mul_assoc, neg_mul] using hw2_bd l hl

/-- Single-curve cubic+ displacement remainder bound on `ball 0 (3 * exp (0.80 * χ₀ * i))`
(`l ≥ i ≥ i_cut`) via direct backward telescoping of `Z3_backward_step_eq`. -/
lemma single_curve_Z3_bound {K_seq : ℤ → ℝ} {z₀ Y : ℝ × ℝ} {w2 : ℕ → ℝ × ℝ}
    {Z_c : ℕ → ℂ → ℂ × ℂ} {K_B K_f A_hi d_max χ₀ C_q : ℝ} {i_cut i : ℕ}
    (hχ₀ : 0 < χ₀) (_hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) (hi : i_cut ≤ i)
    (hK_bd : ∀ l : ℕ, |K_seq (l : ℤ)| ≤ A_hi * d_max)
    (hY_bd : ∀ l : ℕ, norm2 (matApp (sineDerivProd K_seq z₀ l) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hTb : ∀ {a b : ℕ}, a ≤ b → ∀ v : ℂ × ℂ,
      ‖matAppC (sineDerivProd K_seq z₀ a * sl2Inv (sineDerivProd K_seq z₀ b)) v‖ ≤
        binCT K_B K_f * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) +
          (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖)
    (hZ_step : ∀ l : ℕ, ∀ w : ℂ,
      toC2 (sineOrbit K_seq z₀ (l + 1)) + Z_c (l + 1) w =
        sineStepC K_seq (l : ℤ) (toC2 (sineOrbit K_seq z₀ l) + Z_c l w))
    (hw2_step : ∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat K_seq (l : ℤ) (sineOrbit K_seq z₀ l)) (w2 l) +
        (-(1 / 2 : ℝ) * K_seq (l : ℤ) * Real.sin (sineOrbit K_seq z₀ l).1 *
          ((matApp (sineDerivProd K_seq z₀ l) Y).1) ^ 2, 0))
    (hw2_bd : ∀ l ≥ i_cut, norm2 (w2 l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hZ_bounds : ∀ m ≥ i, ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ))),
      ‖Z_c m w‖ ≤ 1 ∧
      ‖Z_c m w‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) ∧
      ‖Z_c m w - w • toC2 (matApp (sineDerivProd K_seq z₀ m) Y)‖ ≤
        C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ))) :
    let C_S3 : ℝ := (A_hi * d_max) * (8 * Real.exp 1 * K_f ^ 3 + 2 * K_f * C_q)
    let C_3 : ℝ := binCT K_B K_f * C_S3 * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹
    ∀ l ≥ i, ∀ w ∈ ball (0 : ℂ) (3 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
      let Y_l := matApp (sineDerivProd K_seq z₀ l) Y
      ‖Z_c l w - w • toC2 Y_l - w ^ 2 • toC2 (w2 l)‖ ≤
        C_3 * ‖w‖ ^ 3 * Real.exp (-(2993 / 1000) * χ₀ * (l : ℝ)) := by
  intro C_S3 C_3 l hl w hw
  have hCS3_nn : 0 ≤ C_S3 := by dsimp [C_S3]; positivity
  have hCT_pos : 0 < binCT K_B K_f := by dsimp [binCT]; positivity
  have hrat3 : Real.exp (-(1994 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  -- For all `m ≥ i`, `w ∈ ball 0 (4 * R_bin m)`!
  have hw_all : ∀ m ≥ i, w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (m : ℝ))) := by
    intro m hm
    rw [mem_ball, dist_zero_right] at hw ⊢
    have hex_im : Real.exp ((800 / 1000) * χ₀ * (i : ℝ)) ≤
        Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      nlinarith
    have : 0 < Real.exp ((800 / 1000) * χ₀ * (m : ℝ)) := Real.exp_pos _
    linarith
  let Y_seq : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_seq z₀ m) Y
  let Z3 : ℕ → ℂ × ℂ := fun m => Z_c m w - w • toC2 (Y_seq m) - w ^ 2 • toC2 (w2 m)
  let S3 : ℕ → ℂ × ℂ := fun m =>
    ((0 : ℂ), (K_seq (m : ℤ) : ℂ) *
      (sinRem3 (sineOrbit K_seq z₀ m).1 (Z_c (m + 1) w).2 -
        ((1 / 2 : ℂ) * Complex.sin ((sineOrbit K_seq z₀ m).1 : ℂ)) *
          (((Z_c (m + 1) w).2) ^ 2 - (w * ((Y_seq (m + 1)).2 : ℂ)) ^ 2)))
  have hZ3_step : ∀ m : ℕ,
      Z3 m = matAppC (sl2Inv (sineDerivMat K_seq (m : ℤ) (sineOrbit K_seq z₀ m))) (Z3 (m + 1)) +
        S3 m := fun m => by
    have hYm : Y_seq (m + 1) = matApp (sineDerivMat K_seq (m : ℤ) (sineOrbit K_seq z₀ m)) (Y_seq m) := by
      dsimp [Y_seq, sineDerivProd]; rw [matApp_mul]
    exact Z3_backward_step_eq K_seq z₀ m w (hZ_step m w) hYm (hw2_step m)
  -- Finite telescoping of `Z3 l` from `l` to `l + K`:
  have htel : ∀ K : ℕ,
      Z3 l = matAppC (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ (l + K)))
          (Z3 (l + K)) +
        ∑ j ∈ Finset.range K,
          matAppC (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ (l + j)))
            (S3 (l + j)) := by
    intro K
    induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero,
        mul_sl2Inv (det_sineDerivProd K_seq z₀ l)]
      ext <;> simp [matAppC]
    | succ K ihK =>
      rw [ihK, Finset.sum_range_succ, hZ3_step (l + K)]
      have hlin_add : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℂ × ℂ),
          matAppC M (u + v) = matAppC M u + matAppC M v := by
        intro M u v; ext <;> simp [matAppC] <;> ring
      have hsl2_mul : ∀ A_m B_m : Matrix (Fin 2) (Fin 2) ℝ,
          sl2Inv (A_m * B_m) = sl2Inv B_m * sl2Inv A_m := by
        intro A_m B_m
        ext a b
        rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
          simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have hmul_id : (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ (l + K))) *
          sl2Inv (sineDerivMat K_seq ((l + K : ℕ) : ℤ) (sineOrbit K_seq z₀ (l + K))) =
          sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ (l + (K + 1))) := by
        have hidx : l + (K + 1) = (l + K) + 1 := by omega
        rw [hidx]
        have hP_s : sineDerivProd K_seq z₀ ((l + K) + 1) =
            sineDerivMat K_seq ((l + K : ℕ) : ℤ) (sineOrbit K_seq z₀ (l + K)) *
              sineDerivProd K_seq z₀ (l + K) := rfl
        rw [hP_s, hsl2_mul, Matrix.mul_assoc]
      rw [hlin_add, ← matAppC_mul, hmul_id]
      abel
  -- Bound each source term `‖S3 m‖ ≤ C_S3 * ‖w‖ ^ 3 * exp (-2.995 * χ₀ * m)` for `m ≥ l`!
  have hS3_bd : ∀ m ≥ l, ‖S3 m‖ ≤ C_S3 * ‖w‖ ^ 3 * Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ)) := by
    intro m hm
    have hm1_i : i ≤ m + 1 := le_trans hl (le_trans hm (Nat.le_succ m))
    obtain ⟨h1_one, h1_lin, h1_quad⟩ := hZ_bounds (m + 1) hm1_i w (hw_all (m + 1) hm1_i)
    have hu_one : ‖(Z_c (m + 1) w).2‖ ≤ 1 := (le_max_right _ _).trans h1_one
    have hex_m1 : Real.exp (-(999 / 1000) * χ₀ * ((m + 1 : ℕ) : ℝ)) ≤
        Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) := by
      apply Real.exp_le_exp.mpr; push_cast; linarith
    have hex_m2 : Real.exp (-(1996 / 1000) * χ₀ * ((m + 1 : ℕ) : ℝ)) ≤
        Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)) := by
      apply Real.exp_le_exp.mpr; push_cast; linarith
    have hu_lin : ‖(Z_c (m + 1) w).2‖ ≤
        2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) :=
      ((le_max_right _ _).trans h1_lin).trans
        (mul_le_mul_of_nonneg_left hex_m1 (by positivity))
    have hu_quad : ‖(Z_c (m + 1) w).2 - w * ((Y_seq (m + 1)).2 : ℂ)‖ ≤
        C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)) := by
      have hfst2 : ‖(Z_c (m + 1) w - w • toC2 (Y_seq (m + 1))).2‖ ≤
          ‖Z_c (m + 1) w - w • toC2 (Y_seq (m + 1))‖ := le_max_right _ _
      have heq2 : (Z_c (m + 1) w - w • toC2 (Y_seq (m + 1))).2 =
          (Z_c (m + 1) w).2 - w * ((Y_seq (m + 1)).2 : ℂ) := by simp [toC2]
      rw [← heq2]
      exact (hfst2.trans h1_quad).trans (mul_le_mul_of_nonneg_left hex_m2 (by positivity))
    -- Bound `‖sinRem3‖`
    have hsr3 : ‖sinRem3 (sineOrbit K_seq z₀ m).1 (Z_c (m + 1) w).2‖ ≤
        8 * Real.exp 1 * K_f ^ 3 * ‖w‖ ^ 3 * Real.exp (-(2997 / 1000) * χ₀ * (m : ℝ)) := by
      have hpow3 : ‖(Z_c (m + 1) w).2‖ ^ 3 ≤
          (2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) hu_lin 3
      refine (norm_sinRem3_le _ hu_one).trans ((mul_le_mul_of_nonneg_left hpow3 (Real.exp_nonneg 1)).trans (le_of_eq ?_))
      have hex3 : (Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) ^ 3 =
          Real.exp (-(2997 / 1000) * χ₀ * (m : ℝ)) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, mul_pow, hex3]; ring
    have hex_2997 : Real.exp (-(2997 / 1000) * χ₀ * (m : ℝ)) ≤
        Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by have := mul_nonneg hχ₀.le (Nat.cast_nonneg m); linarith)
    -- Bound `(1/2) sin(z_m.1) * (u^2 - (w Y_{m+1}.2)^2)`
    have hY2_bd : ‖w * ((Y_seq (m + 1)).2 : ℂ)‖ ≤
        K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hy_c : |(Y_seq (m + 1)).2| ≤ norm2 (Y_seq (m + 1)) := by
        rw [norm2, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (Y_seq (m + 1)).1])
      have hy_m : norm2 (Y_seq (m + 1)) ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) :=
        (hY_bd (m + 1)).trans (mul_le_mul_of_nonneg_left hex_m1 (by positivity))
      calc ‖w‖ * |(Y_seq (m + 1)).2| ≤ ‖w‖ * (K_f * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (hy_c.trans hy_m) (norm_nonneg w)
        _ = _ := by ring
    have hsq_diff : ‖((1 / 2 : ℂ) * Complex.sin ((sineOrbit K_seq z₀ m).1 : ℂ)) *
          (((Z_c (m + 1) w).2) ^ 2 - (w * ((Y_seq (m + 1)).2 : ℂ)) ^ 2)‖ ≤
        2 * K_f * C_q * ‖w‖ ^ 3 * Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ)) := by
      have hfac : ((Z_c (m + 1) w).2) ^ 2 - (w * ((Y_seq (m + 1)).2 : ℂ)) ^ 2 =
          ((Z_c (m + 1) w).2 + w * ((Y_seq (m + 1)).2 : ℂ)) *
            ((Z_c (m + 1) w).2 - w * ((Y_seq (m + 1)).2 : ℂ)) := by ring
      have hsin_le1 : ‖(1 / 2 : ℂ) * Complex.sin ((sineOrbit K_seq z₀ m).1 : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hhalf]
        linarith [Real.abs_sin_le_one (sineOrbit K_seq z₀ m).1]
      have hsum_u : ‖(Z_c (m + 1) w).2 + w * ((Y_seq (m + 1)).2 : ℂ)‖ ≤
          3 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) :=
        (norm_add_le _ _).trans (by linarith)
      have hmul_eq : ((1 / 2 : ℂ) * Complex.sin ((sineOrbit K_seq z₀ m).1 : ℂ)) *
            (((Z_c (m + 1) w).2) ^ 2 - (w * ((Y_seq (m + 1)).2 : ℂ)) ^ 2) =
          ((1 / 2 : ℂ) * Complex.sin ((sineOrbit K_seq z₀ m).1 : ℂ)) *
            (((Z_c (m + 1) w).2 + w * ((Y_seq (m + 1)).2 : ℂ)) *
              ((Z_c (m + 1) w).2 - w * ((Y_seq (m + 1)).2 : ℂ))) :=
        congrArg (_ * ·) hfac
      calc ‖((1 / 2 : ℂ) * Complex.sin ((sineOrbit K_seq z₀ m).1 : ℂ)) *
              (((Z_c (m + 1) w).2) ^ 2 - (w * ((Y_seq (m + 1)).2 : ℂ)) ^ 2)‖
          = ‖(1 / 2 : ℂ) * Complex.sin ((sineOrbit K_seq z₀ m).1 : ℂ)‖ *
              (‖(Z_c (m + 1) w).2 + w * ((Y_seq (m + 1)).2 : ℂ)‖ *
                ‖(Z_c (m + 1) w).2 - w * ((Y_seq (m + 1)).2 : ℂ)‖) := by
            rw [hmul_eq, norm_mul, norm_mul ((Z_c (m + 1) w).2 + _) ((Z_c (m + 1) w).2 - _)]
        _ ≤ (1 / 2 : ℝ) * ((3 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) *
              (C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)))) :=
            mul_le_mul hsin_le1
              (mul_le_mul hsum_u hu_quad (norm_nonneg _) (by positivity))
              (by positivity) (by norm_num)
        _ = (3 / 2 : ℝ) * K_f * C_q * ‖w‖ ^ 3 *
              Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ)) := by
            have hex_add : Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) *
                Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)) =
                Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination ((3 / 2 : ℝ) * K_f * C_q * ‖w‖ ^ 3) * hex_add
        _ ≤ 2 * K_f * C_q * ‖w‖ ^ 3 * Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ)) := by
            have : 0 ≤ K_f * C_q * ‖w‖ ^ 3 * Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ)) := by
              positivity
            linarith
    rw [Prod.norm_def]
    simp only [S3, norm_zero]
    rw [max_eq_right (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |K_seq (m : ℤ)| * ‖sinRem3 _ _ - _‖
        ≤ (A_hi * d_max) *
            ((8 * Real.exp 1 * K_f ^ 3 * ‖w‖ ^ 3 * Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ))) +
              (2 * K_f * C_q * ‖w‖ ^ 3 * Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ)))) := by
          refine mul_le_mul (hK_bd m) ((norm_sub_le _ _).trans (add_le_add ?_ hsq_diff))
            (norm_nonneg _) (by positivity)
          exact hsr3.trans (mul_le_mul_of_nonneg_left hex_2997 (by positivity))
      _ = C_S3 * ‖w‖ ^ 3 * Real.exp (-(2995 / 1000) * χ₀ * (m : ℝ)) := by
          dsimp [C_S3]; ring
  -- Terminal term `‖T_{l + K → l} (Z3 (l + K))‖ → 0` as `K → ∞`!
  have hterm_zero : Tendsto (fun K : ℕ =>
      ‖matAppC (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ (l + K)))
        (Z3 (l + K))‖) atTop (𝓝 0) := by
    let C_t := binCT K_B K_f * (101 * C_q * ‖w‖ ^ 2) * Real.exp (-(1994 / 1000) * χ₀ * (l : ℝ))
    have hbd : ∀ K : ℕ, ‖matAppC (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ (l + K)))
          (Z3 (l + K))‖ ≤ C_t * Real.exp (-(995 / 1000) * χ₀ * (K : ℝ)) := fun K => by
      have hlK_i : i ≤ l + K := le_trans hl (Nat.le_add_right l K)
      have hlK_cut : i_cut ≤ l + K := le_trans hi hlK_i
      have hq_K := (hZ_bounds (l + K) hlK_i w (hw_all (l + K) hlK_i)).2.2
      have hw2_K : ‖w ^ 2 • toC2 (w2 (l + K))‖ ≤
          100 * C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * ((l + K : ℕ) : ℝ)) := by
        rw [norm_smul, norm_pow]
        calc ‖w‖ ^ 2 * ‖toC2 (w2 (l + K))‖
            ≤ ‖w‖ ^ 2 * (100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * ((l + K : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left ((norm_toC2_le_eucNorm2 _).trans (hw2_bd (l + K) hlK_cut))
                (by positivity)
          _ = _ := by ring
      have hZ3_K : ‖Z3 (l + K)‖ ≤
          101 * C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * ((l + K : ℕ) : ℝ)) :=
        (norm_sub_le _ _).trans (by linarith)
      have hex : Real.exp ((1001 / 1000) * χ₀ * (((l + K : ℕ) : ℝ) - (l : ℝ)) +
            (2 / 1000) * χ₀ * (l : ℝ)) *
          Real.exp (-(1996 / 1000) * χ₀ * ((l + K : ℕ) : ℝ)) =
          Real.exp (-(1994 / 1000) * χ₀ * (l : ℝ)) *
            Real.exp (-(995 / 1000) * χ₀ * (K : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      refine (hTb (Nat.le_add_right l K) _).trans ?_
      refine (mul_le_mul_of_nonneg_left hZ3_K (by positivity)).trans (le_of_eq ?_)
      dsimp [C_t]
      linear_combination (binCT K_B K_f * 101 * C_q * ‖w‖ ^ 2) * hex
    have hzero : Tendsto (fun K : ℕ => C_t * Real.exp (-((995 / 1000) * χ₀) * (K : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_nat (c := (995 / 1000) * χ₀) (by linarith)).const_mul C_t
    exact squeeze_zero (fun _ => norm_nonneg _) (fun K => by simpa [neg_mul] using hbd K) hzero
  -- Pass `K → ∞` in `htel K`!
  have hK_bd_all : ∀ K : ℕ, ‖Z3 l‖ ≤
      ‖matAppC (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ (l + K)))
        (Z3 (l + K))‖ +
      C_3 * ‖w‖ ^ 3 * Real.exp (-(2993 / 1000) * χ₀ * (l : ℝ)) := by
    intro K
    rw [htel K]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sum_le _ _).trans ?_
    have hterm_j : ∀ j ∈ Finset.range K,
        ‖matAppC (sineDerivProd K_seq z₀ l * sl2Inv (sineDerivProd K_seq z₀ (l + j)))
          (S3 (l + j))‖ ≤
        (binCT K_B K_f * C_S3 * ‖w‖ ^ 3 * Real.exp (-(2993 / 1000) * χ₀ * (l : ℝ))) *
          (Real.exp (-(1994 / 1000) * χ₀)) ^ j := by
      intro j _
      have hsj := hS3_bd (l + j) (Nat.le_add_right l j)
      have hex : Real.exp ((1001 / 1000) * χ₀ * (((l + j : ℕ) : ℝ) - (l : ℝ)) +
            (2 / 1000) * χ₀ * (l : ℝ)) *
          Real.exp (-(2995 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) =
          Real.exp (-(2993 / 1000) * χ₀ * (l : ℝ)) *
            (Real.exp (-(1994 / 1000) * χ₀)) ^ j := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      refine (hTb (Nat.le_add_right l j) _).trans ?_
      refine (mul_le_mul_of_nonneg_left hsj (by positivity)).trans (le_of_eq ?_)
      linear_combination (binCT K_B K_f * C_S3 * ‖w‖ ^ 3) * hex
    refine (Finset.sum_le_sum hterm_j).trans ?_
    rw [← Finset.mul_sum]
    have hgeom : ∑ j ∈ Finset.range K, (Real.exp (-(1994 / 1000) * χ₀)) ^ j ≤
        (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ := by
      rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat3]
      exact Summable.sum_le_tsum (Finset.range K)
        (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)
        (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat3)
    calc (binCT K_B K_f * C_S3 * ‖w‖ ^ 3 * Real.exp (-(2993 / 1000) * χ₀ * (l : ℝ))) *
            ∑ j ∈ Finset.range K, (Real.exp (-(1994 / 1000) * χ₀)) ^ j
        ≤ (binCT K_B K_f * C_S3 * ‖w‖ ^ 3 * Real.exp (-(2993 / 1000) * χ₀ * (l : ℝ))) *
            (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = _ := by dsimp [C_3]; ring
  have hlim_rhs := hterm_zero.add
    (tendsto_const_nhds (x := C_3 * ‖w‖ ^ 3 * Real.exp (-(2993 / 1000) * χ₀ * (l : ℝ))))
  have hle := ge_of_tendsto' hlim_rhs hK_bd_all
  rw [zero_add] at hle
  exact hle

end SmallParameterStandardMap.Rigidity.R23
