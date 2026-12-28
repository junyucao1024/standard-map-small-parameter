module

public import SmallParameterStandardMap.ReturnGeom.R02.Step6a2_StationaryWindowLimit

@[expose] public section

/-!
# `R02` Stage 6b1: Centered Germ Limit, Large-Ball Holomorphy, and Two-Sided Propagation

Builds on `Step6a2_StationaryWindowLimit` to prove the two remaining converging-sequence fields
of `ReturnGeomFamily` (`Defs.lean` L591–653 and L673–703):
1. `actionFrame_inv_eq` and `limitingCenteredPhysicalStep_eq`: closed-form formula
   `limitingCenteredPhysicalStep D_+ D_- s₀ i₀ q₀ p₀ ζ = (ζ.1 + Δw / s₀, Δw)` with
   `Δw = ζ.2 + (s₀ / |s₀|) D_{i₀} (sin(q₀ + 2π ζ.1) - sin q₀)`.
2. Complex logarithm lemmas `complex_log_sub_eq_log_one_add` and `norm_complex_log_one_add_sub_le`.
3. `centered_germ_holo_and_uniform_limit`: for any converging sequence of section points with
   `s₀ ≠ 0`, `|s₀| ≤ C`, and any `R > 0`, proves both large-ball holomorphy with unit complex
   Jacobian determinant (`sectionLiftStep_holo_det_one` part 2) and uniform convergence on
   `closedBall (0, 0) R` to `limitingCenteredPhysicalStep`.
4. `centered_germ_limit_of_preLimit` and `sectionLiftStep_holo_det_one_part2`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix ENNReal

/-! ## 1. Closed form of `actionFrame⁻¹` and `limitingCenteredPhysicalStep` -/

lemma actionFrame_det (s : ℝ) : (SmallParameterStandardMap.actionFrame s).det = -(s / (2 * Real.pi) ^ 2) := by
  unfold SmallParameterStandardMap.actionFrame
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

lemma actionFrame_inv_eq {s : ℝ} (hs : s ≠ 0) :
    (SmallParameterStandardMap.actionFrame s)⁻¹ = !![2 * Real.pi, 0; 2 * Real.pi, -(2 * Real.pi / s)] := by
  have hmul : SmallParameterStandardMap.actionFrame s * !![2 * Real.pi, 0; 2 * Real.pi, -(2 * Real.pi / s)] = 1 := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [SmallParameterStandardMap.actionFrame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero, not_false_eq_true] <;>
      field_simp [Real.two_pi_pos.ne', hs] <;> ring
  exact Matrix.inv_eq_right_inv hmul

lemma limitingCenteredPhysicalStep_eq (D_plus D_minus : ℝ) {s₀ : ℝ} (hs₀ : s₀ ≠ 0)
    (i₀ : Bool) (q₀ p₀ : ℝ) (ζ : ℂ × ℂ) :
    let D_i : ℝ := SmallParameterStandardMap.sheetD D_plus D_minus i₀
    let Δw : ℂ := ζ.2 + ((s₀ / |s₀| * D_i : ℝ) : ℂ) *
      (Complex.sin ((q₀ : ℂ) + 2 * (Real.pi : ℂ) * ζ.1) - Complex.sin (q₀ : ℂ))
    SmallParameterStandardMap.limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ ζ =
      (ζ.1 + Δw / (s₀ : ℂ), Δw) := by
  intro D_i Δw
  unfold SmallParameterStandardMap.limitingCenteredPhysicalStep SmallParameterStandardMap.limitingComplexStep SmallParameterStandardMap.matAppComplex
  dsimp only
  rw [actionFrame_inv_eq hs₀]
  unfold SmallParameterStandardMap.actionFrame
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_inv]
  have hs₀_c : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₀
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have habs_c : ((|s₀| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr hs₀).ne'
  ext
  · dsimp [Δw, D_i]
    push_cast
    field_simp [hs₀_c, hpi_c, habs_c]
    ring
  · dsimp [Δw, D_i]
    push_cast
    field_simp [hs₀_c, hpi_c, habs_c]
    ring

/-! ## 2. Complex logarithm and complex-sine approximation helpers -/

private lemma abs_arg_lt_pi_div_two_of_re_pos {w : ℂ} (hw : 0 < w.re) : |w.arg| < Real.pi / 2 := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hcos : 0 < Real.cos w.arg := by
    rw [Complex.cos_arg hw0]
    exact div_pos hw (norm_pos_iff.mpr hw0)
  have hle_pi : w.arg ≤ Real.pi := Complex.arg_le_pi w
  have hgt_neg_pi : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  rw [abs_lt]
  constructor
  · by_contra hle; push Not at hle
    have hcos_np : Real.cos (-w.arg) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [Real.cos_neg] at hcos_np; linarith
  · by_contra hle; push Not at hle
    have hcos_np : Real.cos w.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith)
    linarith

lemma complex_log_sub_eq_log_one_add {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.re)
    (hu : ‖(z₂ - z₁) / z₁‖ ≤ 1 / 2) :
    Complex.log z₂ - Complex.log z₁ = Complex.log (1 + (z₂ - z₁) / z₁) := by
  set u : ℂ := (z₂ - z₁) / z₁
  have hz₁_ne : z₁ ≠ 0 := fun h => by simp [h] at hz₁
  have h1u_re : 0 < (1 + u).re := by
    have h1 : |u.re| ≤ 1 / 2 := (Complex.abs_re_le_norm u).trans hu
    have h2 : -(1 / 2 : ℝ) ≤ u.re := (abs_le.mp h1).1
    simp only [Complex.add_re, Complex.one_re]; linarith
  have h1u_ne : 1 + u ≠ 0 := fun h => by simp [h] at h1u_re
  have harg1 : |z₁.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos hz₁
  have harg2 : |(1 + u).arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos h1u_re
  have him_lt : -Real.pi < (Complex.log z₁ + Complex.log (1 + u)).im ∧
      (Complex.log z₁ + Complex.log (1 + u)).im ≤ Real.pi := by
    rw [Complex.add_im, Complex.log_im, Complex.log_im]
    exact ⟨by linarith [(abs_lt.mp harg1).1, (abs_lt.mp harg2).1],
      by linarith [(abs_lt.mp harg1).2, (abs_lt.mp harg2).2]⟩
  have hexp : Complex.exp (Complex.log z₁ + Complex.log (1 + u)) = z₂ := by
    rw [Complex.exp_add, Complex.exp_log hz₁_ne, Complex.exp_log h1u_ne]
    dsimp [u]; field_simp [hz₁_ne]; ring
  have hlog := Complex.log_exp him_lt.1 him_lt.2
  rw [hexp] at hlog
  rw [hlog]; ring

lemma norm_complex_log_one_add_sub_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - u‖ ≤ 2 * ‖u‖ ^ 2 := by
  let f : ℝ → ℂ := fun t => Complex.log (1 + (t : ℂ) * u) - (t : ℂ) * u
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt f (u / (1 + (t : ℂ) * u) - u) t := fun t ht => by
    have hre : 0 < (1 + (t : ℂ) * u).re := by
      have htu : ‖(t : ℂ) * u‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg u]
      have h1 : -((1 / 2 : ℝ)) ≤ ((t : ℂ) * u).re := (abs_le.mp ((Complex.abs_re_le_norm _).trans htu)).1
      simp only [Complex.add_re, Complex.one_re]; linarith
    have h1 : HasDerivAt (fun r : ℝ => 1 + (r : ℂ) * u) u t := by
      have ha : HasDerivAt (fun r : ℝ => (r : ℂ) * u) u t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
      simpa using ha.const_add (1 : ℂ)
    have hlog : HasDerivAt (fun r : ℝ => Complex.log (1 + (r : ℂ) * u)) (u / (1 + (t : ℂ) * u)) t := by
      have hclog := (Complex.hasDerivAt_log (Or.inl hre)).scomp t h1
      refine hclog.congr_deriv ?_; simp [smul_eq_mul, div_eq_mul_inv]
    have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * u) u t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
    exact hlog.sub hlin
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖u / (1 + (t : ℂ) * u) - u‖ ≤ 2 * ‖u‖ ^ 2 := fun t ht => by
    have htu : ‖(t : ℂ) * u‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg u]
    have hden_ge : (1 / 2 : ℝ) ≤ ‖1 + (t : ℂ) * u‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * u))
      rw [sub_neg_eq_add, norm_one, norm_neg] at h1; linarith
    have hden_ne : 1 + (t : ℂ) * u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have heq : u / (1 + (t : ℂ) * u) - u = -((t : ℂ) * u ^ 2) / (1 + (t : ℂ) * u) := by
      refine (eq_div_iff hden_ne).mpr ?_
      rw [sub_mul, div_mul_cancel₀ _ hden_ne]; ring
    rw [heq, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1,
      norm_pow]
    calc t * ‖u‖ ^ 2 / ‖1 + (t : ℂ) * u‖ ≤ 1 * ‖u‖ ^ 2 / (1 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)) (by norm_num) hden_ge
      _ = 2 * ‖u‖ ^ 2 := by ring
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (s := Icc (0 : ℝ) 1)
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbd (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = Complex.log (1 + u) - u := by simp [f]
  rw [hf1, hf0, sub_zero, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hlip
  exact hlip

private lemma norm_complex_sin_sub_le_of_radianCircle {q₁ q₂ : ℝ} {z : ℂ} {R : ℝ}
    (hz : ‖z‖ ≤ R) :
    ‖Complex.sin ((q₁ : ℂ) + z) - Complex.sin ((q₂ : ℂ) + z)‖ ≤
      Real.exp R * dist (q₁ : SmallParameterStandardMap.RadianCircle) (q₂ : SmallParameterStandardMap.RadianCircle) := by
  have him_bd : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz
  have hcos_bd : ∀ w : ℂ, |w.im| ≤ R → ‖Complex.cos w‖ ≤ Real.exp R := fun w hw => by
    rw [Complex.cos]
    have h1 : ‖Complex.exp (w * Complex.I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
    have h2 : ‖Complex.exp (-(w * Complex.I))‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
    have htri := norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-(w * Complex.I)))
    rw [h1, h2] at htri
    rw [norm_div, Complex.norm_ofNat, neg_mul]
    have he1 : Real.exp (-w.im) ≤ Real.exp R := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hw).1])
    have he2 : Real.exp w.im ≤ Real.exp R := Real.exp_le_exp.mpr (abs_le.mp hw).2
    linarith
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk, ← div_le_iff₀' (Real.exp_pos R)]
  refine (Metric.le_infDist ⟨0, AddSubgroup.zero_mem _⟩).mpr ?_
  rintro y ⟨m, rfl⟩
  rw [div_le_iff₀' (Real.exp_pos R)]
  have hper : Complex.sin ((q₂ : ℂ) + ((m : ℝ) * (2 * Real.pi) : ℂ) + z) = Complex.sin ((q₂ : ℂ) + z) := by
    have h1 : (q₂ : ℂ) + ((m : ℝ) * (2 * Real.pi) : ℂ) + z = ((q₂ : ℂ) + z) + (m : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [h1]; exact Complex.sin_periodic.int_mul m ((q₂ : ℂ) + z)
  rw [← hper]
  let g : ℝ → ℂ := fun t => Complex.sin ((t : ℂ) + z)
  have hder : ∀ t : ℝ, HasDerivAt g (Complex.cos ((t : ℂ) + z)) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) + z) 1 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const z
    have h2 := (Complex.hasDerivAt_sin ((t : ℂ) + z)).scomp t h1
    simpa [g, Function.comp_def, smul_eq_mul] using h2
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := univ)
    (fun t _ => (hder t).hasDerivWithinAt)
    (fun t _ => hcos_bd _ (by simpa [Complex.add_im] using him_bd))
    convex_univ (mem_univ (q₂ + (m : ℝ) * (2 * Real.pi))) (mem_univ q₁)
  have harg : (q₂ : ℂ) + ((m : ℝ) * (2 * Real.pi) : ℂ) + z = (((q₂ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) + z) := by
    push_cast; ring
  rw [harg]
  dsimp [g] at hlip
  have hdist_eq : dist (q₁ - q₂) ((fun k : ℤ => k • (2 * Real.pi)) m) = |q₁ - (q₂ + (m : ℝ) * (2 * Real.pi))| := by
    dsimp only; rw [Real.dist_eq, zsmul_eq_mul]; congr 1; ring
  rw [hdist_eq, ← Real.norm_eq_abs]
  exact hlip

/-! ## 3. Uniform compact-ball convergence and large-ball holomorphy with det = 1 -/

/-- Combined core theorem for converging sequences `(ks n, zs n)` with `s₀ ≠ 0`, `|s₀| ≤ C`:
gives BOTH uniform convergence of centered `sectionLiftStep` on `closedBall (0, 0) R` to
`limitingCenteredPhysicalStep` AND holomorphy with unit complex Jacobian determinant on
`ball (0, 0) R` for large `n`. -/
lemma centered_germ_holo_and_uniform_limit {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C)
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    {ks : ℕ → ℝ} {D_plus D_minus : ℝ}
    (hks_pos : ∀ n, 0 < ks n) (hks_zero : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => SmallParameterStandardMap.normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => SmallParameterStandardMap.normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {zs : ℕ → SmallParameterStandardMap.Torus} {s₀ q₀ p₀ : ℝ} {i₀ : Bool}
    (hs₀ : s₀ ≠ 0) (hs₀C : |s₀| ≤ C)
    (_hsh_eq : ∀ n, (pre.sec (ks n)).sheet (zs n) = i₀)
    (hs_lim : Tendsto (fun n => (pre.sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 s₀))
    (hq_lim : Tendsto (fun n =>
      let s := (pre.sec (ks n)).action (h_mult (ks n)) (zs n)
      ((2 * Real.pi * (pre.phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) :
        SmallParameterStandardMap.RadianCircle)) atTop (𝓝 (q₀ : SmallParameterStandardMap.RadianCircle)))
    {R : ℝ} (hR : 0 < R) :
    (TendstoUniformlyOn
      (fun n (ζ : ℂ × ℂ) =>
        let k := ks n
        let x₀ : ℂ := (pre.phaseLift k (zs n) : ℂ)
        let w₀ : ℂ := ((pre.sec k).energy (zs n) : ℂ)
        let base := pre.sectionLiftStep_fn k i₀ (x₀, w₀)
        let shifted := pre.sectionLiftStep_fn k i₀ (x₀ + ζ.1, w₀ + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2))
      (SmallParameterStandardMap.limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀)
      atTop (Metric.closedBall ((0 : ℂ), (0 : ℂ)) R)) ∧
    (∀ᶠ n in atTop,
      let k := ks n
      let x₀ : ℂ := (pre.phaseLift k (zs n) : ℂ)
      let w₀ : ℂ := ((pre.sec k).energy (zs n) : ℂ)
      let centeredFwd : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := pre.sectionLiftStep_fn k i₀ (x₀, w₀)
        let shifted := pre.sectionLiftStep_fn k i₀ (x₀ + ζ.1, w₀ + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      DifferentiableOn ℂ centeredFwd (Metric.ball ((0 : ℂ), (0 : ℂ)) R) ∧
      ∀ ζ ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) R,
        let d1 := fderiv ℂ centeredFwd ζ (1, 0)
        let d2 := fderiv ℂ centeredFwd ζ (0, 1)
        d1.1 * d2.2 - d2.1 * d1.2 = 1) := by
  have hC0 : 0 < C := lt_of_lt_of_le (abs_pos.mpr hs₀) hs₀C
  have hks_gt : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_zero (Eventually.of_forall hks_pos)
  have hKt : Tendsto (fun n => SmallParameterStandardMap.K (ks n)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K, Function.comp_def] using (hc.tendsto 0).comp hks_zero
    · exact Eventually.of_forall fun n => mul_pos Real.two_pi_pos (hks_pos n)
  have hh_zero : Tendsto (fun n => Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n))) atTop (𝓝 0) :=
    Splitting.R01.tendsto_hSaddle_zero.comp hKt
  set D_i : ℝ := SmallParameterStandardMap.sheetD D_plus D_minus i₀
  have hα_lim : Tendsto (fun n => SmallParameterStandardMap.normSlope (if i₀ then d_plus else d_minus) b (ks n)) atTop (𝓝 D_i) := by
    cases hi₀ : i₀
    · simpa [D_i, SmallParameterStandardMap.sheetD, hi₀] using hDm
    · simpa [D_i, SmallParameterStandardMap.sheetD, hi₀] using hDp
  set σ : ℝ := if 0 < s₀ then 1 else -1
  have hσ_cases : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσ_abs : σ * s₀ = |s₀| := by
    dsimp [σ]; rcases lt_or_gt_of_ne hs₀ with hsn | hsp
    · simp only [not_lt.mpr hsn.le, ↓reduceIte, abs_of_neg hsn]; ring
    · simp only [hsp, ↓reduceIte, abs_of_pos hsp]; ring
  have hσ_eq_div : σ = s₀ / |s₀| := by
    dsimp [σ]; rcases lt_or_gt_of_ne hs₀ with hsn | hsp
    · simp only [not_lt.mpr hsn.le, ↓reduceIte, abs_of_neg hsn]; field_simp [hsn.ne]
    · simp only [hsp, ↓reduceIte, abs_of_pos hsp]; field_simp [hsp.ne']
  obtain ⟨M_del, hMdel0, hdel_ev⟩ := delayHolo_exp_asymp_and_deriv hρ_pos hρ_lt loc hsplit (B_s := 2 * C) (by linarith)
  set c_exp : ℝ := Real.pi * ρ₂_s / 2
  have hc_exp : 0 < c_exp := by dsimp [c_exp]; positivity
  set E_R : ℝ := Real.exp (2 * Real.pi * R)
  set D_max : ℝ := |D_i| + 1
  set M_Δ : ℝ := R + 2 * D_max * E_R + 2
  have hMΔ_pos : 0 < M_Δ := by dsimp [M_Δ, D_max, E_R]; positivity
  have hsin_ball_bd : ∀ (x : ℝ) (z : ℂ), ‖z‖ ≤ R → ‖Complex.sin (2 * (Real.pi : ℂ) * ((x : ℂ) + z))‖ ≤ E_R := fun x z hz => by
    rw [Complex.sin]
    have him : |(2 * (Real.pi : ℂ) * ((x : ℂ) + z)).im| ≤ 2 * Real.pi * R := by
      have h1 : (2 * (Real.pi : ℂ) * ((x : ℂ) + z)).im = 2 * Real.pi * z.im := by
        simp [Complex.mul_im, Complex.add_im]
      rw [h1, abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans hz) Real.two_pi_pos.le
    set w := 2 * (Real.pi : ℂ) * ((x : ℂ) + z)
    have h1 : ‖Complex.exp (-(w * Complex.I))‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
    have h2 : ‖Complex.exp (w * Complex.I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
    have htri := norm_sub_le (Complex.exp (-(w * Complex.I))) (Complex.exp (w * Complex.I))
    rw [h1, h2] at htri
    rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_ofNat, mul_one, neg_mul]
    have he1 : Real.exp w.im ≤ E_R := Real.exp_le_exp.mpr (abs_le.mp him).2
    have he2 : Real.exp (-w.im) ≤ E_R := Real.exp_le_exp.mpr (by linarith [(abs_le.mp him).1])
    linarith
  -- Helper: eventual sector & kickMap inclusion on `closedBall (0, 0) R` for any kick error `η ∈ (0, 1]`
  have hsector_ev : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ᶠ n in atTop,
        let k := ks n
        let K := SmallParameterStandardMap.K k
        let h := Splitting.R01.hSaddle K
        let x₀ : ℝ := pre.phaseLift k (zs n)
        let w₀ : ℝ := (pre.sec k).energy (zs n)
        let s_n : ℝ := (pre.sec k).action (h_mult k) (zs n)
        let α : ℝ := SmallParameterStandardMap.normSlope (if i₀ then d_plus else d_minus) b k
        let W := kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign i₀) (b k)
        0 < h ∧ h_mult k = h ∧ |α| ≤ D_max ∧
        |s_n - s₀| < |s₀| / 4 ∧
        ((s_n < 0) ↔ (s₀ < 0)) ∧
        h * (R + M_Δ + D_max + 2) < min (|s₀| / 8) (C / 4) ∧
        (∀ ζ ∈ Metric.closedBall ((0 : ℂ), (0 : ℂ)) R,
          let W0 := W ((x₀ : ℂ), (w₀ : ℂ))
          let Wζ := W ((x₀ : ℂ) + ζ.1, (w₀ : ℂ) + ζ.2)
          DifferentiableAt ℂ W ((x₀ : ℂ) + ζ.1, (w₀ : ℂ) + ζ.2) ∧
          (jacMat W ((x₀ : ℂ) + ζ.1, (w₀ : ℂ) + ζ.2)).det = 1 ∧
          ‖Wζ.1 - ((x₀ : ℂ) + ζ.1)‖ < η ∧
          ‖Wζ.2 - (((w₀ : ℂ) + ζ.2) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + ζ.1)))‖ < η ∧
          0 < σ * Wζ.2.re ∧ |Wζ.2.im| < σ * Wζ.2.re ∧ ‖(h : ℂ) * Wζ.2‖ ≤ 2 * C ∧
          DifferentiableAt ℂ (delayHolo pack ρ₂_s loc K (b k) i₀) Wζ.2 ∧
          ‖delayHolo pack ρ₂_s loc K (b k) i₀ Wζ.2 -
            ((delayConst pack ρ₂_s loc K (b k) i₀ (if 0 < σ then i₀ else !i₀) : ℂ) +
              (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * Wζ.2))‖ ≤ M_del * Real.exp (-c_exp / h) ∧
          ‖Wζ.2 - W0.2‖ ≤ M_Δ ∧
          ‖(Wζ.2 - W0.2) / W0.2‖ ≤ 1 / 2) := fun η hη0 hη1 => by
    have hkick := kickMap_holo_asymp hρ_pos hρ_lt loc hsplit hβ_lt hb_lower
      (L := R + 1) (by linarith) (B_s := 2 * C) (by linarith) η hη0
    have hsn_cl := hs_lim.eventually (Metric.ball_mem_nhds s₀ (show 0 < |s₀| / 4 by positivity))
    have hα_cl := hα_lim.eventually (Metric.ball_mem_nhds D_i (show (0 : ℝ) < 1 by norm_num))
    have hh_sm := (hh_zero.mul_const (R + M_Δ + D_max + 2)).eventually
      (Iio_mem_nhds (show (0 : ℝ) * (R + M_Δ + D_max + 2) < min (|s₀| / 8) (C / 4) by
        rw [zero_mul]; exact lt_min (by positivity) (by positivity)))
    filter_upwards [hks_gt.eventually hkick, hks_gt.eventually hdel_ev, hsn_cl, hα_cl, hh_sm] with
      n hk hdel hsn hαn hhn
    obtain ⟨hK0, hKK', hhm, _, _, _, hk_i⟩ := hk
    have hh0 : 0 < Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n)) :=
      (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
    set k := ks n; set K := SmallParameterStandardMap.K k; set h := Splitting.R01.hSaddle K
    set x₀ := pre.phaseLift k (zs n); set w₀ := (pre.sec k).energy (zs n)
    set s_n := (pre.sec k).action (h_mult k) (zs n)
    set α := SmallParameterStandardMap.normSlope (if i₀ then d_plus else d_minus) b k
    have hsn_eq : s_n = h * w₀ := by dsimp [s_n, SmallParameterStandardMap.ReturnSection.action, w₀]; rw [hhm]
    have hsn_dist : |s_n - s₀| < |s₀| / 4 := by simpa [Metric.mem_ball, Real.dist_eq, s_n, k] using hsn
    have hα_bd : |α| ≤ D_max := by
      have h1 : |α - D_i| < 1 := by simpa [Metric.mem_ball, Real.dist_eq, α, k] using hαn
      have := abs_sub_abs_le_abs_sub α D_i; dsimp [D_max]; linarith
    have hsgn_neg : (s_n < 0) ↔ (s₀ < 0) := by
      rcases lt_or_gt_of_ne hs₀ with hneg | hpos
      · rw [abs_of_neg hneg] at hsn_dist
        have h1 : s_n < 0 := by linarith [(abs_lt.mp hsn_dist).2]
        simp [hneg, h1]
      · rw [abs_of_pos hpos] at hsn_dist
        have h1 : 0 < s_n := by linarith [(abs_lt.mp hsn_dist).1]
        simp [not_lt.mpr hpos.le, not_lt.mpr h1.le]
    have hhh_s : h * (R + M_Δ + D_max + 2) < |s₀| / 8 := hhn.trans_le (min_le_left _ _)
    have hhh_C : h * (R + M_Δ + D_max + 2) < C / 4 := hhn.trans_le (min_le_right _ _)
    refine ⟨hh0, hhm, hα_bd, hsn_dist, hsgn_neg, hhn, fun ζ hζ => ?_⟩
    have hζ1 : ‖ζ.1‖ ≤ R := (le_max_left _ _).trans (by simpa [Metric.mem_closedBall, Prod.dist_eq] using hζ)
    have hζ2 : ‖ζ.2‖ ≤ R := (le_max_right _ _).trans (by simpa [Metric.mem_closedBall, Prod.dist_eq] using hζ)
    have hW_at : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ R → ‖z.2‖ ≤ R →
        let Wz := kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign i₀) (b k) ((x₀ : ℂ) + z.1, (w₀ : ℂ) + z.2)
        DifferentiableAt ℂ (kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign i₀) (b k)) ((x₀ : ℂ) + z.1, (w₀ : ℂ) + z.2) ∧
        (jacMat (kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign i₀) (b k)) ((x₀ : ℂ) + z.1, (w₀ : ℂ) + z.2)).det = 1 ∧
        ‖Wz.1 - ((x₀ : ℂ) + z.1)‖ < η ∧
        ‖Wz.2 - (((w₀ : ℂ) + z.2) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + z.1)))‖ < η := fun z hz1 hz2 => by
      have him : |((x₀ : ℂ) + z.1).im| ≤ R + 1 := by
        simp only [Complex.add_im, Complex.ofReal_im, zero_add]
        exact ((Complex.abs_im_le_norm z.1).trans hz1).trans (by linarith)
      have hw_bd : ‖(h : ℂ) * ((w₀ : ℂ) + z.2)‖ ≤ 2 * C := by
        rw [mul_add]
        have h1 : ‖(h : ℂ) * (w₀ : ℂ)‖ ≤ (5 / 4 : ℝ) * C := by
          rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, ← hsn_eq]
          have := abs_sub_abs_le_abs_sub s_n s₀; linarith
        have h2 : ‖(h : ℂ) * z.2‖ ≤ h * R := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
          exact mul_le_mul_of_nonneg_left hz2 hh0.le
        have h3 : h * R ≤ C / 4 := by
          have hle : R ≤ R + M_Δ + D_max + 2 := by dsimp [D_max]; linarith [hMΔ_pos, abs_nonneg D_i]
          exact (mul_le_mul_of_nonneg_left hle hh0.le).trans hhh_C.le
        exact (norm_add_le _ _).trans (by linarith)
      have hkz := (hk_i i₀).2 ((x₀ : ℂ) + z.1, (w₀ : ℂ) + z.2) him hw_bd
      exact ⟨hkz.2.1, hkz.2.2.1, hkz.2.2.2.1, hkz.2.2.2.2⟩
    have hWζ := hW_at ζ hζ1 hζ2
    have hW0 := hW_at (0, 0) (by simp [hR.le]) (by simp [hR.le])
    set W0 := kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign i₀) (b k) ((x₀ : ℂ), (w₀ : ℂ))
    set Wζ := kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign i₀) (b k) ((x₀ : ℂ) + ζ.1, (w₀ : ℂ) + ζ.2)
    have hW0_eq : kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign i₀) (b k) ((x₀ : ℂ) + 0, (w₀ : ℂ) + 0) = W0 := by
      simp [W0]
    rw [hW0_eq] at hW0
    -- Bound `‖Wζ.2 - w₀‖ ≤ M_Δ` and `‖Wζ.2 - W0.2‖ ≤ M_Δ`
    have hWζ_sub : ‖Wζ.2 - (w₀ : ℂ)‖ ≤ R + D_max * E_R + 1 := by
      have h1 : Wζ.2 - (w₀ : ℂ) =
          (Wζ.2 - (((w₀ : ℂ) + ζ.2) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + ζ.1)))) +
          (ζ.2 + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + ζ.1))) := by ring
      rw [h1]
      have ht1 := norm_add_le
        (Wζ.2 - (((w₀ : ℂ) + ζ.2) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + ζ.1))))
        (ζ.2 + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + ζ.1)))
      have ht2 := norm_add_le ζ.2 ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + ζ.1)))
      have hsin_b : ‖(α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + ζ.1))‖ ≤ D_max * E_R := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hα_bd (hsin_ball_bd x₀ ζ.1 hζ1) (norm_nonneg _) (by dsimp [D_max]; positivity)
      linarith [hWζ.2.2.2]
    have hW0_sub : ‖W0.2 - (w₀ : ℂ)‖ ≤ D_max * E_R + 1 := by
      have h1 : W0.2 - (w₀ : ℂ) =
          (W0.2 - (((w₀ : ℂ) + 0) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + 0)))) +
          (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + 0)) := by ring
      rw [h1]
      have ht1 := norm_add_le
        (W0.2 - (((w₀ : ℂ) + 0) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + 0))))
        ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + 0)))
      have hsin_b : ‖(α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + 0))‖ ≤ D_max * E_R := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hα_bd (hsin_ball_bd x₀ 0 (by simp [hR.le])) (norm_nonneg _) (by dsimp [D_max]; positivity)
      linarith [hW0.2.2.2]
    have hΔW_bd : ‖Wζ.2 - W0.2‖ ≤ M_Δ := by
      have h1 : Wζ.2 - W0.2 = (Wζ.2 - (w₀ : ℂ)) - (W0.2 - (w₀ : ℂ)) := by ring
      rw [h1]
      have := norm_sub_le (Wζ.2 - (w₀ : ℂ)) (W0.2 - (w₀ : ℂ))
      dsimp [M_Δ]; linarith
    -- Show `h * Wζ.2` is within `|s₀| / 8` of `s_n` (hence within `3 |s₀| / 8` of `s₀`), so `Wζ.2` is in the `σ`-sector
    have hhWζ_diff : ‖(h : ℂ) * Wζ.2 - (s_n : ℂ)‖ < |s₀| / 8 := by
      rw [hsn_eq, Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
      have hle : R + D_max * E_R + 1 ≤ R + M_Δ + D_max + 2 := by
        dsimp [M_Δ, D_max]; linarith [show 0 ≤ (|D_i| + 1) * E_R by positivity, abs_nonneg D_i]
      exact (mul_le_mul_of_nonneg_left (hWζ_sub.trans hle) hh0.le).trans_lt hhh_s
    have hhW0_diff : ‖(h : ℂ) * W0.2 - (s_n : ℂ)‖ < |s₀| / 8 := by
      rw [hsn_eq, Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
      have hle : D_max * E_R + 1 ≤ R + M_Δ + D_max + 2 := by
        dsimp [M_Δ, D_max]; linarith [show 0 ≤ (|D_i| + 1) * E_R by positivity, abs_nonneg D_i]
      exact (mul_le_mul_of_nonneg_left (hW0_sub.trans hle) hh0.le).trans_lt hhh_s
    have hhWζ_s0 : ‖(h : ℂ) * Wζ.2 - (s₀ : ℂ)‖ < 3 * |s₀| / 8 := by
      have h1 : (h : ℂ) * Wζ.2 - (s₀ : ℂ) = ((h : ℂ) * Wζ.2 - (s_n : ℂ)) + ((s_n : ℂ) - (s₀ : ℂ)) := by ring
      rw [h1]
      have := norm_add_le ((h : ℂ) * Wζ.2 - (s_n : ℂ)) ((s_n : ℂ) - (s₀ : ℂ))
      have h2 : ‖(s_n : ℂ) - (s₀ : ℂ)‖ = |s_n - s₀| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hhW0_norm : |s₀| / 2 < ‖(h : ℂ) * W0.2‖ := by
      have h1 : ‖(h : ℂ) * W0.2 - (s₀ : ℂ)‖ < 3 * |s₀| / 8 := by
        have ha : (h : ℂ) * W0.2 - (s₀ : ℂ) = ((h : ℂ) * W0.2 - (s_n : ℂ)) + ((s_n : ℂ) - (s₀ : ℂ)) := by ring
        rw [ha]
        have := norm_add_le ((h : ℂ) * W0.2 - (s_n : ℂ)) ((s_n : ℂ) - (s₀ : ℂ))
        have h2 : ‖(s_n : ℂ) - (s₀ : ℂ)‖ = |s_n - s₀| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        linarith
      have h2 := norm_sub_norm_le (s₀ : ℂ) ((h : ℂ) * W0.2)
      rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h2
      linarith [abs_pos.mpr hs₀]
    have hre_ge : 5 * |s₀| / 8 < σ * (h * Wζ.2.re) := by
      have h1 : abs (σ * (h * Wζ.2.re) - σ * s₀) < 3 * |s₀| / 8 := by
        rw [show σ * (h * Wζ.2.re) - σ * s₀ = σ * (h * Wζ.2.re - s₀) by ring, abs_mul]
        have hσ1 : |σ| = 1 := by rcases hσ_cases with h | h <;> simp [h]
        rw [hσ1, one_mul]
        have hre_eq : ((h : ℂ) * Wζ.2 - (s₀ : ℂ)).re = h * Wζ.2.re - s₀ := by simp
        rw [← hre_eq]
        exact (Complex.abs_re_le_norm _).trans_lt hhWζ_s0
      rw [hσ_abs] at h1
      linarith only [(abs_lt.mp h1).1]
    have him_lt : h * |Wζ.2.im| < 3 * |s₀| / 8 := by
      have him_eq : ((h : ℂ) * Wζ.2 - (s₀ : ℂ)).im = h * Wζ.2.im := by simp
      have h1 : |h * Wζ.2.im| < 3 * |s₀| / 8 := by
        rw [← him_eq]; exact (Complex.abs_im_le_norm _).trans_lt hhWζ_s0
      rwa [abs_mul, abs_of_pos hh0] at h1
    have hsec_re : 0 < σ * Wζ.2.re := by
      have : 0 < h * (σ * Wζ.2.re) := by linarith only [hre_ge, abs_pos.mpr hs₀]
      exact (mul_pos_iff_of_pos_left hh0).mp this
    have hsec_im : |Wζ.2.im| < σ * Wζ.2.re := by
      have : h * |Wζ.2.im| < h * (σ * Wζ.2.re) := by linarith only [him_lt, hre_ge, abs_pos.mpr hs₀]
      exact lt_of_mul_lt_mul_left this hh0.le
    have hhWζ_2C : ‖(h : ℂ) * Wζ.2‖ ≤ 2 * C := by
      have h1 := norm_add_le ((h : ℂ) * Wζ.2 - (s₀ : ℂ)) (s₀ : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h1
      linarith only [h1, hhWζ_s0, hs₀C, abs_pos.mpr hs₀]
    have hdel_ζ := hdel.2.2.2.2.1 i₀ σ hσ_cases Wζ.2 hsec_re hsec_im hhWζ_2C
    have hu_le : ‖(Wζ.2 - W0.2) / W0.2‖ ≤ 1 / 2 := by
      have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
      rw [show (Wζ.2 - W0.2) / W0.2 = ((h : ℂ) * (Wζ.2 - W0.2)) / ((h : ℂ) * W0.2) by
        rw [mul_div_mul_left _ _ hh_c], norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
      have hnum : h * ‖Wζ.2 - W0.2‖ < |s₀| / 8 := by
        have hle : M_Δ ≤ R + M_Δ + D_max + 2 := by dsimp [D_max]; linarith only [hR, abs_nonneg D_i]
        exact (mul_le_mul_of_nonneg_left (hΔW_bd.trans hle) hh0.le).trans_lt hhh_s
      rw [div_le_iff₀ (lt_trans (by positivity) hhW0_norm)]
      linarith only [hnum, hhW0_norm, abs_pos.mpr hs₀]
    exact ⟨hWζ.1, hWζ.2.1, hWζ.2.2.1, hWζ.2.2.2, hsec_re, hsec_im, hhWζ_2C,
      hdel_ζ.2.1, hdel_ζ.2.2, hΔW_bd, hu_le⟩
  constructor
  · -- Part 1: Uniform convergence on `closedBall (0, 0) R`
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set η : ℝ := min 1 (min (ε / 16) (ε * |s₀| / (16 * (1 + |s₀|))))
    have hη0 : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hη1 : η ≤ 1 := min_le_left _ _
    have hhexp : Tendsto (fun n => 2 * M_del * Real.exp (-c_exp / Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n)))) atTop (𝓝 0) := by
      have hhs_gt : Tendsto (fun n => Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n))) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_zero ?_
        filter_upwards [hsector_ev η hη0 hη1] with n hn; exact hn.1
      have hinv : Tendsto (fun h : ℝ => c_exp / h) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop hc_exp tendsto_inv_nhdsGT_zero
      have h1 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv).comp hhs_gt).const_mul (2 * M_del)
      rw [mul_zero] at h1
      exact h1.congr fun n => by simp [Function.comp_apply, neg_div]
    have haux_ev : ∀ᶠ n in atTop,
        let h := Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n))
        let s_n := (pre.sec (ks n)).action (h_mult (ks n)) (zs n)
        let α := SmallParameterStandardMap.normSlope (if i₀ then d_plus else d_minus) b (ks n)
        let q_n : ℝ := 2 * Real.pi * (pre.phaseLift (ks n) (zs n) + if s_n < 0 then (1 / 2 : ℝ) else 0)
        2 * M_del * Real.exp (-c_exp / h) < ε / 8 ∧
        8 * h * M_Δ ^ 2 / |s₀| ^ 2 < ε / 8 ∧
        |s_n - s₀| < ε * |s₀| ^ 2 / (32 * M_Δ) ∧
        h * (D_max * E_R + 1) < ε * |s₀| ^ 2 / (32 * M_Δ) ∧
        |α - D_i| * (2 * E_R) < min (ε / 4) (ε * |s₀| / 16) ∧
        2 * D_max * E_R * dist (q_n : SmallParameterStandardMap.RadianCircle) (q₀ : SmallParameterStandardMap.RadianCircle) < min (ε / 4) (ε * |s₀| / 16) := by
      have h1 := hhexp.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))
      have h2 := (((hh_zero.const_mul 8).mul_const (M_Δ ^ 2)).div_const (|s₀| ^ 2)).eventually
        (Iio_mem_nhds (show 8 * 0 * M_Δ ^ 2 / |s₀| ^ 2 < ε / 8 by rw [mul_zero, zero_mul, zero_div]; positivity))
      have h3 := hs_lim.eventually (Metric.ball_mem_nhds s₀ (show 0 < ε * |s₀| ^ 2 / (32 * M_Δ) by positivity))
      have h4 := (hh_zero.mul_const (D_max * E_R + 1)).eventually
        (Iio_mem_nhds (show (0 : ℝ) * (D_max * E_R + 1) < ε * |s₀| ^ 2 / (32 * M_Δ) by
          rw [zero_mul]; positivity))
      have h5 := hα_lim.eventually (Metric.ball_mem_nhds D_i
        (show 0 < min (ε / 4) (ε * |s₀| / 16) / (2 * E_R) by positivity))
      have h6 := hq_lim.eventually (Metric.ball_mem_nhds (q₀ : SmallParameterStandardMap.RadianCircle)
        (show 0 < min (ε / 4) (ε * |s₀| / 16) / (2 * D_max * E_R) by positivity))
      filter_upwards [h1, h2, h3, h4, h5, h6] with n h1n h2n h3n h4n h5n h6n
      refine ⟨h1n, h2n, by simpa [Metric.mem_ball, Real.dist_eq] using h3n, h4n, ?_, ?_⟩
      · have hαd : |SmallParameterStandardMap.normSlope (if i₀ then d_plus else d_minus) b (ks n) - D_i| <
            min (ε / 4) (ε * |s₀| / 16) / (2 * E_R) := by simpa [Metric.mem_ball, Real.dist_eq] using h5n
        exact (lt_div_iff₀ (by positivity)).mp hαd
      · have hqd : dist ((2 * Real.pi * (pre.phaseLift (ks n) (zs n) +
            if (pre.sec (ks n)).action (h_mult (ks n)) (zs n) < 0 then (1 / 2 : ℝ) else 0) : ℝ) : SmallParameterStandardMap.RadianCircle)
            (q₀ : SmallParameterStandardMap.RadianCircle) < min (ε / 4) (ε * |s₀| / 16) / (2 * D_max * E_R) := by
          simpa [Metric.mem_ball] using h6n
        rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hqd
    filter_upwards [hsector_ev η hη0 hη1, haux_ev] with n hsec haux
    obtain ⟨hh0, hhm, hα_bd, hsn_dist, hsgn_neg, hh_sm_n, hball⟩ := hsec
    obtain ⟨hexp_lt, hquad_lt, hsn_lt, hW0h_lt, hα_lt, hq_lt⟩ := haux
    set k := ks n; set K := SmallParameterStandardMap.K k; set h := Splitting.R01.hSaddle K
    set x₀ := pre.phaseLift k (zs n); set w₀ := (pre.sec k).energy (zs n)
    set s_n := (pre.sec k).action (h_mult k) (zs n)
    set α := SmallParameterStandardMap.normSlope (if i₀ then d_plus else d_minus) b k
    set q_n : ℝ := 2 * Real.pi * (x₀ + if s_n < 0 then (1 / 2 : ℝ) else 0)
    intro ζ hζ
    have hζ1 : ‖ζ.1‖ ≤ R := (le_max_left _ _).trans (by simpa [Metric.mem_closedBall, Prod.dist_eq] using hζ)
    have h0_in : ((0 : ℂ), (0 : ℂ)) ∈ Metric.closedBall ((0 : ℂ), (0 : ℂ)) R := by simp [hR.le]
    have hBζ := hball ζ hζ
    have hB0 := hball (0, 0) h0_in
    set W0 := kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign i₀) (b k) ((x₀ : ℂ), (w₀ : ℂ))
    set Wζ := kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign i₀) (b k) ((x₀ : ℂ) + ζ.1, (w₀ : ℂ) + ζ.2)
    simp only [add_zero] at hB0
    rw [limitingCenteredPhysicalStep_eq D_plus D_minus hs₀ i₀ q₀ p₀ ζ]
    dsimp only
    rw [pre.sectionLiftStep_eq, pre.sectionLiftStep_eq]
    simp only [sectionLiftStep, delayMap]
    set Δw : ℂ := ζ.2 + ((s₀ / |s₀| * D_i : ℝ) : ℂ) *
      (Complex.sin ((q₀ : ℂ) + 2 * (Real.pi : ℂ) * ζ.1) - Complex.sin (q₀ : ℂ))
    have hsin_sign : ∀ z : ℂ, Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + z)) =
        (σ : ℂ) * Complex.sin ((q_n : ℂ) + 2 * (Real.pi : ℂ) * z) := fun z => by
      dsimp [q_n, σ]
      rcases lt_or_gt_of_ne hs₀ with hneg | hpos
      · have hsn_neg : s_n < 0 := hsgn_neg.mpr hneg
        simp only [hsn_neg, not_lt.mpr hneg.le, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one]
        have harg : ((2 * Real.pi * (x₀ + 1 / 2) : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * z =
            2 * (Real.pi : ℂ) * ((x₀ : ℂ) + z) + (Real.pi : ℂ) := by push_cast; ring
        rw [harg, Complex.sin_add_pi]; ring
      · have hsn_nn : ¬(s_n < 0) := fun h => not_lt.mpr hpos.le (hsgn_neg.mp h)
        simp only [hpos, hsn_nn, ↓reduceIte, add_zero, Complex.ofReal_one, one_mul]
        congr 1; push_cast; ring
    have hΔw_err : ‖(Wζ.2 - W0.2) - Δw‖ < min (ε * (3 / 4)) (ε * |s₀| / 4) := by
      set eζ := Wζ.2 - (((w₀ : ℂ) + ζ.2) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + ζ.1)))
      set e0 := W0.2 - ((w₀ : ℂ) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ)))
      have hdecomp : (Wζ.2 - W0.2) - Δw = (eζ - e0) +
          ((α - D_i : ℝ) : ℂ) * (Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + ζ.1)) - Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ))) +
          ((σ * D_i : ℝ) : ℂ) * ((Complex.sin ((q_n : ℂ) + 2 * (Real.pi : ℂ) * ζ.1) - Complex.sin ((q₀ : ℂ) + 2 * (Real.pi : ℂ) * ζ.1)) -
            (Complex.sin (q_n : ℂ) - Complex.sin (q₀ : ℂ))) := by
        have h1 := hsin_sign ζ.1
        have h2 := hsin_sign 0
        simp only [add_zero, mul_zero] at h2
        dsimp [Δw, eζ, e0]; rw [← hσ_eq_div, h1, h2]; push_cast; ring
      rw [hdecomp]
      have h1 : ‖eζ - e0‖ < 2 * η := by
        have hsub := norm_sub_le eζ e0; linarith only [hsub, hBζ.2.2.2.1, hB0.2.2.2.1]
      have h2 : ‖((α - D_i : ℝ) : ℂ) * (Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + ζ.1)) -
          Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ)))‖ ≤ |α - D_i| * (2 * E_R) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hs1 := hsin_ball_bd x₀ ζ.1 hζ1
        have hs0 := hsin_ball_bd x₀ 0 (by simp [hR.le])
        simp only [add_zero] at hs0
        have hsb := (norm_sub_le _ _).trans (add_le_add hs1 hs0)
        exact mul_le_mul_of_nonneg_left (by linarith only [hsb]) (abs_nonneg _)
      have h3 : ‖((σ * D_i : ℝ) : ℂ) * ((Complex.sin ((q_n : ℂ) + 2 * (Real.pi : ℂ) * ζ.1) -
            Complex.sin ((q₀ : ℂ) + 2 * (Real.pi : ℂ) * ζ.1)) - (Complex.sin (q_n : ℂ) - Complex.sin (q₀ : ℂ)))‖ ≤
          2 * D_max * E_R * dist (q_n : SmallParameterStandardMap.RadianCircle) (q₀ : SmallParameterStandardMap.RadianCircle) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hσ1 : |σ| = 1 := by rcases hσ_cases with h | h <;> simp [h]
        rw [hσ1, one_mul]
        have ha := norm_complex_sin_sub_le_of_radianCircle (q₁ := q_n) (q₂ := q₀) (z := 2 * (Real.pi : ℂ) * ζ.1)
          (R := 2 * Real.pi * R) (by rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos Real.pi_pos]; exact mul_le_mul_of_nonneg_left hζ1 Real.two_pi_pos.le)
        have hb := norm_complex_sin_sub_le_of_radianCircle (q₁ := q_n) (q₂ := q₀) (z := 0)
          (R := 2 * Real.pi * R) (by simp; positivity)
        simp only [add_zero] at hb
        have htri := (norm_sub_le _ _).trans (add_le_add ha hb)
        have hDi_le : |D_i| ≤ D_max := by dsimp [D_max]; linarith only []
        have hfac : |D_i| * (2 * E_R * dist (q_n : SmallParameterStandardMap.RadianCircle) (q₀ : SmallParameterStandardMap.RadianCircle)) ≤
            2 * D_max * E_R * dist (q_n : SmallParameterStandardMap.RadianCircle) (q₀ : SmallParameterStandardMap.RadianCircle) := by
          have : 0 ≤ E_R * dist (q_n : SmallParameterStandardMap.RadianCircle) (q₀ : SmallParameterStandardMap.RadianCircle) := by positivity
          nlinarith only [hDi_le, this]
        calc |D_i| * ‖(Complex.sin ((q_n : ℂ) + 2 * (Real.pi : ℂ) * ζ.1) - Complex.sin ((q₀ : ℂ) + 2 * (Real.pi : ℂ) * ζ.1)) -
              (Complex.sin (q_n : ℂ) - Complex.sin (q₀ : ℂ))‖
            ≤ |D_i| * (E_R * dist (q_n : SmallParameterStandardMap.RadianCircle) (q₀ : SmallParameterStandardMap.RadianCircle) +
                E_R * dist (q_n : SmallParameterStandardMap.RadianCircle) (q₀ : SmallParameterStandardMap.RadianCircle)) :=
              mul_le_mul_of_nonneg_left htri (abs_nonneg _)
          _ = |D_i| * (2 * E_R * dist (q_n : SmallParameterStandardMap.RadianCircle) (q₀ : SmallParameterStandardMap.RadianCircle)) := by ring
          _ ≤ 2 * D_max * E_R * dist (q_n : SmallParameterStandardMap.RadianCircle) (q₀ : SmallParameterStandardMap.RadianCircle) := hfac
      have htri : ‖(eζ - e0) +
          ((α - D_i : ℝ) : ℂ) * (Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + ζ.1)) - Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ))) +
          ((σ * D_i : ℝ) : ℂ) * ((Complex.sin ((q_n : ℂ) + 2 * (Real.pi : ℂ) * ζ.1) - Complex.sin ((q₀ : ℂ) + 2 * (Real.pi : ℂ) * ζ.1)) -
            (Complex.sin (q_n : ℂ) - Complex.sin (q₀ : ℂ)))‖ ≤
          ‖eζ - e0‖ +
          ‖((α - D_i : ℝ) : ℂ) * (Complex.sin (2 * (Real.pi : ℂ) * ((x₀ : ℂ) + ζ.1)) - Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ)))‖ +
          ‖((σ * D_i : ℝ) : ℂ) * ((Complex.sin ((q_n : ℂ) + 2 * (Real.pi : ℂ) * ζ.1) - Complex.sin ((q₀ : ℂ) + 2 * (Real.pi : ℂ) * ζ.1)) -
            (Complex.sin (q_n : ℂ) - Complex.sin (q₀ : ℂ)))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h2η_1 : 2 * η ≤ ε / 8 := by
        have hle : η ≤ ε / 16 := (min_le_right _ _).trans (min_le_left _ _); linarith only [hle]
      have h2η_2 : 2 * η ≤ ε * |s₀| / 8 := by
        have h1 : η ≤ ε * |s₀| / (16 * (1 + |s₀|)) := (min_le_right _ _).trans (min_le_right _ _)
        have h2 : ε * |s₀| / (16 * (1 + |s₀|)) ≤ ε * |s₀| / 16 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [abs_pos.mpr hs₀])
        linarith only [h1, h2]
      refine lt_min ?_ ?_
      · linarith only [htri, h1, h2, h3, h2η_1, hα_lt.trans_le (min_le_left _ _), hq_lt.trans_le (min_le_left _ _), hε]
      · linarith only [htri, h1, h2, h3, h2η_2, hα_lt.trans_le (min_le_right _ _), hq_lt.trans_le (min_le_right _ _)]
    -- Bound the first coordinate `(Wζ.1 + P(Wζ.2)) - (W0.1 + P(W0.2)) - (ζ.1 + Δw / s₀)`
    have hfst_err : ‖((Wζ.1 + delayHolo pack ρ₂_s loc K (b k) i₀ Wζ.2) -
        (W0.1 + delayHolo pack ρ₂_s loc K (b k) i₀ W0.2)) - (ζ.1 + Δw / (s₀ : ℂ))‖ < ε := by
      have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
      have hs₀_c : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₀
      set u : ℂ := (Wζ.2 - W0.2) / W0.2
      have hlog_diff : Complex.log ((σ : ℂ) * Wζ.2) - Complex.log ((σ : ℂ) * W0.2) = Complex.log (1 + u) := by
        have hσ_c : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rcases hσ_cases with h | h <;> simp [h])
        have hre : 0 < ((σ : ℂ) * W0.2).re := by simpa using hB0.2.2.2.2.1
        have hu_eq : ((σ : ℂ) * Wζ.2 - (σ : ℂ) * W0.2) / ((σ : ℂ) * W0.2) = u := by
          dsimp [u]; rw [← mul_sub, mul_div_mul_left _ _ hσ_c]
        have := complex_log_sub_eq_log_one_add hre (by rw [hu_eq]; exact hBζ.2.2.2.2.2.2.2.2.2.2)
        rwa [hu_eq] at this
      have hW0_sub : ‖W0.2 - (w₀ : ℂ)‖ ≤ D_max * E_R + 1 := by
        have h1 : W0.2 - (w₀ : ℂ) =
            (W0.2 - ((w₀ : ℂ) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ)))) +
            (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ)) := by ring
        rw [h1]
        have hsin_b : ‖(α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ))‖ ≤ D_max * E_R := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have := hsin_ball_bd x₀ 0 (by simp [hR.le]); simp only [add_zero] at this
          exact mul_le_mul hα_bd this (norm_nonneg _) (by dsimp [D_max]; positivity)
        have h1 := norm_add_le (W0.2 - ((w₀ : ℂ) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ))))
          ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ)))
        linarith only [h1, hsin_b, hB0.2.2.2.1, hη1]
      have hsn_eq : s_n = h * w₀ := by dsimp [s_n, SmallParameterStandardMap.ReturnSection.action, w₀]; rw [hhm]
      have hhW0_norm : |s₀| / 2 < ‖(h : ℂ) * W0.2‖ := by
        have h1 : ‖(h : ℂ) * W0.2 - (s₀ : ℂ)‖ < |s₀| / 4 + h * (D_max * E_R + 1) := by
          have ha : (h : ℂ) * W0.2 - (s₀ : ℂ) = (h : ℂ) * (W0.2 - (w₀ : ℂ)) + ((s_n : ℂ) - (s₀ : ℂ)) := by
            rw [hsn_eq]; push_cast; ring
          rw [ha]
          have hb : ‖(h : ℂ) * (W0.2 - (w₀ : ℂ))‖ ≤ h * (D_max * E_R + 1) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
            exact mul_le_mul_of_nonneg_left hW0_sub hh0.le
          have hc : ‖(s_n : ℂ) - (s₀ : ℂ)‖ = |s_n - s₀| := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hd := norm_add_le ((h : ℂ) * (W0.2 - (w₀ : ℂ))) ((s_n : ℂ) - (s₀ : ℂ))
          linarith only [hd, hb, hc, hsn_dist]
        have h2 := norm_sub_norm_le (s₀ : ℂ) ((h : ℂ) * W0.2)
        rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h2
        have h3 : h * (D_max * E_R + 1) < |s₀| / 4 := by
          have h4 := hh_sm_n.trans_le (min_le_left _ _)
          have hle : D_max * E_R + 1 ≤ R + M_Δ + D_max + 2 := by
            dsimp [M_Δ, D_max]; linarith only [hR, show 0 ≤ (|D_i| + 1) * E_R by positivity, abs_nonneg D_i]
          exact (mul_le_mul_of_nonneg_left hle hh0.le).trans_lt (by linarith only [h4, abs_pos.mpr hs₀])
        linarith only [h1, h2, h3, abs_pos.mpr hs₀]
      have hW0_ne : W0.2 ≠ 0 := fun h0 => by simp [h0] at hhW0_norm; linarith only [hhW0_norm, abs_pos.mpr hs₀]
      have hsplit : ((Wζ.1 + delayHolo pack ρ₂_s loc K (b k) i₀ Wζ.2) -
          (W0.1 + delayHolo pack ρ₂_s loc K (b k) i₀ W0.2)) - (ζ.1 + Δw / (s₀ : ℂ)) =
          ((Wζ.1 - ((x₀ : ℂ) + ζ.1)) - (W0.1 - (x₀ : ℂ))) +
          ((delayHolo pack ρ₂_s loc K (b k) i₀ Wζ.2 - delayHolo pack ρ₂_s loc K (b k) i₀ W0.2) -
            (h : ℂ)⁻¹ * Complex.log (1 + u)) +
          ((h : ℂ)⁻¹ * (Complex.log (1 + u) - u)) +
          ((Wζ.2 - W0.2) * ((s₀ : ℂ) - (h : ℂ) * W0.2) / (((h : ℂ) * W0.2) * (s₀ : ℂ))) +
          (((Wζ.2 - W0.2) - Δw) / (s₀ : ℂ)) := by
        have hinv_u : (h : ℂ)⁻¹ * u = (Wζ.2 - W0.2) / ((h : ℂ) * W0.2) := by
          dsimp [u]; field_simp [hh_c, hW0_ne]
        rw [mul_sub (h : ℂ)⁻¹, hinv_u]
        field_simp [hh_c, hW0_ne, hs₀_c]; ring
      rw [hsplit]
      have ht1 : ‖(Wζ.1 - ((x₀ : ℂ) + ζ.1)) - (W0.1 - (x₀ : ℂ))‖ < ε / 8 := by
        have hsub := norm_sub_le (Wζ.1 - ((x₀ : ℂ) + ζ.1)) (W0.1 - (x₀ : ℂ))
        have hη_le : η ≤ ε / 16 := (min_le_right _ _).trans (min_le_left _ _)
        linarith only [hsub, hBζ.2.2.1, hB0.2.2.1, hη_le]
      have ht2 : ‖(delayHolo pack ρ₂_s loc K (b k) i₀ Wζ.2 - delayHolo pack ρ₂_s loc K (b k) i₀ W0.2) -
          (h : ℂ)⁻¹ * Complex.log (1 + u)‖ < ε / 8 := by
        set c₀ : ℂ := (delayConst pack ρ₂_s loc K (b k) i₀ (if 0 < σ then i₀ else !i₀) : ℂ)
        have hrew : (delayHolo pack ρ₂_s loc K (b k) i₀ Wζ.2 - delayHolo pack ρ₂_s loc K (b k) i₀ W0.2) -
            (h : ℂ)⁻¹ * Complex.log (1 + u) =
            (delayHolo pack ρ₂_s loc K (b k) i₀ Wζ.2 - (c₀ + (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * Wζ.2))) -
            (delayHolo pack ρ₂_s loc K (b k) i₀ W0.2 - (c₀ + (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * W0.2))) := by
          rw [← hlog_diff]; ring
        rw [hrew]
        have hsub := norm_sub_le (delayHolo pack ρ₂_s loc K (b k) i₀ Wζ.2 - (c₀ + (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * Wζ.2)))
          (delayHolo pack ρ₂_s loc K (b k) i₀ W0.2 - (c₀ + (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * W0.2)))
        linarith only [hsub, hBζ.2.2.2.2.2.2.2.2.1, hB0.2.2.2.2.2.2.2.2.1, hexp_lt]
      have ht3 : ‖(h : ℂ)⁻¹ * (Complex.log (1 + u) - u)‖ < ε / 8 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
        have hlu := norm_complex_log_one_add_sub_le hBζ.2.2.2.2.2.2.2.2.2.2
        have hu_bd : ‖u‖ ≤ 2 * h * M_Δ / |s₀| := by
          dsimp [u]
          rw [show (Wζ.2 - W0.2) / W0.2 = ((h : ℂ) * (Wζ.2 - W0.2)) / ((h : ℂ) * W0.2) by
            rw [mul_div_mul_left _ _ hh_c], norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
          calc h * ‖Wζ.2 - W0.2‖ / ‖(h : ℂ) * W0.2‖
              ≤ h * M_Δ / (|s₀| / 2) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hBζ.2.2.2.2.2.2.2.2.2.1 hh0.le)
                  (by positivity) hhW0_norm.le
            _ = 2 * h * M_Δ / |s₀| := by ring
        calc h⁻¹ * ‖Complex.log (1 + u) - u‖ ≤ h⁻¹ * (2 * ‖u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hlu (by positivity)
          _ ≤ h⁻¹ * (2 * (2 * h * M_Δ / |s₀|) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_bd 2) (by norm_num)) (by positivity)
          _ = 8 * h * M_Δ ^ 2 / |s₀| ^ 2 := by field_simp [hh0.ne', (abs_pos.mpr hs₀).ne']; ring
          _ < ε / 8 := hquad_lt
      have ht4 : ‖(Wζ.2 - W0.2) * ((s₀ : ℂ) - (h : ℂ) * W0.2) / (((h : ℂ) * W0.2) * (s₀ : ℂ))‖ < ε / 8 := by
        have hdiff_s0 : ‖(s₀ : ℂ) - (h : ℂ) * W0.2‖ < ε * |s₀| ^ 2 / (16 * M_Δ) := by
          rw [norm_sub_rev]
          have ha : (h : ℂ) * W0.2 - (s₀ : ℂ) = (h : ℂ) * (W0.2 - (w₀ : ℂ)) + ((s_n : ℂ) - (s₀ : ℂ)) := by
            rw [hsn_eq]; push_cast; ring
          rw [ha]
          have hb : ‖(h : ℂ) * (W0.2 - (w₀ : ℂ))‖ ≤ h * (D_max * E_R + 1) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
            exact mul_le_mul_of_nonneg_left hW0_sub hh0.le
          have hc : ‖(s_n : ℂ) - (s₀ : ℂ)‖ = |s_n - s₀| := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hd := norm_add_le ((h : ℂ) * (W0.2 - (w₀ : ℂ))) ((s_n : ℂ) - (s₀ : ℂ))
          have hadd : ε * |s₀| ^ 2 / (32 * M_Δ) + ε * |s₀| ^ 2 / (32 * M_Δ) = ε * |s₀| ^ 2 / (16 * M_Δ) := by
            field_simp [hMΔ_pos.ne']; ring
          linarith only [hd, hb, hc, hW0h_lt, hsn_lt, hadd]
        rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hnum : ‖Wζ.2 - W0.2‖ * ‖(s₀ : ℂ) - (h : ℂ) * W0.2‖ < M_Δ * (ε * |s₀| ^ 2 / (16 * M_Δ)) := by
          calc ‖Wζ.2 - W0.2‖ * ‖(s₀ : ℂ) - (h : ℂ) * W0.2‖
              ≤ M_Δ * ‖(s₀ : ℂ) - (h : ℂ) * W0.2‖ := mul_le_mul_of_nonneg_right hBζ.2.2.2.2.2.2.2.2.2.1 (norm_nonneg _)
            _ < M_Δ * (ε * |s₀| ^ 2 / (16 * M_Δ)) := mul_lt_mul_of_pos_left hdiff_s0 hMΔ_pos
        have hden : |s₀| ^ 2 / 2 < ‖(h : ℂ) * W0.2‖ * |s₀| := by nlinarith only [hhW0_norm, abs_pos.mpr hs₀]
        calc ‖Wζ.2 - W0.2‖ * ‖(s₀ : ℂ) - (h : ℂ) * W0.2‖ / (‖(h : ℂ) * W0.2‖ * |s₀|)
            < (M_Δ * (ε * |s₀| ^ 2 / (16 * M_Δ))) / (|s₀| ^ 2 / 2) :=
              (div_lt_div_of_pos_right hnum (by linarith only [hden, show 0 < |s₀| ^ 2 / 2 by positivity])).trans
                (div_lt_div_of_pos_left (by positivity) (by positivity) hden)
          _ = ε / 8 := by field_simp [hMΔ_pos.ne', (abs_pos.mpr hs₀).ne']; ring
      have ht5 : ‖((Wζ.2 - W0.2) - Δw) / (s₀ : ℂ)‖ < ε / 4 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_lt_iff₀ (abs_pos.mpr hs₀), div_mul_eq_mul_div]
        exact hΔw_err.trans_le (min_le_right _ _)
      have htri : ‖((Wζ.1 - ((x₀ : ℂ) + ζ.1)) - (W0.1 - (x₀ : ℂ))) +
          ((delayHolo pack ρ₂_s loc K (b k) i₀ Wζ.2 - delayHolo pack ρ₂_s loc K (b k) i₀ W0.2) -
            (h : ℂ)⁻¹ * Complex.log (1 + u)) +
          ((h : ℂ)⁻¹ * (Complex.log (1 + u) - u)) +
          ((Wζ.2 - W0.2) * ((s₀ : ℂ) - (h : ℂ) * W0.2) / (((h : ℂ) * W0.2) * (s₀ : ℂ))) +
          (((Wζ.2 - W0.2) - Δw) / (s₀ : ℂ))‖ ≤
          ‖(Wζ.1 - ((x₀ : ℂ) + ζ.1)) - (W0.1 - (x₀ : ℂ))‖ +
          ‖(delayHolo pack ρ₂_s loc K (b k) i₀ Wζ.2 - delayHolo pack ρ₂_s loc K (b k) i₀ W0.2) -
            (h : ℂ)⁻¹ * Complex.log (1 + u)‖ +
          ‖(h : ℂ)⁻¹ * (Complex.log (1 + u) - u)‖ +
          ‖(Wζ.2 - W0.2) * ((s₀ : ℂ) - (h : ℂ) * W0.2) / (((h : ℂ) * W0.2) * (s₀ : ℂ))‖ +
          ‖((Wζ.2 - W0.2) - Δw) / (s₀ : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
      linarith only [htri, ht1, ht2, ht3, ht4, ht5, hε]
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨by rw [norm_sub_rev]; exact hfst_err,
      by rw [norm_sub_rev]; exact (hΔw_err.trans_le (min_le_left _ _)).trans (by linarith only [hε])⟩
  · -- Part 2: Large-ball holomorphy and unit complex Jacobian determinant on `ball (0, 0) R`
    filter_upwards [hsector_ev 1 zero_lt_one le_rfl] with n hsec
    obtain ⟨_, _, _, _, _, _, hball⟩ := hsec
    set k := ks n; set K := SmallParameterStandardMap.K k
    set x₀ : ℂ := (pre.phaseLift k (zs n) : ℂ)
    set w₀ : ℂ := ((pre.sec k).energy (zs n) : ℂ)
    let F : ℂ × ℂ → ℂ × ℂ := sectionLiftStep pack ρ₂_s loc K (b k) i₀
    have hpt : ∀ ζ ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) R,
        DifferentiableAt ℂ (fun ξ : ℂ × ℂ =>
          let base := pre.sectionLiftStep_fn k i₀ (x₀, w₀)
          let shifted := pre.sectionLiftStep_fn k i₀ (x₀ + ξ.1, w₀ + ξ.2)
          (shifted.1 - base.1, shifted.2 - base.2)) ζ ∧
        let g : ℂ × ℂ → ℂ × ℂ := fun ξ =>
          let base := pre.sectionLiftStep_fn k i₀ (x₀, w₀)
          let shifted := pre.sectionLiftStep_fn k i₀ (x₀ + ξ.1, w₀ + ξ.2)
          (shifted.1 - base.1, shifted.2 - base.2)
        (fderiv ℂ g ζ (1, 0)).1 * (fderiv ℂ g ζ (0, 1)).2 -
        (fderiv ℂ g ζ (0, 1)).1 * (fderiv ℂ g ζ (1, 0)).2 = 1 := fun ζ hζ => by
      have hB := hball ζ (Metric.ball_subset_closedBall hζ)
      set W := kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign i₀) (b k)
      set T := delayMap pack ρ₂_s loc K (b k) i₀
      have hT_props := delayShear_fderiv_and_norm (P := delayHolo pack ρ₂_s loc K (b k) i₀)
        (p := W (x₀ + ζ.1, w₀ + ζ.2)) (M_p := ‖deriv (delayHolo pack ρ₂_s loc K (b k) i₀) (W (x₀ + ζ.1, w₀ + ζ.2)).2‖)
        1 (Or.inl rfl) (norm_nonneg _) hB.2.2.2.2.2.2.2.1 le_rfl
      dsimp only at hT_props
      have hT_eq : (fun q : ℂ × ℂ => (q.1 + ((1 : ℝ) : ℂ) * delayHolo pack ρ₂_s loc K (b k) i₀ q.2, q.2)) = T := by
        funext q; simp [T, delayMap]
      rw [hT_eq] at hT_props
      have hF_diff : DifferentiableAt ℂ F (x₀ + ζ.1, w₀ + ζ.2) := hT_props.1.comp _ hB.1
      have hF_det : (jacMat F (x₀ + ζ.1, w₀ + ζ.2)).det = 1 := by
        have hcomp : jacMat F (x₀ + ζ.1, w₀ + ζ.2) =
            jacMat T (W (x₀ + ζ.1, w₀ + ζ.2)) * jacMat W (x₀ + ζ.1, w₀ + ζ.2) :=
          jacMat_comp hT_props.1 hB.1
        rw [hcomp, Matrix.det_mul, hT_props.2.1, hB.2.1, mul_one]
      have hshift_eq : (fun ξ : ℂ × ℂ =>
            let base := pre.sectionLiftStep_fn k i₀ (x₀, w₀)
            let shifted := pre.sectionLiftStep_fn k i₀ (x₀ + ξ.1, w₀ + ξ.2)
            (shifted.1 - base.1, shifted.2 - base.2)) =
          fun ξ => F ((x₀, w₀) + ξ) - F (x₀, w₀) := by
        funext ξ; simp only [pre.sectionLiftStep_eq, F]; rfl
      dsimp only
      rw [hshift_eq]
      have hadd_der : HasFDerivAt (fun ξ : ℂ × ℂ => (x₀, w₀) + ξ) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) ζ :=
        (hasFDerivAt_id ζ).const_add (x₀, w₀)
      have hcomp_der : HasFDerivAt (fun ξ : ℂ × ℂ => F ((x₀, w₀) + ξ) - F (x₀, w₀))
          ((fderiv ℂ F (x₀ + ζ.1, w₀ + ζ.2)).comp (ContinuousLinearMap.id ℂ (ℂ × ℂ))) ζ := by
        have h1 := hF_diff.hasFDerivAt.comp ζ hadd_der
        exact h1.sub_const (F (x₀, w₀))
      refine ⟨hcomp_der.differentiableAt, ?_⟩
      rw [hcomp_der.fderiv]
      simpa [jacMat, Matrix.det_fin_two] using hF_det
    exact ⟨fun ζ hζ => (hpt ζ hζ).1.differentiableWithinAt, fun ζ hζ => (hpt ζ hζ).2⟩

/-! ## 4. Main Stage 6b1 exports (`centered_germ_limit` and `sectionLiftStep_holo_det_one` part 2) -/

/-- Proves the `centered_germ_limit` field of `ReturnGeomFamily` (`Defs.lean` L591–653). -/
theorem centered_germ_limit_of_preLimit {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2) (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C)
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s) (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    (ks : ℕ → ℝ) (D_plus D_minus : ℝ) (hks_pos : ∀ n, 0 < ks n) (hks_zero : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => SmallParameterStandardMap.normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => SmallParameterStandardMap.normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (zs : ℕ → SmallParameterStandardMap.Torus) (s₀ q₀ p₀ : ℝ) (i₀ : Bool) (hs₀ : s₀ ≠ 0) (hs₀C : |s₀| ≤ C)
    (hsh_eq : ∀ n, (pre.sec (ks n)).sheet (zs n) = i₀)
    (hs_lim : Tendsto (fun n => (pre.sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 s₀))
    (hq_lim : Tendsto (fun n => let s := (pre.sec (ks n)).action (h_mult (ks n)) (zs n);
      ((2 * Real.pi * (pre.phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : SmallParameterStandardMap.RadianCircle))
      atTop (𝓝 (q₀ : SmallParameterStandardMap.RadianCircle)))
    (hp_lim : Tendsto (fun n => let s := (pre.sec (ks n)).action (h_mult (ks n)) (zs n);
      let q_r := 2 * Real.pi * (pre.phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0);
      ((q_r - 2 * Real.pi * pre.delay (ks n) i₀ ((pre.sec (ks n)).energy (zs n)) : ℝ) : SmallParameterStandardMap.RadianCircle))
      atTop (𝓝 (p₀ : SmallParameterStandardMap.RadianCircle))) :
    (∀ R : ℝ, 0 < R → TendstoUniformlyOn
      (fun n (ζ : ℂ × ℂ) => let k := ks n; let x₀ : ℂ := (pre.phaseLift k (zs n) : ℂ);
        let w₀ : ℂ := ((pre.sec k).energy (zs n) : ℂ);
        let base := pre.sectionLiftStep_fn k i₀ (x₀, w₀); let shifted := pre.sectionLiftStep_fn k i₀ (x₀ + ζ.1, w₀ + ζ.2);
        (shifted.1 - base.1, shifted.2 - base.2))
      (SmallParameterStandardMap.limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀) atTop (Metric.closedBall ((0 : ℂ), (0 : ℂ)) R)) ∧
    ((∀ n, zs n ∈ pre.goodCarrier (ks n)) →
      let i_step : Bool := if 0 < s₀ then i₀ else !i₀
      let q_next : ℝ := 2 * q₀ - p₀ + 2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus i₀ / |s₀|) * Real.sin q₀
      let p_prev : ℝ := 2 * p₀ - q₀ + 2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus i_step / |s₀|) * Real.sin p₀
      (∀ᶠ n in atTop, (pre.sec (ks n)).sheet ((pre.sec (ks n)).returnMap (zs n)) = i_step) ∧
      Tendsto (fun n => (pre.sec (ks n)).action (h_mult (ks n)) ((pre.sec (ks n)).returnMap (zs n))) atTop (𝓝 s₀) ∧
      Tendsto (fun n => let z₁ := (pre.sec (ks n)).returnMap (zs n); let s₁ := (pre.sec (ks n)).action (h_mult (ks n)) z₁;
        ((2 * Real.pi * (pre.phaseLift (ks n) z₁ + if s₁ < 0 then (1 / 2 : ℝ) else 0) : ℝ) : SmallParameterStandardMap.RadianCircle))
        atTop (𝓝 (q_next : SmallParameterStandardMap.RadianCircle)) ∧
      Tendsto (fun n => let z₁ := (pre.sec (ks n)).returnMap (zs n); let s₁ := (pre.sec (ks n)).action (h_mult (ks n)) z₁;
        let q₁ := 2 * Real.pi * (pre.phaseLift (ks n) z₁ + if s₁ < 0 then (1 / 2 : ℝ) else 0);
        ((q₁ - 2 * Real.pi * pre.delay (ks n) ((pre.sec (ks n)).sheet z₁) ((pre.sec (ks n)).energy z₁) : ℝ) : SmallParameterStandardMap.RadianCircle))
        atTop (𝓝 (q₀ : SmallParameterStandardMap.RadianCircle)) ∧
      (∀ᶠ n in atTop, (pre.sec (ks n)).sheet (pre.returnInv (ks n) (zs n)) = i_step) ∧
      Tendsto (fun n => (pre.sec (ks n)).action (h_mult (ks n)) (pre.returnInv (ks n) (zs n))) atTop (𝓝 s₀) ∧
      Tendsto (fun n => let z₁ := pre.returnInv (ks n) (zs n); let s₁ := (pre.sec (ks n)).action (h_mult (ks n)) z₁;
        ((2 * Real.pi * (pre.phaseLift (ks n) z₁ + if s₁ < 0 then (1 / 2 : ℝ) else 0) : ℝ) : SmallParameterStandardMap.RadianCircle))
        atTop (𝓝 (p₀ : SmallParameterStandardMap.RadianCircle)) ∧
      Tendsto (fun n => let z₁ := pre.returnInv (ks n) (zs n); let s₁ := (pre.sec (ks n)).action (h_mult (ks n)) z₁;
        let q₁ := 2 * Real.pi * (pre.phaseLift (ks n) z₁ + if s₁ < 0 then (1 / 2 : ℝ) else 0);
        ((q₁ - 2 * Real.pi * pre.delay (ks n) ((pre.sec (ks n)).sheet z₁) ((pre.sec (ks n)).energy z₁) : ℝ) : SmallParameterStandardMap.RadianCircle))
        atTop (𝓝 (p_prev : SmallParameterStandardMap.RadianCircle))) := by
  refine ⟨fun R hR => (centered_germ_holo_and_uniform_limit hρ_pos hρ_lt loc pre hsplit hβ_lt hb_lower
    hks_pos hks_zero hDp hDm hs₀ hs₀C hsh_eq hs_lim hq_lim hR).1, fun hgood => ?_⟩
  dsimp only
  set i_step : Bool := if 0 < s₀ then i₀ else !i₀
  set q_next : ℝ := 2 * q₀ - p₀ + 2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus i₀ / |s₀|) * Real.sin q₀
  set p_prev : ℝ := 2 * p₀ - q₀ + 2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus i_step / |s₀|) * Real.sin p₀
  have hC0 : 0 < C := lt_of_lt_of_le (abs_pos.mpr hs₀) hs₀C
  have hks_gt : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_zero (Eventually.of_forall hks_pos)
  have hfast_lim : Tendsto (fun n => pre.fastLift (ks n) (zs n)) atTop
      (𝓝 (s₀, i₀, (q₀ : SmallParameterStandardMap.RadianCircle), (p₀ : SmallParameterStandardMap.RadianCircle))) := by
    have hp_lim' : Tendsto (fun n => (pre.fastLift (ks n) (zs n)).2.2.2) atTop (𝓝 (p₀ : SmallParameterStandardMap.RadianCircle)) := by
      refine hp_lim.congr fun n => ?_; dsimp [PreLimitReturnGeom.fastLift]; rw [hsh_eq n]
    have hsh_lim : Tendsto (fun n => (pre.fastLift (ks n) (zs n)).2.1) atTop (𝓝 i₀) :=
      tendsto_const_nhds.congr fun n => (hsh_eq n).symm
    exact hs_lim.prodMk_nhds (hsh_lim.prodMk_nhds (hq_lim.prodMk_nhds hp_lim'))
  have hT_lim : Tendsto (fun n => SmallParameterStandardMap.limitingMap D_plus D_minus (pre.fastLift (ks n) (zs n))) atTop
      (𝓝 (s₀, i_step, (q_next : SmallParameterStandardMap.RadianCircle), (q₀ : SmallParameterStandardMap.RadianCircle))) := by
    have hopen : IsOpen { x : SmallParameterStandardMap.LimitingState | x.1 ≠ 0 } := isOpen_ne.preimage continuous_fst
    have hcont := (continuousOn_limitingMap D_plus D_minus).continuousAt
      (hopen.mem_nhds (x := (s₀, i₀, (q₀ : SmallParameterStandardMap.RadianCircle), (p₀ : SmallParameterStandardMap.RadianCircle))) hs₀)
    have ht := hcont.tendsto.comp hfast_lim
    have hval : SmallParameterStandardMap.limitingMap D_plus D_minus
        (s₀, i₀, (q₀ : SmallParameterStandardMap.RadianCircle), (p₀ : SmallParameterStandardMap.RadianCircle)) =
        (s₀, i_step, (q_next : SmallParameterStandardMap.RadianCircle), (q₀ : SmallParameterStandardMap.RadianCircle)) := by
      unfold SmallParameterStandardMap.limitingMap; dsimp only; simp only [hs₀, ↓reduceIte, sineRad_coe]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      dsimp [q_next]
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
      congr 1; ring
    rwa [hval] at ht
  -- Forward propagation via `oneStep_fastLift_stateClose_ev`
  have hfwd_close : ∀ ε > 0, ∀ᶠ n in atTop,
      stateClose ε (pre.fastLift (ks n) ((pre.sec (ks n)).returnMap (zs n)))
        (SmallParameterStandardMap.limitingMap D_plus D_minus (pre.fastLift (ks n) (zs n))) := fun ε hε => by
    have h1step := oneStep_fastLift_stateClose_ev hρ_pos hρ_lt loc pre hsplit hβ_lt hb_lower
      hks_pos hks_zero hDp hDm (δ := |s₀| / 2) (B_s := (5 / 4 : ℝ) * C) (ε := ε)
      (by positivity) (by linarith) (by linarith) hε
    have hsn_in : ∀ᶠ n in atTop, |s₀| / 2 ≤ |(pre.sec (ks n)).action (h_mult (ks n)) (zs n)| ∧
        |(pre.sec (ks n)).action (h_mult (ks n)) (zs n)| ≤ (5 / 4 : ℝ) * C := by
      filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds s₀ (show 0 < min (|s₀| / 2) (C / 4) by positivity))] with n hn
      have hd : |(pre.sec (ks n)).action (h_mult (ks n)) (zs n) - s₀| < min (|s₀| / 2) (C / 4) := by
        simpa [Metric.mem_ball, Real.dist_eq] using hn
      have h1 := abs_sub_abs_le_abs_sub s₀ ((pre.sec (ks n)).action (h_mult (ks n)) (zs n))
      rw [abs_sub_comm] at h1
      have h2 := abs_sub_abs_le_abs_sub ((pre.sec (ks n)).action (h_mult (ks n)) (zs n)) s₀
      exact ⟨by linarith [hd.trans_le (min_le_left _ _)], by linarith [hd.trans_le (min_le_right _ _)]⟩
    filter_upwards [h1step, hsn_in] with n h1n ⟨hlo, hhi⟩
    exact h1n (zs n) (hgood n) hlo hhi
  have hfwd_sh : ∀ᶠ n in atTop, (pre.sec (ks n)).sheet ((pre.sec (ks n)).returnMap (zs n)) = i_step := by
    have hT_sh : ∀ᶠ n in atTop, (SmallParameterStandardMap.limitingMap D_plus D_minus (pre.fastLift (ks n) (zs n))).2.1 = i_step := by
      have ht := ((continuous_fst.comp continuous_snd).tendsto _).comp hT_lim
      exact ht.eventually (isOpen_discrete ({i_step} : Set Bool) |>.mem_nhds rfl)
    filter_upwards [hfwd_close 1 zero_lt_one, hT_sh] with n hcl hsh
    exact hcl.2.1.trans hsh
  have hfwd_s : Tendsto (fun n => (pre.sec (ks n)).action (h_mult (ks n)) ((pre.sec (ks n)).returnMap (zs n))) atTop (𝓝 s₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hT_s := ((continuous_fst.tendsto _).comp hT_lim).eventually (Metric.ball_mem_nhds s₀ (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hfwd_close (ε / 2) (half_pos hε)).and hT_s)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hcl, hTs⟩ := hN n hn
    have h1 : |(pre.sec (ks n)).action (h_mult (ks n)) ((pre.sec (ks n)).returnMap (zs n)) -
        (SmallParameterStandardMap.limitingMap D_plus D_minus (pre.fastLift (ks n) (zs n))).1| < ε / 2 := hcl.1
    have h2 : |(SmallParameterStandardMap.limitingMap D_plus D_minus (pre.fastLift (ks n) (zs n))).1 - s₀| < ε / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hTs
    rw [Real.dist_eq]
    have := abs_add_le ((pre.sec (ks n)).action (h_mult (ks n)) ((pre.sec (ks n)).returnMap (zs n)) -
      (SmallParameterStandardMap.limitingMap D_plus D_minus (pre.fastLift (ks n) (zs n))).1)
      ((SmallParameterStandardMap.limitingMap D_plus D_minus (pre.fastLift (ks n) (zs n))).1 - s₀)
    rw [sub_add_sub_cancel] at this; linarith
  have hfwd_q : Tendsto (fun n => (pre.fastLift (ks n) ((pre.sec (ks n)).returnMap (zs n))).2.2.1) atTop
      (𝓝 (q_next : SmallParameterStandardMap.RadianCircle)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hT_q := (((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hT_lim).eventually
      (Metric.ball_mem_nhds (q_next : SmallParameterStandardMap.RadianCircle) (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hfwd_close (ε / 2) (half_pos hε)).and hT_q)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hcl, hTq⟩ := hN n hn
    exact (dist_triangle _ _ _).trans_lt (add_lt_add hcl.2.2.1 (by simpa [Metric.mem_ball] using hTq)) |>.trans_eq (add_halves ε)
  have hfwd_p : Tendsto (fun n => (pre.fastLift (ks n) ((pre.sec (ks n)).returnMap (zs n))).2.2.2) atTop
      (𝓝 (q₀ : SmallParameterStandardMap.RadianCircle)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hT_p := (((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hT_lim).eventually
      (Metric.ball_mem_nhds (q₀ : SmallParameterStandardMap.RadianCircle) (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hfwd_close (ε / 2) (half_pos hε)).and hT_p)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hcl, hTp⟩ := hN n hn
    exact (dist_triangle _ _ _).trans_lt (add_lt_add hcl.2.2.2 (by simpa [Metric.mem_ball] using hTp)) |>.trans_eq (add_halves ε)
  -- Backward propagation on `zp n := pre.returnInv (ks n) (zs n)`
  let zp (n : ℕ) : SmallParameterStandardMap.Torus := pre.returnInv (ks n) (zs n)
  obtain ⟨M₀, _, hflat_ev⟩ := pre.flat_chart
  obtain ⟨_, _, _, _, _, hgerms_ev⟩ := pre.analytic_germs
  have hKt : Tendsto (fun n => SmallParameterStandardMap.K (ks n)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K, Function.comp_def] using (hc.tendsto 0).comp hks_zero
    · exact Eventually.of_forall fun n => mul_pos Real.two_pi_pos (hks_pos n)
  have hh_zero : Tendsto (fun n => Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n))) atTop (𝓝 0) :=
    Splitting.R01.tendsto_hSaddle_zero.comp hKt
  have hbwd_s : Tendsto (fun n => (pre.sec (ks n)).action (h_mult (ks n)) (zp n)) atTop (𝓝 s₀) := by
    set D_max := max |D_plus| |D_minus| + 2
    have hkick := kickMap_holo_asymp hρ_pos hρ_lt loc hsplit hβ_lt hb_lower
      (L := 0) le_rfl (B_s := 2 * C) (by linarith) 1 zero_lt_one
    have hsl_bd : ∀ᶠ n in atTop,
        |SmallParameterStandardMap.normSlope d_plus b (ks n)| ≤ D_max ∧ |SmallParameterStandardMap.normSlope d_minus b (ks n)| ≤ D_max := by
      have h1 := hDp.eventually (Metric.ball_mem_nhds D_plus (show (0 : ℝ) < 1 by norm_num))
      have h2 := hDm.eventually (Metric.ball_mem_nhds D_minus (show (0 : ℝ) < 1 by norm_num))
      filter_upwards [h1, h2] with n hn1 hn2
      have d1 : |SmallParameterStandardMap.normSlope d_plus b (ks n) - D_plus| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hn1
      have d2 : |SmallParameterStandardMap.normSlope d_minus b (ks n) - D_minus| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hn2
      exact ⟨by have := abs_sub_abs_le_abs_sub (SmallParameterStandardMap.normSlope d_plus b (ks n)) D_plus; dsimp [D_max]; linarith [le_max_left |D_plus| |D_minus|],
        by have := abs_sub_abs_le_abs_sub (SmallParameterStandardMap.normSlope d_minus b (ks n)) D_minus; dsimp [D_max]; linarith [le_max_right |D_plus| |D_minus|]⟩
    have hdiff_zero : Tendsto (fun n => (pre.sec (ks n)).action (h_mult (ks n)) (zp n) -
        (pre.sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hh_sm := (hh_zero.mul_const (D_max + 1)).eventually
        (Iio_mem_nhds (show (0 : ℝ) * (D_max + 1) < ε by rw [zero_mul]; exact hε))
      have hM0_sm := (hh_zero.mul_const M₀).eventually
        (Iio_mem_nhds (show (0 : ℝ) * M₀ < C / 2 by rw [zero_mul]; positivity))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hh_sm.and (hM0_sm.and (hsl_bd.and
        ((hks_gt.eventually hkick).and ((hks_gt.eventually hflat_ev).and
          ((hks_gt.eventually hgerms_ev).and (hks_gt.eventually pre.good_return_step)))))))
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨hhD, hM0, ⟨hDp_bd, hDm_bd⟩, hk_n, hfl_n, hgm_n, hst_n⟩ := hN n hn
      obtain ⟨hK0, hKK', hhm, _, _, _, hk_i⟩ := hk_n
      have hh0 : 0 < Splitting.R01.hSaddle (SmallParameterStandardMap.K (ks n)) :=
        (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
      set k := ks n; set K := SmallParameterStandardMap.K k; set h := Splitting.R01.hSaddle K
      have hzp_gc : zp n ∈ pre.goodCarrier k := (hgm_n.2.2.2.2.2 (zs n) (hgood n)).2.1
      have hR_zp : (pre.sec k).returnMap (zp n) = zs n := (hgm_n.2.2.2.2.2 (zs n) (hgood n)).2.2.2.1
      have hzp_en : |(pre.sec k).energy (zp n)| < C / h + M₀ := by
        obtain ⟨_, _, _, _, hgf, _, _, _⟩ := hfl_n.2
        have := (hgf (zp n) hzp_gc).1; rwa [hhm] at this
      have hzp_s : |h * (pre.sec k).energy (zp n)| ≤ 2 * C := by
        rw [abs_mul, abs_of_pos hh0]
        have hmul := mul_lt_mul_of_pos_left hzp_en hh0
        rw [mul_add, mul_div_cancel₀ _ hh0.ne'] at hmul; linarith
      set sh_p := (pre.sec k).sheet (zp n)
      set x_p := pre.phaseLift k (zp n); set w_p := (pre.sec k).energy (zp n)
      have hstep_p := hst_n (zp n) hzp_gc
      have hw_zs : (kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign sh_p) (b k) ((x_p : ℂ), (w_p : ℂ))).2.re =
          (pre.sec k).energy (zs n) := by rw [← hR_zp]; exact hstep_p.1
      have hkz := (hk_i sh_p).2 ((x_p : ℂ), (w_p : ℂ)) (by simp) (by
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hzp_s)
      set α_p := SmallParameterStandardMap.normSlope (if sh_p then d_plus else d_minus) b k
      have hα_p_bd : |α_p| ≤ D_max := by
        cases hshp : sh_p
        · simp only [α_p, hshp, Bool.false_eq_true, ↓reduceIte]; exact hDm_bd
        · simp only [α_p, hshp, ↓reduceIte]; exact hDp_bd
      have hw_err : |(pre.sec k).energy (zs n) - (w_p + α_p * Real.sin (2 * Real.pi * x_p))| < 1 := by
        have hre : ((kickMap pack ρ₂_s loc K (SmallParameterStandardMap.sheetSign sh_p) (b k) ((x_p : ℂ), (w_p : ℂ))).2 -
            ((w_p : ℂ) + (α_p : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x_p : ℂ)))).re =
            (pre.sec k).energy (zs n) - (w_p + α_p * Real.sin (2 * Real.pi * x_p)) := by
          rw [Complex.sub_re, hw_zs, Complex.add_re, Complex.ofReal_re,
            show (2 : ℂ) * (Real.pi : ℂ) * (x_p : ℂ) = ((2 * Real.pi * x_p : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [← hre]; exact (Complex.abs_re_le_norm _).trans_lt hkz.2.2.2.2
      have hdw : |w_p - (pre.sec k).energy (zs n)| ≤ D_max + 1 := by
        rw [abs_sub_comm]
        have h1 : (pre.sec k).energy (zs n) - w_p =
            ((pre.sec k).energy (zs n) - (w_p + α_p * Real.sin (2 * Real.pi * x_p))) + α_p * Real.sin (2 * Real.pi * x_p) := by ring
        rw [h1]
        have h2 : |α_p * Real.sin (2 * Real.pi * x_p)| ≤ D_max := by
          rw [abs_mul]
          calc |α_p| * |Real.sin (2 * Real.pi * x_p)| ≤ D_max * 1 :=
                mul_le_mul hα_p_bd (Real.abs_sin_le_one _) (abs_nonneg _) (by dsimp [D_max]; positivity)
            _ = D_max := mul_one _
        linarith [abs_add_le ((pre.sec k).energy (zs n) - (w_p + α_p * Real.sin (2 * Real.pi * x_p))) (α_p * Real.sin (2 * Real.pi * x_p))]
      rw [dist_zero_right, Real.norm_eq_abs]
      dsimp [SmallParameterStandardMap.ReturnSection.action]; rw [hhm, ← mul_sub, abs_mul, abs_of_pos hh0]
      exact (mul_le_mul_of_nonneg_left hdw hh0.le).trans_lt hhD
    simpa using hdiff_zero.add hs_lim
  -- Apply `oneStep_fastLift_stateClose_ev` to `zp n` (using `returnMap (zp n) = zs n`)
  have hbwd_close : ∀ ε > 0, ∀ᶠ n in atTop,
      stateClose ε (pre.fastLift (ks n) (zs n))
        (SmallParameterStandardMap.limitingMap D_plus D_minus (pre.fastLift (ks n) (zp n))) := fun ε hε => by
    have h1step := oneStep_fastLift_stateClose_ev hρ_pos hρ_lt loc pre hsplit hβ_lt hb_lower
      hks_pos hks_zero hDp hDm (δ := |s₀| / 2) (B_s := (5 / 4 : ℝ) * C) (ε := ε)
      (by positivity) (by linarith) (by linarith) hε
    have hsp_in : ∀ᶠ n in atTop, |s₀| / 2 ≤ |(pre.sec (ks n)).action (h_mult (ks n)) (zp n)| ∧
        |(pre.sec (ks n)).action (h_mult (ks n)) (zp n)| ≤ (5 / 4 : ℝ) * C := by
      filter_upwards [hbwd_s.eventually (Metric.ball_mem_nhds s₀ (show 0 < min (|s₀| / 2) (C / 4) by positivity))] with n hn
      have hd : |(pre.sec (ks n)).action (h_mult (ks n)) (zp n) - s₀| < min (|s₀| / 2) (C / 4) := by
        simpa [Metric.mem_ball, Real.dist_eq] using hn
      have h1 := abs_sub_abs_le_abs_sub s₀ ((pre.sec (ks n)).action (h_mult (ks n)) (zp n))
      rw [abs_sub_comm] at h1
      have h2 := abs_sub_abs_le_abs_sub ((pre.sec (ks n)).action (h_mult (ks n)) (zp n)) s₀
      exact ⟨by linarith [hd.trans_le (min_le_left _ _)], by linarith [hd.trans_le (min_le_right _ _)]⟩
    filter_upwards [h1step, hsp_in, hks_gt.eventually hgerms_ev] with n h1n ⟨hlo, hhi⟩ hgm_n
    have hzp_gc : zp n ∈ pre.goodCarrier (ks n) := (hgm_n.2.2.2.2.2 (zs n) (hgood n)).2.1
    have hR_zp : (pre.sec (ks n)).returnMap (zp n) = zs n := (hgm_n.2.2.2.2.2 (zs n) (hgood n)).2.2.2.1
    have hcl := h1n (zp n) hzp_gc hlo hhi
    rwa [hR_zp] at hcl
  have hbwd_sh : ∀ᶠ n in atTop, (pre.sec (ks n)).sheet (zp n) = i_step := by
    have hsp_sgn : ∀ᶠ n in atTop, (pre.sec (ks n)).action (h_mult (ks n)) (zp n) ≠ 0 ∧
        ((0 < (pre.sec (ks n)).action (h_mult (ks n)) (zp n)) ↔ (0 < s₀)) := by
      filter_upwards [hbwd_s.eventually (Metric.ball_mem_nhds s₀ (show 0 < |s₀| / 2 by positivity))] with n hn
      have hd : |(pre.sec (ks n)).action (h_mult (ks n)) (zp n) - s₀| < |s₀| / 2 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hn
      rcases lt_or_gt_of_ne hs₀ with hneg | hpos
      · rw [abs_of_neg hneg] at hd
        have h1 : (pre.sec (ks n)).action (h_mult (ks n)) (zp n) < 0 := by linarith [(abs_lt.mp hd).2]
        exact ⟨h1.ne, by simp [not_lt.mpr hneg.le, not_lt.mpr h1.le]⟩
      · rw [abs_of_pos hpos] at hd
        have h1 : 0 < (pre.sec (ks n)).action (h_mult (ks n)) (zp n) := by linarith [(abs_lt.mp hd).1]
        exact ⟨h1.ne', by simp [hpos, h1]⟩
    filter_upwards [hbwd_close 1 zero_lt_one, hsp_sgn] with n hcl ⟨hne, hsgn⟩
    have h21 := hcl.2.1
    unfold SmallParameterStandardMap.limitingMap at h21
    dsimp only [PreLimitReturnGeom.fastLift] at h21
    simp only [hne, ↓reduceIte, hsgn, hsh_eq n] at h21
    dsimp [i_step]; split_ifs at h21 ⊢
    · exact h21.symm
    · cases hsh : (pre.sec (ks n)).sheet (zp n) <;> cases hi₀ : i₀ <;> simp [hsh, hi₀] at h21 ⊢
  have hbwd_q : Tendsto (fun n => (pre.fastLift (ks n) (zp n)).2.2.1) atTop (𝓝 (p₀ : SmallParameterStandardMap.RadianCircle)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hp_n := (((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hfast_lim).eventually
      (Metric.ball_mem_nhds (p₀ : SmallParameterStandardMap.RadianCircle) (half_pos hε))
    have hsp_ne : ∀ᶠ n in atTop, (pre.sec (ks n)).action (h_mult (ks n)) (zp n) ≠ 0 :=
      hbwd_s.eventually (isOpen_ne.mem_nhds hs₀)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hbwd_close (ε / 2) (half_pos hε)).and (hp_n.and hsp_ne))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hcl, hpn, hne⟩ := hN n hn
    have h22 := hcl.2.2.2
    unfold SmallParameterStandardMap.limitingMap at h22
    dsimp only at h22
    have hne' : (pre.fastLift (ks n) (zp n)).1 ≠ 0 := hne
    simp only [hne', ↓reduceIte] at h22
    rw [dist_comm] at h22
    exact (dist_triangle _ _ _).trans_lt (add_lt_add h22 (by simpa [Metric.mem_ball] using hpn)) |>.trans_eq (add_halves ε)
  have hbwd_p : Tendsto (fun n => (pre.fastLift (ks n) (zp n)).2.2.2) atTop (𝓝 (p_prev : SmallParameterStandardMap.RadianCircle)) := by
    have hmain_lim : Tendsto (fun n =>
        let sp := (pre.sec (ks n)).action (h_mult (ks n)) (zp n)
        let qp := (pre.fastLift (ks n) (zp n)).2.2.1
        let qn := (pre.fastLift (ks n) (zs n)).2.2.1
        qp + qp - qn + ((2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus i_step / |sp|) *
          SmallParameterStandardMap.sineRad qp : ℝ) : SmallParameterStandardMap.RadianCircle))
      atTop (𝓝 (p_prev : SmallParameterStandardMap.RadianCircle)) := by
      have hsc : Tendsto (fun n => 2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus i_step /
          |(pre.sec (ks n)).action (h_mult (ks n)) (zp n)|) *
          SmallParameterStandardMap.sineRad (pre.fastLift (ks n) (zp n)).2.2.1) atTop
          (𝓝 (2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus i_step / |s₀|) * Real.sin p₀)) := by
        have h1 : Tendsto (fun n => |(pre.sec (ks n)).action (h_mult (ks n)) (zp n)|) atTop (𝓝 |s₀|) :=
          (continuous_abs.tendsto s₀).comp hbwd_s
        have h2 : Tendsto (fun n => SmallParameterStandardMap.sineRad (pre.fastLift (ks n) (zp n)).2.2.1) atTop (𝓝 (Real.sin p₀)) := by
          simpa [sineRad_coe, Function.comp_def] using (continuous_sineRad.tendsto (p₀ : SmallParameterStandardMap.RadianCircle)).comp hbwd_q
        exact (tendsto_const_nhds.mul (tendsto_const_nhds.div h1 (abs_pos.mpr hs₀).ne')).mul h2
      have hmk := ((AddCircle.continuous_mk' (2 * Real.pi)).tendsto _).comp hsc
      have htot := ((hbwd_q.add hbwd_q).sub hq_lim).add hmk
      simp only [QuotientAddGroup.mk'_apply, Function.comp_apply] at htot
      have hval : (p₀ : SmallParameterStandardMap.RadianCircle) + (p₀ : SmallParameterStandardMap.RadianCircle) - (q₀ : SmallParameterStandardMap.RadianCircle) +
          ((2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus i_step / |s₀|) * Real.sin p₀ : ℝ) : SmallParameterStandardMap.RadianCircle) =
          (p_prev : SmallParameterStandardMap.RadianCircle) := by
        dsimp [p_prev]
        rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
        congr 1; ring
      rwa [hval] at htot
    rw [Metric.tendsto_atTop]; intro ε hε
    have hm_cl := hmain_lim.eventually (Metric.ball_mem_nhds (p_prev : SmallParameterStandardMap.RadianCircle) (half_pos hε))
    have hsp_ne : ∀ᶠ n in atTop, (pre.sec (ks n)).action (h_mult (ks n)) (zp n) ≠ 0 :=
      hbwd_s.eventually (isOpen_ne.mem_nhds hs₀)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hbwd_close (ε / 2) (half_pos hε)).and (hm_cl.and (hbwd_sh.and hsp_ne)))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hcl, hmn, hsh_p, hne⟩ := hN n hn
    have h21 := hcl.2.2.1
    unfold SmallParameterStandardMap.limitingMap at h21
    dsimp only at h21
    have hne' : (pre.fastLift (ks n) (zp n)).1 ≠ 0 := hne
    have hsh' : (pre.fastLift (ks n) (zp n)).2.1 = i_step := hsh_p
    simp only [hne', ↓reduceIte, hsh'] at h21
    set qn := (pre.fastLift (ks n) (zs n)).2.2.1
    set qp := (pre.fastLift (ks n) (zp n)).2.2.1
    set pp := (pre.fastLift (ks n) (zp n)).2.2.2
    set ang : SmallParameterStandardMap.RadianCircle := ((2 * Real.pi * (SmallParameterStandardMap.sheetD D_plus D_minus i_step /
      |(pre.sec (ks n)).action (h_mult (ks n)) (zp n)|) * SmallParameterStandardMap.sineRad qp : ℝ) : SmallParameterStandardMap.RadianCircle)
    have hdist_eq : dist pp (qp + qp - qn + ang) = dist qn (qp + qp - pp + ang) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    have h1 : dist pp (qp + qp - qn + ang) < ε / 2 := by rw [hdist_eq]; exact h21
    exact (dist_triangle _ _ _).trans_lt (add_lt_add h1 (by simpa [Metric.mem_ball] using hmn)) |>.trans_eq (add_halves ε)
  exact ⟨hfwd_sh, hfwd_s, hfwd_q, hfwd_p, hbwd_sh, hbwd_s, hbwd_q, hbwd_p⟩

/-- Proves part 2 of `sectionLiftStep_holo_det_one` (`Defs.lean` L673–703). -/
theorem sectionLiftStep_holo_det_one_part2 {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2) (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C)
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s) (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    (ks : ℕ → ℝ) (D_plus D_minus : ℝ) (hks_pos : ∀ n, 0 < ks n) (hks_zero : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => SmallParameterStandardMap.normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => SmallParameterStandardMap.normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (zs : ℕ → SmallParameterStandardMap.Torus) (s₀ q₀ p₀ : ℝ) (i₀ : Bool) (hs₀ : s₀ ≠ 0) (hs₀C : |s₀| ≤ C)
    (hsh_eq : ∀ n, (pre.sec (ks n)).sheet (zs n) = i₀)
    (hs_lim : Tendsto (fun n => (pre.sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 s₀))
    (hq_lim : Tendsto (fun n => let s := (pre.sec (ks n)).action (h_mult (ks n)) (zs n);
      ((2 * Real.pi * (pre.phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : SmallParameterStandardMap.RadianCircle))
      atTop (𝓝 (q₀ : SmallParameterStandardMap.RadianCircle)))
    (_hp_lim : Tendsto (fun n => let s := (pre.sec (ks n)).action (h_mult (ks n)) (zs n);
      let q_r := 2 * Real.pi * (pre.phaseLift (ks n) (zs n) + if s < 0 then (1 / 2 : ℝ) else 0);
      ((q_r - 2 * Real.pi * pre.delay (ks n) i₀ ((pre.sec (ks n)).energy (zs n)) : ℝ) : SmallParameterStandardMap.RadianCircle))
      atTop (𝓝 (p₀ : SmallParameterStandardMap.RadianCircle)))
    (R : ℝ) (hR : 0 < R) :
    ∀ᶠ n in atTop,
      let k := ks n; let x₀ : ℂ := (pre.phaseLift k (zs n) : ℂ); let w₀ : ℂ := ((pre.sec k).energy (zs n) : ℂ)
      let centeredFwd : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := pre.sectionLiftStep_fn k i₀ (x₀, w₀); let shifted := pre.sectionLiftStep_fn k i₀ (x₀ + ζ.1, w₀ + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      DifferentiableOn ℂ centeredFwd (Metric.ball ((0 : ℂ), (0 : ℂ)) R) ∧
      ∀ ζ ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) R,
        let d1 := fderiv ℂ centeredFwd ζ (1, 0); let d2 := fderiv ℂ centeredFwd ζ (0, 1)
        d1.1 * d2.2 - d2.1 * d1.2 = 1 :=
  (centered_germ_holo_and_uniform_limit (p₀ := p₀) hρ_pos hρ_lt loc pre hsplit hβ_lt hb_lower
    hks_pos hks_zero hDp hDm hs₀ hs₀C hsh_eq hs_lim hq_lim hR).2

end SmallParameterStandardMap.ReturnGeom.R02
