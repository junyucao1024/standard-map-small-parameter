module

public import SmallParameterStandardMap.Splitting.R01.Step5b_UhpGreen

@[expose] public section

/-! # `R01` Stage 5c (Part 1): Open Strip Geometry and Inner Green / Quotient-Derivative Bounds -/
namespace SmallParameterStandardMap
namespace Splitting
namespace R01
open Set Filter Metric MeasureTheory
open scoped Topology Interval

/-! ## 1. Open strip geometry, tail integrals, and `wedgeIntegral` continuity on `stripS a b` -/
def openStripS (a b : ℝ) : Set ℂ := { t : ℂ | |t.im| < Real.pi / (2 * a) - b }
@[simp] lemma mem_openStripS {a b : ℝ} {t : ℂ} : t ∈ openStripS a b ↔ |t.im| < Real.pi / (2 * a) - b := Iff.rfl
@[simp] lemma mem_stripS {a b : ℝ} {t : ℂ} : t ∈ stripS a b ↔ |t.im| ≤ Real.pi / (2 * a) - b := Iff.rfl
lemma abs_le_of_mem_uIcc_zero {y c : ℝ} (hy : y ∈ [[(0 : ℝ), c]]) : |y| ≤ |c| := by
  rcases le_total (0 : ℝ) c with h0 | h0
  · rw [uIcc_of_le h0] at hy; rw [abs_of_nonneg hy.1, abs_of_nonneg h0]; exact hy.2
  · rw [uIcc_of_ge h0] at hy; rw [abs_of_nonpos hy.2, abs_of_nonpos h0]; linarith [hy.1]
lemma openStripS_props {a b : ℝ} (ha : 0 < a) (hab : a * b ≤ 1 / 2) :
    0 < Real.pi / (2 * a) - b ∧ IsOpen (openStripS a b) ∧ Convex ℝ (openStripS a b) ∧
    (0 : ℂ) ∈ openStripS a b ∧ openStripS a b ⊆ stripS a b := by
  have hH_pos : 0 < Real.pi / (2 * a) - b := by
    have hb_le : b ≤ 1 / (2 * a) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [div_lt_div_of_pos_right (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi) (by positivity : 0 < 2 * a)]
  have hopen : IsOpen (openStripS a b) := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have heq : openStripS a b = { z : ℂ | -(Real.pi / (2 * a) - b) < z.im } ∩ { z : ℂ | z.im < Real.pi / (2 * a) - b } := by
    ext z; simp [abs_lt]
  exact ⟨hH_pos, hopen, by rw [heq]; exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _),
    by simp [hH_pos], fun _ ht => mem_stripS.mpr (le_of_lt (mem_openStripS.mp ht))⟩
lemma min_rpow_neg_le_add {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (p : ℝ) :
    (min A B) ^ (-p) ≤ A ^ (-p) + B ^ (-p) := by
  rcases min_cases A B with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.rpow_nonneg hB.le (-p)]
  · linarith [Real.rpow_nonneg hA.le (-p)]

lemma integrableOn_and_integral_tail8 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ((1 + a * x) ^ 8)⁻¹) (Ioi (0 : ℝ)) volume ∧
    (∫ x : ℝ in Ioi (0 : ℝ), ((1 + a * x) ^ 8)⁻¹) = (7 * a)⁻¹ := by
  let P : ℝ → ℝ := fun t => -(7 * a)⁻¹ * ((1 + a * t) ^ 7)⁻¹
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt P (((1 + a * x) ^ 8)⁻¹) x := fun x hx => by
    have hpos : 0 < 1 + a * x := by linarith [mul_nonneg ha.le (mem_Ici.mp hx)]
    have hlin : HasDerivAt (fun t : ℝ => 1 + a * t) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).const_add 1
    refine (((hlin.pow 7).inv (pow_ne_zero 7 hpos.ne')).const_mul (-(7 * a)⁻¹)).congr_deriv ?_
    dsimp only [Pi.pow_apply]; field_simp [ha.ne', hpos.ne']; ring
  have ht : Tendsto P atTop (𝓝 0) := by
    have h2 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7)).comp
      (tendsto_atTop_add_const_right atTop a⁻¹ tendsto_id)).const_mul (-(7 * a ^ 8)⁻¹)
    rw [mul_zero] at h2; refine h2.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht0 : 0 < t)
    dsimp [P, Function.comp]
    have hta : 0 < t + a⁻¹ := by positivity
    rw [Real.rpow_neg hta.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show 1 + a * t = a * (t + a⁻¹) by field_simp [ha.ne']; ring, mul_pow]
    field_simp [ha.ne', hta.ne']
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd (fun x (_ : 0 < x) => by positivity) ht
  exact ⟨hint, by rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht]; dsimp [P]; ring⟩

lemma integrableOn_and_integral_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi (0 : ℝ)) volume ∧
    (∫ x : ℝ in Ioi (0 : ℝ), Real.exp (-a * x)) = a⁻¹ := by
  let P : ℝ → ℝ := fun t => -a⁻¹ * Real.exp (-a * t)
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt P (Real.exp (-a * x)) x := fun x _ => by
    have hlin : HasDerivAt (fun t : ℝ => -a * t) (-a) x := by simpa using (hasDerivAt_id x).const_mul (-a)
    exact ((hlin.exp).const_mul (-a⁻¹)).congr_deriv (by field_simp [ha.ne'])
  have ht : Tendsto P atTop (𝓝 0) := by
    have hub : Tendsto (fun t : ℝ => (a ^ 2)⁻¹ * (t + a⁻¹) ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp
        (tendsto_atTop_add_const_right atTop a⁻¹ tendsto_id)).const_mul ((a ^ 2)⁻¹)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hub
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht0 : 0 < t)
    have hta : 0 < t + a⁻¹ := by positivity
    have hexp : Real.exp (-a * t) ≤ (1 + a * t)⁻¹ := by
      rw [show -a * t = -(a * t) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (a * t)])
    rw [Real.norm_eq_abs]; dsimp only [P]
    rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr ha.le),
      abs_of_nonneg (Real.exp_pos _).le, Real.rpow_neg_one]
    refine (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr ha.le)).trans_eq ?_
    rw [show 1 + a * t = a * (t + a⁻¹) by field_simp [ha.ne']; ring]; field_simp [ha.ne', hta.ne']
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => (Real.exp_pos _).le) ht
  exact ⟨hint, by rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht]; simp [P]⟩

lemma continuousOn_wedgeIntegral_stripS {a b : ℝ} {q : ℂ → ℂ}
    (ha : 0 < a) (hab : a * b ≤ 1 / 2) (hq : ContinuousOn q (stripS a b)) :
    ContinuousOn (fun t => Complex.wedgeIntegral 0 t q) (stripS a b) := by
  have hH_pos := (openStripS_props ha hab).1
  set H := Real.pi / (2 * a) - b
  intro t₀ ht₀
  let R := |t₀.re| + 1
  let clamp : ℂ → ℂ := fun z =>
    ((max (-R) (min R z.re) : ℝ) : ℂ) + ((max (-H) (min H z.im) : ℝ) : ℂ) * Complex.I
  have hclamp_cont : Continuous clamp :=
    (Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min Complex.continuous_re))).add
      ((Complex.continuous_ofReal.comp
        (continuous_const.max (continuous_const.min Complex.continuous_im))).mul continuous_const)
  have hclamp_mem : ∀ z : ℂ, clamp z ∈ stripS a b := fun z => by
    rw [mem_stripS, show (clamp z).im = max (-H) (min H z.im) by simp [clamp], abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let q_ext : ℂ → ℂ := q ∘ clamp
  have hq_ext_cont : Continuous q_ext := hq.comp_continuous hclamp_cont hclamp_mem
  let K : Set ℂ := [[-R, R]] ×ℂ [[-H, H]]
  obtain ⟨B, hB⟩ := (isCompact_uIcc.reProdIm isCompact_uIcc : IsCompact K).exists_bound_of_continuousOn
    hq_ext_cont.continuousOn
  have hmem_K : ∀ {x y : ℝ}, |x| ≤ R → |y| ≤ H → (x : ℂ) + (y : ℂ) * Complex.I ∈ K := fun {x y} hx hy =>
    ⟨by change ((x : ℂ) + (y : ℂ) * Complex.I).re ∈ [[-R, R]]; rw [show ((x : ℂ) + (y : ℂ) * Complex.I).re = x by simp, uIcc_of_le (by dsimp [R]; linarith [abs_nonneg t₀.re])]; exact abs_le.mp hx,
     by change ((x : ℂ) + (y : ℂ) * Complex.I).im ∈ [[-H, H]]; rw [show ((x : ℂ) + (y : ℂ) * Complex.I).im = y by simp, uIcc_of_le (by linarith : -H ≤ H)]; exact abs_le.mp hy⟩
  have hre_ball : ∀ {t : ℂ}, t ∈ ball t₀ 1 → |t.re| ≤ R := fun {t} ht => by
    rw [mem_ball, dist_eq_norm] at ht
    have h1 : |t.re - t₀.re| ≤ 1 := (Complex.abs_re_le_norm (t - t₀)).trans ht.le
    have h2 := abs_add_le (t.re - t₀.re) t₀.re; rw [sub_add_cancel] at h2; dsimp [R]; linarith
  have hcont_h : ContinuousAt (fun t : ℂ => ∫ x : ℝ in (0 : ℝ)..t.re, q_ext (x : ℂ)) t₀ :=
    ((intervalIntegral.continuous_primitive (fun a₁ a₂ => (hq_ext_cont.comp Complex.continuous_ofReal).intervalIntegrable a₁ a₂) 0).comp Complex.continuous_re).continuousAt
  have hcont_v1 : ContinuousAt (fun t : ℂ => ∫ y : ℝ in (0 : ℝ)..t₀.im, q_ext ((t.re : ℂ) + (y : ℂ) * Complex.I)) t₀ := by
    rw [ContinuousAt]
    have hdom : ∀ᶠ t : ℂ in 𝓝 t₀, ∀ᵐ y : ℝ ∂volume, y ∈ Ι (0 : ℝ) t₀.im → ‖q_ext ((t.re : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B := by
      filter_upwards [ball_mem_nhds t₀ zero_lt_one] with t ht
      exact Eventually.of_forall fun y hy => hB _ (hmem_K (hre_ball ht) ((abs_le_of_mem_uIcc_zero (uIoc_subset_uIcc hy)).trans ht₀))
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun t => ((hq_ext_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn).aestronglyMeasurable measurableSet_uIoc)
      hdom intervalIntegrable_const
      (Eventually.of_forall fun y _ => (hq_ext_cont.comp ((Complex.continuous_ofReal.comp Complex.continuous_re).add continuous_const)).continuousAt)
  have hcont_v2 : Tendsto (fun t : ℂ => ∫ y : ℝ in t₀.im..t.im,
      q_ext ((t.re : ℂ) + (y : ℂ) * Complex.I)) (𝓝[stripS a b] t₀) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hub : Tendsto (fun t : ℂ => B * |t.im - t₀.im|) (𝓝[stripS a b] t₀) (𝓝 0) := by
      have hc : Continuous (fun t : ℂ => B * |t.im - t₀.im|) :=
        continuous_const.mul (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
      simpa using (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hub
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds t₀ zero_lt_one)]
      with t ht_mem ht_ball
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy =>
      hB _ (hmem_K (hre_ball ht_ball) ?_)
    have hy_cc := uIoc_subset_uIcc hy
    have ht₀_b := abs_le.mp (mem_stripS.mp ht₀); have ht_b := abs_le.mp (mem_stripS.mp ht_mem)
    rw [abs_le]
    rcases le_total t₀.im t.im with hle | hle
    · rw [uIcc_of_le hle] at hy_cc; exact ⟨ht₀_b.1.trans hy_cc.1, hy_cc.2.trans ht_b.2⟩
    · rw [uIcc_of_ge hle] at hy_cc; exact ⟨ht_b.1.trans hy_cc.1, hy_cc.2.trans ht₀_b.2⟩
  have hcont_ext : ContinuousWithinAt (fun t => Complex.wedgeIntegral 0 t q_ext) (stripS a b) t₀ := by
    rw [ContinuousWithinAt]
    have hv : Tendsto (fun t : ℂ => ∫ y : ℝ in (0 : ℝ)..t.im,
        q_ext ((t.re : ℂ) + (y : ℂ) * Complex.I)) (𝓝[stripS a b] t₀)
        (𝓝 (∫ y : ℝ in (0 : ℝ)..t₀.im, q_ext ((t₀.re : ℂ) + (y : ℂ) * Complex.I))) := by
      have hsum := (hcont_v1.tendsto.mono_left nhdsWithin_le_nhds).add hcont_v2
      rw [add_zero] at hsum
      refine hsum.congr' (Eventually.of_forall fun t => ?_)
      have hi : ∀ a₁ a₂ : ℝ, IntervalIntegrable (fun y : ℝ => q_ext ((t.re : ℂ) + (y : ℂ) * Complex.I)) volume a₁ a₂ :=
        fun a₁ a₂ => (hq_ext_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable a₁ a₂
      exact intervalIntegral.integral_add_adjacent_intervals (hi 0 t₀.im) (hi t₀.im t.im)
    simpa only [wedgeIntegral_zero_apply] using (hcont_h.tendsto.mono_left nhdsWithin_le_nhds).add (hv.const_mul Complex.I)
  have hwedge_eq : ∀ w : ℂ, |w.re| ≤ R → |w.im| ≤ H → Complex.wedgeIntegral 0 w q_ext = Complex.wedgeIntegral 0 w q := by
    intro w hwr hwi
    have hid : ∀ z : ℂ, |z.re| ≤ R → |z.im| ≤ H → q_ext z = q z := fun z hzr hzi => by
      dsimp [q_ext, clamp]; congr 1
      rw [min_eq_right (abs_le.mp hzr).2, max_eq_right (abs_le.mp hzr).1,
        min_eq_right (abs_le.mp hzi).2, max_eq_right (abs_le.mp hzi).1, Complex.re_add_im]
    rw [wedgeIntegral_zero_apply, wedgeIntegral_zero_apply]; congr 1
    · exact intervalIntegral.integral_congr fun x hx =>
        hid (x : ℂ) (by simpa using (abs_le_of_mem_uIcc_zero hx).trans hwr) (by simp [hH_pos.le])
    · congr 1; exact intervalIntegral.integral_congr fun y hy =>
        hid _ (by simpa using hwr) (by simpa using (abs_le_of_mem_uIcc_zero hy).trans hwi)
  refine hcont_ext.congr_of_eventuallyEq ?_ (hwedge_eq t₀ (by dsimp [R]; linarith) ht₀).symm
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds t₀ zero_lt_one)] with t ht_mem ht_ball
  exact (hwedge_eq t (hre_ball ht_ball) ht_mem).symm

lemma wedgeIntegral_strip_congr {a b : ℝ} {f₁ f₂ : ℂ → ℂ} {w : ℂ} (ha : 0 < a) (hab : a * b ≤ 1 / 2)
    (hw : w ∈ stripS a b) (hfg : ∀ z ∈ stripS a b, f₁ z = f₂ z) :
    Complex.wedgeIntegral 0 w f₁ = Complex.wedgeIntegral 0 w f₂ := by
  have hH_pos := (openStripS_props ha hab).1
  rw [wedgeIntegral_zero_apply, wedgeIntegral_zero_apply]; congr 1
  · exact intervalIntegral.integral_congr fun x _ => hfg (x : ℂ) (by simp [hH_pos.le])
  · congr 1; exact intervalIntegral.integral_congr fun y hy =>
      hfg _ (by rw [mem_stripS]; simpa using (abs_le_of_mem_uIcc_zero hy).trans hw)
lemma rhoS_ofReal {a : ℝ} (ha : 0 < a) (x : ℝ) : rhoS a (x : ℂ) = 1 / a := by
  unfold rhoS; simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, sub_zero]
  have h1 : 1 / a ≤ Real.pi / (2 * a) := by rw [div_le_div_iff₀ ha (by positivity)]; nlinarith [Real.pi_gt_three, ha]
  exact min_eq_left (by linarith [abs_nonneg x])
lemma rhoS_eq_one_div_of_ge_one {a b : ℝ} {w : ℂ} (ha : 0 < a) (hb : 1 ≤ b)
    (hw_mem : w ∈ stripS a b) (hw : 1 ≤ a * |w.re|) : rhoS a w = 1 / a := by
  unfold rhoS; have h1 : 1 / a ≤ |w.re| := (div_le_iff₀ ha).mpr (by linarith)
  exact min_eq_left (by linarith [mem_stripS.mp hw_mem])

/-! ## 2. Inner Green integral `innerGreenStrip` and quotient derivative `quotDerivStrip` -/
noncomputable def innerGreenStrip (a : ℝ) (F : ℂ → ℂ) (t : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi (0 : ℝ), phiStrip a (t + (x : ℂ)) * F (t + (x : ℂ))
noncomputable def quotDerivStrip (a : ℝ) (F : ℂ → ℂ) (t : ℂ) : ℂ :=
  (phiStrip a t)⁻¹ ^ 2 * innerGreenStrip a F t
def C_in_strip : ℝ := 72 * (8 : ℝ) ^ 8
def K_0_strip : ℝ := 196 * C_in_strip

theorem inner_and_quotDerivStrip_spec {a b C_F : ℝ} {F : ℂ → ℂ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2) (hCF : 0 ≤ C_F)
    (hF_cont : ContinuousOn F (stripS a b)) (hF_diff : DifferentiableOn ℂ F (openStripS a b))
    (hF_odd : ∀ t ∈ stripS a b, F (-t) = -F t) (hF_real : ∀ x : ℝ, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ t ∈ stripS a b, ‖F t‖ ≤ C_F * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t) :
    (∀ t ∈ stripS a b, phiStrip a t ≠ 0) ∧ ContinuousOn (innerGreenStrip a F) (stripS a b) ∧
    (∀ t ∈ openStripS a b, HasDerivAt (innerGreenStrip a F) (-(phiStrip a t * F t)) t) ∧
    (∀ t ∈ stripS a b, innerGreenStrip a F (-t) = innerGreenStrip a F t) ∧
    (∀ x : ℝ, (innerGreenStrip a F (x : ℂ)).im = 0) ∧
    ContinuousOn (quotDerivStrip a F) (stripS a b) ∧ DifferentiableOn ℂ (quotDerivStrip a F) (openStripS a b) ∧
    (∀ t ∈ stripS a b, quotDerivStrip a F (-t) = quotDerivStrip a F t) ∧
    (∀ x : ℝ, (quotDerivStrip a F (x : ℂ)).im = 0) ∧
    (∀ t ∈ stripS a b, ‖innerGreenStrip a F t‖ ≤ (C_in_strip * C_F) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t) ∧
    (∀ {t : ℂ}, t ∈ stripS a b → 1 ≤ a * t.re →
      ‖innerGreenStrip a F t‖ ≤ 4 * C_F * Real.exp (-a * t.re) * a ^ ((10 : ℝ) / 3) * tailL a t) ∧
    (∀ {w : ℂ}, w ∈ stripS a b → a * |w.re| ≤ 1 →
      ‖quotDerivStrip a F w‖ ≤ (K_0_strip * C_F) * (rhoS a w) ^ (-(4 : ℝ) / 3) * tailL a w) ∧
    (∀ {w : ℂ}, w ∈ stripS a b → 1 ≤ a * w.re →
      ‖quotDerivStrip a F w‖ ≤ 9 * C_F * a ^ ((4 : ℝ) / 3) * Real.exp (a * w.re) * tailL a w) ∧
    (∀ {x : ℝ}, 0 ≤ x → ‖quotDerivStrip a F (x : ℂ)‖ ≤
      (K_0_strip * C_F) * a ^ ((4 : ℝ) / 3) * Real.exp (a * x) * tailL a (x : ℂ)) := by
  obtain ⟨hH_pos, hU_open, hU_conv, h0_mem, hU_sub⟩ := openStripS_props ha hab
  obtain ⟨htail8_int, htail8_val⟩ := integrableOn_and_integral_tail8 ha
  obtain ⟨hexp_int, hexp_val⟩ := integrableOn_and_integral_exp_neg ha
  have hphi_ne : ∀ t ∈ stripS a b, phiStrip a t ≠ 0 := fun t ht =>
    div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) fun h0 => by
      have hs := sepUnit_re_pos_of_abs_im_lt (stripS_im_lt ha hb ht)
      rw [h0, Complex.zero_re] at hs; exact lt_irrefl 0 hs.1
  have hphi_cont : ContinuousOn (phiStrip a) (stripS a b) := fun t ht =>
    (hasDerivAt_phiStrip (stripS_im_lt ha hb ht)).1.continuousAt.continuousWithinAt
  have hphi_diff : DifferentiableOn ℂ (phiStrip a) (openStripS a b) := fun t ht =>
    (hasDerivAt_phiStrip (stripS_im_lt ha hb (hU_sub ht))).1.differentiableAt.differentiableWithinAt
  let g : ℂ → ℂ := fun t => phiStrip a t * F t
  have hg_cont : ContinuousOn g (stripS a b) := hphi_cont.mul hF_cont
  have hg_diff : DifferentiableOn ℂ g (openStripS a b) := hphi_diff.mul hF_diff
  have hg_tail : ∀ t ∈ stripS a b, ‖g t‖ ≤ (6 * C_F) * tailL a t := fun t ht => by
    have hr1 : 1 ≤ rhoS a t := hb.trans (b_le_rhoS ha hab ht)
    have hr_pos : 0 < rhoS a t := lt_of_lt_of_le zero_lt_one hr1
    dsimp [g]; rw [norm_mul]
    calc ‖phiStrip a t‖ * ‖F t‖
        ≤ (6 * (rhoS a t)⁻¹) * (C_F * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t) :=
          mul_le_mul (base_separatrix_strip_bounds ha hb hab ht).2.2 (hF_bound t ht) (norm_nonneg _) (by positivity)
      _ = (6 * C_F) * (rhoS a t) ^ (-(13 : ℝ) / 3) * tailL a t := by
          rw [← Real.rpow_neg_one, show (6 * (rhoS a t) ^ (-1 : ℝ)) * (C_F * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t) =
            (6 * C_F) * ((rhoS a t) ^ (-1 : ℝ) * (rhoS a t) ^ (-(10 : ℝ) / 3)) * tailL a t by ring, ← Real.rpow_add hr_pos]
          congr 3; norm_num
      _ ≤ (6 * C_F) * tailL a t := by
          have h1 := (Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 (by norm_num : -(13 : ℝ) / 3 ≤ 0)).trans_eq (Real.one_rpow _)
          nlinarith [(tailL_pos ha.le t).le, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * C_F)) (tailL_pos ha.le t).le]
  have htail_shift : ∀ (w : ℂ) {x : ℝ}, 0 < x → tailL a (w + (x : ℂ)) ≤ (1 + |w.re|) ^ 8 * ((1 + a * x) ^ 8)⁻¹ := by
    intro w x hx
    have h1 := tailL_translate_le ha.le ha1 (x : ℂ) (-w.re); rw [abs_neg] at h1
    have h2 : tailL a (w + (x : ℂ)) = tailL a ((x : ℂ) - ((-w.re : ℝ) : ℂ)) := by unfold tailL; simp [sub_neg_eq_add, add_comm]
    have h3 : tailL a (x : ℂ) = ((1 + a * x) ^ 8)⁻¹ := by unfold tailL; simp [abs_of_pos hx]
    rwa [← h2, h3] at h1
  have hinner_cont : ContinuousOn (innerGreenStrip a F) (stripS a b) := by
    intro t₀ ht₀; rw [ContinuousWithinAt]
    let R₀ := |t₀.re| + 1
    let bound : ℝ → ℝ := fun x => (6 * C_F * (1 + R₀) ^ 8) * ((1 + a * x) ^ 8)⁻¹
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ (htail8_int.const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hg_cont.comp (continuous_const.add Complex.continuous_ofReal).continuousOn
        fun x _ => by simpa [stripS] using ht).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds t₀ zero_lt_one)] with t ht ht_ball
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_
      rw [mem_ball, dist_eq_norm] at ht_ball
      have hre_t : |t.re| ≤ R₀ := by
        have h1 : |t.re - t₀.re| ≤ 1 := (Complex.abs_re_le_norm (t - t₀)).trans ht_ball.le
        have h2 := abs_add_le (t.re - t₀.re) t₀.re; rw [sub_add_cancel] at h2; dsimp [R₀]; linarith
      have hpow : (1 + |t.re|) ^ 8 ≤ (1 + R₀) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
      have htr := (htail_shift t hx).trans (mul_le_mul_of_nonneg_right hpow (by positivity))
      exact (hg_tail _ (by simpa [stripS] using ht)).trans
        ((mul_le_mul_of_nonneg_left htr (by positivity)).trans_eq (by dsimp [bound]; ring))
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => ?_
      exact (hg_cont _ (by simpa [stripS] using ht₀)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_id.add continuous_const).tendsto t₀).mono_left nhdsWithin_le_nhds)
          (Filter.Eventually.mono self_mem_nhdsWithin fun t ht => by simpa [stripS] using ht))
  have hU_im : ∀ {w : ℂ}, w ∈ openStripS a b → ∀ x : ℝ, (x : ℂ) + (w.im : ℂ) * Complex.I ∈ openStripS a b :=
    fun hw x => by rw [mem_openStripS] at hw ⊢; simpa using hw
  let G : ℂ → ℂ := fun t => Complex.wedgeIntegral 0 t g
  have hG_deriv : ∀ t ∈ openStripS a b, HasDerivAt G (g t) t := fun t ht =>
    hasDerivAt_wedgeIntegral_of_im_mem hU_open hU_conv hU_im hg_diff h0_mem ht
  have hg_real_int : IntegrableOn (fun x : ℝ => g (x : ℂ)) (Ioi (0 : ℝ)) volume := by
    refine (htail8_int.const_mul (6 * C_F)).mono'
      ((hg_cont.comp Complex.continuous_ofReal.continuousOn fun x _ => by simp [hH_pos.le]).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact (hg_tail (x : ℂ) (by simp [hH_pos.le])).trans_eq (by unfold tailL; simp [abs_of_pos hx])
  let c₀ : ℂ := ∫ x : ℝ in Ioi (0 : ℝ), g (x : ℂ)
  have hinner_eq_G : ∀ t ∈ openStripS a b, innerGreenStrip a F t = c₀ - G t := by
    intro t ht
    have hd_x : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ => G (t + (r : ℂ))) (g (t + (x : ℂ))) x := fun x _ => by
      have h1 : HasDerivAt (fun r : ℝ => t + (r : ℂ)) (1 : ℂ) x := by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_add t
      change HasDerivAt (G ∘ fun r : ℝ => t + (r : ℂ)) _ x
      exact ((hG_deriv _ (by rw [mem_openStripS] at ht ⊢; simpa using ht)).scomp x h1).congr_deriv (by simp)
    have hint_x : IntegrableOn (fun x : ℝ => g (t + (x : ℂ))) (Ioi (0 : ℝ)) volume := by
      refine ((htail8_int.const_mul ((1 + |t.re|) ^ 8)).const_mul (6 * C_F)).mono'
        ((hg_cont.comp (continuous_const.add Complex.continuous_ofReal).continuousOn
          fun x _ => by simpa [stripS] using hU_sub ht).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      exact (hg_tail _ (by simpa [stripS] using hU_sub ht)).trans (mul_le_mul_of_nonneg_left (htail_shift t hx) (by positivity))
    have ht_R : Tendsto (fun R : ℝ => G (t + (R : ℂ))) atTop (𝓝 c₀) := by
      have hh_lim : Tendsto (fun R : ℝ => ∫ x : ℝ in (0 : ℝ)..(t.re + R), g (x : ℂ)) atTop (𝓝 c₀) :=
        MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hg_real_int
          (tendsto_atTop_add_const_left atTop t.re tendsto_id)
      have hv_lim : Tendsto (fun R : ℝ => Complex.I * ∫ y : ℝ in (0 : ℝ)..t.im,
          g (((t.re + R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hub : Tendsto (fun R : ℝ => ((6 * C_F) * ((1 + a * (t.re + R)) ^ 8)⁻¹) * |t.im - 0|)
            atTop (𝓝 0) := by
          have h2 := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 8)).comp
            (tendsto_atTop_add_const_right atTop (t.re + a⁻¹) tendsto_id)).const_mul
              ((6 * C_F) * (a ^ 8)⁻¹)).mul_const |t.im - 0|
          rw [mul_zero, zero_mul] at h2; refine h2.congr' ?_
          filter_upwards [Ioi_mem_atTop (-t.re)] with R (hR : -t.re < R)
          dsimp [Function.comp]
          have hpos : 0 < R + (t.re + a⁻¹) := by linarith [inv_pos.mpr ha]
          rw [Real.rpow_neg hpos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show 1 + a * (t.re + R) = a * (R + (t.re + a⁻¹)) by field_simp [ha.ne']; ring, mul_pow]
          field_simp [ha.ne', hpos.ne']
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hub
        filter_upwards [Ioi_mem_atTop (-t.re)] with R (hR : -t.re < R)
        rw [norm_mul, Complex.norm_I, one_mul]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        have hy_mem : ((t.re + R : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ stripS a b := by
          rw [mem_stripS]; simpa using (abs_le_of_mem_uIcc_zero (uIoc_subset_uIcc hy)).trans (hU_sub ht)
        exact (hg_tail _ hy_mem).trans_eq (by unfold tailL; simp [abs_of_pos (by linarith : 0 < t.re + R)])
      have hsum := hh_lim.add hv_lim; rw [add_zero] at hsum
      exact hsum.congr fun R => by show _ = Complex.wedgeIntegral 0 (t + (R : ℂ)) g; rw [wedgeIntegral_zero_apply]; simp
    simpa [innerGreenStrip] using integral_Ioi_of_hasDerivAt_of_tendsto' hd_x hint_x ht_R
  have hd_inner : ∀ t ∈ openStripS a b, HasDerivAt (innerGreenStrip a F) (-g t) t := fun t ht =>
    (((hG_deriv t ht).neg).const_add c₀).congr_of_eventuallyEq
      (Filter.Eventually.mono (hU_open.mem_nhds ht) fun w hw => by
        dsimp only [Pi.neg_apply]; rw [hinner_eq_G w hw, sub_eq_add_neg])
  have hinner_even : ∀ t ∈ stripS a b, innerGreenStrip a F (-t) = innerGreenStrip a F t := by
    classical
    let g₀ : ℂ → ℂ := fun z => if z ∈ stripS a b then g z else 0
    have hg₀_eq : ∀ z ∈ stripS a b, g₀ z = g z := fun z hz =>
      ite_eq_left_iff.mpr fun h => (h hz).elim
    have hg₀_odd : ∀ z : ℂ, g₀ (-z) = -g₀ z := fun z => by
      by_cases hz : z ∈ stripS a b
      · rw [hg₀_eq (-z) (by simpa [mem_stripS] using hz), hg₀_eq z hz]
        dsimp [g]; rw [phiStrip_neg, hF_odd z hz, mul_neg]
      · rw [show g₀ (-z) = 0 from ite_eq_right_iff.mpr fun h => (hz (by simpa [mem_stripS] using h)).elim,
          show g₀ z = 0 from ite_eq_right_iff.mpr fun h => (hz h).elim, neg_zero]
    have hopen_ev : ∀ w ∈ openStripS a b, innerGreenStrip a F (-w) = innerGreenStrip a F w := fun w hw => by
      have hnw : -w ∈ openStripS a b := by simpa [mem_openStripS] using hw
      rw [hinner_eq_G (-w) hnw, hinner_eq_G w hw]; congr 1; dsimp [G]
      rw [← wedgeIntegral_strip_congr ha hab (hU_sub hnw) hg₀_eq,
        ← wedgeIntegral_strip_congr ha hab (hU_sub hw) hg₀_eq]
      exact wedgeIntegral_zero_neg_of_odd (f := g₀) (fun x => hg₀_odd (x : ℂ)) (fun y => hg₀_odd _)
    intro t ht
    by_cases him0 : t.im = 0
    · exact hopen_ev t (by rw [mem_openStripS, him0, abs_zero]; exact hH_pos)
    · let γ : ℕ → ℂ := fun n => (t.re : ℂ) + (((1 - ((n : ℝ) + 2)⁻¹) * t.im : ℝ) : ℂ) * Complex.I
      have hγ_open : ∀ n : ℕ, γ n ∈ openStripS a b := fun n => by
        rw [mem_openStripS]
        have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 :=
          (inv_anti₀ (by norm_num : (0 : ℝ) < 2)
            (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ (n : ℝ) + 2)).trans_eq (by norm_num)
        have him_γ : |(γ n).im| = (1 - ((n : ℝ) + 2)⁻¹) * |t.im| := by
          simp only [γ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, abs_mul]
          rw [abs_of_nonneg (by linarith)]
        rw [him_γ]; exact (mul_lt_of_lt_one_left (abs_pos.mpr him0) (by linarith)).trans_le ht
      have hγ_lim : Tendsto γ atTop (𝓝 t) := by
        have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
        have hreal : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 2)⁻¹) * t.im) atTop (𝓝 t.im) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0).mul_const t.im
        have hc : Tendsto (fun n : ℕ => (((1 - ((n : ℝ) + 2)⁻¹) * t.im : ℝ) : ℂ)) atTop (𝓝 (t.im : ℂ)) :=
          (Complex.continuous_ofReal.tendsto t.im).comp hreal
        have hsum := (hc.mul_const Complex.I).const_add (t.re : ℂ)
        rw [Complex.re_add_im] at hsum; exact hsum
      have h1 : Tendsto (fun n => innerGreenStrip a F (γ n)) atTop (𝓝 (innerGreenStrip a F t)) :=
        (hinner_cont t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hγ_lim (Eventually.of_forall fun n => hU_sub (hγ_open n)))
      have h2 : Tendsto (fun n => innerGreenStrip a F (-γ n)) atTop (𝓝 (innerGreenStrip a F (-t))) :=
        (hinner_cont (-t) (by simpa [mem_stripS] using ht)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hγ_lim.neg (Eventually.of_forall fun n => by simpa [mem_stripS] using hU_sub (hγ_open n)))
      exact tendsto_nhds_unique (h2.congr fun n => hopen_ev (γ n) (hγ_open n)) h1
  have hg_real : ∀ r : ℝ, (g (r : ℂ)).im = 0 := fun r => by
    dsimp [g]; rw [Complex.mul_im, phiStrip_ofReal, Complex.ofReal_im, hF_real r, mul_zero, zero_mul, add_zero]
  have hinner_real : ∀ x₀ : ℝ, (innerGreenStrip a F (x₀ : ℂ)).im = 0 := fun x₀ => by
    have hc₀_im : c₀.im = 0 := by
      have hlim : Tendsto (fun R : ℝ => (∫ x : ℝ in (0 : ℝ)..R, g (x : ℂ)).im) atTop (𝓝 c₀.im) :=
        (Complex.continuous_im.tendsto c₀).comp
          (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hg_real_int tendsto_id)
      have hzero : ∀ R : ℝ, (∫ x : ℝ in (0 : ℝ)..R, g (x : ℂ)).im = 0 := fun R => by
        have h := im_wedgeIntegral_zero_ofReal hg_real R
        rw [wedgeIntegral_zero_apply] at h; simpa using h
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun R => (hzero R).symm)
    rw [hinner_eq_G (x₀ : ℂ) (by simp [hH_pos]), Complex.sub_im, hc₀_im,
      im_wedgeIntegral_zero_ofReal hg_real x₀, sub_self]
  have hq_cont : ContinuousOn (quotDerivStrip a F) (stripS a b) :=
    ((hphi_cont.inv₀ hphi_ne).pow 2).mul hinner_cont
  have hq_diff : DifferentiableOn ℂ (quotDerivStrip a F) (openStripS a b) := fun t ht =>
    (((((hasDerivAt_phiStrip (stripS_im_lt ha hb (hU_sub ht))).1.inv
      (hphi_ne t (hU_sub ht))).pow 2).mul (hd_inner t ht)).differentiableAt).differentiableWithinAt
  have hq_even : ∀ t ∈ stripS a b, quotDerivStrip a F (-t) = quotDerivStrip a F t := fun t ht => by
    unfold quotDerivStrip; rw [phiStrip_neg, hinner_even t ht]
  have hq_real : ∀ x : ℝ, (quotDerivStrip a F (x : ℂ)).im = 0 := fun x => by
    unfold quotDerivStrip; rw [Complex.mul_im, phiStrip_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      Complex.ofReal_im, hinner_real x, mul_zero, zero_mul, add_zero]
  let C_1 : ℝ := 36 * (8 : ℝ) ^ 8
  have hinner_bound : ∀ t ∈ stripS a b,
      ‖innerGreenStrip a F t‖ ≤ (C_in_strip * C_F) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t := by
    have hpos : ∀ {t : ℂ}, t ∈ stripS a b → 0 ≤ t.re →
        ‖innerGreenStrip a F t‖ ≤ (C_in_strip * C_F) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t := by
      intro t ht htre
      have hr_pos := rhoS_pos ha hb hab ht
      have hmaj : IntegrableOn (fun x : ℝ => (C_1 * C_F * tailL a t) *
          (a ^ ((13 : ℝ) / 3) * ((1 + a * x) ^ 8)⁻¹ + (x + rhoS a t) ^ (-(13 : ℝ) / 3)))
          (Ioi (0 : ℝ)) volume :=
        ((htail8_int.const_mul _).add
          (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by linarith : -rhoS a t < 0))).const_mul _
      unfold innerGreenStrip
      calc ‖∫ x : ℝ in Ioi (0 : ℝ), phiStrip a (t + (x : ℂ)) * F (t + (x : ℂ))‖
          ≤ ∫ x : ℝ in Ioi (0 : ℝ), ‖phiStrip a (t + (x : ℂ)) * F (t + (x : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ in Ioi (0 : ℝ), (C_1 * C_F * tailL a t) *
              (a ^ ((13 : ℝ) / 3) * ((1 + a * x) ^ 8)⁻¹ + (x + rhoS a t) ^ (-(13 : ℝ) / 3)) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hmaj ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
            set t' := t + (x : ℂ)
            have ht' : t' ∈ stripS a b := by simpa [t', stripS] using ht
            have hr'_pos := rhoS_pos ha hb hab ht'
            have htail_le1 : tailL a t' ≤ tailL a t := by
              unfold tailL; simp only [t', Complex.add_re, Complex.ofReal_re, abs_of_nonneg htre,
                abs_of_pos (by linarith : 0 < t.re + x)]
              exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by nlinarith) 8)
            have htail_le2 : tailL a t' ≤ ((1 + a * x) ^ 8)⁻¹ := by
              unfold tailL; simp only [t', Complex.add_re, Complex.ofReal_re,
                abs_of_pos (by linarith : 0 < t.re + x)]
              exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by nlinarith) 8)
            have ht_nn := (tailL_pos ha.le t).le
            have ht'_nn := (tailL_pos ha.le t').le
            have hprod : ‖phiStrip a t' * F t'‖ ≤
                (C_1 * C_F * tailL a t) * ((rhoS a t') ^ (-(13 : ℝ) / 3) * tailL a t') := by
              rw [norm_mul]
              calc ‖phiStrip a t'‖ * ‖F t'‖
                  ≤ (C_1 * (rhoS a t')⁻¹ * tailL a t') * (C_F * (rhoS a t') ^ (-(10 : ℝ) / 3) * tailL a t) :=
                    mul_le_mul (phiStrip_amplitude_and_deriv_bounds ha hb hab ht').2.2.1
                      ((hF_bound t' ht').trans (mul_le_mul_of_nonneg_left htail_le1 (by positivity)))
                      (norm_nonneg _) (by positivity)
                _ = (C_1 * C_F * tailL a t) * ((rhoS a t') ^ (-(13 : ℝ) / 3) * tailL a t') := by
                    rw [← Real.rpow_neg_one, show (C_1 * (rhoS a t') ^ (-1 : ℝ) * tailL a t') *
                      (C_F * (rhoS a t') ^ (-(10 : ℝ) / 3) * tailL a t) =
                      (C_1 * C_F * tailL a t) * (((rhoS a t') ^ (-1 : ℝ) * (rhoS a t') ^ (-(10 : ℝ) / 3)) * tailL a t') by ring,
                      ← Real.rpow_add hr'_pos]
                    congr 3; norm_num
            refine hprod.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            set B := Real.pi / (2 * a) - |t.im| + (t.re + x)
            have hB_lb : x + rhoS a t ≤ B := by
              have h1 : rhoS a t ≤ Real.pi / (2 * a) - |t.im| + |t.re| := min_le_right _ _
              rw [abs_of_nonneg htre] at h1; dsimp [B]; linarith
            have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_lb
            have hmin : (rhoS a t') ^ (-(13 : ℝ) / 3) ≤ a ^ ((13 : ℝ) / 3) + B ^ (-(13 : ℝ) / 3) := by
              have hm1 := min_rpow_neg_le_add (one_div_pos.mpr ha) hB_pos ((13 : ℝ) / 3)
              have heq_rho : rhoS a t' = min (1 / a) B := by
                unfold rhoS; simp [t', B, abs_of_pos (by linarith : 0 < t.re + x)]
              rw [← heq_rho, one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv,
                show -((13 : ℝ) / 3) = -(13 : ℝ) / 3 by ring] at hm1
              exact hm1
            have hB_rpow : B ^ (-(13 : ℝ) / 3) ≤ (x + rhoS a t) ^ (-(13 : ℝ) / 3) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hB_lb (by norm_num)
            calc (rhoS a t') ^ (-(13 : ℝ) / 3) * tailL a t'
                ≤ a ^ ((13 : ℝ) / 3) * tailL a t' + B ^ (-(13 : ℝ) / 3) * tailL a t' := by
                  rw [← add_mul]; exact mul_le_mul_of_nonneg_right hmin (tailL_pos ha.le t').le
              _ ≤ a ^ ((13 : ℝ) / 3) * ((1 + a * x) ^ 8)⁻¹ + (x + rhoS a t) ^ (-(13 : ℝ) / 3) :=
                  add_le_add (mul_le_mul_of_nonneg_left htail_le2 (by positivity))
                    ((mul_le_mul_of_nonneg_left (tailL_le_one ha.le t') (Real.rpow_nonneg hB_pos.le _)).trans
                      (by linarith))
        _ = (C_1 * C_F * tailL a t) *
              (a ^ ((13 : ℝ) / 3) * (7 * a)⁻¹ +
                (rhoS a t) ^ (1 - (13 : ℝ) / 3) / ((13 : ℝ) / 3 - 1)) := by
            rw [integral_const_mul, integral_add (htail8_int.const_mul _)
              (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by linarith : -rhoS a t < 0)),
              integral_const_mul, htail8_val,
              show -(13 : ℝ) / 3 = -((13 : ℝ) / 3) by ring,
              integral_Ioi_add_rpow_eq (by norm_num) hr_pos]
        _ ≤ (C_in_strip * C_F) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t := by
            have ha_rpow : a ^ ((13 : ℝ) / 3) * (7 * a)⁻¹ ≤ (rhoS a t) ^ (-(10 : ℝ) / 3) := by
              have h1 : a ^ ((13 : ℝ) / 3) * a⁻¹ = a ^ ((10 : ℝ) / 3) := by
                rw [← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 1; norm_num
              have h2 := Real.rpow_le_rpow_of_nonpos hr_pos (rhoS_le_inv_a a t) (by norm_num : -(10 : ℝ) / 3 ≤ 0)
              rw [one_div, Real.inv_rpow ha.le, show (-(10 : ℝ) / 3) = -((10 : ℝ) / 3) by ring,
                Real.rpow_neg ha.le, inv_inv, show -((10 : ℝ) / 3) = -(10 : ℝ) / 3 by ring] at h2
              calc a ^ ((13 : ℝ) / 3) * (7 * a)⁻¹ = (1 / 7 : ℝ) * (a ^ ((13 : ℝ) / 3) * a⁻¹) := by ring
                _ ≤ (rhoS a t) ^ (-(10 : ℝ) / 3) := by rw [h1]; nlinarith [Real.rpow_nonneg ha.le ((10 : ℝ) / 3)]
            rw [show (1 : ℝ) - (13 : ℝ) / 3 = -(10 : ℝ) / 3 by norm_num,
              show (13 : ℝ) / 3 - 1 = 10 / 3 by norm_num]
            have hcf_nn : 0 ≤ C_1 * C_F * tailL a t := mul_nonneg (by positivity) (tailL_pos ha.le t).le
            have hcin : C_in_strip = 2 * C_1 := by unfold C_in_strip; dsimp [C_1]; norm_num
            rw [hcin]; nlinarith [Real.rpow_nonneg hr_pos.le (-(10 : ℝ) / 3)]
    intro t ht
    rcases le_total (0 : ℝ) t.re with hre | hre
    · exact hpos ht hre
    · have h := hpos (by simpa [mem_stripS] using ht : -t ∈ stripS a b) (by simp; linarith)
      rwa [hinner_even t ht, show rhoS a (-t) = rhoS a t by unfold rhoS; simp,
        show tailL a (-t) = tailL a t by unfold tailL; simp] at h
  have hinner_exp : ∀ {t : ℂ}, t ∈ stripS a b → 1 ≤ a * t.re →
      ‖innerGreenStrip a F t‖ ≤ 4 * C_F * Real.exp (-a * t.re) * a ^ ((10 : ℝ) / 3) * tailL a t := by
    intro t ht hre1
    have htre_pos : 0 < t.re := (pos_iff_pos_of_mul_pos (lt_of_lt_of_le zero_lt_one hre1)).mp ha
    unfold innerGreenStrip
    calc ‖∫ x : ℝ in Ioi (0 : ℝ), phiStrip a (t + (x : ℂ)) * F (t + (x : ℂ))‖
        ≤ ∫ x : ℝ in Ioi (0 : ℝ), ‖phiStrip a (t + (x : ℂ)) * F (t + (x : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ in Ioi (0 : ℝ),
            (4 * a * C_F * Real.exp (-a * t.re) * a ^ ((10 : ℝ) / 3) * tailL a t) * Real.exp (-a * x) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hexp_int.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
          set t' := t + (x : ℂ)
          have ht' : t' ∈ stripS a b := by simpa [t', stripS] using ht
          have hre_t' : t'.re = t.re + x := by simp [t']
          have h1_t' : 1 ≤ a * |t'.re| := by rw [hre_t', abs_of_pos (by linarith)]; nlinarith
          have hphi_ub := ((phiStrip_amplitude_and_deriv_bounds ha hb hab ht').2.1 h1_t').2
          rw [hre_t', abs_of_pos (by linarith), show -a * (t.re + x) = -a * t.re + -a * x by ring,
            Real.exp_add] at hphi_ub
          have hF_ub := hF_bound t' ht'
          rw [rhoS_eq_one_div_of_ge_one ha hb ht' h1_t', show (-(10 : ℝ) / 3) = -((10 : ℝ) / 3) by ring,
            one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv] at hF_ub
          have htail_le : tailL a t' ≤ tailL a t := by
            unfold tailL; rw [hre_t', abs_of_pos (by linarith), abs_of_pos htre_pos]
            exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by nlinarith) 8)
          rw [norm_mul]
          calc ‖phiStrip a t'‖ * ‖F t'‖
              ≤ (4 * a * (Real.exp (-a * t.re) * Real.exp (-a * x))) * (C_F * a ^ ((10 : ℝ) / 3) * tailL a t) :=
                mul_le_mul hphi_ub (hF_ub.trans (mul_le_mul_of_nonneg_left htail_le (by positivity)))
                  (norm_nonneg _) (by positivity)
            _ = (4 * a * C_F * Real.exp (-a * t.re) * a ^ ((10 : ℝ) / 3) * tailL a t) * Real.exp (-a * x) := by ring
      _ = 4 * C_F * Real.exp (-a * t.re) * a ^ ((10 : ℝ) / 3) * tailL a t := by
          rw [integral_const_mul, hexp_val]; field_simp [ha.ne']
  have hqd_le1 : ∀ {w : ℂ}, w ∈ stripS a b → a * |w.re| ≤ 1 →
      ‖quotDerivStrip a F w‖ ≤ (K_0_strip * C_F) * (rhoS a w) ^ (-(4 : ℝ) / 3) * tailL a w := by
    intro w hw hw1
    have hr_pos := rhoS_pos ha hb hab hw
    have hp_inv : ‖(phiStrip a w)⁻¹‖ ≤ 14 * rhoS a w := by
      rw [norm_inv]
      calc (‖phiStrip a w‖)⁻¹ ≤ ((1 / 14 : ℝ) * (rhoS a w)⁻¹)⁻¹ :=
            inv_anti₀ (by positivity) ((phiStrip_amplitude_and_deriv_bounds ha hb hab hw).1 hw1)
        _ = 14 * rhoS a w := by field_simp [hr_pos.ne']
    unfold quotDerivStrip; rw [norm_mul, norm_pow]
    calc ‖(phiStrip a w)⁻¹‖ ^ 2 * ‖innerGreenStrip a F w‖
        ≤ (14 * rhoS a w) ^ 2 * ((C_in_strip * C_F) * (rhoS a w) ^ (-(10 : ℝ) / 3) * tailL a w) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp_inv 2) (hinner_bound w hw) (norm_nonneg _) (by positivity)
      _ = (K_0_strip * C_F) * ((rhoS a w) ^ (2 : ℝ) * (rhoS a w) ^ (-(10 : ℝ) / 3)) * tailL a w := by
          rw [Real.rpow_two]; unfold K_0_strip; ring
      _ = (K_0_strip * C_F) * (rhoS a w) ^ (-(4 : ℝ) / 3) * tailL a w := by
          rw [← Real.rpow_add hr_pos]; congr 3; norm_num
  have hqd_ge1 : ∀ {w : ℂ}, w ∈ stripS a b → 1 ≤ a * w.re →
      ‖quotDerivStrip a F w‖ ≤ 9 * C_F * a ^ ((4 : ℝ) / 3) * Real.exp (a * w.re) * tailL a w := by
    intro w hw hw1
    have hw_pos : 0 < w.re := (pos_iff_pos_of_mul_pos (lt_of_lt_of_le zero_lt_one hw1)).mp ha
    have hp_lb := ((phiStrip_amplitude_and_deriv_bounds ha hb hab hw).2.1 (by rwa [abs_of_pos hw_pos])).1
    rw [abs_of_pos hw_pos] at hp_lb
    have hp_inv : ‖(phiStrip a w)⁻¹‖ ≤ (3 / (2 * a)) * Real.exp (a * w.re) := by
      rw [norm_inv]
      calc (‖phiStrip a w‖)⁻¹ ≤ ((2 * a / 3) * Real.exp (-a * w.re))⁻¹ := inv_anti₀ (by positivity) hp_lb
        _ = (3 / (2 * a)) * Real.exp (a * w.re) := by
            rw [mul_inv, show -a * w.re = -(a * w.re) by ring, Real.exp_neg, inv_inv]; field_simp [ha.ne']
    unfold quotDerivStrip; rw [norm_mul, norm_pow]
    calc ‖(phiStrip a w)⁻¹‖ ^ 2 * ‖innerGreenStrip a F w‖
        ≤ ((3 / (2 * a)) * Real.exp (a * w.re)) ^ 2 *
            (4 * C_F * Real.exp (-a * w.re) * a ^ ((10 : ℝ) / 3) * tailL a w) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp_inv 2) (hinner_exp hw hw1) (norm_nonneg _) (by positivity)
      _ = 9 * C_F * (a ^ (-2 : ℝ) * a ^ ((10 : ℝ) / 3)) *
            (Real.exp (a * w.re) * (Real.exp (a * w.re) * Real.exp (-(a * w.re)))) * tailL a w := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast,
            show -a * w.re = -(a * w.re) by ring]; field_simp [ha.ne']; ring
      _ = 9 * C_F * a ^ ((4 : ℝ) / 3) * Real.exp (a * w.re) * tailL a w := by
          rw [← Real.rpow_add ha, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; congr 3; norm_num
  have hqd_real_nonneg : ∀ {x : ℝ}, 0 ≤ x →
      ‖quotDerivStrip a F (x : ℂ)‖ ≤
        (K_0_strip * C_F) * a ^ ((4 : ℝ) / 3) * Real.exp (a * x) * tailL a (x : ℂ) := by
    intro x hx
    have hx_mem : (x : ℂ) ∈ stripS a b := by simp [hH_pos.le]
    rcases le_total (a * x) 1 with hax | hax
    · have h1 := hqd_le1 hx_mem (by simpa [abs_of_nonneg hx] using hax)
      rw [rhoS_ofReal ha x, show (-(4 : ℝ) / 3) = -((4 : ℝ) / 3) by ring,
        one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv] at h1
      calc ‖quotDerivStrip a F (x : ℂ)‖
          ≤ (K_0_strip * C_F) * a ^ ((4 : ℝ) / 3) * 1 * tailL a (x : ℂ) := by linarith
        _ ≤ (K_0_strip * C_F) * a ^ ((4 : ℝ) / 3) * Real.exp (a * x) * tailL a (x : ℂ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.one_le_exp (mul_nonneg ha.le hx)) (by unfold K_0_strip C_in_strip; positivity))
              (tailL_pos ha.le _).le
    · refine (hqd_ge1 hx_mem (by simpa using hax)).trans ?_
      have h9 : (9 : ℝ) ≤ K_0_strip := by unfold K_0_strip C_in_strip; norm_num
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 hCF) (by positivity))
        (Real.exp_pos _).le) (tailL_pos ha.le _).le
  exact ⟨hphi_ne, hinner_cont, hd_inner, hinner_even, hinner_real, hq_cont, hq_diff, hq_even, hq_real,
    hinner_bound, hinner_exp, hqd_le1, hqd_ge1, hqd_real_nonneg⟩

end R01
end Splitting
end SmallParameterStandardMap
