module

public import SmallParameterStandardMap.Splitting.R01.Step5a_SeparatrixODE
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

/-! # `R01` Stage 5b: Horizontal-Domain `wedgeIntegral` Primitives and UHP Scalar Green's Inverse -/
namespace SmallParameterStandardMap
namespace Splitting
namespace R01
open Set Filter Metric MeasureTheory
open scoped Topology Interval

/-! ## 1. `Complex.wedgeIntegral` symmetries and horizontal-invariant primitives -/
lemma wedgeIntegral_zero_apply (t : ℂ) (f : ℂ → ℂ) :
    Complex.wedgeIntegral 0 t f =
      (∫ x : ℝ in (0 : ℝ)..t.re, f (x : ℂ)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..t.im, f ((t.re : ℂ) + (y : ℂ) * Complex.I)) := by
  simp [Complex.wedgeIntegral]
lemma wedgeIntegral_zero_zero (f : ℂ → ℂ) : Complex.wedgeIntegral 0 0 f = 0 := by
  simp [wedgeIntegral_zero_apply]

private lemma wedgeIntegral_zero_neg_of_parity (ε : ℂ) {f : ℂ → ℂ} {t : ℂ}
    (hp1 : ∀ x : ℝ, f (-(x : ℂ)) = ε * f (x : ℂ))
    (hp2 : ∀ y : ℝ, f (-((t.re : ℂ) + (y : ℂ) * Complex.I)) =
      ε * f ((t.re : ℂ) + (y : ℂ) * Complex.I)) :
    Complex.wedgeIntegral 0 (-t) f = (-ε) * Complex.wedgeIntegral 0 t f := by
  rw [wedgeIntegral_zero_apply, wedgeIntegral_zero_apply, Complex.neg_re, Complex.neg_im]
  have h1 : (∫ x : ℝ in (0 : ℝ)..(-t.re), f (x : ℂ)) =
      (-ε) * ∫ x : ℝ in (0 : ℝ)..t.re, f (x : ℂ) := by
    have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t.re) (fun x : ℝ => f (x : ℂ))
    rw [neg_zero, intervalIntegral.integral_symm 0 (-t.re)] at hc
    have hneg : (∫ x : ℝ in (0 : ℝ)..(-t.re), f (x : ℂ)) =
        -(∫ x : ℝ in (0 : ℝ)..t.re, f ((-x : ℝ) : ℂ)) := by linear_combination hc
    rw [hneg, show (∫ x : ℝ in (0 : ℝ)..t.re, f ((-x : ℝ) : ℂ)) =
      ∫ x : ℝ in (0 : ℝ)..t.re, ε * f (x : ℂ) from
        intervalIntegral.integral_congr fun x _ => by rw [Complex.ofReal_neg]; exact hp1 x,
      intervalIntegral.integral_const_mul]; ring
  have h2 : (∫ y : ℝ in (0 : ℝ)..(-t.im), f (((-t.re : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      (-ε) * ∫ y : ℝ in (0 : ℝ)..t.im, f ((t.re : ℂ) + (y : ℂ) * Complex.I) := by
    have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t.im)
      (fun y : ℝ => f (((-t.re : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    rw [neg_zero, intervalIntegral.integral_symm 0 (-t.im)] at hc
    have hneg : (∫ y : ℝ in (0 : ℝ)..(-t.im), f (((-t.re : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        -(∫ y : ℝ in (0 : ℝ)..t.im, f (((-t.re : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) := by
      linear_combination hc
    rw [hneg, show (∫ y : ℝ in (0 : ℝ)..t.im, f (((-t.re : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) =
      ∫ y : ℝ in (0 : ℝ)..t.im, ε * f ((t.re : ℂ) + (y : ℂ) * Complex.I) from
        intervalIntegral.integral_congr fun y _ => by
          rw [show ((-t.re : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
            -((t.re : ℂ) + (y : ℂ) * Complex.I) by push_cast; ring]; exact hp2 y,
      intervalIntegral.integral_const_mul]; ring
  rw [h1, h2]; ring

lemma wedgeIntegral_zero_neg_of_odd {f : ℂ → ℂ} {t : ℂ}
    (hodd1 : ∀ x : ℝ, f (-(x : ℂ)) = -f (x : ℂ))
    (hodd2 : ∀ y : ℝ, f (-((t.re : ℂ) + (y : ℂ) * Complex.I)) =
      -f ((t.re : ℂ) + (y : ℂ) * Complex.I)) :
    Complex.wedgeIntegral 0 (-t) f = Complex.wedgeIntegral 0 t f := by
  simpa using wedgeIntegral_zero_neg_of_parity (-1 : ℂ)
    (fun x => by simpa using hodd1 x) (fun y => by simpa using hodd2 y)

lemma wedgeIntegral_zero_neg_of_even {f : ℂ → ℂ} {t : ℂ}
    (heven1 : ∀ x : ℝ, f (-(x : ℂ)) = f (x : ℂ))
    (heven2 : ∀ y : ℝ, f (-((t.re : ℂ) + (y : ℂ) * Complex.I)) =
      f ((t.re : ℂ) + (y : ℂ) * Complex.I)) :
    Complex.wedgeIntegral 0 (-t) f = -Complex.wedgeIntegral 0 t f := by
  simpa using wedgeIntegral_zero_neg_of_parity (1 : ℂ)
    (fun x => by simpa using heven1 x) (fun y => by simpa using heven2 y)

lemma im_wedgeIntegral_zero_ofReal {f : ℂ → ℂ} (hreal : ∀ x : ℝ, (f (x : ℂ)).im = 0) (x₀ : ℝ) :
    (Complex.wedgeIntegral 0 (x₀ : ℂ) f).im = 0 := by
  rw [wedgeIntegral_zero_apply]
  simp only [Complex.ofReal_re, Complex.ofReal_im, intervalIntegral.integral_same, mul_zero, add_zero]
  have hfn : (fun x : ℝ => f (x : ℂ)) = fun x : ℝ => ((f (x : ℂ)).re : ℂ) := by
    ext x; apply Complex.ext <;> simp [hreal x]
  rw [hfn, intervalIntegral.integral_ofReal, Complex.ofReal_im]

/-- On any open convex domain `U ⊆ ℂ` invariant under horizontal shifts, `Complex.wedgeIntegral c · f`
is a holomorphic primitive of any `DifferentiableOn ℂ f U`. -/
theorem hasDerivAt_wedgeIntegral_of_im_mem {U : Set ℂ} {f : ℂ → ℂ} {c z : ℂ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_im : ∀ {w : ℂ}, w ∈ U → ∀ x : ℝ, (x : ℂ) + (w.im : ℂ) * Complex.I ∈ U)
    (hf : DifferentiableOn ℂ f U) (hc : c ∈ U) (hz : z ∈ U) :
    HasDerivAt (fun w => Complex.wedgeIntegral c w f) (f z) z := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open z hz
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have hloc : HasDerivAt (fun w => Complex.wedgeIntegral z w f) (f z) z :=
    (hf.mono hball).isConservativeOn.hasDerivAt_wedgeIntegral
      (hf_cont.mono hball) (mem_ball_self hr_pos)
  have hint_h : ∀ (a₁ a₂ : ℝ) {q : ℂ}, q ∈ U →
      IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (q.im : ℂ) * Complex.I)) volume a₁ a₂ := by
    intro a₁ a₂ q hq
    exact (hf_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      fun x _ => hU_im hq x).intervalIntegrable
  have hint_v : ∀ (a : ℝ) {q₁ q₂ : ℂ}, q₁ ∈ U → q₂ ∈ U →
      IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * Complex.I)) volume q₁.im q₂.im := by
    intro a q₁ q₂ hq₁ hq₂
    let c₁ : ℂ := (a : ℂ) + (q₁.im : ℂ) * Complex.I
    let c₂ : ℂ := (a : ℂ) + (q₂.im : ℂ) * Complex.I
    have hrect_v : Complex.Rectangle c₁ c₂ ⊆ U :=
      Complex.Convex.rectangle_subset hU_conv (hU_im hq₁ a) (hU_im hq₂ a)
        (by simpa [c₁, c₂] using hU_im hq₂ a) (by simpa [c₁, c₂] using hU_im hq₁ a)
    have hsub : (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) '' [[q₁.im, q₂.im]] ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩; exact hrect_v ⟨by simp [c₁, c₂], by simpa [c₁, c₂] using hy⟩
    exact ((hf_cont.mono hsub).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (mapsTo_image _ _)).intervalIntegrable
  have hev : (fun w => Complex.wedgeIntegral c w f) =ᶠ[𝓝 z]
      (fun w => Complex.wedgeIntegral c z f + Complex.wedgeIntegral z w f) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with w hw_ball
    have hw : w ∈ U := hball hw_ball
    have hI₁ : (∫ x in c.re..w.re, f ((x : ℂ) + (c.im : ℂ) * Complex.I)) =
        (∫ x in c.re..z.re, f ((x : ℂ) + (c.im : ℂ) * Complex.I)) +
          ∫ x in z.re..w.re, f ((x : ℂ) + (c.im : ℂ) * Complex.I) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint_h _ _ hc) (hint_h _ _ hc)).symm
    have hI₂ : (∫ y in c.im..w.im, f ((w.re : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ y in c.im..z.im, f ((w.re : ℂ) + (y : ℂ) * Complex.I)) +
          ∫ y in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * Complex.I) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint_v _ hc hz) (hint_v _ hz hw)).symm
    let p₁ : ℂ := (z.re : ℂ) + (c.im : ℂ) * Complex.I
    let p₂ : ℂ := (w.re : ℂ) + (z.im : ℂ) * Complex.I
    have hp₁_re : p₁.re = z.re := by simp [p₁]
    have hp₁_im : p₁.im = c.im := by simp [p₁]
    have hp₂_re : p₂.re = w.re := by simp [p₂]
    have hp₂_im : p₂.im = z.im := by simp [p₂]
    have hrect : Complex.Rectangle p₁ p₂ ⊆ U :=
      Complex.Convex.rectangle_subset hU_conv (hU_im hc z.re) (hU_im hz w.re)
        (by rw [hp₁_re, hp₂_im]; exact hU_im hz z.re)
        (by rw [hp₂_re, hp₁_im]; exact hU_im hc w.re)
    have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f p₁ p₂ (hf.mono hrect)
    simp only [hp₁_re, hp₁_im, hp₂_re, hp₂_im, smul_eq_mul] at hzero
    dsimp [Complex.wedgeIntegral]
    rw [hI₁, hI₂]; linear_combination hzero
  exact (hloc.const_add (Complex.wedgeIntegral c z f)).congr_of_eventuallyEq hev

/-! ## 2. Shifted improper power integrals and vertical-ray differentiation on `openUhp0` -/

def openUhp0 : Set ℂ := { s : ℂ | 0 < s.im }
@[simp] lemma mem_openUhp0 {s : ℂ} : s ∈ openUhp0 ↔ 0 < s.im := Iff.rfl
@[simp] lemma mem_uhp {s : ℂ} : s ∈ uhp ↔ 0 ≤ s.im := Iff.rfl
lemma openUhp0_subset_uhp : openUhp0 ⊆ uhp := fun _ hs => mem_uhp.mpr (le_of_lt (mem_openUhp0.mp hs))

lemma integral_Ioi_add_rpow_eq {p m : ℝ} (hp : 1 < p) (hm : 0 < m) :
    (∫ y : ℝ in Ioi (0 : ℝ), (y + m) ^ (-p)) = m ^ (1 - p) / (p - 1) := by
  have ha : -p < -1 := by linarith
  have hne1 : -p + 1 ≠ 0 := by linarith
  have hne2 : p - 1 ≠ 0 := by linarith
  have hd : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => (t + m) ^ (-p + 1) / (-p + 1)) ((y + m) ^ (-p)) y := by
    intro y hy
    have hpos : 0 < y + m := by linarith [mem_Ici.mp hy]
    have h1 := ((hasDerivAt_id y).add_const m).rpow_const (p := -p + 1) (Or.inl hpos.ne')
    refine (h1.div_const (-p + 1)).congr_deriv ?_
    rw [id_eq]; field_simp [hne1]; congr 1; ring
  have ht : Tendsto (fun t : ℝ => (t + m) ^ (-p + 1) / (-p + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (t + m) ^ (-(p - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).comp
        (tendsto_atTop_add_const_right atTop m tendsto_id)
    simpa [show -p + 1 = -(p - 1) by ring] using h1.div_const (-p + 1)
  have hint : IntegrableOn (fun y : ℝ => (y + m) ^ (-p)) (Ioi (0 : ℝ)) :=
    integrableOn_add_rpow_Ioi_of_lt ha (by linarith)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht, zero_add,
    show -p + 1 = 1 - p by ring]
  have hne3 : 1 - p ≠ 0 := by linarith
  field_simp [hne2, hne3]; ring

theorem hasDerivAt_verticalRay_uhp {b M p : ℝ} {h : ℂ → ℂ} {s : ℂ}
    (hb : 1 ≤ b) (hM : 0 ≤ M) (hp : 1 < p)
    (hh : DifferentiableOn ℂ h openUhp0)
    (hbound : ∀ w ∈ openUhp0, ‖h w‖ ≤ M * (rho0 b w) ^ (-p))
    (hs : s ∈ openUhp0) :
    HasDerivAt (fun w => Complex.I * ∫ y : ℝ in Ioi (0 : ℝ), h (w + (y : ℂ) * Complex.I))
      (-h s) s := by
  have hU_open : IsOpen openUhp0 := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ openUhp0 := convex_halfSpace_im_gt 0
  have hU_im : ∀ {w : ℂ}, w ∈ openUhp0 → ∀ x : ℝ, (x : ℂ) + (w.im : ℂ) * Complex.I ∈ openUhp0 := by
    intro w hw x; rw [mem_openUhp0] at hw ⊢; simpa using hw
  have hI_mem : Complex.I ∈ openUhp0 := by simp
  let H : ℂ → ℂ := fun w => Complex.wedgeIntegral Complex.I w h
  have hH_deriv : ∀ w ∈ openUhp0, HasDerivAt H (h w) w := fun w hw =>
    hasDerivAt_wedgeIntegral_of_im_mem hU_open hU_conv hU_im hh hI_mem hw
  have hh_vert_int : IntegrableOn (fun y : ℝ => h ((y : ℂ) * Complex.I)) (Ioi (1 : ℝ)) volume := by
    have hmaj : IntegrableOn (fun y : ℝ => M * (y + b) ^ (-p)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)).const_mul M
    have hcont : ContinuousOn (fun y : ℝ => h ((y : ℂ) * Complex.I)) (Ioi (1 : ℝ)) :=
      hh.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun y (hy : 1 < y) => by simp; linarith
    refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    have hy_mem : (y : ℂ) * Complex.I ∈ openUhp0 := by simp; linarith
    have hrho_eq : rho0 b ((y : ℂ) * Complex.I) = y + b := by unfold rho0; simp; ring
    exact (hbound _ hy_mem).trans_eq (by rw [hrho_eq])
  let C_h : ℂ := Complex.I * ∫ y : ℝ in Ioi (1 : ℝ), h ((y : ℂ) * Complex.I)
  have hray_eq : ∀ w ∈ openUhp0,
      Complex.I * (∫ y : ℝ in Ioi (0 : ℝ), h (w + (y : ℂ) * Complex.I)) = C_h - H w := by
    intro w hw
    have hw_im : 0 < w.im := hw
    have hρw_pos : 0 < rho0 b w := by unfold rho0; linarith [abs_nonneg w.re]
    have hd_y : ∀ y ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => H (w + (t : ℂ) * Complex.I))
          (Complex.I * h (w + (y : ℂ) * Complex.I)) y := by
      intro y (hy : 0 ≤ y)
      have hwy : w + (y : ℂ) * Complex.I ∈ openUhp0 := by simp; linarith
      have h1 : HasDerivAt (fun t : ℝ => w + (t : ℂ) * Complex.I) Complex.I y := by
        have hm : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
        exact hm.const_add w
      change HasDerivAt (H ∘ fun t : ℝ => w + (t : ℂ) * Complex.I) _ y
      exact ((hH_deriv _ hwy).scomp y h1).congr_deriv (by simp only [smul_eq_mul])
    have hint_y : IntegrableOn (fun y : ℝ => Complex.I * h (w + (y : ℂ) * Complex.I))
        (Ioi (0 : ℝ)) volume := by
      have hmaj : IntegrableOn (fun y : ℝ => M * (y + rho0 b w) ^ (-p)) (Ioi (0 : ℝ)) volume :=
        (integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)).const_mul M
      have hcont : ContinuousOn (fun y : ℝ => Complex.I * h (w + (y : ℂ) * Complex.I)) (Ioi (0 : ℝ)) :=
        continuousOn_const.mul (hh.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun y (hy : 0 < y) => by simp; linarith)
      refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have hwy : w + (y : ℂ) * Complex.I ∈ openUhp0 := by simp; linarith
      have hrho_eq : rho0 b (w + (y : ℂ) * Complex.I) = y + rho0 b w := by unfold rho0; simp; ring
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (hbound _ hwy).trans_eq (by rw [hrho_eq])
    have ht_R : Tendsto (fun R : ℝ => H (w + (R : ℂ) * Complex.I)) atTop (𝓝 C_h) := by
      have htop : Tendsto (fun R : ℝ => ∫ x : ℝ in (0 : ℝ)..w.re,
          h ((x : ℂ) + ((w.im + R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hub : Tendsto (fun R : ℝ => (M * (b + R) ^ (-p)) * |w.re - 0|) atTop (𝓝 0) := by
          have hr0 : Tendsto (fun R : ℝ => (R + b) ^ (-p)) atTop (𝓝 0) :=
            (tendsto_rpow_neg_atTop (by linarith : 0 < p)).comp
              (tendsto_atTop_add_const_right atTop b tendsto_id)
          simpa [add_comm b] using (hr0.const_mul M).mul_const |w.re - 0|
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hub
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R (hR : 0 < R)
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
        have hx_mem : (x : ℂ) + ((w.im + R : ℝ) : ℂ) * Complex.I ∈ openUhp0 := by simp; linarith
        have hrho_ge : b + R ≤ rho0 b ((x : ℂ) + ((w.im + R : ℝ) : ℂ) * Complex.I) := by
          unfold rho0; simp; linarith [abs_nonneg x]
        exact (hbound _ hx_mem).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hrho_ge (by linarith)) hM)
      have hvert : Tendsto (fun R : ℝ => Complex.I * ∫ y : ℝ in (1 : ℝ)..(w.im + R),
          h ((y : ℂ) * Complex.I)) atTop (𝓝 C_h) := by
        dsimp [C_h]
        exact (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hh_vert_int
          (tendsto_atTop_add_const_left atTop w.im tendsto_id)).const_mul Complex.I
      have hsum := htop.add hvert; rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [Ioi_mem_atTop (1 : ℝ)] with R (hR : 1 < R)
      let qR : ℂ := (w.re : ℂ) + ((w.im + R : ℝ) : ℂ) * Complex.I
      have hrect : Complex.Rectangle Complex.I qR ⊆ openUhp0 := by
        refine Complex.Convex.rectangle_subset hU_conv hI_mem ?_ ?_ ?_ <;> (simp [qR]; try linarith)
      have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h Complex.I qR
        (hh.mono hrect)
      dsimp [H, Complex.wedgeIntegral]
      simp only [qR, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_add,
        mul_zero, mul_one, one_mul, sub_self, add_zero, zero_add, smul_eq_mul] at hzero ⊢
      linear_combination -hzero
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd_y hint_y ht_R
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hftc
    rw [← integral_const_mul, hftc]
  exact (((hH_deriv s hs).neg).const_add C_h).congr_of_eventuallyEq
    (Filter.Eventually.mono (hU_open.mem_nhds hs) fun w hw => by
      dsimp only [Pi.neg_apply]; rw [hray_eq w hw, sub_eq_add_neg])

/-! ## 3. UHP scalar Green's inverse `scalarGreenUhp` and Wronskian ODE uniqueness -/

noncomputable def phi0Uhp (b : ℝ) (s : ℂ) : ℂ := (2 : ℂ) / (3 * zLim b s)
noncomputable def phi0UhpDeriv (b : ℝ) (s : ℂ) : ℂ := (2 * Complex.I) / (3 * (zLim b s) ^ 2)

lemma phi0Uhp_norm_bounds {b : ℝ} {w : ℂ} (hb : 1 ≤ b) (hw : w ∈ uhp) :
    (2 / 3 : ℝ) * (rho0 b w)⁻¹ ≤ ‖phi0Uhp b w‖ ∧
    ‖phi0Uhp b w‖ ≤ (4 / 3 : ℝ) * (rho0 b w)⁻¹ ∧
    ‖(phi0Uhp b w)⁻¹‖ ≤ (3 / 2 : ℝ) * rho0 b w ∧
    ‖phi0UhpDeriv b w‖ ≤ (8 / 3 : ℝ) * (rho0 b w) ^ (-(2 : ℝ)) := by
  obtain ⟨hb_le, hlo, hhi⟩ := rho0_bounds_norm_zLim hb hw
  have hr_pos : 0 < rho0 b w := lt_of_lt_of_le zero_lt_one (hb.trans hb_le)
  have hz_pos : 0 < ‖zLim b w‖ := lt_of_lt_of_le (by positivity) hlo
  have hp1 : (2 / 3 : ℝ) * (rho0 b w)⁻¹ ≤ ‖phi0Uhp b w‖ := by
    unfold phi0Uhp; rw [norm_div, norm_mul, Complex.norm_ofNat, show ‖(3 : ℂ)‖ = 3 by norm_num]
    calc (2 / 3 : ℝ) * (rho0 b w)⁻¹ = 2 / (3 * rho0 b w) := by ring
      _ ≤ 2 / (3 * ‖zLim b w‖) := div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
  have hp2 : ‖phi0Uhp b w‖ ≤ (4 / 3 : ℝ) * (rho0 b w)⁻¹ := by
    unfold phi0Uhp; rw [norm_div, norm_mul, Complex.norm_ofNat, show ‖(3 : ℂ)‖ = 3 by norm_num]
    calc 2 / (3 * ‖zLim b w‖) ≤ 2 / (3 * ((1 / 2 : ℝ) * rho0 b w)) :=
          div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
      _ = (4 / 3 : ℝ) * (rho0 b w)⁻¹ := by field_simp [hr_pos.ne']; ring
  have hp3 : ‖(phi0Uhp b w)⁻¹‖ ≤ (3 / 2 : ℝ) * rho0 b w := by
    rw [norm_inv]
    calc (‖phi0Uhp b w‖)⁻¹ ≤ ((2 / 3 : ℝ) * (rho0 b w)⁻¹)⁻¹ := inv_anti₀ (by positivity) hp1
      _ = (3 / 2 : ℝ) * rho0 b w := by field_simp [hr_pos.ne']
  have hp4 : ‖phi0UhpDeriv b w‖ ≤ (8 / 3 : ℝ) * (rho0 b w) ^ (-(2 : ℝ)) := by
    unfold phi0UhpDeriv
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      show ‖(3 : ℂ)‖ = 3 by norm_num, norm_pow, Real.rpow_neg hr_pos.le, Real.rpow_two]
    calc 2 / (3 * ‖zLim b w‖ ^ 2) ≤ 2 / (3 * ((1 / 2 : ℝ) * rho0 b w) ^ 2) :=
          div_le_div₀ (by norm_num) le_rfl (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) (by norm_num))
      _ = (8 / 3 : ℝ) * ((rho0 b w) ^ 2)⁻¹ := by field_simp [hr_pos.ne']; ring
  exact ⟨hp1, hp2, hp3, hp4⟩

lemma hasDerivAt_phi0Uhp {b : ℝ} {s : ℂ} (hb : 0 < b) (hs : s ∈ uhp) :
    HasDerivAt (phi0Uhp b) (phi0UhpDeriv b s) s ∧
    HasDerivAt (phi0UhpDeriv b) (-(2 / (zLim b s) ^ 2) * phi0Uhp b s) s := by
  have hz_ne : zLim b s ≠ 0 := Complex.slitPlane_ne_zero (zLim_mem_slitPlane hb hs)
  have hdz : HasDerivAt (zLim b) (-Complex.I) s := by
    unfold zLim
    have h1 : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I s := by
      simpa using (hasDerivAt_id s).const_mul Complex.I
    simpa [sub_eq_add_neg] using h1.neg.const_add (b : ℂ)
  constructor
  · have h1 := ((hdz.const_mul (3 : ℂ)).inv (mul_ne_zero (by norm_num) hz_ne)).const_mul (2 : ℂ)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun w => by
      dsimp [phi0Uhp]; rw [div_eq_mul_inv])).congr_deriv ?_
    unfold phi0UhpDeriv; field_simp [hz_ne]
  · have hsq : HasDerivAt (fun w => (3 : ℂ) * (zLim b w) ^ 2)
        ((3 : ℂ) * ((2 : ℂ) * zLim b s ^ (2 - 1) * (-Complex.I))) s :=
      (hdz.pow 2).const_mul (3 : ℂ)
    have h2 := (hsq.inv (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz_ne))).const_mul (2 * Complex.I)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun w => by
      dsimp [phi0UhpDeriv]; rw [div_eq_mul_inv])).congr_deriv ?_
    unfold phi0Uhp; field_simp [hz_ne]; ring_nf; rw [Complex.I_sq]; ring

noncomputable def innerGreenUhp (b : ℝ) (F0 : ℂ → ℂ) (s : ℂ) : ℂ :=
  Complex.I * ∫ y : ℝ in Ioi (0 : ℝ), phi0Uhp b (s + (y : ℂ) * Complex.I) * F0 (s + (y : ℂ) * Complex.I)
noncomputable def quotDerivUhp (b : ℝ) (F0 : ℂ → ℂ) (s : ℂ) : ℂ :=
  (phi0Uhp b s)⁻¹ ^ 2 * innerGreenUhp b F0 s
noncomputable def quotUhp (b : ℝ) (F0 : ℂ → ℂ) (s : ℂ) : ℂ :=
  -(Complex.I * ∫ y : ℝ in Ioi (0 : ℝ), quotDerivUhp b F0 (s + (y : ℂ) * Complex.I))
noncomputable def scalarGreenUhp (b : ℝ) (F0 : ℂ → ℂ) (s : ℂ) : ℂ := phi0Uhp b s * quotUhp b F0 s
noncomputable def scalarGreenUhpDeriv (b : ℝ) (F0 : ℂ → ℂ) (s : ℂ) : ℂ :=
  phi0UhpDeriv b s * quotUhp b F0 s + (phi0Uhp b s)⁻¹ * innerGreenUhp b F0 s

theorem scalarGreenUhp_bounds {b C_F : ℝ} {F0 : ℂ → ℂ}
    (hb : 1 ≤ b) (hCF : 0 ≤ C_F)
    (hbound : ∀ s ∈ uhp, ‖F0 s‖ ≤ C_F * (rho0 b s) ^ (-(10 : ℝ) / 3)) :
    (∀ s ∈ uhp, ‖innerGreenUhp b F0 s‖ ≤ C_F * (rho0 b s) ^ (-(10 : ℝ) / 3)) ∧
    (∀ s ∈ uhp, ‖quotDerivUhp b F0 s‖ ≤ (3 * C_F) * (rho0 b s) ^ (-(4 : ℝ) / 3)) ∧
    (∀ s ∈ uhp, ‖quotUhp b F0 s‖ ≤ (9 * C_F) * (rho0 b s) ^ (-(1 : ℝ) / 3)) ∧
    (∀ s ∈ uhp, ‖scalarGreenUhp b F0 s‖ ≤ (12 * C_F) * (rho0 b s) ^ (-(4 : ℝ) / 3)) ∧
    (∀ s ∈ uhp, ‖scalarGreenUhpDeriv b F0 s‖ ≤ (26 * C_F) * (rho0 b s) ^ (-(7 : ℝ) / 3)) := by
  have hinner : ∀ s ∈ uhp, ‖innerGreenUhp b F0 s‖ ≤ C_F * (rho0 b s) ^ (-(10 : ℝ) / 3) := by
    intro s hs
    have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb.trans (rho0_bounds_norm_zLim hb hs).1)
    unfold innerGreenUhp; rw [norm_mul, Complex.norm_I, one_mul]
    have hmaj : IntegrableOn (fun y : ℝ => ((4 / 3 : ℝ) * C_F) * (y + rho0 b s) ^ (-(13 : ℝ) / 3))
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by linarith)).const_mul _
    calc ‖∫ y : ℝ in Ioi (0 : ℝ), phi0Uhp b (s + (y : ℂ) * Complex.I) * F0 (s + (y : ℂ) * Complex.I)‖
        ≤ ∫ y : ℝ in Ioi (0 : ℝ), ‖phi0Uhp b (s + (y : ℂ) * Complex.I) * F0 (s + (y : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ in Ioi (0 : ℝ), ((4 / 3 : ℝ) * C_F) * (y + rho0 b s) ^ (-(13 : ℝ) / 3) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hmaj ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          have hy0 : 0 < y := hy
          have hsy : s + (y : ℂ) * Complex.I ∈ uhp := by simp; linarith [mem_uhp.mp hs]
          have hrho_y : rho0 b (s + (y : ℂ) * Complex.I) = y + rho0 b s := by unfold rho0; simp; ring
          have hpos_y : 0 < y + rho0 b s := by linarith
          rw [norm_mul]
          calc ‖phi0Uhp b (s + (y : ℂ) * Complex.I)‖ * ‖F0 (s + (y : ℂ) * Complex.I)‖
              ≤ ((4 / 3 : ℝ) * (y + rho0 b s)⁻¹) * (C_F * (y + rho0 b s) ^ (-(10 : ℝ) / 3)) := by
                rw [← hrho_y]
                exact mul_le_mul (phi0Uhp_norm_bounds hb hsy).2.1 (hbound _ hsy)
                  (norm_nonneg _) (mul_nonneg (by norm_num) (inv_nonneg.mpr (by rw [hrho_y]; exact hpos_y.le)))
            _ = ((4 / 3 : ℝ) * C_F) * ((y + rho0 b s) ^ (-1 : ℝ) * (y + rho0 b s) ^ (-(10 : ℝ) / 3)) := by
                rw [Real.rpow_neg_one]; ring
            _ = ((4 / 3 : ℝ) * C_F) * (y + rho0 b s) ^ (-(13 : ℝ) / 3) := by
                rw [← Real.rpow_add hpos_y]; congr 2; norm_num
      _ = ((4 / 3 : ℝ) * C_F) * ((rho0 b s) ^ (1 - (13 : ℝ) / 3) / ((13 : ℝ) / 3 - 1)) := by
          rw [integral_const_mul, show -(13 : ℝ) / 3 = -((13 : ℝ) / 3) by ring,
            integral_Ioi_add_rpow_eq (by norm_num) hr_pos]
      _ ≤ C_F * (rho0 b s) ^ (-(10 : ℝ) / 3) := by
          rw [show (1 : ℝ) - (13 : ℝ) / 3 = -(10 : ℝ) / 3 by norm_num,
            show (13 : ℝ) / 3 - 1 = 10 / 3 by norm_num]
          nlinarith [Real.rpow_nonneg hr_pos.le (-(10 : ℝ) / 3)]
  have hqd : ∀ s ∈ uhp, ‖quotDerivUhp b F0 s‖ ≤ (3 * C_F) * (rho0 b s) ^ (-(4 : ℝ) / 3) := by
    intro s hs
    have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb.trans (rho0_bounds_norm_zLim hb hs).1)
    unfold quotDerivUhp; rw [norm_mul, norm_pow]
    calc ‖(phi0Uhp b s)⁻¹‖ ^ 2 * ‖innerGreenUhp b F0 s‖
        ≤ ((3 / 2 : ℝ) * rho0 b s) ^ 2 * (C_F * (rho0 b s) ^ (-(10 : ℝ) / 3)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (phi0Uhp_norm_bounds hb hs).2.2.1 2)
            (hinner s hs) (norm_nonneg _) (by positivity)
      _ = ((9 / 4 : ℝ) * C_F) * ((rho0 b s) ^ (2 : ℝ) * (rho0 b s) ^ (-(10 : ℝ) / 3)) := by
          rw [Real.rpow_two]; ring
      _ = ((9 / 4 : ℝ) * C_F) * (rho0 b s) ^ (-(4 : ℝ) / 3) := by
          rw [← Real.rpow_add hr_pos]; congr 2; norm_num
      _ ≤ (3 * C_F) * (rho0 b s) ^ (-(4 : ℝ) / 3) := by
          nlinarith [Real.rpow_nonneg hr_pos.le (-(4 : ℝ) / 3)]
  have hq : ∀ s ∈ uhp, ‖quotUhp b F0 s‖ ≤ (9 * C_F) * (rho0 b s) ^ (-(1 : ℝ) / 3) := by
    intro s hs
    have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb.trans (rho0_bounds_norm_zLim hb hs).1)
    unfold quotUhp; rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
    have hmaj : IntegrableOn (fun y : ℝ => (3 * C_F) * (y + rho0 b s) ^ (-(4 : ℝ) / 3))
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by linarith)).const_mul _
    calc ‖∫ y : ℝ in Ioi (0 : ℝ), quotDerivUhp b F0 (s + (y : ℂ) * Complex.I)‖
        ≤ ∫ y : ℝ in Ioi (0 : ℝ), ‖quotDerivUhp b F0 (s + (y : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ in Ioi (0 : ℝ), (3 * C_F) * (y + rho0 b s) ^ (-(4 : ℝ) / 3) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hmaj ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          have hy0 : 0 < y := hy
          have hsy : s + (y : ℂ) * Complex.I ∈ uhp := by simp; linarith [mem_uhp.mp hs]
          have hrho_y : rho0 b (s + (y : ℂ) * Complex.I) = y + rho0 b s := by unfold rho0; simp; ring
          simpa [hrho_y] using hqd _ hsy
      _ = (3 * C_F) * ((rho0 b s) ^ (1 - (4 : ℝ) / 3) / ((4 : ℝ) / 3 - 1)) := by
          rw [integral_const_mul, show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring,
            integral_Ioi_add_rpow_eq (by norm_num) hr_pos]
      _ = (9 * C_F) * (rho0 b s) ^ (-(1 : ℝ) / 3) := by
          rw [show (1 : ℝ) - (4 : ℝ) / 3 = -(1 : ℝ) / 3 by norm_num,
            show (4 : ℝ) / 3 - 1 = 1 / 3 by norm_num]; ring
  refine ⟨hinner, hqd, hq, fun s hs => ?_, fun s hs => ?_⟩
  · have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb.trans (rho0_bounds_norm_zLim hb hs).1)
    unfold scalarGreenUhp; rw [norm_mul]
    calc ‖phi0Uhp b s‖ * ‖quotUhp b F0 s‖
        ≤ ((4 / 3 : ℝ) * (rho0 b s)⁻¹) * ((9 * C_F) * (rho0 b s) ^ (-(1 : ℝ) / 3)) :=
          mul_le_mul (phi0Uhp_norm_bounds hb hs).2.1 (hq s hs) (norm_nonneg _) (by positivity)
      _ = (12 * C_F) * ((rho0 b s) ^ (-1 : ℝ) * (rho0 b s) ^ (-(1 : ℝ) / 3)) := by
          rw [Real.rpow_neg_one]; ring
      _ = (12 * C_F) * (rho0 b s) ^ (-(4 : ℝ) / 3) := by
          rw [← Real.rpow_add hr_pos]; congr 2; norm_num
  · have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb.trans (rho0_bounds_norm_zLim hb hs).1)
    unfold scalarGreenUhpDeriv; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    have h1 : ‖phi0UhpDeriv b s‖ * ‖quotUhp b F0 s‖ ≤ (24 * C_F) * (rho0 b s) ^ (-(7 : ℝ) / 3) := by
      calc ‖phi0UhpDeriv b s‖ * ‖quotUhp b F0 s‖
          ≤ ((8 / 3 : ℝ) * (rho0 b s) ^ (-(2 : ℝ))) * ((9 * C_F) * (rho0 b s) ^ (-(1 : ℝ) / 3)) :=
            mul_le_mul (phi0Uhp_norm_bounds hb hs).2.2.2 (hq s hs) (norm_nonneg _) (by positivity)
        _ = (24 * C_F) * ((rho0 b s) ^ (-(2 : ℝ)) * (rho0 b s) ^ (-(1 : ℝ) / 3)) := by ring
        _ = (24 * C_F) * (rho0 b s) ^ (-(7 : ℝ) / 3) := by rw [← Real.rpow_add hr_pos]; congr 2; norm_num
    have h2 : ‖(phi0Uhp b s)⁻¹‖ * ‖innerGreenUhp b F0 s‖ ≤
        ((3 / 2 : ℝ) * C_F) * (rho0 b s) ^ (-(7 : ℝ) / 3) := by
      calc ‖(phi0Uhp b s)⁻¹‖ * ‖innerGreenUhp b F0 s‖
          ≤ ((3 / 2 : ℝ) * rho0 b s) * (C_F * (rho0 b s) ^ (-(10 : ℝ) / 3)) :=
            mul_le_mul (phi0Uhp_norm_bounds hb hs).2.2.1 (hinner s hs) (norm_nonneg _) (by positivity)
        _ = ((3 / 2 : ℝ) * C_F) * ((rho0 b s) ^ (1 : ℝ) * (rho0 b s) ^ (-(10 : ℝ) / 3)) := by
            rw [Real.rpow_one]; ring
        _ = ((3 / 2 : ℝ) * C_F) * (rho0 b s) ^ (-(7 : ℝ) / 3) := by rw [← Real.rpow_add hr_pos]; congr 2; norm_num
    nlinarith [Real.rpow_nonneg hr_pos.le (-(7 : ℝ) / 3)]

theorem scalarGreenUhp_ode {b C_F : ℝ} {F0 : ℂ → ℂ} {s : ℂ}
    (hb : 1 ≤ b) (hCF : 0 ≤ C_F)
    (hdiff : DifferentiableOn ℂ F0 openUhp0)
    (hbound : ∀ w ∈ uhp, ‖F0 w‖ ≤ C_F * (rho0 b w) ^ (-(10 : ℝ) / 3))
    (hs : s ∈ openUhp0) :
    HasDerivAt (scalarGreenUhp b F0) (scalarGreenUhpDeriv b F0 s) s ∧
    HasDerivAt (scalarGreenUhpDeriv b F0)
      (-(2 / (zLim b s) ^ 2) * scalarGreenUhp b F0 s - F0 s) s := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  obtain ⟨hinner_b, hqd_b, -, -, -⟩ := scalarGreenUhp_bounds hb hCF hbound
  have hphi_ne : ∀ w ∈ openUhp0, phi0Uhp b w ≠ 0 := fun w hw =>
    div_ne_zero two_ne_zero (mul_ne_zero (by norm_num)
      (Complex.slitPlane_ne_zero (zLim_mem_slitPlane hb_pos (openUhp0_subset_uhp hw))))
  have hd_inner : ∀ w ∈ openUhp0,
      HasDerivAt (innerGreenUhp b F0) (-phi0Uhp b w * F0 w) w := by
    intro w hw
    have hp_diff : DifferentiableOn ℂ (phi0Uhp b) openUhp0 := fun u hu =>
      (hasDerivAt_phi0Uhp hb_pos (openUhp0_subset_uhp hu)).1.differentiableAt.differentiableWithinAt
    have hg_b : ∀ u ∈ openUhp0,
        ‖phi0Uhp b u * F0 u‖ ≤ ((4 / 3 : ℝ) * C_F) * (rho0 b u) ^ (-((13 : ℝ) / 3)) := by
      intro u hu
      have hu_uhp := openUhp0_subset_uhp hu
      have hr_pos : 0 < rho0 b u := lt_of_lt_of_le zero_lt_one (hb.trans (rho0_bounds_norm_zLim hb hu_uhp).1)
      rw [norm_mul]
      calc ‖phi0Uhp b u‖ * ‖F0 u‖
          ≤ ((4 / 3 : ℝ) * (rho0 b u)⁻¹) * (C_F * (rho0 b u) ^ (-(10 : ℝ) / 3)) :=
            mul_le_mul (phi0Uhp_norm_bounds hb hu_uhp).2.1 (hbound u hu_uhp) (norm_nonneg _) (by positivity)
        _ = ((4 / 3 : ℝ) * C_F) * ((rho0 b u) ^ (-1 : ℝ) * (rho0 b u) ^ (-(10 : ℝ) / 3)) := by
            rw [Real.rpow_neg_one]; ring
        _ = ((4 / 3 : ℝ) * C_F) * (rho0 b u) ^ (-((13 : ℝ) / 3)) := by
            rw [← Real.rpow_add hr_pos]; congr 2; norm_num
    have h1 := hasDerivAt_verticalRay_uhp (h := fun u => phi0Uhp b u * F0 u)
      hb (by positivity) (by norm_num) (fun u hu => (hp_diff u hu).mul (hdiff u hu)) hg_b hw
    exact h1.congr_deriv (by ring)
  have hqd_diff : DifferentiableOn ℂ (quotDerivUhp b F0) openUhp0 := by
    intro w hw
    have hp := ((hasDerivAt_phi0Uhp hb_pos (openUhp0_subset_uhp hw)).1.inv (hphi_ne w hw)).pow 2
    exact (hp.mul (hd_inner w hw)).differentiableAt.differentiableWithinAt
  have hd_quot : HasDerivAt (quotUhp b F0) (quotDerivUhp b F0 s) s := by
    have h1 := hasDerivAt_verticalRay_uhp hb (by positivity : 0 ≤ 3 * C_F)
      (by norm_num : (1 : ℝ) < 4 / 3) hqd_diff
      (fun w hw => by rw [show -((4 : ℝ) / 3) = -(4 : ℝ) / 3 by ring]; exact hqd_b w (openUhp0_subset_uhp hw)) hs
    exact (h1.neg).congr_deriv (neg_neg _)
  obtain ⟨hd_phi, hd_phi'⟩ := hasDerivAt_phi0Uhp hb_pos (openUhp0_subset_uhp hs)
  have hp_ne := hphi_ne s hs
  constructor
  · refine (hd_phi.mul hd_quot).congr_deriv ?_
    unfold scalarGreenUhpDeriv quotDerivUhp; field_simp [hp_ne]
  · have h1 := hd_phi'.mul hd_quot
    have h2 : HasDerivAt (fun w => (phi0Uhp b w)⁻¹ * innerGreenUhp b F0 w)
        (-phi0UhpDeriv b s / (phi0Uhp b s) ^ 2 * innerGreenUhp b F0 s +
          (phi0Uhp b s)⁻¹ * (-phi0Uhp b s * F0 s)) s :=
      (hd_phi.inv hp_ne).mul (hd_inner s hs)
    refine (h1.add h2).congr_deriv ?_
    unfold scalarGreenUhp quotDerivUhp; field_simp [hp_ne]; ring

private lemma const_on_openUhp0_of_hasDerivAt_zero {g : ℂ → ℂ}
    (hd : ∀ s ∈ openUhp0, HasDerivAt g 0 s) {u v : ℂ} (hu : u ∈ openUhp0) (hv : v ∈ openUhp0) :
    g v = g u := by
  let γ : ℝ → ℂ := fun t => u + (t : ℂ) * (v - u)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ openUhp0 := by
    intro t ⟨ht0, ht1⟩; rw [mem_openUhp0] at hu hv ⊢
    have : (γ t).im = (1 - t) * u.im + t * v.im := by simp [γ]; ring
    rw [this]; nlinarith [lt_min hu hv, min_le_left u.im v.im, min_le_right u.im v.im]
  have hγ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => g (γ x)) 0 t := by
    intro t ht
    have hm : HasDerivAt (fun x : ℝ => (x : ℂ) * (v - u)) (v - u) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (v - u)
    have hc : HasDerivAt (fun x : ℝ => g (γ x)) ((v - u) • (0 : ℂ)) t :=
      (hd (γ t) (hγ_mem t ht)).scomp t (hm.const_add u)
    exact hc.congr_deriv (by simp)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => g (γ x)) (fun t ht => (hγ_d t ht).hasDerivWithinAt)
    (fun _ _ => by simp : ∀ t ∈ Icc (0 : ℝ) 1, ‖(0 : ℂ)‖ ≤ (0 : ℝ)) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simp only [γ, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero, add_sub_cancel] at hmvt
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hmvt (norm_nonneg _)))

private lemma eq_zero_of_const_imag_ray_rpow {b C_0 q : ℝ} {f : ℂ → ℂ} {s : ℂ}
    (hq : 0 < q) (hconst : ∀ y : ℝ, 1 ≤ y → f ((y : ℂ) * Complex.I) = f s)
    (hub_y : ∀ y : ℝ, 1 ≤ y → ‖f ((y : ℂ) * Complex.I)‖ ≤ C_0 * (y + b) ^ (-q)) : f s = 0 := by
  have ht0 : Tendsto (fun y : ℝ => f ((y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hub : Tendsto (fun y : ℝ => C_0 * (y + b) ^ (-q)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hq).comp
        (tendsto_atTop_add_const_right atTop b tendsto_id)).const_mul C_0
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.mono (Ici_mem_atTop (1 : ℝ)) hub_y) hub
  have hts : Tendsto (fun y : ℝ => f ((y : ℂ) * Complex.I)) atTop (𝓝 (f s)) :=
    tendsto_const_nhds.congr' (Filter.Eventually.mono (Ici_mem_atTop (1 : ℝ)) fun y hy => (hconst y hy).symm)
  exact tendsto_nhds_unique hts ht0

/-- Wronskian uniqueness of `(-∂_s² - 2 / (b - i s)²) w = 0` in `O_{4/3}` on `openUhp0`. -/
theorem uhp_homogeneous_ode_unique {b C_w : ℝ} {w w' : ℂ → ℂ}
    (hb : 1 ≤ b) (hCw : 0 ≤ C_w)
    (hd1 : ∀ s ∈ openUhp0, HasDerivAt w (w' s) s)
    (hd2 : ∀ s ∈ openUhp0, HasDerivAt w' (-(2 / (zLim b s) ^ 2) * w s) s)
    (hb0 : ∀ s ∈ openUhp0, ‖w s‖ ≤ C_w * (rho0 b s) ^ (-(4 : ℝ) / 3))
    (hb1 : ∀ s ∈ openUhp0, ‖w' s‖ ≤ C_w * (rho0 b s) ^ (-(7 : ℝ) / 3)) :
    ∀ s ∈ openUhp0, w s = 0 := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  let W : ℂ → ℂ := fun s => phi0Uhp b s * w' s - phi0UhpDeriv b s * w s
  have hW_d : ∀ s ∈ openUhp0, HasDerivAt W 0 s := fun s hs => by
    obtain ⟨hp1, hp2⟩ := hasDerivAt_phi0Uhp hb_pos (openUhp0_subset_uhp hs)
    exact ((hp1.mul (hd2 s hs)).sub (hp2.mul (hd1 s hs))).congr_deriv (by ring)
  have hW_zero : ∀ s ∈ openUhp0, W s = 0 := fun s hs => by
    refine eq_zero_of_const_imag_ray_rpow (b := b) (C_0 := 5 * C_w) (q := 10 / 3) (by norm_num)
      (fun y hy => const_on_openUhp0_of_hasDerivAt_zero hW_d hs (by simp; linarith)) fun y hy => ?_
    have hy_mem : (y : ℂ) * Complex.I ∈ openUhp0 := by simp; linarith
    have hpos_yb : 0 < y + b := by linarith
    have hrho_y : rho0 b ((y : ℂ) * Complex.I) = y + b := by unfold rho0; simp; ring
    have hp_b := phi0Uhp_norm_bounds hb (openUhp0_subset_uhp hy_mem); rw [hrho_y] at hp_b
    have hw0 := hb0 _ hy_mem; have hw1 := hb1 _ hy_mem; rw [hrho_y] at hw0 hw1
    dsimp [W]; refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
    have t1 : ‖phi0Uhp b ((y : ℂ) * Complex.I)‖ * ‖w' ((y : ℂ) * Complex.I)‖ ≤
        ((4 / 3 : ℝ) * C_w) * (y + b) ^ (-((10 : ℝ) / 3)) := by
      calc _ ≤ ((4 / 3 : ℝ) * (y + b)⁻¹) * (C_w * (y + b) ^ (-(7 : ℝ) / 3)) :=
            mul_le_mul hp_b.2.1 hw1 (norm_nonneg _) (by positivity)
        _ = ((4 / 3 : ℝ) * C_w) * ((y + b) ^ (-1 : ℝ) * (y + b) ^ (-(7 : ℝ) / 3)) := by rw [Real.rpow_neg_one]; ring
        _ = ((4 / 3 : ℝ) * C_w) * (y + b) ^ (-((10 : ℝ) / 3)) := by rw [← Real.rpow_add hpos_yb]; congr 2; norm_num
    have t2 : ‖phi0UhpDeriv b ((y : ℂ) * Complex.I)‖ * ‖w ((y : ℂ) * Complex.I)‖ ≤
        ((8 / 3 : ℝ) * C_w) * (y + b) ^ (-((10 : ℝ) / 3)) := by
      calc _ ≤ ((8 / 3 : ℝ) * (y + b) ^ (-(2 : ℝ))) * (C_w * (y + b) ^ (-(4 : ℝ) / 3)) :=
            mul_le_mul hp_b.2.2.2 hw0 (norm_nonneg _) (by positivity)
        _ = ((8 / 3 : ℝ) * C_w) * ((y + b) ^ (-(2 : ℝ)) * (y + b) ^ (-(4 : ℝ) / 3)) := by ring
        _ = ((8 / 3 : ℝ) * C_w) * (y + b) ^ (-((10 : ℝ) / 3)) := by rw [← Real.rpow_add hpos_yb]; congr 2; norm_num
    nlinarith [Real.rpow_nonneg hpos_yb.le (-((10 : ℝ) / 3))]
  let Q : ℂ → ℂ := fun s => w s / phi0Uhp b s
  have hphi_ne : ∀ s ∈ openUhp0, phi0Uhp b s ≠ 0 := fun s hs =>
    div_ne_zero two_ne_zero (mul_ne_zero (by norm_num)
      (Complex.slitPlane_ne_zero (zLim_mem_slitPlane hb_pos (openUhp0_subset_uhp hs))))
  have hQ_d : ∀ s ∈ openUhp0, HasDerivAt Q 0 s := fun s hs => by
    refine ((hd1 s hs).div (hasDerivAt_phi0Uhp hb_pos (openUhp0_subset_uhp hs)).1 (hphi_ne s hs)).congr_deriv ?_
    have hWs := hW_zero s hs; dsimp [W] at hWs
    rw [show w' s * phi0Uhp b s - w s * phi0UhpDeriv b s =
      phi0Uhp b s * w' s - phi0UhpDeriv b s * w s by ring, hWs, zero_div]
  intro s hs
  have hQs0 : Q s = 0 := by
    refine eq_zero_of_const_imag_ray_rpow (b := b) (C_0 := 2 * C_w) (q := 1 / 3) (by norm_num)
      (fun y hy => const_on_openUhp0_of_hasDerivAt_zero hQ_d hs (by simp; linarith)) fun y hy => ?_
    have hy_mem : (y : ℂ) * Complex.I ∈ openUhp0 := by simp; linarith
    have hpos_yb : 0 < y + b := by linarith
    have hrho_y : rho0 b ((y : ℂ) * Complex.I) = y + b := by unfold rho0; simp; ring
    have hp_b := phi0Uhp_norm_bounds hb (openUhp0_subset_uhp hy_mem); rw [hrho_y] at hp_b
    have hw0 := hb0 _ hy_mem; rw [hrho_y] at hw0
    dsimp [Q]; rw [div_eq_mul_inv, norm_mul]
    calc ‖w ((y : ℂ) * Complex.I)‖ * ‖(phi0Uhp b ((y : ℂ) * Complex.I))⁻¹‖
        ≤ (C_w * (y + b) ^ (-(4 : ℝ) / 3)) * ((3 / 2 : ℝ) * (y + b)) :=
          mul_le_mul hw0 hp_b.2.2.1 (norm_nonneg _) (by positivity)
      _ = ((3 / 2 : ℝ) * C_w) * ((y + b) ^ (1 : ℝ) * (y + b) ^ (-(4 : ℝ) / 3)) := by rw [Real.rpow_one]; ring
      _ = ((3 / 2 : ℝ) * C_w) * (y + b) ^ (-((1 : ℝ) / 3)) := by rw [← Real.rpow_add hpos_yb]; congr 2; norm_num
      _ ≤ (2 * C_w) * (y + b) ^ (-((1 : ℝ) / 3)) := by nlinarith [Real.rpow_nonneg hpos_yb.le (-((1 : ℝ) / 3))]
  exact (div_eq_zero_iff.mp hQs0).resolve_right (hphi_ne s hs)

end R01
end Splitting
end SmallParameterStandardMap
