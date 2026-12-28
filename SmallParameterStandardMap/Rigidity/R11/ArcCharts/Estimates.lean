/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.ArcCharts.Interface
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-! # Uniform Cauchy estimates after alignment of a single family -/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.ArcCharts

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Classical
open SmallParameterStandardMap.Rigidity.CanonicalCurve


variable {E : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ} {R L M : ℝ} {D r : ℝ}
  {F : Family E Θ R L M}

namespace Family

/-- Remainder after removing the value and the fixed reference velocity. -/
def error (F : Family E Θ R L M) (z : ℝ × ℝ) (t : ℂ) : ℂ × ℂ :=
  F.src z t - toC2 z - t • ((0, 1) : ℂ × ℂ)

lemma error_fst (z : ℝ × ℝ) (t : ℂ) :
    (F.error z t).1 = (F.src z t).1 - z.1 := by
  simp [error, toC2]

lemma error_snd (z : ℝ × ℝ) (t : ℂ) :
    (F.error z t).2 = (F.src z t).2 - z.2 - t := by
  simp [error, toC2]

lemma error_zero {z : ℝ × ℝ} (hz : z ∈ E) : F.error z 0 = 0 := by
  simp [error, F.src_zero z hz]

lemma error_hasDerivAt {z : ℝ × ℝ} (hz : z ∈ E) {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    HasDerivAt (F.error z) (deriv (F.src z) t - ((0, 1) : ℂ × ℂ)) t := by
  have h := (F.src_diff z hz).differentiableAt (isOpen_ball.mem_nhds ht)
  have hi := (hasDerivAt_id' t).smul_const ((0, 1) : ℂ × ℂ)
  rw [one_smul] at hi
  exact (h.hasDerivAt.sub_const (toC2 z)).sub hi

/-- Cauchy's estimate applied to a difference, retaining the full factor `‖z - w‖`. -/
lemma error_deriv_sub (F : Family E Θ R L M)
    {z w : ℝ × ℝ} (hz : z ∈ E) (hw : w ∈ E)
    {t : ℂ} (ht : ‖t‖ < R / 2) :
    ‖deriv (F.error z) t - deriv (F.error w) t‖ ≤ L / (R / 2) * ‖z - w‖ := by
  have hR : 0 < R / 2 := lt_of_le_of_lt (norm_nonneg _) ht
  have hsub : closedBall t (R / 2) ⊆ ball (0 : ℂ) R :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
  have hder := (F.src_diff z hz).sub (F.src_diff w hw)
  have hbd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    (hder.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
    (fun x hx => F.src_lip z hz w hw x (hsub (sphere_subset_closedBall hx)))
  have ht' := hsub (mem_closedBall_self hR.le)
  have hd₁ := (F.src_diff z hz).differentiableAt (isOpen_ball.mem_nhds ht')
  have hd₂ := (F.src_diff w hw).differentiableAt (isOpen_ball.mem_nhds ht')
  rw [((hd₁.hasDerivAt).sub hd₂.hasDerivAt).deriv] at hbd
  rw [(F.error_hasDerivAt hz ht').deriv, (F.error_hasDerivAt hw ht').deriv,
    sub_sub_sub_cancel_right, div_mul_eq_mul_div]
  exact hbd

end Family

/-- Quantitative estimates on a disk four times the chart radius.
The `deriv` estimate describes variation in the parameter. The `centers` estimate
controls variation in the center even if two centers are arbitrarily close. -/
structure Flat (F : Family E Θ R L M) (D r : ℝ) : Prop where
  pos : 0 < r
  small : r < 1 / 4
  sub : 4 * r < R
  coeff : D * r ≤ 1 / 8
  deriv_bound : ∀ z ∈ E, ‖z‖ ≤ r ^ 2 → ∀ t : ℂ, ‖t‖ ≤ 4 * r →
    ‖deriv (F.error z) t‖ ≤ D * r
  centers : ∀ z ∈ E, ‖z‖ ≤ r ^ 2 → ∀ w ∈ E, ‖w‖ ≤ r ^ 2 →
    ∀ t : ℂ, ‖t‖ ≤ 4 * r → ‖F.error z t - F.error w t‖ ≤ D * r * ‖z - w‖

/-- At a center with the reference velocity, the remainder has a vanishing
first derivative. Holomorphy gives the linear bound on that derivative. -/
private lemma error_base (hR : 0 < R)
    (h0 : (0 : ℝ × ℝ) ∈ E) (hv : F.vel 0 = (0, 1)) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ t : ℂ, ‖t‖ < δ → ‖deriv (F.error 0) t‖ ≤ K * ‖t‖ := by
  have hder : DifferentiableOn ℂ (F.error 0) (ball 0 R) :=
    fun t ht => (F.error_hasDerivAt h0 ht).differentiableAt.differentiableWithinAt
  have hd := (hder.deriv isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hR))
  obtain ⟨K, hK, hk⟩ := hd.isBigO_sub.exists_pos
  have hd0 : deriv (F.error 0) 0 = 0 := by
    rw [(F.error_hasDerivAt h0 (mem_ball_self hR)).deriv, F.src_deriv _ h0, hv]
    simp [toC2]
  obtain ⟨δ, hδ, hdδ⟩ := Metric.mem_nhds_iff.mp hk.bound
  refine ⟨K, δ, hK, hδ, fun t ht => ?_⟩
  simpa only [mem_ofPred_eq, hd0, sub_zero] using hdδ (show t ∈ ball (0 : ℂ) δ by
    rwa [mem_ball, dist_zero_right])

/-- Mean value bound on the variation of the remainder with the center. -/
private lemma error_center_estimate (F : Family E Θ R L M)
    (hsmall : 4 * r < R / 2) {z w : ℝ × ℝ} (hz : z ∈ E) (hw : w ∈ E)
    {t : ℂ} (ht : ‖t‖ ≤ 4 * r) :
    ‖F.error z t - F.error w t‖ ≤ L / (R / 2) * ‖z - w‖ * ‖t‖ := by
  have ht₀ : 0 ≤ 4 * r := (norm_nonneg _).trans ht
  have hsub : closedBall (0 : ℂ) (4 * r) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hd (s : ℂ) (hs : s ∈ closedBall (0 : ℂ) (4 * r)) :
      HasDerivAt (F.error z - F.error w)
        (deriv (F.error z) s - deriv (F.error w) s) s :=
    (F.error_hasDerivAt hz (hsub hs)).differentiableAt.hasDerivAt.sub
      (F.error_hasDerivAt hw (hsub hs)).differentiableAt.hasDerivAt
  have hb (s : ℂ) (hs : s ∈ closedBall (0 : ℂ) (4 * r)) :
      ‖deriv (F.error z - F.error w) s‖ ≤ L / (R / 2) * ‖z - w‖ := by
    rw [(hd s hs).deriv]
    rw [mem_closedBall, dist_zero_right] at hs
    exact F.error_deriv_sub hz hw (hs.trans_lt hsmall)
  have hm := (convex_closedBall (0 : ℂ) (4 * r)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) hb (mem_closedBall_self ht₀)
    (show t ∈ closedBall (0 : ℂ) (4 * r) by rwa [mem_closedBall, dist_zero_right])
  simpa only [Pi.sub_apply, Family.error_zero hz, Family.error_zero hw, sub_zero] using hm

theorem eventually_flat (hR : 0 < R) (hL : 0 < L)
    (h0 : (0 : ℝ × ℝ) ∈ E) (hv : F.vel 0 = (0, 1)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, Flat F D r := by
  obtain ⟨K, δ, hK, hδ, hbase⟩ := error_base hR h0 hv
  let J := L / (R / 2)
  let D := 4 * (K + J)
  have hJ : 0 < J := by unfold J; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D, hD, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < R / 8 by positivity)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < δ / 4 by positivity)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < 1 / 8 / D by positivity))] with r hr hr₁ hrR hrδ hrD
  change 0 < r at hr
  change r < 1 / 4 at hr₁
  change r < R / 8 at hrR
  change r < δ / 4 at hrδ
  change r < 1 / 8 / D at hrD
  have hhalf : 4 * r < R / 2 := by linarith
  refine ⟨hr, hr₁, by linarith, by linarith [(lt_div_iff₀ hD).mp hrD], ?_, ?_⟩
  · intro z hz hzr t ht
    have hz' : ‖z‖ ≤ 4 * r := hzr.trans (by nlinarith)
    have hsub := F.error_deriv_sub hz h0 (ht.trans_lt hhalf)
    rw [sub_zero] at hsub
    calc
      ‖deriv (F.error z) t‖
          ≤ ‖deriv (F.error z) t - deriv (F.error 0) t‖ + ‖deriv (F.error 0) t‖ :=
            norm_le_norm_sub_add _ _
      _ ≤ J * ‖z‖ + K * ‖t‖ := add_le_add hsub (hbase t (by linarith))
      _ ≤ J * (4 * r) + K * (4 * r) := by gcongr
      _ = D * r := by unfold D; ring
  · intro z hz _ w hw _ t ht
    calc
      ‖F.error z t - F.error w t‖ ≤ J * ‖z - w‖ * ‖t‖ :=
        error_center_estimate F hhalf hz hw ht
      _ ≤ (K + J) * ‖z - w‖ * (4 * r) := by gcongr; linarith
      _ = D * r * ‖z - w‖ := by unfold D; ring

namespace Flat

lemma mem (h : Flat F D r) {t : ℂ} (ht : ‖t‖ ≤ 4 * r) : t ∈ ball (0 : ℂ) R := by
  rw [mem_ball, dist_zero_right]
  exact ht.trans_lt h.sub

lemma error_lip (h : Flat F D r) {z : ℝ × ℝ} (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    {t s : ℂ} (ht : ‖t‖ ≤ 4 * r) (hs : ‖s‖ ≤ 4 * r) :
    ‖F.error z t - F.error z s‖ ≤ D * r * ‖t - s‖ := by
  have hsub : closedBall (0 : ℂ) (4 * r) ⊆ ball 0 R := closedBall_subset_ball h.sub
  exact (convex_closedBall (0 : ℂ) (4 * r)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (F.error_hasDerivAt hz (hsub hx)).differentiableAt)
    (fun x hx => h.deriv_bound z hz hzr x (by rwa [mem_closedBall, dist_zero_right] at hx))
    (by rwa [mem_closedBall, dist_zero_right]) (by rwa [mem_closedBall, dist_zero_right])

lemma error_small (h : Flat F D r) {z : ℝ × ℝ} (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    {t : ℂ} (ht : ‖t‖ ≤ 4 * r) :
    ‖F.error z t‖ ≤ D * r * ‖t‖ := by
  have hzero : ‖(0 : ℂ)‖ ≤ 4 * r := by rw [norm_zero]; linarith [h.pos]
  simpa only [Family.error_zero hz, sub_zero] using h.error_lip hz hzr ht hzero

lemma error_variation (h : Flat F D r) {z w : ℝ × ℝ} (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    (hw : w ∈ E) (hwr : ‖w‖ ≤ r ^ 2) {t s : ℂ} (ht : ‖t‖ ≤ 4 * r) (hs : ‖s‖ ≤ 4 * r) :
    ‖F.error z t - F.error w s‖ ≤ 1 / 8 * (‖t - s‖ + ‖z - w‖) := by
  calc
    ‖F.error z t - F.error w s‖
        ≤ ‖F.error z t - F.error z s‖ + ‖F.error z s - F.error w s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ D * r * ‖t - s‖ + D * r * ‖z - w‖ :=
      add_le_add (h.error_lip hz hzr ht hs) (h.centers z hz hzr w hw hwr s hs)
    _ ≤ 1 / 8 * (‖t - s‖ + ‖z - w‖) := by rw [← mul_add]; gcongr; exact h.coeff

end Flat



/-- A contraction in the sup norm. This is used first for a complex scalar,
then for a real pair when finding the crossing point. -/
lemma fixed_ball {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (f : X → X) (hmap : ∀ x, ‖x‖ ≤ ρ → ‖f x‖ ≤ ρ)
    (hlip : ∀ x, ‖x‖ ≤ ρ → ∀ y, ‖y‖ ≤ ρ → ‖f x - f y‖ ≤ 1 / 4 * ‖x - y‖) :
    ∃ x : X, ‖x‖ ≤ ρ ∧ f x = x := by
  have hmf : MapsTo f (closedBall 0 ρ) (closedBall 0 ρ) := fun x hx =>
    mem_closedBall_zero_iff.mpr (hmap x (mem_closedBall_zero_iff.mp hx))
  have hc : ContractingWith (1 / 4) (hmf.restrict f _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f x) (f y) ≤ ((1 / 4 : ℝ≥0) : ℝ) * dist (x : X) (y : X)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact hlip _ (mem_closedBall_zero_iff.mp x.2) _ (mem_closedBall_zero_iff.mp y.2)
  obtain ⟨x, hx, hfix, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmf hc (mem_closedBall_self hρ) (edist_ne_top _ _)
  exact ⟨x, mem_closedBall_zero_iff.mp hx, hfix⟩

/-- Original parameter of the point with second coordinate `r * y`. -/
def Family.param (F : Family E Θ R L M) (r : ℝ) (z : ℝ × ℝ) (y : ℂ) : ℂ :=
  Classical.epsilon fun t : ℂ => ‖t‖ ≤ 4 * r ∧
    (r : ℂ) * y - z.2 - (F.error z t).2 = t

namespace Flat

variable {z w : ℝ × ℝ} {y x t s : ℂ}

lemma error_eighth (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    (ht : ‖t‖ ≤ 4 * r) (hs : ‖s‖ ≤ 4 * r) :
    ‖F.error z t - F.error z s‖ ≤ 1 / 8 * ‖t - s‖ :=
  (h.error_lip hz hzr ht hs).trans (mul_le_mul_of_nonneg_right h.coeff (norm_nonneg _))

lemma param_spec (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    (hy : y ∈ ball (0 : ℂ) 2) :
    ‖F.param r z y‖ ≤ 4 * r ∧
      (r : ℂ) * y - z.2 - (F.error z (F.param r z y)).2 = F.param r z y := by
  have hr := h.pos
  unfold Family.param
  refine Classical.epsilon_spec (p := fun t : ℂ => ‖t‖ ≤ 4 * r ∧
    (r : ℂ) * y - z.2 - (F.error z t).2 = t) ?_
  apply fixed_ball (by positivity) (fun t => (r : ℂ) * y - z.2 - (F.error z t).2)
  · intro t ht
    have h1 : ‖(r : ℂ) * y‖ ≤ 2 * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_comm]
      exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hy).le hr.le
    have h2 : ‖(z.2 : ℂ)‖ ≤ r := by
      rw [Complex.norm_real]
      exact (norm_snd_le z).trans (hzr.trans (by nlinarith [h.small]))
    have h3 : ‖(F.error z t).2‖ ≤ 1 / 8 * ‖t‖ :=
      (norm_snd_le _).trans ((h.error_small hz hzr ht).trans
        (mul_le_mul_of_nonneg_right h.coeff (norm_nonneg _)))
    exact (norm_sub_le _ _).trans (by linarith [norm_sub_le ((r : ℂ) * y) (z.2 : ℂ)])
  · intro t ht s hs
    rw [sub_sub_sub_cancel_left, norm_sub_rev (F.error z s).2 (F.error z t).2]
    have h1 : ‖(F.error z t).2 - (F.error z s).2‖ ≤ 1 / 8 * ‖t - s‖ :=
      (norm_snd_le (F.error z t - F.error z s)).trans (h.error_eighth hz hzr ht hs)
    linarith [norm_nonneg (t - s)]

lemma param_sub (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    (hy : y ∈ ball (0 : ℂ) 2) : F.param r z y ∈ ball 0 R :=
  h.mem (h.param_spec hz hzr hy).1

lemma src_param (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    (hy : y ∈ ball (0 : ℂ) 2) : (F.src z (F.param r z y)).2 = (r : ℂ) * y := by
  have he := (h.param_spec hz hzr hy).2
  rw [Family.error_snd] at he
  linear_combination -he

lemma param_dist (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    (hy : y ∈ ball (0 : ℂ) 2) (hx : x ∈ ball (0 : ℂ) 2) :
    r * ‖y - x‖ / 2 ≤ ‖F.param r z y - F.param r z x‖ ∧
    ‖F.param r z y - F.param r z x‖ ≤ 2 * r * ‖y - x‖ := by
  obtain ⟨ht, hte⟩ := h.param_spec hz hzr hy
  obtain ⟨hs, hse⟩ := h.param_spec hz hzr hx
  let t := F.param r z y
  let s := F.param r z x
  have hdiff : ‖(r : ℂ) * (y - x) - (t - s)‖ ≤ 1 / 8 * ‖t - s‖ := by
    have he : (r : ℂ) * (y - x) - (t - s) = (F.error z t).2 - (F.error z s).2 := by
      unfold t s
      linear_combination hte - hse
    rw [he]
    exact (norm_snd_le (F.error z t - F.error z s)).trans (h.error_eighth hz hzr ht hs)
  have hnorm : ‖(r : ℂ) * (y - x)‖ = r * ‖y - x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.pos]
  have habs := abs_norm_sub_norm_le ((r : ℂ) * (y - x)) (t - s)
  rw [hnorm] at habs
  obtain ⟨hlo, hhi⟩ := abs_le.mp (habs.trans hdiff)
  change r * ‖y - x‖ / 2 ≤ ‖t - s‖ ∧ ‖t - s‖ ≤ 2 * r * ‖y - x‖
  constructor <;> linarith [norm_nonneg (t - s)]

/-- In particular, the inverse of a real graph coordinate is real.
Compare the complex fixed point with its real projection. -/
lemma param_real (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    {u : ℝ} (hu : |u| < 2) : ((F.param r z u).re : ℂ) = F.param r z u := by
  have hu' : (u : ℂ) ∈ ball (0 : ℂ) 2 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨ht, hte⟩ := h.param_spec hz hzr hu'
  let t := F.param r z u
  change ‖t‖ ≤ 4 * r at ht
  have hs : ‖(t.re : ℂ)‖ ≤ 4 * r := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm t).trans ht
  have him : (F.error z (t.re : ℂ)).2.im = 0 := by
    have hreal := F.src_real z hz t.re ((Complex.abs_re_le_norm t).trans_lt (ht.trans_lt h.sub))
    rw [Family.error_snd, ← hreal]
    simp [toC2]
  have him' : -(F.error z t).2.im = t.im := by
    simpa only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, mul_zero, zero_mul,
      add_zero, sub_zero, zero_sub] using congrArg Complex.im hte
  have hdiff : ‖(F.error z t).2 - (F.error z (t.re : ℂ)).2‖ ≤ 1 / 8 * ‖t - (t.re : ℂ)‖ :=
    (norm_snd_le (F.error z t - F.error z (t.re : ℂ))).trans (h.error_eighth hz hzr ht hs)
  have hdist : ‖t - (t.re : ℂ)‖ = |t.im| := by
    have he : t - (t.re : ℂ) = (t.im : ℂ) * Complex.I := by
      linear_combination -(Complex.re_add_im t)
    rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hb := (Complex.abs_im_le_norm _).trans hdiff
  rw [Complex.sub_im, him, sub_zero, ← abs_neg, him', hdist] at hb
  exact (sub_eq_zero.mp (norm_eq_zero.mp (show ‖t - (t.re : ℂ)‖ = 0 by
    rw [hdist]; linarith [abs_nonneg t.im]))).symm

lemma param_diff (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2) :
    DifferentiableOn ℂ (F.param r z) (ball (0 : ℂ) 2) := by
  have hr := h.pos
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hl : LipschitzOnWith ⟨2 * r, by positivity⟩ (F.param r z) (ball 0 2) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy x hx
    rw [dist_eq_norm, dist_eq_norm]
    exact (h.param_dist hz hzr hy hx).2
  intro y hy
  have hcont := hl.continuousOn.continuousAt (isOpen_ball.mem_nhds hy)
  let t := F.param r z y
  have ht : t ∈ ball 0 R := h.param_sub hz hzr hy
  have hder : HasDerivAt (fun s => (F.src z s).2) (deriv (F.src z) t).2 t :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t
      ((F.src_diff z hz).differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  have hne : (deriv (F.src z) t).2 / (r : ℂ) ≠ 0 := by
    refine div_ne_zero (fun h0 => ?_) hr'
    have hb : ‖(deriv (F.error z) t).2‖ ≤ 1 / 8 :=
      (norm_snd_le _).trans ((h.deriv_bound z hz hzr t (h.param_spec hz hzr hy).1).trans h.coeff)
    rw [(F.error_hasDerivAt hz ht).deriv, Prod.snd_sub, h0] at hb
    norm_num at hb
  have he : ∀ᶠ x in 𝓝 y, (F.src z (F.param r z x)).2 / (r : ℂ) = x := by
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx
    rw [h.src_param hz hzr hx, mul_div_cancel_left₀ _ hr']
  exact ((hder.div_const (r : ℂ)).of_local_left_inverse hcont hne he).differentiableAt.differentiableWithinAt

lemma param_center (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    (hy : y ∈ ball (0 : ℂ) 2) (he : (r : ℂ) * y = z.2) :
    F.param r z y = 0 := by
  obtain ⟨ht, hte⟩ := h.param_spec hz hzr hy
  rw [he, sub_self, zero_sub] at hte
  have hb := congrArg norm hte
  rw [norm_neg] at hb
  have hle := (norm_snd_le _).trans ((h.error_small hz hzr ht).trans
    (mul_le_mul_of_nonneg_right h.coeff (norm_nonneg _)))
  rw [hb] at hle
  exact norm_eq_zero.mp (by linarith [norm_nonneg (F.param r z y)])

lemma param_errors (h : Flat F D r) (hz : z ∈ E) (hzr : ‖z‖ ≤ r ^ 2)
    (hw : w ∈ E) (hwr : ‖w‖ ≤ r ^ 2) (he : z.2 = w.2)
    (hy : y ∈ ball (0 : ℂ) 2) :
    ‖F.error z (F.param r z y) - F.error w (F.param r w y)‖ ≤ 1 / 2 * ‖z - w‖ := by
  obtain ⟨ht, hte⟩ := h.param_spec hz hzr hy
  obtain ⟨hs, hse⟩ := h.param_spec hw hwr hy
  let e := F.error z (F.param r z y) - F.error w (F.param r w y)
  have hpar : ‖F.param r z y - F.param r w y‖ ≤ ‖e‖ := by
    have hd : F.param r z y - F.param r w y = -e.2 := by
      rw [he] at hte
      unfold e
      rw [Prod.snd_sub]
      linear_combination hse - hte
    rw [hd, norm_neg]
    exact norm_snd_le _
  change ‖e‖ ≤ 1 / 2 * ‖z - w‖
  have hb : ‖e‖ ≤ 1 / 8 * (‖F.param r z y - F.param r w y‖ + ‖z - w‖) :=
    h.error_variation hz hzr hw hwr ht hs
  linarith [norm_nonneg e]

end Flat

end SmallParameterStandardMap.Rigidity.R11.ArcCharts
