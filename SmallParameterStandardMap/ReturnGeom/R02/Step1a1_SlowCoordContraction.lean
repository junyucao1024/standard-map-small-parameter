module

public import SmallParameterStandardMap.Defs
public import SmallParameterStandardMap.KAM.Strip
public import SmallParameterStandardMap.Splitting.R01.Step1_Period3Saddle
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# `R02` Stage 1a1: Slow-Coordinate Triple Contraction, Symmetries & Holomorphy (`R02` Sec 2)

Constructs the unique analytic mean-zero triple solution `ξVec K q` of
`ξ_r = -(K/3) [sin(q + r ω + ξ_r) - (1/3) ∑_l sin(q + l ω + ξ_l)]` on any horizontal strip
`|Im q| ≤ ρ` for `|K| ≤ kMaxSlow ρ`, defines `ξSlow`, `φSlow`, `NSlow`, `LSlow`, and proves
all exact algebraic identities, symmetries, and strip holomorphy.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric
open scoped Topology BigOperators
open SmallParameterStandardMap.KAM

/-! ## 1. Elementary complex trigonometric bounds and 3-fold identities -/

/-- Saddle scale `a(K) = (K³ / 8)^{1/2}` as a function of angular kick `K`. -/
noncomputable def aOfK (K : ℝ) : ℝ := (K ^ 3 / 8) ^ ((1 : ℝ) / 2)

lemma aOfK_K_eq_aScale (k : ℝ) : aOfK (K k) = aScale k := rfl

lemma aOfK_pos {K : ℝ} (hK : 0 < K) : 0 < aOfK K := by
  unfold aOfK; exact Real.rpow_pos_of_pos (by positivity) _

lemma aOfK_sq {K : ℝ} (hK : 0 ≤ K) : aOfK K ^ 2 = K ^ 3 / 8 := by
  unfold aOfK
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  norm_num

lemma norm_csin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_I, mul_one]
  have h1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have hsub : ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ ≤
      Real.exp z.im + Real.exp (-z.im) :=
    (norm_sub_le _ _).trans (by rw [h2, h1])
  have he1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have he2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  linarith

lemma norm_ccos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have hadd : ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ ≤
      Real.exp (-z.im) + Real.exp z.im :=
    (norm_add_le _ _).trans (by rw [h1, h2])
  have he1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have he2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  linarith

lemma norm_csin_sub_le {M : ℝ} {z w : ℂ} (hz : |z.im| ≤ M) (hw : |w.im| ≤ M) :
    ‖Complex.sin z - Complex.sin w‖ ≤ Real.exp M * ‖z - w‖ := by
  have hconv : Convex ℝ {u : ℂ | |u.im| ≤ M} := by
    intro a ha b hb s t hs ht hst
    change |a.im| ≤ M at ha; change |b.im| ≤ M at hb
    change |(s • a + t • b).im| ≤ M
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    calc |s * a.im + t * b.im| ≤ |s * a.im| + |t * b.im| := abs_add_le _ _
      _ = s * |a.im| + t * |b.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * M + t * M := by nlinarith
      _ = M := by rw [← add_mul, hst, one_mul]
  exact hconv.norm_image_sub_le_of_norm_deriv_le (f := Complex.sin) (C := Real.exp M)
    (fun u _ => Complex.differentiableAt_sin)
    (fun u (hu : |u.im| ≤ M) => by
      rw [Complex.deriv_sin]
      exact (norm_ccos_le_exp_abs_im u).trans (Real.exp_le_exp.mpr hu))
    hw hz

lemma norm_csin_taylor2_le {M : ℝ} {z h : ℂ} (hz : |z.im| ≤ M) (hh : ‖h‖ ≤ 1) :
    ‖Complex.sin (z + h) - (Complex.sin z + h * Complex.cos z - h ^ 2 / 2 * Complex.sin z)‖ ≤
      Real.exp (M + 1) * ‖h‖ ^ 3 := by
  let g : ℂ → ℂ := fun u => Complex.sin (z + u) - (Complex.sin z + u * Complex.cos z - u ^ 2 / 2 * Complex.sin z)
  let g1 : ℂ → ℂ := fun u => Complex.cos (z + u) - Complex.cos z + u * Complex.sin z
  have hg1_hd : ∀ u : ℂ, HasDerivAt g1 (-(Complex.sin (z + u) - Complex.sin z)) u := fun u => by
    have hc : HasDerivAt (fun t : ℂ => Complex.cos (z + t)) (-Complex.sin (z + u) * 1) u :=
      (Complex.hasDerivAt_cos (z + u)).comp u ((hasDerivAt_id u).const_add z)
    have hl : HasDerivAt (fun t : ℂ => t * Complex.sin z) (1 * Complex.sin z) u :=
      (hasDerivAt_id u).mul_const _
    convert ((hc.sub_const (Complex.cos z)).add hl) using 1; ring
  have hg_hd : ∀ u : ℂ, HasDerivAt g (g1 u) u := fun u => by
    have hs : HasDerivAt (fun t : ℂ => Complex.sin (z + t)) (Complex.cos (z + u) * 1) u :=
      (Complex.hasDerivAt_sin (z + u)).comp u ((hasDerivAt_id u).const_add z)
    have ha : HasDerivAt (fun t : ℂ => t * Complex.cos z) (1 * Complex.cos z) u :=
      (hasDerivAt_id u).mul_const _
    have hb : HasDerivAt (fun t : ℂ => t ^ 2 / 2 * Complex.sin z) ((2 * u ^ 1) / 2 * Complex.sin z) u :=
      ((hasDerivAt_pow 2 u).div_const 2).mul_const _
    convert hs.sub ((ha.const_add (Complex.sin z)).sub hb) using 1
    dsimp [g1]; ring
  have hg1_bd : ∀ u ∈ closedBall (0 : ℂ) ‖h‖, ‖g1 u‖ ≤ Real.exp (M + 1) * ‖h‖ ^ 2 := by
    intro u hu
    have hu_le : ‖u‖ ≤ ‖h‖ := by simpa [mem_closedBall] using hu
    have hm := (convex_closedBall (0 : ℂ) ‖h‖).norm_image_sub_le_of_norm_deriv_le
      (fun v _ => (hg1_hd v).differentiableAt)
      (fun v hv => by
        have hv_le : ‖v‖ ≤ ‖h‖ := by simpa [mem_closedBall] using hv
        rw [(hg1_hd v).deriv, norm_neg]
        have hzv : |(z + v).im| ≤ M + 1 := by
          calc |(z + v).im| = |z.im + v.im| := rfl
            _ ≤ |z.im| + |v.im| := abs_add_le _ _
            _ ≤ M + ‖v‖ := add_le_add hz (Complex.abs_im_le_norm v)
            _ ≤ M + 1 := by linarith
        calc ‖Complex.sin (z + v) - Complex.sin z‖
            ≤ Real.exp (M + 1) * ‖(z + v) - z‖ := norm_csin_sub_le hzv (by linarith)
          _ = Real.exp (M + 1) * ‖v‖ := by simp
          _ ≤ Real.exp (M + 1) * ‖h‖ := mul_le_mul_of_nonneg_left hv_le (Real.exp_pos _).le)
      (mem_closedBall_self (norm_nonneg h)) hu
    have hg1_0 : g1 0 = 0 := by simp [g1]
    rw [hg1_0, sub_zero, sub_zero] at hm
    calc ‖g1 u‖ ≤ Real.exp (M + 1) * ‖h‖ * ‖u‖ := hm
      _ ≤ Real.exp (M + 1) * ‖h‖ * ‖h‖ := mul_le_mul_of_nonneg_left hu_le (by positivity)
      _ = Real.exp (M + 1) * ‖h‖ ^ 2 := by ring
  have hm2 := (convex_closedBall (0 : ℂ) ‖h‖).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (hg_hd u).differentiableAt)
    (fun u hu => by rw [(hg_hd u).deriv]; exact hg1_bd u hu)
    (mem_closedBall_self (norm_nonneg h)) (show h ∈ closedBall (0 : ℂ) ‖h‖ by simp [mem_closedBall])
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hm2
  calc ‖g h‖ ≤ Real.exp (M + 1) * ‖h‖ ^ 2 * ‖h‖ := hm2
    _ = Real.exp (M + 1) * ‖h‖ ^ 3 := by ring

lemma csin_triple_sum (q : ℂ) :
    ∑ l : Fin 3, Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) = 0 := by
  rw [Fin.sum_univ_three]
  have h1 : ((1 : ℕ) : ℂ) * (ω : ℂ) = 2 * Real.pi / 3 := by unfold ω; push_cast; ring
  have h2 : ((2 : ℕ) : ℂ) * (ω : ℂ) = 4 * Real.pi / 3 := by unfold ω; push_cast; ring
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, zero_mul, add_zero]
  rw [h1, h2, Complex.sin_add, Complex.sin_add]
  have hc1 : Complex.cos (2 * Real.pi / 3 : ℂ) = -1 / 2 := by
    rw [show (2 * Real.pi / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Splitting.R01.cos_two_pi_div_three]; push_cast; ring
  have hs1 : Complex.sin (2 * Real.pi / 3 : ℂ) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Splitting.R01.sin_two_pi_div_three]; push_cast; rfl
  have hc2 : Complex.cos (4 * Real.pi / 3 : ℂ) = -1 / 2 := by
    rw [show (4 * Real.pi / 3 : ℂ) = 2 * Real.pi - (2 * Real.pi / 3 : ℂ) by ring,
      Complex.cos_two_pi_sub, hc1]
  have hs2 : Complex.sin (4 * Real.pi / 3 : ℂ) = -(Real.sqrt 3 / 2) := by
    rw [show (4 * Real.pi / 3 : ℂ) = 2 * Real.pi - (2 * Real.pi / 3 : ℂ) by ring,
      Complex.sin_two_pi_sub, hs1]
  rw [hc1, hs1, hc2, hs2]; ring

lemma csin_two_triple_sum (q : ℂ) :
    ∑ l : Fin 3, Complex.sin (2 * (q + (l.val : ℂ) * (ω : ℂ))) = 0 := by
  have h := csin_triple_sum (2 * q)
  rw [Fin.sum_univ_three] at h ⊢
  have h1 : 2 * (q + ((1 : ℕ) : ℂ) * (ω : ℂ)) = 2 * q + ((2 : ℕ) : ℂ) * (ω : ℂ) := by push_cast; ring
  have h2 : 2 * (q + ((2 : ℕ) : ℂ) * (ω : ℂ)) =
      (2 * q + ((1 : ℕ) : ℂ) * (ω : ℂ)) + 2 * (Real.pi : ℂ) := by unfold ω; push_cast; ring
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, zero_mul, add_zero] at h ⊢
  rw [h1, h2, Complex.sin_add_two_pi]; linear_combination h

lemma csin_cos_triple_sum (q : ℂ) :
    ∑ l : Fin 3, Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) *
      Complex.cos (q + (l.val : ℂ) * (ω : ℂ)) = 0 := by
  have h : ∀ z : ℂ, Complex.sin z * Complex.cos z = Complex.sin (2 * z) / 2 := fun z => by
    rw [Complex.sin_two_mul]; ring
  simp_rw [h, ← Finset.sum_div, csin_two_triple_sum, zero_div]

lemma cubic_trig_identity (z : ℂ) :
    (1 / 9 : ℂ) * Complex.sin z * Complex.cos z ^ 2 - (1 / 18 : ℂ) * Complex.sin z ^ 3 =
      -(1 / 72 : ℂ) * Complex.sin z + (1 / 24 : ℂ) * Complex.sin (3 * z) := by
  have hsc := Complex.sin_sq_add_cos_sq z
  have h3 : Complex.sin (3 * z) = 3 * Complex.sin z - 4 * Complex.sin z ^ 3 := by
    rw [show 3 * z = 2 * z + z by ring, Complex.sin_add, Complex.sin_two_mul, Complex.cos_two_mul]
    linear_combination 4 * Complex.sin z * hsc
  linear_combination (1 / 9 : ℂ) * Complex.sin z * hsc - (1 / 24 : ℂ) * h3

lemma csin_three_add_omega (q : ℂ) (l : Fin 3) :
    Complex.sin (3 * (q + (l.val : ℂ) * (ω : ℂ))) = Complex.sin (3 * q) := by
  have h : 3 * (q + (l.val : ℂ) * (ω : ℂ)) = 3 * q + (l.val : ℤ) * (2 * (Real.pi : ℂ)) := by
    unfold ω; push_cast; ring
  rw [h, Complex.sin_add_int_mul_two_pi]

lemma cubic_trig_triple_sum (q : ℂ) :
    ∑ l : Fin 3, ((1 / 9 : ℂ) * Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) *
      Complex.cos (q + (l.val : ℂ) * (ω : ℂ)) ^ 2 -
      (1 / 18 : ℂ) * Complex.sin (q + (l.val : ℂ) * (ω : ℂ)) ^ 3) =
      (1 / 8 : ℂ) * Complex.sin (3 * q) := by
  simp_rw [cubic_trig_identity, Finset.sum_add_distrib, ← Finset.mul_sum,
    csin_triple_sum, mul_zero, zero_add, csin_three_add_omega, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-! ## 2. Triple contraction, Picard iterates, and `ξVec`, `ξSlow`, `φSlow`, `NSlow`, `LSlow` -/

/-- The mean-zero triple fixed-point operator of `R02` Section 2. -/
noncomputable def tripleMap (K : ℝ) (q : ℂ) (v : Fin 3 → ℂ) (r : Fin 3) : ℂ :=
  -(K / 3 : ℂ) * (Complex.sin (q + (r.val : ℂ) * (ω : ℂ) + v r) -
    (1 / 3 : ℂ) * ∑ l : Fin 3, Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + v l))

/-- Explicit smallness threshold `K_max(ρ) = (3/8) exp(-(ρ + 1/2))` for the triple contraction. -/
noncomputable def kMaxSlow (ρ : ℝ) : ℝ := (3 / 8 : ℝ) * Real.exp (-(ρ + 1 / 2))

lemma kMaxSlow_pos (ρ : ℝ) : 0 < kMaxSlow ρ := by unfold kMaxSlow; positivity

lemma tripleMap_sum_zero (K : ℝ) (q : ℂ) (v : Fin 3 → ℂ) :
    ∑ r : Fin 3, tripleMap K q v r = 0 := by
  unfold tripleMap
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

lemma tripleMap_mapsTo {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ)
    {v : Fin 3 → ℂ} (hv : v ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2)) :
    tripleMap K q v ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2) := by
  rw [mem_closedBall, dist_zero_right] at hv ⊢
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro r
  have him : ∀ l : Fin 3, |(q + (l.val : ℂ) * (ω : ℂ) + v l).im| ≤ ρ + 1 / 2 := fun l => by
    have hvl : ‖v l‖ ≤ 1 / 2 := (norm_le_pi_norm v l).trans hv
    have him_eq : (q + (l.val : ℂ) * (ω : ℂ) + v l).im = q.im + (v l).im := by simp
    rw [him_eq]
    calc |q.im + (v l).im| ≤ |q.im| + |(v l).im| := abs_add_le _ _
      _ ≤ ρ + ‖v l‖ := add_le_add hq (Complex.abs_im_le_norm _)
      _ ≤ ρ + 1 / 2 := by linarith
  have hsin : ∀ l : Fin 3, ‖Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + v l)‖ ≤ Real.exp (ρ + 1 / 2) :=
    fun l => (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr (him l))
  have havg : ‖(1 / 3 : ℂ) * ∑ l : Fin 3, Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + v l)‖ ≤
      Real.exp (ρ + 1 / 2) := by
    rw [norm_mul, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]
    have hsum : ‖∑ l : Fin 3, Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + v l)‖ ≤
        3 * Real.exp (ρ + 1 / 2) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hsin l).trans_eq (by simp))
    linarith
  unfold tripleMap
  rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
  have hdiff : ‖Complex.sin (q + (r.val : ℂ) * (ω : ℂ) + v r) -
      (1 / 3 : ℂ) * ∑ l : Fin 3, Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + v l)‖ ≤
      2 * Real.exp (ρ + 1 / 2) := (norm_sub_le _ _).trans (by linarith [hsin r])
  have hprod : |K| * Real.exp (ρ + 1 / 2) ≤ 3 / 8 := by
    unfold kMaxSlow at hK
    have h1 := mul_le_mul_of_nonneg_right hK (Real.exp_pos (ρ + 1 / 2)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
  calc |K| / 3 * _ ≤ |K| / 3 * (2 * Real.exp (ρ + 1 / 2)) := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = (2 / 3) * (|K| * Real.exp (ρ + 1 / 2)) := by ring
    _ ≤ 1 / 2 := by linarith

lemma tripleMap_lipschitz {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ)
    {v w : Fin 3 → ℂ} (hv : v ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2))
    (hw : w ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2)) :
    ‖tripleMap K q v - tripleMap K q w‖ ≤ (1 / 4 : ℝ) * ‖v - w‖ := by
  rw [mem_closedBall, dist_zero_right] at hv hw
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  have him : ∀ u : Fin 3 → ℂ, ‖u‖ ≤ 1 / 2 → ∀ l : Fin 3,
      |(q + (l.val : ℂ) * (ω : ℂ) + u l).im| ≤ ρ + 1 / 2 := fun u hu l => by
    have hul : ‖u l‖ ≤ 1 / 2 := (norm_le_pi_norm u l).trans hu
    have him_eq : (q + (l.val : ℂ) * (ω : ℂ) + u l).im = q.im + (u l).im := by simp
    rw [him_eq]
    calc |q.im + (u l).im| ≤ |q.im| + |(u l).im| := abs_add_le _ _
      _ ≤ ρ + ‖u l‖ := add_le_add hq (Complex.abs_im_le_norm _)
      _ ≤ ρ + 1 / 2 := by linarith
  have hsd : ∀ l : Fin 3,
      ‖Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + v l) -
        Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + w l)‖ ≤ Real.exp (ρ + 1 / 2) * ‖v - w‖ := fun l => by
    calc _ ≤ Real.exp (ρ + 1 / 2) * ‖(q + (l.val : ℂ) * (ω : ℂ) + v l) -
              (q + (l.val : ℂ) * (ω : ℂ) + w l)‖ := norm_csin_sub_le (him v hv l) (him w hw l)
      _ = Real.exp (ρ + 1 / 2) * ‖v l - w l‖ := by congr 2; ring
      _ ≤ Real.exp (ρ + 1 / 2) * ‖v - w‖ :=
          mul_le_mul_of_nonneg_left (norm_le_pi_norm (v - w) l) (Real.exp_pos _).le
  have hrew : (tripleMap K q v - tripleMap K q w) r =
      -(K / 3 : ℂ) * ((Complex.sin (q + (r.val : ℂ) * (ω : ℂ) + v r) -
          Complex.sin (q + (r.val : ℂ) * (ω : ℂ) + w r)) -
        (1 / 3 : ℂ) * ∑ l : Fin 3, (Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + v l) -
          Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + w l))) := by
    simp only [Pi.sub_apply, tripleMap, Finset.sum_sub_distrib]; ring
  rw [hrew, norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
  have havg : ‖(1 / 3 : ℂ) * ∑ l : Fin 3, (Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + v l) -
      Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + w l))‖ ≤ Real.exp (ρ + 1 / 2) * ‖v - w‖ := by
    rw [norm_mul, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]
    have hsum : ‖∑ l : Fin 3, (Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + v l) -
        Complex.sin (q + (l.val : ℂ) * (ω : ℂ) + w l))‖ ≤ 3 * (Real.exp (ρ + 1 / 2) * ‖v - w‖) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hsd l).trans_eq (by simp))
    linarith
  have hbr := (norm_sub_le _ _).trans (add_le_add (hsd r) havg)
  have hprod : |K| * Real.exp (ρ + 1 / 2) ≤ 3 / 8 := by
    unfold kMaxSlow at hK
    have h1 := mul_le_mul_of_nonneg_right hK (Real.exp_pos (ρ + 1 / 2)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
  calc |K| / 3 * _ ≤ |K| / 3 * (Real.exp (ρ + 1 / 2) * ‖v - w‖ + Real.exp (ρ + 1 / 2) * ‖v - w‖) :=
        mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = (2 / 3) * (|K| * Real.exp (ρ + 1 / 2)) * ‖v - w‖ := by ring
    _ ≤ (1 / 4 : ℝ) * ‖v - w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- `n`-th Picard iterate of `tripleMap K q` starting from `0`. -/
noncomputable def ξPicard (K : ℝ) : ℕ → ℂ → (Fin 3 → ℂ)
  | 0, _ => 0
  | n + 1, q => tripleMap K q (ξPicard K n q)

lemma ξPicard_mem_ball {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) (n : ℕ) :
    ξPicard K n q ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2) := by
  induction n with
  | zero => exact mem_closedBall_self (by norm_num)
  | succ n ih => exact tripleMap_mapsTo hq hK ih

lemma ξPicard_step_bound {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) (n : ℕ) :
    ‖ξPicard K (n + 1) q - ξPicard K n q‖ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by
  induction n with
  | zero =>
    have h1 := ξPicard_mem_ball hq hK 1
    rw [mem_closedBall, dist_zero_right] at h1
    simpa [ξPicard] using h1
  | succ n ih =>
    calc ‖ξPicard K (n + 2) q - ξPicard K (n + 1) q‖
        = ‖tripleMap K q (ξPicard K (n + 1) q) - tripleMap K q (ξPicard K n q)‖ := rfl
      _ ≤ (1 / 4 : ℝ) * ‖ξPicard K (n + 1) q - ξPicard K n q‖ :=
          tripleMap_lipschitz hq hK (ξPicard_mem_ball hq hK (n + 1)) (ξPicard_mem_ball hq hK n)
      _ ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

lemma tripleMap_existsUnique {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    ∃! v : Fin 3 → ℂ, v ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2) ∧ tripleMap K q v = v := by
  have hcauchy : CauchySeq (fun n => ξPicard K n q) :=
    cauchySeq_of_le_geometric (1 / 4 : ℝ) (1 / 2 : ℝ) (by norm_num) fun n => by
      rw [dist_comm, dist_eq_norm]; exact ξPicard_step_bound hq hK n
  obtain ⟨v, hv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_mem : v ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2) :=
    isClosed_closedBall.mem_of_tendsto hv_lim (Eventually.of_forall (ξPicard_mem_ball hq hK))
  have hv_fix : tripleMap K q v = v := by
    have hlim1 : Tendsto (fun n => ξPicard K (n + 1) q) atTop (𝓝 v) :=
      hv_lim.comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun n => ξPicard K (n + 1) q) atTop (𝓝 (tripleMap K q v)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun n => tripleMap_lipschitz hq hK (ξPicard_mem_ball hq hK n) hv_mem) ?_
      have h0 := tendsto_iff_norm_sub_tendsto_zero.mp hv_lim
      simpa using h0.const_mul (1 / 4 : ℝ)
    exact tendsto_nhds_unique hlim2 hlim1
  refine ⟨v, ⟨hv_mem, hv_fix⟩, ?_⟩
  rintro w ⟨hw_mem, hw_fix⟩
  have hle : ‖w - v‖ ≤ (1 / 4 : ℝ) * ‖w - v‖ := by
    calc ‖w - v‖ = ‖tripleMap K q w - tripleMap K q v‖ := by rw [hw_fix, hv_fix]
      _ ≤ (1 / 4 : ℝ) * ‖w - v‖ := tripleMap_lipschitz hq hK hw_mem hv_mem
  have h0 : ‖w - v‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- The unique fixed point of `tripleMap K q` in `closedBall 0 (1/2)` (and `0` outside). -/
noncomputable def ξVec (K : ℝ) (q : ℂ) : Fin 3 → ℂ :=
  by classical exact
    if h : ∃! v : Fin 3 → ℂ, v ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2) ∧ tripleMap K q v = v
    then Classical.choose h.exists
    else 0

lemma ξVec_spec {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    ξVec K q ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2) ∧ tripleMap K q (ξVec K q) = ξVec K q := by
  classical
  have hu := tripleMap_existsUnique hq hK
  simpa only [ξVec, dite_eq_left hu] using Classical.choose_spec hu.exists

lemma ξVec_unique {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ)
    {v : Fin 3 → ℂ} (hv : v ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2)) (hfix : tripleMap K q v = v) :
    v = ξVec K q :=
  (tripleMap_existsUnique hq hK).unique ⟨hv, hfix⟩ (ξVec_spec hq hK)

lemma ξVec_dist_le_of_residual {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ)
    {w : Fin 3 → ℂ} (hw : w ∈ closedBall (0 : Fin 3 → ℂ) (1 / 2)) :
    ‖ξVec K q - w‖ ≤ (4 / 3 : ℝ) * ‖tripleMap K q w - w‖ := by
  obtain ⟨hv, hfix⟩ := ξVec_spec hq hK
  have hlip := tripleMap_lipschitz hq hK hv hw
  have htri : ‖ξVec K q - w‖ ≤ ‖tripleMap K q (ξVec K q) - tripleMap K q w‖ + ‖tripleMap K q w - w‖ := by
    calc ‖ξVec K q - w‖ = ‖(tripleMap K q (ξVec K q) - tripleMap K q w) + (tripleMap K q w - w)‖ := by
          rw [hfix]; abel_nf
      _ ≤ _ := norm_add_le _ _
  linarith

lemma ξPicard_tendsto {ρ K : ℝ} {q : ℂ} (hq : |q.im| ≤ ρ) (hK : |K| ≤ kMaxSlow ρ) :
    Tendsto (fun n => ξPicard K n q) atTop (𝓝 (ξVec K q)) := by
  obtain ⟨hv, hfix⟩ := ξVec_spec hq hK
  have hbd : ∀ n, ‖ξPicard K n q - ξVec K q‖ ≤ (1 / 4 : ℝ) ^ n * ‖(0 : Fin 3 → ℂ) - ξVec K q‖ := fun n => by
    induction n with
    | zero => simp [ξPicard]
    | succ n ih =>
      calc ‖ξPicard K (n + 1) q - ξVec K q‖
          = ‖tripleMap K q (ξPicard K n q) - tripleMap K q (ξVec K q)‖ := by rw [hfix]; rfl
        _ ≤ (1 / 4 : ℝ) * ‖ξPicard K n q - ξVec K q‖ :=
            tripleMap_lipschitz hq hK (ξPicard_mem_ball hq hK n) hv
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * ‖(0 : Fin 3 → ℂ) - ξVec K q‖) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 4 : ℝ) ^ (n + 1) * ‖(0 : Fin 3 → ℂ) - ξVec K q‖ := by rw [pow_succ]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_const _

/-- Slow coordinate angle shift `ξ(q) = (ξVec K q) 0`. -/
noncomputable def ξSlow (K : ℝ) (q : ℂ) : ℂ := ξVec K q 0

/-- Slow-to-radian angle map `φ(q) = q + ξ(q)`. -/
noncomputable def φSlow (K : ℝ) (q : ℂ) : ℂ := q + ξSlow K q

/-- Triple-averaged kick `N(q) = (K/3) ∑_{l=0}^2 sin(φ(q + l ω))`. -/
noncomputable def NSlow (K : ℝ) (q : ℂ) : ℂ :=
  (K / 3 : ℂ) * ∑ l : Fin 3, Complex.sin (φSlow K (q + (l.val : ℂ) * (ω : ℂ)))

/-- Slow momentum base profile `L(q) = φ(q) - φ(q - ω) - N(q) / 2`. -/
noncomputable def LSlow (K : ℝ) (q : ℂ) : ℂ :=
  φSlow K q - φSlow K (q - (ω : ℂ)) - NSlow K q / 2

/-! ## 3. Holomorphy on horizontal strips -/

lemma ξPicard_coord_differentiable (K : ℝ) (n : ℕ) :
    ∀ r : Fin 3, Differentiable ℂ (fun q => ξPicard K n q r) := by
  induction n with
  | zero => intro _; exact differentiable_const 0
  | succ n ih =>
    intro r q
    unfold ξPicard tripleMap
    have hcomp : ∀ l : Fin 3, DifferentiableAt ℂ
        (fun z => Complex.sin (z + (l.val : ℂ) * (ω : ℂ) + ξPicard K n z l)) q := fun l =>
      Complex.differentiableAt_sin.comp q
        ((differentiableAt_id.add (differentiableAt_const _)).add (ih l q))
    have hsum : DifferentiableAt ℂ
        (fun z => ∑ l : Fin 3, Complex.sin (z + (l.val : ℂ) * (ω : ℂ) + ξPicard K n z l)) q :=
      DifferentiableAt.fun_sum fun l _ => hcomp l
    exact ((hcomp r).sub (hsum.const_mul _)).const_mul _

theorem ξVec_coord_differentiableOn {ρ K : ℝ} (hK : |K| ≤ kMaxSlow ρ) (r : Fin 3) :
    DifferentiableOn ℂ (fun q => ξVec K q r) (strip ρ) := by
  intro q hq
  rw [mem_strip] at hq
  let δ : ℝ := (ρ - |q.im|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsub : strip (ρ - δ) ⊆ strip ρ := strip_mono (by linarith)
  have hq_in : q ∈ strip (ρ - δ) := by rw [mem_strip]; dsimp [δ]; linarith
  have hderiv_bd : ∀ n : ℕ, ∀ z ∈ strip (ρ - δ),
      ‖deriv (fun w => ξPicard K (n + 1) w r) z - deriv (fun w => ξPicard K n w r) z‖ ≤
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n / δ := by
    intro n z hz
    have hd_sub : deriv (fun w => ξPicard K (n + 1) w r - ξPicard K n w r) z =
        deriv (fun w => ξPicard K (n + 1) w r) z - deriv (fun w => ξPicard K n w r) z :=
      deriv_sub (ξPicard_coord_differentiable K (n + 1) r z) (ξPicard_coord_differentiable K n r z)
    rw [← hd_sub]
    exact norm_deriv_le_of_strip
      ((ξPicard_coord_differentiable K (n + 1) r).sub (ξPicard_coord_differentiable K n r)).differentiableOn
      (fun w hw => (norm_le_pi_norm (ξPicard K (n + 1) w - ξPicard K n w) r).trans
        (ξPicard_step_bound (le_of_lt hw) hK n))
      hδ hz
  have hsum : Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n / δ) := by
    have hg := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)
    simpa [div_eq_mul_inv, mul_assoc] using (hg.mul_left (1 / 2 : ℝ)).mul_right δ⁻¹
  have hder_unif := tendstoUniformlyOn_telescope
    (f := fun n z => deriv (fun w => ξPicard K n w r) z) hsum hderiv_bd
  have hpt : ∀ z ∈ strip (ρ - δ), Tendsto (fun n => ξPicard K n z r) atTop (𝓝 (ξVec K z r)) :=
    fun z hz => (continuous_apply r).continuousAt.tendsto.comp
      (ξPicard_tendsto (le_of_lt (hsub hz)) hK)
  have hdiff := (differentiableOn_of_tendstoUniformlyOn_deriv (isOpen_strip (ρ - δ))
    (fun n => (ξPicard_coord_differentiable K n r).differentiableOn) hpt hder_unif).1
  exact (hdiff.differentiableAt ((isOpen_strip (ρ - δ)).mem_nhds hq_in)).differentiableWithinAt

theorem ξSlow_differentiableOn {ρ K : ℝ} (hK : |K| ≤ kMaxSlow ρ) :
    DifferentiableOn ℂ (ξSlow K) (strip ρ) :=
  ξVec_coord_differentiableOn hK 0

theorem φSlow_differentiableOn {ρ K : ℝ} (hK : |K| ≤ kMaxSlow ρ) :
    DifferentiableOn ℂ (φSlow K) (strip ρ) :=
  differentiableOn_id.add (ξSlow_differentiableOn hK)

theorem NSlow_differentiableOn {ρ K : ℝ} (hK : |K| ≤ kMaxSlow ρ) :
    DifferentiableOn ℂ (NSlow K) (strip ρ) := by
  intro q hq
  have hterm : ∀ l : Fin 3, DifferentiableWithinAt ℂ
      (fun z => Complex.sin (φSlow K (z + (l.val : ℂ) * (ω : ℂ)))) (strip ρ) q := fun l => by
    have hcomp : DifferentiableOn ℂ (fun z => φSlow K (z + (l.val : ℂ) * (ω : ℂ))) (strip ρ) :=
      (φSlow_differentiableOn hK).comp (differentiableOn_id.add (differentiableOn_const _))
        (fun z hz => by simpa [mem_strip] using hz)
    exact Complex.differentiableAt_sin.comp_differentiableWithinAt q (hcomp q hq)
  exact (DifferentiableWithinAt.fun_sum fun l _ => hterm l).const_mul _

theorem LSlow_differentiableOn {ρ K : ℝ} (hK : |K| ≤ kMaxSlow ρ) :
    DifferentiableOn ℂ (LSlow K) (strip ρ) := by
  have hshift : DifferentiableOn ℂ (fun z => φSlow K (z - (ω : ℂ))) (strip ρ) :=
    (φSlow_differentiableOn hK).comp (differentiableOn_id.sub (differentiableOn_const _))
      (fun z hz => by simpa [mem_strip] using hz)
  exact ((φSlow_differentiableOn hK).sub hshift).sub ((NSlow_differentiableOn hK).div_const 2)

end SmallParameterStandardMap.ReturnGeom.R02
