module

public import SmallParameterStandardMap.Splitting.R01.Step7a2a_L2SchrodOp
public import Mathlib.Algebra.Order.Star.Int

@[expose] public section

/-!
# `R01` Stage 7a2b: `tanh(a |n|)` Ground-State Bound and `R01` Eq. `(12)` Coercivity

Proves the discrete ground-state inequality for `ζ_n = tanh(a |n|)`, finite-support summation
by parts, and `LYOp_coercive_and_invertible` (`R01` eq. `(12)`):
`⟪d, L_Y d⟫ ≥ (a^2 / 2) ‖d‖^2` on `L2Z0`, yielding bounded invertibility of `L_Y` (`≤ 2 / a^2`)
and any `(a^2 / 4)`-perturbed potential `q` (`≤ 4 / a^2`).
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric
open scoped Topology BigOperators RealInnerProductSpace

/-! ## 1. Elementary `tanh(a |n|)` discrete ground-state lower bound -/

private lemma tanh_add_eq (x y : ℝ) :
    Real.tanh (x + y) = (Real.tanh x + Real.tanh y) / (1 + Real.tanh x * Real.tanh y) := by
  have hcx := (Real.cosh_pos x).ne'; have hcy := (Real.cosh_pos y).ne'
  have hcxy := (Real.cosh_pos (x + y)).ne'
  have hden : 1 + Real.tanh x * Real.tanh y ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    have h : 1 + Real.sinh x / Real.cosh x * (Real.sinh y / Real.cosh y) =
        Real.cosh (x + y) / (Real.cosh x * Real.cosh y) := by
      rw [Real.cosh_add]; field_simp [hcx, hcy]
    rw [h]; exact div_ne_zero hcxy (mul_ne_zero hcx hcy)
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_add, Real.cosh_add]
  field_simp [hcx, hcy, hcxy, hden]

private lemma tanh_sub_eq (x y : ℝ) :
    Real.tanh (x - y) = (Real.tanh x - Real.tanh y) / (1 - Real.tanh x * Real.tanh y) := by
  rw [sub_eq_add_neg, tanh_add_eq, Real.tanh_neg]; ring

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / (Real.cosh x) ^ 2) x := by
  have h1 : HasDerivAt (fun t => Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / (Real.cosh x) ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall Real.tanh_eq_sinh_div_cosh)).congr_deriv ?_
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]

private lemma abs_tanh_le_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.tanh)
    (f' := fun t => 1 / (Real.cosh t) ^ 2) (s := Set.univ)
    (fun t _ => (hasDerivAt_tanh t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (Real.cosh t) ^ 2),
        div_le_one (by positivity)]
      nlinarith [Real.one_le_cosh t])
    convex_univ (mem_univ (0 : ℝ)) (mem_univ x)
  simpa [Real.tanh_zero, Real.norm_eq_abs] using h

private lemma tanh_ge_sub_cube {a : ℝ} (ha0 : 0 ≤ a) : a - a ^ 3 / 3 ≤ Real.tanh a := by
  let g : ℝ → ℝ := fun x => Real.tanh x - (x - x ^ 3 / 3)
  have hdg : ∀ x : ℝ, HasDerivAt g (1 / (Real.cosh x) ^ 2 - (1 - x ^ 2)) x := fun x => by
    have hpoly : HasDerivAt (fun t : ℝ => t - t ^ 3 / 3) (1 - x ^ 2) x := by
      have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).div_const (3 : ℝ) using 1; ring
      exact (hasDerivAt_id x).sub h3
    exact (hasDerivAt_tanh x).sub hpoly
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hdg x).continuousAt.continuousWithinAt)
      (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
      (fun x _ => by
        rw [(hdg x).deriv]
        have hsq : Real.tanh x ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs (Real.tanh x), ← sq_abs x]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le_abs x) 2
        have hid : 1 / (Real.cosh x) ^ 2 = 1 - Real.tanh x ^ 2 := by
          rw [Real.tanh_eq_sinh_div_cosh, div_pow]
          have hc := (Real.cosh_pos x).ne'
          have hch := Real.cosh_sq_sub_sinh_sq x
          field_simp [hc]; linarith
        linarith)
  have h0 := hmono (le_refl (0 : ℝ)) ha0 ha0
  dsimp [g] at h0; rw [Real.tanh_zero] at h0; linarith

lemma tanh_laplacian_lower {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (n : ℤ) (hn : n ≠ 0) :
    let ζ : ℤ → ℝ := fun m => Real.tanh (a * |(m : ℝ)|)
    0 < ζ n ∧ 2 * a ^ 2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 2 * a ^ 4 ≤ (-Δseq ζ n) / ζ n := by
  intro ζ
  have habs_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hζ_pos : 0 < ζ n := by
    dsimp [ζ]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos ha0 habs_pos)) (Real.cosh_pos _)
  refine ⟨hζ_pos, ?_⟩
  have heven : ∀ m : ℤ, ζ (-m) = ζ m := fun m => by dsimp [ζ]; simp
  have hlap_even : -Δseq ζ (-n) = -Δseq ζ n := by
    unfold Δseq; rw [show -n + 1 = -(n - 1) by ring, show -n - 1 = -(n + 1) by ring,
      heven (n - 1), heven n, heven (n + 1)]; ring
  suffices hpos_case : ∀ k : ℤ, 1 ≤ k →
      2 * a ^ 2 / (Real.cosh (a * (k : ℝ))) ^ 2 - 2 * a ^ 4 ≤ (-Δseq ζ k) / ζ k by
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have h := hpos_case (-n) (by omega)
      rw [hlap_even, heven, show a * ((-n : ℤ) : ℝ) = -(a * (n : ℝ)) by push_cast; ring, Real.cosh_neg] at h
      exact h
    · exact hpos_case n (by omega)
  intro k hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k)
  have hkp0 : (0 : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k + 1)
  have hkm0 : (0 : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k - 1)
  have hζk : ζ k = Real.tanh (a * (k : ℝ)) := by dsimp [ζ]; rw [abs_of_nonneg hk0]
  have hζkp : ζ (k + 1) = Real.tanh (a * (k : ℝ) + a) := by
    dsimp [ζ]; rw [abs_of_nonneg hkp0]; congr 1; push_cast; ring
  have hζkm : ζ (k - 1) = Real.tanh (a * (k : ℝ) - a) := by
    dsimp [ζ]; rw [abs_of_nonneg hkm0]; congr 1; push_cast; ring
  set T : ℝ := Real.tanh (a * (k : ℝ))
  set t : ℝ := Real.tanh a
  have hT_pos : 0 < T := by
    dsimp [T]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos ha0 (by exact_mod_cast (by omega : (0 : ℤ) < k)))) (Real.cosh_pos _)
  have ht_pos : 0 < t := by
    dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr ha0) (Real.cosh_pos _)
  have hT_lt1 : T < 1 := by
    dsimp [T]; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    have := Real.cosh_sq_sub_sinh_sq (a * (k : ℝ)); nlinarith [Real.cosh_pos (a * (k : ℝ))]
  have ht_lt1 : t < 1 := by
    dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    have := Real.cosh_sq_sub_sinh_sq a; nlinarith [Real.cosh_pos a]
  have hp_ne : 1 + T * t ≠ 0 := by nlinarith
  have hm_ne : 1 - T * t ≠ 0 := by nlinarith
  have hT2_lt1 : T ^ 2 < 1 := by nlinarith
  have ht2_lt1 : t ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < 1 - T ^ 2 * t ^ 2 := by nlinarith [sq_nonneg T, sq_nonneg t]
  have hden_le1 : 1 - T ^ 2 * t ^ 2 ≤ 1 := by nlinarith [sq_nonneg T, sq_nonneg t]
  have h1mT2 : 1 - T ^ 2 = 1 / (Real.cosh (a * (k : ℝ))) ^ 2 := by
    dsimp [T]; rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hc := (Real.cosh_pos (a * (k : ℝ))).ne'
    have hch := Real.cosh_sq_sub_sinh_sq (a * (k : ℝ))
    field_simp [hc]; linarith
  have hratio : (-Δseq ζ k) / ζ k = (2 * t ^ 2 / (Real.cosh (a * (k : ℝ))) ^ 2) / (1 - T ^ 2 * t ^ 2) := by
    unfold Δseq; rw [hζk, hζkp, hζkm, tanh_add_eq, tanh_sub_eq]
    change (-((T + t) / (1 + T * t) - 2 * T + (T - t) / (1 - T * t))) / T = _
    rw [show 2 * t ^ 2 / (Real.cosh (a * (k : ℝ))) ^ 2 = 2 * t ^ 2 * (1 - T ^ 2) by rw [h1mT2]; ring]
    field_simp [hT_pos.ne', hp_ne, hm_ne, hden_pos.ne']; ring
  rw [hratio]
  have hge1 : 2 * t ^ 2 / (Real.cosh (a * (k : ℝ))) ^ 2 ≤
      (2 * t ^ 2 / (Real.cosh (a * (k : ℝ))) ^ 2) / (1 - T ^ 2 * t ^ 2) :=
    (le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right (by positivity) hden_le1)
  have ht_ge : a - a ^ 3 / 3 ≤ t := tanh_ge_sub_cube ha0.le
  have ht_sq : a ^ 2 - a ^ 4 ≤ t ^ 2 := by
    have ha3 : 0 ≤ a - a ^ 3 / 3 := by nlinarith [sq_nonneg a]
    have hsq := pow_le_pow_left₀ ha3 ht_ge 2
    nlinarith [pow_nonneg ha0.le 6]
  have hch_ge1 : 1 / (Real.cosh (a * (k : ℝ))) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.one_le_cosh (a * (k : ℝ))]
  have hstep : 2 * a ^ 2 / (Real.cosh (a * (k : ℝ))) ^ 2 - 2 * a ^ 4 ≤ 2 * t ^ 2 / (Real.cosh (a * (k : ℝ))) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right (show 2 * (a ^ 2 - a ^ 4) ≤ 2 * t ^ 2 by linarith)
      (show 0 ≤ 1 / (Real.cosh (a * (k : ℝ))) ^ 2 by positivity)
    have ha4 : 2 * a ^ 4 * (1 / (Real.cosh (a * (k : ℝ))) ^ 2) ≤ 2 * a ^ 4 :=
      mul_le_of_le_one_right (by positivity) hch_ge1
    calc 2 * a ^ 2 / (Real.cosh (a * (k : ℝ))) ^ 2 - 2 * a ^ 4
        ≤ 2 * a ^ 2 * (1 / (Real.cosh (a * (k : ℝ))) ^ 2) - 2 * a ^ 4 * (1 / (Real.cosh (a * (k : ℝ))) ^ 2) := by
          rw [mul_one_div]; linarith
      _ = 2 * (a ^ 2 - a ^ 4) * (1 / (Real.cosh (a * (k : ℝ))) ^ 2) := by ring
      _ ≤ 2 * t ^ 2 * (1 / (Real.cosh (a * (k : ℝ))) ^ 2) := hmul
      _ = 2 * t ^ 2 / (Real.cosh (a * (k : ℝ))) ^ 2 := by ring
  exact hstep.trans hge1

/-! ## 2. Finite-support summation by parts helpers -/

private lemma fin_sbp_laplacian (u v : ℤ → ℝ) (N : ℕ) (hu : ∀ n : ℤ, (N : ℤ) < |n| → u n = 0) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, u n * (-Δseq v n) =
      ∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, (u (n + 1) - u n) * (v (n + 1) - v n) := by
  have h1 : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, u n * (v n - v (n + 1)) =
      ∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, u n * (v n - v (n + 1)) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun n hn hnot => ?_
    rw [Finset.mem_Icc] at hn hnot; push Not at hnot
    have hgt : (N : ℤ) < |n| := by rw [lt_abs]; omega
    rw [hu n hgt, zero_mul]
  have h2 : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, u n * (v n - v (n - 1)) =
      ∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, u (n + 1) * (v (n + 1) - v n) := by
    have h3 : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, u n * (v n - v (n - 1)) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + 1), u n * (v n - v (n - 1)) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun n hn hnot => ?_
      rw [Finset.mem_Icc] at hn hnot; push Not at hnot
      have hgt : (N : ℤ) < |n| := by rw [lt_abs]; omega
      rw [hu n hgt, zero_mul]
    rw [h3]
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
    · intro a _ b _ h; omega
    · intro m hm; refine ⟨m + 1, ?_, by ring⟩; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro n _; rw [sub_add_cancel]
  have hsplit : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, u n * (-Δseq v n) =
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, u n * (v n - v (n + 1))) +
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, u n * (v n - v (n - 1))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ => ?_; unfold Δseq; ring
  rw [hsplit, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => by ring

private lemma fin_sbp_ground_state (B z : ℤ → ℝ) (N : ℕ) (hz : ∀ n : ℤ, (N : ℤ) < |n| → z n = 0) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (B n * z n) * (-Δseq (fun m => B m * z m) n) =
      (∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, B n * B (n + 1) * (z (n + 1) - z n) ^ 2) +
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, B n * (-Δseq B n) * (z n) ^ 2 := by
  have h1 := fin_sbp_laplacian (fun m => B m * z m) (fun m => B m * z m) N
    (fun n hn => by rw [hz n hn, mul_zero])
  have h2 := fin_sbp_laplacian (fun m => B m * (z m) ^ 2) B N
    (fun n hn => by rw [hz n hn]; ring)
  rw [h1]
  have h2' : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, B n * (-Δseq B n) * (z n) ^ 2 =
      ∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, (B (n + 1) * (z (n + 1)) ^ 2 - B n * (z n) ^ 2) * (B (n + 1) - B n) := by
    rw [← h2]; refine Finset.sum_congr rfl fun n _ => by ring
  rw [h2', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => by ring

private lemma fin_grad_ge_tanh {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (z : ℤ → ℝ) (N : ℕ) (hz0 : z 0 = 0) (hz : ∀ n : ℤ, (N : ℤ) < |n| → z n = 0) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (2 * a ^ 2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 2 * a ^ 4) * (z n) ^ 2 ≤
      ∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, (z (n + 1) - z n) ^ 2 := by
  let ζ : ℤ → ℝ := fun m => Real.tanh (a * |(m : ℝ)|)
  let w : ℤ → ℝ := fun m => if m = 0 then 0 else z m / ζ m
  have hζ_nn : ∀ m : ℤ, 0 ≤ ζ m := fun m => by
    dsimp [ζ]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ha0.le (abs_nonneg _))) (Real.cosh_pos _).le
  have hzw : ∀ m : ℤ, ζ m * w m = z m := fun m => by
    dsimp [w]; by_cases hm : m = 0
    · subst hm; simp [hz0]
    · simp only [hm, ↓reduceIte]
      exact mul_div_cancel₀ (z m) (tanh_laplacian_lower ha0 ha1 m hm).1.ne'
  have hw_supp : ∀ n : ℤ, (N : ℤ) < |n| → w n = 0 := fun n hn => by
    dsimp [w]; by_cases h0 : n = 0 <;> simp [h0, hz n hn]
  have hgs := fin_sbp_ground_state ζ w N hw_supp
  have hlhs : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (ζ n * w n) * (-Δseq (fun m => ζ m * w m) n) =
      ∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, (z (n + 1) - z n) ^ 2 := by
    have hfun : (fun m => ζ m * w m) = z := funext hzw
    rw [hfun]; simp_rw [hzw]; rw [fin_sbp_laplacian z z N hz]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hlhs] at hgs
  have hgrad_nn : 0 ≤ ∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, ζ n * ζ (n + 1) * (w (n + 1) - w n) ^ 2 :=
    Finset.sum_nonneg fun n _ => mul_nonneg (mul_nonneg (hζ_nn n) (hζ_nn (n + 1))) (sq_nonneg _)
  have hpt : ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
      (2 * a ^ 2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 2 * a ^ 4) * (z n) ^ 2 ≤ ζ n * (-Δseq ζ n) * (w n) ^ 2 := fun n _ => by
    by_cases hn : n = 0
    · subst hn; simp [hz0, w]
    · have htl := tanh_laplacian_lower ha0 ha1 n hn
      have hterm : ζ n * (-Δseq ζ n) * (w n) ^ 2 = ((-Δseq ζ n) / ζ n) * (z n) ^ 2 := by
        dsimp [w]; simp only [hn, ↓reduceIte]; field_simp [htl.1.ne']
      rw [hterm]
      exact mul_le_mul_of_nonneg_right htl.2 (sq_nonneg _)
  calc _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ζ n * (-Δseq ζ n) * (w n) ^ 2 := Finset.sum_le_sum hpt
    _ ≤ _ := by linarith

private lemma fin_sbp_theta_bound (θ z : ℤ → ℝ) (N : ℕ) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hθ : ∀ n : ℤ, |θ n| ≤ C * a ^ ((5 : ℝ) / 3)) (hz : ∀ n : ℤ, (N : ℤ) < |n| → z n = 0) :
    |∑ n ∈ Finset.Icc (-(N : ℤ)) N, (θ (n - 1) - θ (n + 1)) * (z n) ^ 2| ≤
      C * a ^ ((2 : ℝ) / 3) * (∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, (z (n + 1) - z n) ^ 2) +
      4 * C * a ^ ((8 : ℝ) / 3) * (∑ n ∈ Finset.Icc (-(N : ℤ)) N, (z n) ^ 2) := by
  have h1 : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, θ (n - 1) * (z n) ^ 2 =
      ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), θ m * (z (m + 1)) ^ 2 := by
    have hext : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, θ (n - 1) * (z n) ^ 2 =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + 2), θ (n - 1) * (z n) ^ 2 := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun n hn hnot => ?_
      rw [Finset.mem_Icc] at hn hnot; push Not at hnot
      have hgt : (N : ℤ) < |n| := by rw [lt_abs]; omega
      rw [hz n hgt]; ring
    rw [hext]
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
    · intro a _ b _ h; omega
    · intro m hm; refine ⟨m + 1, ?_, by ring⟩; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro n _; rw [sub_add_cancel]
  have h2 : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, θ (n + 1) * (z n) ^ 2 =
      ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), θ m * (z (m - 1)) ^ 2 := by
    have hext : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, θ (n + 1) * (z n) ^ 2 =
        ∑ n ∈ Finset.Icc (-((N : ℤ) + 2)) N, θ (n + 1) * (z n) ^ 2 := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun n hn hnot => ?_
      rw [Finset.mem_Icc] at hn hnot; push Not at hnot
      have hgt : (N : ℤ) < |n| := by rw [lt_abs]; omega
      rw [hz n hgt]; ring
    rw [hext]
    refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
    · intro a _ b _ h; omega
    · intro m hm; refine ⟨m - 1, ?_, by ring⟩; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro n _; rw [add_sub_cancel_right]
  have hrew : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (θ (n - 1) - θ (n + 1)) * (z n) ^ 2 =
      ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1),
        (θ m * ((z (m + 1)) ^ 2 - (z m) ^ 2) + θ m * ((z m) ^ 2 - (z (m - 1)) ^ 2)) := by
    have hs : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (θ (n - 1) - θ (n + 1)) * (z n) ^ 2 =
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N, θ (n - 1) * (z n) ^ 2) -
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N, θ (n + 1) * (z n) ^ 2) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hs, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hpair : ∀ (m : ℤ) (u v : ℝ),
      |θ m * (u ^ 2 - v ^ 2)| ≤
        (C / 2) * a ^ ((2 : ℝ) / 3) * (u - v) ^ 2 + C * a ^ ((8 : ℝ) / 3) * (u ^ 2 + v ^ 2) := fun m u v => by
    have hsplit : θ m * (u ^ 2 - v ^ 2) = θ m * (u - v) * (u + v) := by ring
    rw [hsplit, abs_mul, abs_mul]
    have ha53 : a ^ ((5 : ℝ) / 3) = a ^ ((1 : ℝ) / 3) * a ^ ((4 : ℝ) / 3) := by rw [← Real.rpow_add ha]; norm_num
    have ha23 : (a ^ ((1 : ℝ) / 3)) ^ 2 = a ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
    have ha83 : (a ^ ((4 : ℝ) / 3)) ^ 2 = a ^ ((8 : ℝ) / 3) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
    have hamgm : (a ^ ((1 : ℝ) / 3) * |u - v|) * (a ^ ((4 : ℝ) / 3) * |u + v|) ≤
        (1 / 2) * (a ^ ((1 : ℝ) / 3) * |u - v|) ^ 2 + (1 / 2) * (a ^ ((4 : ℝ) / 3) * |u + v|) ^ 2 := by
      nlinarith [sq_nonneg (a ^ ((1 : ℝ) / 3) * |u - v| - a ^ ((4 : ℝ) / 3) * |u + v|)]
    have huv2 : |u + v| ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by rw [sq_abs]; nlinarith [sq_nonneg (u - v)]
    calc |θ m| * |u - v| * |u + v|
        ≤ (C * a ^ ((5 : ℝ) / 3)) * |u - v| * |u + v| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hθ m) (abs_nonneg _)) (abs_nonneg _)
      _ = C * ((a ^ ((1 : ℝ) / 3) * |u - v|) * (a ^ ((4 : ℝ) / 3) * |u + v|)) := by rw [ha53]; ring
      _ ≤ C * ((1 / 2) * (a ^ ((1 : ℝ) / 3) * |u - v|) ^ 2 + (1 / 2) * (a ^ ((4 : ℝ) / 3) * |u + v|) ^ 2) :=
          mul_le_mul_of_nonneg_left hamgm hC
      _ = (C / 2) * a ^ ((2 : ℝ) / 3) * (u - v) ^ 2 + (C / 2) * a ^ ((8 : ℝ) / 3) * |u + v| ^ 2 := by
          rw [mul_pow, mul_pow, ha23, ha83, sq_abs]; ring
      _ ≤ (C / 2) * a ^ ((2 : ℝ) / 3) * (u - v) ^ 2 + (C / 2) * a ^ ((8 : ℝ) / 3) * (2 * (u ^ 2 + v ^ 2)) := by
          linarith [mul_le_mul_of_nonneg_left huv2 (show 0 ≤ (C / 2) * a ^ ((8 : ℝ) / 3) by positivity)]
      _ = _ := by ring
  have hg1 : ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), (z (m + 1) - z m) ^ 2 =
      ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) N, (z (m + 1) - z m) ^ 2 := by
    symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun m hm hnot => ?_
    rw [Finset.mem_Icc] at hm hnot; push Not at hnot
    have h1' : z (m + 1) = 0 := hz (m + 1) (by rw [lt_abs]; omega)
    have h2' : z m = 0 := hz m (by rw [lt_abs]; omega)
    rw [h1', h2']; ring
  have hg2 : ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), (z m - z (m - 1)) ^ 2 =
      ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) N, (z (m + 1) - z m) ^ 2 := by
    have hsub : ∑ m ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + 1), (z m - z (m - 1)) ^ 2 =
        ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), (z m - z (m - 1)) ^ 2 := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun m hm hnot => ?_
      rw [Finset.mem_Icc] at hm hnot; push Not at hnot
      have h1' : z m = 0 := hz m (by rw [lt_abs]; omega)
      have h2' : z (m - 1) = 0 := hz (m - 1) (by rw [lt_abs]; omega)
      rw [h1', h2']; ring
    rw [← hsub]
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro a _ b _ h; omega
    · intro m hm; refine ⟨m + 1, ?_, by ring⟩; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro m _; rw [sub_add_cancel]
  have hz_sum_eq : ∀ k : ℤ, ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), (z (m + k)) ^ 2 ≤
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (z n) ^ 2 := fun k => by
    have hbij : ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), (z (m + k)) ^ 2 =
        ∑ n ∈ Finset.Icc (-((N : ℤ) + 1) + k) ((N : ℤ) + 1 + k), (z n) ^ 2 := by
      refine Finset.sum_bij (fun m _ => m + k) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro a _ b _ h; omega
      · intro n hn; refine ⟨n - k, ?_, by ring⟩; rw [Finset.mem_Icc] at hn ⊢; omega
      · intro _ _; rfl
    rw [hbij]
    calc ∑ n ∈ Finset.Icc (-((N : ℤ) + 1) + k) ((N : ℤ) + 1 + k), (z n) ^ 2
        = ∑ n ∈ Finset.Icc (-((N : ℤ) + 1) + k) ((N : ℤ) + 1 + k) ∩ Finset.Icc (-(N : ℤ)) N, (z n) ^ 2 := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun n hn hnot => ?_
          have hnotB : n ∉ Finset.Icc (-(N : ℤ)) N := fun hB => hnot (Finset.mem_inter.mpr ⟨hn, hB⟩)
          rw [Finset.mem_Icc] at hnotB; push Not at hnotB
          rw [hz n (by rw [lt_abs]; omega), zero_pow two_ne_zero]
      _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (z n) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _
  rw [hrew]
  calc |∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), _|
      ≤ ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1),
          (|θ m * ((z (m + 1)) ^ 2 - (z m) ^ 2)| + |θ m * ((z m) ^ 2 - (z (m - 1)) ^ 2)|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => abs_add_le _ _)
    _ ≤ ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1),
          (((C / 2) * a ^ ((2 : ℝ) / 3) * (z (m + 1) - z m) ^ 2 + (C / 2) * a ^ ((2 : ℝ) / 3) * (z m - z (m - 1)) ^ 2) +
          (C * a ^ ((8 : ℝ) / 3) * ((z (m + 1)) ^ 2 + (z m) ^ 2 + (z m) ^ 2 + (z (m - 1)) ^ 2))) :=
        Finset.sum_le_sum fun m _ => by
          have p1 := hpair m (z (m + 1)) (z m); have p2 := hpair m (z m) (z (m - 1)); linarith
    _ = (C / 2) * a ^ ((2 : ℝ) / 3) * ((∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), (z (m + 1) - z m) ^ 2) +
          (∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), (z m - z (m - 1)) ^ 2)) +
        C * a ^ ((8 : ℝ) / 3) * ((∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), (z (m + 1)) ^ 2) +
          2 * (∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), (z m) ^ 2) +
          (∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), (z (m - 1)) ^ 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ C * a ^ ((2 : ℝ) / 3) * (∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) N, (z (m + 1) - z m) ^ 2) +
        4 * C * a ^ ((8 : ℝ) / 3) * (∑ n ∈ Finset.Icc (-(N : ℤ)) N, (z n) ^ 2) := by
        rw [hg1, hg2]
        have s1 := hz_sum_eq 1
        have s0 : ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), (z m) ^ 2 ≤
            ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (z n) ^ 2 := by simpa using hz_sum_eq 0
        have sm : ∑ m ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), (z (m - 1)) ^ 2 ≤
            ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (z n) ^ 2 := by simpa [sub_eq_add_neg] using hz_sum_eq (-1)
        have hnn : 0 ≤ C * a ^ ((8 : ℝ) / 3) := by positivity
        nlinarith

/-! ## 3. `R01` eq. `(12)` coercivity and bounded invertibility of `L_Y` and perturbed `L'` -/

noncomputable def LYPct (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) : ℝ :=
  -(2 * a ^ ((2 : ℝ) / 3)) * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n)

lemma LYPct_bound {eps : ℝ} (heps : eps = 1 ∨ eps = -1) {a : ℝ} (ha : 0 < a) (n : ℤ) :
    |LYPct eps heps a n| ≤ 2 * a ^ ((2 : ℝ) / 3) := by
  unfold LYPct; rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

lemma schrodOp_LYPct_eq (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (u : ℤ → ℝ) (n : ℤ) :
    schrodOp (LYPct eps heps a) u n = LYOp eps heps a u n := by
  unfold schrodOp LYPct LYOp; ring

private lemma LYOp_BLYB_lower {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    {a C_B : ℝ} (ha0 : 0 < a) (ha_le1 : a ≤ 1) (_hCB1 : 1 ≤ C_B)
    (h128a : 128 * a ^ ((2 : ℝ) / 3) ≤ 1 / 16)
    (hB : ∀ n : ℤ,
      |Bseq eps heps a n - 1| ≤ 128 * a ^ ((2 : ℝ) / 3) ∧
      |thetaSeq eps heps a n| ≤ C_B * a ^ ((5 : ℝ) / 3) ∧
      |LYOp eps heps a (Bseq eps heps a) n -
        (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) +
          (thetaSeq eps heps a (n - 1) - thetaSeq eps heps a (n + 1)))| ≤
        C_B * a ^ ((7 : ℝ) / 3)) (n : ℤ) :
    -a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) + (thetaSeq eps heps a (n - 1) - thetaSeq eps heps a (n + 1)) -
      (128 + 258 * C_B) * a ^ ((7 : ℝ) / 3) ≤ Bseq eps heps a n * LYOp eps heps a (Bseq eps heps a) n := by
  let B := Bseq eps heps a
  let θ := thetaSeq eps heps a
  have ha83_73 : a ^ ((8 : ℝ) / 3) ≤ a ^ ((7 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge ha0 ha_le1 (by norm_num)
  obtain ⟨hB1, -, hLB⟩ := hB n
  have hθm := (hB (n - 1)).2.1
  have hθp := (hB (n + 1)).2.1
  set E := LYOp eps heps a B n - (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) + (θ (n - 1) - θ (n + 1)))
  have hsplit : B n * LYOp eps heps a B n - (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) + (θ (n - 1) - θ (n + 1))) =
      (B n - 1) * (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1)) +
      (B n - 1) * (θ (n - 1) - θ (n + 1)) + B n * E := by dsimp [E]; ring
  have hch_abs : |2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1| ≤ 1 := by
    have hpos : 0 < 1 / (Real.cosh (a * (n : ℝ))) ^ 2 := by positivity
    have hle1 : 1 / (Real.cosh (a * (n : ℝ))) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.one_le_cosh (a * (n : ℝ))]
    rw [show 2 / (Real.cosh (a * (n : ℝ))) ^ 2 = 2 * (1 / (Real.cosh (a * (n : ℝ))) ^ 2) by ring, abs_le]
    constructor <;> linarith
  have ht1 : |(B n - 1) * (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1))| ≤ 128 * a ^ ((7 : ℝ) / 3) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg a)]
    have ha8 : a ^ ((2 : ℝ) / 3) * a ^ 2 = a ^ ((8 : ℝ) / 3) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0]; norm_num
    calc _ ≤ (128 * a ^ ((2 : ℝ) / 3)) * (a ^ 2 * 1) :=
          mul_le_mul hB1 (mul_le_mul_of_nonneg_left hch_abs (sq_nonneg a)) (by positivity) (by positivity)
      _ = 128 * a ^ ((8 : ℝ) / 3) := by rw [← ha8]; ring
      _ ≤ 128 * a ^ ((7 : ℝ) / 3) := by linarith
  have ht2 : |(B n - 1) * (θ (n - 1) - θ (n + 1))| ≤ 256 * C_B * a ^ ((7 : ℝ) / 3) := by
    rw [abs_mul]
    have hθd : |θ (n - 1) - θ (n + 1)| ≤ 2 * C_B * a ^ ((5 : ℝ) / 3) := (abs_sub _ _).trans (by linarith)
    have ha7 : a ^ ((2 : ℝ) / 3) * a ^ ((5 : ℝ) / 3) = a ^ ((7 : ℝ) / 3) := by rw [← Real.rpow_add ha0]; norm_num
    calc _ ≤ (128 * a ^ ((2 : ℝ) / 3)) * (2 * C_B * a ^ ((5 : ℝ) / 3)) :=
          mul_le_mul hB1 hθd (abs_nonneg _) (by positivity)
      _ = 256 * C_B * a ^ ((7 : ℝ) / 3) := by rw [← ha7]; ring
  have ht3 : |B n * E| ≤ 2 * C_B * a ^ ((7 : ℝ) / 3) := by
    rw [abs_mul]
    have hB2 : |B n| ≤ 2 := by
      have hsub := abs_sub_abs_le_abs_sub (B n) 1; rw [abs_one] at hsub; linarith
    calc _ ≤ 2 * (C_B * a ^ ((7 : ℝ) / 3)) := mul_le_mul hB2 hLB (abs_nonneg _) (by positivity)
      _ = 2 * C_B * a ^ ((7 : ℝ) / 3) := by ring
  have habs_tot : |B n * LYOp eps heps a B n - (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) + (θ (n - 1) - θ (n + 1)))| ≤
      (128 + 258 * C_B) * a ^ ((7 : ℝ) / 3) := by
    rw [hsplit]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_; linarith
  linarith [neg_le_of_abs_le habs_tot]

private lemma LYOp_fin_coercive {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    {a C_B : ℝ} (ha0 : 0 < a) (ha_le1 : a ≤ 1) (hCB1 : 1 ≤ C_B)
    (hB : ∀ n : ℤ,
      |Bseq eps heps a n - 1| ≤ 128 * a ^ ((2 : ℝ) / 3) ∧
      |thetaSeq eps heps a n| ≤ C_B * a ^ ((5 : ℝ) / 3) ∧
      |LYOp eps heps a (Bseq eps heps a) n -
        (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) +
          (thetaSeq eps heps a (n - 1) - thetaSeq eps heps a (n + 1)))| ≤
        C_B * a ^ ((7 : ℝ) / 3))
    (hsmall_Kc : (642 + 264 * C_B) * a ^ ((1 : ℝ) / 3) ≤ 1 / 16)
    (d : ℤ → ℝ) (N : ℕ) (hd0 : d 0 = 0) (hsupp : ∀ n : ℤ, (N : ℤ) < |n| → d n = 0) :
    (a ^ 2 / 2) * (∑ n ∈ Finset.Icc (-(N : ℤ)) N, (d n) ^ 2) ≤
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, d n * LYOp eps heps a d n := by
  let K_c : ℝ := 642 + 264 * C_B
  have ha23_le : a ^ ((2 : ℝ) / 3) ≤ a ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge ha0 ha_le1 (by norm_num)
  have ha83_73 : a ^ ((8 : ℝ) / 3) ≤ a ^ ((7 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge ha0 ha_le1 (by norm_num)
  have ha4_73 : a ^ (4 : ℕ) ≤ a ^ ((7 : ℝ) / 3) := by
    rw [← Real.rpow_natCast a 4]; exact Real.rpow_le_rpow_of_exponent_ge ha0 ha_le1 (by norm_num)
  have ha73_eq : a ^ ((7 : ℝ) / 3) = a ^ ((1 : ℝ) / 3) * a ^ 2 := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0]; norm_num
  have h128a : 128 * a ^ ((2 : ℝ) / 3) ≤ 1 / 16 := by
    have : 128 * a ^ ((2 : ℝ) / 3) ≤ K_c * a ^ ((1 : ℝ) / 3) := by
      dsimp [K_c]; nlinarith [ha23_le, Real.rpow_nonneg ha0.le ((1 : ℝ) / 3)]
    linarith
  have h256C : (256 + C_B) * a ^ ((2 : ℝ) / 3) ≤ 1 / 16 := by
    have : (256 + C_B) * a ^ ((2 : ℝ) / 3) ≤ K_c * a ^ ((1 : ℝ) / 3) := by
      dsimp [K_c]; nlinarith [ha23_le, Real.rpow_nonneg ha0.le ((1 : ℝ) / 3)]
    linarith
  let B := Bseq eps heps a
  let θ := thetaSeq eps heps a
  have hB_bounds : ∀ n : ℤ, 1 - 128 * a ^ ((2 : ℝ) / 3) ≤ B n ∧ B n ≤ 1 + 128 * a ^ ((2 : ℝ) / 3) := fun n =>
    abs_sub_le_iff.mp (hB n).1 |> fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  have hB_pos : ∀ n : ℤ, 1 / 2 ≤ B n := fun n => by linarith [(hB_bounds n).1]
  let z : ℤ → ℝ := fun n => d n / B n
  have hz0 : z 0 = 0 := by dsimp [z]; rw [hd0, zero_div]
  have hz_supp : ∀ n : ℤ, (N : ℤ) < |n| → z n = 0 := fun n hn => by dsimp [z]; rw [hsupp n hn, zero_div]
  have hdz : ∀ n : ℤ, B n * z n = d n := fun n => mul_div_cancel₀ (d n) (by linarith [hB_pos n])
  have hquad_eq : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, d n * LYOp eps heps a d n =
      (∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, B n * B (n + 1) * (z (n + 1) - z n) ^ 2) +
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, B n * LYOp eps heps a B n * (z n) ^ 2 := by
    have hgs := fin_sbp_ground_state B z N hz_supp
    have hfun : (fun m => B m * z m) = d := funext hdz
    rw [hfun] at hgs; simp_rw [hdz] at hgs
    have hpot : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, d n * LYOp eps heps a d n =
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N, d n * (-Δseq d n)) +
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, B n * (LYPct eps heps a n * B n) * (z n) ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ => ?_
      unfold LYOp LYPct; rw [← hdz n]; ring
    rw [hpot, hgs, add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_; unfold LYOp LYPct; ring
  have hB_prod : ∀ n : ℤ, 1 - 256 * a ^ ((2 : ℝ) / 3) ≤ B n * B (n + 1) := fun n => by
    have b1 := (hB_bounds n).1; have b2 := (hB_bounds (n + 1)).1
    nlinarith [sq_nonneg (128 * a ^ ((2 : ℝ) / 3))]
  have hθ_ge := neg_le_of_abs_le (fin_sbp_theta_bound θ z N (by linarith) ha0 (fun n => (hB n).2.1) hz_supp)
  have h1 := mul_le_mul_of_nonneg_left (fin_grad_ge_tanh ha0 ha_le1 z N hz0 hz_supp) (by linarith : 0 ≤ 1 - (256 + C_B) * a ^ ((2 : ℝ) / 3))
  have hgrad_drop : (1 - 256 * a ^ ((2 : ℝ) / 3)) * (∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, (z (n + 1) - z n) ^ 2) ≤
      ∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, B n * B (n + 1) * (z (n + 1) - z n) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hB_prod n) (sq_nonneg _)
  have hpot_drop : ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) + (θ (n - 1) - θ (n + 1)) -
        (128 + 258 * C_B) * a ^ ((7 : ℝ) / 3)) * (z n) ^ 2 ≤
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, B n * LYOp eps heps a B n * (z n) ^ 2 :=
    Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (LYOp_BLYB_lower heps ha0 ha_le1 hCB1 h128a hB n) (sq_nonneg _)
  have hpt_z : ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
      (3 / 4 * a ^ 2) * (z n) ^ 2 ≤
        ((1 - (256 + C_B) * a ^ ((2 : ℝ) / 3)) * (2 * a ^ 2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 2 * a ^ 4) +
          (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) - (128 + 258 * C_B) * a ^ ((7 : ℝ) / 3)) -
          4 * C_B * a ^ ((8 : ℝ) / 3)) * (z n) ^ 2 := fun n _ => by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hch_le : 2 / (Real.cosh (a * (n : ℝ))) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.one_le_cosh (a * (n : ℝ))]
    have ha8 : a ^ ((2 : ℝ) / 3) * a ^ 2 = a ^ ((8 : ℝ) / 3) := by rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0]; norm_num
    have hmul1 : (256 + C_B) * a ^ ((2 : ℝ) / 3) * (2 * a ^ 2 / (Real.cosh (a * (n : ℝ))) ^ 2) ≤
        2 * (256 + C_B) * a ^ ((7 : ℝ) / 3) := by
      rw [show 2 * a ^ 2 / (Real.cosh (a * (n : ℝ))) ^ 2 = a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2) by ring]
      calc _ ≤ (256 + C_B) * a ^ ((2 : ℝ) / 3) * (a ^ 2 * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hch_le (sq_nonneg a)) (by positivity)
        _ = 2 * (256 + C_B) * a ^ ((8 : ℝ) / 3) := by rw [← ha8]; ring
        _ ≤ 2 * (256 + C_B) * a ^ ((7 : ℝ) / 3) := by nlinarith [ha83_73]
    have hmul2 : 0 ≤ (256 + C_B) * a ^ ((2 : ℝ) / 3) * (2 * a ^ 4) := by positivity
    have h4C : 4 * C_B * a ^ ((8 : ℝ) / 3) ≤ 4 * C_B * a ^ ((7 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left ha83_73 (by linarith)
    have hK_a : K_c * a ^ ((7 : ℝ) / 3) ≤ a ^ 2 / 4 := by rw [ha73_eq]; nlinarith [sq_nonneg a, hsmall_Kc]
    have hexp_id : (1 - (256 + C_B) * a ^ ((2 : ℝ) / 3)) * (2 * a ^ 2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 2 * a ^ 4) +
        (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) - (128 + 258 * C_B) * a ^ ((7 : ℝ) / 3)) -
        4 * C_B * a ^ ((8 : ℝ) / 3) =
        a ^ 2 - (256 + C_B) * a ^ ((2 : ℝ) / 3) * (2 * a ^ 2 / (Real.cosh (a * (n : ℝ))) ^ 2) +
        (256 + C_B) * a ^ ((2 : ℝ) / 3) * (2 * a ^ 4) - 2 * a ^ 4 -
        (128 + 258 * C_B) * a ^ ((7 : ℝ) / 3) - 4 * C_B * a ^ ((8 : ℝ) / 3) := by ring
    dsimp [K_c] at hK_a; rw [hexp_id]; linarith [hmul1, hmul2, ha4_73, h4C, hK_a]
  have hdz_sq : (a ^ 2 / 2) * (∑ n ∈ Finset.Icc (-(N : ℤ)) N, (d n) ^ 2) ≤
      (3 / 4 * a ^ 2) * (∑ n ∈ Finset.Icc (-(N : ℤ)) N, (z n) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun n _ => ?_
    rw [← hdz n, mul_pow]
    have hBsq : (B n) ^ 2 ≤ 3 / 2 := by have hb1 := (hB_bounds n).2; have hb0 := hB_pos n; nlinarith
    calc a ^ 2 / 2 * (B n ^ 2 * z n ^ 2) = B n ^ 2 * (a ^ 2 / 2 * z n ^ 2) := by ring
      _ ≤ (3 / 2) * (a ^ 2 / 2 * z n ^ 2) := mul_le_mul_of_nonneg_right hBsq (by positivity)
      _ = 3 / 4 * a ^ 2 * z n ^ 2 := by ring
  have hcombine : (3 / 4 * a ^ 2) * (∑ n ∈ Finset.Icc (-(N : ℤ)) N, (z n) ^ 2) ≤
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, d n * LYOp eps heps a d n := by
    have hsum_pt := Finset.sum_le_sum hpt_z; rw [← Finset.mul_sum] at hsum_pt
    have hlin_sum : ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        ((1 - (256 + C_B) * a ^ ((2 : ℝ) / 3)) * (2 * a ^ 2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 2 * a ^ 4) +
          (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) - (128 + 258 * C_B) * a ^ ((7 : ℝ) / 3)) -
          4 * C_B * a ^ ((8 : ℝ) / 3)) * (z n) ^ 2 =
        (1 - (256 + C_B) * a ^ ((2 : ℝ) / 3)) * (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          (2 * a ^ 2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 2 * a ^ 4) * (z n) ^ 2) +
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N, (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) -
          (128 + 258 * C_B) * a ^ ((7 : ℝ) / 3)) * (z n) ^ 2) -
        4 * C_B * a ^ ((8 : ℝ) / 3) * (∑ n ∈ Finset.Icc (-(N : ℤ)) N, (z n) ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hpot_split : ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) + (θ (n - 1) - θ (n + 1)) -
          (128 + 258 * C_B) * a ^ ((7 : ℝ) / 3)) * (z n) ^ 2 =
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N, (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) -
          (128 + 258 * C_B) * a ^ ((7 : ℝ) / 3)) * (z n) ^ 2) +
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N, (θ (n - 1) - θ (n + 1)) * (z n) ^ 2) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hlin_sum] at hsum_pt; rw [hpot_split] at hpot_drop
    set S_g := ∑ n ∈ Finset.Icc (-((N : ℤ) + 1)) N, (z (n + 1) - z n) ^ 2
    set S_z := ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (z n) ^ 2
    set S_th := ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (θ (n - 1) - θ (n + 1)) * (z n) ^ 2
    have hθ_ge' : -(C_B * a ^ ((2 : ℝ) / 3)) * S_g - 4 * C_B * a ^ ((8 : ℝ) / 3) * S_z ≤ S_th := by
      linarith only [hθ_ge]
    have hsplit_g : (1 - (256 + C_B) * a ^ ((2 : ℝ) / 3)) * S_g =
        (1 - 256 * a ^ ((2 : ℝ) / 3)) * S_g + (-(C_B * a ^ ((2 : ℝ) / 3)) * S_g) := by ring
    linarith only [hsum_pt, hpot_drop, hgrad_drop, hθ_ge', h1, hquad_eq, hsplit_g]
  exact hdz_sq.trans hcombine

theorem LYOp_coercive_and_invertible {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ a_c : ℝ, 0 < a_c ∧ a_c ≤ 1 ∧ ∀ {a : ℝ} (ha : 0 < a), a ≤ a_c →
      let M := 2 * a ^ ((2 : ℝ) / 3)
      have hM : 0 ≤ M := by positivity
      have hLY : ∀ n, |LYPct eps heps a n| ≤ M := LYPct_bound heps ha
      (∀ d : L2Z0, (a ^ 2 / 2) * ‖d‖ ^ 2 ≤ ⟪d, schrodDirichlet (LYPct eps heps a) hM hLY d⟫) ∧
      (∀ f : L2Z0, ∃! u : L2Z0, schrodDirichlet (LYPct eps heps a) hM hLY u = f ∧ ‖u‖ ≤ (2 / a ^ 2) * ‖f‖) ∧
      (∀ (q : ℤ → ℝ) (Mq : ℝ) (hMq : 0 ≤ Mq) (hq : ∀ n, |q n| ≤ Mq),
        (∀ n, |q n - LYPct eps heps a n| ≤ a ^ 2 / 4) →
        ∀ f : L2Z0, ∃! u : L2Z0, schrodDirichlet q hMq hq u = f ∧ ‖u‖ ≤ (4 / a ^ 2) * ‖f‖) := by
  obtain ⟨a_B, C_B, haB_pos, hCB1, hB_all⟩ := LYOp_Bseq_approx heps
  let K_c : ℝ := 642 + 264 * C_B
  have hKc_pos : 0 < K_c := by dsimp [K_c]; linarith
  let a_c : ℝ := min (min a_B 1) ((1 / (16 * K_c)) ^ (3 : ℕ))
  have hac_pos : 0 < a_c := lt_min (lt_min haB_pos zero_lt_one) (by positivity)
  have hac_le1 : a_c ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨a_c, hac_pos, hac_le1, fun {a} ha0 ha_le => ?_⟩
  have ha_leB : a ≤ a_B := ha_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha_le1 : a ≤ 1 := ha_le.trans hac_le1
  have ha13_le : a ^ ((1 : ℝ) / 3) ≤ 1 / (16 * K_c) := by
    have h1 : a ≤ (1 / (16 * K_c)) ^ (3 : ℕ) := ha_le.trans (min_le_right _ _)
    have h2 := Real.rpow_le_rpow ha0.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)] at h2
    simpa using h2
  have hsmall_Kc : K_c * a ^ ((1 : ℝ) / 3) ≤ 1 / 16 := by
    have h1 := mul_le_mul_of_nonneg_left ha13_le hKc_pos.le
    calc K_c * a ^ ((1 : ℝ) / 3) ≤ K_c * (1 / (16 * K_c)) := h1
      _ = 1 / 16 := by field_simp [hKc_pos.ne']
  let M : ℝ := 2 * a ^ ((2 : ℝ) / 3)
  have hM : 0 ≤ M := by positivity
  have hLY : ∀ n, |LYPct eps heps a n| ≤ M := LYPct_bound heps ha0
  let T := schrodDirichlet (LYPct eps heps a) hM hLY
  have hcoer_LY : ∀ d : L2Z0, (a ^ 2 / 2) * ‖d‖ ^ 2 ≤ ⟪d, T d⟫ := fun d => by
    let dN : ℕ → L2Z0 := fun N => ⟨truncL2Z N d.1, by
      change (if |(0 : ℤ)| ≤ (N : ℤ) then d.1 0 else 0) = 0
      have hd0 : d.1 0 = 0 := d.2; simp [hd0]⟩
    have hdN_lim : Tendsto dN atTop (𝓝 d) := tendsto_subtype_rng.mpr (tendsto_truncL2Z d.1)
    refine le_of_tendsto_of_tendsto ((hdN_lim.norm.pow 2).const_mul (a ^ 2 / 2))
      (hdN_lim.inner (T.continuous.continuousAt.tendsto.comp hdN_lim)) (Eventually.of_forall fun N => ?_)
    have hsupp : ∀ n : ℤ, (N : ℤ) < |n| → (dN N).1 n = 0 := fun n hn => by
      change (if |n| ≤ (N : ℤ) then d.1 n else 0) = 0
      have hnot : ¬ (|n| ≤ (N : ℤ)) := not_le.mpr hn; simp [hnot]
    have hnorm_fin : ‖dN N‖ ^ 2 = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ((dN N).1 n) ^ 2 := by
      change ‖(dN N).1‖ ^ 2 = _; rw [norm_sq_L2Z]
      exact tsum_eq_sum fun n hn => by
        rw [Finset.mem_Icc] at hn; push Not at hn
        rw [hsupp n (by rw [lt_abs]; omega), zero_pow two_ne_zero]
    have hinner_fin : ⟪dN N, T (dN N)⟫ = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (dN N).1 n * LYOp eps heps a (dN N).1 n := by
      rw [schrodDirichlet_inner]; simp_rw [schrodOp_LYPct_eq]
      exact tsum_eq_sum fun n hn => by
        rw [Finset.mem_Icc] at hn; push Not at hn
        rw [hsupp n (by rw [lt_abs]; omega), zero_mul]
    dsimp only [Function.comp_apply]; rw [hnorm_fin, hinner_fin]
    exact LYOp_fin_coercive heps ha0 ha_le1 hCB1 (hB_all ha0 ha_leB) hsmall_Kc (dN N).1 N (dN N).2 hsupp
  have hinv_LY := (coercive_symm_exists_unique T (by positivity : 0 < a ^ 2 / 2)
    (schrodDirichlet_symm _ hM hLY) hcoer_LY).2
  refine ⟨hcoer_LY, fun f => ?_, fun q Mq hMq hq hdiff f => ?_⟩
  · simpa [one_div, inv_div] using hinv_LY f
  · let Tq := schrodDirichlet q hMq hq
    have hcoer_q : ∀ d : L2Z0, (a ^ 2 / 4) * ‖d‖ ^ 2 ≤ ⟪d, Tq d⟫ := fun d => by
      have hsub : ⟪d, Tq d⟫ - ⟪d, T d⟫ = ∑' n : ℤ, (q n - LYPct eps heps a n) * (d.1 n) ^ 2 := by
        rw [schrodDirichlet_inner, schrodDirichlet_inner]
        have hs1 : Summable (fun n : ℤ => d.1 n * schrodOp q d.1 n) := by
          refine (lp.summable_inner (𝕜 := ℝ) d.1 (Tq d).1).congr fun n => ?_
          dsimp only [Tq]; simp only [RCLike.inner_apply, conj_trivial, mul_comm, schrodDirichlet_apply]
          by_cases h0 : n = 0
          · subst h0; have hd0 : d.1 0 = 0 := d.2; simp [hd0]
          · simp [h0]
        have hs2 : Summable (fun n : ℤ => d.1 n * schrodOp (LYPct eps heps a) d.1 n) := by
          refine (lp.summable_inner (𝕜 := ℝ) d.1 (T d).1).congr fun n => ?_
          dsimp only [T]; simp only [RCLike.inner_apply, conj_trivial, mul_comm, schrodDirichlet_apply]
          by_cases h0 : n = 0
          · subst h0; have hd0 : d.1 0 = 0 := d.2; simp [hd0]
          · simp [h0]
        rw [← hs1.tsum_sub hs2]; refine tsum_congr fun n => ?_; unfold schrodOp; ring
      have hpert : |∑' n : ℤ, (q n - LYPct eps heps a n) * (d.1 n) ^ 2| ≤ (a ^ 2 / 4) * ‖d‖ ^ 2 := by
        change _ ≤ (a ^ 2 / 4) * ‖d.1‖ ^ 2; rw [norm_sq_L2Z]
        have hs_rhs : Summable (fun n : ℤ => (a ^ 2 / 4) * (d.1 n) ^ 2) := (summable_sq_L2Z d.1).mul_left (a ^ 2 / 4)
        have hpt : ∀ n : ℤ, ‖(q n - LYPct eps heps a n) * (d.1 n) ^ 2‖ ≤ (a ^ 2 / 4) * (d.1 n) ^ 2 := fun n => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (d.1 n))]
          exact mul_le_mul_of_nonneg_right (hdiff n) (sq_nonneg _)
        have hs_lhs := Summable.of_norm_bounded hs_rhs hpt
        calc |∑' n : ℤ, _| = ‖∑' n : ℤ, _‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' n : ℤ, ‖(q n - LYPct eps heps a n) * (d.1 n) ^ 2‖ := norm_tsum_le_tsum_norm hs_lhs.norm
          _ ≤ ∑' n : ℤ, (a ^ 2 / 4) * (d.1 n) ^ 2 := hs_lhs.norm.tsum_le_tsum hpt hs_rhs
          _ = (a ^ 2 / 4) * ∑' n : ℤ, (d.1 n) ^ 2 := tsum_mul_left
      linarith [neg_le_of_abs_le hpert, hcoer_LY d]
    have hinv_q := (coercive_symm_exists_unique Tq (by positivity : 0 < a ^ 2 / 4)
      (schrodDirichlet_symm q hMq hq) hcoer_q).2
    simpa [one_div, inv_div] using hinv_q f

end R01
end Splitting
end SmallParameterStandardMap
