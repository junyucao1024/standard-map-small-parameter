module

public import SmallParameterStandardMap.Defs
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# Record `R13` (`e15894a278915635`): Shared-Label Dyadic Rectangles, Log-Sum & Pinsker Inequalities

Core information-theoretic and dyadic-array inequalities from `R13`:
1. Finite relative entropy `finKL p q = ∑ a, p a * log (p a / q a)`, 2-term and `Finset` log-sum
   inequalities, and Gibbs' nonnegativity `0 ≤ finKL p q`.
2. Binary KL quadratic lower bound `2 * (P - Q)^2 ≤ P * log (P / Q) + (1 - P) * log ((1 - P) / (1 - Q))`
   (including the boundary `P = 1` case `2 * (1 - Q)^2 ≤ -log Q`) and **finite Pinsker's inequality**:
   `(∑ a, |p a - q a|) / 2 ≤ √(finKL p q / 2)`.
3. Row/column coordinate spread bound `|u_{ij} - U_j| ≤ 2 ζ`, `|v_{ij} - V_i| ≤ 2 ζ` inside rescaled
   dyadic cells (`n ≤ K`) under pairwise Lipschitz label fibers.
4. Residue-class telescoping bound `∑_{n + r ≤ K} (J_n - J_{n + r}) ≤ ∑_{n < min r K} J_n` for
   nonnegative coupling costs `J_n ≥ 0`.
-/

namespace SmallParameterStandardMap.TwoPeak

open Set Filter
open scoped BigOperators Topology

/-! ### 1. Finite KL divergence and the log-sum inequality -/

/-- Finite-alphabet relative entropy `D(p ‖ q) = ∑_a p(a) log(p(a) / q(a))` (natural logs, `0 log 0 = 0`). -/
noncomputable def finKL {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a : α, p a * Real.log (p a / q a)

/-- Two-term log-sum inequality: `(p₁ + p₂) log((p₁ + p₂) / (q₁ + q₂)) ≤ p₁ log(p₁ / q₁) + p₂ log(p₂ / q₂)`
for `p₁, p₂ ≥ 0` and `q₁, q₂ > 0`. -/
theorem log_sum_ineq_two {p₁ p₂ q₁ q₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    (p₁ + p₂) * Real.log ((p₁ + p₂) / (q₁ + q₂)) ≤
      p₁ * Real.log (p₁ / q₁) + p₂ * Real.log (p₂ / q₂) := by
  have hQ : 0 < q₁ + q₂ := add_pos hq₁ hq₂
  rcases eq_or_lt_of_le hp₁ with rfl | hp₁_pos
  · simp only [zero_add, zero_div, Real.log_zero, mul_zero]
    rcases eq_or_lt_of_le hp₂ with rfl | hp₂_pos
    · simp
    · refine mul_le_mul_of_nonneg_left ?_ hp₂_pos.le
      refine Real.log_le_log (div_pos hp₂_pos hQ) ?_
      exact div_le_div_of_nonneg_left hp₂_pos.le hq₂ (by linarith)
  · rcases eq_or_lt_of_le hp₂ with rfl | hp₂_pos
    · simp only [add_zero, zero_div, Real.log_zero, mul_zero]
      refine mul_le_mul_of_nonneg_left ?_ hp₁_pos.le
      refine Real.log_le_log (div_pos hp₁_pos hQ) ?_
      exact div_le_div_of_nonneg_left hp₁_pos.le hq₁ (by linarith)
    · have hP : 0 < p₁ + p₂ := add_pos hp₁_pos hp₂_pos
      -- Bound `p_i * log((q_i * P) / (p_i * Q)) ≤ q_i * P / Q - p_i` via `log x ≤ x - 1`
      have h1 : p₁ * Real.log ((q₁ * (p₁ + p₂)) / (p₁ * (q₁ + q₂))) ≤
          q₁ * (p₁ + p₂) / (q₁ + q₂) - p₁ := by
        have hpos1 : 0 < (q₁ * (p₁ + p₂)) / (p₁ * (q₁ + q₂)) := by positivity
        have hlog1 := Real.log_le_sub_one_of_pos hpos1
        have hmul1 := mul_le_mul_of_nonneg_left hlog1 hp₁_pos.le
        have hsimp : p₁ * ((q₁ * (p₁ + p₂)) / (p₁ * (q₁ + q₂)) - 1) =
            q₁ * (p₁ + p₂) / (q₁ + q₂) - p₁ := by
          field_simp [hp₁_pos.ne', hQ.ne']
        linarith
      have h2 : p₂ * Real.log ((q₂ * (p₁ + p₂)) / (p₂ * (q₁ + q₂))) ≤
          q₂ * (p₁ + p₂) / (q₁ + q₂) - p₂ := by
        have hpos2 : 0 < (q₂ * (p₁ + p₂)) / (p₂ * (q₁ + q₂)) := by positivity
        have hlog2 := Real.log_le_sub_one_of_pos hpos2
        have hmul2 := mul_le_mul_of_nonneg_left hlog2 hp₂_pos.le
        have hsimp : p₂ * ((q₂ * (p₁ + p₂)) / (p₂ * (q₁ + q₂)) - 1) =
            q₂ * (p₁ + p₂) / (q₁ + q₂) - p₂ := by
          field_simp [hp₂_pos.ne', hQ.ne']
        linarith
      have hlog_id1 : Real.log ((q₁ * (p₁ + p₂)) / (p₁ * (q₁ + q₂))) =
          Real.log ((p₁ + p₂) / (q₁ + q₂)) - Real.log (p₁ / q₁) := by
        have hrew : (q₁ * (p₁ + p₂)) / (p₁ * (q₁ + q₂)) =
            ((p₁ + p₂) / (q₁ + q₂)) / (p₁ / q₁) := by
          field_simp [hp₁_pos.ne', hq₁.ne', hQ.ne']
        rw [hrew, Real.log_div (div_pos hP hQ).ne' (div_pos hp₁_pos hq₁).ne']
      have hlog_id2 : Real.log ((q₂ * (p₁ + p₂)) / (p₂ * (q₁ + q₂))) =
          Real.log ((p₁ + p₂) / (q₁ + q₂)) - Real.log (p₂ / q₂) := by
        have hrew : (q₂ * (p₁ + p₂)) / (p₂ * (q₁ + q₂)) =
            ((p₁ + p₂) / (q₁ + q₂)) / (p₂ / q₂) := by
          field_simp [hp₂_pos.ne', hq₂.ne', hQ.ne']
        rw [hrew, Real.log_div (div_pos hP hQ).ne' (div_pos hp₂_pos hq₂).ne']
      rw [hlog_id1] at h1
      rw [hlog_id2] at h2
      have hsum_zero :
          (q₁ * (p₁ + p₂) / (q₁ + q₂) - p₁) + (q₂ * (p₁ + p₂) / (q₁ + q₂) - p₂) = 0 := by
        field_simp [hQ.ne']
        ring
      linarith

/-- General `Finset` log-sum inequality:
`(∑_{a ∈ S} p(a)) log((∑_{a ∈ S} p(a)) / (∑_{a ∈ S} q(a))) ≤ ∑_{a ∈ S} p(a) log(p(a) / q(a))`. -/
theorem finset_log_sum_ineq {α : Type*} (S : Finset α) (p q : α → ℝ)
    (hp : ∀ a ∈ S, 0 ≤ p a) (hq : ∀ a ∈ S, 0 < q a) :
    (∑ a ∈ S, p a) * Real.log ((∑ a ∈ S, p a) / (∑ a ∈ S, q a)) ≤
      ∑ a ∈ S, p a * Real.log (p a / q a) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x T hx ih =>
    by_cases hT : T.Nonempty
    · rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons]
      have hpx : 0 ≤ p x := hp x (Finset.mem_cons_self x T)
      have hqx : 0 < q x := hq x (Finset.mem_cons_self x T)
      have hpT : ∀ a ∈ T, 0 ≤ p a := fun a ha => hp a (Finset.mem_cons.mpr (Or.inr ha))
      have hqT : ∀ a ∈ T, 0 < q a := fun a ha => hq a (Finset.mem_cons.mpr (Or.inr ha))
      have hsum_pT : 0 ≤ ∑ a ∈ T, p a := Finset.sum_nonneg hpT
      have hsum_qT : 0 < ∑ a ∈ T, q a := Finset.sum_pos hqT hT
      exact (log_sum_ineq_two hpx hsum_pT hqx hsum_qT).trans
        (add_le_add_right (ih hpT hqT) _)
    · rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons]
      rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      simp

/-- Gibbs' inequality: `0 ≤ finKL p q` for finite probability distributions `p, q` with `q > 0`. -/
theorem finKL_nonneg {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 < q a)
    (hsum_p : ∑ a, p a = 1) (hsum_q : ∑ a, q a = 1) :
    0 ≤ finKL p q := by
  have h := finset_log_sum_ineq Finset.univ p q (fun a _ => hp a) (fun a _ => hq a)
  rw [hsum_p, hsum_q, div_one, Real.log_one, mul_zero] at h
  exact h

/-! ### 2. Binary KL quadratic lower bound and finite Pinsker's inequality -/

/-- Boundary binary Pinsker bound (`P = 1`): `2 * (1 - Q)^2 ≤ -log Q` for `0 < Q ≤ 1`. -/
private lemma two_mul_one_sub_sq_le_neg_log {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q ≤ 1) :
    2 * (1 - Q) ^ 2 ≤ -Real.log Q := by
  let h : ℝ → ℝ := fun x => -Real.log x - 2 * (1 - x) ^ 2
  have hderiv : ∀ x ∈ Icc Q 1, HasDerivAt h (-(2 * x - 1) ^ 2 / x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hQ0 hx.1
    have hd1 : HasDerivAt (fun y => -Real.log y) (-(x⁻¹)) x := (Real.hasDerivAt_log hx_pos.ne').neg
    have hd2 : HasDerivAt (fun y => 2 * (1 - y) ^ 2) (-4 * (1 - x)) x := by
      have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) using 1
        ring
      have hsq : HasDerivAt (fun y => (1 - y) ^ 2) (-2 * (1 - x)) x := by
        convert hsub.mul hsub using 1
        · ext y; simp [sq]
        · ring
      convert hsq.const_mul 2 using 1
      ring
    convert hd1.sub hd2 using 1
    field_simp [hx_pos.ne']
    ring
  have hanti : AntitoneOn h (Icc Q 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc Q 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_mem : x ∈ Icc Q 1 := interior_subset hx
      have hx_pos : 0 < x := lt_of_lt_of_le hQ0 hx_mem.1
      rw [(hderiv x hx_mem).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hx_pos.le
  have hle : h 1 ≤ h Q := hanti ⟨le_rfl, hQ1⟩ ⟨hQ1, le_rfl⟩ hQ1
  dsimp only [h] at hle
  rw [Real.log_one] at hle
  linarith

/-- Interior binary Pinsker bound:
`2 * (P - Q)^2 ≤ P * log(P / Q) + (1 - P) * log((1 - P) / (1 - Q))` for `0 < Q ≤ P < 1`. -/
private lemma binary_kl_ge_two_sq {P Q : ℝ} (hQ0 : 0 < Q) (hQP : Q ≤ P) (hP1 : P < 1) :
    2 * (P - Q) ^ 2 ≤
      P * Real.log (P / Q) + (1 - P) * Real.log ((1 - P) / (1 - Q)) := by
  have h1Q : 0 < 1 - Q := by linarith
  let g' : ℝ → ℝ := fun x =>
    Real.log (x / Q) - Real.log ((1 - x) / (1 - Q)) - 4 * (x - Q)
  let g : ℝ → ℝ := fun x =>
    x * Real.log (x / Q) + (1 - x) * Real.log ((1 - x) / (1 - Q)) - 2 * (x - Q) ^ 2
  -- First show `g'` has nonnegative derivative `(2x - 1)^2 / (x (1 - x))` on `[Q, P]`
  have hderiv_g' : ∀ x ∈ Icc Q P, HasDerivAt g' ((2 * x - 1) ^ 2 / (x * (1 - x))) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hQ0 hx.1
    have hx1 : 0 < 1 - x := lt_of_lt_of_le (by linarith) (sub_le_sub_left hx.2 1)
    have hd_log1 : HasDerivAt (fun y => Real.log (y / Q)) (x⁻¹) x := by
      have hdiv : HasDerivAt (fun y => y / Q) (1 / Q) x := by
        convert (hasDerivAt_id' x).div_const Q using 1
      convert hdiv.log (div_pos hx0 hQ0).ne' using 1
      field_simp [hx0.ne', hQ0.ne']
    have hd_log2 : HasDerivAt (fun y => Real.log ((1 - y) / (1 - Q))) (-(1 - x)⁻¹) x := by
      have hsub : HasDerivAt (fun y => (1 - y) / (1 - Q)) (-1 / (1 - Q)) x := by
        have h1 : HasDerivAt (fun y => 1 - y) (-1) x := by
          convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) using 1
          ring
        convert h1.div_const (1 - Q) using 1
      convert hsub.log (div_pos hx1 h1Q).ne' using 1
      field_simp [hx1.ne', h1Q.ne']
    have hd_lin : HasDerivAt (fun y => 4 * (y - Q)) 4 x := by
      have h1 : HasDerivAt (fun y => y - Q) 1 x := by
        convert (hasDerivAt_id' x).sub_const Q using 1
      convert h1.const_mul 4 using 1
      ring
    convert (hd_log1.sub hd_log2).sub hd_lin using 1
    field_simp [hx0.ne', hx1.ne']
    ring
  have hmono_g' : MonotoneOn g' (Icc Q P) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc Q P) ?_ ?_ ?_
    · exact fun x hx => (hderiv_g' x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv_g' x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_mem : x ∈ Icc Q P := interior_subset hx
      have hx0 : 0 < x := lt_of_lt_of_le hQ0 hx_mem.1
      have hx1 : 0 < 1 - x := by linarith [hx_mem.2]
      rw [(hderiv_g' x hx_mem).deriv]
      exact div_nonneg (sq_nonneg _) (mul_pos hx0 hx1).le
  -- Next show `HasDerivAt g (g' x) x` on `[Q, P]`
  have hderiv_g : ∀ x ∈ Icc Q P, HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hQ0 hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hd_log1 : HasDerivAt (fun y => Real.log (y / Q)) (x⁻¹) x := by
      have hdiv : HasDerivAt (fun y => y / Q) (1 / Q) x := by
        convert (hasDerivAt_id' x).div_const Q using 1
      convert hdiv.log (div_pos hx0 hQ0).ne' using 1
      field_simp [hx0.ne', hQ0.ne']
    have hd_term1 : HasDerivAt (fun y => y * Real.log (y / Q)) (Real.log (x / Q) + 1) x := by
      convert (hasDerivAt_id' x).mul hd_log1 using 1
      field_simp [hx0.ne']
    have hd_log2 : HasDerivAt (fun y => Real.log ((1 - y) / (1 - Q))) (-(1 - x)⁻¹) x := by
      have hsub : HasDerivAt (fun y => (1 - y) / (1 - Q)) (-1 / (1 - Q)) x := by
        have h1 : HasDerivAt (fun y => 1 - y) (-1) x := by
          convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) using 1
          ring
        convert h1.div_const (1 - Q) using 1
      convert hsub.log (div_pos hx1 h1Q).ne' using 1
      field_simp [hx1.ne', h1Q.ne']
    have hd_sub1 : HasDerivAt (fun y => 1 - y) (-1) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) using 1
      ring
    have hd_term2 : HasDerivAt (fun y => (1 - y) * Real.log ((1 - y) / (1 - Q)))
        (-Real.log ((1 - x) / (1 - Q)) - 1) x := by
      convert hd_sub1.mul hd_log2 using 1
      field_simp [hx1.ne']
      ring
    have hd_term3 : HasDerivAt (fun y => 2 * (y - Q) ^ 2) (4 * (x - Q)) x := by
      have h1 : HasDerivAt (fun y => y - Q) 1 x := by
        convert (hasDerivAt_id' x).sub_const Q using 1
      have h2 : HasDerivAt (fun y => (y - Q) ^ 2) (2 * (x - Q)) x := by
        convert h1.mul h1 using 1
        · ext y; simp [sq]
        · ring
      convert h2.const_mul 2 using 1
      ring
    convert (hd_term1.add hd_term2).sub hd_term3 using 1
    dsimp only [g']
    ring
  have hg'Q : g' Q = 0 := by
    dsimp only [g']
    rw [div_self hQ0.ne', div_self h1Q.ne', Real.log_one, sub_self]
    ring
  have hmono_g : MonotoneOn g (Icc Q P) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc Q P) ?_ ?_ ?_
    · exact fun x hx => (hderiv_g x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv_g x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_mem : x ∈ Icc Q P := interior_subset hx
      rw [(hderiv_g x hx_mem).deriv, ← hg'Q]
      exact hmono_g' ⟨le_rfl, hQP⟩ hx_mem hx_mem.1
  have hgQ : g Q = 0 := by
    dsimp only [g]
    rw [div_self hQ0.ne', div_self h1Q.ne', Real.log_one, sub_self]
    ring
  have hle : g Q ≤ g P := hmono_g ⟨le_rfl, hQP⟩ ⟨hQP, le_rfl⟩ hQP
  rw [hgQ] at hle
  dsimp only [g] at hle
  linarith

/-- **Finite Pinsker's Inequality (`R13`, `e15894a278915635`)**:
For any finite probability distributions `p, q : α → ℝ` with `q > 0`,
`TV(p, q) = (∑_a |p(a) - q(a)|) / 2 ≤ √(D(p ‖ q) / 2)`. -/
theorem finite_pinsker_ineq {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 < q a)
    (hsum_p : ∑ a, p a = 1) (hsum_q : ∑ a, q a = 1) :
    (∑ a, |p a - q a|) / 2 ≤ Real.sqrt (finKL p q / 2) := by
  classical
  let S : Finset α := Finset.univ.filter (fun a => q a ≤ p a)
  let Sc : Finset α := Finset.univ.filter (fun a => ¬ q a ≤ p a)
  have hunion : S ∪ Sc = Finset.univ := by
    ext a
    simp only [S, Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      em (q a ≤ p a)]
  have hdisj : Disjoint S Sc := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [S, Sc, Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  let P : ℝ := ∑ a ∈ S, p a
  let Q : ℝ := ∑ a ∈ S, q a
  have hP_comp : ∑ a ∈ Sc, p a = 1 - P := by
    have := Finset.sum_union hdisj (f := p)
    rw [hunion, hsum_p] at this
    linarith
  have hQ_comp : ∑ a ∈ Sc, q a = 1 - Q := by
    have := Finset.sum_union hdisj (f := q)
    rw [hunion, hsum_q] at this
    linarith
  have hQP : Q ≤ P := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
  have hP_le_one : P ≤ 1 := by
    have : 0 ≤ ∑ a ∈ Sc, p a := Finset.sum_nonneg fun a _ => hp a
    linarith
  have hTV : (∑ a, |p a - q a|) / 2 = P - Q := by
    have hsum_abs := (Finset.sum_union hdisj (f := fun a => |p a - q a|)).symm
    rw [hunion] at hsum_abs
    have hS_abs : ∑ a ∈ S, |p a - q a| = P - Q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hle := (Finset.mem_filter.mp ha).2
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    have hSc_abs : ∑ a ∈ Sc, |p a - q a| = P - Q := by
      have hrew : ∑ a ∈ Sc, |p a - q a| = ∑ a ∈ Sc, (q a - p a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hlt : p a < q a := lt_of_not_ge (Finset.mem_filter.mp ha).2
        rw [abs_of_neg (sub_neg.mpr hlt)]
        ring
      rw [hrew, Finset.sum_sub_distrib, hQ_comp, hP_comp]
      ring
    rw [← hsum_abs, hS_abs, hSc_abs]
    ring
  rw [hTV]
  rcases eq_or_lt_of_le hQP with hEq | hlt
  · rw [hEq, sub_self]
    exact Real.sqrt_nonneg _
  · -- `Q < P`, so `S` is nonempty and `0 < Q`
    have hS_ne : S.Nonempty := by
      by_contra hne
      have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hP0 : P = 0 := by simp [P, hS0]
      have hQ0 : Q = 0 := by simp [Q, hS0]
      linarith
    have hQ0 : 0 < Q := Finset.sum_pos (fun a _ => hq a) hS_ne
    -- Split `finKL p q` across `S` and `Sc` and apply `finset_log_sum_ineq`
    have hKL_split : finKL p q =
        (∑ a ∈ S, p a * Real.log (p a / q a)) +
          (∑ a ∈ Sc, p a * Real.log (p a / q a)) := by
      unfold finKL
      rw [← hunion, Finset.sum_union hdisj]
    have hLS1 : P * Real.log (P / Q) ≤ ∑ a ∈ S, p a * Real.log (p a / q a) :=
      finset_log_sum_ineq S p q (fun a _ => hp a) (fun a _ => hq a)
    have hLS2 : (1 - P) * Real.log ((1 - P) / (1 - Q)) ≤
        ∑ a ∈ Sc, p a * Real.log (p a / q a) := by
      have h := finset_log_sum_ineq Sc p q (fun a _ => hp a) (fun a _ => hq a)
      rwa [hP_comp, hQ_comp] at h
    have hsq_le : 2 * (P - Q) ^ 2 ≤ finKL p q := by
      rcases eq_or_lt_of_le hP_le_one with hP1 | hP_lt1
      · -- Subcase `P = 1`
        have hbin : 2 * (P - Q) ^ 2 ≤ P * Real.log (P / Q) +
            (1 - P) * Real.log ((1 - P) / (1 - Q)) := by
          rw [hP1, sub_self, zero_mul, add_zero, one_mul, one_div, Real.log_inv]
          exact two_mul_one_sub_sq_le_neg_log hQ0 (hQP.trans hP_le_one)
        linarith
      · -- Subcase `0 < Q < P < 1`
        have hbin := binary_kl_ge_two_sq hQ0 hQP hP_lt1
        linarith
    have hdiv_le : (P - Q) ^ 2 ≤ finKL p q / 2 := by linarith
    calc P - Q = Real.sqrt ((P - Q) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (finKL p q / 2) := Real.sqrt_le_sqrt hdiv_le

/-! ### 3. Dyadic cell coordinate spread and residue-class telescoping (`R13` Sec 2–4) -/

/-- Inside a rescaled unit cell at depth `n ≤ K`, if entries on common rows satisfy
`|v_{ij} - v_{ij'}| ≤ ζ (|u_{ij} - u_{ij'}| + 2^{n - K})` and entries on common columns satisfy
`|u_{ij} - u_{i'j}| ≤ ζ (|v_{ij} - v_{i'j}| + 2^{n - K})` with `(u_{ij}, v_{ij}) ∈ [0, 1]²`,
then every entry differs in each coordinate from the column/row averages
`U_j = m⁻¹ ∑_i u_{ij}`, `V_i = m⁻¹ ∑_j v_{ij}` by at most `2 ζ`. -/
theorem dyadic_cell_spread_bound {m : ℕ} (hm : 0 < m)
    (u v : Fin m → Fin m → ℝ) {ζ : ℝ} {n K : ℕ}
    (hζ : 0 ≤ ζ) (hnK : n ≤ K)
    (hu_mem : ∀ i j, u i j ∈ Icc (0 : ℝ) 1)
    (hv_mem : ∀ i j, v i j ∈ Icc (0 : ℝ) 1)
    (hrow : ∀ i j j', |v i j - v i j'| ≤ ζ * (|u i j - u i j'| + (2 : ℝ) ^ ((n : ℤ) - (K : ℤ))))
    (hcol : ∀ i i' j, |u i j - u i' j| ≤ ζ * (|v i j - v i' j| + (2 : ℝ) ^ ((n : ℤ) - (K : ℤ)))) :
    ∀ i j : Fin m,
      |u i j - (∑ i' : Fin m, u i' j) / (m : ℝ)| ≤ 2 * ζ ∧
      |v i j - (∑ j' : Fin m, v i j') / (m : ℝ)| ≤ 2 * ζ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow_le : (2 : ℝ) ^ ((n : ℤ) - (K : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hunit_diff : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → |a - b| ≤ 1 := by
    intro a b ha hb
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  intro i j
  constructor
  · have hrew : u i j - (∑ i' : Fin m, u i' j) / (m : ℝ) =
        (∑ i' : Fin m, (u i j - u i' j)) / (m : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hm_pos.ne']
    rw [hrew, abs_div, abs_of_pos hm_pos]
    rw [div_le_iff₀ hm_pos]
    calc |∑ i' : Fin m, (u i j - u i' j)|
        ≤ ∑ i' : Fin m, |u i j - u i' j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i' : Fin m, (2 * ζ) := by
          refine Finset.sum_le_sum fun i' _ => ?_
          have h1 := hcol i i' j
          have h2 := hunit_diff (hv_mem i j) (hv_mem i' j)
          nlinarith
      _ = 2 * ζ * (m : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · have hrew : v i j - (∑ j' : Fin m, v i j') / (m : ℝ) =
        (∑ j' : Fin m, (v i j - v i j')) / (m : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hm_pos.ne']
    rw [hrew, abs_div, abs_of_pos hm_pos]
    rw [div_le_iff₀ hm_pos]
    calc |∑ j' : Fin m, (v i j - v i j')|
        ≤ ∑ j' : Fin m, |v i j - v i j'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j' : Fin m, (2 * ζ) := by
          refine Finset.sum_le_sum fun j' _ => ?_
          have h1 := hrow i j j'
          have h2 := hunit_diff (hu_mem i j) (hu_mem i j')
          nlinarith
      _ = 2 * ζ * (m : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Fixed-lag `r` telescoping inequality (`R13` L95–98): for any nonnegative cost sequence
`J : ℕ → ℝ` (`J_n ≥ 0`), `∑_{n = 0}^{M - 1} (J_n - J_{n + r}) ≤ ∑_{n = 0}^{min r M - 1} J_n`. -/
theorem telescope_step_lag_le {J : ℕ → ℝ} (hJ : ∀ n, 0 ≤ J n) (r M : ℕ) :
    ∑ n ∈ Finset.range M, (J n - J (n + r)) ≤ ∑ n ∈ Finset.range (min r M), J n := by
  by_cases hrM : M ≤ r
  · rw [min_eq_right hrM, Finset.sum_sub_distrib]
    have hnonneg : 0 ≤ ∑ n ∈ Finset.range M, J (n + r) :=
      Finset.sum_nonneg fun n _ => hJ (n + r)
    linarith
  · push Not at hrM
    rw [min_eq_left hrM.le, Finset.sum_sub_distrib]
    -- Split `∑_{n < M} J n = ∑_{n < r} J n + ∑_{k < M - r} J (k + r)`
    have hsplit : ∑ n ∈ Finset.range M, J n =
        (∑ n ∈ Finset.range r, J n) + (∑ k ∈ Finset.range (M - r), J (k + r)) := by
      have hM : r + (M - r) = M := Nat.add_sub_of_le hrM.le
      conv_lhs => rw [← hM, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_comm]
    rw [hsplit]
    have hsub_le : ∑ k ∈ Finset.range (M - r), J (k + r) ≤ ∑ n ∈ Finset.range M, J (n + r) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le M r))
        fun n _ _ => hJ (n + r)
    linarith

end SmallParameterStandardMap.TwoPeak
