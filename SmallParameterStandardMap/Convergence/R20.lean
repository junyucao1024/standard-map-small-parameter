module

public import SmallParameterStandardMap.Defs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# Record R20 (`14c0a7ceefc8a8d5`): Simultaneous Subtraction and Transverse Derivative on Curved Arrays

Full mathematical formalization of `R20`
(*Simultaneous subtraction and a transverse derivative on curved arrays with one rounded coordinate*):

1. **Unique shared bivariate interpolating polynomial (`R20` Conclusion L81–84 & Proof L114–115):**
   Tensor-Vandermonde factorization `(V_s * Sᵀ * V_tᵀ)_{i, j} = S(t_j, s_i)` and unique existence
   of `S(y) = ∑_{k, l ≤ n} S_{kl} y₁^k y₂^l` interpolating `f_{ij}` on `(n + 1) × (n + 1)` nodes
   with injective row and column parameters.
2. **Sparse analytic derivative test (`R20` eq. (2) & Proof L135–140):**
   Exact partial-fraction Cauchy circle-integral bound for `D₀(0) = 0`, `|D₀| ≤ L` on `|z| ≤ ρ`,
   evaluated at `p` ratio-separated test points `0 < |τ_a| ≤ ρ / 2`, `|τ_b| ≤ η |τ_a|` (`a < b`):
   `‖deriv D₀ 0‖ ≤ (∑_a ‖D₀(τ_a) / τ_a‖) (1 - η)^{-(p - 1)} + (L / ρ) ∏_a (‖τ_a‖ / (ρ - ‖τ_a‖))`,
   implying `deriv D₀_n 0 → 0` under condition `(2)` of `R20`.
3. **Tangential & transverse quotient-slope calculus (`R20` eq. (4)–(7), Proof L149–186):**
   Exact quotient-slope difference `r⁻² F(N₀ + H Z') - r⁻² F(N₀) = H / (A(r N₀) A(r N₀ + r H Z'))`,
   directional derivative numerator `(det2 e u') A(u) - (det2 e u) A(u') = det2 u u'` for unit `e`,
   transverse second-derivative determinant identity `det2 (N + h X) (J + h M₁)`, and covector
   decomposition `d(Q - S)[v] = d(Q - S)[w] + d(Q - S)[v - w]`.
-/

namespace SmallParameterStandardMap

open Filter Finset Metric Set Polynomial
open scoped BigOperators Topology Matrix Real

/-! ## 1. Shared bivariate Vandermonde interpolation (`R20` L81–84, L114–115) -/

/-- Evaluation of a bivariate polynomial `S(y₁, y₂) = ∑_{k, l = 0}^n S_{kl} y₁^k y₂^l`. -/
def bivariateEval (n : ℕ) (S : Fin (n + 1) → Fin (n + 1) → ℝ) (y : ℝ × ℝ) : ℝ :=
  ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), S k l * y.1 ^ k.val * y.2 ^ l.val

/-- Matrix factorization of bivariate evaluation on a Cartesian product grid `(t_j, s_i)`:
`(V_s * Sᵀ * V_tᵀ)_{i, j} = S(t_j, s_i)`. -/
lemma vandermonde_mul_bivariate_eq (n : ℕ) (t s : Fin (n + 1) → ℝ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin (n + 1)) :
    (Matrix.vandermonde s * Sᵀ * (Matrix.vandermonde t)ᵀ) i j =
      bivariateEval n S (t j, s i) := by
  simp only [bivariateEval, Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Explicit bivariate Vandermonde interpolant matrix matching `f i j` at `(t j, s i)`. -/
noncomputable def bivariateInterpolant (n : ℕ) (t s : Fin (n + 1) → ℝ)
    (f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  ((Matrix.vandermonde s)⁻¹ * f * ((Matrix.vandermonde t)ᵀ)⁻¹)ᵀ

/-- **Existence and uniqueness of the shared bivariate interpolating polynomial (`R20` L81–82):**
For any injective row nodes `s : Fin (n + 1) → ℝ`, injective column nodes `t : Fin (n + 1) → ℝ`,
and grid values `f : Fin (n + 1) → Fin (n + 1) → ℝ`, there exists a unique coefficient array
`S : Fin (n + 1) → Fin (n + 1) → ℝ` such that `S(t_j, s_i) = f_{ij}` for all `i, j`. -/
theorem existsUnique_bivariate_interpolant (n : ℕ) (t s : Fin (n + 1) → ℝ)
    (f : Fin (n + 1) → Fin (n + 1) → ℝ)
    (ht : Function.Injective t) (hs : Function.Injective s) :
    ∃! (S : Fin (n + 1) → Fin (n + 1) → ℝ),
      ∀ i j : Fin (n + 1),
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), S k l * (t j) ^ k.val * (s i) ^ l.val = f i j := by
  have hVs_ne : (Matrix.vandermonde s).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hs
  have hVt_ne : (Matrix.vandermonde t).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr ht
  have hVs : IsUnit (Matrix.vandermonde s).det := isUnit_iff_ne_zero.mpr hVs_ne
  have hVtT : IsUnit ((Matrix.vandermonde t)ᵀ).det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hVt_ne
  let fM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of f
  let S₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := bivariateInterpolant n t s fM
  refine ⟨S₀, ?_, ?_⟩
  · intro i j
    change bivariateEval n S₀ (t j, s i) = f i j
    rw [← vandermonde_mul_bivariate_eq]
    dsimp [S₀, bivariateInterpolant]
    rw [Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ hVs,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVtT, Matrix.mul_one]
    rfl
  · intro S hS
    have hmat : Matrix.vandermonde s * (Matrix.of S)ᵀ * (Matrix.vandermonde t)ᵀ = fM := by
      ext i j
      rw [vandermonde_mul_bivariate_eq]
      exact hS i j
    have hST : (Matrix.of S)ᵀ = (Matrix.vandermonde s)⁻¹ * fM * ((Matrix.vandermonde t)ᵀ)⁻¹ := by
      rw [← hmat, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hVs, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVtT, Matrix.mul_one]
    have hSeq : Matrix.of S = S₀ := by
      rw [← Matrix.transpose_transpose (Matrix.of S), hST]
      rfl
    funext k l
    exact congrFun (congrFun hSeq k) l

/-! ## 2. Sparse analytic derivative test via Cauchy circle integral (`R20` eq. (2), L135–140) -/

/-- Sharp Schwarz-lemma / removable-singularity bound at `0`: if `D₀ 0 = 0`, `D₀` is holomorphic on
an open neighborhood of `closedBall 0 ρ` (`0 < ρ`), and `‖D₀ w‖ ≤ L` on `closedBall 0 ρ`, then
`f₀ := dslope D₀ 0` satisfies `f₀ 0 = deriv D₀ 0` and `‖f₀ z‖ ≤ L / ρ` throughout `closedBall 0 ρ`. -/
lemma norm_dslope_zero_le_of_eq_zero {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {ρ L : ℝ} (hρ : 0 < ρ) (hsub : closedBall (0 : ℂ) ρ ⊆ Ω)
    {D₀ : ℂ → ℂ} (hD : DifferentiableOn ℂ D₀ Ω) (h0 : D₀ 0 = 0)
    (hL : ∀ w ∈ closedBall (0 : ℂ) ρ, ‖D₀ w‖ ≤ L) :
    DifferentiableOn ℂ (dslope D₀ 0) (closedBall (0 : ℂ) ρ) ∧
    ∀ z ∈ closedBall (0 : ℂ) ρ, ‖dslope D₀ 0 z‖ ≤ L / ρ := by
  have h0_mem : (0 : ℂ) ∈ Ω := hsub (mem_closedBall_self hρ.le)
  have hd : DifferentiableOn ℂ (dslope D₀ 0) Ω :=
    (Complex.differentiableOn_dslope (hΩ.mem_nhds h0_mem)).mpr hD
  refine ⟨hd.mono hsub, ?_⟩
  have hsph : ∀ w ∈ frontier (ball (0 : ℂ) ρ), ‖dslope D₀ 0 w‖ ≤ L / ρ := by
    rw [frontier_ball (0 : ℂ) hρ.ne']
    intro w hw
    have hw_norm : ‖w‖ = ρ := by simpa using hw
    have hw_ne : w ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hw_norm
      linarith
    rw [dslope_of_ne D₀ hw_ne, slope_def_field, sub_zero, h0, sub_zero, norm_div, hw_norm]
    exact div_le_div_of_nonneg_right (hL w (sphere_subset_closedBall hw)) hρ.le
  intro z hz
  have hz_cl : z ∈ closure (ball (0 : ℂ) ρ) := by rwa [closure_ball (0 : ℂ) hρ.ne']
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((hd.mono hsub).diffContOnCl_ball Subset.rfl) hsph hz_cl

/-- Partial-fraction identity for `1 / ∏_j (z - w_j)` at `n` pairwise distinct complex nodes `w`:
when `z ≠ w j` for all `j : Fin (p + 1)`,
`(∏ j, (z - w j))⁻¹ = ∑ j, (∏ k ∈ univ.erase j, (w j - w k)⁻¹) * (z - w j)⁻¹`. -/
lemma inv_prod_sub_eq_sum_partial_fractions {p : ℕ} (w : Fin (p + 1) → ℂ)
    (hw : Function.Injective w) (z : ℂ) (hz : ∀ j : Fin (p + 1), z ≠ w j) :
    (∏ j : Fin (p + 1), (z - w j))⁻¹ =
      ∑ j : Fin (p + 1), (∏ k ∈ univ.erase j, (w j - w k)⁻¹) * (z - w j)⁻¹ := by
  have hprod_ne : ∏ j : Fin (p + 1), (z - w j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hz j)
  have hbasis := congrArg (Polynomial.eval z)
    (Lagrange.sum_basis (s := (univ : Finset (Fin (p + 1)))) hw.injOn univ_nonempty)
  rw [eval_finsetSum, eval_one] at hbasis
  rw [← one_div, ← hbasis, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_mem : j ∈ (univ : Finset (Fin (p + 1))) := mem_univ j
  rw [← Finset.mul_prod_erase univ (fun k => z - w k) hj_mem]
  have herase_ne : ∏ k ∈ univ.erase j, (z - w k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (hz k)
  have heval : (Lagrange.basis univ w j).eval z =
      (∏ k ∈ univ.erase j, (w j - w k)⁻¹) * ∏ k ∈ univ.erase j, (z - w k) := by
    rw [Lagrange.basis, eval_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [Lagrange.basisDivisor]
  rw [heval, div_eq_mul_inv, mul_inv_rev, ← mul_assoc,
    mul_assoc (∏ k ∈ univ.erase j, (w j - w k)⁻¹), mul_inv_cancel₀ herase_ne, mul_one]

/-- Under ratio separation `‖τ (a + 1)‖ ≤ η * ‖τ a‖` (`0 < η < 1`, `0 < ‖τ a‖`),
we have `‖τ b‖ ≤ η * ‖τ a‖` for every strict pair `a < b`. -/
lemma norm_le_eta_mul_of_lt {p : ℕ} {τ : Fin p → ℂ} {η : ℝ}
    (_hη0 : 0 < η) (hη1 : η < 1)
    (hpos : ∀ a : Fin p, 0 < ‖τ a‖)
    (hstep : ∀ (a b : Fin p), a.val + 1 = b.val → ‖τ b‖ ≤ η * ‖τ a‖) :
    ∀ {a b : Fin p}, a < b → ‖τ b‖ ≤ η * ‖τ a‖ := by
  intro a b hab
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b.val = a.val + (k + 1) := ⟨b.val - a.val - 1, by omega⟩
  revert b
  induction k with
  | zero =>
      intro b _ hk
      exact hstep a b (by omega)
  | succ k ih =>
      intro b _ hk
      let b' : Fin p := ⟨a.val + (k + 1), by omega⟩
      have hb'_lt : a < b' := Fin.lt_def.mpr (by dsimp [b']; omega)
      have h1 : ‖τ b'‖ ≤ η * ‖τ a‖ := ih hb'_lt rfl
      have h2 : ‖τ b‖ ≤ η * ‖τ b'‖ := hstep b' b (by dsimp [b']; omega)
      calc ‖τ b‖ ≤ η * ‖τ b'‖ := h2
        _ ≤ 1 * ‖τ b'‖ := mul_le_mul_of_nonneg_right hη1.le (hpos b').le
        _ = ‖τ b'‖ := one_mul _
        _ ≤ η * ‖τ a‖ := h1

/-- Under ratio separation, every Lagrange weight `∏_{b ≠ a} ((-τ b) / (τ a - τ b))` at zero
has modulus at most `((1 - η)⁻¹) ^ (p - 1)` (`R20` Proof L139). -/
lemma sparse_interpolation_weight_le {p : ℕ} {τ : Fin p → ℂ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hpos : ∀ a : Fin p, 0 < ‖τ a‖)
    (hstep : ∀ (a b : Fin p), a.val + 1 = b.val → ‖τ b‖ ≤ η * ‖τ a‖)
    (a : Fin p) :
    ‖∏ b ∈ univ.erase a, ((-τ b) / (τ a - τ b))‖ ≤ ((1 - η)⁻¹) ^ (p - 1) := by
  have h1m : 0 < 1 - η := by linarith
  rw [norm_prod]
  have hcard : #(univ.erase a) = p - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ a), Finset.card_fin]
  rw [← hcard, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b hb => ?_
  have hba : b ≠ a := (mem_erase.mp hb).1
  rw [norm_div, norm_neg]
  rcases lt_or_gt_of_ne hba with hlt | hgt
  · -- `b < a`, so `‖τ a‖ ≤ η * ‖τ b‖`
    have hrat : ‖τ a‖ ≤ η * ‖τ b‖ := norm_le_eta_mul_of_lt hη0 hη1 hpos hstep hlt
    have hsub_ge : (1 - η) * ‖τ b‖ ≤ ‖τ a - τ b‖ := by
      have htri : ‖τ b‖ - ‖τ a‖ ≤ ‖τ b - τ a‖ := norm_sub_norm_le (τ b) (τ a)
      rw [norm_sub_rev]
      nlinarith [hpos b]
    have hden_pos : 0 < (1 - η) * ‖τ b‖ := mul_pos h1m (hpos b)
    calc ‖τ b‖ / ‖τ a - τ b‖
        ≤ ‖τ b‖ / ((1 - η) * ‖τ b‖) :=
          div_le_div_of_nonneg_left (hpos b).le hden_pos hsub_ge
      _ = (1 - η)⁻¹ := by
          have hne : ‖τ b‖ ≠ 0 := (hpos b).ne'
          field_simp
  · -- `a < b`, so `‖τ b‖ ≤ η * ‖τ a‖`
    have hrat : ‖τ b‖ ≤ η * ‖τ a‖ := norm_le_eta_mul_of_lt hη0 hη1 hpos hstep hgt
    have hsub_ge : (1 - η) * ‖τ a‖ ≤ ‖τ a - τ b‖ := by
      have htri : ‖τ a‖ - ‖τ b‖ ≤ ‖τ a - τ b‖ := norm_sub_norm_le (τ a) (τ b)
      nlinarith [hpos a]
    have hden_pos : 0 < (1 - η) * ‖τ a‖ := mul_pos h1m (hpos a)
    calc ‖τ b‖ / ‖τ a - τ b‖
        ≤ (η * ‖τ a‖) / ((1 - η) * ‖τ a‖) := by
          calc ‖τ b‖ / ‖τ a - τ b‖
              ≤ ‖τ b‖ / ((1 - η) * ‖τ a‖) :=
                div_le_div_of_nonneg_left (hpos b).le hden_pos hsub_ge
            _ ≤ (η * ‖τ a‖) / ((1 - η) * ‖τ a‖) :=
                div_le_div_of_nonneg_right hrat hden_pos.le
      _ = η * (1 - η)⁻¹ := by
          have hne : ‖τ a‖ ≠ 0 := (hpos a).ne'
          field_simp
      _ ≤ 1 * (1 - η)⁻¹ := mul_le_mul_of_nonneg_right hη1.le (inv_pos.mpr h1m).le
      _ = (1 - η)⁻¹ := one_mul _

/-- **Quantitative sparse analytic derivative bound (`R20` eq. (2), Proof L135–140):**
Let `D₀` be holomorphic on an open neighborhood of `closedBall 0 ρ` (`0 < ρ`) with `D₀ 0 = 0`
and `‖D₀ w‖ ≤ L` on `closedBall 0 ρ`. For `p` ratio-separated test points `0 < ‖τ a‖ ≤ ρ / 2`
satisfying `‖τ (a + 1)‖ ≤ η * ‖τ a‖` (`0 < η < 1`),
`‖deriv D₀ 0‖ ≤ (∑_a ‖D₀(τ_a) / τ_a‖) (1 - η)^{-(p - 1)} + (L / ρ) ∏_a (‖τ_a‖ / (ρ - ‖τ_a‖))`. -/
theorem norm_deriv_zero_sparse_test_le {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {ρ L η : ℝ} (hρ : 0 < ρ) (_hL0 : 0 ≤ L) (hη0 : 0 < η) (hη1 : η < 1)
    (hsub : closedBall (0 : ℂ) ρ ⊆ Ω)
    {D₀ : ℂ → ℂ} (hD : DifferentiableOn ℂ D₀ Ω) (h0 : D₀ 0 = 0)
    (hL : ∀ w ∈ closedBall (0 : ℂ) ρ, ‖D₀ w‖ ≤ L)
    {p : ℕ} (τ : Fin p → ℂ)
    (hpos : ∀ a : Fin p, 0 < ‖τ a‖)
    (hrad : ∀ a : Fin p, ‖τ a‖ ≤ ρ / 2)
    (hstep : ∀ (a b : Fin p), a.val + 1 = b.val → ‖τ b‖ ≤ η * ‖τ a‖) :
    ‖deriv D₀ 0‖ ≤
      (∑ a : Fin p, ‖D₀ (τ a) / τ a‖) * ((1 - η)⁻¹) ^ (p - 1) +
        (L / ρ) * ∏ a : Fin p, (‖τ a‖ / (ρ - ‖τ a‖)) := by
  let f₀ : ℂ → ℂ := dslope D₀ 0
  have hf₀_0 : f₀ 0 = deriv D₀ 0 := dslope_same D₀ 0
  obtain ⟨hf₀_diff, hf₀_bound⟩ := norm_dslope_zero_le_of_eq_zero hΩ hρ hsub hD h0 hL
  have hτ_inj : Function.Injective τ := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := norm_le_eta_mul_of_lt hη0 hη1 hpos hstep hlt
      rw [hab] at h
      nlinarith [hpos b]
    · have h := norm_le_eta_mul_of_lt hη0 hη1 hpos hstep hgt
      rw [hab] at h
      nlinarith [hpos b]
  let w : Fin (p + 1) → ℂ := Fin.cons 0 τ
  have hw_inj : Function.Injective w := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun b hij => ?_) j
      exfalso
      simp only [w, Fin.cons_zero, Fin.cons_succ] at hij
      have hp0 := hpos b
      rw [← hij, norm_zero] at hp0
      exact lt_irrefl 0 hp0
    · refine Fin.cases (fun hij => ?_) (fun b hij => ?_) j
      · exfalso
        simp only [w, Fin.cons_zero, Fin.cons_succ] at hij
        have hp0 := hpos a
        rw [hij, norm_zero] at hp0
        exact lt_irrefl 0 hp0
      · simp only [w, Fin.cons_succ] at hij
        exact congrArg Fin.succ (hτ_inj hij)
  have hw_ball : ∀ j : Fin (p + 1), w j ∈ ball (0 : ℂ) ρ := by
    intro j
    refine Fin.cases ?_ (fun a => ?_) j
    · simpa [w] using hρ
    · simp only [w, Fin.cons_succ, mem_ball, dist_zero_right]
      linarith [hrad a]
  have hcont_f₀ : ContinuousOn f₀ (closedBall (0 : ℂ) ρ) := hf₀_diff.continuousOn
  have hint_term : ∀ j : Fin (p + 1),
      CircleIntegrable (fun z => (z - w j)⁻¹ * f₀ z) (0 : ℂ) ρ := by
    intro j
    refine ContinuousOn.circleIntegrable hρ.le ?_
    refine ContinuousOn.mul ?_ (hcont_f₀.mono sphere_subset_closedBall)
    refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_
    have hz_norm : ‖z‖ = ρ := by simpa using hz
    have hw_lt : ‖w j‖ < ρ := by simpa using hw_ball j
    intro hsub0
    have heq : z = w j := sub_eq_zero.mp hsub0
    rw [heq] at hz_norm
    linarith
  have hcauchy_j : ∀ j : Fin (p + 1),
      (∮ z in C((0 : ℂ), ρ), (z - w j)⁻¹ * f₀ z) = (2 * Real.pi * Complex.I : ℂ) * f₀ (w j) := by
    intro j
    simpa only [smul_eq_mul] using hf₀_diff.circleIntegral_sub_inv_smul (hw_ball j)
  let c_coeff : Fin (p + 1) → ℂ := fun j => ∏ k ∈ univ.erase j, (w j - w k)⁻¹
  have hint_c : ∀ j : Fin (p + 1),
      CircleIntegrable (fun z => c_coeff j * ((z - w j)⁻¹ * f₀ z)) (0 : ℂ) ρ := by
    intro j
    change IntervalIntegrable _ _ _ _
    exact (hint_term j).const_mul (c_coeff j)
  have hsum_int :
      (∮ z in C((0 : ℂ), ρ), (∏ j : Fin (p + 1), (z - w j))⁻¹ * f₀ z) =
        (2 * Real.pi * Complex.I : ℂ) * ∑ j : Fin (p + 1), c_coeff j * f₀ (w j) := by
    have heq_on : EqOn (fun z => (∏ j : Fin (p + 1), (z - w j))⁻¹ * f₀ z)
        (fun z => ∑ j : Fin (p + 1), c_coeff j * ((z - w j)⁻¹ * f₀ z))
        (sphere (0 : ℂ) ρ) := by
      intro z hz
      dsimp only
      have hzne : ∀ j : Fin (p + 1), z ≠ w j := by
        intro j hzw
        have hzn : ‖z‖ = ρ := by simpa using hz
        have hwn : ‖w j‖ < ρ := by simpa using hw_ball j
        rw [hzw] at hzn
        linarith
      rw [inv_prod_sub_eq_sum_partial_fractions w hw_inj z hzne, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [c_coeff]
      ring
    rw [circleIntegral.integral_congr hρ.le heq_on,
      circleIntegral.integral_fun_sum fun j _ => hint_c j]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [circleIntegral.integral_const_mul, hcauchy_j j]
    ring
  have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let P₀ : ℂ := ∏ a : Fin p, (-τ a)
  have hP₀_ne : P₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => neg_ne_zero.mpr fun hza => by
      have hp0 := hpos a
      rw [hza, norm_zero] at hp0
      exact lt_irrefl 0 hp0
  have hc0 : c_coeff 0 = P₀⁻¹ := by
    dsimp [c_coeff, P₀]
    have herase0 : (Finset.univ.erase (0 : Fin (p + 1))) = Finset.univ.image Fin.succ := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
      refine Fin.cases ?_ (fun a => ?_) j
      · simp
      · simp [Fin.succ_ne_zero]
    rw [← Finset.prod_inv_distrib, herase0,
      Finset.prod_image fun a _ b _ hab => Fin.succ_injective _ hab]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [w]
  have hca : ∀ a : Fin p, P₀ * c_coeff a.succ = -∏ b ∈ univ.erase a, ((-τ b) / (τ a - τ b)) := by
    intro a
    dsimp [c_coeff, P₀]
    have herase : Finset.univ.erase a.succ =
        insert (0 : Fin (p + 1)) ((Finset.univ.erase a).image Fin.succ) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_image]
      refine Fin.cases ?_ (fun b => ?_) j
      · simp [(Fin.succ_ne_zero a).symm]
      · simp [Fin.succ_inj, Fin.succ_ne_zero]
    rw [herase, Finset.prod_insert (by simp)]
    rw [Finset.prod_image fun b₁ _ b₂ _ h => Fin.succ_injective _ h]
    have h0a : (w a.succ - w 0)⁻¹ = (τ a)⁻¹ := by simp [w]
    rw [h0a]
    have hP_split : (∏ b : Fin p, -τ b) = (-τ a) * ∏ b ∈ univ.erase a, (-τ b) :=
      (Finset.mul_prod_erase univ (fun b => -τ b) (mem_univ a)).symm
    rw [hP_split]
    have hτa_ne : τ a ≠ 0 := fun hza => by
      have hp0 := hpos a
      rw [hza, norm_zero] at hp0
      exact lt_irrefl 0 hp0
    calc (-τ a * ∏ b ∈ univ.erase a, -τ b) * ((τ a)⁻¹ * ∏ x ∈ univ.erase a, (w a.succ - w x.succ)⁻¹)
        = (-(τ a * (τ a)⁻¹)) * ((∏ b ∈ univ.erase a, -τ b) *
            ∏ b ∈ univ.erase a, (τ a - τ b)⁻¹) := by
          simp only [w, Fin.cons_succ]
          ring
      _ = -1 * ∏ b ∈ univ.erase a, ((-τ b) * (τ a - τ b)⁻¹) := by
          rw [mul_inv_cancel₀ hτa_ne, Finset.prod_mul_distrib, neg_one_mul]
      _ = -∏ b ∈ univ.erase a, ((-τ b) / (τ a - τ b)) := by
          simp only [div_eq_mul_inv, neg_one_mul]
  have hident : f₀ 0 - ∑ a : Fin p, f₀ (τ a) * ∏ b ∈ univ.erase a, ((-τ b) / (τ a - τ b)) =
      P₀ * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C((0 : ℂ), ρ), (∏ j : Fin (p + 1), (z - w j))⁻¹ * f₀ z) := by
    rw [hsum_int, ← mul_assoc (2 * Real.pi * Complex.I : ℂ)⁻¹,
      inv_mul_cancel₀ hpi_ne, one_mul, Fin.sum_univ_succ, mul_add,
      ← mul_assoc P₀, hc0, mul_inv_cancel₀ hP₀_ne, one_mul, Finset.mul_sum]
    have hrew_sum : (∑ a : Fin p, P₀ * (c_coeff a.succ * f₀ (w a.succ))) =
        -∑ a : Fin p, f₀ (τ a) * ∏ b ∈ univ.erase a, ((-τ b) / (τ a - τ b)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc P₀, hca a]
      simp only [w, Fin.cons_succ]
      ring
    rw [hrew_sum]
    simp [w, sub_eq_add_neg]
  have hint_norm :
      ‖∮ z in C((0 : ℂ), ρ), (∏ j : Fin (p + 1), (z - w j))⁻¹ * f₀ z‖ ≤
        2 * Real.pi * ρ * ((L / ρ) / (ρ * ∏ a : Fin p, (ρ - ‖τ a‖))) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hρ.le fun z hz => ?_
    have hz_abs : ‖z‖ = ρ := by simpa [abs_of_pos hρ] using hz
    have hz_closed : z ∈ closedBall (0 : ℂ) ρ := by simp [hz_abs]
    rw [norm_mul, norm_inv, norm_prod, Fin.prod_univ_succ]
    have hw0 : ‖z - w 0‖ = ρ := by simpa [w] using hz_abs
    rw [hw0]
    have hden_ge : ρ * ∏ a : Fin p, (ρ - ‖τ a‖) ≤ ρ * ∏ a : Fin p, ‖z - w a.succ‖ := by
      refine mul_le_mul_of_nonneg_left ?_ hρ.le
      refine Finset.prod_le_prod₀ (fun a _ => by linarith [hrad a, hpos a]) fun a _ => ?_
      have htri : ‖z‖ - ‖τ a‖ ≤ ‖z - τ a‖ := norm_sub_norm_le z (τ a)
      simpa [w, hz_abs] using htri
    have hden_pos : 0 < ρ * ∏ a : Fin p, (ρ - ‖τ a‖) :=
      mul_pos hρ (Finset.prod_pos fun a _ => by linarith [hrad a, hpos a])
    calc (ρ * ∏ a : Fin p, ‖z - w a.succ‖)⁻¹ * ‖f₀ z‖
        ≤ (ρ * ∏ a : Fin p, (ρ - ‖τ a‖))⁻¹ * (L / ρ) := by
          refine mul_le_mul (inv_anti₀ hden_pos hden_ge) (hf₀_bound z hz_closed)
            (norm_nonneg _) (inv_pos.mpr hden_pos).le
      _ = (L / ρ) / (ρ * ∏ a : Fin p, (ρ - ‖τ a‖)) := by rw [mul_comm, ← div_eq_mul_inv]
  have herr_bound :
      ‖f₀ 0 - ∑ a : Fin p, f₀ (τ a) * ∏ b ∈ univ.erase a, ((-τ b) / (τ a - τ b))‖ ≤
        (L / ρ) * ∏ a : Fin p, (‖τ a‖ / (ρ - ‖τ a‖)) := by
    rw [hident, norm_mul, norm_mul, norm_inv]
    have hnorm_2piI : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [hnorm_2piI]
    have hP₀_norm : ‖P₀‖ = ∏ a : Fin p, ‖τ a‖ := by
      dsimp [P₀]
      rw [norm_prod]
      refine Finset.prod_congr rfl fun a _ => norm_neg (τ a)
    rw [hP₀_norm]
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    calc (∏ a : Fin p, ‖τ a‖) * ((2 * Real.pi)⁻¹ *
          ‖∮ z in C((0 : ℂ), ρ), (∏ j : Fin (p + 1), (z - w j))⁻¹ * f₀ z‖)
        ≤ (∏ a : Fin p, ‖τ a‖) * ((2 * Real.pi)⁻¹ *
          (2 * Real.pi * ρ * ((L / ρ) / (ρ * ∏ a : Fin p, (ρ - ‖τ a‖))))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun a _ => norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hint_norm (inv_pos.mpr h2pi_pos).le
      _ = (L / ρ) * ((∏ a : Fin p, ‖τ a‖) / (∏ a : Fin p, (ρ - ‖τ a‖))) := by
          have h2pi_ne : 2 * Real.pi ≠ 0 := h2pi_pos.ne'
          have hρ_ne : ρ ≠ 0 := hρ.ne'
          have hprod_ne : ∏ a : Fin p, (ρ - ‖τ a‖) ≠ 0 :=
            (Finset.prod_pos fun a _ => by linarith [hrad a, hpos a]).ne'
          field_simp
      _ = (L / ρ) * ∏ a : Fin p, (‖τ a‖ / (ρ - ‖τ a‖)) := by
          rw [Finset.prod_div_distrib]
  have hsum_bound :
      ‖∑ a : Fin p, f₀ (τ a) * ∏ b ∈ univ.erase a, ((-τ b) / (τ a - τ b))‖ ≤
        (∑ a : Fin p, ‖D₀ (τ a) / τ a‖) * ((1 - η)⁻¹) ^ (p - 1) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    have hτa_ne : τ a ≠ 0 := fun hz => by
      have hp0 := hpos a
      rw [hz, norm_zero] at hp0
      exact lt_irrefl 0 hp0
    have hf₀_τ : f₀ (τ a) = D₀ (τ a) / τ a := by
      dsimp [f₀]
      rw [dslope_of_ne D₀ hτa_ne, slope_def_field, sub_zero, h0, sub_zero]
    rw [hf₀_τ]
    exact mul_le_mul_of_nonneg_left
      (sparse_interpolation_weight_le hη0 hη1 hpos hstep a) (norm_nonneg _)
  rw [← hf₀_0]
  calc ‖f₀ 0‖
      = ‖(f₀ 0 - ∑ a : Fin p, f₀ (τ a) * ∏ b ∈ univ.erase a, ((-τ b) / (τ a - τ b))) +
          ∑ a : Fin p, f₀ (τ a) * ∏ b ∈ univ.erase a, ((-τ b) / (τ a - τ b))‖ := by
          congr 1; ring
    _ ≤ ‖f₀ 0 - ∑ a : Fin p, f₀ (τ a) * ∏ b ∈ univ.erase a, ((-τ b) / (τ a - τ b))‖ +
          ‖∑ a : Fin p, f₀ (τ a) * ∏ b ∈ univ.erase a, ((-τ b) / (τ a - τ b))‖ :=
          norm_add_le _ _
    _ ≤ (L / ρ) * ∏ a : Fin p, (‖τ a‖ / (ρ - ‖τ a‖)) +
          (∑ a : Fin p, ‖D₀ (τ a) / τ a‖) * ((1 - η)⁻¹) ^ (p - 1) :=
          add_le_add herr_bound hsum_bound
    _ = (∑ a : Fin p, ‖D₀ (τ a) / τ a‖) * ((1 - η)⁻¹) ^ (p - 1) +
          (L / ρ) * ∏ a : Fin p, (‖τ a‖ / (ρ - ‖τ a‖)) := add_comm _ _

/-- **Asymptotic sparse derivative test (`R20` eq. (2)):**
Along a sequence of analytic test functions `D₀ n` on disks of radius `ρ n > 0` with `D₀ n 0 = 0`,
`‖D₀ n‖ ≤ L n`, and `p` ratio-separated points `0 < ‖τ n a‖ ≤ ρ n / 2` (`‖τ n (a+1)‖ ≤ η ‖τ n a‖`),
if `D₀ n (τ n a) / τ n a → 0` for each `a : Fin p` and `(L n / ρ n) * ∏_a (‖τ n a‖ / ρ n) → 0`,
then `deriv (D₀ n) 0 → 0`. -/
theorem tendsto_deriv_zero_of_sparse_test
    {p : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (Ω : ℕ → Set ℂ) (hΩ : ∀ n, IsOpen (Ω n))
    (ρ L : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hL0 : ∀ n, 0 ≤ L n)
    (hsub : ∀ n, closedBall (0 : ℂ) (ρ n) ⊆ Ω n)
    (D₀ : ℕ → ℂ → ℂ) (hD : ∀ n, DifferentiableOn ℂ (D₀ n) (Ω n))
    (h0 : ∀ n, D₀ n 0 = 0)
    (hL : ∀ n, ∀ w ∈ closedBall (0 : ℂ) (ρ n), ‖D₀ n w‖ ≤ L n)
    (τ : ℕ → Fin p → ℂ)
    (hpos : ∀ n a, 0 < ‖τ n a‖)
    (hrad : ∀ n a, ‖τ n a‖ ≤ ρ n / 2)
    (hstep : ∀ n (a b : Fin p), a.val + 1 = b.val → ‖τ n b‖ ≤ η * ‖τ n a‖)
    (hsample : ∀ a : Fin p, Tendsto (fun n => ‖D₀ n (τ n a) / τ n a‖) atTop (𝓝 0))
    (hprod : Tendsto (fun n => (L n / ρ n) * ∏ a : Fin p, (‖τ n a‖ / ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n => deriv (D₀ n) 0) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let B : ℕ → ℝ := fun n =>
    (∑ a : Fin p, ‖D₀ n (τ n a) / τ n a‖) * ((1 - η)⁻¹) ^ (p - 1) +
      (2 : ℝ) ^ p * ((L n / ρ n) * ∏ a : Fin p, (‖τ n a‖ / ρ n))
  refine squeeze_zero (g := B) (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · refine (norm_deriv_zero_sparse_test_le (hΩ n) (hρ n) (hL0 n) hη0 hη1 (hsub n)
      (hD n) (h0 n) (hL n) (τ n) (hpos n) (hrad n) (hstep n)).trans ?_
    dsimp only [B]
    refine add_le_add le_rfl ?_
    have hprod2 : ∏ a : Fin p, (‖τ n a‖ / (ρ n - ‖τ n a‖)) ≤
        (2 : ℝ) ^ p * ∏ a : Fin p, (‖τ n a‖ / ρ n) := by
      have h2p : (2 : ℝ) ^ p = ∏ _a : Fin p, (2 : ℝ) := by simp
      rw [h2p, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun a _ =>
        div_nonneg (norm_nonneg _) (by linarith [hrad n a, hpos n a])) fun a _ => ?_
      have hden : ρ n / 2 ≤ ρ n - ‖τ n a‖ := by linarith [hrad n a]
      calc ‖τ n a‖ / (ρ n - ‖τ n a‖)
          ≤ ‖τ n a‖ / (ρ n / 2) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by linarith [hρ n]) hden
        _ = 2 * (‖τ n a‖ / ρ n) := by ring
    calc (L n / ρ n) * ∏ a : Fin p, (‖τ n a‖ / (ρ n - ‖τ n a‖))
        ≤ (L n / ρ n) * ((2 : ℝ) ^ p * ∏ a : Fin p, (‖τ n a‖ / ρ n)) :=
          mul_le_mul_of_nonneg_left hprod2 (div_nonneg (hL0 n) (hρ n).le)
      _ = (2 : ℝ) ^ p * ((L n / ρ n) * ∏ a : Fin p, (‖τ n a‖ / ρ n)) := by ring
  · have h1 : Tendsto (fun n => (∑ a : Fin p, ‖D₀ n (τ n a) / τ n a‖) * ((1 - η)⁻¹) ^ (p - 1))
        atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum univ fun a _ => hsample a).mul_const (((1 - η)⁻¹) ^ (p - 1))
    have h2 : Tendsto (fun n => (2 : ℝ) ^ p * ((L n / ρ n) * ∏ a : Fin p, (‖τ n a‖ / ρ n)))
        atTop (𝓝 0) := by
      simpa using hprod.const_mul ((2 : ℝ) ^ p)
    simpa [B] using h1.add h2

/-! ## 3. Quotient-slope and transverse derivative identities (`R20` eq. (4)–(7), L149–186) -/

/-- Planar inner product `⟨e, u⟩ = e₁ u₁ + e₂ u₂` (`R20` L44). -/
def dot2 (e u : ℝ × ℝ) : ℝ := e.1 * u.1 + e.2 * u.2

/-- Quotient slope `F(e, u) = det2 e u / dot2 e u` (`R20` L44). -/
noncomputable def quotSlope (e u : ℝ × ℝ) : ℝ := det2 e u / dot2 e u

/-- Exact difference of quotient slopes relative to a unit vector `e` (`normSq2 e = 1`,
`R20` L180, `R21` L180): `F(e, u) - F(e, v₀) = det2 v₀ u / (dot2 e v₀ * dot2 e u)`. -/
lemma quotSlope_sub {e u v₀ : ℝ × ℝ} (he : normSq2 e = 1)
    (hu : dot2 e u ≠ 0) (hv : dot2 e v₀ ≠ 0) :
    quotSlope e u - quotSlope e v₀ = det2 v₀ u / (dot2 e v₀ * dot2 e u) := by
  unfold quotSlope
  rw [div_sub_div _ _ hu hv, mul_comm (dot2 e v₀) (dot2 e u)]
  congr 1
  calc det2 e u * dot2 e v₀ - dot2 e u * det2 e v₀
      = (e.1 ^ 2 + e.2 ^ 2) * (v₀.1 * u.2 - v₀.2 * u.1) := by
        unfold det2 dot2
        ring
    _ = normSq2 e * det2 v₀ u := rfl
    _ = det2 v₀ u := by rw [he, one_mul]

/-- Tangential model difference identity (`R20` Proof L183–185):
for unit `e`, `det2 N₀ Z' = 1`, and `r ≠ 0`,
`r⁻² * F(e, N₀ + H • Z') - r⁻² * F(e, N₀) = H / (dot2 e (r • N₀) * dot2 e (r • N₀ + (r * H) • Z'))`. -/
lemma tangential_quotSlope_diff {e N₀ Z' : ℝ × ℝ} {r H : ℝ}
    (he : normSq2 e = 1) (hdet : det2 N₀ Z' = 1) (hr : r ≠ 0)
    (h1 : dot2 e (N₀ + H • Z') ≠ 0) (h0 : dot2 e N₀ ≠ 0) :
    r⁻¹ ^ 2 * quotSlope e (N₀ + H • Z') - r⁻¹ ^ 2 * quotSlope e N₀ =
      H / (dot2 e (r • N₀) * dot2 e (r • N₀ + (r * H) • Z')) := by
  rw [← mul_sub, quotSlope_sub he h1 h0]
  have hnum : det2 N₀ (N₀ + H • Z') = H := by
    unfold det2 at hdet ⊢
    change N₀.1 * (N₀.2 + H * Z'.2) - N₀.2 * (N₀.1 + H * Z'.1) = H
    calc N₀.1 * (N₀.2 + H * Z'.2) - N₀.2 * (N₀.1 + H * Z'.1)
        = H * (N₀.1 * Z'.2 - N₀.2 * Z'.1) := by ring
      _ = H * 1 := by rw [hdet]
      _ = H := mul_one H
  have hd1 : dot2 e (r • N₀) = r * dot2 e N₀ := by
    unfold dot2
    change e.1 * (r * N₀.1) + e.2 * (r * N₀.2) = _
    ring
  have hd2 : dot2 e (r • N₀ + (r * H) • Z') = r * dot2 e (N₀ + H • Z') := by
    unfold dot2
    change e.1 * (r * N₀.1 + r * H * Z'.1) + e.2 * (r * N₀.2 + r * H * Z'.2) =
      r * (e.1 * (N₀.1 + H * Z'.1) + e.2 * (N₀.2 + H * Z'.2))
    ring
  rw [hnum, hd1, hd2]
  field_simp

/-- Directional derivative numerator of `quotSlope e` at `u` in direction `u'` (`R20` L150):
for unit `e`, `(det2 e u') * dot2 e u - (det2 e u) * dot2 e u' = det2 u u'`. -/
lemma quotSlope_deriv_num {e u u' : ℝ × ℝ} (he : normSq2 e = 1) :
    det2 e u' * dot2 e u - det2 e u * dot2 e u' = det2 u u' := by
  calc det2 e u' * dot2 e u - det2 e u * dot2 e u'
      = (e.1 ^ 2 + e.2 ^ 2) * (u.1 * u'.2 - u.2 * u'.1) := by
        unfold det2 dot2
        ring
    _ = normSq2 e * det2 u u' := rfl
    _ = det2 u u' := by rw [he, one_mul]

/-- **Transverse second-derivative determinant expansion (`R20` Proof L159–164):**
When `T.det = 1`, `N = matApp T D`, `X = matApp T Y`, `det2 X J = det2 N M₁`, and
`M₁ = N' - matApp T D'`, one has
`det2 (N + h • X) (J + h • M₁) =
  det2 N J + 2 * h * (det2 N N' - det2 D D') + h^2 * (det2 X N' - det2 Y D')`. -/
theorem transverse_det_expansion {T : Matrix (Fin 2) (Fin 2) ℝ}
    {D D' Y N N' X J M₁ : ℝ × ℝ} {h : ℝ}
    (hT : T.det = 1)
    (hN : N = matApp T D) (hX : X = matApp T Y)
    (hXJ : det2 X J = det2 N M₁) (hM₁ : M₁ = N' - matApp T D') :
    det2 (N + h • X) (J + h • M₁) =
      det2 N J + 2 * h * (det2 N N' - det2 D D') + h ^ 2 * (det2 X N' - det2 Y D') := by
  have hexp : det2 (N + h • X) (J + h • M₁) =
      det2 N J + h * (det2 N M₁ + det2 X J) + h ^ 2 * det2 X M₁ := by
    unfold det2
    change (N.1 + h * X.1) * (J.2 + h * M₁.2) - (N.2 + h * X.2) * (J.1 + h * M₁.1) = _
    ring
  have hNM₁ : det2 N M₁ = det2 N N' - det2 D D' := by
    rw [hM₁]
    have hsub_det : det2 N (N' - matApp T D') = det2 N N' - det2 N (matApp T D') := by
      unfold det2
      change N.1 * (N'.2 - (matApp T D').2) - N.2 * (N'.1 - (matApp T D').1) = _
      ring
    have hTD : det2 N (matApp T D') = det2 D D' := by
      rw [hN]
      have hdetM : det2 (matApp T D) (matApp T D') = T.det * det2 D D' := by
        rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
      rw [hdetM, hT, one_mul]
    rw [hsub_det, hTD]
  have hXM₁ : det2 X M₁ = det2 X N' - det2 Y D' := by
    rw [hM₁]
    have hsub_det : det2 X (N' - matApp T D') = det2 X N' - det2 X (matApp T D') := by
      unfold det2
      change X.1 * (N'.2 - (matApp T D').2) - X.2 * (N'.1 - (matApp T D').1) = _
      ring
    have hTY : det2 X (matApp T D') = det2 Y D' := by
      rw [hX]
      have hdetM : det2 (matApp T Y) (matApp T D') = T.det * det2 Y D' := by
        rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
      rw [hdetM, hT, one_mul]
    rw [hsub_det, hTY]
  rw [hexp, hXJ, hNM₁, hXM₁]
  ring

/-- **Simultaneous covector decomposition (`R20` eq. (7) lines 2–4):**
For any real linear covector `dQS : ℝ × ℝ →ₗ[ℝ] ℝ` and sample directions `v, w ∈ ℝ × ℝ`,
`dQS v = dQS w + dQS (v - w)`. -/
lemma covector_row_eq_col_add_transverse (dQS : ℝ × ℝ →ₗ[ℝ] ℝ) (v w : ℝ × ℝ) :
    dQS v = dQS w + dQS (v - w) := by
  rw [← map_add, add_sub_cancel]

end SmallParameterStandardMap
