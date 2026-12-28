module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

/-!
# R27 Step 3a (`R25` Part 1 Algebra & Measurability): Measurable Lagrange Interpolants

Self-contained polynomial algebra and Borel measurability helpers for `R25` Part 1 (*Elimination*),
without importing `SmallParameterStandardMap.Defs`:

1. **Degree-`≤ q` coefficient representation (`polyOfCoeffs`, `coeffsOfPoly`)**:
   Represents polynomials of degree `≤ q` by vectors `Fin (q + 1) → ℝ` and proves Borel
   measurability of `Lagrange.interpolate` coefficients, evaluations, and derivatives, together
   with the unconditional degree bound `natDegree_interpolate_le_uncond`.
2. **Deterministic `(q + 2) × (q + 2)` elimination and commuting Lagrange separation
   (`grid_elim_to_first_cols`, `grid_commuting_lagrange_sep`)**:
   Pointwise algebraic cores of `R25` Proof L87–93.
-/

namespace SmallParameterStandardMap.R27.Step3

open MeasureTheory Filter Set Finset Polynomial
open scoped Topology BigOperators

/-! ## 1. Coefficient representation & measurability of Lagrange interpolants -/

/-- Polynomial `∑_{k : Fin (q + 1)} c k * X ^ k.val` of degree `≤ q` from coefficients
`c : Fin (q + 1) → ℝ`. -/
noncomputable def polyOfCoeffs {q : ℕ} (c : Fin (q + 1) → ℝ) : Polynomial ℝ :=
  ∑ k : Fin (q + 1), Polynomial.C (c k) * Polynomial.X ^ k.val

/-- Extract the first `q + 1` coefficients `(P.coeff 0, ..., P.coeff q)` of `P : Polynomial ℝ`. -/
noncomputable def coeffsOfPoly (q : ℕ) (P : Polynomial ℝ) : Fin (q + 1) → ℝ :=
  fun k => P.coeff k.val

lemma natDegree_polyOfCoeffs_le {q : ℕ} (c : Fin (q + 1) → ℝ) :
    (polyOfCoeffs c).natDegree ≤ q := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le q, fun k _ => ?_⟩
  exact (Polynomial.natDegree_C_mul_X_pow_le (c k) k.val).trans (Nat.lt_succ_iff.mp k.isLt)

lemma polyOfCoeffs_coeffsOfPoly {q : ℕ} {P : Polynomial ℝ} (hP : P.natDegree ≤ q) :
    polyOfCoeffs (coeffsOfPoly q P) = P := by
  ext n
  simp only [polyOfCoeffs, coeffsOfPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n < q + 1
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro k _ hk
      have hne : n ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro k _
      have hne : n ≠ k.val := by omega
      simp [hne]

lemma eval_polyOfCoeffs {q : ℕ} (c : Fin (q + 1) → ℝ) (x : ℝ) :
    (polyOfCoeffs c).eval x = ∑ k : Fin (q + 1), c k * x ^ k.val := by
  simp [polyOfCoeffs, Polynomial.eval_finsetSum]

lemma measurable_eval_polyOfCoeffs {X : Type*} [MeasurableSpace X] {q : ℕ}
    {c : X → Fin (q + 1) → ℝ} {y : X → ℝ} (hc : Measurable c) (hy : Measurable y) :
    Measurable (fun x => (polyOfCoeffs (c x)).eval (y x)) := by
  simp only [eval_polyOfCoeffs]
  exact Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).comp hc).mul (hy.pow_const k.val)

lemma measurable_eval_deriv_polyOfCoeffs {X : Type*} [MeasurableSpace X] {q : ℕ}
    {c : X → Fin (q + 1) → ℝ} {y : X → ℝ} (hc : Measurable c) (hy : Measurable y) :
    Measurable (fun x => (Polynomial.derivative (polyOfCoeffs (c x))).eval (y x)) := by
  have heq : (fun x => (Polynomial.derivative (polyOfCoeffs (c x))).eval (y x)) =
      fun x => ∑ k : Fin (q + 1),
        c x k * (Polynomial.derivative ((Polynomial.X : Polynomial ℝ) ^ k.val)).eval (y x) := by
    ext x
    simp only [polyOfCoeffs, map_sum, Polynomial.eval_finsetSum, Polynomial.derivative_C_mul,
      Polynomial.eval_mul, Polynomial.eval_C]
  rw [heq]
  refine Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).comp hc).mul ?_
  have hder : (fun x => (Polynomial.derivative ((Polynomial.X : Polynomial ℝ) ^ k.val)).eval (y x)) =
      fun x => (k.val : ℝ) * (y x) ^ (k.val - 1) := by
    ext x
    rw [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [hder]
  exact measurable_const.mul (hy.pow_const (k.val - 1))

private lemma measurable_coeff_C {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : ∀ n, Measurable (fun x => (Polynomial.C (f x)).coeff n) := by
  intro n
  by_cases hn : n = 0
  · subst hn; simpa using hf
  · simp [Polynomial.coeff_C, hn]

private lemma measurable_coeff_mul {X : Type*} [MeasurableSpace X]
    {P Q : X → Polynomial ℝ}
    (hP : ∀ n, Measurable (fun x => (P x).coeff n))
    (hQ : ∀ n, Measurable (fun x => (Q x).coeff n)) :
    ∀ n, Measurable (fun x => (P x * Q x).coeff n) := by
  intro n
  simp only [Polynomial.coeff_mul]
  exact Finset.measurable_sum _ fun p _ => (hP p.1).mul (hQ p.2)

private lemma measurable_coeff_prod {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    {P : ι → X → Polynomial ℝ}
    (hP : ∀ i ∈ s, ∀ n, Measurable (fun x => (P i x).coeff n)) :
    ∀ n, Measurable (fun x => (∏ i ∈ s, P i x).coeff n) := by
  induction s using Finset.cons_induction with
  | empty => intro n; simp only [Finset.prod_empty]; exact measurable_const
  | cons a s has ih =>
      intro n
      simp only [Finset.prod_cons]
      exact measurable_coeff_mul (hP a (Finset.mem_cons_self a s))
        (ih fun i hi => hP i (Finset.mem_cons_of_mem hi)) n

private lemma measurable_coeff_sum {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    {P : ι → X → Polynomial ℝ}
    (hP : ∀ i ∈ s, ∀ n, Measurable (fun x => (P i x).coeff n)) :
    ∀ n, Measurable (fun x => (∑ i ∈ s, P i x).coeff n) := by
  intro n
  simp only [Polynomial.finsetSum_coeff]
  exact Finset.measurable_sum _ fun i hi => hP i hi n

/-- Unconditional degree bound `(Lagrange.interpolate univ v r).natDegree ≤ q` on `Fin (q + 1)`
(valid even when `v` has colliding nodes, since `basisDivisor a a = 0`). -/
lemma natDegree_interpolate_le_uncond {q : ℕ} (v r : Fin (q + 1) → ℝ) :
    (Lagrange.interpolate Finset.univ v r).natDegree ≤ q := by
  rw [Lagrange.interpolate_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le q, fun i _ => (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
  rw [Lagrange.basis]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ j ∈ Finset.univ.erase i, (Lagrange.basisDivisor (v i) (v j)).natDegree ≤ 1 :=
    fun j _ => (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le (v j))
  calc ∑ j ∈ Finset.univ.erase i, (Lagrange.basisDivisor (v i) (v j)).natDegree
      ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum h1
    _ = q := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- Every coefficient of `Lagrange.interpolate s (v x) (r x)` is jointly measurable whenever the
node and value coordinates are measurable. -/
lemma measurable_coeff_interpolate {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    (s : Finset ι) {v r : X → ι → ℝ}
    (hv : ∀ i ∈ s, Measurable (fun x => v x i))
    (hr : ∀ i ∈ s, Measurable (fun x => r x i)) :
    ∀ n, Measurable (fun x => (Lagrange.interpolate s (v x) (r x)).coeff n) := by
  simp only [Lagrange.interpolate_apply]
  refine measurable_coeff_sum s fun i hi => ?_
  refine measurable_coeff_mul (measurable_coeff_C (hr i hi)) ?_
  simp only [Lagrange.basis]
  refine measurable_coeff_prod (s.erase i) fun j hj => ?_
  have hj_mem : j ∈ s := (Finset.mem_erase.mp hj).2
  simp only [Lagrange.basisDivisor]
  refine measurable_coeff_mul (measurable_coeff_C (((hv i hi).sub (hv j hj_mem)).inv)) ?_
  intro n
  simp only [Polynomial.coeff_sub]
  exact measurable_const.sub (measurable_coeff_C (hv j hj_mem) n)

lemma measurable_eval_interpolate_fin {X : Type*} [MeasurableSpace X] {q : ℕ}
    {v r : X → Fin (q + 1) → ℝ} {y : X → ℝ}
    (hv : ∀ i, Measurable (fun x => v x i))
    (hr : ∀ i, Measurable (fun x => r x i))
    (hy : Measurable y) :
    Measurable (fun x => (Lagrange.interpolate Finset.univ (v x) (r x)).eval (y x)) := by
  have heq : (fun x => (Lagrange.interpolate Finset.univ (v x) (r x)).eval (y x)) =
      fun x => (polyOfCoeffs (coeffsOfPoly q
        (Lagrange.interpolate Finset.univ (v x) (r x)))).eval (y x) := by
    ext x
    rw [polyOfCoeffs_coeffsOfPoly (natDegree_interpolate_le_uncond (v x) (r x))]
  rw [heq]
  refine measurable_eval_polyOfCoeffs (measurable_pi_iff.mpr fun k => ?_) hy
  exact measurable_coeff_interpolate Finset.univ (fun i _ => hv i) (fun i _ => hr i) k.val

lemma measurable_eval_deriv_interpolate_fin {X : Type*} [MeasurableSpace X] {q : ℕ}
    {v r : X → Fin (q + 1) → ℝ} {y : X → ℝ}
    (hv : ∀ i, Measurable (fun x => v x i))
    (hr : ∀ i, Measurable (fun x => r x i))
    (hy : Measurable y) :
    Measurable (fun x =>
      (Polynomial.derivative (Lagrange.interpolate Finset.univ (v x) (r x))).eval (y x)) := by
  have heq : (fun x =>
        (Polynomial.derivative (Lagrange.interpolate Finset.univ (v x) (r x))).eval (y x)) =
      fun x => (Polynomial.derivative (polyOfCoeffs (coeffsOfPoly q
        (Lagrange.interpolate Finset.univ (v x) (r x))))).eval (y x) := by
    ext x
    rw [polyOfCoeffs_coeffsOfPoly (natDegree_interpolate_le_uncond (v x) (r x))]
  rw [heq]
  refine measurable_eval_deriv_polyOfCoeffs (measurable_pi_iff.mpr fun k => ?_) hy
  exact measurable_coeff_interpolate Finset.univ (fun i _ => hv i) (fun i _ => hr i) k.val

/-! ## 2. Lagrange annihilation and commuting interpolation algebra -/

/-- Leading-coefficient extraction weights `a_i = (∏_{l ≠ i} (s_i - s_l))⁻¹` on `q + 2` nodes. -/
noncomputable def lagrangeWeights (q : ℕ) (s : Fin (q + 2) → ℝ) (i : Fin (q + 2)) : ℝ :=
  (∏ l ∈ Finset.univ.erase i, (s i - s l))⁻¹

lemma measurable_lagrangeWeights {X : Type*} [MeasurableSpace X] (q : ℕ)
    {s : X → Fin (q + 2) → ℝ} (hs : ∀ i, Measurable (fun x => s x i)) (i : Fin (q + 2)) :
    Measurable (fun x => lagrangeWeights q (s x) i) :=
  (Finset.measurable_prod (Finset.univ.erase i) fun l _ => (hs i).sub (hs l)).inv

lemma lagrangeWeights_sum_eq_zero (q : ℕ) (s : Fin (q + 2) → ℝ)
    (hs : Function.Injective s) (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ q) :
    ∑ i : Fin (q + 2), lagrangeWeights q s i * Q.eval (s i) = 0 := by
  have hdeg : Q.degree < ↑(#(Finset.univ : Finset (Fin (q + 2)))) := by
    rw [Polynomial.degree_lt_iff_coeff_zero, Finset.card_univ, Fintype.card_fin]
    intro k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hinterp : Q = Lagrange.interpolate Finset.univ s (fun i => Q.eval (s i)) :=
    Lagrange.eq_interpolate hs.injOn hdeg
  have hcoeff0 : Q.coeff (q + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hQ)
  rw [hinterp, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff0
  rw [← hcoeff0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul]
  have hnat : (Lagrange.basis Finset.univ s i).natDegree = q + 1 := by
    rw [Lagrange.natDegree_basis hs.injOn (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hlead : (Lagrange.basis Finset.univ s i).coeff (q + 1) = lagrangeWeights q s i := by
    rw [← hnat, ← Polynomial.leadingCoeff, Lagrange.leadingCoeff_basis hs.injOn (Finset.mem_univ i)]
    rfl
  rw [hlead, mul_comm]

lemma interpolate_eq_self_of_le {q : ℕ} {v : Fin (q + 1) → ℝ}
    (hv : Function.Injective v) {P : Polynomial ℝ} (hP : P.natDegree ≤ q) :
    Lagrange.interpolate Finset.univ v (fun i => P.eval (v i)) = P := by
  refine (Lagrange.eq_interpolate hv.injOn ?_).symm
  rw [Polynomial.degree_lt_iff_coeff_zero, Finset.card_univ, Fintype.card_fin]
  intro k hk
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Pointwise deterministic elimination on a `(q + 2) × (q + 2)` grid (`R25` Proof L87–88):
if `s` is injective and `t` is injective on its first `q + 1` nodes, any degree-`≤ q` polynomial
witness forces the `lagrangeWeights`-weighted column sums to equal `P_interp(t_j)` and
`P_interp'(t_j)` for the unique degree-`≤ q` interpolant `P_interp` on the first `q + 1` columns. -/
lemma grid_elim_to_first_cols (q : ℕ)
    (s t : Fin (q + 2) → ℝ)
    (hs : Function.Injective s)
    (ht : Function.Injective (fun k : Fin (q + 1) => t k.castSucc))
    (H₀ H₁ : Fin (q + 2) → Fin (q + 2) → ℝ)
    (p_poly q_poly L_poly : Fin (q + 2) → Polynomial ℝ)
    (hdeg : ∀ i, (p_poly i).natDegree ≤ q ∧ (q_poly i).natDegree ≤ q ∧ (L_poly i).natDegree ≤ q)
    (hval : ∀ i j : Fin (q + 2), H₀ i j = (q_poly j).eval (s i) - (p_poly i).eval (t j))
    (hdag : ∀ i j : Fin (q + 2),
      H₁ i j = (Polynomial.derivative (q_poly j)).eval (s i) +
        (L_poly j).eval (s i) - (Polynomial.derivative (p_poly i)).eval (t j)) :
    let a := lagrangeWeights q s
    let P_interp := Lagrange.interpolate Finset.univ (fun k : Fin (q + 1) => t k.castSucc)
      (fun k : Fin (q + 1) => ∑ i : Fin (q + 2), a i * H₀ i k.castSucc)
    (∀ j : Fin (q + 2), ∑ i : Fin (q + 2), a i * H₀ i j = P_interp.eval (t j)) ∧
      (∀ j : Fin (q + 2),
        ∑ i : Fin (q + 2), a i * H₁ i j = (Polynomial.derivative P_interp).eval (t j)) := by
  intro a P_interp
  let P : Polynomial ℝ := -∑ i : Fin (q + 2), Polynomial.C (a i) * p_poly i
  have hP_deg : P.natDegree ≤ q := by
    dsimp [P]
    rw [Polynomial.natDegree_neg]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le q, fun i _ => (Polynomial.natDegree_C_mul_le _ _).trans (hdeg i).1⟩
  have hval_P : ∀ j : Fin (q + 2), ∑ i : Fin (q + 2), a i * H₀ i j = P.eval (t j) := by
    intro j
    have hkill := lagrangeWeights_sum_eq_zero q s hs (q_poly j) (hdeg j).2.1
    calc ∑ i : Fin (q + 2), a i * H₀ i j
        = (∑ i : Fin (q + 2), a i * (q_poly j).eval (s i)) -
            ∑ i : Fin (q + 2), a i * (p_poly i).eval (t j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [hval i j]; ring
      _ = -∑ i : Fin (q + 2), a i * (p_poly i).eval (t j) := by rw [hkill, zero_sub]
      _ = P.eval (t j) := by simp [P, Polynomial.eval_finsetSum]
  have hdag_P : ∀ j : Fin (q + 2),
      ∑ i : Fin (q + 2), a i * H₁ i j = (Polynomial.derivative P).eval (t j) := by
    intro j
    have hQ'_deg : (Polynomial.derivative (q_poly j)).natDegree ≤ q :=
      ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (hdeg j).2.1
    have hkill1 := lagrangeWeights_sum_eq_zero q s hs (Polynomial.derivative (q_poly j)) hQ'_deg
    have hkill2 := lagrangeWeights_sum_eq_zero q s hs (L_poly j) (hdeg j).2.2
    calc ∑ i : Fin (q + 2), a i * H₁ i j
        = ((∑ i : Fin (q + 2), a i * (Polynomial.derivative (q_poly j)).eval (s i)) +
            ∑ i : Fin (q + 2), a i * (L_poly j).eval (s i)) -
            ∑ i : Fin (q + 2), a i * (Polynomial.derivative (p_poly i)).eval (t j) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [hdag i j]; ring
      _ = -∑ i : Fin (q + 2), a i * (Polynomial.derivative (p_poly i)).eval (t j) := by
          rw [hkill1, hkill2, add_zero, zero_sub]
      _ = (Polynomial.derivative P).eval (t j) := by
          dsimp [P]
          rw [map_neg, map_sum, Polynomial.eval_neg, Polynomial.eval_finsetSum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  have hP_eq : P_interp = P := by
    dsimp [P_interp]
    have hfun : (fun k : Fin (q + 1) => ∑ i : Fin (q + 2), a i * H₀ i k.castSucc) =
        fun k : Fin (q + 1) => P.eval (t k.castSucc) := funext fun k => hval_P k.castSucc
    rw [hfun]
    exact interpolate_eq_self_of_le ht hP_deg
  rw [hP_eq]
  exact ⟨hval_P, hdag_P⟩

/-- Pointwise deterministic tensor separation `(1 - I_s)(1 - I_t) H₀ = 0` (`R25` Proof L89–93). -/
lemma grid_commuting_lagrange_sep (q : ℕ)
    (s_ref t_ref : Fin (q + 1) → ℝ)
    (hs_ref : Function.Injective s_ref) (ht_ref : Function.Injective t_ref)
    (F_ref_row F_ref_col : Fin (q + 1) → ℝ → ℝ)
    (s t : ℝ) (F_A F_B : ℝ → ℝ)
    (p_ref q_ref : Fin (q + 1) → Polynomial ℝ)
    (p_fresh q_fresh : Polynomial ℝ)
    (hp_ref : ∀ i, (p_ref i).natDegree ≤ q) (hq_ref : ∀ j, (q_ref j).natDegree ≤ q)
    (hp_fresh : p_fresh.natDegree ≤ q) (hq_fresh : q_fresh.natDegree ≤ q)
    (h_rr : ∀ i j : Fin (q + 1),
      F_ref_row i (t_ref j) - F_ref_col j (s_ref i) =
        (q_ref j).eval (s_ref i) - (p_ref i).eval (t_ref j))
    (h_rf : ∀ i : Fin (q + 1),
      F_ref_row i t - F_B (s_ref i) = q_fresh.eval (s_ref i) - (p_ref i).eval t)
    (h_fr : ∀ j : Fin (q + 1),
      F_A (t_ref j) - F_ref_col j s = (q_ref j).eval s - p_fresh.eval (t_ref j))
    (h_ff : F_A t - F_B s = q_fresh.eval s - p_fresh.eval t) :
    let Q_b : Polynomial ℝ :=
      Lagrange.interpolate Finset.univ s_ref (fun i => F_ref_row i t - F_B (s_ref i))
    let p_r : Polynomial ℝ :=
      -Lagrange.interpolate Finset.univ t_ref (fun j => F_A (t_ref j) - F_ref_col j s) +
        Lagrange.interpolate Finset.univ t_ref (fun j =>
          (Lagrange.interpolate Finset.univ s_ref
            (fun i => F_ref_row i (t_ref j) - F_ref_col j (s_ref i))).eval s)
    F_A t + p_r.eval t = F_B s + Q_b.eval s := by
  intro Q_b p_r
  have hQb_eq : Q_b = q_fresh - Lagrange.interpolate Finset.univ s_ref
      (fun i => (p_ref i).eval t) := by
    dsimp [Q_b]
    have hfun : (fun i => F_ref_row i t - F_B (s_ref i)) =
        (fun i => q_fresh.eval (s_ref i)) - (fun i => (p_ref i).eval t) := funext h_rf
    rw [hfun, map_sub, interpolate_eq_self_of_le hs_ref hq_fresh]
  have hIt1_eq : Lagrange.interpolate Finset.univ t_ref
      (fun j => F_A (t_ref j) - F_ref_col j s) =
      Lagrange.interpolate Finset.univ t_ref (fun j => (q_ref j).eval s) - p_fresh := by
    have hfun : (fun j => F_A (t_ref j) - F_ref_col j s) =
        (fun j => (q_ref j).eval s) - (fun j => p_fresh.eval (t_ref j)) := funext h_fr
    rw [hfun, map_sub, interpolate_eq_self_of_le ht_ref hp_fresh]
  have hIs_inner : ∀ j : Fin (q + 1),
      (Lagrange.interpolate Finset.univ s_ref
        (fun i => F_ref_row i (t_ref j) - F_ref_col j (s_ref i))).eval s =
      (q_ref j).eval s -
        (Lagrange.interpolate Finset.univ s_ref (fun i => (p_ref i).eval (t_ref j))).eval s := by
    intro j
    have hfun : (fun i => F_ref_row i (t_ref j) - F_ref_col j (s_ref i)) =
        (fun i => (q_ref j).eval (s_ref i)) - (fun i => (p_ref i).eval (t_ref j)) :=
      funext fun i => h_rr i j
    rw [hfun, map_sub, interpolate_eq_self_of_le hs_ref (hq_ref j), eval_sub]
  have hcomm :
      (Lagrange.interpolate Finset.univ t_ref (fun j =>
        (Lagrange.interpolate Finset.univ s_ref (fun i => (p_ref i).eval (t_ref j))).eval s)).eval t =
      (Lagrange.interpolate Finset.univ s_ref (fun i => (p_ref i).eval t)).eval s := by
    have h1 : ∀ j : Fin (q + 1),
        (Lagrange.interpolate Finset.univ s_ref (fun i => (p_ref i).eval (t_ref j))).eval s =
        ∑ i : Fin (q + 1), (p_ref i).eval (t_ref j) * (Lagrange.basis Finset.univ s_ref i).eval s :=
      fun j => by simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    have hfun_eq : (fun j =>
        (Lagrange.interpolate Finset.univ s_ref (fun i => (p_ref i).eval (t_ref j))).eval s) =
        ∑ i : Fin (q + 1), ((Lagrange.basis Finset.univ s_ref i).eval s) •
          (fun j => (p_ref i).eval (t_ref j)) := by
      funext j
      rw [h1 j, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hfun_eq, map_sum, Polynomial.eval_finsetSum, Lagrange.interpolate_apply,
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, interpolate_eq_self_of_le ht_ref (hp_ref i),
      Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  have hIt2_eval :
      (Lagrange.interpolate Finset.univ t_ref (fun j =>
        (Lagrange.interpolate Finset.univ s_ref
          (fun i => F_ref_row i (t_ref j) - F_ref_col j (s_ref i))).eval s)).eval t =
      (Lagrange.interpolate Finset.univ t_ref (fun j => (q_ref j).eval s)).eval t -
        (Lagrange.interpolate Finset.univ s_ref (fun i => (p_ref i).eval t)).eval s := by
    have hfun : (fun j => (Lagrange.interpolate Finset.univ s_ref
        (fun i => F_ref_row i (t_ref j) - F_ref_col j (s_ref i))).eval s) =
        (fun j => (q_ref j).eval s) -
          (fun j => (Lagrange.interpolate Finset.univ s_ref
            (fun i => (p_ref i).eval (t_ref j))).eval s) := funext hIs_inner
    rw [hfun, map_sub, eval_sub, hcomm]
  have hpr_eval : p_r.eval t =
      p_fresh.eval t -
        (Lagrange.interpolate Finset.univ s_ref (fun i => (p_ref i).eval t)).eval s := by
    dsimp [p_r]
    rw [eval_add, eval_neg, hIt1_eq, eval_sub, hIt2_eval]
    ring
  have hQb_eval : Q_b.eval s =
      q_fresh.eval s -
        (Lagrange.interpolate Finset.univ s_ref (fun i => (p_ref i).eval t)).eval s := by
    rw [hQb_eq, eval_sub]
  linarith [h_ff, hpr_eval, hQb_eval]

end SmallParameterStandardMap.R27.Step3
