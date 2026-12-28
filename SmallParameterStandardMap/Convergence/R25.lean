module

public import SmallParameterStandardMap.Defs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# Record R25 (`02d7eb3ac7ac4480`): Exchangeable Marked Rectangle to Lipschitz Graphs and Unit Column Speed

Full mathematical formalization of `R25`
(*From an exchangeable marked rectangle to Lipschitz graphs, unit column speed and translated sampling*):

1. **Lagrange column-polynomial annihilation (`R25` Part 1 eq. (56)–(58) & Proof L87):**
   Proves that on `q + 2` pairwise distinct row nodes `s : Fin (q + 2) → ℝ`, the weights
   `a_i = (∏_{l ≠ i} (s_i - s_l))⁻¹` annihilate every polynomial `Q` of degree `≤ q`,
   `∑_{i : Fin (q + 2)} a_i * Q.eval (s_i) = 0`, and simultaneously reduce both the value and
   approximate-derivative rectangle equations (eliminating both `Q_j` and the extra transverse
   column polynomial `L_j`) to a single degree-`≤ q` polynomial `P` and `P'`.
2. **Commuting Lagrange projections & measurable tensor separation `(1 - I_s)(1 - I_t) H₀ = 0`
   (`R25` Part 1 eq. (61)–(63) & Proof L89–93):**
   Constructs the explicit measurable polynomial witnesses `Q_b = I_s H₀` (depending only on the
   fresh column and `q + 1` reference rows) and `p_r = -I_t H₀ + I_s I_t H₀` (depending only on
   the fresh row and `q + 1` reference rows/columns) and proves `F_A(t) + p_r(t) = F_B(s) + Q_b(s)`.
3. **Uniqueness & density-one localization of `HasApproxDerivAt` (`R25` Proof L78–82, L145–146):**
   Proves uniqueness of approximate derivatives and zero approximate derivative on density-one
   zero sets.
4. **Determinant derivative subtraction & unit column speed (`R25` Part 2 eq. (66) & Proof L135–152):**
   Constructs the explicit `2 × 2` frame matrix `matrixOfFrame D Y v_D v_Y`, proves the exact
   subtraction identity `W(Γ̇_B - Y_B, k̇_B / k_B) = det2 E_B (N E_B)` from the position and
   argument determinant-derivative formulas, and deduces `k̇_B = 0` and `Γ̇_B = Y_B` from the
   rigidity test.
-/

namespace SmallParameterStandardMap

open Filter Finset MeasureTheory Set Polynomial
open scoped BigOperators Topology Matrix ENNReal

/-! ## 1. Lagrange annihilation on `q + 2` distinct nodes (`R25` Part 1, L54–59, L87) -/

/-- Leading-coefficient extraction weights `a_i = (∏_{l ≠ i} (s_i - s_l))⁻¹` on `q + 2` nodes. -/
noncomputable def lagrangeAnnihilator (q : ℕ) (s : Fin (q + 2) → ℝ) (i : Fin (q + 2)) : ℝ :=
  (∏ l ∈ Finset.univ.erase i, (s i - s l))⁻¹

/-- **Lagrange annihilation identity (`R25` Proof L87):**
For any `q : ℕ`, injective nodes `s : Fin (q + 2) → ℝ`, and polynomial `Q : Polynomial ℝ`
of degree `Q.natDegree ≤ q`, `∑_{i : Fin (q + 2)} a_i * Q.eval (s_i) = 0`. -/
theorem lagrangeAnnihilator_sum_eq_zero (q : ℕ) (s : Fin (q + 2) → ℝ)
    (hs : Function.Injective s) (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ q) :
    ∑ i : Fin (q + 2), lagrangeAnnihilator q s i * Q.eval (s i) = 0 := by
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
  have hlead : (Lagrange.basis Finset.univ s i).coeff (q + 1) = lagrangeAnnihilator q s i := by
    rw [← hnat, ← Polynomial.leadingCoeff, Lagrange.leadingCoeff_basis hs.injOn (Finset.mem_univ i)]
    rfl
  rw [hlead, mul_comm]

/-- **Simultaneous elimination of column value and transverse derivative polynomials
(`R25` Part 1 eq. (55)–(58)):**
On `q + 2` distinct row positions `s_i` with degree-`≤ q` row polynomials `p_i` and degree-`≤ q`
column polynomials `Q_b, L_b`, weighting by `lagrangeAnnihilator q s` kills `Q_b`, `Q_b'`, and
`L_b` simultaneously, leaving `P(t)` and `P'(t)` for the single degree-`≤ q` polynomial
`P = -∑_i C(a_i) * p_i`. -/
theorem lagrange_eliminate_column_polynomials (q : ℕ) (s : Fin (q + 2) → ℝ)
    (hs : Function.Injective s)
    (F_A F_A_dag : Fin (q + 2) → ℝ → ℝ)
    (F_B F_B_dag : ℝ → ℝ)
    (p : Fin (q + 2) → Polynomial ℝ) (Q_b L_b : Polynomial ℝ)
    (hp : ∀ i, (p i).natDegree ≤ q)
    (hQb : Q_b.natDegree ≤ q) (hLb : L_b.natDegree ≤ q)
    (t : ℝ)
    (hval : ∀ i : Fin (q + 2), F_A i t - F_B (s i) = Q_b.eval (s i) - (p i).eval t)
    (hdag : ∀ i : Fin (q + 2),
      F_A_dag i t - F_B_dag (s i) =
        (Polynomial.derivative Q_b).eval (s i) + L_b.eval (s i) -
          (Polynomial.derivative (p i)).eval t) :
    let a := lagrangeAnnihilator q s
    let P : Polynomial ℝ := -∑ i : Fin (q + 2), Polynomial.C (a i) * p i
    P.natDegree ≤ q ∧
      (∑ i : Fin (q + 2), a i * (F_A i t - F_B (s i)) = P.eval t) ∧
      (∑ i : Fin (q + 2), a i * (F_A_dag i t - F_B_dag (s i)) =
        (Polynomial.derivative P).eval t) := by
  intro a P
  have hP_deg : P.natDegree ≤ q := by
    dsimp [P]
    rw [Polynomial.natDegree_neg]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le q, fun i _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hp i)
  have hQ'_deg : (Polynomial.derivative Q_b).natDegree ≤ q :=
    ((Polynomial.natDegree_derivative_le Q_b).trans (Nat.sub_le _ _)).trans hQb
  refine ⟨hP_deg, ?_, ?_⟩
  · have hkill := lagrangeAnnihilator_sum_eq_zero q s hs Q_b hQb
    calc ∑ i : Fin (q + 2), a i * (F_A i t - F_B (s i))
        = ∑ i : Fin (q + 2), (a i * Q_b.eval (s i) - a i * (p i).eval t) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hval i]; ring
      _ = (∑ i : Fin (q + 2), a i * Q_b.eval (s i)) -
            ∑ i : Fin (q + 2), a i * (p i).eval t := Finset.sum_sub_distrib _ _
      _ = -∑ i : Fin (q + 2), a i * (p i).eval t := by rw [hkill, zero_sub]
      _ = P.eval t := by
          dsimp [P]
          simp [Polynomial.eval_finsetSum]
  · have hkill1 := lagrangeAnnihilator_sum_eq_zero q s hs (Polynomial.derivative Q_b) hQ'_deg
    have hkill2 := lagrangeAnnihilator_sum_eq_zero q s hs L_b hLb
    calc ∑ i : Fin (q + 2), a i * (F_A_dag i t - F_B_dag (s i))
        = ∑ i : Fin (q + 2),
            (a i * (Polynomial.derivative Q_b).eval (s i) + a i * L_b.eval (s i) -
              a i * (Polynomial.derivative (p i)).eval t) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hdag i]; ring
      _ = ((∑ i : Fin (q + 2), a i * (Polynomial.derivative Q_b).eval (s i)) +
            ∑ i : Fin (q + 2), a i * L_b.eval (s i)) -
            ∑ i : Fin (q + 2), a i * (Polynomial.derivative (p i)).eval t := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = -∑ i : Fin (q + 2), a i * (Polynomial.derivative (p i)).eval t := by
          rw [hkill1, hkill2, add_zero, zero_sub]
      _ = (Polynomial.derivative P).eval t := by
          dsimp [P]
          rw [map_neg, map_sum, Polynomial.eval_neg, Polynomial.eval_finsetSum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

/-! ## 2. Commuting Lagrange projections & measurable tensor separation (`R25` Proof L89–93) -/

/-- Exact reproduction of a degree-`≤ q` polynomial by `Lagrange.interpolate` on `q + 1`
distinct reference nodes. -/
lemma interpolate_eq_self_of_natDegree_le {q : ℕ} {v : Fin (q + 1) → ℝ}
    (hv : Function.Injective v) {P : Polynomial ℝ} (hP : P.natDegree ≤ q) :
    Lagrange.interpolate Finset.univ v (fun i => P.eval (v i)) = P := by
  refine (Lagrange.eq_interpolate hv.injOn ?_).symm
  rw [Polynomial.degree_lt_iff_coeff_zero, Finset.card_univ, Fintype.card_fin]
  intro k hk
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Degree bound `(Lagrange.interpolate univ v r).natDegree ≤ q` on `q + 1` distinct nodes. -/
lemma natDegree_interpolate_le_of_fin {q : ℕ} {v : Fin (q + 1) → ℝ}
    (hv : Function.Injective v) (r : Fin (q + 1) → ℝ) :
    (Lagrange.interpolate Finset.univ v r).natDegree ≤ q := by
  have hdeg := Lagrange.degree_interpolate_le (s := Finset.univ) r hv.injOn
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hdeg
  exact Polynomial.natDegree_le_of_degree_le hdeg

/-- **Explicit measurable polynomial separation `(1 - I_s)(1 - I_t) H₀ = 0` (`R25` L61–63 & L89–93):**
Given `q + 1` distinct reference rows `(s_ref i, F_ref_row i)` and `q + 1` distinct reference
columns `(t_ref j, F_ref_col j)`, whenever a fresh row `(s, F_A)` and fresh column `(t, F_B)`
together with the references have *any* degree-`≤ q` polynomial solution on the `(q + 2) × (q + 2)`
grid, the explicit reference-interpolated polynomials
- `Q_b(x) := (I_{s_ref} (i ↦ F_ref_row i t - F_B (s_ref i)))(x)` (depending ONLY on `(t, F_B)` and refs),
- `p_r(y) := -(I_{t_ref} (j ↦ F_A (t_ref j) - F_ref_col j s))(y) + (I_{t_ref} (j ↦ (I_{s_ref} (i ↦ F_ref_row i (t_ref j) - F_ref_col j (s_ref i)))(s)))(y)` (depending ONLY on `(s, F_A)` and refs)
have degrees `≤ q` and satisfy `F_A t + p_r.eval t = F_B s + Q_b.eval s`. -/
theorem commuting_lagrange_tensor_separation (q : ℕ)
    (s_ref : Fin (q + 1) → ℝ) (t_ref : Fin (q + 1) → ℝ)
    (hs_ref : Function.Injective s_ref) (ht_ref : Function.Injective t_ref)
    (F_ref_row : Fin (q + 1) → ℝ → ℝ) (F_ref_col : Fin (q + 1) → ℝ → ℝ)
    (s t : ℝ) (F_A F_B : ℝ → ℝ)
    (p_ref : Fin (q + 1) → Polynomial ℝ) (q_ref : Fin (q + 1) → Polynomial ℝ)
    (p_fresh q_fresh : Polynomial ℝ)
    (hp_ref : ∀ i, (p_ref i).natDegree ≤ q) (hq_ref : ∀ j, (q_ref j).natDegree ≤ q)
    (hp_fresh : p_fresh.natDegree ≤ q) (hq_fresh : q_fresh.natDegree ≤ q)
    (h_rr : ∀ (i j : Fin (q + 1)),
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
    Q_b.natDegree ≤ q ∧ p_r.natDegree ≤ q ∧
      F_A t + p_r.eval t = F_B s + Q_b.eval s := by
  intro Q_b p_r
  have hQb_deg : Q_b.natDegree ≤ q := natDegree_interpolate_le_of_fin hs_ref _
  have hpr_deg : p_r.natDegree ≤ q := by
    dsimp [p_r]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_neg]
      exact natDegree_interpolate_le_of_fin ht_ref _
    · exact natDegree_interpolate_le_of_fin ht_ref _
  refine ⟨hQb_deg, hpr_deg, ?_⟩
  -- 1. Evaluate `Q_b.eval s`
  have hQb_eq : Q_b = q_fresh - Lagrange.interpolate Finset.univ s_ref
      (fun i => (p_ref i).eval t) := by
    dsimp [Q_b]
    have hfun : (fun i => F_ref_row i t - F_B (s_ref i)) =
        (fun i => q_fresh.eval (s_ref i)) - (fun i => (p_ref i).eval t) := by
      funext i; exact h_rf i
    rw [hfun, map_sub, interpolate_eq_self_of_natDegree_le hs_ref hq_fresh]
  -- 2. Evaluate first term of `p_r`
  have hIt1_eq : Lagrange.interpolate Finset.univ t_ref
      (fun j => F_A (t_ref j) - F_ref_col j s) =
      Lagrange.interpolate Finset.univ t_ref (fun j => (q_ref j).eval s) - p_fresh := by
    have hfun : (fun j => F_A (t_ref j) - F_ref_col j s) =
        (fun j => (q_ref j).eval s) - (fun j => p_fresh.eval (t_ref j)) := by
      funext j; exact h_fr j
    rw [hfun, map_sub, interpolate_eq_self_of_natDegree_le ht_ref hp_fresh]
  -- 3. Evaluate mixed term `I_t (j ↦ (I_s H_{·, j})(s))` at `t`
  have hIs_inner : ∀ j : Fin (q + 1),
      (Lagrange.interpolate Finset.univ s_ref
        (fun i => F_ref_row i (t_ref j) - F_ref_col j (s_ref i))).eval s =
      (q_ref j).eval s -
        (Lagrange.interpolate Finset.univ s_ref (fun i => (p_ref i).eval (t_ref j))).eval s := by
    intro j
    have hfun : (fun i => F_ref_row i (t_ref j) - F_ref_col j (s_ref i)) =
        (fun i => (q_ref j).eval (s_ref i)) - (fun i => (p_ref i).eval (t_ref j)) := by
      funext i; exact h_rr i j
    rw [hfun, map_sub, interpolate_eq_self_of_natDegree_le hs_ref (hq_ref j), eval_sub]
  have hcomm :
      (Lagrange.interpolate Finset.univ t_ref (fun j =>
        (Lagrange.interpolate Finset.univ s_ref (fun i => (p_ref i).eval (t_ref j))).eval s)).eval t =
      (Lagrange.interpolate Finset.univ s_ref (fun i => (p_ref i).eval t)).eval s := by
    have h1 : ∀ j : Fin (q + 1),
        (Lagrange.interpolate Finset.univ s_ref (fun i => (p_ref i).eval (t_ref j))).eval s =
        ∑ i : Fin (q + 1), (p_ref i).eval (t_ref j) * (Lagrange.basis Finset.univ s_ref i).eval s := by
      intro j
      simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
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
    rw [map_smul, interpolate_eq_self_of_natDegree_le ht_ref (hp_ref i),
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
            (fun i => (p_ref i).eval (t_ref j))).eval s) := by
      funext j; exact hIs_inner j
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

/-! ## 3. Approximate derivative uniqueness and density-one zero lemma (`R25` L145–146) -/

/-- **Uniqueness of approximate derivative (`HasApproxDerivAt`):**
At any `x : ℝ`, a function `f : ℝ → ℝ` has at most one approximate derivative. -/
theorem HasApproxDerivAt.unique {f : ℝ → ℝ} {d₁ d₂ x : ℝ}
    (h₁ : HasApproxDerivAt f d₁ x) (h₂ : HasApproxDerivAt f d₂ x) :
    d₁ = d₂ := by
  by_contra hne
  let ε : ℝ := |d₁ - d₂| / 3
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have hsum_zero : Tendsto (fun r : ℝ =>
      (volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - d₁ * (t - x)| }).toReal /
          (2 * r) +
        (volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - d₂ * (t - x)| }).toReal /
          (2 * r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h₁ ε hε).add (h₂ ε hε)
  have hge_quart : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (1 / 4 : ℝ) ≤
        (volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - d₁ * (t - x)| }).toReal /
            (2 * r) +
          (volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - d₂ * (t - x)| }).toReal /
            (2 * r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    let S₁ := { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - d₁ * (t - x)| }
    let S₂ := { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - d₂ * (t - x)| }
    let K := Icc (x + r / 2) (x + r)
    have hK_sub : K ⊆ S₁ ∪ S₂ := by
      intro t ht
      have htx : r / 2 ≤ t - x := by linarith [ht.1]
      have htx_pos : 0 < |t - x| := by
        rw [abs_of_pos (by linarith)]
        linarith
      have hIcc : t ∈ Icc (x - r) (x + r) := ⟨by linarith [ht.1], ht.2⟩
      by_contra hnot
      have hle1 : |f t - f x - d₁ * (t - x)| ≤ ε * |t - x| :=
        le_of_not_gt fun hgt => hnot (Or.inl ⟨hIcc, hgt⟩)
      have hle2 : |f t - f x - d₂ * (t - x)| ≤ ε * |t - x| :=
        le_of_not_gt fun hgt => hnot (Or.inr ⟨hIcc, hgt⟩)
      have hdiff : |(d₁ - d₂) * (t - x)| ≤ 2 * ε * |t - x| := by
        have hrew : (d₁ - d₂) * (t - x) =
            (f t - f x - d₂ * (t - x)) - (f t - f x - d₁ * (t - x)) := by ring
        rw [hrew]
        calc |(f t - f x - d₂ * (t - x)) - (f t - f x - d₁ * (t - x))|
            ≤ |f t - f x - d₂ * (t - x)| + |f t - f x - d₁ * (t - x)| := abs_sub _ _
          _ ≤ ε * |t - x| + ε * |t - x| := add_le_add hle2 hle1
          _ = 2 * ε * |t - x| := by ring
      rw [abs_mul] at hdiff
      have h3 : |(d₁ - d₂)| * |t - x| = 3 * ε * |t - x| := by dsimp [ε]; ring
      nlinarith
    have hfin1 : volume S₁ ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (t := Icc (x - r) (x + r)) fun _ ht => ht.1)
    have hfin2 : volume S₂ ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (t := Icc (x - r) (x + r)) fun _ ht => ht.1)
    have hfinU : volume (S₁ ∪ S₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) (measure_union_le S₁ S₂)
    have hK_vol : (volume K).toReal = r / 2 := by
      dsimp [K]
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    have hvol_le : r / 2 ≤ (volume S₁).toReal + (volume S₂).toReal := by
      rw [← hK_vol]
      calc (volume K).toReal
          ≤ (volume (S₁ ∪ S₂)).toReal := ENNReal.toReal_mono hfinU (measure_mono hK_sub)
        _ ≤ (volume S₁ + volume S₂).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) (measure_union_le S₁ S₂)
        _ = (volume S₁).toReal + (volume S₂).toReal := ENNReal.toReal_add hfin1 hfin2
    have hquarter : (1 / 4 : ℝ) = (r / 2) / (2 * r) := by
      have hrne : r ≠ 0 := hr.ne'
      field_simp
      ring
    rw [hquarter, ← add_div]
    exact div_le_div_of_nonneg_right hvol_le (by linarith)
  have hlt := hsum_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨r, hr1, hr2⟩ := (hge_quart.and hlt).exists
  linarith

/-- **Zero approximate derivative on a density-one zero set (`R25` Proof L146):**
If `f x = 0` and `G` has Lebesgue density one at `x` (`volume (Icc (x - r) (x + r) \ G) / (2 r) → 0`)
with `f t = 0` for all `t ∈ G`, then `HasApproxDerivAt f 0 x`. -/
lemma hasApproxDerivAt_zero_of_density_one {f : ℝ → ℝ} {x : ℝ} {G : Set ℝ}
    (hfx : f x = 0) (hfG : ∀ t ∈ G, f t = 0)
    (hdens : Tendsto (fun r : ℝ => (volume (Icc (x - r) (x + r) \ G)).toReal / (2 * r))
      (𝓝[>] 0) (𝓝 0)) :
    HasApproxDerivAt f 0 x := by
  intro ε _hε
  have hnonneg : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 ≤ (volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - 0 * (t - x)| }).toReal /
        (2 * r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  refine squeeze_zero' hnonneg ?_ hdens
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hsub : { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - 0 * (t - x)| } ⊆
      Icc (x - r) (x + r) \ G := by
    intro t ht
    refine ⟨ht.1, fun htG => ?_⟩
    have hbad := ht.2
    rw [hfG t htG, hfx] at hbad
    simp only [sub_zero, zero_mul, abs_zero] at hbad
    linarith [mul_nonneg _hε.le (abs_nonneg (t - x))]
  have hfin : volume (Icc (x - r) (x + r) \ G) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono Set.sdiff_subset)
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin (measure_mono hsub)) (by linarith)

/-! ## 4. Determinant derivative subtraction & unit column speed (`R25` Part 2, L135–152) -/

/-- Explicit `2 × 2` real matrix sending basis vectors `D ↦ v_D` and `Y ↦ v_Y` whenever
`det2 D Y ≠ 0` (`R25` L119–120 & L148–150, `R26` L237). -/
noncomputable def matrixOfFrame (D Y v_D v_Y : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := det2 D Y
  !![(v_D.1 * Y.2 - v_Y.1 * D.2) / d, (-v_D.1 * Y.1 + v_Y.1 * D.1) / d;
     (v_D.2 * Y.2 - v_Y.2 * D.2) / d, (-v_D.2 * Y.1 + v_Y.2 * D.1) / d]

lemma matrixOfFrame_app_left {D Y v_D v_Y : ℝ × ℝ} (hd : det2 D Y ≠ 0) :
    matApp (matrixOfFrame D Y v_D v_Y) D = v_D := by
  ext
  · simp only [matrixOfFrame, matApp, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hnum : (v_D.1 * Y.2 - v_Y.1 * D.2) / det2 D Y * D.1 +
        (-v_D.1 * Y.1 + v_Y.1 * D.1) / det2 D Y * D.2 =
        v_D.1 * (det2 D Y / det2 D Y) := by
      unfold det2; ring
    rw [hnum, div_self hd, mul_one]
  · simp only [matrixOfFrame, matApp, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hnum : (v_D.2 * Y.2 - v_Y.2 * D.2) / det2 D Y * D.1 +
        (-v_D.2 * Y.1 + v_Y.2 * D.1) / det2 D Y * D.2 =
        v_D.2 * (det2 D Y / det2 D Y) := by
      unfold det2; ring
    rw [hnum, div_self hd, mul_one]

lemma matrixOfFrame_app_right {D Y v_D v_Y : ℝ × ℝ} (hd : det2 D Y ≠ 0) :
    matApp (matrixOfFrame D Y v_D v_Y) Y = v_Y := by
  ext
  · simp only [matrixOfFrame, matApp, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hnum : (v_D.1 * Y.2 - v_Y.1 * D.2) / det2 D Y * Y.1 +
        (-v_D.1 * Y.1 + v_Y.1 * D.1) / det2 D Y * Y.2 =
        v_Y.1 * (det2 D Y / det2 D Y) := by
      unfold det2; ring
    rw [hnum, div_self hd, mul_one]
  · simp only [matrixOfFrame, matApp, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hnum : (v_D.2 * Y.2 - v_Y.2 * D.2) / det2 D Y * Y.1 +
        (-v_D.2 * Y.1 + v_Y.2 * D.1) / det2 D Y * Y.2 =
        v_Y.2 * (det2 D Y / det2 D Y) := by
      unfold det2; ring
    rw [hnum, div_self hd, mul_one]

lemma matrixOfFrame_det {D Y v_D v_Y : ℝ × ℝ} (hd : det2 D Y ≠ 0) :
    (matrixOfFrame D Y v_D v_Y).det = det2 v_D v_Y / det2 D Y := by
  simp only [matrixOfFrame, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hnum :
      (v_D.1 * Y.2 - v_Y.1 * D.2) / det2 D Y * ((-v_D.2 * Y.1 + v_Y.2 * D.1) / det2 D Y) -
        (-v_D.1 * Y.1 + v_Y.1 * D.1) / det2 D Y * ((v_D.2 * Y.2 - v_Y.2 * D.2) / det2 D Y) =
      (det2 v_D v_Y / det2 D Y) * (det2 D Y / det2 D Y) := by
    unfold det2
    ring
  rw [hnum, div_self hd, mul_one]

/-- **Determinant derivative subtraction identity (`R25` Proof L148–152):**
When `E = D + c • Y` with `det2 D Y ≠ 0`, `W` is linear on `(ℝ × ℝ) × ℝ`,
`c_dag = (W (Y, 0) - det2 E (D' + c • Y')) / det2 D Y`,
`c_dot = (W (Γ_dot, a_scale) - det2 E (D_dot + c • Y_dot)) / det2 D Y`,
and `H₁ = c_dot - c_dag`, the analytic frame matrix
`N = matrixOfFrame D Y (D_dot - D' + H₁ • Y) (Y_dot - Y')` satisfies
`W (Γ_dot - Y, a_scale) = det2 E (matApp N E)`. -/
theorem determinant_deriv_subtraction_identity
    (W : (ℝ × ℝ) × ℝ →ₗ[ℝ] ℝ)
    {D Y D' Y' D_dot Y_dot Γ_dot : ℝ × ℝ}
    {c c_dag c_dot a_scale H₁ : ℝ}
    (hd : det2 D Y ≠ 0)
    (hc_dag : c_dag = (W (Y, 0) - det2 (D + c • Y) (D' + c • Y')) / det2 D Y)
    (hc_dot : c_dot = (W (Γ_dot, a_scale) - det2 (D + c • Y) (D_dot + c • Y_dot)) / det2 D Y)
    (hH₁ : H₁ = c_dot - c_dag) :
    let E := D + c • Y
    let N := matrixOfFrame D Y (D_dot - D' + H₁ • Y) (Y_dot - Y')
    W (Γ_dot - Y, a_scale) = det2 E (matApp N E) := by
  intro E N
  have hW_sub : W (Γ_dot - Y, a_scale) = W (Γ_dot, a_scale) - W (Y, 0) := by
    have hp : ((Γ_dot - Y, a_scale) : (ℝ × ℝ) × ℝ) = (Γ_dot, a_scale) - (Y, 0) := by
      ext <;> simp
    rw [hp, map_sub]
  have hW_diff :
      W (Γ_dot, a_scale) - W (Y, 0) =
        H₁ * det2 D Y + (det2 E (D_dot + c • Y_dot) - det2 E (D' + c • Y')) := by
    have h1 : W (Y, 0) = c_dag * det2 D Y + det2 E (D' + c • Y') := by
      dsimp [E]
      have h' := (eq_div_iff hd).mp hc_dag
      linarith
    have h2 : W (Γ_dot, a_scale) = c_dot * det2 D Y + det2 E (D_dot + c • Y_dot) := by
      dsimp [E]
      have h' := (eq_div_iff hd).mp hc_dot
      linarith
    rw [h1, h2, hH₁]
    ring
  have hNE : matApp N E = (D_dot - D' + H₁ • Y) + c • (Y_dot - Y') := by
    dsimp [E, N]
    have hlin : matApp (matrixOfFrame D Y (D_dot - D' + H₁ • Y) (Y_dot - Y')) (D + c • Y) =
        matApp (matrixOfFrame D Y (D_dot - D' + H₁ • Y) (Y_dot - Y')) D +
          c • matApp (matrixOfFrame D Y (D_dot - D' + H₁ • Y) (Y_dot - Y')) Y := by
      ext <;> dsimp [matApp] <;> ring
    rw [hlin, matrixOfFrame_app_left hd, matrixOfFrame_app_right hd]
  rw [hW_sub, hW_diff, hNE]
  dsimp [E]
  unfold det2
  change H₁ * (D.1 * Y.2 - D.2 * Y.1) +
      (((D.1 + c * Y.1) * (D_dot.2 + c * Y_dot.2) - (D.2 + c * Y.2) * (D_dot.1 + c * Y_dot.1)) -
        ((D.1 + c * Y.1) * (D'.2 + c * Y'.2) - (D.2 + c * Y.2) * (D'.1 + c * Y'.1))) =
    (D.1 + c * Y.1) * ((D_dot.2 - D'.2 + H₁ * Y.2) + c * (Y_dot.2 - Y'.2)) -
      (D.2 + c * Y.2) * ((D_dot.1 - D'.1 + H₁ * Y.1) + c * (Y_dot.1 - Y'.1))
  ring

/-- **Unit column speed and zero scale derivative from the rigidity test (`R25` Part 2 eq. (66)):**
If along an open interval `I`, the position and argument determinant-derivative formulas hold on
a positive-length subset `S ⊆ I` with `c_dot x - c_dag x = H₁ x` analytic on `I`, and the mark
satisfies the linear rigidity test `(∀ x ∈ S, W x (V x, a) = det2 (E x) (N x (E x))) → V = 0 ∧ a = 0`,
then `k_dot = 0` (`k_B > 0`) and `Γ_dot x = Y_B x` throughout `I`. -/
theorem unit_column_speed_of_rigidity
    {I S : Set ℝ} (_hS_sub : S ⊆ I)
    (W : ℝ → ((ℝ × ℝ) × ℝ →ₗ[ℝ] ℝ))
    (D_B Y_B D_B' Y_B' D_dot Y_dot Γ_dot : ℝ → ℝ × ℝ)
    (c_B c_dag c_dot H₁ : ℝ → ℝ)
    {k_B k_dot : ℝ} (hk : 0 < k_B)
    (hd : ∀ x ∈ I, det2 (D_B x) (Y_B x) ≠ 0)
    (hc_dag : ∀ x ∈ S,
      c_dag x = (W x (Y_B x, 0) -
        det2 (D_B x + c_B x • Y_B x) (D_B' x + c_B x • Y_B' x)) / det2 (D_B x) (Y_B x))
    (hc_dot : ∀ x ∈ S,
      c_dot x = (W x (Γ_dot x, k_dot / k_B) -
        det2 (D_B x + c_B x • Y_B x) (D_dot x + c_B x • Y_dot x)) / det2 (D_B x) (Y_B x))
    (hH₁ : ∀ x ∈ S, H₁ x = c_dot x - c_dag x)
    (hrigid : ∀ (V : ℝ → ℝ × ℝ) (N : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ),
      (∀ x ∈ S, W x (V x, a) =
        det2 (D_B x + c_B x • Y_B x) (matApp (N x) (D_B x + c_B x • Y_B x))) →
      (∀ x ∈ I, V x = 0) ∧ a = 0) :
    k_dot = 0 ∧ ∀ x ∈ I, Γ_dot x = Y_B x := by
  let V : ℝ → ℝ × ℝ := fun x => Γ_dot x - Y_B x
  let N : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
    matrixOfFrame (D_B x) (Y_B x) (D_dot x - D_B' x + H₁ x • Y_B x) (Y_dot x - Y_B' x)
  have hS_eq : ∀ x ∈ S,
      W x (V x, k_dot / k_B) =
        det2 (D_B x + c_B x • Y_B x) (matApp (N x) (D_B x + c_B x • Y_B x)) := by
    intro x hx
    exact determinant_deriv_subtraction_identity (W x) (hd x (_hS_sub hx))
      (hc_dag x hx) (hc_dot x hx) (hH₁ x hx)
  obtain ⟨hV0, ha0⟩ := hrigid V N (k_dot / k_B) hS_eq
  refine ⟨?_, fun x hx => sub_eq_zero.mp (hV0 x hx)⟩
  exact (div_eq_zero_iff.mp ha0).resolve_right hk.ne'

end SmallParameterStandardMap
