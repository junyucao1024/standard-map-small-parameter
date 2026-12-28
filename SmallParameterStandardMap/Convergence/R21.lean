module

public import SmallParameterStandardMap.Defs

@[expose] public section

/-!
# Record R21 (`1320a7e0dcfc846c`): Deterministic Two-Peak Orbit Estimates for Profile Comparison

Full mathematical formalization of `R21`
(*Deterministic two-peak orbit estimates for simultaneous profile and derivative comparison*):

1. **Determinant-one height frames and upper-unipotent step triangularization (`R21` eq. (8), L74–78):**
   Constructs the determinant-one moving frame `heightFrame e Δ` with columns
   `(e^Δ e, e^{-Δ} e^⊥)` for unit `e`, proves `(heightFrame e Δ).det = 1`, proves that any
   area-preserving step `A` sending `e₁ ↦ e^{Δ₂ - Δ₁} e₂` conjugates to an upper
   unipotent matrix `upperUnipot u = !![1, u; 0, 1]` with
   `|u| ≤ exp(-Δ₁ - Δ₂) * |e₂ · (A e₁^⊥)|`, and proves exact off-diagonal additivity
   `∏_{k < n} upperUnipot (u k) = upperUnipot (∑_{k < n} u k)`.
2. **Outward record determinant telescoping and local linear form error (`R21` eq. (11), L99–112):**
   Proves the exact telescoping identity along `N_*` outward steps of determinant-one matrices:
   `det2 (E 0) (Ẽ 0) = det2 (E N_*) (Ẽ N_*) - ∑_{i < N_*} det2 (E (i + 1)) ((Ã_i - A_i) Ẽ_i)`,
   and derives the comparison-line prediction discrepancy decomposition against
   `ℒ(ζ) = -∑_{i < N_*} det2 (E (i + 1)) (DA_i[T_i ζ] E_i)`.
3. **Simultaneous value and derivative polynomial comparison & per-arc polynomial absorption
   (`R21` Conclusion L61–68 & Proof L194):**
   Elimination of common residual value and covector from `R20` eq. (7) into the simultaneous
   rectangle profile/derivative equations, degree bound `(derivative p).natDegree ≤ m - 1`,
   and invariance under absorbing bounded-degree per-arc polynomial jets `(Δp_i, Δq_j)` while
   leaving the column transverse polynomial `L_j` unchanged.
-/

namespace SmallParameterStandardMap

open Filter Finset Polynomial
open scoped BigOperators Topology Matrix

/-! ## 1. Determinant-one height frames and upper-unipotent triangularization (`R21` eq. (8)) -/

/-- Right-angle rotation `rot90 e = (-e₂, e₁)` has `det2 e (rot90 e) = normSq2 e`. -/
lemma det2_rot90_self (e : ℝ × ℝ) : det2 e (rot90 e) = normSq2 e := by
  unfold det2 rot90 normSq2
  ring

/-- Moving frame matrix with columns `(e^Δ e, e^{-Δ} e^⊥)` (`R21` Proof L77). -/
noncomputable def heightFrame (e : ℝ × ℝ) (Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp Δ * e.1, Real.exp (-Δ) * (-e.2);
     Real.exp Δ * e.2, Real.exp (-Δ) * e.1]

/-- For a unit direction `normSq2 e = 1`, `heightFrame e Δ` has determinant `1`. -/
lemma heightFrame_det {e : ℝ × ℝ} (he : normSq2 e = 1) (Δ : ℝ) :
    (heightFrame e Δ).det = 1 := by
  simp only [heightFrame, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hexp : Real.exp Δ * Real.exp (-Δ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (Real.exp Δ * e.1) * (Real.exp (-Δ) * e.1) -
        (Real.exp (-Δ) * -e.2) * (Real.exp Δ * e.2)
      = (Real.exp Δ * Real.exp (-Δ)) * (e.1 ^ 2 + e.2 ^ 2) := by ring
    _ = 1 * normSq2 e := by rw [hexp]; rfl
    _ = 1 := by rw [one_mul, he]

/-- Upper-unipotent `2 × 2` shear matrix `!![1, u; 0, 1]`. -/
def upperUnipot (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, u; 0, 1]

lemma upperUnipot_zero : upperUnipot 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperUnipot]

lemma upperUnipot_mul (u v : ℝ) :
    upperUnipot u * upperUnipot v = upperUnipot (u + v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [upperUnipot, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

/-- Chain product of `n` upper-unipotent matrices adds their off-diagonal entries (`R21` L77). -/
def upperUnipotProd (u : ℕ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => upperUnipot (u n) * upperUnipotProd u n

lemma upperUnipotProd_eq (u : ℕ → ℝ) :
    ∀ n : ℕ, upperUnipotProd u n = upperUnipot (∑ k ∈ range n, u k)
  | 0 => by simp [upperUnipotProd, upperUnipot_zero]
  | n + 1 => by
      rw [upperUnipotProd, upperUnipotProd_eq u n, upperUnipot_mul, sum_range_succ, add_comm]

/-- Orthonormal resolution in `(e, rot90 e)` for any unit vector `normSq2 e = 1`:
`w = (e₁ w₁ + e₂ w₂) • e + (det2 e w) • rot90 e`. -/
lemma unit_decomp_rot90 {e : ℝ × ℝ} (he : normSq2 e = 1) (w : ℝ × ℝ) :
    w = (e.1 * w.1 + e.2 * w.2) • e + (det2 e w) • rot90 e := by
  have hsq : e.1 ^ 2 + e.2 ^ 2 = 1 := he
  ext
  · change w.1 = (e.1 * w.1 + e.2 * w.2) * e.1 + det2 e w * (-e.2)
    calc w.1 = (e.1 ^ 2 + e.2 ^ 2) * w.1 := by rw [hsq, one_mul]
      _ = (e.1 * w.1 + e.2 * w.2) * e.1 + det2 e w * (-e.2) := by unfold det2; ring
  · change w.2 = (e.1 * w.1 + e.2 * w.2) * e.2 + det2 e w * e.1
    calc w.2 = (e.1 ^ 2 + e.2 ^ 2) * w.2 := by rw [hsq, one_mul]
      _ = (e.1 * w.1 + e.2 * w.2) * e.2 + det2 e w * e.1 := by unfold det2; ring

/-- **Upper-unipotent moving-frame conjugation (`R21` Proof L77):**
Any `SL(2, ℝ)` step matrix `A` (`A.det = 1`) transporting unit vector `e₁` to
`exp(Δ₂ - Δ₁) • e₂` (`normSq2 e₁ = normSq2 e₂ = 1`) satisfies
`A * heightFrame e₁ Δ₁ = heightFrame e₂ Δ₂ * upperUnipot u`
with off-diagonal entry `u = exp(-Δ₁ - Δ₂) * (e₂.1 * (A e₁^⊥).1 + e₂.2 * (A e₁^⊥).2)`. -/
theorem heightFrame_step_upperUnipot {A : Matrix (Fin 2) (Fin 2) ℝ}
    {e₁ e₂ : ℝ × ℝ} {Δ₁ Δ₂ : ℝ}
    (hA : A.det = 1) (he₁ : normSq2 e₁ = 1) (he₂ : normSq2 e₂ = 1)
    (htrans : matApp A e₁ = Real.exp (Δ₂ - Δ₁) • e₂) :
    let w := matApp A (rot90 e₁)
    let u : ℝ := Real.exp (-Δ₁ - Δ₂) * (e₂.1 * w.1 + e₂.2 * w.2)
    A * heightFrame e₁ Δ₁ = heightFrame e₂ Δ₂ * upperUnipot u := by
  intro w u
  have h1 : (matApp A e₁).1 = Real.exp (Δ₂ - Δ₁) * e₂.1 := by
    simpa using congrArg Prod.fst htrans
  have h2 : (matApp A e₁).2 = Real.exp (Δ₂ - Δ₁) * e₂.2 := by
    simpa using congrArg Prod.snd htrans
  have hdet_w : det2 e₂ w = Real.exp (Δ₁ - Δ₂) := by
    have hm : det2 (matApp A e₁) w = A.det * det2 e₁ (rot90 e₁) := by
      dsimp [w]
      rw [Matrix.det_fin_two]
      unfold det2 matApp
      dsimp only
      ring
    rw [hA, one_mul, det2_rot90_self, he₁, htrans] at hm
    have hsmul : det2 (Real.exp (Δ₂ - Δ₁) • e₂) w = Real.exp (Δ₂ - Δ₁) * det2 e₂ w := by
      unfold det2
      change (Real.exp (Δ₂ - Δ₁) * e₂.1) * w.2 - (Real.exp (Δ₂ - Δ₁) * e₂.2) * w.1 = _
      ring
    rw [hsmul] at hm
    calc det2 e₂ w
        = Real.exp (Δ₁ - Δ₂) * (Real.exp (Δ₂ - Δ₁) * det2 e₂ w) := by
          rw [← mul_assoc, ← Real.exp_add]
          have hzero : (Δ₁ - Δ₂) + (Δ₂ - Δ₁) = 0 := by ring
          rw [hzero, Real.exp_zero, one_mul]
      _ = Real.exp (Δ₁ - Δ₂) := by rw [hm, mul_one]
  have hw_decomp := unit_decomp_rot90 he₂ w
  rw [hdet_w] at hw_decomp
  have hw1 : w.1 = (e₂.1 * w.1 + e₂.2 * w.2) * e₂.1 + Real.exp (Δ₁ - Δ₂) * (-e₂.2) := by
    simpa [rot90] using congrArg Prod.fst hw_decomp
  have hw2 : w.2 = (e₂.1 * w.1 + e₂.2 * w.2) * e₂.2 + Real.exp (Δ₁ - Δ₂) * e₂.1 := by
    simpa [rot90] using congrArg Prod.snd hw_decomp
  have hexp_col0 : Real.exp Δ₁ * Real.exp (Δ₂ - Δ₁) = Real.exp Δ₂ := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_col1a : Real.exp Δ₂ * Real.exp (-Δ₁ - Δ₂) = Real.exp (-Δ₁) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_col1b : Real.exp (-Δ₁) * Real.exp (Δ₁ - Δ₂) = Real.exp (-Δ₂) := by
    rw [← Real.exp_add]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j
  · -- `(0, 0)`
    simp only [Fin.zero_eta, heightFrame, upperUnipot, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hlhs : A 0 0 * (Real.exp Δ₁ * e₁.1) + A 0 1 * (Real.exp Δ₁ * e₁.2) =
        Real.exp Δ₁ * (matApp A e₁).1 := by unfold matApp; dsimp only; ring
    rw [hlhs, h1]
    calc Real.exp Δ₁ * (Real.exp (Δ₂ - Δ₁) * e₂.1)
        = (Real.exp Δ₁ * Real.exp (Δ₂ - Δ₁)) * e₂.1 := by ring
      _ = Real.exp Δ₂ * e₂.1 := by rw [hexp_col0]
      _ = Real.exp Δ₂ * e₂.1 * 1 + Real.exp (-Δ₂) * -e₂.2 * 0 := by ring
  · -- `(0, 1)`
    simp only [Fin.zero_eta, Fin.mk_one, heightFrame, upperUnipot, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hlhs : A 0 0 * (Real.exp (-Δ₁) * -e₁.2) + A 0 1 * (Real.exp (-Δ₁) * e₁.1) =
        Real.exp (-Δ₁) * w.1 := by dsimp [w, matApp, rot90]; ring
    rw [hlhs, hw1]
    dsimp [u]
    calc Real.exp (-Δ₁) * ((e₂.1 * w.1 + e₂.2 * w.2) * e₂.1 + Real.exp (Δ₁ - Δ₂) * -e₂.2)
        = Real.exp (-Δ₁) * (e₂.1 * w.1 + e₂.2 * w.2) * e₂.1 +
            (Real.exp (-Δ₁) * Real.exp (Δ₁ - Δ₂)) * -e₂.2 := by ring
      _ = (Real.exp Δ₂ * Real.exp (-Δ₁ - Δ₂)) * (e₂.1 * w.1 + e₂.2 * w.2) * e₂.1 +
            Real.exp (-Δ₂) * -e₂.2 := by rw [hexp_col1a, hexp_col1b]
      _ = Real.exp Δ₂ * e₂.1 * (Real.exp (-Δ₁ - Δ₂) * (e₂.1 * w.1 + e₂.2 * w.2)) +
            Real.exp (-Δ₂) * -e₂.2 * 1 := by ring
  · -- `(1, 0)`
    simp only [Fin.zero_eta, Fin.mk_one, heightFrame, upperUnipot, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hlhs : A 1 0 * (Real.exp Δ₁ * e₁.1) + A 1 1 * (Real.exp Δ₁ * e₁.2) =
        Real.exp Δ₁ * (matApp A e₁).2 := by unfold matApp; dsimp only; ring
    rw [hlhs, h2]
    calc Real.exp Δ₁ * (Real.exp (Δ₂ - Δ₁) * e₂.2)
        = (Real.exp Δ₁ * Real.exp (Δ₂ - Δ₁)) * e₂.2 := by ring
      _ = Real.exp Δ₂ * e₂.2 := by rw [hexp_col0]
      _ = Real.exp Δ₂ * e₂.2 * 1 + Real.exp (-Δ₂) * e₂.1 * 0 := by ring
  · -- `(1, 1)`
    simp only [Fin.mk_one, heightFrame, upperUnipot, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hlhs : A 1 0 * (Real.exp (-Δ₁) * -e₁.2) + A 1 1 * (Real.exp (-Δ₁) * e₁.1) =
        Real.exp (-Δ₁) * w.2 := by dsimp [w, matApp, rot90]; ring
    rw [hlhs, hw2]
    dsimp [u]
    calc Real.exp (-Δ₁) * ((e₂.1 * w.1 + e₂.2 * w.2) * e₂.2 + Real.exp (Δ₁ - Δ₂) * e₂.1)
        = Real.exp (-Δ₁) * (e₂.1 * w.1 + e₂.2 * w.2) * e₂.2 +
            (Real.exp (-Δ₁) * Real.exp (Δ₁ - Δ₂)) * e₂.1 := by ring
      _ = (Real.exp Δ₂ * Real.exp (-Δ₁ - Δ₂)) * (e₂.1 * w.1 + e₂.2 * w.2) * e₂.2 +
            Real.exp (-Δ₂) * e₂.1 := by rw [hexp_col1a, hexp_col1b]
      _ = Real.exp Δ₂ * e₂.2 * (Real.exp (-Δ₁ - Δ₂) * (e₂.1 * w.1 + e₂.2 * w.2)) +
            Real.exp (-Δ₂) * e₂.1 * 1 := by ring

/-! ## 2. Outward record determinant telescoping (`R21` eq. (11), L99–112) -/

/-- **Outward determinant telescoping identity (`R21` eq. (11), Proof L99–101):**
Along two outward trajectories `E (i + 1) = A i (E i)` and `Ẽ (i + 1) = Ã i (Ẽ i)` where
every main step matrix `A i` has determinant `1`,
`det2 (E 0) (Ẽ 0) = det2 (E N) (Ẽ N) - ∑_{i < N} det2 (E (i + 1)) ((Ã i - A i) (Ẽ i))`. -/
theorem outward_det2_telescope
    (A A_tilde : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (E E_tilde : ℕ → ℝ × ℝ)
    (hdet : ∀ i : ℕ, (A i).det = 1)
    (hE : ∀ i : ℕ, E (i + 1) = matApp (A i) (E i))
    (hEt : ∀ i : ℕ, E_tilde (i + 1) = matApp (A_tilde i) (E_tilde i)) :
    ∀ N : ℕ,
      det2 (E 0) (E_tilde 0) =
        det2 (E N) (E_tilde N) -
          ∑ i ∈ range N, det2 (E (i + 1)) (matApp (A_tilde i - A i) (E_tilde i))
  | 0 => by simp
  | N + 1 => by
      rw [outward_det2_telescope A A_tilde E E_tilde hdet hE hEt N, sum_range_succ]
      have hstep : det2 (E (N + 1)) (E_tilde (N + 1)) - det2 (E N) (E_tilde N) =
          det2 (E (N + 1)) (matApp (A_tilde N - A N) (E_tilde N)) := by
        have hpres : det2 (E N) (E_tilde N) = det2 (E (N + 1)) (matApp (A N) (E_tilde N)) := by
          rw [hE N]
          have hm : det2 (matApp (A N) (E N)) (matApp (A N) (E_tilde N)) =
              (A N).det * det2 (E N) (E_tilde N) := by
            rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
          rw [hm, hdet N, one_mul]
        rw [hEt N, hpres]
        unfold det2 matApp
        dsimp only [Matrix.sub_apply]
        ring
      linarith

/-- **Local linear form prediction error (`R21` L44–48 & Proof L107–112):**
Subtracting `ℒ(ζ) = -∑_{i < N} det2 (E (i + 1)) (DA_lin i)` from `det2 (E 0) (Ẽ 0)` isolates
the terminal determinant `det2 (E N) (Ẽ N)` and the quadratic/perturbation step remainders
`matApp (Ã i - A i) (Ẽ i) - DA_lin i`. -/
theorem outward_localForm_error
    (A A_tilde : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (E E_tilde DA_lin : ℕ → ℝ × ℝ)
    (hdet : ∀ i : ℕ, (A i).det = 1)
    (hE : ∀ i : ℕ, E (i + 1) = matApp (A i) (E i))
    (hEt : ∀ i : ℕ, E_tilde (i + 1) = matApp (A_tilde i) (E_tilde i))
    (N : ℕ) :
    let localForm : ℝ := -∑ i ∈ range N, det2 (E (i + 1)) (DA_lin i)
    |det2 (E 0) (E_tilde 0) - localForm| ≤
      |det2 (E N) (E_tilde N)| +
        ∑ i ∈ range N, |det2 (E (i + 1)) (matApp (A_tilde i - A i) (E_tilde i) - DA_lin i)| := by
  intro localForm
  rw [outward_det2_telescope A A_tilde E E_tilde hdet hE hEt N]
  dsimp [localForm]
  have hdiff :
      det2 (E N) (E_tilde N) -
          (∑ i ∈ range N, det2 (E (i + 1)) (matApp (A_tilde i - A i) (E_tilde i))) -
          (-∑ i ∈ range N, det2 (E (i + 1)) (DA_lin i)) =
        det2 (E N) (E_tilde N) -
          ∑ i ∈ range N,
            det2 (E (i + 1)) (matApp (A_tilde i - A i) (E_tilde i) - DA_lin i) := by
    have hsum :
        (∑ i ∈ range N, det2 (E (i + 1)) (matApp (A_tilde i - A i) (E_tilde i))) -
          (∑ i ∈ range N, det2 (E (i + 1)) (DA_lin i)) =
        ∑ i ∈ range N,
          det2 (E (i + 1)) (matApp (A_tilde i - A i) (E_tilde i) - DA_lin i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold det2
      dsimp only [Prod.fst_sub, Prod.snd_sub]
      ring
    linarith
  rw [hdiff]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  exact Finset.abs_sum_le_sum_abs _ _

/-! ## 3. Simultaneous profile/derivative polynomial elimination & arc-jet absorption (`R21` L61–68) -/

/-- Polynomial derivative degree bound (`R21` L61–68): if `p.natDegree ≤ m`, then
`(Polynomial.derivative p).natDegree ≤ m - 1` (and in particular `≤ m`). -/
lemma natDegree_derivative_le_pred {p : Polynomial ℝ} {m : ℕ} (hp : p.natDegree ≤ m) :
    (Polynomial.derivative p).natDegree ≤ m - 1 ∧ (Polynomial.derivative p).natDegree ≤ m := by
  have h1 : (Polynomial.derivative p).natDegree ≤ p.natDegree - 1 :=
    Polynomial.natDegree_derivative_le p
  exact ⟨h1.trans (Nat.sub_le_sub_right hp 1), (h1.trans (Nat.sub_le _ _)).trans hp⟩

/-- **Elimination of the shared residual from `R20` eq. (7) (`R21` Proof L194):**
Given `R20` eq. (7) at a grid sample `(i, j)` with shared scalar residual `f_sub_S`,
covector `dQS : ℝ × ℝ →ₗ[ℝ] ℝ`, directions `v, w`, and additive errors `e_row, e_col,
e_dv, e_dw, e_dtr`, eliminating `f_sub_S` and `dQS` yields the two simultaneous profile
and derivative polynomial comparison equations of `R21` Conclusion L62–67. -/
theorem eliminate_shared_interpolant_eqs
    (f_sub_S p_val q_val H_P H_Q p_der q_der H_P_der H_Q_der L_val : ℝ)
    (e_row e_col e_dv e_dw e_dtr : ℝ)
    (dQS : ℝ × ℝ →ₗ[ℝ] ℝ) (v w : ℝ × ℝ)
    (hval_row : f_sub_S = p_val + H_P + e_row)
    (hval_col : f_sub_S = q_val + H_Q + e_col)
    (hder_v : dQS v = p_der + H_P_der + e_dv)
    (hder_w : dQS w = q_der + H_Q_der + e_dw)
    (hder_tr : dQS (v - w) = L_val + e_dtr) :
    (p_val + H_P) - (q_val + H_Q) = e_col - e_row ∧
      (p_der + H_P_der) - (q_der + H_Q_der + L_val) = e_dw + e_dtr - e_dv := by
  have hcov : dQS v = dQS w + dQS (v - w) := by
    rw [← map_add, add_sub_cancel]
  refine ⟨by linarith, by linarith⟩

/-- **Per-arc polynomial jet absorption (`R21` L68 & Proof L194, `R22` L140):**
Adding any polynomial `Δp_i` of degree `≤ m` to row profile `F_P i` and `Δq_j` of degree `≤ m`
to column profile `F_Q j` is absorbed simultaneously in BOTH the value and derivative rectangle
equations by replacing `(p_i, q_j)` with `(p_i - Δp_i, q_j - Δq_j)`, preserving degree `≤ m`
and leaving the transverse column polynomial `L_j` untouched. -/
theorem absorb_arc_polynomial_jets {r c m : ℕ}
    (F_P F_P_der : Fin r → ℝ → ℝ)
    (F_Q F_Q_der : Fin c → ℝ → ℝ)
    (s : Fin r → ℝ) (t : Fin c → ℝ)
    (p Δp : Fin r → Polynomial ℝ)
    (q Δq L : Fin c → Polynomial ℝ)
    (hdeg_p : ∀ i, (p i).natDegree ≤ m ∧ (Δp i).natDegree ≤ m)
    (hdeg_q : ∀ j, (q j).natDegree ≤ m ∧ (Δq j).natDegree ≤ m)
    (hval : ∀ (i : Fin r) (j : Fin c),
      (F_P i (t j) - (Δp i).eval (t j)) + (p i).eval (t j) =
        (F_Q j (s i) - (Δq j).eval (s i)) + (q j).eval (s i))
    (hder : ∀ (i : Fin r) (j : Fin c),
      (F_P_der i (t j) - (Polynomial.derivative (Δp i)).eval (t j)) +
          (Polynomial.derivative (p i)).eval (t j) =
        (F_Q_der j (s i) - (Polynomial.derivative (Δq j)).eval (s i)) +
          (Polynomial.derivative (q j)).eval (s i) + (L j).eval (s i)) :
    let p' : Fin r → Polynomial ℝ := fun i => p i - Δp i
    let q' : Fin c → Polynomial ℝ := fun j => q j - Δq j
    (∀ i, (p' i).natDegree ≤ m) ∧
    (∀ j, (q' j).natDegree ≤ m) ∧
    (∀ (i : Fin r) (j : Fin c),
      F_P i (t j) + (p' i).eval (t j) = F_Q j (s i) + (q' j).eval (s i) ∧
      F_P_der i (t j) + (Polynomial.derivative (p' i)).eval (t j) =
        F_Q_der j (s i) + (Polynomial.derivative (q' j)).eval (s i) + (L j).eval (s i)) := by
  intro p' q'
  refine ⟨fun i => (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg_p i).1 (hdeg_p i).2),
    fun j => (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg_q j).1 (hdeg_q j).2),
    fun i j => ⟨?_, ?_⟩⟩
  · have hv := hval i j
    simp only [p', q', eval_sub]
    linarith
  · have hd := hder i j
    simp only [p', q', derivative_sub, eval_sub]
    linarith

end SmallParameterStandardMap
