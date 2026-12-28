module

public import SmallParameterStandardMap.Defs
public import SmallParameterStandardMap.KAM.Strip
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

/-!
# Record R19 (`d5440d1251b51764`): Analytic Motion and Summable Shear on Individual Ordinary Arms

Full mathematical formalization of `R19`
(*Analytic motion and summable shear on individual ordinary arms of a returning pair*):

1. **Planar frame calculus & Euclidean complement (`R19` eq. (22)–(25)):**
   `det2 (eucComp y) y = 1` for `y ≠ 0`, `SL(2, ℝ)` matrix action `matApp` covariance,
   and inverse action when `M.det = 1`.
2. **Moving-frame shear representation & block additivity (`R19` Part 1):**
   `IsFrameShear T Dr Xr Ds Xs U`, determinant extraction `U = det2 Ds (T Dr)`,
   reverse-order negation `IsFrameShear T⁻¹ Ds Xs Dr Xr (-U)`, two-step composition,
   and `n`-block telescoping across consecutive running-minimum boundaries.
3. **Quantitative ordinary motion error propagation (`R19` eq. (1) & L88–98):**
   Output-depth cancellation `exp(m_k - m') * exp(-m_k - 16 ε l_k) = exp(-m' - 16 ε l_k)`
   and geometric summation across one-separated deep block starts.
4. **Holomorphic Taylor removal `[U]_q` & Cauchy remainder bound (`R19` L100–103):**
   Iterated `dslope` factorization `taylorRemZero U q z = z^(q+1) * iteratedDslope U (q+1) z`,
   maximum-modulus Cauchy remainder bound
   `‖taylorRemZero U q z‖ ≤ M * (2 / R)^(q + 1) * ‖z‖^(q + 1)` on `closedBall 0 R`,
   and exponential decay `≤ exp(-A m) * ‖z‖^(q + 1)` across deep blocks of disk radius `e^{c m}`.
5. **Normal convergence of `G = ∑_{i ≥ 0} [U_i^*]_4` & partial transfer `[U_{oa}]_q → [G]_q` (`R19` Part 2):**
   Uniform Weierstrass convergence on compact complex disks via `5 * 0.8 χ = 4 χ > 2 χ + η`
   and uniform `[U_{oa}]_q → [G]_q` convergence from finite-window prefix convergence plus
   uniformly summable deep-block tails.
-/

namespace SmallParameterStandardMap

open Filter Finset Metric Set
open scoped BigOperators Topology Matrix

/-! ## 1. Planar determinant, `SL(2, ℝ)` matrix action, and Euclidean complement -/

lemma normSq2_nonneg (y : ℝ × ℝ) : 0 ≤ normSq2 y := by
  unfold normSq2
  positivity

lemma normSq2_pos_of_ne_zero {y : ℝ × ℝ} (hy : y ≠ 0) : 0 < normSq2 y := by
  unfold normSq2
  by_cases h1 : y.1 = 0
  · have h2 : y.2 ≠ 0 := by
      intro h2
      apply hy
      ext <;> assumption
    have h2sq : 0 < y.2 ^ 2 := sq_pos_of_ne_zero h2
    linarith [sq_nonneg y.1]
  · have h1sq : 0 < y.1 ^ 2 := sq_pos_of_ne_zero h1
    linarith [sq_nonneg y.2]

/-- The Euclidean complement `D(y) = (y₂, -y₁) / |y|²` satisfies `det2 (D(y)) y = 1`
for every nonzero velocity `y ∈ ℝ × ℝ`. -/
lemma det2_eucComp_self {y : ℝ × ℝ} (hy : y ≠ 0) : det2 (eucComp y) y = 1 := by
  have hne : normSq2 y ≠ 0 := (normSq2_pos_of_ne_zero hy).ne'
  unfold det2 eucComp
  dsimp only
  have hnum : y.2 / normSq2 y * y.2 - -y.1 / normSq2 y * y.1 = normSq2 y / normSq2 y := by
    unfold normSq2
    ring
  rw [hnum, div_self hne]

lemma det2_self (u : ℝ × ℝ) : det2 u u = 0 := by
  unfold det2
  ring

lemma det2_swap (u v : ℝ × ℝ) : det2 u v = -det2 v u := by
  unfold det2
  ring

lemma det2_add_right (u v w : ℝ × ℝ) : det2 u (v + w) = det2 u v + det2 u w := by
  unfold det2
  change u.1 * (v.2 + w.2) - u.2 * (v.1 + w.1) = _
  ring

lemma det2_sub_right (u v w : ℝ × ℝ) : det2 u (v - w) = det2 u v - det2 u w := by
  unfold det2
  change u.1 * (v.2 - w.2) - u.2 * (v.1 - w.1) = _
  ring

lemma det2_smul_right (u : ℝ × ℝ) (c : ℝ) (v : ℝ × ℝ) : det2 u (c • v) = c * det2 u v := by
  unfold det2
  change u.1 * (c * v.2) - u.2 * (c * v.1) = _
  ring

lemma det2_add_left (u v w : ℝ × ℝ) : det2 (u + v) w = det2 u w + det2 v w := by
  unfold det2
  change (u.1 + v.1) * w.2 - (u.2 + v.2) * w.1 = _
  ring

lemma det2_sub_left (u v w : ℝ × ℝ) : det2 (u - v) w = det2 u w - det2 v w := by
  unfold det2
  change (u.1 - v.1) * w.2 - (u.2 - v.2) * w.1 = _
  ring

lemma det2_smul_left (c : ℝ) (u v : ℝ × ℝ) : det2 (c • u) v = c * det2 u v := by
  unfold det2
  change (c * u.1) * v.2 - (c * u.2) * v.1 = _
  ring

lemma matApp_one (v : ℝ × ℝ) : matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) v = v := by
  ext <;> simp [matApp]

lemma matApp_add (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    matApp M (u + v) = matApp M u + matApp M v := by
  ext <;> dsimp [matApp] <;> ring

lemma matApp_sub (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    matApp M (u - v) = matApp M u - matApp M v := by
  ext <;> dsimp [matApp] <;> ring

lemma matApp_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : ℝ × ℝ) :
    matApp M (c • v) = c • matApp M v := by
  ext <;> dsimp [matApp] <;> ring

lemma matApp_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matApp (M * N) v = matApp M (matApp N v) := by
  ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Action of a `2 × 2` real matrix scales `det2` by `M.det`. -/
lemma det2_matApp (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = M.det * det2 u v := by
  rw [Matrix.det_fin_two]
  unfold det2 matApp
  dsimp only
  ring

lemma matApp_inv_cancel_left {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : IsUnit M.det) (v : ℝ × ℝ) :
    matApp M⁻¹ (matApp M v) = v := by
  rw [← matApp_mul, Matrix.nonsing_inv_mul M hdet, matApp_one]

lemma matApp_inv_cancel_right {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : IsUnit M.det) (v : ℝ × ℝ) :
    matApp M (matApp M⁻¹ v) = v := by
  rw [← matApp_mul, Matrix.mul_nonsing_inv M hdet, matApp_one]

/-! ## 2. Moving-frame shear representation and block additivity (`R19` Part 1) -/

/-- Moving-frame shear relation between boundary frames `(D_r, X_r)` and `(D_s, X_s)`:
the transfer `T` transports velocity `T X_r = X_s` and shears the complement by `U`,
`T D_r = D_s + U • X_s`. -/
def IsFrameShear (T : Matrix (Fin 2) (Fin 2) ℝ) (Dr Xr Ds Xs : ℝ × ℝ) (U : ℝ) : Prop :=
  matApp T Xr = Xs ∧ matApp T Dr = Ds + U • Xs

/-- When the target boundary frame has unit determinant `det2 Ds Xs = 1`, the shear
coefficient is given explicitly by `U = det2 Ds (T Dr)`. -/
lemma IsFrameShear.eq_det2 {T : Matrix (Fin 2) (Fin 2) ℝ} {Dr Xr Ds Xs : ℝ × ℝ} {U : ℝ}
    (h : IsFrameShear T Dr Xr Ds Xs U) (hdet : det2 Ds Xs = 1) :
    U = det2 Ds (matApp T Dr) := by
  rw [h.2, det2_add_right, det2_self, zero_add, det2_smul_right, hdet, mul_one]

/-- Reversing the direction of an invertible transfer negates the shear (`R19` L99, `R22` L109). -/
lemma IsFrameShear.symm {T : Matrix (Fin 2) (Fin 2) ℝ} {Dr Xr Ds Xs : ℝ × ℝ} {U : ℝ}
    (h : IsFrameShear T Dr Xr Ds Xs U) (hdet : IsUnit T.det) :
    IsFrameShear T⁻¹ Ds Xs Dr Xr (-U) := by
  refine ⟨?_, ?_⟩
  · rw [← h.1, matApp_inv_cancel_left hdet]
  · have h1 : Dr = matApp T⁻¹ (Ds + U • Xs) := by
      rw [← h.2, matApp_inv_cancel_left hdet]
    have hX : matApp T⁻¹ Xs = Xr := by
      rw [← h.1, matApp_inv_cancel_left hdet]
    rw [matApp_add, matApp_smul, hX] at h1
    rw [h1, neg_smul, add_assoc, add_neg_cancel, add_zero]

/-- Shears add across consecutive boundary frames because velocities transport
exact-linearly and the matrices in `(D, X)` coordinates are lower unipotent. -/
lemma IsFrameShear.comp {T₁ T₂ : Matrix (Fin 2) (Fin 2) ℝ}
    {D₀ X₀ D₁ X₁ D₂ X₂ : ℝ × ℝ} {U₁ U₂ : ℝ}
    (h₁ : IsFrameShear T₁ D₀ X₀ D₁ X₁ U₁)
    (h₂ : IsFrameShear T₂ D₁ X₁ D₂ X₂ U₂) :
    IsFrameShear (T₂ * T₁) D₀ X₀ D₂ X₂ (U₁ + U₂) := by
  refine ⟨?_, ?_⟩
  · rw [matApp_mul, h₁.1, h₂.1]
  · rw [matApp_mul, h₁.2, matApp_add, matApp_smul, h₂.2, h₂.1, add_smul, add_assoc,
      add_comm (U₂ • X₂) (U₁ • X₂)]

/-- Chain product of `n` consecutive block transfers `T 0, ..., T (n - 1)`. -/
def blockTransferProd (T : ℕ → Matrix (Fin 2) (Fin 2) ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => T n * blockTransferProd T n

/-- Across `n` consecutive boundary frames `(D k, X k)` with common intermediate
complement choices, the composite transfer has shear equal to `∑_{k < n} U k`. -/
lemma isFrameShear_blockTransferProd (T : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (D X : ℕ → ℝ × ℝ) (U : ℕ → ℝ)
    (hstep : ∀ k : ℕ, IsFrameShear (T k) (D k) (X k) (D (k + 1)) (X (k + 1)) (U k)) :
    ∀ n : ℕ, IsFrameShear (blockTransferProd T n) (D 0) (X 0) (D n) (X n)
      (∑ k ∈ range n, U k)
  | 0 => by
      simp [IsFrameShear, blockTransferProd, matApp_one]
  | n + 1 => by
      rw [blockTransferProd, sum_range_succ]
      exact (isFrameShear_blockTransferProd T D X U hstep n).comp (hstep n)

/-! ## 3. Quantitative ordinary motion propagation (`R19` eq. (1) & L88–98) -/

/-- Output-depth cancellation and geometric summation for propagated nonlinear block
errors (`R19` L92–97): when block `k` starts at depth `l k ≥ m + k` (`1`-separated starts),
ends at depth `m_end k`, has local error `err k ≤ |t| * exp(-m_end k - 16 * ε * l k)`, and
propagates to destination depth `m'` with transfer norm `transNorm k ≤ K_dest * exp(m_end k - m')`,
the intermediate output depth `m_end k` cancels identically and the total propagated error
is bounded by `K_dest * |t| * exp(-m' - 16 * ε * m) / (1 - exp(-16 * ε))`. -/
lemma arm_linear_error_propagation {n : ℕ} {m' m ε K_dest t : ℝ}
    (hε : 0 < ε) (hK : 0 ≤ K_dest)
    (l m_end transNorm err : ℕ → ℝ)
    (hsep : ∀ k < n, m + (k : ℝ) ≤ l k)
    (htrans : ∀ k < n, 0 ≤ transNorm k ∧ transNorm k ≤ K_dest * Real.exp (m_end k - m'))
    (herr : ∀ k < n, 0 ≤ err k ∧ err k ≤ |t| * Real.exp (-m_end k - 16 * ε * l k)) :
    ∑ k ∈ range n, transNorm k * err k ≤
      K_dest * |t| * Real.exp (-m' - 16 * ε * m) / (1 - Real.exp (-16 * ε)) := by
  have hr_lt : Real.exp (-16 * ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nonneg : 0 ≤ Real.exp (-16 * ε) := (Real.exp_pos _).le
  have h1 : ∑ k ∈ range n, transNorm k * err k ≤
      ∑ k ∈ range n, K_dest * |t| * Real.exp (-m' - 16 * ε * m) * (Real.exp (-16 * ε)) ^ k := by
    refine sum_le_sum fun k hk => ?_
    have hk' : k < n := mem_range.mp hk
    have hmul : transNorm k * err k ≤
        (K_dest * Real.exp (m_end k - m')) * (|t| * Real.exp (-m_end k - 16 * ε * l k)) :=
      mul_le_mul (htrans k hk').2 (herr k hk').2 (herr k hk').1
        (mul_nonneg hK (Real.exp_pos _).le)
    have hexp_le : Real.exp (-m_end k - 16 * ε * l k) ≤
        Real.exp (-m_end k - 16 * ε * (m + (k : ℝ))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hsep k hk']
    have hrew : (K_dest * Real.exp (m_end k - m')) *
        (|t| * Real.exp (-m_end k - 16 * ε * (m + (k : ℝ)))) =
        K_dest * |t| * Real.exp (-m' - 16 * ε * m) * (Real.exp (-16 * ε)) ^ k := by
      rw [← Real.exp_natCast_mul]
      calc (K_dest * Real.exp (m_end k - m')) *
            (|t| * Real.exp (-m_end k - 16 * ε * (m + (k : ℝ))))
          = K_dest * |t| * (Real.exp (m_end k - m') * Real.exp (-m_end k - 16 * ε * (m + (k : ℝ)))) := by ring
        _ = K_dest * |t| * Real.exp ((m_end k - m') + (-m_end k - 16 * ε * (m + (k : ℝ)))) := by
            rw [← Real.exp_add]
        _ = K_dest * |t| * Real.exp ((-m' - 16 * ε * m) + (k : ℝ) * (-16 * ε)) := by
            congr 2; ring
        _ = K_dest * |t| * Real.exp (-m' - 16 * ε * m) * Real.exp ((k : ℝ) * (-16 * ε)) := by
            rw [Real.exp_add]; ring
    calc transNorm k * err k
        ≤ (K_dest * Real.exp (m_end k - m')) * (|t| * Real.exp (-m_end k - 16 * ε * l k)) := hmul
      _ ≤ (K_dest * Real.exp (m_end k - m')) *
          (|t| * Real.exp (-m_end k - 16 * ε * (m + (k : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK (Real.exp_pos _).le)
          exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg t)
      _ = K_dest * |t| * Real.exp (-m' - 16 * ε * m) * (Real.exp (-16 * ε)) ^ k := hrew
  rw [← mul_sum] at h1
  have hgeom : ∑ k ∈ range n, (Real.exp (-16 * ε)) ^ k ≤ (1 - Real.exp (-16 * ε))⁻¹ := by
    rw [geom_sum_eq hr_lt.ne]
    have hpos : 0 < 1 - Real.exp (-16 * ε) := by linarith
    have hpow_nonneg : 0 ≤ (Real.exp (-16 * ε)) ^ n := pow_nonneg hr_nonneg n
    have hrew2 : ((Real.exp (-16 * ε)) ^ n - 1) / (Real.exp (-16 * ε) - 1) =
        (1 - (Real.exp (-16 * ε)) ^ n) / (1 - Real.exp (-16 * ε)) := by
      rw [← neg_sub (1 : ℝ) ((Real.exp (-16 * ε)) ^ n),
          ← neg_sub (1 : ℝ) (Real.exp (-16 * ε)), neg_div_neg_eq]
    rw [hrew2, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  calc ∑ k ∈ range n, transNorm k * err k
      ≤ K_dest * |t| * Real.exp (-m' - 16 * ε * m) * ∑ k ∈ range n, (Real.exp (-16 * ε)) ^ k := h1
    _ ≤ K_dest * |t| * Real.exp (-m' - 16 * ε * m) * (1 - Real.exp (-16 * ε))⁻¹ := by
        refine mul_le_mul_of_nonneg_left hgeom ?_
        exact mul_nonneg (mul_nonneg hK (abs_nonneg t)) (Real.exp_pos _).le
    _ = K_dest * |t| * Real.exp (-m' - 16 * ε * m) / (1 - Real.exp (-16 * ε)) :=
        div_eq_mul_inv _ _

/-! ## 4. Holomorphic Taylor removal `[U]_q` and Cauchy remainder bounds (`R19` L100–103) -/

/-- `k`-fold iterated difference quotient `dslope` at `0 : ℂ`, satisfying
`U z = ∑_{j ≤ q} (iteratedDslope U j 0) z^j + z^(q + 1) * iteratedDslope U (q + 1) z`. -/
noncomputable def iteratedDslope (U : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => U
  | k + 1 => dslope (iteratedDslope U k) 0

/-- Degree-`q` Taylor polynomial of `U : ℂ → ℂ` at `0` expressed via `iteratedDslope`. -/
noncomputable def taylorPolyZero (U : ℂ → ℂ) (q : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ range (q + 1), iteratedDslope U k 0 * z ^ k

/-- Taylor remainder `[U]_q(z) = U(z) - T_q U(z)` removing terms through degree `q` at `0`. -/
noncomputable def taylorRemZero (U : ℂ → ℂ) (q : ℕ) (z : ℂ) : ℂ :=
  U z - taylorPolyZero U q z

lemma sub_zero_mul_dslope (g : ℂ → ℂ) (z : ℂ) :
    z * dslope g 0 z = g z - g 0 := by
  have h := sub_smul_dslope g 0 z
  simpa only [sub_zero, smul_eq_mul] using h

/-- Exact algebraic factorization `[U]_q(z) = z^(q + 1) * iteratedDslope U (q + 1) z`
valid at every `z ∈ ℂ` (including `z = 0`). -/
lemma taylorRemZero_eq_pow_mul (U : ℂ → ℂ) :
    ∀ (q : ℕ) (z : ℂ), taylorRemZero U q z = z ^ (q + 1) * iteratedDslope U (q + 1) z
  | 0, z => by
      unfold taylorRemZero taylorPolyZero
      rw [range_one, sum_singleton, pow_zero, mul_one, zero_add, pow_one]
      exact (sub_zero_mul_dslope U z).symm
  | q + 1, z => by
      unfold taylorRemZero taylorPolyZero
      rw [sum_range_succ, ← sub_sub]
      change taylorRemZero U q z - iteratedDslope U (q + 1) 0 * z ^ (q + 1) = _
      rw [taylorRemZero_eq_pow_mul U q z]
      have hd := sub_zero_mul_dslope (iteratedDslope U (q + 1)) z
      change z * iteratedDslope U (q + 2) z =
        iteratedDslope U (q + 1) z - iteratedDslope U (q + 1) 0 at hd
      calc z ^ (q + 1) * iteratedDslope U (q + 1) z - iteratedDslope U (q + 1) 0 * z ^ (q + 1)
          = z ^ (q + 1) * (iteratedDslope U (q + 1) z - iteratedDslope U (q + 1) 0) := by ring
        _ = z ^ (q + 1) * (z * iteratedDslope U (q + 2) z) := by rw [← hd]
        _ = z ^ (q + 1 + 1) * iteratedDslope U (q + 2) z := by rw [pow_succ]; ring

lemma differentiableOn_iteratedDslope {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U Ω) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDslope U k) Ω
  | 0 => hU
  | k + 1 => by
      simpa only [iteratedDslope] using
        (Complex.differentiableOn_dslope (hΩ.mem_nhds h0)).mpr
          (differentiableOn_iteratedDslope hΩ h0 hU k)

lemma differentiableOn_taylorRemZero {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U Ω) (q : ℕ) :
    DifferentiableOn ℂ (taylorRemZero U q) Ω := by
  have hrew : taylorRemZero U q = fun z => z ^ (q + 1) * iteratedDslope U (q + 1) z := by
    funext z
    exact taylorRemZero_eq_pow_mul U q z
  rw [hrew]
  exact (differentiableOn_id.pow (q + 1)).mul (differentiableOn_iteratedDslope hΩ h0 hU (q + 1))

lemma norm_dslope_zero_le_of_closedBall {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {R M : ℝ} (hR : 0 < R) (hsub : closedBall (0 : ℂ) R ⊆ Ω)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g Ω)
    (hM : ∀ w ∈ closedBall (0 : ℂ) R, ‖g w‖ ≤ M) :
    ∀ z ∈ closedBall (0 : ℂ) R, ‖dslope g 0 z‖ ≤ (2 / R) * M := by
  have h0_mem : (0 : ℂ) ∈ Ω := hsub (mem_closedBall_self hR.le)
  have hd : DifferentiableOn ℂ (dslope g 0) Ω :=
    (Complex.differentiableOn_dslope (hΩ.mem_nhds h0_mem)).mpr hg
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 (mem_closedBall_self hR.le))
  have hsph : ∀ w ∈ frontier (ball (0 : ℂ) R), ‖dslope g 0 w‖ ≤ (2 / R) * M := by
    rw [frontier_ball (0 : ℂ) hR.ne']
    intro w hw
    have hw_norm : ‖w‖ = R := by simpa using hw
    have hw_ne : w ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hw_norm
      linarith
    rw [dslope_of_ne g hw_ne, slope_def_field, sub_zero, norm_div, hw_norm]
    have hnum : ‖g w - g 0‖ ≤ 2 * M := by
      calc ‖g w - g 0‖ ≤ ‖g w‖ + ‖g 0‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM w (sphere_subset_closedBall hw))
            (hM 0 (mem_closedBall_self hR.le))
        _ = 2 * M := by ring
    calc ‖g w - g 0‖ / R ≤ (2 * M) / R := div_le_div_of_nonneg_right hnum hR.le
      _ = (2 / R) * M := by ring
  intro z hz
  have hz_cl : z ∈ closure (ball (0 : ℂ) R) := by
    rwa [closure_ball (0 : ℂ) hR.ne']
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((hd.mono hsub).diffContOnCl_ball Subset.rfl) hsph hz_cl

lemma norm_iteratedDslope_le_of_closedBall {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {R M : ℝ} (hR : 0 < R) (hsub : closedBall (0 : ℂ) R ⊆ Ω)
    {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U Ω)
    (hM : ∀ w ∈ closedBall (0 : ℂ) R, ‖U w‖ ≤ M) :
    ∀ (k : ℕ), ∀ z ∈ closedBall (0 : ℂ) R, ‖iteratedDslope U k z‖ ≤ (2 / R) ^ k * M
  | 0, z, hz => by simpa [iteratedDslope] using hM z hz
  | k + 1, z, hz => by
      have h0_mem : (0 : ℂ) ∈ Ω := hsub (mem_closedBall_self hR.le)
      have hdk : DifferentiableOn ℂ (iteratedDslope U k) Ω :=
        differentiableOn_iteratedDslope hΩ h0_mem hU k
      have hstep := norm_dslope_zero_le_of_closedBall hΩ hR hsub hdk
        (norm_iteratedDslope_le_of_closedBall hΩ hR hsub hU hM k) z hz
      calc ‖iteratedDslope U (k + 1) z‖
          = ‖dslope (iteratedDslope U k) 0 z‖ := rfl
        _ ≤ (2 / R) * ((2 / R) ^ k * M) := hstep
        _ = (2 / R) ^ (k + 1) * M := by rw [pow_succ]; ring

/-- **Holomorphic Taylor remainder Cauchy estimate (`R19` L100–103):**
If `U` is holomorphic on an open neighborhood of `closedBall 0 R` (`R > 0`) and bounded by `M`
there, then on `closedBall 0 R` its degree-`q` Taylor remainder `[U]_q` satisfies
`‖taylorRemZero U q z‖ ≤ M * (2 / R)^(q + 1) * ‖z‖^(q + 1)`. -/
theorem norm_taylorRemZero_le_of_closedBall {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {R M : ℝ} (hR : 0 < R) (hsub : closedBall (0 : ℂ) R ⊆ Ω)
    {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U Ω)
    (hM : ∀ w ∈ closedBall (0 : ℂ) R, ‖U w‖ ≤ M)
    (q : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖taylorRemZero U q z‖ ≤ M * (2 / R) ^ (q + 1) * ‖z‖ ^ (q + 1) := by
  rw [taylorRemZero_eq_pow_mul, norm_mul, norm_pow]
  have hbound := norm_iteratedDslope_le_of_closedBall hΩ hR hsub hU hM (q + 1) z hz
  calc ‖z‖ ^ (q + 1) * ‖iteratedDslope U (q + 1) z‖
      ≤ ‖z‖ ^ (q + 1) * ((2 / R) ^ (q + 1) * M) :=
        mul_le_mul_of_nonneg_left hbound (pow_nonneg (norm_nonneg z) _)
    _ = M * (2 / R) ^ (q + 1) * ‖z‖ ^ (q + 1) := by ring

/-! ## 5. Deep-block summability and limiting inward shear `G = ∑_{i ≥ 0} [U_i^*]_4` (`R19` Part 2) -/

/-- Deep-block exponent selection (`R19` Part 1): for `1 ≤ λ < 2` and `A > 0`, choosing
`c = (2 - λ) / 40` and `q ≥ 4` with `(q + 1) c > A + 3` makes `exp((2 - c (q + 1)) m)`
geometrically summable across one-separated block depths `m : ℕ`. -/
theorem exists_arm_shear_degree (lam A : ℝ) (_hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (hA : 0 < A) :
    let c : ℝ := (2 - lam) / 40
    ∃ q : ℕ, 4 ≤ q ∧ 0 < c ∧ A + 3 < (q + 1 : ℝ) * c ∧
      Summable (fun m : ℕ => Real.exp ((2 - c * (q + 1 : ℝ)) * (m : ℝ))) := by
  intro c
  have hc : 0 < c := by
    dsimp [c]
    linarith
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt ((A + 3) / c)
  let q : ℕ := max 4 q₀
  have hq4 : 4 ≤ q := le_max_left 4 q₀
  have hqc : A + 3 < (q + 1 : ℝ) * c := by
    have hq' : (A + 3) / c < (q + 1 : ℝ) := by
      calc (A + 3) / c < (q₀ : ℝ) := hq₀
        _ ≤ (q : ℝ) := Nat.cast_le.mpr (le_max_right 4 q₀)
        _ < (q : ℝ) + 1 := lt_add_one _
    exact (div_lt_iff₀ hc).mp hq'
  refine ⟨q, hq4, hc, hqc, ?_⟩
  have hneg : 2 - c * (q + 1 : ℝ) < 0 := by nlinarith
  have hr0 : 0 ≤ Real.exp (2 - c * (q + 1 : ℝ)) := (Real.exp_pos _).le
  have hr1 : Real.exp (2 - c * (q + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr hneg
  have hgeom : Summable (fun m : ℕ => (Real.exp (2 - c * (q + 1 : ℝ))) ^ m) :=
    summable_geometric_of_lt_one hr0 hr1
  refine hgeom.congr fun m => ?_
  rw [← Real.exp_natCast_mul, mul_comm (m : ℝ)]

/-- **Normal convergence of the canonical inward shear series `G = ∑_{i ≥ 0} [U_i^*]_4`
(`R19` Part 2, L43 & L130):**
If each inward one-step shear `U_star i` is holomorphic on an open neighborhood of the
growing half-disk `closedBall 0 ((1/2) * exp(0.8 * χ * i))` (`0 < χ`) with modulus bounded
by `C * exp((2 * χ + η) * i)` (`0 ≤ η < 2 * χ`), then on every fixed disk `closedBall 0 T`
(from the tail index `N₀` where `T ≤ (1/2) * exp(0.8 * χ * i)` for `i ≥ N₀`), the degree-4
Taylor-subtracted series `∑_{i ≥ N₀} [U_star (N₀ + i)]_4` converges uniformly because
`5 * (0.8 * χ) = 4 * χ > 2 * χ + η`. -/
theorem tendstoUniformlyOn_inwardShearTail
    {χ η C T : ℝ} (_hχ : 0 < χ) (hη : η < 2 * χ) (hC : 0 ≤ C) (_hT : 0 ≤ T)
    (U_star : ℕ → ℂ → ℂ) (Ω : ℕ → Set ℂ)
    (hopen : ∀ i, IsOpen (Ω i))
    (N₀ : ℕ)
    (hT_rad : ∀ i ≥ N₀, T ≤ (1 / 2 : ℝ) * Real.exp ((4 / 5 : ℝ) * χ * (i : ℝ)))
    (hsub : ∀ i ≥ N₀,
      closedBall (0 : ℂ) ((1 / 2 : ℝ) * Real.exp ((4 / 5 : ℝ) * χ * (i : ℝ))) ⊆ Ω i)
    (hhol : ∀ i ≥ N₀, DifferentiableOn ℂ (U_star i) (Ω i))
    (hmod : ∀ i ≥ N₀,
      ∀ w ∈ closedBall (0 : ℂ) ((1 / 2 : ℝ) * Real.exp ((4 / 5 : ℝ) * χ * (i : ℝ))),
        ‖U_star i w‖ ≤ C * Real.exp ((2 * χ + η) * (i : ℝ))) :
    TendstoUniformlyOn
      (fun N z => ∑ k ∈ range N, taylorRemZero (U_star (N₀ + k)) 4 z)
      (fun z => ∑' k : ℕ, taylorRemZero (U_star (N₀ + k)) 4 z)
      atTop (closedBall (0 : ℂ) T) := by
  let α : ℝ := 2 * χ - η
  have hα : 0 < α := by dsimp [α]; linarith
  let K₀ : ℝ := C * 1024 * T ^ 5 * Real.exp (-α * (N₀ : ℝ))
  let u : ℕ → ℝ := fun k => K₀ * (Real.exp (-α)) ^ k
  have hu : Summable u := by
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left K₀
  refine tendstoUniformlyOn_tsum_nat hu fun k z hz => ?_
  have hi : N₀ ≤ N₀ + k := Nat.le_add_right N₀ k
  let R : ℝ := (1 / 2 : ℝ) * Real.exp ((4 / 5 : ℝ) * χ * ((N₀ + k : ℕ) : ℝ))
  have hR : 0 < R := by dsimp [R]; positivity
  have hzR : z ∈ closedBall (0 : ℂ) R :=
    closedBall_subset_closedBall (hT_rad (N₀ + k) hi) hz
  have hrem := norm_taylorRemZero_le_of_closedBall (hopen (N₀ + k)) hR
    (hsub (N₀ + k) hi) (hhol (N₀ + k) hi) (hmod (N₀ + k) hi) 4 hzR
  have hzT : ‖z‖ ≤ T := by simpa using hz
  have hpow : ‖z‖ ^ 5 ≤ T ^ 5 := pow_le_pow_left₀ (norm_nonneg z) hzT 5
  have hrew : C * Real.exp ((2 * χ + η) * ((N₀ + k : ℕ) : ℝ)) * (2 / R) ^ 5 * T ^ 5 = u k := by
    dsimp [R, u, K₀, α]
    have hdiv : 2 / ((1 / 2 : ℝ) * Real.exp ((4 / 5 : ℝ) * χ * ((N₀ + k : ℕ) : ℝ))) =
        4 * Real.exp (-((4 / 5 : ℝ) * χ * ((N₀ + k : ℕ) : ℝ))) := by
      rw [Real.exp_neg]
      field_simp
      ring
    rw [hdiv, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    have h45 : (4 : ℝ) ^ 5 = 1024 := by norm_num
    rw [h45, Nat.cast_add]
    calc C * Real.exp ((2 * χ + η) * ((N₀ : ℝ) + (k : ℝ))) *
          (1024 * Real.exp ((5 : ℕ) * (-((4 / 5 : ℝ) * χ * ((N₀ : ℝ) + (k : ℝ)))))) * T ^ 5
        = C * 1024 * T ^ 5 *
          (Real.exp ((2 * χ + η) * ((N₀ : ℝ) + (k : ℝ))) *
            Real.exp ((5 : ℕ) * (-((4 / 5 : ℝ) * χ * ((N₀ : ℝ) + (k : ℝ)))))) := by ring
      _ = C * 1024 * T ^ 5 *
          Real.exp (((2 * χ + η) * ((N₀ : ℝ) + (k : ℝ))) +
            (5 : ℝ) * (-((4 / 5 : ℝ) * χ * ((N₀ : ℝ) + (k : ℝ))))) := by
          rw [← Real.exp_add]; norm_cast
      _ = C * 1024 * T ^ 5 *
          Real.exp ((-(2 * χ - η) * (N₀ : ℝ)) + (k : ℝ) * (-(2 * χ - η))) := by
          congr 2; ring
      _ = C * 1024 * T ^ 5 * Real.exp (-(2 * χ - η) * (N₀ : ℝ)) *
          Real.exp ((k : ℝ) * (-(2 * χ - η))) := by
          rw [Real.exp_add]; ring
  calc ‖taylorRemZero (U_star (N₀ + k)) 4 z‖
      ≤ C * Real.exp ((2 * χ + η) * ((N₀ + k : ℕ) : ℝ)) * (2 / R) ^ 5 * ‖z‖ ^ 5 := hrem
    _ ≤ C * Real.exp ((2 * χ + η) * ((N₀ + k : ℕ) : ℝ)) * (2 / R) ^ 5 * T ^ 5 := by
        refine mul_le_mul_of_nonneg_left hpow ?_
        positivity
    _ = u k := hrew

/-- **Cutoff-plus-tail uniform limit principle (`R19` Part 2, L138–143, `[U_{oa}]_q → [G]_q`):**
If `f_n` decomposes for every cutoff `M` into a prefix `P_{M, n}` plus a deep-block tail,
where `P_{M, n} → P_M^*` uniformly on `S` as `n → ∞`, `P_M^* → G` uniformly on `S` as `M → ∞`,
and `‖f_n z - P_{M, n} z‖` is eventually bounded on `S` by `tailErr M → 0`, then
`f_n → G` uniformly on `S`. -/
theorem tendstoUniformlyOn_of_prefix_and_tail {α : Type*}
    {S : Set α} {f : ℕ → α → ℂ} {P : ℕ → ℕ → α → ℂ} {P_lim : ℕ → α → ℂ} {G : α → ℂ}
    {tailErr : ℕ → ℝ}
    (hpref : ∀ M : ℕ, TendstoUniformlyOn (P M) (P_lim M) atTop S)
    (hlim : TendstoUniformlyOn P_lim G atTop S)
    (htail : ∀ M : ℕ, ∀ᶠ n in atTop, ∀ z ∈ S, ‖f n z - P M n z‖ ≤ tailErr M)
    (herr : Tendsto tailErr atTop (𝓝 0)) :
    TendstoUniformlyOn f G atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  have h1 : ∀ᶠ M in atTop, ∀ z ∈ S, dist (G z) (P_lim M z) < ε / 3 :=
    Metric.tendstoUniformlyOn_iff.mp hlim (ε / 3) hε3
  have h2 : ∀ᶠ M in atTop, tailErr M < ε / 3 :=
    herr.eventually (gt_mem_nhds hε3)
  obtain ⟨M, hM1, hM2⟩ := (h1.and h2).exists
  have h3 : ∀ᶠ n in atTop, ∀ z ∈ S, dist (P_lim M z) (P M n z) < ε / 3 :=
    Metric.tendstoUniformlyOn_iff.mp (hpref M) (ε / 3) hε3
  filter_upwards [h3, htail M] with n hn3 hnt z hz
  have hd1 : dist (G z) (P_lim M z) < ε / 3 := hM1 z hz
  have hd2 : dist (P_lim M z) (P M n z) < ε / 3 := hn3 z hz
  have hd3 : dist (P M n z) (f n z) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (hnt z hz) hM2
  calc dist (G z) (f n z)
      ≤ dist (G z) (P_lim M z) + dist (P_lim M z) (P M n z) + dist (P M n z) (f n z) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hd1 hd2) hd3
    _ = ε := by ring

end SmallParameterStandardMap
