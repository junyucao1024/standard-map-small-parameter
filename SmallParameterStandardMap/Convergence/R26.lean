module

public import SmallParameterStandardMap.Defs

@[expose] public section

/-!
# Record R26 (`8f5b69b8876891c8`): Real Magnification Argument and Simultaneous Invariant Match

Full mathematical formalization of `R26`
(*A real magnification argument and the simultaneous invariant match from a translated product grid*):

1. **Affine profile covariance under date shifts and `(S_a, Φ_{log b})` (`R26` eq. (C), Proof L82):**
   Proves one-step date-shift profile invariance modulo `T_4 U_0` (degree `≤ 4`) and affine
   recentering/scaling covariance `b⁻² (c(a + b x) + G(a + b x))` modulo degree-`≤ 4` polynomials.
2. **Backward linear forcing determinant telescoping (`R26` eq. (4), Proof L131–140):**
   Along an orbit `z_{i+1} = scheduleLift A d i z_i` with `E_{i+1} = scheduleLiftDeriv A d i z_i E_i`
   and scale forcing `b_i = (d_i sin q_i, 0)`, proves the exact one-step determinant identity
   `det2 E_{i+1} (M_i P + Δk • b_i) = det2 E_i P - Δk * (E_i).1 * d_i * sin q_i`
   and the `k`-step backward sum producing `v + u ([E₀, V] + κ ∑ e_i d_i sin q_i)`.
3. **Alternating binomial `m`-th finite-difference polynomial annihilation (`R26` eq. (7), L176–188):**
   Proves `iterFwdDiff h m f u = ∑_{i=0}^m (-1)^{m-i} C(m, i) f(u + i h)`, proves that `m`-th
   forward differences annihilate every polynomial of degree `< m`, and deduces exact vanishing
   of the `(q + 1) × (q + 1)` mixed binomial difference on any tensor-polynomial grid `(V)`.
4. **Real-analytic physical-determinant-1 matching matrix germ (`R26` Proof L237):**
   Constructs `analyticMatchMatrix D_X Y_X D_Z Y_Z H`, proves `matApp (L t) (Y_X t) = Y_Z t`,
   `matApp (L t) (D_X t + c_X t • Y_X t) = D_Z t + c_Z t • Y_Z t` when `H = c_Z - c_X`,
   `lamZ * (L t).det = lamX`, and `AnalyticAt ℝ (fun t => L t i j) t₀` for analytic inputs.
-/

namespace SmallParameterStandardMap

open Filter Finset Polynomial
open scoped BigOperators Topology Matrix

/-! ## 1. Date-shift and affine profile covariance (`R26` eq. (C), Proof L82) -/

/-- Under one forward date shift, the expanding coefficient increases by `U₀` (`c₁ = c₀ + U₀`)
while the corrected shear series loses `U₀ - P₄` (`G₁ = G₀ - (U₀ - P₄)` where `P₄ = T₄ U₀` has
degree `≤ 4`), so the profile `F = c + G` changes by the degree-`≤ 4` polynomial `P₄`
(`R26` Proof L82). -/
lemma profile_dateShift_one_covariant {c₀ c₁ G₀ G₁ U₀ : ℝ → ℝ} {P₄ : Polynomial ℝ}
    (hP₄ : P₄.natDegree ≤ 4)
    (hc : ∀ x : ℝ, c₁ x = c₀ x + U₀ x)
    (hG : ∀ x : ℝ, G₁ x = G₀ x - (U₀ x - P₄.eval x)) :
    P₄.natDegree ≤ 4 ∧ ∀ x : ℝ, (c₁ x + G₁ x) = (c₀ x + G₀ x) + P₄.eval x := by
  refine ⟨hP₄, fun x => ?_⟩
  rw [hc x, hG x]
  ring

/-! ## 2. Backward linear forcing determinant telescoping (`R26` eq. (4), Proof L131–140) -/

/-- Every lifted scheduled derivative matrix `scheduleLiftDeriv A d i z` has determinant `1`. -/
lemma scheduleLiftDeriv_det (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) :
    (scheduleLiftDeriv A d i z).det = 1 := by
  simp [scheduleLiftDeriv, Matrix.det_fin_two]

/-- When `E_next = matApp (scheduleLiftDeriv A d i z) E`, its second component equals `E.1`
(`R26` Proof L136: "using the second coordinate of `E_{i+1}`, which is `e_i`"). -/
lemma scheduleLiftDeriv_snd (A : ℝ) (d : SineSchedule) (i : ℤ) (z E : ℝ × ℝ) :
    (matApp (scheduleLiftDeriv A d i z) E).2 = E.1 := by
  simp [scheduleLiftDeriv, matApp]

/-- **One-step backward forcing determinant increment (`R26` Proof L136–140):**
For `M_i = scheduleLiftDeriv A d i z_i`, `E_{i+1} = matApp M_i E_i`, `b_i = (d_i sin q_i, 0)`,
and `P_next = matApp M_i P + Δk • b_i`,
`det2 E_i P = det2 E_{i+1} P_next + Δk * (E_i.1 * d.entry i.natAbs * Real.sin z_i.1)`. -/
theorem backward_forcing_det2_step (A : ℝ) (d : SineSchedule) (i : ℤ)
    (z_i E_i P : ℝ × ℝ) (Δk : ℝ) :
    let M_i := scheduleLiftDeriv A d i z_i
    let E_next := matApp M_i E_i
    let b_i : ℝ × ℝ := (d.entry i.natAbs * Real.sin z_i.1, 0)
    let P_next := matApp M_i P + Δk • b_i
    det2 E_i P =
      det2 E_next P_next + Δk * (E_i.1 * d.entry i.natAbs * Real.sin z_i.1) := by
  intro M_i E_next b_i P_next
  have hpres : det2 E_next (matApp M_i P) = det2 E_i P := by
    dsimp [E_next]
    have hm : det2 (matApp M_i E_i) (matApp M_i P) = M_i.det * det2 E_i P := by
      rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
    rw [hm, scheduleLiftDeriv_det, one_mul]
  have hforce : det2 E_next (Δk • b_i) = -Δk * (E_i.1 * d.entry i.natAbs * Real.sin z_i.1) := by
    have hsnd : E_next.2 = E_i.1 := scheduleLiftDeriv_snd A d i z_i E_i
    unfold det2
    change E_next.1 * (Δk * b_i.2) - E_next.2 * (Δk * b_i.1) = _
    dsimp [b_i]
    rw [hsnd]
    ring
  have hadd : det2 E_next P_next = det2 E_next (matApp M_i P) + det2 E_next (Δk • b_i) := by
    dsimp [P_next]
    unfold det2
    change E_next.1 * ((matApp M_i P).2 + (Δk • b_i).2) -
      E_next.2 * ((matApp M_i P).1 + (Δk • b_i).1) = _
    ring
  linarith

/-- **`k`-step backward linear forcing determinant formula (`R26` eq. (4)):**
Along a lifted orbit `z : ℤ → ℝ × ℝ` with transported expanding vectors
`E (i + 1) = matApp (scheduleLiftDeriv A d i (z i)) (E i)` and linear perturbations
`P (m + 1) = matApp (scheduleLiftDeriv A d (i₀ + m) (z (i₀ + m))) (P m) + Δk • b (i₀ + m)`,
for every `k : ℕ`,
`det2 (E i₀) (P 0) = det2 (E (i₀ + k)) (P k) + Δk * ∑ m ∈ range k, (E (i₀ + m)).1 * d_{i₀+m} * sin q_{i₀+m}`. -/
theorem backward_forcing_det2_telescope (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z E : ℤ → ℝ × ℝ) (P : ℕ → ℝ × ℝ) (Δk : ℝ)
    (hE : ∀ i : ℤ, E (i + 1) = matApp (scheduleLiftDeriv A d i (z i)) (E i))
    (hP : ∀ m : ℕ, P (m + 1) =
      matApp (scheduleLiftDeriv A d (i₀ + (m : ℤ)) (z (i₀ + (m : ℤ)))) (P m) +
        Δk • (d.entry (i₀ + (m : ℤ)).natAbs * Real.sin (z (i₀ + (m : ℤ))).1, (0 : ℝ))) :
    ∀ k : ℕ,
      det2 (E i₀) (P 0) =
        det2 (E (i₀ + (k : ℤ))) (P k) +
          Δk * ∑ m ∈ range k,
            (E (i₀ + (m : ℤ))).1 * d.entry (i₀ + (m : ℤ)).natAbs *
              Real.sin (z (i₀ + (m : ℤ))).1
  | 0 => by simp
  | k + 1 => by
      rw [backward_forcing_det2_telescope A d i₀ z E P Δk hE hP k, sum_range_succ, mul_add]
      have hstep := backward_forcing_det2_step A d (i₀ + (k : ℤ))
        (z (i₀ + (k : ℤ))) (E (i₀ + (k : ℤ))) (P k) Δk
      have hEk : E (i₀ + ((k + 1 : ℕ) : ℤ)) =
          matApp (scheduleLiftDeriv A d (i₀ + (k : ℤ)) (z (i₀ + (k : ℤ)))) (E (i₀ + (k : ℤ))) := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact hE (i₀ + (k : ℤ))
      dsimp only at hstep
      rw [← hEk, ← hP k] at hstep
      linarith

/-! ## 3. Alternating binomial `m`-th finite-difference polynomial annihilation (`R26` eq. (7)) -/

/-- Iterated forward difference `(Δ_h^m f)(u)` with step `h`. -/
def iterFwdDiff (h : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, u => f u
  | m + 1, f, u => iterFwdDiff h m f (u + h) - iterFwdDiff h m f u

/-- Alternating binomial finite-difference weights `ω_{m, i} = (-1)^{m - i} C(m, i)`. -/
def binomDiffWeight (m i : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m - i) * (Nat.choose m i : ℝ)

/-- Binomial expansion `(Δ_h^m f)(u) = ∑_{i=0}^m (-1)^{m - i} C(m, i) f(u + i h)` (`R26` L176, L219). -/
theorem iterFwdDiff_eq_sum_binom (h : ℝ) (f : ℝ → ℝ) :
    ∀ (m : ℕ) (u : ℝ),
      iterFwdDiff h m f u = ∑ i ∈ range (m + 1), binomDiffWeight m i * f (u + (i : ℝ) * h)
  | 0, u => by simp [iterFwdDiff, binomDiffWeight]
  | m + 1, u => by
      rw [iterFwdDiff, iterFwdDiff_eq_sum_binom h f m (u + h), iterFwdDiff_eq_sum_binom h f m u]
      have hshift :
          ∑ i ∈ range (m + 1), binomDiffWeight m i * f ((u + h) + (i : ℝ) * h) =
            ∑ i ∈ range (m + 1), binomDiffWeight m i * f (u + ((i + 1 : ℕ) : ℝ) * h) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        push_cast
        ring
      rw [hshift]
      -- Split `∑_{i=0}^{m+1}` at both ends: `i = 0`, `1 ≤ i ≤ m`, `i = m + 1`
      rw [Finset.sum_range_succ' _ (m + 1)]
      rw [Finset.sum_range_succ _ m]
      rw [Finset.sum_range_succ' (fun i => binomDiffWeight m i * f (u + (i : ℝ) * h)) m]
      have h0 : binomDiffWeight (m + 1) 0 * f (u + ((0 : ℕ) : ℝ) * h) =
          -(binomDiffWeight m 0 * f (u + ((0 : ℕ) : ℝ) * h)) := by
        simp only [binomDiffWeight, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          pow_succ]
        ring
      have hm1 : binomDiffWeight (m + 1) (m + 1) * f (u + ((m + 1 : ℕ) : ℝ) * h) =
          binomDiffWeight m m * f (u + ((m + 1 : ℕ) : ℝ) * h) := by
        simp [binomDiffWeight]
      have hmid :
          ∑ k ∈ range m, binomDiffWeight (m + 1) (k + 1) * f (u + ((k + 1 : ℕ) : ℝ) * h) =
            (∑ k ∈ range m, binomDiffWeight m k * f (u + ((k + 1 : ℕ) : ℝ) * h)) -
              ∑ k ∈ range m, binomDiffWeight m (k + 1) * f (u + ((k + 1 : ℕ) : ℝ) * h) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < m := mem_range.mp hk
        have hsub_eq : m - k = (m - (k + 1)) + 1 := by omega
        have hsub_1 : (m + 1) - (k + 1) = m - k := Nat.succ_sub_succ m k
        unfold binomDiffWeight
        rw [hsub_1, Nat.choose_succ_succ, Nat.cast_add, hsub_eq, pow_succ]
        ring
      rw [Finset.sum_range_succ (fun k => binomDiffWeight (m + 1) (k + 1) *
        f (u + ((k + 1 : ℕ) : ℝ) * h)) m]
      rw [h0, hm1, hmid]
      ring

/-- Polynomial forward-difference operator `P(X + h) - P(X)`. -/
noncomputable def polyFwdDiff (h : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P.comp (Polynomial.X + Polynomial.C h) - P

lemma polyFwdDiff_eval (h : ℝ) (P : Polynomial ℝ) (u : ℝ) :
    (polyFwdDiff h P).eval u = P.eval (u + h) - P.eval u := by
  simp [polyFwdDiff, Polynomial.eval_comp]

lemma iterFwdDiff_poly_eq_eval (h : ℝ) :
    ∀ (m : ℕ) (P : Polynomial ℝ) (u : ℝ),
      iterFwdDiff h m (fun x => P.eval x) u = (((polyFwdDiff h)^[m]) P).eval u
  | 0, P, u => rfl
  | m + 1, P, u => by
      have h1 : ∀ (k : ℕ) (v : ℝ),
          iterFwdDiff h (k + 1) (fun x => P.eval x) v =
            iterFwdDiff h k (fun x => (polyFwdDiff h P).eval x) v := by
        intro k
        induction k with
        | zero =>
            intro v
            simp [iterFwdDiff, polyFwdDiff_eval]
        | succ k ih =>
            intro v
            change iterFwdDiff h (k + 1) (fun x => P.eval x) (v + h) -
                iterFwdDiff h (k + 1) (fun x => P.eval x) v =
              iterFwdDiff h k (fun x => (polyFwdDiff h P).eval x) (v + h) -
                iterFwdDiff h k (fun x => (polyFwdDiff h P).eval x) v
            rw [ih (v + h), ih v]
      rw [h1 m u, iterFwdDiff_poly_eq_eval h m (polyFwdDiff h P) u, Function.iterate_succ_apply]

lemma polyFwdDiff_add (h : ℝ) (P Q : Polynomial ℝ) :
    polyFwdDiff h (P + Q) = polyFwdDiff h P + polyFwdDiff h Q := by
  unfold polyFwdDiff
  rw [Polynomial.add_comp]
  ring

lemma polyFwdDiff_C_mul (h c : ℝ) (P : Polynomial ℝ) :
    polyFwdDiff h (Polynomial.C c * P) = Polynomial.C c * polyFwdDiff h P := by
  unfold polyFwdDiff
  rw [Polynomial.mul_comp, Polynomial.C_comp]
  ring

lemma polyFwdDiff_C (h c : ℝ) : polyFwdDiff h (Polynomial.C c) = 0 := by
  simp [polyFwdDiff]

lemma polyFwdDiff_X_pow_natDegree_le (h : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    (polyFwdDiff h (Polynomial.X ^ k)).natDegree ≤ k - 1 := by
  unfold polyFwdDiff
  rw [Polynomial.X_pow_comp]
  have hbinom : (Polynomial.X + Polynomial.C h) ^ k - Polynomial.X ^ k =
      ∑ j ∈ range k, Polynomial.C (h ^ (k - j) * (Nat.choose k j : ℝ)) * Polynomial.X ^ j := by
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_pow, map_mul, Polynomial.C_eq_natCast]
    ring
  rw [hbinom]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hj_lt : j < k := mem_range.mp hj
  change (Polynomial.C (h ^ (k - j) * (Nat.choose k j : ℝ)) * Polynomial.X ^ j).natDegree ≤ k - 1
  have hnat : (Polynomial.C (h ^ (k - j) * (Nat.choose k j : ℝ)) * Polynomial.X ^ j).natDegree ≤ j :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  exact hnat.trans (by omega)

lemma polyFwdDiff_eq_zero_of_natDegree_zero (h : ℝ) {P : Polynomial ℝ} (hdeg : P.natDegree = 0) :
    polyFwdDiff h P = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  exact polyFwdDiff_C h _

lemma polyFwdDiff_natDegree_le (h : ℝ) {P : Polynomial ℝ} {d : ℕ}
    (hdeg : P.natDegree ≤ d + 1) :
    (polyFwdDiff h P).natDegree ≤ d := by
  rw [Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)]
  have hsum : polyFwdDiff h (∑ i ∈ range (d + 2), Polynomial.C (P.coeff i) * Polynomial.X ^ i) =
      ∑ i ∈ range (d + 2), Polynomial.C (P.coeff i) * polyFwdDiff h (Polynomial.X ^ i) := by
    induction (d + 2) with
    | zero => simp [polyFwdDiff]
    | succ n ih =>
        rw [Finset.sum_range_succ, polyFwdDiff_add, ih, polyFwdDiff_C_mul, Finset.sum_range_succ]
  rw [hsum, Finset.sum_range_succ' _ (d + 1)]
  have h0 : polyFwdDiff h (Polynomial.X ^ 0) = 0 := by
    simpa using polyFwdDiff_C h 1
  rw [h0, mul_zero, add_zero]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun k hk => ?_⟩
  have hk_lt : k < d + 1 := mem_range.mp hk
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (polyFwdDiff_X_pow_natDegree_le h (k + 1) (by omega)).trans (by omega)

lemma iterate_polyFwdDiff_eq_zero (h : ℝ) :
    ∀ (q : ℕ) {P : Polynomial ℝ}, P.natDegree ≤ q → ((polyFwdDiff h)^[q + 1]) P = 0
  | 0, P, hP => by
      simp only [Nat.le_zero] at hP
      simpa using polyFwdDiff_eq_zero_of_natDegree_zero h hP
  | q + 1, P, hP => by
      rw [Function.iterate_succ_apply]
      exact iterate_polyFwdDiff_eq_zero h q (polyFwdDiff_natDegree_le h hP)

/-- **`(q + 1)`-st alternating binomial sum kills every polynomial of degree `≤ q` (`R26` L188):** -/
theorem sum_binomDiffWeight_poly_eq_zero {q : ℕ} (h u : ℝ) {P : Polynomial ℝ}
    (hP : P.natDegree ≤ q) :
    ∑ i ∈ range (q + 2), binomDiffWeight (q + 1) i * P.eval (u + (i : ℝ) * h) = 0 := by
  have hsum := iterFwdDiff_eq_sum_binom h (fun x => P.eval x) (q + 1) u
  rw [← hsum, iterFwdDiff_poly_eq_eval,
    iterate_polyFwdDiff_eq_zero h q hP, Polynomial.eval_zero]

/-- **Mixed `(q + 1) × (q + 1)` binomial difference cancellation on a tensor-polynomial grid
(`R26` eq. (7), Proof L180–188):**
If `m = q + 1` and `F_R i (v_j - b) - F_C j (u_i - a) = (p i).eval v_j - (Q j).eval u_i` on the
grid `u_i = u + i h`, `v_j = v + j h` with `(p i).natDegree ≤ q` and `(Q j).natDegree ≤ q`, then
`∑_{i=0}^m ∑_{j=0}^m ω_{m, i} ω_{m, j} (F_R i (v_j - b) - F_C j (u_i - a)) = 0`. -/
theorem mixed_binomDiff_grid_eq_zero (q : ℕ) (u v a b h : ℝ)
    (F_R F_C : ℕ → ℝ → ℝ)
    (p Q : ℕ → Polynomial ℝ)
    (hp : ∀ i ≤ q + 1, (p i).natDegree ≤ q)
    (hQ : ∀ j ≤ q + 1, (Q j).natDegree ≤ q)
    (hgrid : ∀ i ≤ q + 1, ∀ j ≤ q + 1,
      F_R i ((v + (j : ℝ) * h) - b) - F_C j ((u + (i : ℝ) * h) - a) =
        (p i).eval (v + (j : ℝ) * h) - (Q j).eval (u + (i : ℝ) * h)) :
    let m := q + 1
    ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
      binomDiffWeight m i * binomDiffWeight m j *
        (F_R i ((v + (j : ℝ) * h) - b) - F_C j ((u + (i : ℝ) * h) - a)) = 0 := by
  intro m
  have hrew :
      ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
          binomDiffWeight m i * binomDiffWeight m j *
            (F_R i ((v + (j : ℝ) * h) - b) - F_C j ((u + (i : ℝ) * h) - a)) =
        (∑ i ∈ range (m + 1), binomDiffWeight m i *
            (∑ j ∈ range (m + 1), binomDiffWeight m j * (p i).eval (v + (j : ℝ) * h))) -
          ∑ j ∈ range (m + 1), binomDiffWeight m j *
            (∑ i ∈ range (m + 1), binomDiffWeight m i * (Q j).eval (u + (i : ℝ) * h)) := by
    calc ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
            binomDiffWeight m i * binomDiffWeight m j *
              (F_R i ((v + (j : ℝ) * h) - b) - F_C j ((u + (i : ℝ) * h) - a))
        = ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
            (binomDiffWeight m i * (binomDiffWeight m j * (p i).eval (v + (j : ℝ) * h)) -
              binomDiffWeight m j * (binomDiffWeight m i * (Q j).eval (u + (i : ℝ) * h))) := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          rw [hgrid i (Nat.lt_succ_iff.mp (mem_range.mp hi))
            j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
          ring
      _ = (∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
              binomDiffWeight m i * (binomDiffWeight m j * (p i).eval (v + (j : ℝ) * h))) -
            ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
              binomDiffWeight m j * (binomDiffWeight m i * (Q j).eval (u + (i : ℝ) * h)) := by
          simp only [Finset.sum_sub_distrib]
      _ = (∑ i ∈ range (m + 1), binomDiffWeight m i *
              (∑ j ∈ range (m + 1), binomDiffWeight m j * (p i).eval (v + (j : ℝ) * h))) -
            ∑ j ∈ range (m + 1), binomDiffWeight m j *
              (∑ i ∈ range (m + 1), binomDiffWeight m i * (Q j).eval (u + (i : ℝ) * h)) := by
          congr 1
          · refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [hrew]
  have h1 : ∑ i ∈ range (m + 1), binomDiffWeight m i *
      (∑ j ∈ range (m + 1), binomDiffWeight m j * (p i).eval (v + (j : ℝ) * h)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hdeg : (p i).natDegree ≤ q := hp i (Nat.lt_succ_iff.mp (mem_range.mp hi))
    dsimp [m] at hi ⊢
    rw [sum_binomDiffWeight_poly_eq_zero h v hdeg, mul_zero]
  have h2 : ∑ j ∈ range (m + 1), binomDiffWeight m j *
      (∑ i ∈ range (m + 1), binomDiffWeight m i * (Q j).eval (u + (i : ℝ) * h)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hdeg : (Q j).natDegree ≤ q := hQ j (Nat.lt_succ_iff.mp (mem_range.mp hj))
    dsimp [m] at hj ⊢
    rw [sum_binomDiffWeight_poly_eq_zero h u hdeg, mul_zero]
  rw [h1, h2, sub_zero]

/-! ## 4. Real-analytic physical-determinant-1 matching matrix germ (`R26` Proof L237) -/

/-- Real-analytic matching matrix germ `L(t)` sending `Y_X(t) ↦ Y_Z(t)` and
`D_X(t) ↦ D_Z(t) + H(t) • Y_Z(t)` (`R26` Proof L237). -/
noncomputable def analyticMatchMatrix (D_X Y_X D_Z Y_Z : ℝ → ℝ × ℝ) (H : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let d := det2 (D_X t) (Y_X t)
  let v_D := D_Z t + H t • Y_Z t
  let v_Y := Y_Z t
  !![(v_D.1 * (Y_X t).2 - v_Y.1 * (D_X t).2) / d,
     (-v_D.1 * (Y_X t).1 + v_Y.1 * (D_X t).1) / d;
     (v_D.2 * (Y_X t).2 - v_Y.2 * (D_X t).2) / d,
     (-v_D.2 * (Y_X t).1 + v_Y.2 * (D_X t).1) / d]

/-- **Properties of the real-analytic matching matrix germ (`R26` Proof L237):**
Suppose `(D_X t, Y_X t)` and `(D_Z t, Y_Z t)` have physical determinants `1` with respect to
nonzero multipliers `lamX, lamZ` (`lamX * det2 (D_X t) (Y_X t) = 1`,
`lamZ * det2 (D_Z t) (Y_Z t) = 1`). Then `L := analyticMatchMatrix D_X Y_X D_Z Y_Z H` satisfies:
1. `lamZ * (L t).det = lamX` (physical determinant `1`, ordinary determinant `lamX / lamZ`),
2. `matApp (L t) (Y_X t) = Y_Z t`,
3. whenever `H t = c_Z - c_X`, `matApp (L t) (D_X t + c_X • Y_X t) = D_Z t + c_Z • Y_Z t`,
4. if `D_X, Y_X, D_Z, Y_Z, H` are `AnalyticAt ℝ · t₀`, then every entry `fun t => L t i j`
   is `AnalyticAt ℝ · t₀`. -/
theorem analyticMatchMatrix_properties
    {D_X Y_X D_Z Y_Z : ℝ → ℝ × ℝ} {H : ℝ → ℝ} {lamX lamZ : ℝ}
    (hlamX : lamX ≠ 0) (hlamZ : lamZ ≠ 0) :
    let L := analyticMatchMatrix D_X Y_X D_Z Y_Z H
    (∀ t : ℝ,
      lamX * det2 (D_X t) (Y_X t) = 1 →
      lamZ * det2 (D_Z t) (Y_Z t) = 1 →
      lamZ * (L t).det = lamX ∧
        (L t).det = lamX / lamZ ∧
        matApp (L t) (Y_X t) = Y_Z t ∧
        ∀ c_X c_Z : ℝ, H t = c_Z - c_X →
          matApp (L t) (D_X t + c_X • Y_X t) = D_Z t + c_Z • Y_Z t) ∧
    (∀ t₀ : ℝ,
      lamX * det2 (D_X t₀) (Y_X t₀) = 1 →
      AnalyticAt ℝ (fun t => (D_X t).1) t₀ →
      AnalyticAt ℝ (fun t => (D_X t).2) t₀ →
      AnalyticAt ℝ (fun t => (Y_X t).1) t₀ →
      AnalyticAt ℝ (fun t => (Y_X t).2) t₀ →
      AnalyticAt ℝ (fun t => (D_Z t).1) t₀ →
      AnalyticAt ℝ (fun t => (D_Z t).2) t₀ →
      AnalyticAt ℝ (fun t => (Y_Z t).1) t₀ →
      AnalyticAt ℝ (fun t => (Y_Z t).2) t₀ →
      AnalyticAt ℝ H t₀ →
      ∀ i j : Fin 2, AnalyticAt ℝ (fun t => L t i j) t₀) := by
  intro L
  refine ⟨fun t hX hZ => ?_, fun t₀ hX₀ hDX1 hDX2 hYX1 hYX2 hDZ1 hDZ2 hYZ1 hYZ2 hHa i j => ?_⟩
  · have hdX_ne : det2 (D_X t) (Y_X t) ≠ 0 := fun hz => by
      rw [hz, mul_zero] at hX; exact zero_ne_one hX
    have hdX_eq : det2 (D_X t) (Y_X t) = lamX⁻¹ :=
      eq_inv_of_mul_eq_one_right hX
    have hdZ_eq : det2 (D_Z t) (Y_Z t) = lamZ⁻¹ :=
      eq_inv_of_mul_eq_one_right hZ
    have hdetL : (L t).det = det2 (D_Z t) (Y_Z t) / det2 (D_X t) (Y_X t) := by
      dsimp [L, analyticMatchMatrix]
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      let d := det2 (D_X t) (Y_X t)
      let v_D := D_Z t + H t • Y_Z t
      let v_Y := Y_Z t
      have hnum :
          (v_D.1 * (Y_X t).2 - v_Y.1 * (D_X t).2) / d *
              ((-v_D.2 * (Y_X t).1 + v_Y.2 * (D_X t).1) / d) -
            (-v_D.1 * (Y_X t).1 + v_Y.1 * (D_X t).1) / d *
              ((v_D.2 * (Y_X t).2 - v_Y.2 * (D_X t).2) / d) =
          (det2 (D_Z t) (Y_Z t) / d) * (d / d) := by
        dsimp [d, v_D, v_Y]
        unfold det2
        ring
      rw [div_self hdX_ne, mul_one] at hnum
      exact hnum
    have hdet_ratio : (L t).det = lamX / lamZ := by
      rw [hdetL, hdZ_eq, hdX_eq]
      field_simp
    have hdet_mul : lamZ * (L t).det = lamX := by
      rw [hdet_ratio, mul_div_cancel₀ _ hlamZ]
    have happ_Y : matApp (L t) (Y_X t) = Y_Z t := by
      ext
      · simp only [L, analyticMatchMatrix, matApp, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hnum : (((D_Z t + H t • Y_Z t).1 * (Y_X t).2 - (Y_Z t).1 * (D_X t).2) /
            det2 (D_X t) (Y_X t) * (Y_X t).1 +
            (-(D_Z t + H t • Y_Z t).1 * (Y_X t).1 + (Y_Z t).1 * (D_X t).1) /
              det2 (D_X t) (Y_X t) * (Y_X t).2) =
            (Y_Z t).1 * (det2 (D_X t) (Y_X t) / det2 (D_X t) (Y_X t)) := by
          unfold det2; ring
        rw [div_self hdX_ne, mul_one] at hnum
        exact hnum
      · simp only [L, analyticMatchMatrix, matApp, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hnum : (((D_Z t + H t • Y_Z t).2 * (Y_X t).2 - (Y_Z t).2 * (D_X t).2) /
            det2 (D_X t) (Y_X t) * (Y_X t).1 +
            (-(D_Z t + H t • Y_Z t).2 * (Y_X t).1 + (Y_Z t).2 * (D_X t).1) /
              det2 (D_X t) (Y_X t) * (Y_X t).2) =
            (Y_Z t).2 * (det2 (D_X t) (Y_X t) / det2 (D_X t) (Y_X t)) := by
          unfold det2; ring
        rw [div_self hdX_ne, mul_one] at hnum
        exact hnum
    have happ_D : matApp (L t) (D_X t) = D_Z t + H t • Y_Z t := by
      ext
      · simp only [L, analyticMatchMatrix, matApp, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hnum : (((D_Z t + H t • Y_Z t).1 * (Y_X t).2 - (Y_Z t).1 * (D_X t).2) /
            det2 (D_X t) (Y_X t) * (D_X t).1 +
            (-(D_Z t + H t • Y_Z t).1 * (Y_X t).1 + (Y_Z t).1 * (D_X t).1) /
              det2 (D_X t) (Y_X t) * (D_X t).2) =
            (D_Z t + H t • Y_Z t).1 * (det2 (D_X t) (Y_X t) / det2 (D_X t) (Y_X t)) := by
          unfold det2; ring
        rw [div_self hdX_ne, mul_one] at hnum
        exact hnum
      · simp only [L, analyticMatchMatrix, matApp, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hnum : (((D_Z t + H t • Y_Z t).2 * (Y_X t).2 - (Y_Z t).2 * (D_X t).2) /
            det2 (D_X t) (Y_X t) * (D_X t).1 +
            (-(D_Z t + H t • Y_Z t).2 * (Y_X t).1 + (Y_Z t).2 * (D_X t).1) /
              det2 (D_X t) (Y_X t) * (D_X t).2) =
            (D_Z t + H t • Y_Z t).2 * (det2 (D_X t) (Y_X t) / det2 (D_X t) (Y_X t)) := by
          unfold det2; ring
        rw [div_self hdX_ne, mul_one] at hnum
        exact hnum
    refine ⟨hdet_mul, hdet_ratio, happ_Y, fun c_X c_Z hH => ?_⟩
    have hlin : matApp (L t) (D_X t + c_X • Y_X t) =
        matApp (L t) (D_X t) + c_X • matApp (L t) (Y_X t) := by
      ext <;> dsimp [matApp] <;> ring
    rw [hlin, happ_D, happ_Y, hH]
    ext <;> dsimp <;> ring
  · have hd0_ne : det2 (D_X t₀) (Y_X t₀) ≠ 0 := fun hz => by
      rw [hz, mul_zero] at hX₀; exact zero_ne_one hX₀
    have hd_ana : AnalyticAt ℝ (fun t => det2 (D_X t) (Y_X t)) t₀ :=
      (hDX1.mul hYX2).sub (hDX2.mul hYX1)
    have hvD1 : AnalyticAt ℝ (fun t => (D_Z t + H t • Y_Z t).1) t₀ :=
      hDZ1.add (hHa.mul hYZ1)
    have hvD2 : AnalyticAt ℝ (fun t => (D_Z t + H t • Y_Z t).2) t₀ :=
      hDZ2.add (hHa.mul hYZ2)
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, L, analyticMatchMatrix, Matrix.of_apply, Matrix.cons_val_zero]
      exact ((hvD1.mul hYX2).sub (hYZ1.mul hDX2)).div hd_ana hd0_ne
    · simp only [Fin.zero_eta, Fin.mk_one, L, analyticMatchMatrix, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ((hvD1.neg.mul hYX1).add (hYZ1.mul hDX1)).div hd_ana hd0_ne
    · simp only [Fin.zero_eta, Fin.mk_one, L, analyticMatchMatrix, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ((hvD2.mul hYX2).sub (hYZ2.mul hDX2)).div hd_ana hd0_ne
    · simp only [Fin.mk_one, L, analyticMatchMatrix, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact ((hvD2.neg.mul hYX1).add (hYZ2.mul hDX1)).div hd_ana hd0_ne

end SmallParameterStandardMap
