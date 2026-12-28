module

public import SmallParameterStandardMap.Rigidity.R10.Step1a2_ProjBounds

@[expose] public section

/-!
# Track 5 (`R10`, Stage 1b1, `≤ 600` lines): Weighted Hyperbolic Shadowing Contraction

Implements the linear Green operator and nonlinear contraction step of the uniform hyperbolic
closing lemma (`R10` L92–106, `R09` L116–125):
1. `edgeDist n j := min j (n - j)` and `weightedNorm n α v := max_j exp(α D_j) ‖v_j‖`.
2. `sin_rem_lip`: exact Lipschitz bound `|sin(q + h) - sin(q + h') - (h - h') cos q| ≤ max(|h|, |h'|) |h - h'|`.
3. `greenSumS`, `greenSumU`: uniform exponential summation bounds mapping `‖·‖_{2a/3}` into
   `‖·‖_{a/3}` with constants depending ONLY on `(χ₀, C)` (independent of `n`).
4. `closing_contraction_fixedPoint`: standalone 25-line Banach fixed-point theorem on a closed
   weighted ball in `Fin (n + 1) → ℝ × ℝ`, yielding a unique shadowing orbit `v*(s_in, u_out)` with
   exact nonlinear recurrence `z_{j+1} + v_{j+1} = f_j(z_j + v_j)` and exact boundary conditions
   `sCoord v_0 = s_in`, `uCoord (v_n + Δ) = u_out`.
-/
set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R10

open Filter Set MeasureTheory Topology
open scoped ENNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08

/-! ### 1. Frame coordinates, edge distance, and weighted sup-norm -/

/-- Unstable coordinate of `v` in the `(E₀, Y₀)` frame. -/
def uCoord (E₀ Y₀ v : ℝ × ℝ) : ℝ := det2 v Y₀ / det2 E₀ Y₀

/-- Stable coordinate of `v` in the `(E₀, Y₀)` frame. -/
def sCoord (E₀ Y₀ v : ℝ × ℝ) : ℝ := det2 E₀ v / det2 E₀ Y₀

lemma frame_decomp {E₀ Y₀ : ℝ × ℝ} (hdet : det2 E₀ Y₀ ≠ 0) (v : ℝ × ℝ) :
    v = uCoord E₀ Y₀ v • E₀ + sCoord E₀ Y₀ v • Y₀ :=
  cramer_decomp hdet v

lemma uCoord_add (E₀ Y₀ u v : ℝ × ℝ) :
    uCoord E₀ Y₀ (u + v) = uCoord E₀ Y₀ u + uCoord E₀ Y₀ v := by
  unfold uCoord det2; simp only [Prod.fst_add, Prod.snd_add]; ring

lemma sCoord_add (E₀ Y₀ u v : ℝ × ℝ) :
    sCoord E₀ Y₀ (u + v) = sCoord E₀ Y₀ u + sCoord E₀ Y₀ v := by
  unfold sCoord det2; simp only [Prod.fst_add, Prod.snd_add]; ring

lemma uCoord_sub (E₀ Y₀ u v : ℝ × ℝ) :
    uCoord E₀ Y₀ (u - v) = uCoord E₀ Y₀ u - uCoord E₀ Y₀ v := by
  unfold uCoord det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring

lemma sCoord_sub (E₀ Y₀ u v : ℝ × ℝ) :
    sCoord E₀ Y₀ (u - v) = sCoord E₀ Y₀ u - sCoord E₀ Y₀ v := by
  unfold sCoord det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring

lemma uCoord_smul (E₀ Y₀ : ℝ × ℝ) (c : ℝ) (v : ℝ × ℝ) :
    uCoord E₀ Y₀ (c • v) = c * uCoord E₀ Y₀ v := by
  unfold uCoord det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma sCoord_smul (E₀ Y₀ : ℝ × ℝ) (c : ℝ) (v : ℝ × ℝ) :
    sCoord E₀ Y₀ (c • v) = c * sCoord E₀ Y₀ v := by
  unfold sCoord det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma uCoord_E₀ {E₀ Y₀ : ℝ × ℝ} (hdet : det2 E₀ Y₀ ≠ 0) : uCoord E₀ Y₀ E₀ = 1 :=
  div_self hdet

lemma uCoord_Y₀ (E₀ Y₀ : ℝ × ℝ) : uCoord E₀ Y₀ Y₀ = 0 := by
  unfold uCoord det2; ring

lemma sCoord_E₀ (E₀ Y₀ : ℝ × ℝ) : sCoord E₀ Y₀ E₀ = 0 := by
  unfold sCoord det2; ring

lemma sCoord_Y₀ {E₀ Y₀ : ℝ × ℝ} (hdet : det2 E₀ Y₀ ≠ 0) : sCoord E₀ Y₀ Y₀ = 1 :=
  div_self hdet

lemma abs_uCoord_le {E₀ Y₀ : ℝ × ℝ} {C : ℝ} (hC : 0 < C)
    (hY1 : norm2 Y₀ = 1) (hdet : C⁻¹ ≤ |det2 E₀ Y₀|) (v : ℝ × ℝ) :
    |uCoord E₀ Y₀ v| ≤ 2 * C * norm2 v := by
  unfold uCoord
  rw [abs_div]
  have hd_pos : 0 < |det2 E₀ Y₀| := lt_of_lt_of_le (inv_pos.mpr hC) hdet
  have hd_inv : |det2 E₀ Y₀|⁻¹ ≤ C := (inv_le_comm₀ hd_pos hC).mpr hdet
  have hnum : |det2 v Y₀| ≤ 2 * norm2 v := by
    simpa [hY1, mul_one] using det2_abs_le v Y₀
  rw [div_eq_mul_inv]
  calc |det2 v Y₀| * |det2 E₀ Y₀|⁻¹ ≤ (2 * norm2 v) * C :=
        mul_le_mul hnum hd_inv (inv_nonneg.mpr hd_pos.le) (mul_nonneg two_pos.le (norm2_nonneg' v))
    _ = 2 * C * norm2 v := by ring

lemma abs_sCoord_le {E₀ Y₀ : ℝ × ℝ} {C : ℝ} (hC : 0 < C)
    (hE1 : norm2 E₀ = 1) (hdet : C⁻¹ ≤ |det2 E₀ Y₀|) (v : ℝ × ℝ) :
    |sCoord E₀ Y₀ v| ≤ 2 * C * norm2 v := by
  unfold sCoord
  rw [abs_div]
  have hd_pos : 0 < |det2 E₀ Y₀| := lt_of_lt_of_le (inv_pos.mpr hC) hdet
  have hd_inv : |det2 E₀ Y₀|⁻¹ ≤ C := (inv_le_comm₀ hd_pos hC).mpr hdet
  have hnum : |det2 E₀ v| ≤ 2 * norm2 v := by
    simpa [hE1, mul_one] using det2_abs_le E₀ v
  rw [div_eq_mul_inv]
  calc |det2 E₀ v| * |det2 E₀ Y₀|⁻¹ ≤ (2 * norm2 v) * C :=
        mul_le_mul hnum hd_inv (inv_nonneg.mpr hd_pos.le) (mul_nonneg two_pos.le (norm2_nonneg' v))
    _ = 2 * C * norm2 v := by ring

/-- Distance to the boundary `{0, n}`: `D_j = min(j, n - j)`. -/
def edgeDist (n j : ℕ) : ℕ := min j (n - j)

lemma edgeDist_le_add_dist {n j l : ℕ} (hjn : j ≤ n) (hln : l ≤ n) :
    ((edgeDist n j : ℕ) : ℝ) ≤ ((edgeDist n l : ℕ) : ℝ) + |((j : ℝ) - (l : ℝ))| := by
  have hnat : edgeDist n j ≤ edgeDist n l + (j - l) + (l - j) := by
    unfold edgeDist; omega
  have hcast : ((edgeDist n j : ℕ) : ℝ) ≤
      ((edgeDist n l : ℕ) : ℝ) + ((j - l : ℕ) : ℝ) + ((l - j : ℕ) : ℝ) := by exact_mod_cast hnat
  by_cases h : l ≤ j
  · have h1 : (l - j : ℕ) = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, Nat.cast_zero, add_zero, Nat.cast_sub h] at hcast
    have habs : (j : ℝ) - (l : ℝ) ≤ |(j : ℝ) - (l : ℝ)| := le_abs_self _
    linarith
  · have hle : j ≤ l := le_of_not_ge h
    have h1 : (j - l : ℕ) = 0 := Nat.sub_eq_zero_of_le hle
    rw [h1, Nat.cast_zero, add_zero, Nat.cast_sub hle] at hcast
    have habs : (l : ℝ) - (j : ℝ) ≤ |(j : ℝ) - (l : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith

lemma edgeDist_succ_le (n j : ℕ) : edgeDist n (j + 1) ≤ edgeDist n j + 1 := by
  unfold edgeDist; omega

/-- Weighted sup-norm `‖v‖_α = max_{0 ≤ j ≤ n} exp(α D_j) ‖v_j‖` on `Fin (n + 1) → ℝ × ℝ`. -/
def wNorm (n : ℕ) (α : ℝ) (v : Fin (n + 1) → ℝ × ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) =>
    Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 (v j))

lemma wNorm_nonneg (n : ℕ) (α : ℝ) (v : Fin (n + 1) → ℝ × ℝ) : 0 ≤ wNorm n α v := by
  have h0 := Finset.le_sup' (f := fun j : Fin (n + 1) =>
    Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 (v j)) (Finset.mem_univ (0 : Fin (n + 1)))
  exact le_trans (mul_nonneg (Real.exp_pos _).le (norm2_nonneg' _)) h0

lemma le_wNorm (n : ℕ) (α : ℝ) (v : Fin (n + 1) → ℝ × ℝ) (j : Fin (n + 1)) :
    Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 (v j) ≤ wNorm n α v :=
  Finset.le_sup' (f := fun k : Fin (n + 1) =>
    Real.exp (α * (edgeDist n k.val : ℝ)) * norm2 (v k)) (Finset.mem_univ j)

lemma wNorm_le_iff (n : ℕ) (α : ℝ) (v : Fin (n + 1) → ℝ × ℝ) (B : ℝ) :
    wNorm n α v ≤ B ↔ ∀ j : Fin (n + 1),
      Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 (v j) ≤ B := by
  unfold wNorm
  rw [Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

lemma norm2_le_wNorm_mul_exp (n : ℕ) (α : ℝ) (v : Fin (n + 1) → ℝ × ℝ) (j : Fin (n + 1)) :
    norm2 (v j) ≤ wNorm n α v * Real.exp (-α * (edgeDist n j.val : ℝ)) := by
  have h := le_wNorm n α v j
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-α * (edgeDist n j.val : ℝ))).le
  have hexp : Real.exp (α * (edgeDist n j.val : ℝ)) * Real.exp (-α * (edgeDist n j.val : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  calc norm2 (v j) = (Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 (v j)) *
        Real.exp (-α * (edgeDist n j.val : ℝ)) := by
          rw [mul_comm (Real.exp _), mul_assoc, hexp, mul_one]
    _ ≤ wNorm n α v * Real.exp (-α * (edgeDist n j.val : ℝ)) := hmul

lemma wNorm_sub_symm (n : ℕ) (α : ℝ) (u v : Fin (n + 1) → ℝ × ℝ) :
    wNorm n α (u - v) = wNorm n α (v - u) := by
  have hneg : ∀ w : ℝ × ℝ, norm2 (-w) = norm2 w := fun w => by
    unfold norm2 normSq2; simp
  refine le_antisymm ?_ ?_ <;> (rw [wNorm_le_iff]; intro j)
  · have h := le_wNorm n α (v - u) j
    rw [Pi.sub_apply, ← neg_sub (v j) (u j), hneg]
    exact h
  · have h := le_wNorm n α (u - v) j
    rw [Pi.sub_apply, ← neg_sub (u j) (v j), hneg]
    exact h

lemma wNorm_sub_triangle (n : ℕ) (α : ℝ) (u v w : Fin (n + 1) → ℝ × ℝ) :
    wNorm n α (u - w) ≤ wNorm n α (u - v) + wNorm n α (v - w) := by
  rw [wNorm_le_iff]
  intro j
  have hsplit : (u - w) j = (u - v) j + (v - w) j := by
    simp only [Pi.sub_apply]; abel
  rw [hsplit]
  have htri := norm2_add_le' ((u - v) j) ((v - w) j)
  have h1 := le_wNorm n α (u - v) j
  have h2 := le_wNorm n α (v - w) j
  have hexp_nn : 0 ≤ Real.exp (α * (edgeDist n j.val : ℝ)) := (Real.exp_pos _).le
  calc Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 ((u - v) j + (v - w) j)
      ≤ Real.exp (α * (edgeDist n j.val : ℝ)) * (norm2 ((u - v) j) + norm2 ((v - w) j)) :=
        mul_le_mul_of_nonneg_left htri hexp_nn
    _ = Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 ((u - v) j) +
        Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 ((v - w) j) := by ring
    _ ≤ wNorm n α (u - v) + wNorm n α (v - w) := add_le_add h1 h2

lemma wNorm_zero (n : ℕ) (α : ℝ) : wNorm n α 0 = 0 := by
  refine le_antisymm ?_ (wNorm_nonneg n α 0)
  rw [wNorm_le_iff]; intro j
  simp [(norm2_eq_zero_iff' 0).mpr rfl]

/-! ### 2. Geometric series bound and nonlinear sine-remainder Lipschitz estimate -/

lemma sum_exp_neg_le {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-r * (k : ℝ)) ≤ (1 - Real.exp (-r))⁻¹ := by
  have hq_pos : 0 < Real.exp (-r) := Real.exp_pos _
  have hq_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrew : ∀ k : ℕ, Real.exp (-r * (k : ℝ)) = (Real.exp (-r)) ^ k := fun k => by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  simp_rw [hrew]
  rw [geom_sum_eq hq_lt.ne]
  have hdenom : 0 < 1 - Real.exp (-r) := by linarith
  have hnum : (Real.exp (-r)) ^ N - 1 ≥ -1 := by
    have : 0 ≤ (Real.exp (-r)) ^ N := pow_nonneg hq_pos.le N
    linarith
  rw [show ((Real.exp (-r)) ^ N - 1) / (Real.exp (-r) - 1) =
      (1 - (Real.exp (-r)) ^ N) / (1 - Real.exp (-r)) by field_simp [hdenom.ne', (show Real.exp (-r) - 1 ≠ 0 by linarith)]; ring]
  rw [div_eq_mul_inv]
  have hle1 : 1 - (Real.exp (-r)) ^ N ≤ 1 := by
    have : 0 ≤ (Real.exp (-r)) ^ N := pow_nonneg hq_pos.le N
    linarith
  calc (1 - (Real.exp (-r)) ^ N) * (1 - Real.exp (-r))⁻¹
      ≤ 1 * (1 - Real.exp (-r))⁻¹ := mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr hdenom.le)
    _ = (1 - Real.exp (-r))⁻¹ := one_mul _

/-- Exact Lipschitz estimate for the quadratic sine remainder `g(h) = sin(q + h) - sin q - h cos q`. -/
lemma sin_rem_lip (q h₁ h₂ : ℝ) :
    |(Real.sin (q + h₁) - Real.sin q - h₁ * Real.cos q) -
      (Real.sin (q + h₂) - Real.sin q - h₂ * Real.cos q)| ≤
      max |h₁| |h₂| * |h₁ - h₂| := by
  let g : ℝ → ℝ := fun t => Real.sin (q + t) - Real.sin q - t * Real.cos q
  change |g h₁ - g h₂| ≤ max |h₁| |h₂| * |h₁ - h₂|
  have hderiv : ∀ t : ℝ, HasDerivAt g (Real.cos (q + t) - Real.cos q) t := fun t => by
    have h1 : HasDerivAt (fun s => Real.sin (q + s)) (Real.cos (q + t) * 1) t :=
      (Real.hasDerivAt_sin (q + t)).comp t ((hasDerivAt_id t).const_add q)
    have h2 : HasDerivAt (fun s => s * Real.cos q) (1 * Real.cos q) t :=
      (hasDerivAt_id t).mul_const (Real.cos q)
    simpa [g] using HasDerivAt.fun_sub (h1.sub_const (Real.sin q)) h2
  have hbound : ∀ t ∈ uIcc h₁ h₂, |Real.cos (q + t) - Real.cos q| ≤ max |h₁| |h₂| := by
    intro t ht
    have hcos : |Real.cos (q + t) - Real.cos q| ≤ |t| := by
      have := Real.abs_cos_sub_cos_le (q + t) q
      simpa only [add_sub_cancel_left] using this
    refine hcos.trans ?_
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [abs_le]
      exact ⟨by linarith [neg_abs_le h₁, le_max_left |h₁| |h₂|],
        by linarith [le_abs_self h₂, le_max_right |h₁| |h₂|]⟩
    · rw [abs_le]
      exact ⟨by linarith [neg_abs_le h₂, le_max_right |h₁| |h₂|],
        by linarith [le_abs_self h₁, le_max_left |h₁| |h₂|]⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := uIcc h₁ h₂) (f := g) (f' := fun t => Real.cos (q + t) - Real.cos q)
    (C := max |h₁| |h₂|)
    (fun t _ => (hderiv t).hasDerivWithinAt)
    (fun t ht => by simpa [Real.norm_eq_abs] using hbound t ht)
    (convex_uIcc h₁ h₂) (Set.right_mem_uIcc) (Set.left_mem_uIcc)
  simpa [Real.norm_eq_abs] using hmvt

/-- Nonlinear remainder `b_{j+1}(v) = f_j(z_j + v_j) - f_j(z_j) - Df_j(z_j) v_j`. -/
def nonlinRem (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift : ℝ × ℝ) (j : ℕ) (v : ℝ × ℝ) : ℝ × ℝ :=
  let zj := scheduleLiftIter A d i₀ j z_lift
  scheduleLift A d (i₀ + j) (zj + v) - scheduleLift A d (i₀ + j) zj -
    matApp (scheduleLiftDeriv A d (i₀ + j) zj) v

lemma nonlinRem_eq (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift : ℝ × ℝ) (j : ℕ) (v : ℝ × ℝ) :
    let zj := scheduleLiftIter A d i₀ j z_lift
    nonlinRem A d i₀ z_lift j v =
      (A * d.entry (i₀ + j).natAbs * (Real.sin (zj.1 + v.1) - Real.sin zj.1 - v.1 * Real.cos zj.1), 0) := by
  unfold nonlinRem scheduleLift scheduleLiftDeriv matApp
  ext
  · simp; ring
  · simp

lemma nonlinRem_zero (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift : ℝ × ℝ) (j : ℕ) :
    nonlinRem A d i₀ z_lift j 0 = 0 := by
  rw [nonlinRem_eq]; simp

/-- Uniform entry bound `K_sin(A, d) = |A| * max 1 (|d₀| + |d₁|)`. -/
def sinKickBound (A : ℝ) (d : SineSchedule) : ℝ :=
  |A| * max 1 (|d.entry 0| + |d.entry 1|)

lemma abs_entry_le_max (d : SineSchedule) (k : ℕ) :
    |d.entry k| ≤ max 1 (|d.entry 0| + |d.entry 1|) := by
  cases d with
  | constant => simp [SineSchedule.entry]
  | alternating γ =>
    by_cases h : k % 2 = 0
    · simp [SineSchedule.entry, h]
    · refine le_trans ?_ (le_max_right _ _)
      simp [SineSchedule.entry, h]

lemma norm2_nonlinRem_sub_le (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift : ℝ × ℝ)
    (j : ℕ) (u v : ℝ × ℝ) :
    norm2 (nonlinRem A d i₀ z_lift j u - nonlinRem A d i₀ z_lift j v) ≤
      sinKickBound A d * max (norm2 u) (norm2 v) * norm2 (u - v) := by
  rw [nonlinRem_eq, nonlinRem_eq]
  set zj := scheduleLiftIter A d i₀ j z_lift
  set c := A * d.entry (i₀ + j).natAbs
  have hsub : (c * (Real.sin (zj.1 + u.1) - Real.sin zj.1 - u.1 * Real.cos zj.1), (0 : ℝ)) -
      (c * (Real.sin (zj.1 + v.1) - Real.sin zj.1 - v.1 * Real.cos zj.1), (0 : ℝ)) =
      (c * ((Real.sin (zj.1 + u.1) - Real.sin zj.1 - u.1 * Real.cos zj.1) -
        (Real.sin (zj.1 + v.1) - Real.sin zj.1 - v.1 * Real.cos zj.1)), 0) := by
    ext
    · simp; ring
    · simp
  rw [hsub]
  have hnorm_fst : ∀ x : ℝ, norm2 (x, 0) = |x| := fun x => by
    unfold norm2 normSq2; simp [Real.sqrt_sq_eq_abs]
  rw [hnorm_fst, abs_mul]
  have hc : |c| ≤ sinKickBound A d := by
    dsimp only [c, sinKickBound]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_entry_le_max d _) (abs_nonneg A)
  have hlip := sin_rem_lip zj.1 u.1 v.1
  have hcomp : ∀ w : ℝ × ℝ, |w.1| ≤ norm2 w := fun w => by
    rw [norm2, normSq2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.2])
  have hmax : max |u.1| |v.1| ≤ max (norm2 u) (norm2 v) :=
    max_le_max (hcomp u) (hcomp v)
  have hdiff : |u.1 - v.1| ≤ norm2 (u - v) := hcomp (u - v)
  have hprod : max |u.1| |v.1| * |u.1 - v.1| ≤ max (norm2 u) (norm2 v) * norm2 (u - v) :=
    mul_le_mul hmax hdiff (abs_nonneg _) (le_trans (norm2_nonneg' u) (le_max_left _ _))
  calc |c| * |(Real.sin (zj.1 + u.1) - Real.sin zj.1 - u.1 * Real.cos zj.1) -
          (Real.sin (zj.1 + v.1) - Real.sin zj.1 - v.1 * Real.cos zj.1)|
      ≤ sinKickBound A d * (max |u.1| |v.1| * |u.1 - v.1|) :=
        mul_le_mul hc hlip (abs_nonneg _) (mul_nonneg (abs_nonneg A) (le_trans zero_le_one (le_max_left _ _)))
    _ ≤ sinKickBound A d * (max (norm2 u) (norm2 v) * norm2 (u - v)) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg (abs_nonneg A) (le_trans zero_le_one (le_max_left _ _)))
    _ = sinKickBound A d * max (norm2 u) (norm2 v) * norm2 (u - v) := by ring

/-! ### 3. Linear Green operator and uniform weighted contraction bounds -/

/-- Stable inhomogeneous sum `∑_{l=1}^j T_{l, j} P_l^s b_l`. -/
def greenSumS (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ : ℝ × ℝ)
    (b : ℕ → ℝ × ℝ) (j : ℕ) : ℝ × ℝ :=
  ∑ l ∈ Finset.Icc 1 j,
    matApp (liftCocycleStep A d i₀ z_lift l j) (projS A d i₀ z_lift E₀ Y₀ l (b l))

/-- Unstable inhomogeneous sum `∑_{l=j+1}^n T_{l, j} P_l^u b_l`. -/
def greenSumU (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ : ℝ × ℝ)
    (n : ℕ) (b : ℕ → ℝ × ℝ) (j : ℕ) : ℝ × ℝ :=
  ∑ l ∈ Finset.Icc (j + 1) n,
    matApp (liftCocycleStep A d i₀ z_lift l j) (projU A d i₀ z_lift E₀ Y₀ l (b l))

lemma norm2_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    norm2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(norm2_eq_zero_iff' 0).mpr rfl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (norm2_add_le' _ _).trans (add_le_add_right ih _)

/-- Exact one-step recurrence for the linear Green combination
`v_j = greenSumS b j - greenSumU n b j + s_in • T_{0,j} Y₀ + c_n • T_{n,j} E_n`. -/
lemma green_recurrence {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z_lift E₀ Y₀ E_n : ℝ × ℝ}
    (hdet : det2 E₀ Y₀ ≠ 0) {n : ℕ} (b : ℕ → ℝ × ℝ) (s_in c_n : ℝ)
    {j : ℕ} (hj : j < n) :
    let v : ℕ → ℝ × ℝ := fun k =>
      greenSumS A d i₀ z_lift E₀ Y₀ b k - greenSumU A d i₀ z_lift E₀ Y₀ n b k +
        s_in • matApp (liftCocycleStep A d i₀ z_lift 0 k) Y₀ +
        c_n • matApp (liftCocycleStep A d i₀ z_lift n k) E_n
    v (j + 1) - matApp (scheduleLiftDeriv A d (i₀ + j) (scheduleLiftIter A d i₀ j z_lift)) (v j) =
      b (j + 1) := by
  intro v
  set Mj := liftCocycleStep A d i₀ z_lift j (j + 1)
  have hMj : Mj = scheduleLiftDeriv A d (i₀ + j) (scheduleLiftIter A d i₀ j z_lift) :=
    liftCocycleStep_succ A d i₀ z_lift j
  rw [← hMj]
  have hmat_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ × ℝ),
      matApp Mj (∑ l ∈ s, f l) = ∑ l ∈ s, matApp Mj (f l) := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => ext <;> simp [matApp]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, matApp_add, ih]
  have hmat_sub : ∀ x y : ℝ × ℝ, matApp Mj (x - y) = matApp Mj x - matApp Mj y := fun x y => by
    ext <;> simp [matApp] <;> ring
  have hmat1 : ∀ x : ℝ × ℝ, matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) x = x := fun x => by
    ext <;> simp [matApp]
  have hS_step : greenSumS A d i₀ z_lift E₀ Y₀ b (j + 1) -
      matApp Mj (greenSumS A d i₀ z_lift E₀ Y₀ b j) =
      projS A d i₀ z_lift E₀ Y₀ (j + 1) (b (j + 1)) := by
    unfold greenSumS
    have hsplit : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
    rw [hsplit, Finset.sum_insert hnot, liftCocycleStep_self, hmat_sum]
    have hcongr : ∑ l ∈ Finset.Icc 1 j,
        matApp Mj (matApp (liftCocycleStep A d i₀ z_lift l j) (projS A d i₀ z_lift E₀ Y₀ l (b l))) =
        ∑ l ∈ Finset.Icc 1 j,
        matApp (liftCocycleStep A d i₀ z_lift l (j + 1)) (projS A d i₀ z_lift E₀ Y₀ l (b l)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← matApp_mul_eq', liftCocycleStep_comp]
    rw [hcongr, hmat1]
    abel
  have hU_step : matApp Mj (greenSumU A d i₀ z_lift E₀ Y₀ n b j) -
      greenSumU A d i₀ z_lift E₀ Y₀ n b (j + 1) =
      projU A d i₀ z_lift E₀ Y₀ (j + 1) (b (j + 1)) := by
    unfold greenSumU
    have hsplit : Finset.Icc (j + 1) n = insert (j + 1) (Finset.Icc (j + 2) n) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : j + 1 ∉ Finset.Icc (j + 2) n := by simp
    rw [hsplit, Finset.sum_insert hnot, matApp_add, ← matApp_mul_eq', liftCocycleStep_comp,
      liftCocycleStep_self, hmat_sum]
    have hcongr : ∑ l ∈ Finset.Icc (j + 2) n,
        matApp Mj (matApp (liftCocycleStep A d i₀ z_lift l j) (projU A d i₀ z_lift E₀ Y₀ l (b l))) =
        ∑ l ∈ Finset.Icc (j + 2) n,
        matApp (liftCocycleStep A d i₀ z_lift l (j + 1)) (projU A d i₀ z_lift E₀ Y₀ l (b l)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← matApp_mul_eq', liftCocycleStep_comp]
    rw [hcongr, hmat1]
    abel
  have hhom1 : matApp Mj (s_in • matApp (liftCocycleStep A d i₀ z_lift 0 j) Y₀) =
      s_in • matApp (liftCocycleStep A d i₀ z_lift 0 (j + 1)) Y₀ := by
    rw [matApp_smul, ← matApp_mul_eq', liftCocycleStep_comp]
  have hhom2 : matApp Mj (c_n • matApp (liftCocycleStep A d i₀ z_lift n j) E_n) =
      c_n • matApp (liftCocycleStep A d i₀ z_lift n (j + 1)) E_n := by
    rw [matApp_smul, ← matApp_mul_eq', liftCocycleStep_comp]
  dsimp only [v]
  rw [matApp_add, matApp_add, hmat_sub, hhom1, hhom2]
  have halg : (greenSumS A d i₀ z_lift E₀ Y₀ b (j + 1) - greenSumU A d i₀ z_lift E₀ Y₀ n b (j + 1) +
        s_in • matApp (liftCocycleStep A d i₀ z_lift 0 (j + 1)) Y₀ +
        c_n • matApp (liftCocycleStep A d i₀ z_lift n (j + 1)) E_n) -
      (matApp Mj (greenSumS A d i₀ z_lift E₀ Y₀ b j) - matApp Mj (greenSumU A d i₀ z_lift E₀ Y₀ n b j) +
        s_in • matApp (liftCocycleStep A d i₀ z_lift 0 (j + 1)) Y₀ +
        c_n • matApp (liftCocycleStep A d i₀ z_lift n (j + 1)) E_n) =
      (matApp Mj (greenSumU A d i₀ z_lift E₀ Y₀ n b j) - greenSumU A d i₀ z_lift E₀ Y₀ n b (j + 1)) +
      (greenSumS A d i₀ z_lift E₀ Y₀ b (j + 1) - matApp Mj (greenSumS A d i₀ z_lift E₀ Y₀ b j)) := by
    abel
  rw [halg, hU_step, hS_step, projS_add_projU hdet]

/-- Uniform weighted bound for `greenSumS` and `greenSumU`: if `norm2 (b l) ≤ B * exp(-2α D_l)`
for `1 ≤ l ≤ n` (with `a = χ₀ - ε/2`, `α = a / 3`, `ε = χ₀ / 40`), then
`exp(α D_j) * norm2 (greenSumS b j) ≤ C_G * B` and `exp(α D_j) * norm2 (greenSumU n b j) ≤ C_G * B`
for `C_G = 2 C³ * (1 - exp(-a / 4))⁻¹`. -/
theorem greenSum_weighted_bounds {A : ℝ} {d : SineSchedule} {χ₀ C : ℝ}
    (hχ : 0 < χ₀) (hC : 1 ≤ C)
    {i₀ : Fin d.period} {z_lift E₀ Y₀ E_n Y_n : ℝ × ℝ} {n : ℕ}
    (h0 : ((i₀, radianLiftProj z_lift), E₀, Y₀) ∈ PesinTuple A d χ₀ (χ₀ / 40) C)
    (hn : ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift), E_n, Y_n) ∈
      PesinTuple A d χ₀ (χ₀ / 40) C)
    {b : ℕ → ℝ × ℝ} {B : ℝ} (hB_nn : 0 ≤ B)
    (hb : ∀ l : ℕ, 1 ≤ l → l ≤ n →
      norm2 (b l) ≤ B * Real.exp (-(2 * ((χ₀ - χ₀ / 80) / 3)) * (edgeDist n l : ℝ)))
    {j : ℕ} (hjn : j ≤ n) :
    let a := χ₀ - χ₀ / 80
    let α := a / 3
    let C_G := 2 * C ^ 3 * (1 - Real.exp (-(a / 4)))⁻¹
    Real.exp (α * (edgeDist n j : ℝ)) * norm2 (greenSumS A d i₀.val z_lift E₀ Y₀ b j) ≤ C_G * B ∧
    Real.exp (α * (edgeDist n j : ℝ)) * norm2 (greenSumU A d i₀.val z_lift E₀ Y₀ n b j) ≤ C_G * B := by
  intro a α C_G
  set ε := χ₀ / 40
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hχ10 : 10 * ε < χ₀ := by dsimp [ε]; linarith
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have ha_eq : χ₀ - ε / 2 = a := by dsimp [ε, a]; ring
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hgap : (3 * ε / 2) ≤ α := by dsimp [ε, α, a]; linarith
  have hrate : a / 4 ≤ a - α := by dsimp [α]; linarith
  have hsum_bd : ∀ N : ℕ, ∑ k ∈ Finset.range N, Real.exp (-(a / 4) * (k : ℝ)) ≤
      (1 - Real.exp (-(a / 4)))⁻¹ := fun N => sum_exp_neg_le (by linarith) N
  constructor
  · -- Stable sum `l ∈ [1, j]`
    have htri := norm2_finset_sum_le (Finset.Icc 1 j)
      (fun l => matApp (liftCocycleStep A d i₀.val z_lift l j) (projS A d i₀.val z_lift E₀ Y₀ l (b l)))
    have hterm : ∀ l ∈ Finset.Icc 1 j,
        Real.exp (α * (edgeDist n j : ℝ)) *
          norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j) (projS A d i₀.val z_lift E₀ Y₀ l (b l))) ≤
        2 * C ^ 3 * B * Real.exp (-(a / 4) * ((j - l : ℕ) : ℝ)) := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      have hln : l ≤ n := le_trans hl.2 hjn
      have hproj := pesin_projS_bound hε hχ10 hC_pos h0 hn hl.2 hjn (b l)
      rw [ha_eq] at hproj
      have hbl := hb l hl.1 hln
      have hmin_le : ((min l (n - j) : ℕ) : ℝ) ≤ (edgeDist n l : ℝ) := by
        exact_mod_cast (show min l (n - j) ≤ min l (n - l) by omega)
      have hD_le : (edgeDist n j : ℝ) ≤ (edgeDist n l : ℝ) + ((j - l : ℕ) : ℝ) := by
        have h1 := edgeDist_le_add_dist hjn hln
        rwa [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hl.2)), ← Nat.cast_sub hl.2] at h1
      have hexp_le : Real.exp (α * (edgeDist n j : ℝ)) *
          Real.exp (-a * ((j - l : ℕ) : ℝ) + (3 * ε / 2) * ((min l (n - j) : ℕ) : ℝ)) *
          Real.exp (-(2 * α) * (edgeDist n l : ℝ)) ≤
          Real.exp (-(a / 4) * ((j - l : ℕ) : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (3 * ε / 2) * ((min l (n - j) : ℕ) : ℝ) ≤ α * (edgeDist n l : ℝ) :=
          mul_le_mul hgap hmin_le (Nat.cast_nonneg _) (by dsimp [α]; linarith)
        have h2 : α * (edgeDist n j : ℝ) ≤ α * (edgeDist n l : ℝ) + α * ((j - l : ℕ) : ℝ) := by
          nlinarith [show 0 ≤ α by dsimp [α]; linarith]
        have h3 : (a / 4) * ((j - l : ℕ) : ℝ) ≤ (a - α) * ((j - l : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)
        linarith
      calc Real.exp (α * (edgeDist n j : ℝ)) *
            norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j) (projS A d i₀.val z_lift E₀ Y₀ l (b l)))
          ≤ Real.exp (α * (edgeDist n j : ℝ)) *
            (2 * C ^ 3 * Real.exp (-a * ((j - l : ℕ) : ℝ) +
              (3 * ε / 2) * ((min l (n - j) : ℕ) : ℝ)) * norm2 (b l)) :=
            mul_le_mul_of_nonneg_left hproj (Real.exp_pos _).le
        _ ≤ Real.exp (α * (edgeDist n j : ℝ)) *
            (2 * C ^ 3 * Real.exp (-a * ((j - l : ℕ) : ℝ) +
              (3 * ε / 2) * ((min l (n - j) : ℕ) : ℝ)) *
              (B * Real.exp (-(2 * α) * (edgeDist n l : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbl ?_) (Real.exp_pos _).le
            exact mul_nonneg (mul_nonneg two_pos.le (pow_nonneg hC_pos.le 3)) (Real.exp_pos _).le
        _ = 2 * C ^ 3 * B * (Real.exp (α * (edgeDist n j : ℝ)) *
            Real.exp (-a * ((j - l : ℕ) : ℝ) + (3 * ε / 2) * ((min l (n - j) : ℕ) : ℝ)) *
            Real.exp (-(2 * α) * (edgeDist n l : ℝ))) := by ring
        _ ≤ 2 * C ^ 3 * B * Real.exp (-(a / 4) * ((j - l : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (mul_nonneg two_pos.le (pow_nonneg hC_pos.le 3)) hB_nn)
    have hsum_le : ∑ l ∈ Finset.Icc 1 j, Real.exp (-(a / 4) * ((j - l : ℕ) : ℝ)) ≤
        (1 - Real.exp (-(a / 4)))⁻¹ := by
      have hinj : Set.InjOn (fun l => j - l) (Finset.Icc 1 j : Set ℕ) := by
        intro l₁ h1 l₂ h2 heq
        simp only [Finset.coe_Icc, Set.mem_Icc] at h1 h2
        dsimp only at heq; omega
      have hmaps : ∀ l ∈ Finset.Icc 1 j, j - l ∈ Finset.range (j + 1) := by
        intro l hl; rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
      calc ∑ l ∈ Finset.Icc 1 j, Real.exp (-(a / 4) * ((j - l : ℕ) : ℝ))
          = ∑ k ∈ (Finset.Icc 1 j).image (fun l => j - l), Real.exp (-(a / 4) * (k : ℝ)) :=
            (Finset.sum_image (f := fun k : ℕ => Real.exp (-(a / 4) * (k : ℝ)))
              (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ k ∈ Finset.range (j + 1), Real.exp (-(a / 4) * (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => (Real.exp_pos _).le)
        _ ≤ (1 - Real.exp (-(a / 4)))⁻¹ := hsum_bd (j + 1)
    calc Real.exp (α * (edgeDist n j : ℝ)) * norm2 (greenSumS A d i₀.val z_lift E₀ Y₀ b j)
        ≤ Real.exp (α * (edgeDist n j : ℝ)) *
          ∑ l ∈ Finset.Icc 1 j,
            norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j) (projS A d i₀.val z_lift E₀ Y₀ l (b l))) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = ∑ l ∈ Finset.Icc 1 j, Real.exp (α * (edgeDist n j : ℝ)) *
            norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j) (projS A d i₀.val z_lift E₀ Y₀ l (b l))) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ l ∈ Finset.Icc 1 j, 2 * C ^ 3 * B * Real.exp (-(a / 4) * ((j - l : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 2 * C ^ 3 * B * ∑ l ∈ Finset.Icc 1 j, Real.exp (-(a / 4) * ((j - l : ℕ) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * C ^ 3 * B * (1 - Real.exp (-(a / 4)))⁻¹ :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (mul_nonneg two_pos.le (pow_nonneg hC_pos.le 3)) hB_nn)
      _ = C_G * B := by dsimp [C_G]; ring
  · -- Unstable sum `l ∈ [j + 1, n]`
    have htri := norm2_finset_sum_le (Finset.Icc (j + 1) n)
      (fun l => matApp (liftCocycleStep A d i₀.val z_lift l j) (projU A d i₀.val z_lift E₀ Y₀ l (b l)))
    have hterm : ∀ l ∈ Finset.Icc (j + 1) n,
        Real.exp (α * (edgeDist n j : ℝ)) *
          norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j) (projU A d i₀.val z_lift E₀ Y₀ l (b l))) ≤
        2 * C ^ 3 * B * Real.exp (-(a / 4) * ((l - j : ℕ) : ℝ)) := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      have hjl : j ≤ l := by omega
      have hl1 : 1 ≤ l := by omega
      have hproj := pesin_projU_bound hε hχ10 hC_pos h0 hn hjl hl.2 (b l)
      rw [ha_eq] at hproj
      have hbl := hb l hl1 hl.2
      have hmin_le : ((min j (n - l) : ℕ) : ℝ) ≤ (edgeDist n l : ℝ) := by
        exact_mod_cast (show min j (n - l) ≤ min l (n - l) by omega)
      have hD_le : (edgeDist n j : ℝ) ≤ (edgeDist n l : ℝ) + ((l - j : ℕ) : ℝ) := by
        have h1 := edgeDist_le_add_dist hjn hl.2
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hjl)), ← Nat.cast_sub hjl] at h1
      have hexp_le : Real.exp (α * (edgeDist n j : ℝ)) *
          Real.exp (-a * ((l - j : ℕ) : ℝ) + (3 * ε / 2) * ((min j (n - l) : ℕ) : ℝ)) *
          Real.exp (-(2 * α) * (edgeDist n l : ℝ)) ≤
          Real.exp (-(a / 4) * ((l - j : ℕ) : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (3 * ε / 2) * ((min j (n - l) : ℕ) : ℝ) ≤ α * (edgeDist n l : ℝ) :=
          mul_le_mul hgap hmin_le (Nat.cast_nonneg _) (by dsimp [α]; linarith)
        have h2 : α * (edgeDist n j : ℝ) ≤ α * (edgeDist n l : ℝ) + α * ((l - j : ℕ) : ℝ) := by
          nlinarith [show 0 ≤ α by dsimp [α]; linarith]
        have h3 : (a / 4) * ((l - j : ℕ) : ℝ) ≤ (a - α) * ((l - j : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)
        linarith
      calc Real.exp (α * (edgeDist n j : ℝ)) *
            norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j) (projU A d i₀.val z_lift E₀ Y₀ l (b l)))
          ≤ Real.exp (α * (edgeDist n j : ℝ)) *
            (2 * C ^ 3 * Real.exp (-a * ((l - j : ℕ) : ℝ) +
              (3 * ε / 2) * ((min j (n - l) : ℕ) : ℝ)) * norm2 (b l)) :=
            mul_le_mul_of_nonneg_left hproj (Real.exp_pos _).le
        _ ≤ Real.exp (α * (edgeDist n j : ℝ)) *
            (2 * C ^ 3 * Real.exp (-a * ((l - j : ℕ) : ℝ) +
              (3 * ε / 2) * ((min j (n - l) : ℕ) : ℝ)) *
              (B * Real.exp (-(2 * α) * (edgeDist n l : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbl ?_) (Real.exp_pos _).le
            exact mul_nonneg (mul_nonneg two_pos.le (pow_nonneg hC_pos.le 3)) (Real.exp_pos _).le
        _ = 2 * C ^ 3 * B * (Real.exp (α * (edgeDist n j : ℝ)) *
            Real.exp (-a * ((l - j : ℕ) : ℝ) + (3 * ε / 2) * ((min j (n - l) : ℕ) : ℝ)) *
            Real.exp (-(2 * α) * (edgeDist n l : ℝ))) := by ring
        _ ≤ 2 * C ^ 3 * B * Real.exp (-(a / 4) * ((l - j : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (mul_nonneg two_pos.le (pow_nonneg hC_pos.le 3)) hB_nn)
    have hsum_le : ∑ l ∈ Finset.Icc (j + 1) n, Real.exp (-(a / 4) * ((l - j : ℕ) : ℝ)) ≤
        (1 - Real.exp (-(a / 4)))⁻¹ := by
      have hinj : Set.InjOn (fun l => l - j) (Finset.Icc (j + 1) n : Set ℕ) := by
        intro l₁ h1 l₂ h2 heq
        simp only [Finset.coe_Icc, Set.mem_Icc] at h1 h2
        dsimp only at heq; omega
      have hmaps : ∀ l ∈ Finset.Icc (j + 1) n, l - j ∈ Finset.range (n + 1) := by
        intro l hl; rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
      calc ∑ l ∈ Finset.Icc (j + 1) n, Real.exp (-(a / 4) * ((l - j : ℕ) : ℝ))
          = ∑ k ∈ (Finset.Icc (j + 1) n).image (fun l => l - j), Real.exp (-(a / 4) * (k : ℝ)) :=
            (Finset.sum_image (f := fun k : ℕ => Real.exp (-(a / 4) * (k : ℝ)))
              (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ k ∈ Finset.range (n + 1), Real.exp (-(a / 4) * (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => (Real.exp_pos _).le)
        _ ≤ (1 - Real.exp (-(a / 4)))⁻¹ := hsum_bd (n + 1)
    calc Real.exp (α * (edgeDist n j : ℝ)) * norm2 (greenSumU A d i₀.val z_lift E₀ Y₀ n b j)
        ≤ Real.exp (α * (edgeDist n j : ℝ)) *
          ∑ l ∈ Finset.Icc (j + 1) n,
            norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j) (projU A d i₀.val z_lift E₀ Y₀ l (b l))) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = ∑ l ∈ Finset.Icc (j + 1) n, Real.exp (α * (edgeDist n j : ℝ)) *
            norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j) (projU A d i₀.val z_lift E₀ Y₀ l (b l))) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ l ∈ Finset.Icc (j + 1) n, 2 * C ^ 3 * B * Real.exp (-(a / 4) * ((l - j : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 2 * C ^ 3 * B * ∑ l ∈ Finset.Icc (j + 1) n, Real.exp (-(a / 4) * ((l - j : ℕ) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * C ^ 3 * B * (1 - Real.exp (-(a / 4)))⁻¹ :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (mul_nonneg two_pos.le (pow_nonneg hC_pos.le 3)) hB_nn)
      _ = C_G * B := by dsimp [C_G]; ring

/-! ### 4. Standalone Banach fixed-point theorem on a weighted ball -/

/-- Banach fixed-point theorem on the closed weighted ball `{ v | wNorm n α v ≤ R }` in
`Fin (n + 1) → ℝ × ℝ`: any self-map with `wNorm` Lipschitz constant `L < 1` has a unique fixed
point `v*` in the ball, satisfying `wNorm n α v* ≤ (1 - L)⁻¹ * wNorm n α (T 0)`. -/
theorem wNorm_banach_fixedPoint {n : ℕ} {α R L : ℝ} (hα : 0 ≤ α) (hR : 0 ≤ R)
    (hL_nn : 0 ≤ L) (hL_lt : L < 1)
    {T : (Fin (n + 1) → ℝ × ℝ) → (Fin (n + 1) → ℝ × ℝ)}
    (hmaps : ∀ v, wNorm n α v ≤ R → wNorm n α (T v) ≤ R)
    (hlip : ∀ u v, wNorm n α u ≤ R → wNorm n α v ≤ R →
      wNorm n α (T u - T v) ≤ L * wNorm n α (u - v)) :
    ∃! v : Fin (n + 1) → ℝ × ℝ, wNorm n α v ≤ R ∧ T v = v := by
  let seq : ℕ → Fin (n + 1) → ℝ × ℝ := fun k => T^[k] 0
  have hmem : ∀ k : ℕ, wNorm n α (seq k) ≤ R := by
    intro k; induction k with
    | zero => simpa [seq, wNorm_zero] using hR
    | succ k ih => rw [show seq (k + 1) = T (seq k) from Function.iterate_succ_apply' T k 0]; exact hmaps _ ih
  have hstep : ∀ k : ℕ, wNorm n α (seq (k + 1) - seq k) ≤ L ^ k * wNorm n α (T 0) := by
    intro k; induction k with
    | zero => simp [seq, pow_zero, one_mul]
    | succ k ih =>
      have h1 : seq (k + 2) - seq (k + 1) = T (seq (k + 1)) - T (seq k) := by
        simp only [seq, Function.iterate_succ_apply']
      rw [h1]
      calc wNorm n α (T (seq (k + 1)) - T (seq k))
          ≤ L * wNorm n α (seq (k + 1) - seq k) := hlip _ _ (hmem (k + 1)) (hmem k)
        _ ≤ L * (L ^ k * wNorm n α (T 0)) := mul_le_mul_of_nonneg_left ih hL_nn
        _ = L ^ (k + 1) * wNorm n α (T 0) := by rw [pow_succ']; ring
  have hdiff_le : ∀ m k : ℕ, m ≤ k →
      wNorm n α (seq k - seq m) ≤ L ^ m / (1 - L) * wNorm n α (T 0) := by
    intro m k hmk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    clear hmk
    have hsum : wNorm n α (seq (m + d) - seq m) ≤
        ∑ i ∈ Finset.range d, L ^ (m + i) * wNorm n α (T 0) := by
      induction d with
      | zero => simp [wNorm_zero]
      | succ d ih =>
        rw [Finset.sum_range_succ]
        refine (wNorm_sub_triangle n α (seq (m + d + 1)) (seq (m + d)) (seq m)).trans ?_
        rw [add_comm]
        exact add_le_add ih (hstep (m + d))
    refine hsum.trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (wNorm_nonneg n α (T 0))
    have hfac : ∑ i ∈ Finset.range d, L ^ (m + i) = L ^ m * ∑ i ∈ Finset.range d, L ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => pow_add L m i
    rw [hfac, geom_sum_eq hL_lt.ne]
    have h1L : 0 < 1 - L := by linarith
    rw [show (L ^ d - 1) / (L - 1) = (1 - L ^ d) / (1 - L) by
      field_simp [h1L.ne', (show L - 1 ≠ 0 by linarith)]; ring, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ h1L.le
    have hLd : 0 ≤ L ^ d := pow_nonneg hL_nn d
    nlinarith [pow_nonneg hL_nn m]
  -- Coordinatewise Cauchy in the standard metric on `Fin (n + 1) → ℝ × ℝ`
  have hnorm_le_wNorm : ∀ (u : Fin (n + 1) → ℝ × ℝ), ‖u‖ ≤ wNorm n α u := by
    intro u
    rw [pi_norm_le_iff_of_nonneg (wNorm_nonneg n α u)]
    intro j
    have h1 := le_wNorm n α u j
    have hexp_ge : 1 ≤ Real.exp (α * (edgeDist n j.val : ℝ)) :=
      Real.one_le_exp (mul_nonneg hα (Nat.cast_nonneg _))
    have hn_le : ‖u j‖ ≤ norm2 (u j) := by
      rw [Prod.norm_def, max_le_iff]
      constructor
      · rw [Real.norm_eq_abs, norm2, normSq2, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u j).2])
      · rw [Real.norm_eq_abs, norm2, normSq2, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u j).1])
    calc ‖u j‖ ≤ norm2 (u j) := hn_le
      _ ≤ 1 * norm2 (u j) := by rw [one_mul]
      _ ≤ Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 (u j) :=
          mul_le_mul_of_nonneg_right hexp_ge (norm2_nonneg' _)
      _ ≤ wNorm n α u := h1
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpow : Tendsto (fun m : ℕ => L ^ m / (1 - L) * wNorm n α (T 0)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hL_nn hL_lt).div_const (1 - L)).mul_const (wNorm n α (T 0))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds hε))
    refine ⟨N, fun k hk m hm => ?_⟩
    rw [dist_eq_norm]
    rcases le_total m k with hmk | hkm
    · exact (hnorm_le_wNorm _).trans_lt ((hdiff_le m k hmk).trans_lt (hN m hm))
    · rw [norm_sub_rev]
      exact (hnorm_le_wNorm _).trans_lt ((hdiff_le k m hkm).trans_lt (hN k hk))
  obtain ⟨v, hv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_mem : wNorm n α v ≤ R := by
    rw [wNorm_le_iff]
    intro j
    have htend : Tendsto (fun k => Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 (seq k j))
        atTop (𝓝 (Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 (v j))) :=
      tendsto_const_nhds.mul (continuous_norm2.continuousAt.tendsto.comp ((continuous_apply j).continuousAt.tendsto.comp hv_lim))
    exact le_of_tendsto' htend fun k => (le_wNorm n α (seq k) j).trans (hmem k)
  have hwNorm_tend : Tendsto (fun k => wNorm n α (seq k - v)) atTop (𝓝 0) := by
    have hC_pos : 0 < Real.exp (α * (n : ℝ)) := Real.exp_pos _
    refine squeeze_zero (fun k => wNorm_nonneg n α _) (fun k => ?_) (by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv_lim).const_mul (2 * Real.exp (α * (n : ℝ))))
    rw [wNorm_le_iff]
    intro j
    have hDj : (edgeDist n j.val : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show edgeDist n j.val ≤ n by unfold edgeDist; omega)
    have hexp : Real.exp (α * (edgeDist n j.val : ℝ)) ≤ Real.exp (α * (n : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hDj hα)
    have hn2 : norm2 ((seq k - v) j) ≤ 2 * ‖seq k - v‖ := by
      have h1 : ‖(seq k - v) j‖ ≤ ‖seq k - v‖ := norm_le_pi_norm (seq k - v) j
      have hfst : |((seq k - v) j).1| ≤ ‖seq k - v‖ := (Real.norm_eq_abs _ ▸ norm_fst_le _).trans h1
      have hsnd : |((seq k - v) j).2| ≤ ‖seq k - v‖ := (Real.norm_eq_abs _ ▸ norm_snd_le _).trans h1
      have hs1 : ((seq k - v) j).1 ^ 2 ≤ ‖seq k - v‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hfst 2
      have hs2 : ((seq k - v) j).2 ^ 2 ≤ ‖seq k - v‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsnd 2
      unfold norm2 normSq2
      exact (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (seq k - v)])).trans_eq
        (Real.sqrt_sq (mul_nonneg two_pos.le (norm_nonneg _)))
    calc Real.exp (α * (edgeDist n j.val : ℝ)) * norm2 ((seq k - v) j)
        ≤ Real.exp (α * (n : ℝ)) * (2 * ‖seq k - v‖) :=
          mul_le_mul hexp hn2 (norm2_nonneg' _) hC_pos.le
      _ = 2 * Real.exp (α * (n : ℝ)) * ‖seq k - v‖ := by ring
  have hv_fix : T v = v := by
    suffices h0 : wNorm n α (T v - v) = 0 by
      funext j
      have hj := le_wNorm n α (T v - v) j
      rw [h0] at hj
      have hn0 : norm2 ((T v - v) j) = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right hj (Real.exp_pos _)) (norm2_nonneg' _)
      exact sub_eq_zero.mp ((norm2_eq_zero_iff' _).mp hn0)
    refine le_antisymm ?_ (wNorm_nonneg n α _)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (hwNorm_tend.const_mul L).add (hwNorm_tend.comp (tendsto_add_atTop_nat 1)))
      fun k => ?_
    have htri := wNorm_sub_triangle n α (T v) (seq (k + 1)) v
    have h1 : wNorm n α (T v - seq (k + 1)) ≤ L * wNorm n α (seq k - v) := by
      rw [show seq (k + 1) = T (seq k) from Function.iterate_succ_apply' T k 0, wNorm_sub_symm]
      exact (hlip (seq k) v (hmem k) hv_mem)
    exact htri.trans (add_le_add_left h1 _)
  refine ⟨v, ⟨hv_mem, hv_fix⟩, fun w ⟨hw_mem, hw_fix⟩ => ?_⟩
  have hle : wNorm n α (w - v) ≤ L * wNorm n α (w - v) := by
    conv_lhs => rw [← hw_fix, ← hv_fix]
    exact hlip w v hw_mem hv_mem
  have h0 : wNorm n α (w - v) = 0 := le_antisymm (by nlinarith [wNorm_nonneg n α (w - v)]) (wNorm_nonneg n α _)
  funext j
  have hj := le_wNorm n α (w - v) j
  rw [h0] at hj
  have hn0 : norm2 ((w - v) j) = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right hj (Real.exp_pos _)) (norm2_nonneg' _)
  exact sub_eq_zero.mp ((norm2_eq_zero_iff' _).mp hn0)

end SmallParameterStandardMap.Rigidity.R10
