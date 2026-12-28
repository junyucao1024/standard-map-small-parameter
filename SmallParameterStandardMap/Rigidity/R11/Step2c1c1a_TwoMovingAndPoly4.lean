module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1a2b_PastSecantRule
public import SmallParameterStandardMap.Rigidity.R11.Step2c1a3_Poly4AndLinearTest
public import SmallParameterStandardMap.Rigidity.R11.Step2c1b3b_ProjHoloAndShearLip

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1c1a): Four-Chart Source Jet Bound, Lagrange Poly4 Compactness & Two-Moving Limits

Exports:
- `proj_vel_and_secondJet_lip_fin4`: 4-chart version of `proj_vel_and_secondJet_lip` for any
  `k₁ : Fin 4` and multiplier `a ≠ 0`.
- `calCDiff_proj_poly4`: projective transformation of the degree-`≤ 4` `calC₂ - calC₁` polynomial
  identity onto `Ioo (-r) r`.
- `poly4_subseq_of_large_subset_bound`: uniform coefficient bound and convergent subsequence for
  degree-`≤ 4` polynomials bounded on subsets `A_n ⊆ Ioo (-r) r` with complement measure `≤ r / 5`.
- `tendsto_frameComp_diff_quot_two_moving`: directional derivative of `frameComp (B_orth a)` along
  two moving sequences `y_n, y'_n → y` with `(y'_n - y_n) / ρ_n → v`.
- `past_secant_tendsto_two_moving`: two-moving-points signed-secant convergence
  `det2 (e_n n) (e'_n n) / ρ_n → scheduleSignedSecant A d i₀ z_x e_x V 0`.
- `volume_limsup_ge_of_subset_Ioo`: reverse Fatou lower bound for `volume (⋂ N, ⋃ n ≥ N, A n)`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Four-chart source projective velocity and second-jet Lipschitz bound -/

/-- Four-chart projective velocity and second-jet Lipschitz bound for arbitrary multiplier `a ≠ 0`. -/
lemma proj_vel_and_secondJet_lip_fin4 {c_seq : ℤ → ℝ} {A A_hi d_max a K_f χ₀ C_w2 : ℝ}
    (k₁ : Fin 4) (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (_ha : a ≠ 0) (hCw2 : 0 ≤ C_w2)
    (hc_bd : ∀ j : ℕ, |c_seq j| ≤ d_max) (hA_pos : 0 < A) (hA_hi : A ≤ A_hi)
    {z₀ z₀' E Y E' Y' : ℝ × ℝ}
    (hbr : (B_orth a).det * det2 E Y = 1) (hbr' : (B_orth a).det * det2 E' Y' = 1)
    (hY_coord : projCoord k₁ Y = 1) (hY'_coord : projCoord k₁ Y' = 1)
    (hE : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hE' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) E') ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y') ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    {w2 w2' : ℕ → ℝ × ℝ}
    (hw2_step : ∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
        (sineOrbit (fun m => A * c_seq m) z₀ l)) (w2 l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀ l).1 *
        ((matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y).1) ^ 2, 0))
    (hw2'_step : ∀ l : ℕ, w2' (l + 1) =
      matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
        (sineOrbit (fun m => A * c_seq m) z₀' l)) (w2' l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀' l).1 *
        ((matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y').1) ^ 2, 0))
    (hw2_bd : ∀ l : ℕ, norm2 (w2 l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2'_bd : ∀ l : ℕ, norm2 (w2' l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) :
    let K_f1 := max 1 |a| * K_f
    let C_Y := (A_hi * d_max * binCTrig 1 K_f1 A_hi d_max χ₀ * K_f1 ^ 2) *
      (1 - Real.exp (-(978 / 1000) * χ₀))⁻¹
    let C_DY := binCDY 1 K_f1 A_hi d_max χ₀ * (1 + C_Y)
    let C_trig := binCTrig 1 K_f1 A_hi d_max χ₀ * (1 + C_Y)
    let C_detw := A_hi * d_max * (C_trig * K_f1 ^ 3 + 3 * K_f1 ^ 2 * C_DY) *
      (1 - Real.exp (-(1968 / 1000) * χ₀))⁻¹
    let C_w0 := C_detw + C_Y * C_w2 * (2 + K_f1)
    let b := -projCoord k₁ (w2 0)
    let b' := -projCoord k₁ (w2' 0)
    |b| ≤ C_w2 ∧ |b'| ≤ C_w2 ∧
    norm2 (Y' - Y) ≤ C_Y * norm2 (z₀' - z₀) ∧
    norm2 ((w2' 0 + (b' - b) • Y') - w2 0) ≤ C_w0 * norm2 (z₀' - z₀) := by
  intro K_f1 C_Y C_DY C_trig C_detw C_w0 b b'
  have hKf1 : 1 ≤ K_f1 := by
    have h1 : 1 ≤ max (1 : ℝ) |a| := le_max_left _ _; dsimp [K_f1]; nlinarith only [h1, hKf]
  have hKf_le1 : K_f ≤ K_f1 := by
    have h1 : 1 ≤ max (1 : ℝ) |a| := le_max_left _ _; dsimp [K_f1]; nlinarith only [h1, hKf]
  let sgn : ℝ := if k₁ = 0 ∨ k₁ = 2 then 1 else -1
  let idx : Bool := if k₁ = 0 ∨ k₁ = 1 then true else false
  have hsgn_sq : sgn ^ 2 = 1 := by fin_cases k₁ <;> norm_num [sgn]
  have hsgn_abs : |sgn| = 1 := by fin_cases k₁ <;> norm_num [sgn]
  have hcoord_eq : ∀ v : ℝ × ℝ, projCoord k₁ v = sgn * coordProj idx v := fun v => by
    fin_cases k₁ <;> simp [projCoord, coordProj, sgn, idx]
  let E₁ : ℝ × ℝ := (sgn * a) • E
  let Y₁ : ℝ × ℝ := sgn • Y
  let E₁' : ℝ × ℝ := (sgn * a) • E'
  let Y₁' : ℝ × ℝ := sgn • Y'
  have hbr1 : (1 : ℝ) * det2 E₁ Y₁ = 1 := by
    rw [one_mul]; dsimp [E₁, Y₁, det2]; rw [det_B_orth] at hbr; dsimp [det2] at hbr
    calc (sgn * a * E.1) * (sgn * Y.2) - (sgn * a * E.2) * (sgn * Y.1)
        = sgn ^ 2 * (a * (E.1 * Y.2 - E.2 * Y.1)) := by ring
      _ = 1 := by rw [hsgn_sq, hbr]; ring
  have hbr1' : (1 : ℝ) * det2 E₁' Y₁' = 1 := by
    rw [one_mul]; dsimp [E₁', Y₁', det2]; rw [det_B_orth] at hbr'; dsimp [det2] at hbr'
    calc (sgn * a * E'.1) * (sgn * Y'.2) - (sgn * a * E'.2) * (sgn * Y'.1)
        = sgn ^ 2 * (a * (E'.1 * Y'.2 - E'.2 * Y'.1)) := by ring
      _ = 1 := by rw [hsgn_sq, hbr']; ring
  have hY1_c : coordProj idx Y₁ = 1 := by
    have h1 := hcoord_eq Y; rw [hY_coord] at h1
    have h2 : coordProj idx Y₁ = sgn * coordProj idx Y := by
      cases idx <;> simp [coordProj, Y₁]
    rw [h2, ← h1]
  have hY1'_c : coordProj idx Y₁' = 1 := by
    have h1 := hcoord_eq Y'; rw [hY'_coord] at h1
    have h2 : coordProj idx Y₁' = sgn * coordProj idx Y' := by
      cases idx <;> simp [coordProj, Y₁']
    rw [h2, ← h1]
  have hE1 : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) E₁) ≤
      K_f1 * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) := fun l => by
    have hsm : matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) E₁ =
        (sgn * a) • matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) E := by
      dsimp [E₁, matApp]; ext <;> ring
    rw [hsm, norm2_smul, abs_mul, hsgn_abs, one_mul]
    exact (mul_le_mul (le_max_right 1 |a|) (hE l) (Real.sqrt_nonneg _)
      (le_trans zero_le_one (le_max_left 1 |a|))).trans_eq (by dsimp [K_f1]; ring)
  have hY1 : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y₁) ≤
      K_f1 * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) := fun l => by
    have hsm : matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y₁ =
        sgn • matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y := by
      dsimp [Y₁, matApp]; ext <;> ring
    rw [hsm, norm2_smul, hsgn_abs, one_mul]
    exact (hY l).trans (mul_le_mul_of_nonneg_right hKf_le1 (Real.exp_nonneg _))
  have hY1' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y₁') ≤
      K_f1 * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) := fun l => by
    have hsm : matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y₁' =
        sgn • matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y' := by
      dsimp [Y₁', matApp]; ext <;> ring
    rw [hsm, norm2_smul, hsgn_abs, one_mul]
    exact (hY' l).trans (mul_le_mul_of_nonneg_right hKf_le1 (Real.exp_nonneg _))
  have hw2_step1 : ∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
        (sineOrbit (fun m => A * c_seq m) z₀ l)) (w2 l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀ l).1 *
        ((matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y₁).1) ^ 2, 0) := fun l => by
    have hsq : ((matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y₁).1) ^ 2 =
        ((matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y).1) ^ 2 := by
      have h1 : (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y₁).1 =
          sgn * (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y).1 := by
        dsimp [Y₁, matApp]; ring
      rw [h1, mul_pow, hsgn_sq, one_mul]
    rw [hsq]; exact hw2_step l
  have hw2'_step1 : ∀ l : ℕ, w2' (l + 1) =
      matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
        (sineOrbit (fun m => A * c_seq m) z₀' l)) (w2' l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀' l).1 *
        ((matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y₁').1) ^ 2, 0) := fun l => by
    have hsq : ((matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y₁').1) ^ 2 =
        ((matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y').1) ^ 2 := by
      have h1 : (matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y₁').1 =
          sgn * (matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y').1 := by
        dsimp [Y₁', matApp]; ring
      rw [h1, mul_pow, hsgn_sq, one_mul]
    rw [hsq]; exact hw2'_step l
  have hE1' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) E₁') ≤
      K_f1 * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) := fun l => by
    have hsm : matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) E₁' =
        (sgn * a) • matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) E' := by
      dsimp [E₁', matApp]; ext <;> ring
    rw [hsm, norm2_smul, abs_mul, hsgn_abs, one_mul]
    exact (mul_le_mul (le_max_right 1 |a|) (hE' l) (Real.sqrt_nonneg _)
      (le_trans zero_le_one (le_max_left 1 |a|))).trans_eq (by dsimp [K_f1]; ring)
  have hlip := norm_Y_and_proj_w2_lip (idx := idx) hχ₀ hKf1 hAhi hd1 hCw2 hc_bd hA_pos hA_hi
    hbr1 hbr1' hY1_c hY1'_c hE1 hY1 hE1' hY1' hw2_step1 hw2'_step1 hw2_bd hw2'_bd
  have hb_eq : b = sgn * (-coordProj idx (w2 0)) := by dsimp [b]; rw [hcoord_eq]; ring
  have hb'_eq : b' = sgn * (-coordProj idx (w2' 0)) := by dsimp [b']; rw [hcoord_eq]; ring
  have hYdiff_eq : norm2 (Y₁' - Y₁) = norm2 (Y' - Y) := by
    rw [show Y₁' - Y₁ = sgn • (Y' - Y) from (smul_sub sgn Y' Y).symm,
      norm2_smul, hsgn_abs, one_mul]
  have hw0_eq' : (b' - b) • Y' = ((-coordProj idx (w2' 0)) - (-coordProj idx (w2 0))) • Y₁' := by
    rw [hb_eq, hb'_eq]; dsimp only [Y₁']
    apply Prod.ext
    · rw [Prod.smul_fst, Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    · rw [Prod.smul_snd, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  refine ⟨by rw [hb_eq, abs_mul, hsgn_abs, one_mul]; exact hlip.1,
    by rw [hb'_eq, abs_mul, hsgn_abs, one_mul]; exact hlip.2.1,
    by rw [← hYdiff_eq]; exact hlip.2.2.1,
    by rw [hw0_eq']; exact hlip.2.2.2⟩

/-! ### 2. Projective transformation of degree-`≤ 4` polynomial identity -/

/-- Projective pullback of a degree-`≤ 4` polynomial under `t = s / (1 - b * s)`. -/
def projPoly4 (b : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range 5,
    Polynomial.C (P.coeff k) * Polynomial.X ^ k * (1 - Polynomial.C b * Polynomial.X) ^ (4 - k)

lemma natDegree_projPoly4_le (b : ℝ) (P : Polynomial ℝ) : (projPoly4 b P).natDegree ≤ 4 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  unfold projPoly4
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk4 : k ≤ 4 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hdeg : (Polynomial.C (P.coeff k) * Polynomial.X ^ k *
      (1 - Polynomial.C b * Polynomial.X) ^ (4 - k)).natDegree ≤ 4 := by
    calc (Polynomial.C (P.coeff k) * Polynomial.X ^ k *
            (1 - Polynomial.C b * Polynomial.X) ^ (4 - k)).natDegree
        ≤ (Polynomial.C (P.coeff k) * Polynomial.X ^ k).natDegree +
            ((1 - Polynomial.C b * Polynomial.X) ^ (4 - k)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((Polynomial.C (P.coeff k)).natDegree + (Polynomial.X ^ k).natDegree) +
            (4 - k) * (1 - Polynomial.C b * Polynomial.X).natDegree :=
          add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
      _ ≤ (0 + k) + (4 - k) * 1 := by
          have h1 : (Polynomial.C (P.coeff k)).natDegree = 0 := Polynomial.natDegree_C _
          have h2 : (Polynomial.X ^ k : Polynomial ℝ).natDegree = k := Polynomial.natDegree_X_pow k
          have h3 : (1 - Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
            refine Polynomial.natDegree_sub_le_of_le (by rw [Polynomial.natDegree_one (R := ℝ)]) ?_
            exact Polynomial.natDegree_mul_le.trans
              (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)
          have h3m : (4 - k) * (1 - Polynomial.C b * Polynomial.X).natDegree ≤ (4 - k) * 1 :=
            Nat.mul_le_mul_left (4 - k) h3
          omega
      _ = 4 := by omega
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hm)

lemma eval_projPoly4 {b : ℝ} {P : Polynomial ℝ} (hdeg : P.natDegree ≤ 4)
    {s : ℝ} (hne : 1 - b * s ≠ 0) :
    (projPoly4 b P).eval s = (1 - b * s) ^ 4 * P.eval (projParamR b s) := by
  unfold projPoly4 projParamR
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk4 : k ≤ 4 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, div_pow]
  have hsplit : (1 - b * s) ^ 4 = (1 - b * s) ^ k * (1 - b * s) ^ (4 - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk4]
  rw [hsplit]
  have hpow_ne : (1 - b * s) ^ k ≠ 0 := pow_ne_zero k hne
  field_simp [hpow_ne]

/-! ### 3. Lagrange 5-node polynomial compactness on large subsets of `Ioo (-r) r` -/

/-- Uniform bound on all 5 coefficients of a degree-`≤ 4` polynomial bounded by `M` on a subset
`A ⊆ Ioo (-r) r` whose complement in `Ioo (-r) r` has Lebesgue measure `≤ ENNReal.ofReal (r / 5)`. -/
lemma poly4_coeff_bound_of_large_subset {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    {P : Polynomial ℝ} (hdeg : P.natDegree ≤ 4)
    {A : Set ℝ} (hA_sub : A ⊆ Ioo (-r) r)
    (hA_comp : volume (Ioo (-r) r \ A) ≤ ENNReal.ofReal (r / 5))
    (hP_bd : ∀ s ∈ A, |P.eval s| ≤ M) :
    ∀ k : Fin 5, |P.coeff k.val| ≤
      (5 * (1 + r) ^ 4 * (9 / (2 * r)) ^ 4 * 16) * M := by
  -- Pick 5 nodes `t j ∈ A ∩ Ioo (-r + (2*j)*(2*r/9)) (-r + (2*j+1)*(2*r/9))` (`j : Fin 5`)
  have hnode : ∀ j : Fin 5, ∃ t ∈ A,
      t ∈ Ioo (-r + (2 * (j.val : ℝ)) * (2 * r / 9)) (-r + (2 * (j.val : ℝ) + 1) * (2 * r / 9)) := by
    intro j
    let a_j : ℝ := -r + (2 * (j.val : ℝ)) * (2 * r / 9)
    let b_j : ℝ := -r + (2 * (j.val : ℝ) + 1) * (2 * r / 9)
    have hI_sub : Ioo a_j b_j ⊆ Ioo (-r) r := by
      intro x hx
      have hj4 : (j.val : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      exact ⟨by dsimp [a_j] at hx; nlinarith only [hx.1, hr, hj0],
        by dsimp [b_j] at hx; nlinarith only [hx.2, hr, hj4]⟩
    by_contra hne
    push Not at hne
    have hsub : Ioo a_j b_j ⊆ Ioo (-r) r \ A := fun x hx => ⟨hI_sub hx, fun hA => hne x hA hx⟩
    have hvol : volume (Ioo a_j b_j) = ENNReal.ofReal (2 * r / 9) := by
      rw [Real.volume_Ioo]; congr 1; dsimp [a_j, b_j]; ring
    have hle : ENNReal.ofReal (2 * r / 9) ≤ ENNReal.ofReal (r / 5) :=
      hvol ▸ (measure_mono hsub).trans hA_comp
    have hlt : r / 5 < 2 * r / 9 := by linarith only [hr]
    exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt) hle
  choose t htA htI using hnode
  have ht_abs : ∀ j : Fin 5, |t j| ≤ r := fun j =>
    abs_le.mpr ⟨(hA_sub (htA j)).1.le, (hA_sub (htA j)).2.le⟩
  have ht_sep : ∀ j k : Fin 5, j ≠ k → 2 * r / 9 ≤ |t j - t k| := by
    intro j k hjk
    have hjI := htI j; have hkI := htI k
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · have h1 : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hlt
      have hdiff : 2 * r / 9 ≤ t k - t j := by nlinarith only [hjI.2, hkI.1, h1, hr]
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [hdiff, hr])]; exact hdiff
    · have h1 : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
      have hdiff : 2 * r / 9 ≤ t j - t k := by nlinarith only [hkI.2, hjI.1, h1, hr]
      rw [abs_of_nonneg (by linarith only [hdiff, hr])]; exact hdiff
  -- Lagrange basis polynomials `L j = ∏ k ∈ univ.erase j, (X - C (t k)) * C ((t j - t k)⁻¹)`
  let L : Fin 5 → Polynomial ℝ := fun j =>
    ∏ k ∈ Finset.univ.erase j,
      (Polynomial.X - Polynomial.C (t k)) * Polynomial.C ((t j - t k)⁻¹)
  let Q : Polynomial ℝ := ∑ j : Fin 5, Polynomial.C (P.eval (t j)) * L j
  have hL_eval : ∀ j m : Fin 5, (L j).eval (t m) = if m = j then 1 else 0 := by
    intro j m
    dsimp only [L]
    rw [Polynomial.eval_prod]
    by_cases hmj : m = j
    · subst hmj; rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      refine Finset.prod_eq_one fun k hk => ?_
      have hne : t m - t k ≠ 0 := by
        have hsep := ht_sep m k (Ne.symm (Finset.ne_of_mem_erase hk))
        intro h0; rw [h0, abs_zero] at hsep; linarith only [hsep, hr]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact mul_inv_cancel₀ hne
    · rw [ite_eq_right_iff.mpr (fun h => (hmj h).elim)]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩) ?_
      simp
  have hQ_eq : Q = P := by
    have hdeg_L : ∀ j : Fin 5, (L j).natDegree ≤ 4 := fun j => by
      dsimp only [L]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ k ∈ Finset.univ.erase j, ((Polynomial.X - Polynomial.C (t k)) * Polynomial.C ((t j - t k)⁻¹)).natDegree
          ≤ ∑ _k ∈ Finset.univ.erase j, 1 := by
            refine Finset.sum_le_sum fun k _ => ?_
            refine Polynomial.natDegree_mul_le.trans ?_
            have h1 : (Polynomial.X - Polynomial.C (t k)).natDegree ≤ 1 :=
              Polynomial.natDegree_sub_le_of_le Polynomial.natDegree_X_le
                ((Polynomial.natDegree_C (t k)).le.trans (Nat.zero_le 1))
            simp only [Polynomial.natDegree_C, add_zero]; exact h1
        _ = 4 := by simp
    have hdeg_Q : Q.natDegree ≤ 4 := by
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp [hdeg_L j])
    have hsub_deg : (Q - P).natDegree ≤ 4 := Polynomial.natDegree_sub_le_of_le hdeg_Q hdeg
    have hroots : ∀ j : Fin 5, (Q - P).eval (t j) = 0 := fun j => by
      rw [Polynomial.eval_sub, show Q.eval (t j) = P.eval (t j) by
        dsimp only [Q]; rw [Polynomial.eval_finsetSum]
        simp_rw [Polynomial.eval_mul, Polynomial.eval_C, hL_eval]
        simp]
      ring
    have hinj : Function.Injective t := fun j k hjk => by
      by_contra hne; have hsep := ht_sep j k hne; rw [hjk, sub_self, abs_zero] at hsep; linarith only [hsep, hr]
    by_contra hne_QP
    have hne0 : Q - P ≠ 0 := sub_ne_zero.mpr hne_QP
    have hcard : 5 ≤ (Q - P).roots.card := by
      have hsub_s : (Finset.univ.image t).val ⊆ (Q - P).roots := by
        intro x hx
        rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨j, _, rfl⟩
        exact (Polynomial.mem_roots hne0).mpr (hroots j)
      have hnd : (Finset.univ.image t).val.Nodup := (Finset.univ.image t).nodup
      have hle : (Finset.univ.image t).card ≤ (Q - P).roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hsub_s)
      rwa [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hle
    have hle_deg := Polynomial.card_roots' (Q - P)
    omega
  -- Coefficient bound for each `L j` via induction on the 4-factor product
  have hprod_coeff : ∀ (s : Finset (Fin 5)) (j : Fin 5), j ∉ s →
      ∀ m : ℕ, |(∏ k ∈ s, ((Polynomial.X - Polynomial.C (t k)) * Polynomial.C ((t j - t k)⁻¹))).coeff m| ≤
        (2 * (1 + r) * (9 / (2 * r))) ^ s.card := by
    intro s j hjs
    induction s using Finset.induction_on with
    | empty =>
      intro m; simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
      by_cases hm : m = 0
      · subst hm; simp
      · simp [Polynomial.coeff_one, hm]
    | @insert a s has ih =>
      intro m
      have hj_a : j ≠ a := fun h => hjs (h ▸ Finset.mem_insert_self a s)
      have hj_s : j ∉ s := fun h => hjs (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ]
      let f := (Polynomial.X - Polynomial.C (t a)) * Polynomial.C ((t j - t a)⁻¹)
      let g := ∏ k ∈ s, ((Polynomial.X - Polynomial.C (t k)) * Polynomial.C ((t j - t k)⁻¹))
      have hf_eq : f = Polynomial.C ((t j - t a)⁻¹) * Polynomial.X +
          Polynomial.C (-(t a) * (t j - t a)⁻¹) := by
        dsimp only [f]
        rw [sub_mul, mul_comm Polynomial.X, ← Polynomial.C_mul, sub_eq_add_neg,
          ← Polynomial.C_neg, neg_mul]
      have hinv_le : |(t j - t a)⁻¹| ≤ 9 / (2 * r) := by
        rw [abs_inv]
        exact (inv_anti₀ (by positivity) (ht_sep j a hj_a)).trans_eq (by field_simp [hr.ne'])
      have hta_le : |-(t a) * (t j - t a)⁻¹| ≤ r * (9 / (2 * r)) := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul (ht_abs a) hinv_le (abs_nonneg _) hr.le
      have hcoeff_fg : (f * g).coeff m =
          (if m = 0 then 0 else (t j - t a)⁻¹ * g.coeff (m - 1)) +
          (-(t a) * (t j - t a)⁻¹) * g.coeff m := by
        rw [hf_eq, add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul]
        cases m with
        | zero => simp
        | succ m' => simp
      rw [hcoeff_fg]
      have hih_m := ih hj_s m
      have ht1 : |if m = 0 then 0 else (t j - t a)⁻¹ * g.coeff (m - 1)| ≤
          (9 / (2 * r)) * (2 * (1 + r) * (9 / (2 * r))) ^ s.card := by
        by_cases hm : m = 0
        · rw [ite_eq_left_iff.mpr fun h => (h hm).elim, abs_zero]; positivity
        · rw [ite_eq_right_iff.mpr fun h => (hm h).elim, abs_mul]
          exact mul_le_mul hinv_le (ih hj_s (m - 1)) (abs_nonneg _) (by positivity)
      have ht2 : |-(t a) * (t j - t a)⁻¹ * g.coeff m| ≤
          (r * (9 / (2 * r))) * (2 * (1 + r) * (9 / (2 * r))) ^ s.card := by
        rw [abs_mul]
        exact mul_le_mul hta_le hih_m (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans ?_)
      have hpow_nn : 0 ≤ (2 * (1 + r) * (9 / (2 * r))) ^ s.card := by positivity
      have hcoef_le : (9 / (2 * r)) + r * (9 / (2 * r)) ≤ 2 * (1 + r) * (9 / (2 * r)) := by
        have h9 : 0 ≤ 9 / (2 * r) := by positivity
        nlinarith only [h9, hr]
      exact (le_of_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right hcoef_le hpow_nn).trans_eq (by ring))
  intro k
  rw [← hQ_eq]
  dsimp only [Q]
  rw [Polynomial.finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin 5, |(Polynomial.C (P.eval (t j)) * L j).coeff k.val|
      ≤ ∑ _j : Fin 5, (M * (2 * (1 + r) * (9 / (2 * r))) ^ 4) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Polynomial.coeff_C_mul, abs_mul]
        have hL_bd := hprod_coeff (Finset.univ.erase j) j (Finset.notMem_erase j Finset.univ) k.val
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin] at hL_bd
        exact mul_le_mul (hP_bd (t j) (htA j)) hL_bd (abs_nonneg _) hM
    _ = (5 * (1 + r) ^ 4 * (9 / (2 * r)) ^ 4 * 16) * M := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Compactness for degree-`≤ 4` polynomials bounded uniformly on subsets `A_n ⊆ Ioo (-r) r`
whose complement measure in `Ioo (-r) r` is `≤ ENNReal.ofReal (r / 5)`. -/
theorem poly4_subseq_of_large_subset_bound {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    {P_seq : ℕ → Polynomial ℝ} {A_seq : ℕ → Set ℝ}
    (hdeg : ∀ n, (P_seq n).natDegree ≤ 4)
    (hA_sub : ∀ n, A_seq n ⊆ Ioo (-r) r)
    (hA_comp : ∀ n, volume (Ioo (-r) r \ A_seq n) ≤ ENNReal.ofReal (r / 5))
    (hbd : ∀ n, ∀ s ∈ A_seq n, |(P_seq n).eval s| ≤ M) :
    ∃ (φ : ℕ → ℕ) (P_lim : Polynomial ℝ),
      StrictMono φ ∧ P_lim.natDegree ≤ 4 ∧
      ∀ s : ℝ, Tendsto (fun n => (P_seq (φ n)).eval s) atTop (𝓝 (P_lim.eval s)) := by
  let B : ℝ := (5 * (1 + r) ^ 4 * (9 / (2 * r)) ^ 4 * 16) * M
  let S : Set (Fin 5 → ℝ) := Set.pi Set.univ (fun _ => Icc (-B) B)
  have hS_cpt : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  let v : ℕ → (Fin 5 → ℝ) := fun n k => (P_seq n).coeff k.val
  have hv_mem : ∀ n, v n ∈ S := fun n k _ =>
    abs_le.mp (poly4_coeff_bound_of_large_subset hr hM (hdeg n) (hA_sub n) (hA_comp n) (hbd n) k)
  obtain ⟨c_lim, _, φ, hφ_mono, hφ_lim⟩ := hS_cpt.tendsto_subseq hv_mem
  let P_lim : Polynomial ℝ := ∑ k : Fin 5, Polynomial.C (c_lim k) * Polynomial.X ^ k.val
  have hdeg_lim : P_lim.natDegree ≤ 4 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp only [P_lim]; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : m ≠ k.val := by omega
    simp [hne]
  refine ⟨φ, P_lim, hφ_mono, hdeg_lim, fun s => ?_⟩
  have hterm : ∀ k : Fin 5,
      Tendsto (fun n => (P_seq (φ n)).coeff k.val * s ^ k.val) atTop (𝓝 (c_lim k * s ^ k.val)) :=
    fun k => ((tendsto_pi_nhds.mp hφ_lim) k).mul_const (s ^ k.val)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 5)) fun k _ => hterm k
  have hlim_eq : ∑ k : Fin 5, c_lim k * s ^ k.val = P_lim.eval s := by
    dsimp only [P_lim]; rw [Polynomial.eval_finsetSum]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hlim_eq] at hsum
  exact hsum.congr fun n => by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg (φ n))), Fin.sum_univ_five]
    simp [Finset.sum_range_succ]

/-! ### 4. Two-moving-points directional derivatives for `frameComp` and `scheduleSignedSecant` -/

/-- Directional derivative of `y ↦ frameComp (B_orth a) y` along two moving sequences
`y_n, y'_n → y` (`y ≠ 0`) with `(ρ_n)⁻¹ • (y'_n - y_n) → v`. -/
lemma tendsto_frameComp_diff_quot_two_moving {a : ℝ} (ha : a ≠ 0)
    {y_seq y'_seq : ℕ → ℝ × ℝ} {y v : ℝ × ℝ} {ρ_seq : ℕ → ℝ}
    (hy : y ≠ 0) (hy_lim : Tendsto y_seq atTop (𝓝 y)) (hy'_lim : Tendsto y'_seq atTop (𝓝 y))
    (hρ_ne : ∀ n, ρ_seq n ≠ 0)
    (hy_quot : Tendsto (fun n => (ρ_seq n)⁻¹ • (y'_seq n - y_seq n)) atTop (𝓝 v)) :
    Tendsto (fun n => (ρ_seq n)⁻¹ • (frameComp (B_orth a) (y'_seq n) - frameComp (B_orth a) (y_seq n)))
      atTop (𝓝 (frameCompDotExpr a y v)) := by
  have hnsq_pos : 0 < normSq2 y := by
    unfold normSq2; by_contra hle; push Not at hle
    have h1 : y.1 ^ 2 = 0 := by linarith [sq_nonneg y.1, sq_nonneg y.2]
    have h2 : y.2 ^ 2 = 0 := by linarith [sq_nonneg y.1, sq_nonneg y.2]
    exact hy (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
  have hcont_nsq : Continuous normSq2 := (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hnsq_lim : Tendsto (fun n => normSq2 (y_seq n)) atTop (𝓝 (normSq2 y)) :=
    (hcont_nsq.tendsto y).comp hy_lim
  have hnsq'_lim : Tendsto (fun n => normSq2 (y'_seq n)) atTop (𝓝 (normSq2 y)) :=
    (hcont_nsq.tendsto y).comp hy'_lim
  have hnsq_ev : ∀ᶠ n in atTop, normSq2 (y_seq n) ≠ 0 ∧ normSq2 (y'_seq n) ≠ 0 :=
    ((hnsq_lim.eventually (lt_mem_nhds hnsq_pos)).and
      (hnsq'_lim.eventually (lt_mem_nhds hnsq_pos))).mono fun _ ⟨h1, h2⟩ => ⟨h1.ne', h2.ne'⟩
  have hy1_q : Tendsto (fun n => (ρ_seq n)⁻¹ * ((y'_seq n).1 - (y_seq n).1)) atTop (𝓝 v.1) :=
    continuous_fst.continuousAt.tendsto.comp hy_quot
  have hy2_q : Tendsto (fun n => (ρ_seq n)⁻¹ * ((y'_seq n).2 - (y_seq n).2)) atTop (𝓝 v.2) :=
    continuous_snd.continuousAt.tendsto.comp hy_quot
  have hy1_l := continuous_fst.continuousAt.tendsto.comp hy_lim
  have hy2_l := continuous_snd.continuousAt.tendsto.comp hy_lim
  have hy1'_l := continuous_fst.continuousAt.tendsto.comp hy'_lim
  have hy2'_l := continuous_snd.continuousAt.tendsto.comp hy'_lim
  have hnsq_q : Tendsto (fun n => (ρ_seq n)⁻¹ * (normSq2 (y'_seq n) - normSq2 (y_seq n))) atTop
      (𝓝 (2 * (y.1 * v.1 + y.2 * v.2))) := by
    have h := ((hy1'_l.add hy1_l).mul hy1_q).add ((hy2'_l.add hy2_l).mul hy2_q)
    have hlim_eq : (y.1 + y.1) * v.1 + (y.2 + y.2) * v.2 = 2 * (y.1 * v.1 + y.2 * v.2) := by ring
    rw [hlim_eq] at h
    exact h.congr fun n => by dsimp only [Function.comp_apply, normSq2]; ring
  have hrot_q : Tendsto (fun n => (ρ_seq n)⁻¹ • (((y'_seq n).2 - (y_seq n).2, -((y'_seq n).1 - (y_seq n).1))))
      atTop (𝓝 (v.2, -v.1)) := by
    refine (hy2_q.prodMk_nhds hy1_q.neg).congr fun n => ?_
    apply Prod.ext
    · rfl
    · change -((ρ_seq n)⁻¹ * ((y'_seq n).1 - (y_seq n).1)) = (ρ_seq n)⁻¹ * -((y'_seq n).1 - (y_seq n).1); ring
  have hterm1 : Tendsto (fun n => (a * normSq2 (y'_seq n))⁻¹ •
      ((ρ_seq n)⁻¹ • (((y'_seq n).2 - (y_seq n).2, -((y'_seq n).1 - (y_seq n).1)))))
      atTop (𝓝 ((a * normSq2 y)⁻¹ • (v.2, -v.1))) :=
    ((hnsq'_lim.const_mul a).inv₀ (mul_ne_zero ha hnsq_pos.ne')).smul hrot_q
  have hden_lim : Tendsto (fun n => a * normSq2 (y'_seq n) * normSq2 (y_seq n)) atTop
      (𝓝 (a * (normSq2 y) ^ 2)) := by
    simpa [sq, mul_assoc] using (hnsq'_lim.const_mul a).mul hnsq_lim
  have hrot_y : Tendsto (fun n => ((y_seq n).2, -(y_seq n).1)) atTop (𝓝 (y.2, -y.1)) :=
    hy2_l.prodMk_nhds hy1_l.neg
  have hterm2 := (hnsq_q.div hden_lim (mul_ne_zero ha (pow_ne_zero 2 hnsq_pos.ne'))).smul hrot_y
  refine (hterm1.sub hterm2).congr' ?_
  filter_upwards [hnsq_ev] with n ⟨hne, hne'⟩
  rw [frameComp_B_orth ha, frameComp_B_orth ha]
  ext <;> dsimp [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
    field_simp [ha, hne, hne', hρ_ne n] <;> ring

/-- MVT two-moving-points difference quotient for `Real.sin` and `Real.cos`. -/
private lemma tendsto_sin_cos_two_moving {x_seq x'_seq ρ_seq : ℕ → ℝ} {x₀ v : ℝ}
    (hx_lim : Tendsto x_seq atTop (𝓝 x₀)) (hx'_lim : Tendsto x'_seq atTop (𝓝 x₀))
    (_hρ_ne : ∀ n, ρ_seq n ≠ 0)
    (hquot : Tendsto (fun n => (x'_seq n - x_seq n) / ρ_seq n) atTop (𝓝 v)) :
    Tendsto (fun n => (Real.sin (x'_seq n) - Real.sin (x_seq n)) / ρ_seq n) atTop
      (𝓝 (Real.cos x₀ * v)) ∧
    Tendsto (fun n => (Real.cos (x'_seq n) - Real.cos (x_seq n)) / ρ_seq n) atTop
      (𝓝 (-Real.sin x₀ * v)) := by
  have hmvt : ∀ (f f' : ℝ → ℝ), (∀ t, HasDerivAt f (f' t) t) → Continuous f' →
      Tendsto (fun n => (f (x'_seq n) - f (x_seq n)) / ρ_seq n) atTop (𝓝 (f' x₀ * v)) := by
    intro f f' hder hcont
    have hex : ∀ n, ∃ ξ : ℝ, min (x_seq n) (x'_seq n) ≤ ξ ∧ ξ ≤ max (x_seq n) (x'_seq n) ∧
        f (x'_seq n) - f (x_seq n) = f' ξ * (x'_seq n - x_seq n) := fun n => by
      rcases lt_trichotomy (x_seq n) (x'_seq n) with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
          (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
        refine ⟨ξ, by rw [min_eq_left hlt.le]; exact hξ.1.le,
          by rw [max_eq_right hlt.le]; exact hξ.2.le, ?_⟩
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope; linarith
      · refine ⟨x_seq n, by simp [heq], by simp [heq], by simp [heq]⟩
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
          (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
        refine ⟨ξ, by rw [min_eq_right hgt.le]; exact hξ.1.le,
          by rw [max_eq_left hgt.le]; exact hξ.2.le, ?_⟩
        rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope; linarith
    choose ξ hξ_lo hξ_hi hξ_eq using hex
    have hξ_lim : Tendsto ξ atTop (𝓝 x₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [min_self] using hx_lim.min hx'_lim)
        (by simpa only [max_self] using hx_lim.max hx'_lim) hξ_lo hξ_hi
    exact ((hcont.continuousAt.tendsto.comp hξ_lim).mul hquot).congr fun n => by
      dsimp only [Function.comp_apply]; rw [hξ_eq n, mul_div_assoc]
  exact ⟨hmvt Real.sin Real.cos Real.hasDerivAt_sin Real.continuous_cos,
    hmvt Real.cos (fun t => -Real.sin t) Real.hasDerivAt_cos Real.continuous_sin.neg⟩

/-- Two-moving-points past-orbit difference quotient convergence. -/
private lemma past_orbit_diff_quot_two_moving {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z_seq z'_seq : ℕ → ℝ × ℝ} {z_x V : ℝ × ℝ} {ρ_seq : ℕ → ℝ}
    (hz_lim : Tendsto z_seq atTop (𝓝 z_x)) (hz'_lim : Tendsto z'_seq atTop (𝓝 z_x))
    (hρ_ne : ∀ n, ρ_seq n ≠ 0)
    (hV_lim : Tendsto (fun n => (ρ_seq n)⁻¹ • (z'_seq n - z_seq n)) atTop (𝓝 V)) :
    ∀ l : ℕ,
      Tendsto (fun n => (ρ_seq n)⁻¹ •
          (scheduleLiftPast A d i₀ l (z'_seq n) - scheduleLiftPast A d i₀ l (z_seq n)))
        atTop (𝓝 (scheduleVarPast A d i₀ z_x V 0 l)) := by
  intro l
  induction l with
  | zero => exact hV_lim
  | succ l ih =>
    let K_l : ℝ := A * d.entry (i₀ - ((l + 1 : ℕ) : ℤ)).natAbs
    have hcont_l : Continuous (scheduleLiftPast A d i₀ l) :=
      (continuous_scheduleLiftPast_joint d i₀ l).comp (continuous_const.prodMk continuous_id)
    have hz_l : Tendsto (fun n => scheduleLiftPast A d i₀ l (z_seq n)) atTop
        (𝓝 (scheduleLiftPast A d i₀ l z_x)) := hcont_l.continuousAt.tendsto.comp hz_lim
    have hz'_l : Tendsto (fun n => scheduleLiftPast A d i₀ l (z'_seq n)) atTop
        (𝓝 (scheduleLiftPast A d i₀ l z_x)) := hcont_l.continuousAt.tendsto.comp hz'_lim
    have hq1 : Tendsto (fun n => (ρ_seq n)⁻¹ * ((scheduleLiftPast A d i₀ l (z'_seq n)).1 -
        (scheduleLiftPast A d i₀ l (z_seq n)).1)) atTop (𝓝 (scheduleVarPast A d i₀ z_x V 0 l).1) :=
      continuous_fst.continuousAt.tendsto.comp ih
    have hq2 : Tendsto (fun n => (ρ_seq n)⁻¹ * ((scheduleLiftPast A d i₀ l (z'_seq n)).2 -
        (scheduleLiftPast A d i₀ l (z_seq n)).2)) atTop (𝓝 (scheduleVarPast A d i₀ z_x V 0 l).2) :=
      continuous_snd.continuousAt.tendsto.comp ih
    have hsin_q := (tendsto_sin_cos_two_moving (continuous_snd.continuousAt.tendsto.comp hz_l)
      (continuous_snd.continuousAt.tendsto.comp hz'_l) hρ_ne
      (hq2.congr fun n => by dsimp only [Function.comp_apply]; rw [inv_mul_eq_div])).1
    have h2nd := ((hq2.const_mul 2).add (hsin_q.const_mul K_l)).sub hq1
    have hrec_step : ∀ w : ℝ × ℝ, scheduleLiftPast A d i₀ (l + 1) w =
        ((scheduleLiftPast A d i₀ l w).2,
          2 * (scheduleLiftPast A d i₀ l w).2 +
          K_l * Real.sin (scheduleLiftPast A d i₀ l w).2 -
          (scheduleLiftPast A d i₀ l w).1) := fun _ => rfl
    have hvar_step : scheduleVarPast A d i₀ z_x V 0 (l + 1) =
        ((scheduleVarPast A d i₀ z_x V 0 l).2,
          2 * (scheduleVarPast A d i₀ z_x V 0 l).2 +
          K_l * (Real.cos (scheduleLiftPast A d i₀ l z_x).2 * (scheduleVarPast A d i₀ z_x V 0 l).2) -
          (scheduleVarPast A d i₀ z_x V 0 l).1) := by
      dsimp only [scheduleVarPast]
      rw [zero_mul, zero_mul, zero_mul, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero,
        scheduleLiftDeriv_inv_eq_sl2Inv]
      have horb : (scheduleTwoSidedOrb A d i₀ z_x (-1 - (l : ℤ))).1 =
          (scheduleLiftPast A d i₀ l z_x).2 := by
        rw [show (-1 : ℤ) - (l : ℤ) = -((l + 1 : ℕ) : ℤ) by omega]; rfl
      ext
      · simp [sl2Inv, scheduleLiftDeriv, matApp]
      · simp only [sl2Inv, scheduleLiftDeriv, matApp, K_l, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [show i₀ + -((l + 1 : ℕ) : ℤ) = i₀ - ((l + 1 : ℕ) : ℤ) by omega,
          show -((l + 1 : ℕ) : ℤ) = -1 - (l : ℤ) by omega, horb]; ring
    rw [hvar_step]
    exact (hq2.prodMk_nhds h2nd).congr fun n => by
      rw [hrec_step (z'_seq n), hrec_step (z_seq n)]
      apply Prod.ext
      · rfl
      · dsimp only [Function.comp_apply, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        field_simp [hρ_ne n]; ring

/-- Two-moving-points signed-secant convergence `det2 (e_n n) (e'_n n) / ρ_n → scheduleSignedSecant`. -/
theorem past_secant_tendsto_two_moving {A a χ_p K_p : ℝ} {d : SineSchedule} {i₀ : ℤ}
    (hA : 0 < A) (ha : a ≠ 0) (hχp : 0 < χ_p) (hKp : 1 ≤ K_p)
    {z_seq z'_seq e_seq e'_seq y_seq : ℕ → ℝ × ℝ} {z_x e_x V : ℝ × ℝ} {ρ_seq : ℕ → ℝ}
    (hbr_n : ∀ n, a * det2 (e_seq n) (y_seq n) = 1)
    (he_n : ∀ n l : ℕ, norm2 (scheduleVecPast A d i₀ (z_seq n) (e_seq n) l) ≤
      K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)))
    (hy_n : ∀ n l : ℕ, norm2 (scheduleVecPast A d i₀ (z_seq n) (y_seq n) l) ≤
      K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)))
    (he'_n : ∀ n l : ℕ, norm2 (scheduleVecPast A d i₀ (z'_seq n) (e'_seq n) l) ≤
      K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)))
    (hz_lim : Tendsto z_seq atTop (𝓝 z_x)) (hz'_lim : Tendsto z'_seq atTop (𝓝 z_x))
    (he_lim : Tendsto e_seq atTop (𝓝 e_x)) (he'_lim : Tendsto e'_seq atTop (𝓝 e_x))
    (hρ_ne : ∀ n, ρ_seq n ≠ 0)
    (hV_lim : Tendsto (fun n => (ρ_seq n)⁻¹ • (z'_seq n - z_seq n)) atTop (𝓝 V)) :
    Tendsto (fun n => det2 (e_seq n) (e'_seq n) / ρ_seq n) atTop
      (𝓝 (scheduleSignedSecant A d i₀ z_x e_x V 0)) := by
  let d_max := schedEntryMax d
  let C_orb := pastOrbLipConst A d a χ_p K_p
  have hCorb_pos := pastOrbLipConst_pos (A := A) (d := d) (χ_p := χ_p) ha hKp
  let r_exp : ℝ := Real.exp (-(988 / 1000) * χ_p)
  have hr_lt1 : r_exp < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nn : 0 ≤ r_exp := Real.exp_nonneg _
  have horb_q := past_orbit_diff_quot_two_moving (A := A) (d := d) (i₀ := i₀) hz_lim hz'_lim hρ_ne hV_lim
  have hquot_norm : Tendsto (fun n => norm2 (z'_seq n - z_seq n) / |ρ_seq n|) atTop (𝓝 (norm2 V)) := by
    have hcont : Continuous norm2 :=
      Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    exact (hcont.continuousAt.tendsto.comp hV_lim).congr fun n => by
      dsimp only [Function.comp_apply]; rw [norm2_smul, abs_inv, inv_mul_eq_div]
  have hquot_bd : ∀ᶠ n in atTop, norm2 (z'_seq n - z_seq n) / |ρ_seq n| ≤ norm2 V + 1 :=
    (hquot_norm.eventually (gt_mem_nhds (lt_add_one (norm2 V)))).mono fun _ h => h.le
  let F : ℕ → ℕ → ℝ := fun n l =>
    let j : ℤ := -((l + 1 : ℕ) : ℤ)
    let c_l := d.entry (i₀ + j).natAbs
    det2 (scheduleVecPast A d i₀ (z_seq n) (e_seq n) l)
      ((A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ (z'_seq n) j).1 -
        A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ (z_seq n) j).1) *
        (scheduleVecPast A d i₀ (z'_seq n) (e'_seq n) (l + 1)).1, 0) / ρ_seq n
  have hF_sum : ∀ n, det2 (e_seq n) (e'_seq n) / ρ_seq n = ∑' l, F n l := fun n => by
    have htel := past_det2_telescope (by linarith : 0 ≤ K_p) (by linarith : 0 ≤ K_p) hχp hχp
      (he_n n) (he'_n n)
    rw [htel.2, ← tsum_div_const]
  simp_rw [hF_sum]; unfold scheduleSignedSecant
  have hdom : Summable (fun l : ℕ => (2 * A * d_max * C_orb * K_p ^ 2 * (norm2 V + 1)) * r_exp ^ l) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
  refine tendsto_tsum_of_dominated_convergence (𝓕 := atTop) hdom (fun l => ?_) ?_
  · let j : ℤ := -((l + 1 : ℕ) : ℤ)
    let c_l := d.entry (i₀ + j).natAbs
    have hcont_l1 : Continuous (scheduleLiftPast A d i₀ (l + 1)) :=
      (continuous_scheduleLiftPast_joint d i₀ (l + 1)).comp (continuous_const.prodMk continuous_id)
    have hz_j : Tendsto (fun n => (scheduleTwoSidedOrb A d i₀ (z_seq n) j).1) atTop
        (𝓝 (scheduleTwoSidedOrb A d i₀ z_x j).1) :=
      (continuous_fst.comp hcont_l1).continuousAt.tendsto.comp hz_lim
    have hz'_j : Tendsto (fun n => (scheduleTwoSidedOrb A d i₀ (z'_seq n) j).1) atTop
        (𝓝 (scheduleTwoSidedOrb A d i₀ z_x j).1) :=
      (continuous_fst.comp hcont_l1).continuousAt.tendsto.comp hz'_lim
    have hzj_q : Tendsto (fun n => ((scheduleTwoSidedOrb A d i₀ (z'_seq n) j).1 -
        (scheduleTwoSidedOrb A d i₀ (z_seq n) j).1) / ρ_seq n) atTop
        (𝓝 (scheduleVarPast A d i₀ z_x V 0 (l + 1)).1) :=
      (continuous_fst.continuousAt.tendsto.comp (horb_q (l + 1))).congr fun n => by
        dsimp only [Function.comp_apply, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        rw [inv_mul_eq_div]; rfl
    have hcos_q := (tendsto_sin_cos_two_moving hz_j hz'_j hρ_ne hzj_q).2
    have he_l_lim : Tendsto (fun n => (scheduleVecPast A d i₀ (z_seq n) (e_seq n) l).2) atTop
        (𝓝 (scheduleVecPast A d i₀ z_x e_x l).2) := by
      have h1 : Tendsto (fun n => (A, (z_seq n, e_seq n))) atTop (𝓝 (A, (z_x, e_x))) :=
        (tendsto_const_nhds (x := A)).prodMk_nhds (hz_lim.prodMk_nhds he_lim)
      have h2 := (continuous_scheduleVecPast_joint d i₀ l).continuousAt.tendsto.comp h1
      exact (continuous_snd.continuousAt.tendsto.comp h2).congr fun _ => rfl
    have he'_l1_lim : Tendsto (fun n => (scheduleVecPast A d i₀ (z'_seq n) (e'_seq n) (l + 1)).1) atTop
        (𝓝 (scheduleVecPast A d i₀ z_x e_x (l + 1)).1) := by
      have h1 : Tendsto (fun n => (A, (z'_seq n, e'_seq n))) atTop (𝓝 (A, (z_x, e_x))) :=
        (tendsto_const_nhds (x := A)).prodMk_nhds (hz'_lim.prodMk_nhds he'_lim)
      have h2 := (continuous_scheduleVecPast_joint d i₀ (l + 1)).continuousAt.tendsto.comp h1
      exact (continuous_fst.continuousAt.tendsto.comp h2).congr fun _ => rfl
    have hlim_all := (he_l_lim.neg).mul (((hcos_q.const_mul (A * c_l)).mul he'_l1_lim))
    have htarget : -(scheduleVecPast A d i₀ z_x e_x l).2 *
        (A * c_l * (-Real.sin (scheduleTwoSidedOrb A d i₀ z_x j).1 * (scheduleVarPast A d i₀ z_x V 0 (l + 1)).1) *
          (scheduleVecPast A d i₀ z_x e_x (l + 1)).1) =
        scheduleSecantTerm A d i₀ z_x e_x V 0 l := by
      unfold scheduleSecantTerm scheduleLiftDeriv2 det2
      simp only [Prod.fst_add, Prod.snd_add, add_zero, j, c_l]; ring
    rw [htarget] at hlim_all
    exact hlim_all.congr fun n => by dsimp only [F, det2, j, c_l]; ring
  · filter_upwards [hquot_bd] with n hn l
    rw [Real.norm_eq_abs]; dsimp only [F]
    let j : ℤ := -((l + 1 : ℕ) : ℤ)
    let c_l := d.entry (i₀ + j).natAbs
    have hcos := past_orbit_linear_lip_of_bin (z_x' := z'_seq n) hA hχp hKp ha (hbr_n n) (he_n n) (hy_n n) l
    have he_l := he_n n l
    have he'_l1 := he'_n n (l + 1)
    have hfst : |(scheduleVecPast A d i₀ (z'_seq n) (e'_seq n) (l + 1)).1| ≤
        norm2 (scheduleVecPast A d i₀ (z'_seq n) (e'_seq n) (l + 1)) := by
      rw [norm2, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [normSq2]; linarith [sq_nonneg (scheduleVecPast A d i₀ (z'_seq n) (e'_seq n) (l + 1)).2])
    have he'_le : |(scheduleVecPast A d i₀ (z'_seq n) (e'_seq n) (l + 1)).1| ≤
        K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) :=
      (hfst.trans he'_l1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; nlinarith)) (by linarith))
    have hdz_nn : 0 ≤ norm2 (z'_seq n - z_seq n) := norm2_nonneg_r11 _
    have hdet_le := abs_det2_le_r11 (scheduleVecPast A d i₀ (z_seq n) (e_seq n) l)
      ((A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ (z'_seq n) j).1 -
        A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ (z_seq n) j).1) *
        (scheduleVecPast A d i₀ (z'_seq n) (e'_seq n) (l + 1)).1, 0)
    have hnorm0 : ∀ s : ℝ, norm2 (s, 0) = |s| := fun s => by
      rw [norm2, normSq2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    rw [hnorm0] at hdet_le
    have hcl : |c_l| ≤ d_max := abs_entry_le_schedEntryMax d _
    have hd1 : 1 ≤ d_max := one_le_schedEntryMax d
    have h2' : |(A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ (z'_seq n) j).1 -
          A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ (z_seq n) j).1) *
        (scheduleVecPast A d i₀ (z'_seq n) (e'_seq n) (l + 1)).1| ≤
        A * d_max * (C_orb * norm2 (z'_seq n - z_seq n) * Real.exp ((1010 / 1000) * χ_p * (l : ℝ))) *
          (K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ))) := by
      rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_pos hA]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hcl hA.le) hcos (abs_nonneg _) (by positivity))
        he'_le (abs_nonneg _) (by positivity)
    have hexp : Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) *
        (Real.exp ((1010 / 1000) * χ_p * (l : ℝ)) * Real.exp (-(999 / 1000) * χ_p * (l : ℝ))) = r_exp ^ l := by
      dsimp only [r_exp]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; ring
    have hnum_bd : |det2 (scheduleVecPast A d i₀ (z_seq n) (e_seq n) l)
        ((A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ (z'_seq n) j).1 -
          A * c_l * Real.cos (scheduleTwoSidedOrb A d i₀ (z_seq n) j).1) *
          (scheduleVecPast A d i₀ (z'_seq n) (e'_seq n) (l + 1)).1, 0)| ≤
        (2 * A * d_max * C_orb * K_p ^ 2 * norm2 (z'_seq n - z_seq n)) * r_exp ^ l :=
      hdet_le.trans ((mul_le_mul (mul_le_mul_of_nonneg_left he_l zero_le_two) h2' (abs_nonneg _)
        (by positivity)).trans_eq (by rw [← hexp]; ring))
    rw [abs_div]
    calc |det2 _ _| / |ρ_seq n|
        ≤ ((2 * A * d_max * C_orb * K_p ^ 2 * norm2 (z'_seq n - z_seq n)) * r_exp ^ l) / |ρ_seq n| :=
          div_le_div_of_nonneg_right hnum_bd (abs_nonneg _)
      _ = (2 * A * d_max * C_orb * K_p ^ 2 * (norm2 (z'_seq n - z_seq n) / |ρ_seq n|)) * r_exp ^ l := by ring
      _ ≤ (2 * A * d_max * C_orb * K_p ^ 2 * (norm2 V + 1)) * r_exp ^ l := by gcongr

/-! ### 5. Reverse Fatou lower bound for `limsup` inside `Ioo (-r) r` -/

/-- Reverse Fatou lower bound: if `A n ⊆ Ioo (-r) r` are measurable with `c ≤ volume (A n)` for
all `n`, then `S := ⋂ N, ⋃ n ≥ N, A n` is measurable, `S ⊆ Ioo (-r) r`, and `c ≤ volume S`. -/
lemma volume_limsup_ge_of_subset_Ioo {r : ℝ} {c : ℝ≥0∞} {A : ℕ → Set ℝ}
    (hA_meas : ∀ n, MeasurableSet (A n)) (hA_sub : ∀ n, A n ⊆ Ioo (-r) r)
    (hA_vol : ∀ n, c ≤ volume (A n)) :
    let S : Set ℝ := ⋂ N : ℕ, ⋃ (n : ℕ) (_ : N ≤ n), A n
    MeasurableSet S ∧ S ⊆ Ioo (-r) r ∧ c ≤ volume S := by
  intro S
  let U : ℕ → Set ℝ := fun N => ⋃ (n : ℕ) (_ : N ≤ n), A n
  have hU_meas : ∀ N, MeasurableSet (U N) := fun N =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hA_meas n
  have hU_anti : Antitone U := fun N₁ N₂ hN x hx => by
    rcases mem_iUnion₂.mp hx with ⟨n, hn, hxn⟩
    exact mem_iUnion₂.mpr ⟨n, le_trans hN hn, hxn⟩
  have hU_sub : ∀ N, U N ⊆ Ioo (-r) r := fun N x hx => by
    rcases mem_iUnion₂.mp hx with ⟨n, _, hxn⟩; exact hA_sub n hxn
  have hU0_fin : volume (U 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono (hU_sub 0))
  have hS_meas : MeasurableSet S := MeasurableSet.iInter hU_meas
  have hS_sub : S ⊆ Ioo (-r) r := fun x hx => hU_sub 0 (mem_iInter.mp hx 0)
  have htend := tendsto_measure_iInter_atTop (fun N => (hU_meas N).nullMeasurableSet) hU_anti ⟨0, hU0_fin⟩
  exact ⟨hS_meas, hS_sub, ge_of_tendsto' htend fun N =>
    (hA_vol N).trans (measure_mono fun x hx => mem_iUnion₂.mpr ⟨N, le_rfl, hx⟩)⟩

end SmallParameterStandardMap.Rigidity.R11
