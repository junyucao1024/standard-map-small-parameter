module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1a1_MontelNormalFamily

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1b1): Projective Shear Identities & `B_orth` Bounds

Exports:
- `B_orth_K` and `B_orth_bounds`: explicit operator-norm and lower bounds for `B_orth a` (`a ≠ 0`).
- `shearStepComplex_projParam_eq`: exact projective transformation law
  `shearStepComplex B K i (Γ_i ∘ projParam b) (Γ_{i+1} ∘ projParam b) w = (1 - b w) ^ 4 * shearStepComplex B K i Γ_i Γ_{i+1} (projParam b w)`.
- `tay4C_projParam_mul_pow4`: exact Taylor-remainder equivariance
  `G ζ - tay4C G ζ = (1 - b ζ) ^ 4 * (F (projParam b ζ) - tay4C F (projParam b ζ))` for
  `G ζ := (1 - b ζ) ^ 4 * F (projParam b ζ)`.
- `projShearSeriesC` and `projShearSeriesC_real`: projective complex shear series and its exact
  real-axis agreement with `(1 - b s) ^ 4 * curveShearSeries (B_orth a) C (projParamR b s)`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Explicit norm bounds for `B_orth a` -/

/-- Uniform operator-norm bound constant `K_B ≥ 1` for `B_orth a` (`a ≠ 0`). -/
def B_orth_K (a : ℝ) : ℝ :=
  max 1 (max |a| (max (Real.sqrt |a|) (Real.sqrt |a|)⁻¹))

lemma one_le_B_orth_K (a : ℝ) : 1 ≤ B_orth_K a := le_max_left _ _

lemma B_orth_bounds {a : ℝ} (ha : a ≠ 0) :
    let K_B := B_orth_K a
    1 ≤ K_B ∧
    |(B_orth a).det| ≤ K_B ∧
    (∀ v : ℂ × ℂ, ‖matAppC (B_orth a) v‖ ≤ K_B * ‖v‖) ∧
    (∀ v : ℂ × ℂ, ‖matAppC (B_orth a)⁻¹ v‖ ≤ K_B * ‖v‖) ∧
    (∀ y : ℝ × ℝ, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp (B_orth a) y)) := by
  intro K_B
  have h1 : 1 ≤ K_B := one_le_B_orth_K a
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hsq_pos : 0 < Real.sqrt |a| := Real.sqrt_pos.mpr ha_pos
  have ha_le : |a| ≤ K_B := (le_max_left _ _).trans (le_max_right _ _)
  have hsq_le : Real.sqrt |a| ≤ K_B :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hsqi_le : (Real.sqrt |a|)⁻¹ ≤ K_B :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hsgn_abs : |(if 0 ≤ a then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
  have hB_norm : ∀ v : ℂ × ℂ, ‖matAppC (B_orth a) v‖ ≤ K_B * ‖v‖ := fun v => by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · have h1' : (matAppC (B_orth a) v).1 = (Real.sqrt |a| : ℂ) * v.1 := by
        simp [matAppC, B_orth]
      rw [h1', norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le]
      exact mul_le_mul hsq_le (le_max_left _ _) (norm_nonneg _) (by linarith)
    · have h2' : (matAppC (B_orth a) v).2 = ((if 0 ≤ a then (1 : ℝ) else -1) * Real.sqrt |a| : ℂ) * v.2 := by
        by_cases h0 : 0 ≤ a <;> simp [matAppC, B_orth, h0]
      rw [h2', norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, hsgn_abs, one_mul, Real.norm_of_nonneg hsq_pos.le]
      exact mul_le_mul hsq_le (le_max_right _ _) (norm_nonneg _) (by linarith)
  have hBi_norm : ∀ v : ℂ × ℂ, ‖matAppC (B_orth a)⁻¹ v‖ ≤ K_B * ‖v‖ := fun v => by
    rw [inv_B_orth ha, Prod.norm_def, max_le_iff]
    constructor
    · have h1' : (matAppC !![(Real.sqrt |a|)⁻¹, 0; 0, (if 0 ≤ a then (1 : ℝ) else -1) * (Real.sqrt |a|)⁻¹] v).1 =
          ((Real.sqrt |a|)⁻¹ : ℂ) * v.1 := by simp [matAppC]
      rw [h1', norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le]
      exact mul_le_mul hsqi_le (le_max_left _ _) (norm_nonneg _) (by linarith)
    · have h2' : (matAppC !![(Real.sqrt |a|)⁻¹, 0; 0, (if 0 ≤ a then (1 : ℝ) else -1) * (Real.sqrt |a|)⁻¹] v).2 =
          (((if 0 ≤ a then (1 : ℝ) else -1) * (Real.sqrt |a|)⁻¹ : ℝ) : ℂ) * v.2 := by
        by_cases h0 : 0 ≤ a <;> simp [matAppC, h0]
      rw [h2', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul,
        abs_of_nonneg (inv_nonneg.mpr hsq_pos.le)]
      exact mul_le_mul hsqi_le (le_max_right _ _) (norm_nonneg _) (by linarith)
  have hB_lo : ∀ y : ℝ × ℝ, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp (B_orth a) y) := fun y => by
    have hnorm_eq : norm2 (matApp (B_orth a) y) = Real.sqrt |a| * norm2 y := by
      unfold norm2 normSq2 matApp B_orth
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add]
      have hsgn2 : (if 0 ≤ a then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
      have hsq_eq : (Real.sqrt |a| * y.1) ^ 2 + ((if 0 ≤ a then (1 : ℝ) else -1) * Real.sqrt |a| * y.2) ^ 2 =
          (Real.sqrt |a|) ^ 2 * (y.1 ^ 2 + y.2 ^ 2) := by
        calc (Real.sqrt |a| * y.1) ^ 2 + ((if 0 ≤ a then (1 : ℝ) else -1) * Real.sqrt |a| * y.2) ^ 2
            = (Real.sqrt |a|) ^ 2 * y.1 ^ 2 + (if 0 ≤ a then (1 : ℝ) else -1) ^ 2 * (Real.sqrt |a|) ^ 2 * y.2 ^ 2 := by ring
          _ = (Real.sqrt |a|) ^ 2 * (y.1 ^ 2 + y.2 ^ 2) := by rw [hsgn2]; ring
      rw [hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsq_pos.le]
    rw [hnorm_eq]
    have hcoef : (2 * K_B)⁻¹ ≤ Real.sqrt |a| := by
      have h1' : K_B⁻¹ ≤ Real.sqrt |a| := by
        rw [inv_le_comm₀ (by linarith) hsq_pos]; exact hsqi_le
      have h2' : (2 * K_B)⁻¹ ≤ K_B⁻¹ := inv_anti₀ (by linarith) (by linarith)
      exact h2'.trans h1'
    exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
  exact ⟨h1, by rw [det_B_orth]; exact ha_le, hB_norm, hBi_norm, hB_lo⟩

/-! ### 2. Exact projective transformation law for `compComplex` and `shearStepComplex` -/

lemma hasDerivAt_projParam {b : ℝ} {w : ℂ} (hne : 1 - (b : ℂ) * w ≠ 0) :
    HasDerivAt (projParam b) (((1 - (b : ℂ) * w) ^ 2)⁻¹) w := by
  have h1 := (hasDerivAt_id' w).div
    ((hasDerivAt_const w (1 : ℂ)).fun_sub ((hasDerivAt_id' w).const_mul (b : ℂ))) hne
  have hval : (1 * (1 - (b : ℂ) * w) - w * (0 - (b : ℂ) * 1)) / (1 - (b : ℂ) * w) ^ 2 =
      ((1 - (b : ℂ) * w) ^ 2)⁻¹ := by
    field_simp [hne]; ring
  rw [hval] at h1
  exact h1

/-- Exact projective transformation of `deriv`, `qComplex`, `compComplex`, and `shearStepComplex`
under `projParam b ζ = ζ / (1 - b * ζ)`. -/
lemma shearStepComplex_projParam_eq (B : Matrix (Fin 2) (Fin 2) ℝ) (K_seq : ℤ → ℝ) (i : ℤ)
    {Γ_i Γ_next : ℂ → ℂ × ℂ} (hΓ_i : Differentiable ℂ Γ_i) (hΓ_next : Differentiable ℂ Γ_next)
    (b : ℝ) {w : ℂ} (hne : 1 - (b : ℂ) * w ≠ 0) :
    let Γi_p : ℂ → ℂ × ℂ := fun ζ => Γ_i (projParam b ζ)
    let Γn_p : ℂ → ℂ × ℂ := fun ζ => Γ_next (projParam b ζ)
    deriv Γi_p w = ((1 - (b : ℂ) * w) ^ 2)⁻¹ • deriv Γ_i (projParam b w) ∧
    qComplex B Γi_p w = ((1 - (b : ℂ) * w) ^ 4)⁻¹ * qComplex B Γ_i (projParam b w) ∧
    compComplex B Γi_p w = (1 - (b : ℂ) * w) ^ 2 • compComplex B Γ_i (projParam b w) ∧
    shearStepComplex B K_seq i Γi_p Γn_p w =
      (1 - (b : ℂ) * w) ^ 4 * shearStepComplex B K_seq i Γ_i Γ_next (projParam b w) := by
  intro Γi_p Γn_p
  set lam : ℂ := 1 - (b : ℂ) * w
  have hlam : lam ≠ 0 := hne
  have hder_p := hasDerivAt_projParam hne
  have hder_one : ∀ {G : ℂ → ℂ × ℂ}, Differentiable ℂ G →
      deriv (fun ζ => G (projParam b ζ)) w = (lam ^ 2)⁻¹ • deriv G (projParam b w) := by
    intro G hG
    have h1 := (hG (projParam b w)).hasDerivAt.scomp w hder_p
    exact h1.deriv
  have hcomp_one : ∀ {G : ℂ → ℂ × ℂ}, Differentiable ℂ G →
      qComplex B (fun ζ => G (projParam b ζ)) w = (lam ^ 4)⁻¹ * qComplex B G (projParam b w) ∧
      compComplex B (fun ζ => G (projParam b ζ)) w = lam ^ 2 • compComplex B G (projParam b w) := by
    intro G hG
    have hd := hder_one hG
    have hu : uComplex B (fun ζ => G (projParam b ζ)) w = (lam ^ 2)⁻¹ • uComplex B G (projParam b w) := by
      dsimp only [uComplex]
      rw [hd]
      ext <;> dsimp [matAppC] <;> ring
    have hq : qComplex B (fun ζ => G (projParam b ζ)) w = (lam ^ 4)⁻¹ * qComplex B G (projParam b w) := by
      dsimp only [qComplex]
      rw [hu]
      dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hlam]
    refine ⟨hq, ?_⟩
    change matAppC B⁻¹
      ((uComplex B (fun ζ => G (projParam b ζ)) w).2 / qComplex B (fun ζ => G (projParam b ζ)) w,
        -(uComplex B (fun ζ => G (projParam b ζ)) w).1 / qComplex B (fun ζ => G (projParam b ζ)) w) =
      lam ^ 2 • matAppC B⁻¹
        ((uComplex B G (projParam b w)).2 / qComplex B G (projParam b w),
          -(uComplex B G (projParam b w)).1 / qComplex B G (projParam b w))
    rw [hu, hq]
    ext <;> dsimp [matAppC] <;> field_simp [hlam]
  have hci := hcomp_one hΓ_i
  have hcn := hcomp_one hΓ_next
  refine ⟨hder_one hΓ_i, hci.1, hci.2, ?_⟩
  dsimp only [shearStepComplex, det2C, sineDerivAppC]
  rw [hci.2, hcn.2]
  dsimp only [Γi_p, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-! ### 3. Exact Taylor-4 equivariance under `(1 - b ζ)^4 * F (projParam b ζ)` -/

private lemma tay4C_add_on_ball {F₁ F₂ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h1 : DifferentiableOn ℂ F₁ (ball (0 : ℂ) r))
    (h2 : DifferentiableOn ℂ F₂ (ball (0 : ℂ) r)) (w : ℂ) :
    tay4C (fun ζ => F₁ ζ + F₂ ζ) w = tay4C F₁ w + tay4C F₂ w := by
  dsimp only [tay4C]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hder : iteratedDeriv k (fun ζ => F₁ ζ + F₂ ζ) 0 =
      iteratedDeriv k F₁ 0 + iteratedDeriv k F₂ 0 := by
    have ha1 := h1.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    have ha2 := h2.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    exact iteratedDeriv_fun_add (ha1.contDiffAt.of_le le_top) (ha2.contDiffAt.of_le le_top)
  rw [hder]; ring

private lemma tay4C_const_mul {F : ℂ → ℂ} (c w : ℂ) :
    tay4C (fun ζ => c * F ζ) w = c * tay4C F w := by
  dsimp only [tay4C]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : iteratedDeriv k (fun ζ => c * F ζ) 0 = c * iteratedDeriv k F 0 := by
    have h := iteratedDeriv_const_smul_field (n := k) (c := c) (f := F) (x := (0 : ℂ))
    simp only [Pi.smul_def, smul_eq_mul] at h
    exact h
  rw [h1]; ring

private lemma iteratedDeriv_pow_complex (n k : ℕ) :
    ∀ z : ℂ, iteratedDeriv k (fun ζ : ℂ => ζ ^ n) z = (n.descFactorial k : ℂ) * z ^ (n - k) := by
  induction k with
  | zero => intro z; simp
  | succ k ih =>
    intro z
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv k (fun ζ : ℂ => ζ ^ n) = fun ζ => (n.descFactorial k : ℂ) * ζ ^ (n - k) :=
      funext ih
    rw [hfn]
    have hd : HasDerivAt (fun ζ : ℂ => (n.descFactorial k : ℂ) * ζ ^ (n - k))
        ((n.descFactorial k : ℂ) * ((n - k : ℕ) * z ^ (n - k - 1))) z :=
      ((hasDerivAt_pow (n - k) z).const_mul _)
    rw [hd.deriv, Nat.descFactorial_succ, Nat.sub_sub]
    push_cast; ring

private lemma tay4C_pow_eq_self {n : ℕ} (hn : n < 5) (w : ℂ) :
    tay4C (fun ζ : ℂ => ζ ^ n) w = w ^ n := by
  dsimp only [tay4C]
  rw [Finset.sum_eq_single n]
  · rw [iteratedDeriv_pow_complex, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  · intro k _ hkn
    rw [iteratedDeriv_pow_complex]
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · rw [zero_pow (by omega), mul_zero, zero_div, zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul, zero_div, zero_mul]
  · intro hn_mem; exact False.elim (hn_mem (Finset.mem_range.mpr hn))

private lemma tay4C_monomial_proj {b : ℝ} {k : ℕ} (hk : k < 5) (w : ℂ) :
    tay4C (fun ζ : ℂ => ζ ^ k * (1 - (b : ℂ) * ζ) ^ (4 - k)) w =
      w ^ k * (1 - (b : ℂ) * w) ^ (4 - k) := by
  have hexp : ∀ ζ : ℂ, ζ ^ k * (1 - (b : ℂ) * ζ) ^ (4 - k) =
      ∑ j ∈ Finset.range (4 - k + 1),
        (((4 - k).choose j : ℂ) * (-(b : ℂ)) ^ j) * ζ ^ (k + j) := fun ζ => by
    rw [sub_eq_add_neg, add_comm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, show -((b : ℂ) * ζ) = (-(b : ℂ)) * ζ by ring, mul_pow, pow_add]
    ring
  have hfun : (fun ζ : ℂ => ζ ^ k * (1 - (b : ℂ) * ζ) ^ (4 - k)) =
      fun ζ => ∑ j ∈ Finset.range (4 - k + 1),
        (((4 - k).choose j : ℂ) * (-(b : ℂ)) ^ j) * ζ ^ (k + j) := funext hexp
  rw [hfun, hexp w]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℂ → ℂ),
      (∀ j ∈ s, Differentiable ℂ (f j)) →
      tay4C (fun ζ => ∑ j ∈ s, f j ζ) w = ∑ j ∈ s, tay4C (f j) w := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      dsimp only [tay4C]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [show (fun _ : ℂ => (0 : ℂ)) = 0 from rfl, iteratedDeriv_const_zero, zero_div, zero_mul]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hda : DifferentiableOn ℂ (f a) (ball (0 : ℂ) 1) := (hf a (Finset.mem_insert_self a s)).differentiableOn
      have hds : DifferentiableOn ℂ (fun ζ => ∑ j ∈ s, f j ζ) (ball (0 : ℂ) 1) :=
        (Differentiable.fun_sum fun j hj => hf j (Finset.mem_insert_of_mem hj)).differentiableOn
      rw [tay4C_add_on_ball zero_lt_one hda hds, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]
  rw [hsum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [tay4C_const_mul, tay4C_pow_eq_self (by have := Finset.mem_range.mp hj; omega)]
  · intro j _
    exact (differentiable_id.pow (k + j)).const_mul _

/-- Exact Taylor-4 remainder equivariance: if `F : ℂ → ℂ` is holomorphic on `ball 0 r_F`,
`0 < r_0`, `2 * r_0 ≤ r_F`, and `|b| * r_0 ≤ 1 / 4`, then for
`G ζ := (1 - (b : ℂ) * ζ) ^ 4 * F (projParam b ζ)` and all `ζ ∈ ball 0 r_0`,
`G ζ - tay4C G ζ = (1 - (b : ℂ) * ζ) ^ 4 * (F (projParam b ζ) - tay4C F (projParam b ζ))`. -/
theorem tay4C_projParam_mul_pow4 {F : ℂ → ℂ} {r_F r_0 b : ℝ}
    (hr0 : 0 < r_0) (hrF : 2 * r_0 ≤ r_F) (hbr : |b| * r_0 ≤ 1 / 4)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) r_F))
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r_0) :
    let G : ℂ → ℂ := fun z => (1 - (b : ℂ) * z) ^ 4 * F (projParam b z)
    G ζ - tay4C G ζ = (1 - (b : ℂ) * ζ) ^ 4 * (F (projParam b ζ) - tay4C F (projParam b ζ)) := by
  intro G
  let P : ℂ → ℂ := fun z => ∑ k ∈ Finset.range 5,
    (iteratedDeriv k F 0 / (Nat.factorial k : ℂ)) * (z ^ k * (1 - (b : ℂ) * z) ^ (4 - k))
  let R : ℂ → ℂ := fun z => (1 - (b : ℂ) * z) ^ 4 * (F (projParam b z) - tay4C F (projParam b z))
  have hP_eq : ∀ z : ℂ, 1 - (b : ℂ) * z ≠ 0 → P z = (1 - (b : ℂ) * z) ^ 4 * tay4C F (projParam b z) := by
    intro z hne
    dsimp only [P, tay4C, projParam]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk4 : k ≤ 4 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hpow : (1 - (b : ℂ) * z) ^ 4 = (1 - (b : ℂ) * z) ^ k * (1 - (b : ℂ) * z) ^ (4 - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk4]
    rw [div_pow, hpow]
    field_simp [hne]
  have hG_split : ∀ z ∈ ball (0 : ℂ) r_0, G z = P z + R z := fun z hz => by
    have hz_lt : ‖z‖ < r_0 := mem_ball_zero_iff.mp hz
    have hne : 1 - (b : ℂ) * z ≠ 0 :=
      (projParam_disk_bounds ((mul_le_mul_of_nonneg_left hz_lt.le (abs_nonneg b)).trans (by linarith))).2.1
    rw [hP_eq z hne]; dsimp only [G, R]; ring
  have hP_diff : DifferentiableOn ℂ P (ball (0 : ℂ) r_0) := by
    refine DifferentiableOn.fun_sum fun k _ => ?_
    exact (differentiableOn_id.pow k |>.mul
      (((differentiableOn_const 1).sub (differentiableOn_id.const_mul (b : ℂ))).pow (4 - k))).const_mul _
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) r_0) := by
    have hproj_maps : MapsTo (projParam b) (ball (0 : ℂ) r_0) (ball (0 : ℂ) r_F) := fun z hz => by
      have hz_lt : ‖z‖ < r_0 := mem_ball_zero_iff.mp hz
      have hp := projParam_disk_bounds ((mul_le_mul_of_nonneg_left hz_lt.le (abs_nonneg b)).trans (by linarith))
      rw [mem_ball_zero_iff]; linarith [hp.2.2.1]
    exact (((differentiableOn_const 1).sub (differentiableOn_id.const_mul (b : ℂ))).pow 4).mul
      (hF.comp (differentiableOn_projParam (by linarith)) hproj_maps)
  have hR_diff : DifferentiableOn ℂ R (ball (0 : ℂ) r_0) :=
    (hG_diff.sub hP_diff).congr fun z hz => by dsimp only [Pi.sub_apply]; rw [hG_split z hz]; ring
  have htay_P : tay4C P ζ = P ζ := by
    dsimp only [P]
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℂ → ℂ),
        (∀ j ∈ s, Differentiable ℂ (f j)) →
        tay4C (fun z => ∑ j ∈ s, f j z) ζ = ∑ j ∈ s, tay4C (f j) ζ := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]; dsimp only [tay4C]
        refine Finset.sum_eq_zero fun m _ => by
          rw [show (fun _ : ℂ => (0 : ℂ)) = 0 from rfl, iteratedDeriv_const_zero, zero_div, zero_mul]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [tay4C_add_on_ball zero_lt_one (hf a (Finset.mem_insert_self a s)).differentiableOn
          (Differentiable.fun_sum fun j hj => hf j (Finset.mem_insert_of_mem hj)).differentiableOn,
          ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]
    rw [hsum]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [tay4C_const_mul, tay4C_monomial_proj (Finset.mem_range.mp hk)]
    · intro k _
      exact ((differentiable_id.pow k).mul
        (((differentiable_const 1).sub (differentiable_id.const_mul (b : ℂ))).pow (4 - k))).const_mul _
  -- Show `iteratedDeriv k R 0 = 0` for `k < 5` via Cauchy coefficient bound on `ball 0 ε` as `ε → 0`
  have hR_van : ∀ k < 5, iteratedDeriv k R 0 = 0 := by
    intro k hk
    -- Bound `F` on `closedBall 0 (r_F / 2)` by compactness
    have hrF_pos : 0 < r_F := by linarith
    have hF_cont : ContinuousOn (fun w => ‖F w‖) (closedBall (0 : ℂ) (r_F / 2)) :=
      (hF.continuousOn.mono (closedBall_subset_ball (half_lt_self hrF_pos))).norm
    obtain ⟨w_max, _, hw_max⟩ := (isCompact_closedBall (0 : ℂ) (r_F / 2)).exists_isMaxOn
      ⟨0, mem_closedBall_self (by positivity)⟩ hF_cont
    let M_F : ℝ := max 0 ‖F w_max‖
    have hMF_nn : 0 ≤ M_F := le_max_left _ _
    have hF_bd : ∀ w ∈ ball (0 : ℂ) (r_F / 2), ‖F w‖ ≤ M_F := fun w hw =>
      (hw_max (ball_subset_closedBall hw)).trans (le_max_right _ _)
    let C_R : ℝ := 3 * (5000 * M_F * (4 / r_F) ^ 5)
    have hCR_nn : 0 ≤ C_R := by positivity
    let r₁ : ℝ := min r_0 (r_F / 16)
    have hr₁_pos : 0 < r₁ := lt_min hr0 (by linarith)
    have hR_O5 : ∀ z ∈ ball (0 : ℂ) r₁, ‖R z‖ ≤ C_R * ‖z‖ ^ 5 := fun z hz => by
      have hz_lt : ‖z‖ < r₁ := mem_ball_zero_iff.mp hz
      have hz_r0 : ‖z‖ < r_0 := lt_of_lt_of_le hz_lt (min_le_left _ _)
      have hz_rF : ‖z‖ < r_F / 16 := lt_of_lt_of_le hz_lt (min_le_right _ _)
      have hp := projParam_disk_bounds ((mul_le_mul_of_nonneg_left hz_r0.le (abs_nonneg b)).trans (by linarith))
      have hpw_ball : projParam b z ∈ ball (0 : ℂ) ((r_F / 2) / 2) := by
        rw [mem_ball_zero_iff]; linarith [hp.2.2.1]
      have hrem := norm_sub_tay4C_le (half_pos hrF_pos) hMF_nn
        (hF.mono (ball_subset_ball (half_lt_self hrF_pos).le)) hF_bd hpw_ball
      have h1mb : ‖(1 - (b : ℂ) * z) ^ 4‖ ≤ 3 := by
        rw [norm_pow]
        have h1 : ‖1 - (b : ℂ) * z‖ ≤ 5 / 4 := by
          have : ‖(b : ℂ) * z‖ ≤ 1 / 4 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left hz_r0.le (abs_nonneg b)).trans hbr
          calc ‖1 - (b : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(b : ℂ) * z‖ := norm_sub_le _ _
            _ ≤ 1 + 1 / 4 := by rw [norm_one]; linarith
            _ = 5 / 4 := by norm_num
        calc ‖1 - (b : ℂ) * z‖ ^ 4 ≤ (5 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h1 4
          _ ≤ 3 := by norm_num
      have hquot : (‖projParam b z‖ / (r_F / 2)) ^ 5 ≤ (4 / r_F) ^ 5 * ‖z‖ ^ 5 := by
        have h1 : ‖projParam b z‖ / (r_F / 2) ≤ (4 / r_F) * ‖z‖ := by
          have : ‖projParam b z‖ ≤ 2 * ‖z‖ := hp.2.2.1
          calc ‖projParam b z‖ / (r_F / 2) ≤ (2 * ‖z‖) / (r_F / 2) := div_le_div_of_nonneg_right this (by positivity)
            _ = (4 / r_F) * ‖z‖ := by field_simp [hrF_pos.ne']; ring
        exact (pow_le_pow_left₀ (by positivity) h1 5).trans_eq (mul_pow _ _ 5)
      dsimp only [R]
      rw [norm_mul]
      calc ‖(1 - (b : ℂ) * z) ^ 4‖ * ‖F (projParam b z) - tay4C F (projParam b z)‖
          ≤ 3 * (5000 * M_F * ((4 / r_F) ^ 5 * ‖z‖ ^ 5)) :=
            mul_le_mul h1mb (hrem.trans (mul_le_mul_of_nonneg_left hquot (by positivity)))
              (norm_nonneg _) (by norm_num)
        _ = C_R * ‖z‖ ^ 5 := by dsimp [C_R]; ring
    -- Apply Cauchy bound on `ball 0 ε` for arbitrarily small `ε > 0`
    have hnorm0 : ‖iteratedDeriv k R 0‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (norm_nonneg _)
      rw [zero_add]
      let K_c : ℝ := (Nat.factorial k : ℝ) * (2 ^ k * C_R) + 1
      have hKc_pos : 0 < K_c := by positivity
      let ε : ℝ := min (r₁ / 2) (min 1 (δ / K_c))
      have hε_pos : 0 < ε := lt_min (half_pos hr₁_pos) (lt_min zero_lt_one (div_pos hδ hKc_pos))
      have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hε_lt_r1 : ε < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
      have hε_le_r0 : ε ≤ r_0 := hε_lt_r1.le.trans (min_le_left _ _)
      have hcau := (cauchy_coeff_bound_and_series (half_pos hε_pos) (half_lt_self hε_pos)
        (hR_diff.mono (ball_subset_ball hε_le_r0))
        (fun z hz => (hR_O5 z (ball_subset_ball hε_lt_r1.le hz)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le 5) hCR_nn))).1 k
      rw [norm_smul, norm_inv, Complex.norm_natCast] at hcau
      have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h1 : ‖iteratedDeriv k R 0‖ ≤ (Nat.factorial k : ℝ) * (C_R * ε ^ 5 / (ε / 2) ^ k) := by
        have h := mul_le_mul_of_nonneg_left hcau hfac_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul] at h
      have hpow_alg : C_R * ε ^ 5 / (ε / 2) ^ k = (2 ^ k * C_R) * ε ^ (5 - k) := by
        rw [div_pow, show ε ^ 5 = ε ^ k * ε ^ (5 - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
        field_simp [hε_pos.ne']
      have hε_pow : ε ^ (5 - k) ≤ ε := by
        have hge1 : 1 ≤ 5 - k := by omega
        calc ε ^ (5 - k) ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le hε_le1 hge1
          _ = ε := pow_one ε
      calc ‖iteratedDeriv k R 0‖ ≤ (Nat.factorial k : ℝ) * ((2 ^ k * C_R) * ε ^ (5 - k)) := by rwa [hpow_alg] at h1
        _ ≤ K_c * ε := by
            have hle1 : (Nat.factorial k : ℝ) * (2 ^ k * C_R) ≤ K_c := by dsimp [K_c]; linarith
            calc (Nat.factorial k : ℝ) * ((2 ^ k * C_R) * ε ^ (5 - k))
                = ((Nat.factorial k : ℝ) * (2 ^ k * C_R)) * ε ^ (5 - k) := by ring
              _ ≤ K_c * ε := mul_le_mul hle1 hε_pow (by positivity) hKc_pos.le
        _ ≤ K_c * (δ / K_c) := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hKc_pos.le
        _ = δ := mul_div_cancel₀ δ hKc_pos.ne'
    exact norm_eq_zero.mp hnorm0
  have htay_R : tay4C R ζ = 0 := by
    dsimp only [tay4C]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hR_van k (Finset.mem_range.mp hk), zero_div, zero_mul]
  have htay_G : tay4C G ζ = tay4C (fun z => P z + R z) ζ := by
    dsimp only [tay4C]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hev : G =ᶠ[𝓝 (0 : ℂ)] fun z => P z + R z := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr0)] with z hz
      exact hG_split z hz
    rw [hev.iteratedDeriv_eq]
  rw [htay_G, tay4C_add_on_ball hr0 hP_diff hR_diff ζ, htay_P, htay_R, add_zero, hG_split ζ hζ]
  ring

/-! ### 4. Projective complex shear series & real-axis agreement -/

/-- Projectively reparametrized complex shear series on a complex disk around `0`:
`G^{proj}(ζ) = (1 - b ζ)^4 * ∑' i, (U_i(projParam b ζ) - tay4C U_i (projParam b ζ))`. -/
def projShearSeriesC (B : Matrix (Fin 2) (Fin 2) ℝ) (D : RegularOrbitData) (b : ℝ) (ζ : ℂ) : ℂ :=
  (1 - (b : ℂ) * ζ) ^ 4 *
    ∑' i : ℕ,
      (shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)) (projParam b ζ) -
        tay4C (shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))) (projParam b ζ))

/-- Exact real-axis agreement of `projShearSeriesC` with `(1 - b s)^4 * curveShearSeries`. -/
lemma projShearSeriesC_real {A a : ℝ} {d : SineSchedule}
    (hA : 0 < A) (ha : a ≠ 0)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : (B_orth a).det * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y (B_orth a).det)
    (b s : ℝ) :
    let D := mkRegularOrbitData hA (by rw [det_B_orth]; exact ha) hz hreg hbr
    projShearSeriesC (B_orth a) D b (s : ℂ) =
      (((1 - b * s) ^ 4 * curveShearSeries (B_orth a) C (projParamR b s) : ℝ) : ℂ) := by
  intro D
  have hreal := (shearStepComplex_real_and_tay4 hA (by rw [det_B_orth]; exact ha) hz hreg hbr C).2
  dsimp only [projShearSeriesC, curveShearSeries]
  rw [projParam_ofReal]
  have hterm : ∀ i : ℕ,
      shearStepComplex (B_orth a) D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)) ((projParamR b s : ℝ) : ℂ) -
        tay4C (shearStepComplex (B_orth a) D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)))
          ((projParamR b s : ℝ) : ℂ) =
      ((curveShearStep (B_orth a) C i (projParamR b s) -
          tay4 (curveShearStep (B_orth a) C i) (projParamR b s) : ℝ) : ℂ) := fun i => by
    rw [(hreal i (projParamR b s)).1, (hreal i (projParamR b s)).2]; push_cast; rfl
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum]
  push_cast; ring

end SmallParameterStandardMap.Rigidity.R11
