module

public import SmallParameterStandardMap.Rigidity.R11.Step2b2b_CompensatedPoly4
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1a3): Degree-`≤ 4` Polynomial Compactness & Projective Linear Test

Exports:
- `poly4_coeff_bound_of_ae_bound` and `poly4_subseq_of_ae_bound`: a.e. bound on `Ioo (-r) r` for
  degree-`≤ 4` polynomials bounds all 5 coefficients and yields a convergent subsequence.
- `scheduleVecPast_smul` and `scheduleSignedSecant_smul_e`: homogeneity of `scheduleVecPast`
  (linear) and `scheduleSignedSecant` (quadratic) in `e₀`.
- `frameCompDotExpr` and `tendsto_frameComp_diff_quot`: exact directional derivative of
  `y ↦ frameComp (B_orth a) y`.
- `projParamR_bij_and_volume_pos`: `φ(s) = s / (1 - b * s)` is a real-analytic diffeomorphism
  `Ioo (-r) r → Ioo (φ (-r)) (φ r)` preserving positive Lebesgue measure when `|b| * r < 1 / 2`.
- `contradict_fixed_scale_linear_test_2c`: converts a projective-parameter analytic linear
  relation `W_s(V_proj s) = det2 E_p (D_dot + h_lim • Y_p + c_p • V_proj')` to canonical
  parameter `t = φ(s)` and applies `R09`'s fixed-scale linear analytic test to force
  `∀ s ∈ Ioo (-r) r, V_proj s = (0, 0)`.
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

private lemma normSq2_pos_of_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < normSq2 v := by
  unfold normSq2
  by_contra hle; push Not at hle
  have h1 : v.1 ^ 2 = 0 := by linarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 ^ 2 = 0 := by linarith [sq_nonneg v.1, sq_nonneg v.2]
  exact hv (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))

/-! ### 1. Degree-`≤ 4` polynomial coefficient bounds & compactness -/

/-- If a polynomial `P` of degree `≤ 4` satisfies `|P.eval s| ≤ M` for a.e. `s ∈ Ioo (-r) r`
(`r > 0`), then `|P.eval s| ≤ M` everywhere on `Ioo (-r) r` and each coefficient `P.coeff k`
(`k < 5`) is bounded by `(10 / min 1 ((r / 3) ^ 4)) * M`. -/
lemma poly4_coeff_bound_of_ae_bound {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    {P : Polynomial ℝ} (hdeg : P.natDegree ≤ 4)
    (hae : ∀ᵐ s ∂(volume.restrict (Ioo (-r) r)), |P.eval s| ≤ M) :
    (∀ s ∈ Ioo (-r) r, |P.eval s| ≤ M) ∧
    (∀ k : Fin 5, |P.coeff k.val| ≤ (10 / min 1 ((r / 3) ^ 4)) * M) := by
  have hall : ∀ s ∈ Ioo (-r) r, |P.eval s| ≤ M := by
    intro s₀ hs₀
    by_contra hgt
    push Not at hgt
    have hcont : Continuous (fun s : ℝ => |P.eval s|) := P.continuous.abs
    have hopen : IsOpen ({s : ℝ | s ∈ Ioo (-r) r ∧ M < |P.eval s|}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const hcont)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen s₀ ⟨hs₀, hgt⟩
    have hsub : Ioo (s₀ - δ) (s₀ + δ) ⊆ {s : ℝ | s ∈ Ioo (-r) r ∧ M < |P.eval s|} := by
      intro s hs
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hpos : 0 < volume (Ioo (s₀ - δ) (s₀ + δ)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hzero : volume ({s : ℝ | s ∈ Ioo (-r) r ∧ M < |P.eval s|}) = 0 := by
      have hae' : ∀ᵐ s ∂volume, s ∈ Ioo (-r) r → |P.eval s| ≤ M :=
        (ae_restrict_iff' measurableSet_Ioo).mp hae
      have hsub_null : {s : ℝ | s ∈ Ioo (-r) r ∧ M < |P.eval s|} ⊆
          {s : ℝ | ¬ (s ∈ Ioo (-r) r → |P.eval s| ≤ M)} := by
        intro s ⟨h1, h2⟩ h3; linarith [h3 h1]
      exact measure_mono_null hsub_null (ae_iff.mp hae')
    exact (ne_of_gt (lt_of_lt_of_le hpos (measure_mono hsub))) hzero
  refine ⟨hall, fun k => ?_⟩
  let h : ℝ := r / 3
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have heval : ∀ s : ℝ, P.eval s = P.coeff 0 + P.coeff 1 * s + P.coeff 2 * s ^ 2 +
      P.coeff 3 * s ^ 3 + P.coeff 4 * s ^ 4 := fun s => by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp [Finset.sum_range_succ]
  have hp0 : |P.eval 0| ≤ M := hall 0 ⟨by linarith, by linarith⟩
  have hp1 : |P.eval h| ≤ M := hall h ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
  have hpm1 : |P.eval (-h)| ≤ M := hall (-h) ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
  have hp2 : |P.eval (2 * h)| ≤ M := hall (2 * h) ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
  have hpm2 : |P.eval (-(2 * h))| ≤ M := hall (-(2 * h)) ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
  let E1 : ℝ := (P.eval h + P.eval (-h)) / 2 - P.eval 0
  let E2 : ℝ := (P.eval (2 * h) + P.eval (-(2 * h))) / 2 - P.eval 0
  let O1 : ℝ := (P.eval h - P.eval (-h)) / 2
  let O2 : ℝ := (P.eval (2 * h) - P.eval (-(2 * h))) / 2
  have hE1_bd : |E1| ≤ 2 * M := by
    dsimp only [E1]
    calc |(P.eval h + P.eval (-h)) / 2 - P.eval 0|
        ≤ |(P.eval h + P.eval (-h)) / 2| + |P.eval 0| := abs_sub _ _
      _ ≤ (|P.eval h| + |P.eval (-h)|) / 2 + |P.eval 0| := by
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
          gcongr; exact abs_add_le _ _
      _ ≤ 2 * M := by linarith
  have hE2_bd : |E2| ≤ 2 * M := by
    dsimp only [E2]
    calc |(P.eval (2 * h) + P.eval (-(2 * h))) / 2 - P.eval 0|
        ≤ |(P.eval (2 * h) + P.eval (-(2 * h))) / 2| + |P.eval 0| := abs_sub _ _
      _ ≤ (|P.eval (2 * h)| + |P.eval (-(2 * h))|) / 2 + |P.eval 0| := by
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
          gcongr; exact abs_add_le _ _
      _ ≤ 2 * M := by linarith
  have hO1_bd : |O1| ≤ M := by
    dsimp only [O1]; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_sub (P.eval h) (P.eval (-h))]
  have hO2_bd : |O2| ≤ M := by
    dsimp only [O2]; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_sub (P.eval (2 * h)) (P.eval (-(2 * h)))]
  have hm_pos : 0 < min 1 (h ^ 4) := lt_min zero_lt_one (by positivity)
  have hm_le1 : min 1 (h ^ 4) ≤ 1 := min_le_left _ _
  have hm_le4 : min 1 (h ^ 4) ≤ h ^ 4 := min_le_right _ _
  have hinv_le : ∀ n : ℕ, n ≤ 4 → (h ^ n)⁻¹ ≤ (min 1 (h ^ 4))⁻¹ := fun n hn => by
    refine inv_anti₀ hm_pos ?_
    by_cases h1 : 1 ≤ h
    · exact hm_le1.trans (one_le_pow₀ h1)
    · push Not at h1
      exact hm_le4.trans (pow_le_pow_of_le_one hh_pos.le h1.le hn)
  have h0_eq : P.coeff 0 = P.eval 0 := by rw [heval 0]; ring
  have h1_eq : P.coeff 1 = (8 * O1 - O2) / (6 * h) := by
    dsimp only [O1, O2]; rw [heval h, heval (-h), heval (2 * h), heval (-(2 * h))]
    field_simp [hh_pos.ne']; ring
  have h2_eq : P.coeff 2 = (16 * E1 - E2) / (12 * h ^ 2) := by
    dsimp only [E1, E2]; rw [heval 0, heval h, heval (-h), heval (2 * h), heval (-(2 * h))]
    field_simp [hh_pos.ne']; ring
  have h3_eq : P.coeff 3 = (O2 - 2 * O1) / (6 * h ^ 3) := by
    dsimp only [O1, O2]; rw [heval h, heval (-h), heval (2 * h), heval (-(2 * h))]
    field_simp [hh_pos.ne']; ring
  have h4_eq : P.coeff 4 = (E2 - 4 * E1) / (12 * h ^ 4) := by
    dsimp only [E1, E2]; rw [heval 0, heval h, heval (-h), heval (2 * h), heval (-(2 * h))]
    field_simp [hh_pos.ne']; ring
  fin_cases k
  · rw [h0_eq]
    have h1 : 1 ≤ 10 / min 1 (h ^ 4) := (one_le_div hm_pos).mpr (by linarith)
    exact hp0.trans (le_mul_of_one_le_left hM h1)
  · rw [h1_eq, abs_div, abs_of_pos (by positivity : 0 < 6 * h)]
    have hnum : |8 * O1 - O2| ≤ 9 * M :=
      (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
    have hinv : (h ^ 1)⁻¹ ≤ (min 1 (h ^ 4))⁻¹ := hinv_le 1 (by decide)
    rw [pow_one] at hinv
    calc |8 * O1 - O2| / (6 * h) ≤ (9 * M) / (6 * h) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (3 / 2) * h⁻¹ * M := by ring
      _ ≤ 10 * (min 1 (h ^ 4))⁻¹ * M := by
          have : (3 / 2 : ℝ) * h⁻¹ ≤ 10 * (min 1 (h ^ 4))⁻¹ := by
            have : (0 : ℝ) < (min 1 (h ^ 4))⁻¹ := inv_pos.mpr hm_pos
            nlinarith
          exact mul_le_mul_of_nonneg_right this hM
      _ = (10 / min 1 (h ^ 4)) * M := by ring
  · rw [h2_eq, abs_div, abs_of_pos (by positivity : 0 < 12 * h ^ 2)]
    have hnum : |16 * E1 - E2| ≤ 34 * M :=
      (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith)
    have hinv : (h ^ 2)⁻¹ ≤ (min 1 (h ^ 4))⁻¹ := hinv_le 2 (by decide)
    calc |16 * E1 - E2| / (12 * h ^ 2) ≤ (34 * M) / (12 * h ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (17 / 6) * (h ^ 2)⁻¹ * M := by ring
      _ ≤ 10 * (min 1 (h ^ 4))⁻¹ * M := by
          have : (17 / 6 : ℝ) * (h ^ 2)⁻¹ ≤ 10 * (min 1 (h ^ 4))⁻¹ := by
            have : (0 : ℝ) < (min 1 (h ^ 4))⁻¹ := inv_pos.mpr hm_pos
            nlinarith
          exact mul_le_mul_of_nonneg_right this hM
      _ = (10 / min 1 (h ^ 4)) * M := by ring
  · rw [h3_eq, abs_div, abs_of_pos (by positivity : 0 < 6 * h ^ 3)]
    have hnum : |O2 - 2 * O1| ≤ 3 * M :=
      (abs_sub _ _).trans (by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith)
    have hinv : (h ^ 3)⁻¹ ≤ (min 1 (h ^ 4))⁻¹ := hinv_le 3 (by decide)
    calc |O2 - 2 * O1| / (6 * h ^ 3) ≤ (3 * M) / (6 * h ^ 3) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (1 / 2) * (h ^ 3)⁻¹ * M := by ring
      _ ≤ 10 * (min 1 (h ^ 4))⁻¹ * M := by
          have : (1 / 2 : ℝ) * (h ^ 3)⁻¹ ≤ 10 * (min 1 (h ^ 4))⁻¹ := by
            have : (0 : ℝ) < (min 1 (h ^ 4))⁻¹ := inv_pos.mpr hm_pos
            nlinarith
          exact mul_le_mul_of_nonneg_right this hM
      _ = (10 / min 1 (h ^ 4)) * M := by ring
  · rw [h4_eq, abs_div, abs_of_pos (by positivity : 0 < 12 * h ^ 4)]
    have hnum : |E2 - 4 * E1| ≤ 10 * M :=
      (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)
    have hinv : (h ^ 4)⁻¹ ≤ (min 1 (h ^ 4))⁻¹ := hinv_le 4 le_rfl
    calc |E2 - 4 * E1| / (12 * h ^ 4) ≤ (10 * M) / (12 * h ^ 4) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (5 / 6) * (h ^ 4)⁻¹ * M := by ring
      _ ≤ 10 * (min 1 (h ^ 4))⁻¹ * M := by
          have : (5 / 6 : ℝ) * (h ^ 4)⁻¹ ≤ 10 * (min 1 (h ^ 4))⁻¹ := by
            have : (0 : ℝ) < (min 1 (h ^ 4))⁻¹ := inv_pos.mpr hm_pos
            nlinarith
          exact mul_le_mul_of_nonneg_right this hM
      _ = (10 / min 1 (h ^ 4)) * M := by ring

/-- Subsequence compactness for degree-`≤ 4` polynomials bounded a.e. on `Ioo (-r) r`. -/
theorem poly4_subseq_of_ae_bound {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (P : ℕ → Polynomial ℝ)
    (hdeg : ∀ n, (P n).natDegree ≤ 4)
    (hae : ∀ n, ∀ᵐ s ∂(volume.restrict (Ioo (-r) r)), |(P n).eval s| ≤ M) :
    ∃ (φ : ℕ → ℕ) (P_lim : Polynomial ℝ),
      StrictMono φ ∧ P_lim.natDegree ≤ 4 ∧
      (∀ s : ℝ, Tendsto (fun n => (P (φ n)).eval s) atTop (𝓝 (P_lim.eval s))) := by
  let B : ℝ := (10 / min 1 ((r / 3) ^ 4)) * M
  let coeffVec : ℕ → Fin 5 → ℝ := fun n k => (P n).coeff k.val
  let K : Set (Fin 5 → ℝ) := Set.pi Set.univ fun _ => closedBall (0 : ℝ) B
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall 0 B
  have hmem : ∀ n, coeffVec n ∈ K := fun n k _ => by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact (poly4_coeff_bound_of_ae_bound hr hM (hdeg n) (hae n)).2 k
  obtain ⟨c_lim, _, φ, hφ_mono, hc_tend⟩ := hK_comp.tendsto_subseq hmem
  let P_lim : Polynomial ℝ :=
    ∑ k ∈ Finset.univ, Polynomial.monomial (k : Fin 5).val (c_lim k)
  have hdeg_lim : P_lim.natDegree ≤ 4 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp only [P_lim]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right]
    intro heq; omega
  refine ⟨φ, P_lim, hφ_mono, hdeg_lim, fun s => ?_⟩
  have hcoord : ∀ k : Fin 5, Tendsto (fun n => (P (φ n)).coeff k.val) atTop (𝓝 (c_lim k)) := fun k =>
    (continuous_apply k).continuousAt.tendsto.comp hc_tend
  have hsum_lim : Tendsto (fun n => ∑ k : Fin 5, (P (φ n)).coeff k.val * s ^ k.val) atTop
      (𝓝 (∑ k : Fin 5, c_lim k * s ^ k.val)) :=
    tendsto_finsetSum Finset.univ fun k _ => (hcoord k).mul_const (s ^ k.val)
  have hPlim_eval : P_lim.eval s = ∑ k : Fin 5, c_lim k * s ^ k.val := by
    dsimp only [P_lim]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => Polynomial.eval_monomial
  rw [hPlim_eval]
  refine hsum_lim.congr fun n => ?_
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg (φ n))), ← Fin.sum_univ_eq_sum_range]

/-! ### 2. Homogeneity of `scheduleSignedSecant` and derivative of `frameComp (B_orth a)` -/

lemma scheduleVecPast_smul (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ v₀ : ℝ × ℝ) (c : ℝ) :
    ∀ l : ℕ, scheduleVecPast A d i₀ z₀ (c • v₀) l = c • scheduleVecPast A d i₀ z₀ v₀ l
  | 0 => rfl
  | l + 1 => by
    dsimp only [scheduleVecPast]
    rw [scheduleVecPast_smul A d i₀ z₀ v₀ c l]
    ext <;> dsimp [matApp] <;> ring

lemma scheduleSignedSecant_smul_e (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ e₀ V : ℝ × ℝ) (c : ℝ) :
    scheduleSignedSecant A d i₀ z₀ (c • e₀) V 0 = c ^ 2 * scheduleSignedSecant A d i₀ z₀ e₀ V 0 := by
  unfold scheduleSignedSecant
  rw [← tsum_mul_left]
  congr 1; funext k
  unfold scheduleSecantTerm scheduleLiftDeriv2 det2
  rw [scheduleVecPast_smul A d i₀ z₀ e₀ c k, scheduleVecPast_smul A d i₀ z₀ e₀ c (k + 1)]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_zero]
  ring

/-- Directional derivative of `y ↦ frameComp (B_orth a) y = (a * normSq2 y)⁻¹ • (y.2, -y.1)`
at `y ≠ 0` in direction `v`. -/
def frameCompDotExpr (a : ℝ) (y v : ℝ × ℝ) : ℝ × ℝ :=
  (a * normSq2 y)⁻¹ • (v.2, -v.1) -
    (2 * (y.1 * v.1 + y.2 * v.2) / (a * (normSq2 y) ^ 2)) • (y.2, -y.1)

/-- If `(y_n - y) / ρ_n → v` with `ρ_n → 0` and `y ≠ 0`, `a ≠ 0`, then
`(frameComp (B_orth a) y_n - frameComp (B_orth a) y) / ρ_n → frameCompDotExpr a y v`. -/
lemma tendsto_frameComp_diff_quot {a : ℝ} (ha : a ≠ 0) {y v : ℝ × ℝ} (hy : y ≠ 0)
    {y_seq : ℕ → ℝ × ℝ} {ρ_seq : ℕ → ℝ}
    (hρ_ne : ∀ n, ρ_seq n ≠ 0) (hρ_lim : Tendsto ρ_seq atTop (𝓝 0))
    (hy_quot : Tendsto (fun n => (ρ_seq n)⁻¹ • (y_seq n - y)) atTop (𝓝 v)) :
    Tendsto (fun n => (ρ_seq n)⁻¹ • (frameComp (B_orth a) (y_seq n) - frameComp (B_orth a) y))
      atTop (𝓝 (frameCompDotExpr a y v)) := by
  have hy_lim : Tendsto y_seq atTop (𝓝 y) := by
    have h1 : Tendsto (fun n => ρ_seq n • ((ρ_seq n)⁻¹ • (y_seq n - y))) atTop (𝓝 ((0 : ℝ) • v)) :=
      hρ_lim.smul hy_quot
    rw [zero_smul] at h1
    have h2 : Tendsto (fun n => y_seq n - y) atTop (𝓝 0) :=
      h1.congr fun n => by rw [smul_smul, mul_inv_cancel₀ (hρ_ne n), one_smul]
    simpa [sub_add_cancel] using h2.add_const y
  have hnsq_pos : 0 < normSq2 y := by
    unfold normSq2
    by_contra hle; push Not at hle
    have h1 : y.1 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    have h2 : y.2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    exact hy (Prod.ext h1 h2)
  have hnsq_lim : Tendsto (fun n => normSq2 (y_seq n)) atTop (𝓝 (normSq2 y)) := by
    have hcont : Continuous normSq2 := (continuous_fst.pow 2).add (continuous_snd.pow 2)
    exact (hcont.tendsto y).comp hy_lim
  have hnsq_ev : ∀ᶠ n in atTop, normSq2 (y_seq n) ≠ 0 :=
    (hnsq_lim.eventually (lt_mem_nhds hnsq_pos)).mono fun _ h => h.ne'
  have hy1_q : Tendsto (fun n => (ρ_seq n)⁻¹ * ((y_seq n).1 - y.1)) atTop (𝓝 v.1) :=
    continuous_fst.continuousAt.tendsto.comp hy_quot
  have hy2_q : Tendsto (fun n => (ρ_seq n)⁻¹ * ((y_seq n).2 - y.2)) atTop (𝓝 v.2) :=
    continuous_snd.continuousAt.tendsto.comp hy_quot
  have hy1_lim : Tendsto (fun n => (y_seq n).1) atTop (𝓝 y.1) := continuous_fst.continuousAt.tendsto.comp hy_lim
  have hy2_lim : Tendsto (fun n => (y_seq n).2) atTop (𝓝 y.2) := continuous_snd.continuousAt.tendsto.comp hy_lim
  have hnsq_q : Tendsto (fun n => (ρ_seq n)⁻¹ * (normSq2 (y_seq n) - normSq2 y)) atTop
      (𝓝 (2 * (y.1 * v.1 + y.2 * v.2))) := by
    have h := ((hy1_lim.add_const y.1).mul hy1_q).add ((hy2_lim.add_const y.2).mul hy2_q)
    have hlim_eq : (y.1 + y.1) * v.1 + (y.2 + y.2) * v.2 = 2 * (y.1 * v.1 + y.2 * v.2) := by ring
    rw [hlim_eq] at h
    exact h.congr fun n => by unfold normSq2; ring
  have hrot_q : Tendsto (fun n => (ρ_seq n)⁻¹ • (((y_seq n).2 - y.2, -((y_seq n).1 - y.1)))) atTop (𝓝 (v.2, -v.1)) := by
    refine (hy2_q.prodMk_nhds hy1_q.neg).congr fun n => ?_
    refine Prod.ext rfl ?_
    change -((ρ_seq n)⁻¹ * ((y_seq n).1 - y.1)) = (ρ_seq n)⁻¹ * -((y_seq n).1 - y.1)
    ring
  have hterm1 : Tendsto (fun n => (a * normSq2 (y_seq n))⁻¹ • ((ρ_seq n)⁻¹ • ((y_seq n).2 - y.2, -((y_seq n).1 - y.1))))
      atTop (𝓝 ((a * normSq2 y)⁻¹ • (v.2, -v.1))) :=
    ((hnsq_lim.const_mul a).inv₀ (mul_ne_zero ha hnsq_pos.ne')).smul hrot_q
  have hden_lim : Tendsto (fun n => a * normSq2 (y_seq n) * normSq2 y) atTop (𝓝 (a * (normSq2 y) ^ 2)) := by
    have h := ((hnsq_lim.const_mul a).mul_const (normSq2 y))
    simpa [sq, mul_assoc] using h
  have hcoef2 : Tendsto (fun n => ((ρ_seq n)⁻¹ * (normSq2 (y_seq n) - normSq2 y)) /
      (a * normSq2 (y_seq n) * normSq2 y)) atTop
      (𝓝 (2 * (y.1 * v.1 + y.2 * v.2) / (a * (normSq2 y) ^ 2))) :=
    hnsq_q.div hden_lim (mul_ne_zero ha (pow_ne_zero 2 hnsq_pos.ne'))
  have hterm2 : Tendsto (fun n => (((ρ_seq n)⁻¹ * (normSq2 (y_seq n) - normSq2 y)) /
      (a * normSq2 (y_seq n) * normSq2 y)) • (y.2, -y.1)) atTop
      (𝓝 ((2 * (y.1 * v.1 + y.2 * v.2) / (a * (normSq2 y) ^ 2)) • (y.2, -y.1))) :=
    hcoef2.smul tendsto_const_nhds
  refine (hterm1.sub hterm2).congr' ?_
  filter_upwards [hnsq_ev] with n hne
  rw [frameComp_B_orth ha, frameComp_B_orth ha]
  ext <;> dsimp [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
    field_simp [ha, hne, hnsq_pos.ne', hρ_ne n] <;> ring

/-! ### 3. Projective reparametrization diffeomorphism & fixed-scale linear analytic test -/

/-- Projective reparametrization `φ(s) = s / (1 - b * s)` is a real-analytic diffeomorphism
from `Ioo (-r) r` onto `Ioo (φ (-r)) (φ r)` preserving positive Lebesgue measure when
`|b| * r < 1 / 2`. -/
lemma projParamR_bij_and_volume_pos {r b : ℝ} (hr : 0 < r) (hbr : |b| * r < 1 / 2) :
    let φ : ℝ → ℝ := fun s => s / (1 - b * s)
    let ψ : ℝ → ℝ := fun t => t / (1 + b * t)
    let a₁ : ℝ := φ (-r)
    let b₁ : ℝ := φ r
    a₁ < 0 ∧ 0 < b₁ ∧
    (∀ s ∈ Ioo (-r) r, 1 / 2 < 1 - b * s ∧ 1 - b * s < 3 / 2 ∧ φ s ∈ Ioo a₁ b₁ ∧ ψ (φ s) = s) ∧
    (∀ t ∈ Ioo a₁ b₁, 1 / 2 < 1 + b * t ∧ ψ t ∈ Ioo (-r) r ∧ φ (ψ t) = t) ∧
    AnalyticOnNhd ℝ ψ (Ioo a₁ b₁) ∧
    (∀ S_proj : Set ℝ, MeasurableSet S_proj → S_proj ⊆ Ioo (-r) r → 0 < volume S_proj →
      MeasurableSet (ψ ⁻¹' S_proj ∩ Ioo a₁ b₁) ∧
      0 < volume (ψ ⁻¹' S_proj ∩ Ioo a₁ b₁)) := by
  intro φ ψ a₁ b₁
  have h1m : ∀ s ∈ Icc (-r) r, 1 / 2 < 1 - b * s ∧ 1 - b * s < 3 / 2 := fun s hs => by
    have hsb : |b * s| < 1 / 2 := by
      rw [abs_mul]
      have habs : |s| ≤ r := abs_le.mpr hs
      calc |b| * |s| ≤ |b| * r := mul_le_mul_of_nonneg_left habs (abs_nonneg b)
        _ < 1 / 2 := hbr
    have h2 := abs_lt.mp hsb
    exact ⟨by linarith, by linarith⟩
  have ha₁_neg : a₁ < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith [(h1m (-r) ⟨le_rfl, by linarith⟩).1])
  have hb₁_pos : 0 < b₁ := div_pos hr (by linarith [(h1m r ⟨by linarith, le_rfl⟩).1])
  have hmono : StrictMonoOn φ (Icc (-r) r) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hd1 : 0 < 1 - b * s₁ := by linarith [(h1m s₁ hs₁).1]
    have hd2 : 0 < 1 - b * s₂ := by linarith [(h1m s₂ hs₂).1]
    dsimp only [φ]
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith
  have hφ_prop : ∀ s ∈ Ioo (-r) r, 1 / 2 < 1 - b * s ∧ 1 - b * s < 3 / 2 ∧ φ s ∈ Ioo a₁ b₁ ∧ ψ (φ s) = s := by
    intro s hs
    have h12 := h1m s ⟨hs.1.le, hs.2.le⟩
    have hne : 1 - b * s ≠ 0 := by linarith [h12.1]
    have hmem : φ s ∈ Ioo a₁ b₁ :=
      ⟨hmono ⟨le_rfl, by linarith⟩ ⟨hs.1.le, hs.2.le⟩ hs.1,
       hmono ⟨hs.1.le, hs.2.le⟩ ⟨by linarith, le_rfl⟩ hs.2⟩
    have hinv : ψ (φ s) = s := by
      dsimp only [φ, ψ]
      have hden : 1 + b * (s / (1 - b * s)) = (1 - b * s)⁻¹ := by field_simp [hne]; ring
      rw [hden, div_inv_eq_mul, div_mul_cancel₀ _ hne]
    exact ⟨h12.1, h12.2, hmem, hinv⟩
  have h1p : ∀ t ∈ Ioo a₁ b₁, 1 / 2 < 1 + b * t := by
    intro t ht
    have hbm : 1 / 2 < 1 - b * (-r) := (h1m (-r) ⟨le_rfl, by linarith⟩).1
    have hbp : 1 / 2 < 1 - b * r := (h1m r ⟨by linarith, le_rfl⟩).1
    have h1a : 1 + b * a₁ = (1 - b * (-r))⁻¹ := by
      dsimp only [a₁, φ]
      have hne' : 1 + b * r ≠ 0 := by linarith
      have hsub : 1 - b * (-r) = 1 + b * r := by ring
      rw [hsub]; field_simp [hne']; ring
    have h1b : 1 + b * b₁ = (1 - b * r)⁻¹ := by
      dsimp only [b₁, φ]
      have hne : 1 - b * r ≠ 0 := by linarith
      field_simp [hne]; ring
    have hpa : 1 / 2 < 1 + b * a₁ := by
      rw [h1a]
      have h32 : 1 - b * (-r) < 3 / 2 := (h1m (-r) ⟨le_rfl, by linarith⟩).2
      have hpos : 0 < 1 - b * (-r) := by linarith
      rw [one_div, inv_lt_inv₀ zero_lt_two hpos]; linarith
    have hpb : 1 / 2 < 1 + b * b₁ := by
      rw [h1b]
      have h32 : 1 - b * r < 3 / 2 := (h1m r ⟨by linarith, le_rfl⟩).2
      have hpos : 0 < 1 - b * r := by linarith
      rw [one_div, inv_lt_inv₀ zero_lt_two hpos]; linarith
    rcases le_total 0 b with hb | hb
    · have : b * a₁ ≤ b * t := mul_le_mul_of_nonneg_left ht.1.le hb
      linarith
    · have : b * b₁ ≤ b * t := mul_le_mul_of_nonpos_left ht.2.le hb
      linarith
  have hψ_prop : ∀ t ∈ Ioo a₁ b₁, 1 / 2 < 1 + b * t ∧ ψ t ∈ Ioo (-r) r ∧ φ (ψ t) = t := by
    intro t ht
    have hp := h1p t ht
    have hne : 1 + b * t ≠ 0 := by linarith
    have hlt_r : ψ t < r := by
      dsimp only [ψ]
      rw [div_lt_iff₀ (by linarith : 0 < 1 + b * t)]
      have hbr_pos : 0 < 1 - b * r := by linarith [(h1m r ⟨by linarith, le_rfl⟩).1]
      have ht2 : t * (1 - b * r) < r := (lt_div_iff₀ hbr_pos).mp ht.2
      linarith
    have hgt_r : -r < ψ t := by
      dsimp only [ψ]
      rw [lt_div_iff₀ (by linarith : 0 < 1 + b * t)]
      have hbm_pos : 0 < 1 - b * (-r) := by linarith [(h1m (-r) ⟨le_rfl, by linarith⟩).1]
      have ht1 : -r < t * (1 - b * (-r)) := (div_lt_iff₀ hbm_pos).mp ht.1
      linarith
    have hinv : φ (ψ t) = t := by
      dsimp only [φ, ψ]
      have hden : 1 - b * (t / (1 + b * t)) = (1 + b * t)⁻¹ := by field_simp [hne]; ring
      rw [hden, div_inv_eq_mul, div_mul_cancel₀ _ hne]
    exact ⟨hp, ⟨hgt_r, hlt_r⟩, hinv⟩
  have hψ_an : AnalyticOnNhd ℝ ψ (Ioo a₁ b₁) := by
    intro t ht
    have hne : 1 + b * t ≠ 0 := by linarith [h1p t ht]
    exact analyticAt_id.div (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) hne
  refine ⟨ha₁_neg, hb₁_pos, hφ_prop, hψ_prop, hψ_an, fun S_proj hSm hSsub hSpos => ?_⟩
  have hmeas_S : MeasurableSet (ψ ⁻¹' S_proj ∩ Ioo a₁ b₁) := by
    have hψ_meas : Measurable ψ := measurable_id.div (measurable_const.add (measurable_const.mul measurable_id))
    exact (hψ_meas hSm).inter measurableSet_Ioo
  have hEq_im : ψ ⁻¹' S_proj ∩ Ioo a₁ b₁ = φ '' S_proj := by
    ext t
    constructor
    · rintro ⟨htS, htI⟩
      exact ⟨ψ t, htS, (hψ_prop t htI).2.2⟩
    · rintro ⟨s, hs, rfl⟩
      have hsp := hφ_prop s (hSsub hs)
      exact ⟨by simpa [hsp.2.2.2] using hs, hsp.2.2.1⟩
  refine ⟨hmeas_S, ?_⟩
  rw [hEq_im]
  have hderiv : ∀ s ∈ S_proj, HasDerivWithinAt φ ((1 - b * s) ^ 2)⁻¹ S_proj s := fun s hs => by
    have hne : 1 - b * s ≠ 0 := by linarith [(hφ_prop s (hSsub hs)).1]
    have h1 := (hasDerivAt_id' s).div ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul b)) hne
    have hval : (1 * (1 - b * s) - s * (0 - b * 1)) / (1 - b * s) ^ 2 = ((1 - b * s) ^ 2)⁻¹ := by
      field_simp [hne]; ring
    rw [hval] at h1
    exact h1.hasDerivWithinAt
  have hinj : Set.InjOn φ S_proj :=
    (hmono.injOn).mono (hSsub.trans Ioo_subset_Icc_self)
  have hvol_eq := lintegral_image_eq_lintegral_abs_deriv_mul hSm hderiv hinj (fun _ => (1 : ℝ≥0∞))
  simp only [setLIntegral_one, mul_one] at hvol_eq
  rw [hvol_eq]
  have hlo : (ENNReal.ofReal (4 / 9 : ℝ)) * volume S_proj ≤
      ∫⁻ s in S_proj, ENNReal.ofReal |((1 - b * s) ^ 2)⁻¹| := by
    rw [← setLIntegral_const]
    have hmeas_f : AEMeasurable (fun s : ℝ => ENNReal.ofReal |((1 - b * s) ^ 2)⁻¹|) (volume.restrict S_proj) :=
      (((measurable_const.sub (measurable_const.mul measurable_id)).pow_const 2).inv.abs.ennreal_ofReal).aemeasurable
    refine setLIntegral_mono_ae hmeas_f (Eventually.of_forall fun s hs => ?_)
    have h32 : 1 - b * s < 3 / 2 := (hφ_prop s (hSsub hs)).2.1
    have hpos : 0 < 1 - b * s := by linarith [(hφ_prop s (hSsub hs)).1]
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos hpos))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : (1 - b * s) ^ 2 ≤ 9 / 4 := by nlinarith
    rw [show (4 / 9 : ℝ) = (9 / 4)⁻¹ by norm_num]
    exact inv_anti₀ (sq_pos_of_pos hpos) hsq
  have h49_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (4 / 9 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact lt_of_lt_of_le (ENNReal.mul_pos h49_pos.ne' hSpos.ne') hlo

/-- Convert a projective-parameter analytic linear relation on `Ioo (-r) r` into a canonical-parameter
linear relation on `Ioo (φ (-r)) (φ r)` and apply `R09`'s fixed-scale linear analytic test to force
`∀ s ∈ Ioo (-r) r, V_proj s = (0, 0)`. -/
theorem contradict_fixed_scale_linear_test_2c
    {A a r b : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ}
    (ha : a ≠ 0) (hr : 0 < r) (hbr : |b| * r < 1 / 2)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y a)
    (hderiv_ne : ∀ t : ℝ, deriv (C.Γ 0) t ≠ 0)
    (hR09_test : ∀ (a₁ b₁ : ℝ) (S : Set ℝ) (V : ℝ → ℝ × ℝ)
      (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      a₁ < b₁ → MeasurableSet S → S ⊆ Ioo a₁ b₁ → 0 < volume S →
      AnalyticOnNhd ℝ V (Ioo a₁ b₁) →
      (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => J t i j) (Ioo a₁ b₁)) →
      (∀ᵐ t ∂(volume.restrict S),
        ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
          (B_orth a).det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
          IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t ∧
          scheduleSignedSecant A d i₀.val (C.Γ 0 t) E_t (V t) 0 =
            det2 E_t (matApp (J t) E_t)) →
      ∀ t ∈ Ioo a₁ b₁,
        V t = (0, 0) ∧ J t 0 1 = 0 ∧ J t 1 0 = 0 ∧ J t 0 0 = J t 1 1)
    {V_proj : ℝ → ℝ × ℝ} {h_lim : ℝ → ℝ} {S_proj : Set ℝ}
    (hV_an : AnalyticOnNhd ℝ V_proj (Ioo (-r) r))
    (hh_an : AnalyticOnNhd ℝ h_lim (Ioo (-r) r))
    (hS_meas : MeasurableSet S_proj) (hS_sub : S_proj ⊆ Ioo (-r) r) (hS_pos : 0 < volume S_proj)
    (h_rel_ae : ∀ᵐ s ∂(volume.restrict S_proj),
      let φ : ℝ → ℝ := fun u => u / (1 - b * u)
      let η : ℝ → ℝ × ℝ := fun u => C.Γ 0 (φ u)
      let Y_p : ℝ × ℝ := deriv η s
      let D_p : ℝ × ℝ := frameComp (B_orth a) Y_p
      ∃ E_p : ℝ × ℝ, ∃ χ_s : ℝ,
        a * det2 E_p Y_p = 1 ∧
        IsScheduleRegular A d (i₀, radianLiftProj (η s)) E_p Y_p χ_s ∧
        scheduleSignedSecant A d i₀.val (η s) E_p (V_proj s) 0 =
          det2 E_p (frameCompDotExpr a Y_p (deriv V_proj s) +
            h_lim s • Y_p + (a * det2 D_p E_p) • deriv V_proj s)) :
    ∀ s ∈ Ioo (-r) r, V_proj s = (0, 0) := by
  let φ : ℝ → ℝ := fun s => s / (1 - b * s)
  let ψ : ℝ → ℝ := fun t => t / (1 + b * t)
  let a₁ : ℝ := φ (-r)
  let b₁ : ℝ := φ r
  obtain ⟨ha₁_neg, hb₁_pos, hφ_prop, hψ_prop, hψ_an, hS_img⟩ := projParamR_bij_and_volume_pos hr hbr
  have ha₁b₁ : a₁ < b₁ := lt_trans ha₁_neg hb₁_pos
  let S : Set ℝ := ψ ⁻¹' S_proj ∩ Ioo a₁ b₁
  obtain ⟨hS_meas', hS_pos'⟩ := hS_img S_proj hS_meas hS_sub hS_pos
  -- Real-analyticity of `Y_p(s) = deriv (fun u => C.Γ 0 (φ u)) s = ((1 - b * s) ^ 2)⁻¹ • deriv (C.Γ 0) (φ s)`
  have hΓ_an : AnalyticOnNhd ℝ (C.Γ 0) univ := C.analytic 0
  have hφ_an : AnalyticOnNhd ℝ φ (Ioo (-r) r) := fun s hs =>
    analyticAt_id.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
      (by linarith [(hφ_prop s hs).1])
  let η : ℝ → ℝ × ℝ := fun u => C.Γ 0 (φ u)
  let Y_p : ℝ → ℝ × ℝ := fun s => deriv η s
  have hYp_eq : ∀ s ∈ Ioo (-r) r, Y_p s = ((1 - b * s) ^ 2)⁻¹ • deriv (C.Γ 0) (φ s) := fun s hs => by
    have hne : 1 - b * s ≠ 0 := by linarith [(hφ_prop s hs).1]
    have hφ_der : HasDerivAt φ ((1 - b * s) ^ 2)⁻¹ s := by
      have h1 := (hasDerivAt_id' s).div ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul b)) hne
      have hval : (1 * (1 - b * s) - s * (0 - b * 1)) / (1 - b * s) ^ 2 = ((1 - b * s) ^ 2)⁻¹ := by
        field_simp [hne]; ring
      rwa [hval] at h1
    have hΓ_der : HasDerivAt (C.Γ 0) (deriv (C.Γ 0) (φ s)) (φ s) :=
      (hΓ_an (φ s) (mem_univ _)).differentiableAt.hasDerivAt
    exact (hΓ_der.scomp s hφ_der).deriv
  have hYp_ne : ∀ s ∈ Ioo (-r) r, Y_p s ≠ 0 := fun s hs => by
    rw [hYp_eq s hs]
    exact smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (by linarith [(hφ_prop s hs).1]))) (hderiv_ne (φ s))
  have hYp_an : AnalyticOnNhd ℝ Y_p (Ioo (-r) r) := by
    have hη_an : AnalyticOnNhd ℝ η (Ioo (-r) r) := fun s hs => (hΓ_an (φ s) (mem_univ _)).comp (hφ_an s hs)
    exact fun s hs => (hη_an s hs).deriv
  have hVp_an : AnalyticOnNhd ℝ (deriv V_proj) (Ioo (-r) r) := fun s hs => (hV_an s hs).deriv
  let D_p : ℝ → ℝ × ℝ := fun s => frameComp (B_orth a) (Y_p s)
  let D_dot : ℝ → ℝ × ℝ := fun s => frameCompDotExpr a (Y_p s) (deriv V_proj s)
  -- Explicit `J_proj(s)` satisfying `J_proj s (Y_p s) = V_proj' s` and `J_proj s (D_p s) = D_dot s + h_lim s • Y_p s`
  let W_p : ℝ → ℝ × ℝ := fun s => D_dot s + h_lim s • Y_p s
  let J_proj : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
    Matrix.of fun i j =>
      let u : ℝ × ℝ := if j = 0 then (1, 0) else (0, 1)
      let res : ℝ × ℝ := (a * det2 u (Y_p s)) • W_p s + (a * det2 (D_p s) u) • deriv V_proj s
      if i = 0 then res.1 else res.2
  have hJ_app : ∀ s (u : ℝ × ℝ), matApp (J_proj s) u =
      (a * det2 u (Y_p s)) • W_p s + (a * det2 (D_p s) u) • deriv V_proj s := fun s u => by
    ext <;> simp [matApp, J_proj, det2] <;> ring
  have hDp_an1 : AnalyticOnNhd ℝ (fun s => (D_p s).1) (Ioo (-r) r) := by
    intro s hs
    have hnsq_ne : a * normSq2 (Y_p s) ≠ 0 := mul_ne_zero ha (normSq2_pos_of_ne_zero (hYp_ne s hs)).ne'
    have hY1 : AnalyticAt ℝ (fun u => (Y_p u).1) s := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hYp_an s hs)
    have hY2 : AnalyticAt ℝ (fun u => (Y_p u).2) s := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hYp_an s hs)
    have hden : AnalyticAt ℝ (fun u => a * normSq2 (Y_p u)) s :=
      analyticAt_const.mul ((hY1.pow 2).add (hY2.pow 2))
    have h1 := (hden.inv hnsq_ne).mul hY2
    exact h1.congr (Eventually.of_forall fun u => by simp [D_p, frameComp_B_orth ha])
  have hDp_an2 : AnalyticOnNhd ℝ (fun s => (D_p s).2) (Ioo (-r) r) := by
    intro s hs
    have hnsq_ne : a * normSq2 (Y_p s) ≠ 0 := mul_ne_zero ha (normSq2_pos_of_ne_zero (hYp_ne s hs)).ne'
    have hY1 : AnalyticAt ℝ (fun u => (Y_p u).1) s := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hYp_an s hs)
    have hY2 : AnalyticAt ℝ (fun u => (Y_p u).2) s := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hYp_an s hs)
    have hden : AnalyticAt ℝ (fun u => a * normSq2 (Y_p u)) s :=
      analyticAt_const.mul ((hY1.pow 2).add (hY2.pow 2))
    have h1 := (hden.inv hnsq_ne).mul hY1.neg
    exact h1.congr (Eventually.of_forall fun u => by simp [D_p, frameComp_B_orth ha])
  have hDdot_an : AnalyticOnNhd ℝ D_dot (Ioo (-r) r) := by
    intro s hs
    have hpos : 0 < normSq2 (Y_p s) := normSq2_pos_of_ne_zero (hYp_ne s hs)
    have hY1 : AnalyticAt ℝ (fun u => (Y_p u).1) s := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hYp_an s hs)
    have hY2 : AnalyticAt ℝ (fun u => (Y_p u).2) s := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hYp_an s hs)
    have hV1 : AnalyticAt ℝ (fun u => (deriv V_proj u).1) s := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hVp_an s hs)
    have hV2 : AnalyticAt ℝ (fun u => (deriv V_proj u).2) s := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hVp_an s hs)
    have hnsq_an : AnalyticAt ℝ (fun u => normSq2 (Y_p u)) s := (hY1.pow 2).add (hY2.pow 2)
    have hden1 : AnalyticAt ℝ (fun u => a * normSq2 (Y_p u)) s := analyticAt_const.mul hnsq_an
    have h1 : AnalyticAt ℝ (fun u => (a * normSq2 (Y_p u))⁻¹ • ((deriv V_proj u).2, -(deriv V_proj u).1)) s :=
      (hden1.inv (mul_ne_zero ha hpos.ne')).smul (hV2.prod hV1.neg)
    have hnum : AnalyticAt ℝ (fun u => 2 * ((Y_p u).1 * (deriv V_proj u).1 + (Y_p u).2 * (deriv V_proj u).2)) s :=
      analyticAt_const.mul ((hY1.mul hV1).add (hY2.mul hV2))
    have hden2 : AnalyticAt ℝ (fun u => a * normSq2 (Y_p u) ^ 2) s :=
      analyticAt_const.mul (hnsq_an.pow 2)
    have h2 : AnalyticAt ℝ (fun u => (2 * ((Y_p u).1 * (deriv V_proj u).1 + (Y_p u).2 * (deriv V_proj u).2) /
        (a * normSq2 (Y_p u) ^ 2)) • ((Y_p u).2, -(Y_p u).1)) s :=
      (hnum.div hden2 (mul_ne_zero ha (pow_ne_zero 2 hpos.ne'))).smul (hY2.prod hY1.neg)
    exact h1.sub h2
  have hWp_an : AnalyticOnNhd ℝ W_p (Ioo (-r) r) := fun s hs =>
    (hDdot_an s hs).add ((hh_an s hs).smul (hYp_an s hs))
  have hJproj_an : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => J_proj s i j) (Ioo (-r) r) := by
    intro i j s hs
    have hY1 : AnalyticAt ℝ (fun u => (Y_p u).1) s := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hYp_an s hs)
    have hY2 : AnalyticAt ℝ (fun u => (Y_p u).2) s := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hYp_an s hs)
    have hW1 : AnalyticAt ℝ (fun u => (W_p u).1) s := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hWp_an s hs)
    have hW2 : AnalyticAt ℝ (fun u => (W_p u).2) s := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hWp_an s hs)
    have hV1 : AnalyticAt ℝ (fun u => (deriv V_proj u).1) s := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hVp_an s hs)
    have hV2 : AnalyticAt ℝ (fun u => (deriv V_proj u).2) s := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hVp_an s hs)
    fin_cases i <;> fin_cases j <;> simp only [J_proj, Matrix.of_apply,
      det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · exact ((analyticAt_const.mul ((analyticAt_const.mul hY2).sub (analyticAt_const.mul hY1))).mul hW1).add
        ((analyticAt_const.mul (((hDp_an1 s hs).mul analyticAt_const).sub ((hDp_an2 s hs).mul analyticAt_const))).mul hV1)
    · exact ((analyticAt_const.mul ((analyticAt_const.mul hY2).sub (analyticAt_const.mul hY1))).mul hW1).add
        ((analyticAt_const.mul (((hDp_an1 s hs).mul analyticAt_const).sub ((hDp_an2 s hs).mul analyticAt_const))).mul hV1)
    · exact ((analyticAt_const.mul ((analyticAt_const.mul hY2).sub (analyticAt_const.mul hY1))).mul hW2).add
        ((analyticAt_const.mul (((hDp_an1 s hs).mul analyticAt_const).sub ((hDp_an2 s hs).mul analyticAt_const))).mul hV2)
    · exact ((analyticAt_const.mul ((analyticAt_const.mul hY2).sub (analyticAt_const.mul hY1))).mul hW2).add
        ((analyticAt_const.mul (((hDp_an1 s hs).mul analyticAt_const).sub ((hDp_an2 s hs).mul analyticAt_const))).mul hV2)
  -- Pull back to canonical parameter `t ∈ Ioo a₁ b₁` via `s = ψ t`
  let V : ℝ → ℝ × ℝ := fun t => V_proj (ψ t)
  let J : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => J_proj (ψ t)
  have hV_an' : AnalyticOnNhd ℝ V (Ioo a₁ b₁) := fun t ht =>
    (hV_an (ψ t) (hψ_prop t ht).2.1).comp (hψ_an t ht)
  have hJ_an' : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => J t i j) (Ioo a₁ b₁) := fun i j t ht =>
    (hJproj_an i j (ψ t) (hψ_prop t ht).2.1).comp (hψ_an t ht)
  -- Transfer a.e. relation from `S_proj` to `S = φ '' S_proj`
  have hrel_S : ∀ᵐ t ∂(volume.restrict S),
      ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
        (B_orth a).det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
        IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t ∧
        scheduleSignedSecant A d i₀.val (C.Γ 0 t) E_t (V t) 0 =
          det2 E_t (matApp (J t) E_t) := by
    let Bad_s : Set ℝ := {s ∈ S_proj | ¬ ∃ E_p : ℝ × ℝ, ∃ χ_s : ℝ,
      a * det2 E_p (Y_p s) = 1 ∧
      IsScheduleRegular A d (i₀, radianLiftProj (η s)) E_p (Y_p s) χ_s ∧
      scheduleSignedSecant A d i₀.val (η s) E_p (V_proj s) 0 =
        det2 E_p (W_p s + (a * det2 (D_p s) E_p) • deriv V_proj s)}
    have hBad_null : volume Bad_s = 0 := by
      have h1 : ∀ᵐ s ∂volume, s ∈ S_proj → s ∉ Bad_s := by
        have := (ae_restrict_iff' hS_meas).mp h_rel_ae
        filter_upwards [this] with s hs hmem hbad
        exact hbad.2 (hs hmem)
      exact measure_mono_null (fun s hs => fun h => h hs.1 hs) (ae_iff.mp h1)
    have hBad_t_null : volume (φ '' Bad_s) = 0 := by
      let B₁ : Set ℝ := toMeasurable volume Bad_s ∩ Ioo (-r) r
      have hB₁_meas : MeasurableSet B₁ := (measurableSet_toMeasurable volume Bad_s).inter measurableSet_Ioo
      have hB₁_null : volume B₁ = 0 := by
        refine le_antisymm ?_ bot_le
        calc volume B₁ ≤ volume (toMeasurable volume Bad_s) := measure_mono inter_subset_left
          _ = volume Bad_s := measure_toMeasurable Bad_s
          _ = 0 := hBad_null
      have hsub_B₁ : Bad_s ⊆ B₁ := fun s hs => ⟨subset_toMeasurable volume Bad_s hs, hS_sub hs.1⟩
      have hderiv : ∀ s ∈ B₁, HasDerivWithinAt φ ((1 - b * s) ^ 2)⁻¹ B₁ s := fun s hs => by
        have hne : 1 - b * s ≠ 0 := by linarith [(hφ_prop s hs.2).1]
        have h1 := (hasDerivAt_id' s).div ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul b)) hne
        have hval : (1 * (1 - b * s) - s * (0 - b * 1)) / (1 - b * s) ^ 2 = ((1 - b * s) ^ 2)⁻¹ := by
          field_simp [hne]; ring
        rw [hval] at h1; exact h1.hasDerivWithinAt
      have hinj : Set.InjOn φ B₁ := fun s₁ hs₁ s₂ hs₂ heq => by
        have h1 : ψ (φ s₁) = s₁ := (hφ_prop s₁ hs₁.2).2.2.2
        have h2 : ψ (φ s₂) = s₂ := (hφ_prop s₂ hs₂.2).2.2.2
        rw [← h1, heq, h2]
      have hvol_B₁ := lintegral_image_eq_lintegral_abs_deriv_mul hB₁_meas hderiv hinj (fun _ => (1 : ℝ≥0∞))
      simp only [setLIntegral_one, mul_one] at hvol_B₁
      have hvol_im : volume (φ '' B₁) = 0 := by
        rw [hvol_B₁, setLIntegral_measure_zero B₁ _ hB₁_null]
      exact measure_mono_null (Set.image_mono hsub_B₁) hvol_im
    rw [ae_restrict_iff' hS_meas']
    have hnot_bad : ∀ᵐ t ∂volume, t ∉ φ '' Bad_s := by
      rw [ae_iff]
      have hset : {t : ℝ | ¬ t ∉ φ '' Bad_s} = φ '' Bad_s := by ext t; simp
      rw [hset]
      exact hBad_t_null
    filter_upwards [hnot_bad] with t ht_nb htS
    let s : ℝ := ψ t
    have hs_in : s ∈ S_proj := htS.1
    have ht_I : t ∈ Ioo a₁ b₁ := htS.2
    have hψt := hψ_prop t ht_I
    have hφs_eq : φ s = t := hψt.2.2
    have hs_nb : s ∉ Bad_s := fun hbad => ht_nb ⟨s, hbad, hφs_eq⟩
    have hgood : ∃ E_p : ℝ × ℝ, ∃ χ_s : ℝ,
        a * det2 E_p (Y_p s) = 1 ∧
        IsScheduleRegular A d (i₀, radianLiftProj (η s)) E_p (Y_p s) χ_s ∧
        scheduleSignedSecant A d i₀.val (η s) E_p (V_proj s) 0 =
          det2 E_p (W_p s + (a * det2 (D_p s) E_p) • deriv V_proj s) := by
      by_contra hnot; exact hs_nb ⟨hs_in, hnot⟩
    obtain ⟨E_p, χ_s, hbr_p, hreg_p, hsec_p⟩ := hgood
    let lam : ℝ := (1 - b * s) ^ 2
    have hlam_pos : 0 < lam := sq_pos_of_pos (by linarith [(hφ_prop s (hS_sub hs_in)).1])
    let E_t : ℝ × ℝ := lam⁻¹ • E_p
    have hYp_s : Y_p s = lam⁻¹ • deriv (C.Γ 0) t := by
      rw [hYp_eq s (hS_sub hs_in), hφs_eq]
    have hEp_eq : E_p = lam • E_t := by dsimp [E_t]; rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
    have hbr_t : (B_orth a).det * det2 E_t (deriv (C.Γ 0) t) = 1 := by
      rw [det_B_orth]
      have h1 : det2 E_p (Y_p s) = det2 E_t (deriv (C.Γ 0) t) := by
        rw [hEp_eq, hYp_s]; unfold det2
        dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hlam_pos.ne']
      rwa [← h1]
    have hreg_t : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_s := by
      have hηs : η s = C.Γ 0 t := by dsimp [η]; rw [hφs_eq]
      rw [hηs] at hreg_p
      have hY_eq : deriv (C.Γ 0) t = lam • Y_p s := by
        rw [hYp_s, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
      rw [hY_eq]
      have hEp_ne : E_p ≠ 0 := by
        intro h; rw [h] at hbr_p; simp [det2] at hbr_p
      have hYp_ne_s : Y_p s ≠ 0 := hYp_ne s (hS_sub hs_in)
      have hdet_fwd : ∀ (w : Fin d.period × RadianTorus) (n : ℕ),
          (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) w n).det = 1 := fun w n => by
        induction n with
        | zero => simp [cocycleProdGen]
        | succ n ih =>
          rw [cocycleProdGen, Matrix.det_mul, ih, mul_one]
          unfold scheduleDerivMat; rw [Matrix.det_fin_two]; simp
      have hdet_bwd : ∀ (w : Fin d.period × RadianTorus) (n : ℕ),
          (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) w n).det = 1 := fun w n => by
        induction n with
        | zero => simp [cocycleProdGen]
        | succ n ih =>
          rw [cocycleProdGen, Matrix.det_mul, ih, mul_one]
          unfold scheduleInvDerivMat
          rw [Matrix.det_nonsing_inv]
          have hd1 : ∀ u, (scheduleDerivMat A d u).det = 1 := fun u => by
            unfold scheduleDerivMat; rw [Matrix.det_fin_two]; simp
          rw [hd1, Ring.inverse_one]
      have hscale : ∀ (f : (Fin d.period × RadianTorus) → (Fin d.period × RadianTorus))
          (M : (Fin d.period × RadianTorus) → Matrix (Fin 2) (Fin 2) ℝ)
          (hdet1 : ∀ n, (cocycleProdGen f M (i₀, radianLiftProj (C.Γ 0 t)) n).det = 1)
          (v : ℝ × ℝ) (hv : v ≠ 0) (c : ℝ) {L : ℝ}, 0 < c →
          Tendsto (fun n : ℕ => Real.log (norm2 (matApp (cocycleProdGen f M (i₀, radianLiftProj (C.Γ 0 t)) n) v)) / (n : ℝ)) atTop (𝓝 L) →
          Tendsto (fun n : ℕ => Real.log (norm2 (matApp (cocycleProdGen f M (i₀, radianLiftProj (C.Γ 0 t)) n) (c • v))) / (n : ℝ)) atTop (𝓝 L) := by
        intro f M hdet1 v hv c L hc htend
        have h0 : Tendsto (fun n : ℕ => Real.log c / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat (Real.log c)
        have hadd := h0.add htend; rw [zero_add] at hadd
        refine hadd.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n _
        let P := cocycleProdGen f M (i₀, radianLiftProj (C.Γ 0 t)) n
        have hmat : matApp P (c • v) = c • matApp P v := by
          ext <;> dsimp [matApp] <;> ring
        have hPv_ne : matApp P v ≠ 0 := by
          intro h0
          have hPdet : P.det = 1 := hdet1 n
          have h1 : P 0 0 * v.1 + P 0 1 * v.2 = 0 := congrArg Prod.fst h0
          have h2 : P 1 0 * v.1 + P 1 1 * v.2 = 0 := congrArg Prod.snd h0
          rw [Matrix.det_fin_two] at hPdet
          have hv1 : v.1 = 0 := by linear_combination P 1 1 * h1 - P 0 1 * h2 - v.1 * hPdet
          have hv2 : v.2 = 0 := by linear_combination -P 1 0 * h1 + P 0 0 * h2 - v.2 * hPdet
          exact hv (Prod.ext hv1 hv2)
        have hnorm_ne : norm2 (matApp P v) ≠ 0 := (Real.sqrt_pos.mpr (normSq2_pos_of_ne_zero hPv_ne)).ne'
        rw [hmat, norm2_smul, abs_of_pos hc, Real.log_mul hc.ne' hnorm_ne]; ring
      refine ⟨hreg_p.1, ?_,
        hscale _ _ (hdet_fwd _) E_p hEp_ne lam⁻¹ (inv_pos.mpr hlam_pos) hreg_p.2.2.1,
        hscale _ _ (hdet_fwd _) (Y_p s) hYp_ne_s lam hlam_pos hreg_p.2.2.2.1,
        hscale _ _ (hdet_bwd _) E_p hEp_ne lam⁻¹ (inv_pos.mpr hlam_pos) hreg_p.2.2.2.2.1,
        hscale _ _ (hdet_bwd _) (Y_p s) hYp_ne_s lam hlam_pos hreg_p.2.2.2.2.2⟩
      have : det2 E_t (lam • Y_p s) = det2 E_p (Y_p s) := by
        dsimp [E_t]; unfold det2; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp [hlam_pos.ne']
      rw [this]; exact hreg_p.2.1
    refine ⟨E_t, χ_s, hbr_t, hreg_t, ?_⟩
    have hηs : η s = C.Γ 0 t := by dsimp [η]; rw [hφs_eq]
    rw [hηs] at hsec_p
    have hJ_Ep : matApp (J t) E_p = W_p s + (a * det2 (D_p s) E_p) • deriv V_proj s := by
      dsimp only [J]
      rw [hJ_app s E_p, hbr_p, one_smul]
    rw [← hJ_Ep] at hsec_p
    have hLHS : scheduleSignedSecant A d i₀.val (C.Γ 0 t) E_p (V t) 0 =
        lam ^ 2 * scheduleSignedSecant A d i₀.val (C.Γ 0 t) E_t (V t) 0 := by
      rw [hEp_eq, scheduleSignedSecant_smul_e]
    have hRHS : det2 E_p (matApp (J t) E_p) = lam ^ 2 * det2 E_t (matApp (J t) E_t) := by
      rw [hEp_eq]; unfold det2 matApp; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    dsimp only [V] at hLHS
    rw [hLHS, hRHS] at hsec_p
    exact mul_left_cancel₀ (pow_ne_zero 2 hlam_pos.ne') hsec_p
  have hzero_t := hR09_test a₁ b₁ S V J ha₁b₁ hS_meas' inter_subset_right hS_pos' hV_an' hJ_an' hrel_S
  intro s hs
  have hsp := hφ_prop s hs
  have h0 := (hzero_t (φ s) hsp.2.2.1).1
  have hinv : ψ (φ s) = s := hsp.2.2.2
  dsimp only [V] at h0
  rwa [hinv] at h0

end SmallParameterStandardMap.Rigidity.R11
