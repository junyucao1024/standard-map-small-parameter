module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# `R01` / `R02` Stage 1: Exact Period-3 Saddle, Multiplier Asymptotics, and Reverser Algebra
-/
namespace SmallParameterStandardMap
namespace Splitting
namespace R01
open Set Filter
open scoped Topology Matrix

def matApp2 (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)
def det2Vec (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

lemma matApp2_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matApp2 A (matApp2 B v) = matApp2 (A * B) v := by
  ext <;> simp [matApp2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma matApp2_one (v : ℝ × ℝ) : matApp2 1 v = v := by ext <;> simp [matApp2]

noncomputable def radianStep (K : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + z.2 + K * Real.sin z.1, z.2 + K * Real.sin z.1)
noncomputable def radianStepInv (K : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 - z.2, z.2 - K * Real.sin (z.1 - z.2))
noncomputable def radianRev (K : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (2 * Real.pi - z.1, z.2 + K * Real.sin z.1)
def stepMat (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 + c, 1; c, 1]
def stepMatInv (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -c, 1 + c]
noncomputable def radianDerivMat (K : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  stepMat (K * Real.cos z.1)
noncomputable def revDerivMat (K : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, 0; K * Real.cos z.1, 1]

lemma stepMat_det (c : ℝ) : (stepMat c).det = 1 := by simp [stepMat, Matrix.det_fin_two]
lemma stepMat_mul_stepMatInv (c : ℝ) : stepMat c * stepMatInv c = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stepMat, stepMatInv]
lemma stepMatInv_mul_stepMat (c : ℝ) : stepMatInv c * stepMat c = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [stepMat, stepMatInv]; try ring)

lemma radianStepInv_radianStep (K : ℝ) (z : ℝ × ℝ) :
    radianStepInv K (radianStep K z) = z := by
  rcases z with ⟨X, p⟩; dsimp [radianStep, radianStepInv]
  rw [show X + p + K * Real.sin X - (p + K * Real.sin X) = X by ring]; ext <;> simp
lemma radianStep_radianStepInv (K : ℝ) (z : ℝ × ℝ) :
    radianStep K (radianStepInv K z) = z := by
  rcases z with ⟨X, p⟩; dsimp [radianStep, radianStepInv]; ext <;> ring
lemma radianRev_involutive (K : ℝ) (z : ℝ × ℝ) :
    radianRev K (radianRev K z) = z := by
  rcases z with ⟨X, p⟩; dsimp [radianRev]; rw [Real.sin_two_pi_sub]; ext <;> ring
lemma radianRev_radianStep (K : ℝ) (z : ℝ × ℝ) :
    radianRev K (radianStep K z) = radianStepInv K (radianRev K z) := by
  rcases z with ⟨X, p⟩; dsimp [radianRev, radianStep, radianStepInv]
  rw [show 2 * Real.pi - X - (p + K * Real.sin X) = 2 * Real.pi - (X + p + K * Real.sin X) by ring,
    Real.sin_two_pi_sub]; ext <;> ring
lemma radianRev_fixed_of_fst_eq_pi (K : ℝ) {z : ℝ × ℝ} (hz : z.1 = Real.pi) :
    radianRev K z = z := by
  rcases z with ⟨X, p⟩; dsimp at hz; subst hz; dsimp [radianRev]; rw [Real.sin_pi]; ext <;> ring
lemma radianStep_add_two_pi_int (K : ℝ) (z : ℝ × ℝ) (m : ℤ) :
    radianStep K (z.1 + (m : ℝ) * (2 * Real.pi), z.2) =
      ((radianStep K z).1 + (m : ℝ) * (2 * Real.pi), (radianStep K z).2) := by
  dsimp [radianStep]; rw [Real.sin_add_int_mul_two_pi]; ext <;> ring

/-- Any radian orbit satisfying `orb (n + 1) = radianStep K (orb n)` with `(orb 0).1 = π` is
automatically symmetric under `radianRev K`: `orb (-n) = radianRev K (orb n)` for all `n : ℤ`. -/
theorem radianOrbit_rev_symm (K : ℝ) (orb : ℤ → ℝ × ℝ)
    (horb : ∀ n : ℤ, orb (n + 1) = radianStep K (orb n)) (h0 : (orb 0).1 = Real.pi) :
    ∀ n : ℤ, orb (-n) = radianRev K (orb n) := by
  have hnat : ∀ m : ℕ, orb (-(m : ℤ)) = radianRev K (orb (m : ℤ)) := by
    intro m; induction m with
    | zero => simpa using (radianRev_fixed_of_fst_eq_pi K h0).symm
    | succ m ih =>
        have hstep : radianStep K (orb (-((m + 1 : ℕ) : ℤ))) = orb (-(m : ℤ)) := by
          rw [← horb (-((m + 1 : ℕ) : ℤ)), show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring]
        have hinv : orb (-((m + 1 : ℕ) : ℤ)) = radianStepInv K (orb (-(m : ℤ))) := by
          rw [← hstep, radianStepInv_radianStep]
        rw [hinv, ih, ← radianRev_radianStep, ← horb (m : ℤ)]; push_cast; rfl
  intro n; cases n with
  | ofNat m => exact hnat m
  | negSucc m =>
      have hm := hnat (m + 1)
      change orb ((m + 1 : ℕ) : ℤ) = radianRev K (orb (-((m + 1 : ℕ) : ℤ)))
      rw [hm, radianRev_involutive]

lemma stepMat_mul_revDerivMat_mul_stepMat (c c' : ℝ) :
    stepMat c' * !![-1, 0; c', 1] * stepMat c = !![-1, 0; c, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [stepMat]; try ring)

/-- Reflected backward-decaying tangent orbit `v_neg n = D(radianRev K)(orb (-n)) (v_pos (-n))`
along any reverser-symmetric orbit with `(orb 0).1 = π`, yielding slope difference
`(v_pos 0).2 / (v_pos 0).1 - (v_neg 0).2 / (v_neg 0).1 = 2 * ((v_pos 0).2 / (v_pos 0).1) - K`. -/
theorem reflectedTangent_is_solution_and_slope (K : ℝ) (orb v_pos : ℤ → ℝ × ℝ)
    (horb : ∀ n : ℤ, orb (n + 1) = radianStep K (orb n)) (h0 : (orb 0).1 = Real.pi)
    (hv : ∀ n : ℤ, v_pos (n + 1) = matApp2 (radianDerivMat K (orb n)) (v_pos n)) :
    let v_neg : ℤ → ℝ × ℝ := fun n => matApp2 (revDerivMat K (orb (-n))) (v_pos (-n))
    (∀ n : ℤ, v_neg (n + 1) = matApp2 (radianDerivMat K (orb n)) (v_neg n)) ∧
    (v_neg 0).1 = -(v_pos 0).1 ∧
    ((v_pos 0).1 ≠ 0 →
      (v_pos 0).2 / (v_pos 0).1 - (v_neg 0).2 / (v_neg 0).1 =
        2 * ((v_pos 0).2 / (v_pos 0).1) - K) := by
  intro v_neg
  have hrev := radianOrbit_rev_symm K orb horb h0
  refine ⟨?_, by dsimp [v_neg, revDerivMat, matApp2]; ring, ?_⟩
  · intro n
    let m : ℤ := -(n + 1)
    have hmn : -n = m + 1 := by dsimp [m]; ring
    have hcos : Real.cos (orb n).1 = Real.cos (orb (m + 1)).1 := by
      rw [show n = -(m + 1) by dsimp [m]; ring, hrev (m + 1)]
      dsimp [radianRev]; exact Real.cos_two_pi_sub _
    change matApp2 (revDerivMat K (orb m)) (v_pos m) =
      matApp2 (radianDerivMat K (orb n)) (matApp2 (revDerivMat K (orb (-n))) (v_pos (-n)))
    rw [hmn, hv m, matApp2_mul, matApp2_mul]
    unfold radianDerivMat revDerivMat; rw [hcos, stepMat_mul_revDerivMat_mul_stepMat]
  · intro hne
    dsimp [v_neg, revDerivMat, matApp2]; rw [h0, Real.cos_pi]
    have hneg_ne : -1 * (v_pos 0).1 + 0 * (v_pos 0).2 ≠ 0 := by simpa using neg_ne_zero.mpr hne
    field_simp [hne, hneg_ne]; ring

/-! ## 2. Elementary sine remainder `0 ≤ x - sin x ≤ x³ / 6` on `[0, ∞)` -/

lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  let f : ℝ → ℝ := fun t => t - Real.sin t
  have hdf : ∀ t : ℝ, HasDerivAt f (1 - Real.cos t) t := fun t =>
    (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hdf t).deriv]; linarith [Real.cos_le_one t])
  have h0 : f 0 ≤ f x := hmono (le_refl (0 : ℝ)) hx hx
  dsimp [f] at h0; rw [Real.sin_zero] at h0; linarith

lemma one_sub_cos_le_sq_div_two {x : ℝ} (hx : 0 ≤ x) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => t ^ 2 / 2 - (1 - Real.cos t)
  have hdf : ∀ t : ℝ, HasDerivAt f (t - Real.sin t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1; ring
    have h2 : HasDerivAt (fun s : ℝ => 1 - Real.cos s) (Real.sin t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1; ring
    exact h1.sub h2
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hdf t).deriv]
        linarith [sin_le_self_of_nonneg (le_of_lt (by simpa [interior_Ici] using ht))])
  have h0 : f 0 ≤ f x := hmono (le_refl (0 : ℝ)) hx hx
  dsimp [f] at h0; rw [Real.cos_zero] at h0; linarith

lemma sub_sin_le_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x - Real.sin x ≤ x ^ 3 / 6 := by
  let f : ℝ → ℝ := fun t => t ^ 3 / 6 - (t - Real.sin t)
  have hdf : ∀ t : ℝ, HasDerivAt f (t ^ 2 / 2 - (1 - Real.cos t)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      convert ((hasDerivAt_pow 3 t).div_const (6 : ℝ)) using 1; ring
    exact h1.sub ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hdf t).deriv]
        linarith [one_sub_cos_le_sq_div_two (le_of_lt (by simpa [interior_Ici] using ht))])
  have h0 : f 0 ≤ f x := hmono (le_refl (0 : ℝ)) hx hx
  dsimp [f] at h0; rw [Real.sin_zero] at h0; linarith

/-! ## 3. Exact period-3 saddle equation `3 p + K sin p = 2π` (`0 < K < 1`) -/

/-- Defining equation `3 p + K sin p - 2π = 0` of the period-3 saddle momentum at `X₀ = 0`. -/
noncomputable def saddleEq (K p : ℝ) : ℝ := 3 * p + K * Real.sin p - 2 * Real.pi

lemma saddleEq_strictMono {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) : StrictMono (saddleEq K) := by
  have hd : ∀ p : ℝ, HasDerivAt (saddleEq K) (3 + K * Real.cos p) p := fun p => by
    unfold saddleEq
    have h1 : HasDerivAt (fun s : ℝ => 3 * s) 3 p := by simpa using (hasDerivAt_id p).const_mul (3 : ℝ)
    simpa using (h1.add ((Real.hasDerivAt_sin p).const_mul K)).sub_const (2 * Real.pi)
  exact strictMono_of_hasDerivAt_pos hd fun p => by nlinarith [Real.neg_one_le_cos p]

lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

lemma exists_unique_pSaddle {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) :
    ∃! p : ℝ, saddleEq K p = 0 ∧ p ∈ Ioo (Real.pi / 2) (2 * Real.pi / 3) := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hlo : saddleEq K (Real.pi / 2) < 0 := by unfold saddleEq; rw [Real.sin_pi_div_two]; linarith
  have hhi : 0 < saddleEq K (2 * Real.pi / 3) := by
    unfold saddleEq; rw [sin_two_pi_div_three]
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hcont : ContinuousOn (saddleEq K) (Icc (Real.pi / 2) (2 * Real.pi / 3)) := by
    unfold saddleEq; fun_prop
  obtain ⟨p, hp_mem, hp_eq⟩ :=
    intermediate_value_Icc (by linarith : Real.pi / 2 ≤ 2 * Real.pi / 3) hcont ⟨hlo.le, hhi.le⟩
  refine ⟨p, ⟨hp_eq, lt_of_le_of_ne hp_mem.1 (fun h => by rw [← h] at hp_eq; linarith),
    lt_of_le_of_ne hp_mem.2 (fun h => by rw [h] at hp_eq; linarith)⟩,
    fun q hq => (saddleEq_strictMono hK0 hK1).injective (hq.1.trans hp_eq.symm)⟩
noncomputable def pSaddle (K : ℝ) : ℝ :=
  if h : 0 < K ∧ K < 1 then (exists_unique_pSaddle h.1 h.2).choose else 2 * Real.pi / 3
lemma pSaddle_spec {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) :
    saddleEq K (pSaddle K) = 0 ∧ pSaddle K ∈ Ioo (Real.pi / 2) (2 * Real.pi / 3) := by
  have h : 0 < K ∧ K < 1 := ⟨hK0, hK1⟩; simp only [pSaddle, h]
  exact (exists_unique_pSaddle hK0 hK1).choose_spec.1
lemma pSaddle_eq {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) :
    3 * pSaddle K + K * Real.sin (pSaddle K) = 2 * Real.pi := by
  have h := (pSaddle_spec hK0 hK1).1; unfold saddleEq at h; linarith
lemma pSaddle_mem_Ioo {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) :
    pSaddle K ∈ Ioo (Real.pi / 2) (2 * Real.pi / 3) := (pSaddle_spec hK0 hK1).2
lemma abs_pSaddle_sub_lt {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) :
    |pSaddle K - 2 * Real.pi / 3| < K := by
  have hp := pSaddle_mem_Ioo hK0 hK1; have h0 := (pSaddle_spec hK0 hK1).1
  have hsub : saddleEq K (2 * Real.pi / 3 - K) < 0 := by
    unfold saddleEq; nlinarith [Real.sin_le_one (2 * Real.pi / 3 - K)]
  have hgt : 2 * Real.pi / 3 - K < pSaddle K := by
    by_contra hle; rw [not_lt] at hle; linarith [(saddleEq_strictMono hK0 hK1).monotone hle]
  rw [abs_lt]; exact ⟨by linarith, by linarith [hp.2]⟩

theorem radianStep_pSaddle_cycle {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) :
    let p := pSaddle K
    radianStep K (0, p) = (p, p) ∧
    radianStep K (p, p) = (2 * Real.pi - p, 2 * Real.pi - 2 * p) ∧
    radianStep K (2 * Real.pi - p, 2 * Real.pi - 2 * p) = (2 * Real.pi, p) := by
  intro p; have hp := pSaddle_eq hK0 hK1
  refine ⟨by dsimp [radianStep]; rw [Real.sin_zero]; ext <;> ring,
    by dsimp [radianStep]; ext <;> linarith,
    by dsimp [radianStep]; rw [Real.sin_two_pi_sub]; ext <;> linarith⟩

noncomputable def saddleMat3 (K : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  stepMat (K * Real.cos (pSaddle K)) * (stepMat (K * Real.cos (pSaddle K)) * stepMat K)
lemma saddleMat3_det (K : ℝ) : (saddleMat3 K).det = 1 := by
  simp [saddleMat3, Matrix.det_mul, stepMat_det]
lemma saddleMat3_trace_sub_two (K : ℝ) :
    (saddleMat3 K).trace - 2 =
      let u := 2 * Real.cos (pSaddle K) + 1
      3 * K * (u - K / 2) + K ^ 2 * u + (K ^ 2 / 2) * u ^ 2 + (K ^ 3 / 4) * (u - 1) ^ 2 := by
  simp [saddleMat3, stepMat, Matrix.trace_fin_two]; ring
noncomputable def saddleU (K : ℝ) : ℝ := 2 * Real.cos (pSaddle K) + 1

lemma saddleU_bounds {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) :
    0 < saddleU K ∧ saddleU K < 1 ∧ Real.cos (pSaddle K) < 0 ∧ 0 < Real.sin (pSaddle K) := by
  have hp := pSaddle_mem_Ioo hK0 hK1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp_in : pSaddle K ∈ Icc 0 Real.pi := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hcos_gt : Real.cos (2 * Real.pi / 3) < Real.cos (pSaddle K) :=
    Real.strictAntiOn_cos hp_in ⟨by linarith, by linarith⟩ hp.2
  have hcos_lt : Real.cos (pSaddle K) < Real.cos (Real.pi / 2) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ hp_in hp.1
  rw [cos_two_pi_div_three] at hcos_gt; rw [Real.cos_pi_div_two] at hcos_lt
  unfold saddleU
  exact ⟨by linarith, by linarith, hcos_lt,
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hp.1]) (by linarith [hp.2])⟩

/-- Exact square-root-free quadratic identity for `u(K) = 2 cos(pSaddle K) + 1`:
`u² = (K/2)² + (K²/4) u - E(K)` with `0 ≤ E(K) ≤ K⁴ / 24`. -/
lemma saddleU_sq_relation {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) :
    ∃ E : ℝ, 0 ≤ E ∧ E ≤ K ^ 4 / 24 ∧
      (saddleU K) ^ 2 = (K / 2) ^ 2 + (K ^ 2 / 4) * saddleU K - E := by
  set p := pSaddle K; set c := Real.cos p; set u := saddleU K; set θ := (K / 2) * Real.sin p
  have hb := saddleU_bounds hK0 hK1
  have h1mc_ne : 1 - c ≠ 0 := by linarith [hb.2.2.1]
  have hu_def : u = 2 * c + 1 := rfl
  have h3p : 3 * p = 2 * Real.pi - K * Real.sin p := by linarith [pSaddle_eq hK0 hK1]
  have hcos3 : 1 - Real.cos (3 * p) = (1 - c) * u ^ 2 := by
    rw [Real.cos_three_mul]; dsimp [c]; rw [hu_def]; ring
  have hcos_rhs : 1 - Real.cos (3 * p) = 2 * (Real.sin θ) ^ 2 := by
    rw [h3p, Real.cos_two_pi_sub, show K * Real.sin p = 2 * θ by dsimp [θ]; ring,
      Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq θ]
  have h2θ_sq : 2 * θ ^ 2 = (1 - c) * ((K / 2) ^ 2 + (K ^ 2 / 4) * u) := by
    have hsin_p_sq : (Real.sin p) ^ 2 = (1 - c) * (1 + c) := by
      dsimp [c]; linarith [Real.sin_sq_add_cos_sq p]
    dsimp [θ]
    calc 2 * (K / 2 * Real.sin p) ^ 2 = (K ^ 2 / 2) * (Real.sin p) ^ 2 := by ring
      _ = (K ^ 2 / 2) * ((1 - c) * (1 + c)) := by rw [hsin_p_sq]
      _ = (1 - c) * ((K / 2) ^ 2 + (K ^ 2 / 4) * u) := by rw [hu_def]; ring
  let E : ℝ := 2 * (θ - Real.sin θ) * (θ + Real.sin θ) / (1 - c)
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; have _ := hb.2.2.2; positivity
  have hθ_le : θ ≤ K / 2 := by dsimp [θ]; nlinarith [Real.sin_le_one p]
  have hsinθ_le : Real.sin θ ≤ θ := sin_le_self_of_nonneg hθ_nn
  have hsinθ_nn : 0 ≤ Real.sin θ := by
    by_cases hθ0 : θ = 0
    · rw [hθ0, Real.sin_zero]
    · exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ_nn (Ne.symm hθ0))
        (by linarith [Real.pi_gt_three])).le
  have hdiff_le : θ - Real.sin θ ≤ K ^ 3 / 48 := by
    calc θ - Real.sin θ ≤ θ ^ 3 / 6 := sub_sin_le_cube_div_six hθ_nn
      _ ≤ (K / 2) ^ 3 / 6 := by gcongr
      _ = K ^ 3 / 48 := by ring
  have hE_nn : 0 ≤ E := by
    dsimp [E]; have _ : 0 ≤ θ - Real.sin θ := by linarith
    have _ : 0 ≤ θ + Real.sin θ := by linarith
    have _ : 0 < 1 - c := by linarith [hb.2.2.1]
    positivity
  have hE_le : E ≤ K ^ 4 / 24 := by
    dsimp [E]; rw [div_le_iff₀ (by linarith [hb.2.2.1] : 0 < 1 - c)]
    have hprod : 2 * (θ - Real.sin θ) * (θ + Real.sin θ) ≤ 2 * (K ^ 3 / 48) * K := by nlinarith
    have _ : 0 ≤ K ^ 4 / 24 := by positivity
    nlinarith [hb.2.2.1]
  refine ⟨E, hE_nn, hE_le, mul_left_cancel₀ h1mc_ne ?_⟩
  rw [← hcos3, hcos_rhs,
    show 2 * (Real.sin θ) ^ 2 = 2 * θ ^ 2 - 2 * (θ - Real.sin θ) * (θ + Real.sin θ) by ring,
    h2θ_sq]
  dsimp [E]; field_simp [h1mc_ne]

lemma tendsto_saddleU_zero : Tendsto saddleU (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hK0 : Tendsto (fun K : ℝ => K) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hK0
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with K hK
    exact (saddleU_bounds hK.1 hK.2).1.le
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with K hK
    obtain ⟨E, hE_nn, -, hsq⟩ := saddleU_sq_relation hK.1 hK.2
    have hu_lt1 := (saddleU_bounds hK.1 hK.2).2.1
    exact le_of_sq_le_sq (by nlinarith) hK.1.le

lemma tendsto_saddleU_div_K :
    Tendsto (fun K => saddleU K / K) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  have hK0 : Tendsto (fun K : ℝ => K) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun K => (saddleU K / K) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 4 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun K : ℝ => 1 / 4 - K ^ 2 / 24)
      (h := fun K : ℝ => 1 / 4 + (1 / 4) * saddleU K) ?_ ?_ ?_ ?_
    · have h := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub ((hK0.pow 2).div_const (24 : ℝ))
      simpa using h
    · simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).add
        (tendsto_saddleU_zero.const_mul (1 / 4 : ℝ))
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with K hK
      obtain ⟨E, -, hE_le, hrel⟩ := saddleU_sq_relation hK.1 hK.2
      have hu_pos := (saddleU_bounds hK.1 hK.2).1
      rw [div_pow, le_div_iff₀ (pow_pos hK.1 2)]; nlinarith
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with K hK
      obtain ⟨E, hE_nn, -, hrel⟩ := saddleU_sq_relation hK.1 hK.2
      rw [div_pow, div_le_iff₀ (pow_pos hK.1 2)]; nlinarith
  have hsqrt := (Real.continuous_sqrt.tendsto (1 / 4 : ℝ)).comp hsq
  rw [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with K hK
  exact Real.sqrt_sq (div_nonneg (saddleU_bounds hK.1 hK.2).1.le hK.1.le)

lemma tendsto_saddleU_second_order :
    Tendsto (fun K => (saddleU K - K / 2) / K ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 8 : ℝ)) := by
  have hK0 : Tendsto (fun K : ℝ => K) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hE_lim : Tendsto (fun K => ((saddleU K) ^ 2 - (K / 2) ^ 2 - (K ^ 2 / 4) * saddleU K) / K ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hK0.div_const (24 : ℝ))
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with K hK
    obtain ⟨E, hE_nn, hE_le, hrel⟩ := saddleU_sq_relation hK.1 hK.2
    rw [show (saddleU K) ^ 2 - (K / 2) ^ 2 - (K ^ 2 / 4) * saddleU K = -E by linarith,
      Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hE_nn,
      abs_of_pos (pow_pos hK.1 3), div_le_iff₀ (pow_pos hK.1 3)]
    nlinarith
  have hcomb : Tendsto
      (fun K => ((1 / 4 : ℝ) * (saddleU K / K) +
        (((saddleU K) ^ 2 - (K / 2) ^ 2 - (K ^ 2 / 4) * saddleU K) / K ^ 3)) /
        (saddleU K / K + 1 / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (((1 / 4 : ℝ) * (1 / 2) + 0) / (1 / 2 + 1 / 2))) :=
    ((tendsto_saddleU_div_K.const_mul (1 / 4 : ℝ)).add hE_lim).div
      (tendsto_saddleU_div_K.add tendsto_const_nhds) (by norm_num)
  rw [show ((1 / 4 : ℝ) * (1 / 2) + 0) / (1 / 2 + 1 / 2) = (1 / 8 : ℝ) by norm_num] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with K hK
  have hKne : K ≠ 0 := hK.1.ne'
  have hu_pos := (saddleU_bounds hK.1 hK.2).1
  have h2sum_ne : saddleU K * 2 + K ≠ 0 := by linarith [hK.1]
  have hdiv_ne : saddleU K / K + 1 / 2 ≠ 0 := by linarith [div_pos hu_pos hK.1]
  change ((1 / 4 : ℝ) * (saddleU K / K) +
      (((saddleU K) ^ 2 - (K / 2) ^ 2 - (K ^ 2 / 4) * saddleU K) / K ^ 3)) /
      (saddleU K / K + 1 / 2) = (saddleU K - K / 2) / K ^ 2
  field_simp [hKne, h2sum_ne, hdiv_ne]; ring

/-- Fundamental period-3 saddle trace asymptotic: `((saddleMat3 K).trace - 2) / K³ → 9 / 8`. -/
theorem tendsto_saddleMat3_trace_sub_two_div_cube :
    Tendsto (fun K => ((saddleMat3 K).trace - 2) / K ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (9 / 8 : ℝ)) := by
  have hK0 : Tendsto (fun K : ℝ => K) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsum := (((tendsto_saddleU_second_order.const_mul (3 : ℝ)).add tendsto_saddleU_div_K).add
    ((hK0.div_const (2 : ℝ)).mul (tendsto_saddleU_div_K.pow 2))).add
    (((tendsto_saddleU_zero.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2).const_mul (1 / 4 : ℝ))
  rw [show 3 * (1 / 8 : ℝ) + 1 / 2 + 0 / 2 * (1 / 2) ^ 2 + 1 / 4 * (0 - 1) ^ 2 = 9 / 8 by
    norm_num] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with K hK
  have hKne : K ≠ 0 := hK.1.ne'
  rw [saddleMat3_trace_sub_two K]
  change 3 * ((saddleU K - K / 2) / K ^ 2) + saddleU K / K +
      K / 2 * (saddleU K / K) ^ 2 + 1 / 4 * (saddleU K - 1) ^ 2 =
    (3 * K * (saddleU K - K / 2) + K ^ 2 * saddleU K +
      K ^ 2 / 2 * saddleU K ^ 2 + K ^ 3 / 4 * (saddleU K - 1) ^ 2) / K ^ 3
  field_simp [hKne]

/-- Hyperbolic multiplier `hSaddle K = log(Tr(M₃)/2 + √((Tr(M₃)/2)² - 1))` of the period-3 saddle. -/
noncomputable def hSaddle (K : ℝ) : ℝ :=
  let t := (saddleMat3 K).trace / 2
  Real.log (t + Real.sqrt (t ^ 2 - 1))

lemma eventually_saddleMat3_trace_gt_two :
    ∀ᶠ K in 𝓝[>] (0 : ℝ), 2 < (saddleMat3 K).trace := by
  filter_upwards [tendsto_saddleMat3_trace_sub_two_div_cube.eventually
    (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 9 / 8)), self_mem_nhdsWithin] with K hquot (hK0 : 0 < K)
  have hpos := (lt_div_iff₀ (pow_pos hK0 3)).mp hquot
  linarith [pow_pos hK0 3]

lemma hSaddle_pos_and_exp_eq_trace :
    ∀ᶠ K in 𝓝[>] (0 : ℝ),
      0 < hSaddle K ∧ Real.exp (hSaddle K) + Real.exp (-hSaddle K) = (saddleMat3 K).trace := by
  filter_upwards [eventually_saddleMat3_trace_gt_two] with K htr
  set t := (saddleMat3 K).trace / 2
  have ht1 : 1 < t := by dsimp [t]; linarith
  have hsq_pos : 0 < t ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr hsq_pos
  set lam := t + Real.sqrt (t ^ 2 - 1)
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  refine ⟨Real.log_pos (by linarith), ?_⟩
  change Real.exp (Real.log lam) + Real.exp (-Real.log lam) = (saddleMat3 K).trace
  rw [Real.exp_log hlam_pos, Real.exp_neg, Real.exp_log hlam_pos]
  have hprod : lam * (t - Real.sqrt (t ^ 2 - 1)) = 1 := by
    dsimp [lam]
    calc (t + Real.sqrt (t ^ 2 - 1)) * (t - Real.sqrt (t ^ 2 - 1))
        = t ^ 2 - (Real.sqrt (t ^ 2 - 1)) ^ 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt hsq_pos.le]; ring
  rw [inv_eq_of_mul_eq_one_right hprod]; dsimp [lam, t]; ring

lemma tendsto_hSaddle_zero : Tendsto hSaddle (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hK0 : Tendsto (fun K : ℝ => K) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have htr_sub : Tendsto (fun K => (saddleMat3 K).trace - 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul := tendsto_saddleMat3_trace_sub_two_div_cube.mul (hK0.pow 3)
    rw [show (9 / 8 : ℝ) * 0 ^ 3 = 0 by norm_num] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K (hK : 0 < K)
    exact div_mul_cancel₀ _ (pow_ne_zero 3 hK.ne')
  have ht : Tendsto (fun K => (saddleMat3 K).trace / 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (htr_sub.add (tendsto_const_nhds (x := (2 : ℝ)))).div_const (2 : ℝ)
    rw [show (0 + 2 : ℝ) / 2 = 1 by norm_num] at h
    exact h.congr fun _ => by ring
  have hlam : Tendsto
      (fun K => (saddleMat3 K).trace / 2 + Real.sqrt (((saddleMat3 K).trace / 2) ^ 2 - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hsq : Tendsto (fun K => ((saddleMat3 K).trace / 2) ^ 2 - 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (ht.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using ht.add ((Real.continuous_sqrt.tendsto 0).comp hsq)
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hlam
  rw [Real.log_one] at hlog
  exact hlog.congr fun _ => rfl

/-- Asymptotic equivalence `hSaddle K / (3 * (K³ / 8)^{1/2}) → 1` as `K → 0⁺`. -/
theorem tendsto_hSaddle_div_scale :
    Tendsto (fun K => hSaddle K / (3 * (K ^ 3 / 8) ^ ((1 : ℝ) / 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hexp_pos : HasDerivAt (fun x : ℝ => Real.exp (x / 2)) (1 / 2) 0 := by
    have hi : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
    convert hi.exp using 1; norm_num [Real.exp_zero]
  have hexp_neg : HasDerivAt (fun x : ℝ => Real.exp (-x / 2)) (-(1 / 2 : ℝ)) 0 := by
    have hi : HasDerivAt (fun x : ℝ => -x / 2) (-(1 / 2 : ℝ)) 0 := by
      simpa [neg_div] using ((hasDerivAt_id (0 : ℝ)).neg).div_const (2 : ℝ)
    convert hi.exp using 1; norm_num [Real.exp_zero]
  have hsinh_deriv : HasDerivAt (fun x : ℝ => Real.exp (x / 2) - Real.exp (-x / 2)) 1 0 := by
    convert hexp_pos.sub hexp_neg using 1; norm_num
  have hslope : Tendsto (fun x : ℝ => (Real.exp (x / 2) - Real.exp (-x / 2)) / x)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hs0 : Tendsto (fun x : ℝ => x⁻¹ * (Real.exp (x / 2) - Real.exp (-x / 2)))
        (𝓝[≠] (0 : ℝ)) (𝓝 1) := by simpa using hsinh_deriv.tendsto_slope_zero
    exact hs0.congr fun x => (div_eq_inv_mul _ _).symm
  have hh_nhds : Tendsto hSaddle (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within hSaddle
      tendsto_hSaddle_zero (hSaddle_pos_and_exp_eq_trace.mono fun _ h => h.1.ne')
  have hratio1 : Tendsto (fun K => hSaddle K / Real.sqrt ((saddleMat3 K).trace - 2))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hinv := (hslope.comp hh_nhds).inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [hSaddle_pos_and_exp_eq_trace] with K ⟨hh_pos, htr_eq⟩
    dsimp [Function.comp]
    have hsq : (saddleMat3 K).trace - 2 =
        (Real.exp (hSaddle K / 2) - Real.exp (-hSaddle K / 2)) ^ 2 := by
      rw [← htr_eq]
      have he1 : Real.exp (hSaddle K / 2) ^ 2 = Real.exp (hSaddle K) := by
        rw [sq, ← Real.exp_add]; ring_nf
      have he2 : Real.exp (-hSaddle K / 2) ^ 2 = Real.exp (-hSaddle K) := by
        rw [sq, ← Real.exp_add]; ring_nf
      have he12 : Real.exp (hSaddle K / 2) * Real.exp (-hSaddle K / 2) = 1 := by
        rw [← Real.exp_add, show hSaddle K / 2 + -hSaddle K / 2 = 0 by ring, Real.exp_zero]
      linarith
    have hdiff_pos : 0 ≤ Real.exp (hSaddle K / 2) - Real.exp (-hSaddle K / 2) := by
      linarith [Real.exp_lt_exp.mpr (by linarith : -hSaddle K / 2 < hSaddle K / 2)]
    rw [hsq, Real.sqrt_sq hdiff_pos, inv_div]
  have hratio2 : Tendsto
      (fun K => Real.sqrt ((saddleMat3 K).trace - 2) / (3 * (K ^ 3 / 8) ^ ((1 : ℝ) / 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hquot := tendsto_saddleMat3_trace_sub_two_div_cube.div_const (9 / 8 : ℝ)
    rw [div_self (by norm_num)] at hquot
    have hsqrt_q := (Real.continuous_sqrt.tendsto 1).comp hquot
    rw [Real.sqrt_one] at hsqrt_q
    refine hsqrt_q.congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_saddleMat3_trace_gt_two] with K (hK : 0 < K) htr
    dsimp [Function.comp]
    rw [← Real.sqrt_eq_rpow]
    have h9 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hden : 3 * Real.sqrt (K ^ 3 / 8) = Real.sqrt ((9 / 8 : ℝ) * K ^ 3) := by
      rw [h9, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]; congr 1; ring
    rw [hden, ← Real.sqrt_div (by linarith : 0 ≤ (saddleMat3 K).trace - 2)]
    congr 1; field_simp [hK.ne']
  have hprod := hratio1.mul hratio2
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_saddleMat3_trace_gt_two] with K htr
  field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < (saddleMat3 K).trace - 2)).ne']

/-! ## 5. Symplectic hyperbolic eigenbasis for `SL(2, ℝ)` saddle matrices -/

/-- Any `M : Matrix (Fin 2) (Fin 2) ℝ` with `M.det = 1` and `M.trace = e^h + e^{-h}` (`h > 0`)
admits an `SL(2, ℝ)` basis `(e_u, e_s)` (`det2Vec e_u e_s = 1`) with
`M e_u = e^h e_u` and `M e_s = e^{-h} e_s`. -/
theorem exists_hyperbolic_symplectic_basis (M : Matrix (Fin 2) (Fin 2) ℝ) {h : ℝ}
    (hh : 0 < h) (hdet : M.det = 1) (htr : M.trace = Real.exp h + Real.exp (-h)) :
    ∃ e_u e_s : ℝ × ℝ,
      det2Vec e_u e_s = 1 ∧
      matApp2 M e_u = (Real.exp h * e_u.1, Real.exp h * e_u.2) ∧
      matApp2 M e_s = (Real.exp (-h) * e_s.1, Real.exp (-h) * e_s.2) := by
  set lu := Real.exp h; set ls := Real.exp (-h)
  have hprod_l : lu * ls = 1 := by
    dsimp [lu, ls]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hne_l : lu ≠ ls := (Real.exp_lt_exp.mpr (by linarith : -h < h)).ne'
  have hdet_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = lu * ls := by
    rw [hprod_l, ← hdet]; simp [Matrix.det_fin_two]
  have htr_eq : M 0 0 + M 1 1 = lu + ls := by rw [← htr]; simp [Matrix.trace_fin_two]
  have hex_eig : ∀ (l₁ l₂ : ℝ), l₁ ≠ l₂ → l₁ + l₂ = M 0 0 + M 1 1 →
      l₁ * l₂ = M 0 0 * M 1 1 - M 0 1 * M 1 0 →
      ∃ v : ℝ × ℝ, v ≠ (0, 0) ∧ matApp2 M v = (l₁ * v.1, l₁ * v.2) := by
    intro l₁ l₂ hne hsum hmul
    let b00 := M 0 0 - l₂; let b10 := M 1 0; let b01 := M 0 1; let b11 := M 1 1 - l₂
    have hnot0 : ¬ (b00 = 0 ∧ b10 = 0 ∧ b01 = 0 ∧ b11 = 0) := by
      rintro ⟨h00, -, -, h11⟩
      exact hne (by linarith)
    by_cases hc0 : b00 ≠ 0 ∨ b10 ≠ 0
    · refine ⟨(b00, b10), fun hzero => hc0.elim (fun h => h (congrArg Prod.fst hzero))
        (fun h => h (congrArg Prod.snd hzero)), ?_⟩
      dsimp [matApp2, b00, b10]; ext <;> dsimp
      · linear_combination -M 0 0 * hsum + hmul
      · linear_combination -M 1 0 * hsum
    · push Not at hc0
      have hc1 : b01 ≠ 0 ∨ b11 ≠ 0 := by
        by_contra hc1'; push Not at hc1'; exact hnot0 ⟨hc0.1, hc0.2, hc1'.1, hc1'.2⟩
      refine ⟨(b01, b11), fun hzero => hc1.elim (fun h => h (congrArg Prod.fst hzero))
        (fun h => h (congrArg Prod.snd hzero)), ?_⟩
      dsimp [matApp2, b01, b11]; ext <;> dsimp
      · linear_combination -M 0 1 * hsum
      · linear_combination -M 1 1 * hsum + hmul
  obtain ⟨u0, hu0_ne, hu0_eig⟩ := hex_eig lu ls hne_l htr_eq.symm hdet_eq.symm
  obtain ⟨s0, hs0_ne, hs0_eig⟩ := hex_eig ls lu hne_l.symm (by linarith) (by linarith)
  have hu1 := congrArg Prod.fst hu0_eig; have hu2 := congrArg Prod.snd hu0_eig
  have hs1 := congrArg Prod.fst hs0_eig; have hs2 := congrArg Prod.snd hs0_eig
  dsimp [matApp2] at hu1 hu2 hs1 hs2
  have hdet_ne : det2Vec u0 s0 ≠ 0 := by
    intro hd0; dsimp [det2Vec] at hd0
    have hgap : lu - ls ≠ 0 := sub_ne_zero.mpr hne_l
    have hp11 : u0.1 * s0.1 = 0 := mul_left_cancel₀ hgap
      (by linear_combination -s0.1 * hu1 + u0.1 * hs1 - M 0 1 * hd0)
    have hp12 : u0.1 * s0.2 = 0 := mul_left_cancel₀ hgap
      (by linear_combination -s0.2 * hu1 + u0.2 * hs1 + (M 0 0 - ls) * hd0)
    have hp21 : u0.2 * s0.1 = 0 := by linarith
    have hp22 : u0.2 * s0.2 = 0 := mul_left_cancel₀ hgap
      (by linear_combination -s0.2 * hu2 + u0.2 * hs2 + M 1 0 * hd0)
    have hsq : (u0.1 ^ 2 + u0.2 ^ 2) * (s0.1 ^ 2 + s0.2 ^ 2) = 0 := by
      calc (u0.1 ^ 2 + u0.2 ^ 2) * (s0.1 ^ 2 + s0.2 ^ 2)
          = (u0.1 * s0.1) ^ 2 + (u0.1 * s0.2) ^ 2 + (u0.2 * s0.1) ^ 2 + (u0.2 * s0.2) ^ 2 := by ring
        _ = 0 := by rw [hp11, hp12, hp21, hp22]; ring
    rcases mul_eq_zero.mp hsq with hu0_sq | hs0_sq
    · exact hu0_ne (by ext <;> nlinarith [sq_nonneg u0.1, sq_nonneg u0.2])
    · exact hs0_ne (by ext <;> nlinarith [sq_nonneg s0.1, sq_nonneg s0.2])
  let d := det2Vec u0 s0
  have hd_self : (u0.1 / d) * s0.2 - (u0.2 / d) * s0.1 = 1 := by
    calc (u0.1 / d) * s0.2 - (u0.2 / d) * s0.1 = (u0.1 * s0.2 - u0.2 * s0.1) / d := by ring
      _ = 1 := div_self hdet_ne
  refine ⟨(u0.1 / d, u0.2 / d), s0, hd_self, ?_, hs0_eig⟩
  dsimp [matApp2]; ext <;> dsimp
  · calc M 0 0 * (u0.1 / d) + M 0 1 * (u0.2 / d) = (M 0 0 * u0.1 + M 0 1 * u0.2) / d := by ring
      _ = lu * (u0.1 / d) := by rw [hu1]; ring
  · calc M 1 0 * (u0.1 / d) + M 1 1 * (u0.2 / d) = (M 1 0 * u0.1 + M 1 1 * u0.2) / d := by ring
      _ = lu * (u0.2 / d) := by rw [hu2]; ring

end R01
end Splitting
end SmallParameterStandardMap
