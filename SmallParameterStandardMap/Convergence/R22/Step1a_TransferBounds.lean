module

public import SmallParameterStandardMap.Convergence.R21
public import SmallParameterStandardMap.Convergence.R22.Step0a_FramesAndSecant
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

/-!
# R22 Step 1a: `transferMat` Groupoid, `eucOpNorm` & Height-Frame Transfer Bounds

Establishes the deterministic height-frame transfer estimates for `R22` (`30f2d9e1504c6aea`,
eq. (1) & L46–58) and `R21` (`1320a7e0dcfc846c`, eq. (8)):
1. Groupoid and Euclidean operator norm identities for `transferMat` along consistent orbits
   (`IsConsistentSectionOrbit`), including `eucOpNorm_returnDeriv_le_stepBound` and
   `abs_sub_height_le_log_eucOpNorm`.
2. Sharp moving-frame transfer bound (`R21` eq. (8) / `R22` eq. (1)):
   `eucOpNorm (transferMat DR orb i j) ≤ C_tr * (2 + |m|) ^ C_tr * exp (H i + H j - 2 * m)`
   and adjacent height bound `|H (t + 1) - H t| ≤ C_adj * log (2 + |H t|)` uniformly across all
   three offsets `x`, `X`, and `β₀ = x / 6`.
-/

namespace SmallParameterStandardMap.R22.Step1

open Set Real
open scoped BigOperators Matrix Classical

/-! ## 1. `transferMat` Groupoid Identities & `eucOpNorm` Bounds -/

lemma eucOpNorm_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ eucOpNorm M :=
  norm_nonneg _

lemma forwardTransfer_det {α : Type*} {M : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} (hdet : ∀ t : ℤ, (M (orb t)).det = 1) (i : ℤ) :
    ∀ n : ℕ, (forwardTransfer M orb i n).det = 1
  | 0 => by simp [forwardTransfer]
  | n + 1 => by
    rw [forwardTransfer, Matrix.det_mul, hdet, forwardTransfer_det hdet i n, one_mul]

lemma forwardTransfer_add {α : Type*} (M : α → Matrix (Fin 2) (Fin 2) ℝ)
    (orb : ℤ → α) (i : ℤ) (a : ℕ) :
    ∀ b : ℕ, forwardTransfer M orb i (a + b) =
      forwardTransfer M orb (i + a) b * forwardTransfer M orb i a
  | 0 => by simp [forwardTransfer]
  | b + 1 => by
    rw [← Nat.add_assoc, forwardTransfer, forwardTransfer_add M orb i a b, forwardTransfer,
      Matrix.mul_assoc, show i + ((a + b : ℕ) : ℤ) = i + (a : ℤ) + (b : ℤ) by push_cast; ring]

lemma transferMat_self {α : Type*} (M : α → Matrix (Fin 2) (Fin 2) ℝ)
    (orb : ℤ → α) (i : ℤ) :
    transferMat M orb i i = 1 := by
  simp [transferMat, forwardTransfer]

lemma transferMat_det {α : Type*} {M : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} (hdet : ∀ t : ℤ, (M (orb t)).det = 1) (i j : ℤ) :
    (transferMat M orb i j).det = 1 := by
  unfold transferMat
  split_ifs with h
  · exact forwardTransfer_det hdet i _
  · rw [Matrix.det_nonsing_inv, forwardTransfer_det hdet j _, Ring.inverse_one]

lemma transferMat_inv {α : Type*} {M : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} (hdet : ∀ t : ℤ, (M (orb t)).det = 1) (i j : ℤ) :
    (transferMat M orb i j)⁻¹ = transferMat M orb j i := by
  unfold transferMat
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_left_iff.mpr (fun h => absurd hij.le h),
      ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hij))]
  · simp [forwardTransfer]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hji)),
      ite_eq_left_iff.mpr (fun h => absurd hji.le h)]
    have hu : IsUnit (forwardTransfer M orb j (i - j).toNat).det := by
      rw [forwardTransfer_det hdet]; exact isUnit_one
    exact Matrix.nonsing_inv_nonsing_inv _ hu

lemma transferMat_comp {α : Type*} {M : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} (hdet : ∀ t : ℤ, (M (orb t)).det = 1) (i j k : ℤ) :
    transferMat M orb j k * transferMat M orb i j = transferMat M orb i k := by
  have hfwd : ∀ a b c : ℤ, a ≤ b → b ≤ c →
      transferMat M orb b c * transferMat M orb a b = transferMat M orb a c := by
    intro a b c hab hbc
    have hac : a ≤ c := le_trans hab hbc
    simp only [transferMat, hab, hbc, hac, ↓reduceIte]
    have hsum : (b - a).toNat + (c - b).toNat = (c - a).toNat := by omega
    have hba : a + ((b - a).toNat : ℤ) = b := by omega
    rw [← hsum, forwardTransfer_add, hba]
  have hinv_mul : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A.det = 1 → B.det = 1 →
      (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
    intro A B hA hB
    exact Matrix.mul_inv_rev A B
  rcases le_total i j with hij | hji <;> rcases le_total j k with hjk | hkj
  · exact hfwd i j k hij hjk
  · rcases le_total i k with hik | hki
    · rw [← transferMat_inv hdet k j, ← hfwd i k j hik hkj, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (by rw [transferMat_det hdet]; exact isUnit_one), Matrix.one_mul]
    · rw [← transferMat_inv hdet k j, ← transferMat_inv hdet k i, ← hfwd k i j hki hij,
        hinv_mul _ _ (transferMat_det hdet i j) (transferMat_det hdet k i), Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (by rw [transferMat_det hdet]; exact isUnit_one), Matrix.mul_one]
  · rcases le_total i k with hik | hki
    · rw [← transferMat_inv hdet j i, ← hfwd j i k hji hik, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (by rw [transferMat_det hdet]; exact isUnit_one), Matrix.mul_one]
    · rw [← transferMat_inv hdet j i, ← transferMat_inv hdet k i, ← hfwd j k i hjk hki,
        hinv_mul _ _ (transferMat_det hdet k i) (transferMat_det hdet j k), ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (by rw [transferMat_det hdet]; exact isUnit_one), Matrix.one_mul]
  · rw [← transferMat_inv hdet k j, ← transferMat_inv hdet j i, ← transferMat_inv hdet k i,
      ← hfwd k j i hkj hji, hinv_mul _ _ (transferMat_det hdet j i) (transferMat_det hdet k j)]

lemma transferMat_step_fwd {α : Type*} (M : α → Matrix (Fin 2) (Fin 2) ℝ)
    (orb : ℤ → α) (t : ℤ) :
    transferMat M orb t (t + 1) = M (orb t) := by
  have hle : t ≤ t + 1 := by omega
  simp [transferMat, hle, forwardTransfer]

lemma transferMat_step_bwd {α : Type*} {M : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} (hdet : ∀ t : ℤ, (M (orb t)).det = 1) (t : ℤ) :
    transferMat M orb (t + 1) t = (M (orb t))⁻¹ := by
  rw [← transferMat_inv hdet t (t + 1), transferMat_step_fwd]

lemma normSq2_matApp_le_eucOpNorm (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    normSq2 (matApp M v) ≤ (eucOpNorm M) ^ 2 * normSq2 v := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[v.1, v.2]
  have hx : ‖x‖ ^ 2 = normSq2 v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two, normSq2]
  have hMx : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x‖ ^ 2 =
      normSq2 (matApp M v) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, Fin.sum_univ_two, normSq2, matApp, Matrix.toEuclideanLin]
  have hle := ContinuousLinearMap.le_opNorm
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x
  rw [← hMx, ← hx, eucOpNorm]
  have hsq : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x‖ ^ 2 ≤
      (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rwa [mul_pow] at hsq

lemma norm2_matApp_le_eucOpNorm (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    norm2 (matApp M v) ≤ eucOpNorm M * norm2 v := by
  calc norm2 (matApp M v) = Real.sqrt (normSq2 (matApp M v)) := rfl
    _ ≤ Real.sqrt ((eucOpNorm M) ^ 2 * normSq2 v) :=
      Real.sqrt_le_sqrt (normSq2_matApp_le_eucOpNorm M v)
    _ = eucOpNorm M * norm2 v := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (eucOpNorm_nonneg M)]; rfl

lemma eucOpNorm_le_of_norm2_le (M : Matrix (Fin 2) (Fin 2) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v : ℝ × ℝ, norm2 (matApp M v) ≤ K * norm2 v) :
    eucOpNorm M ≤ K := by
  unfold eucOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  let v : ℝ × ℝ := (x 0, x 1)
  have hx : ‖x‖ = norm2 v := by
    rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq]
    simp [v, Fin.sum_univ_two, norm2, normSq2]
  have hMx : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x‖ = norm2 (matApp M v) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [v, Fin.sum_univ_two, norm2, normSq2, matApp, Matrix.toEuclideanLin]
  rw [hMx, hx]; exact h v

lemma eucOpNorm_mul_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    eucOpNorm (A * B) ≤ eucOpNorm A * eucOpNorm B := by
  refine eucOpNorm_le_of_norm2_le (A * B) (mul_nonneg (eucOpNorm_nonneg A) (eucOpNorm_nonneg B)) fun v => ?_
  rw [matApp_mul]
  calc norm2 (matApp A (matApp B v)) ≤ eucOpNorm A * norm2 (matApp B v) :=
        norm2_matApp_le_eucOpNorm A _
    _ ≤ eucOpNorm A * (eucOpNorm B * norm2 v) :=
        mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm B v) (eucOpNorm_nonneg A)
    _ = (eucOpNorm A * eucOpNorm B) * norm2 v := by ring

lemma eucOpNorm_det_one_inv_le (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det = 1) :
    eucOpNorm M⁻¹ ≤ Real.sqrt 2 * eucOpNorm M := by
  have hM0 : 0 ≤ eucOpNorm M := eucOpNorm_nonneg M
  have hcol0 : (M 0 0) ^ 2 + (M 1 0) ^ 2 ≤ (eucOpNorm M) ^ 2 := by
    simpa [matApp, normSq2] using normSq2_matApp_le_eucOpNorm M (1, 0)
  have hcol1 : (M 0 1) ^ 2 + (M 1 1) ^ 2 ≤ (eucOpNorm M) ^ 2 := by
    simpa [matApp, normSq2] using normSq2_matApp_le_eucOpNorm M (0, 1)
  have hinv : M⁻¹ = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  refine eucOpNorm_le_of_norm2_le M⁻¹ (mul_nonneg (Real.sqrt_nonneg _) hM0) fun v => ?_
  have hsq : normSq2 (matApp M⁻¹ v) ≤ (Real.sqrt 2 * eucOpNorm M) ^ 2 * normSq2 v := by
    rw [hinv, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [matApp, normSq2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hcs1 : (M 1 1 * v.1 + -M 0 1 * v.2) ^ 2 ≤ ((M 1 1) ^ 2 + (M 0 1) ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
      nlinarith [sq_nonneg (M 1 1 * v.2 + M 0 1 * v.1)]
    have hcs2 : (-M 1 0 * v.1 + M 0 0 * v.2) ^ 2 ≤ ((M 1 0) ^ 2 + (M 0 0) ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
      nlinarith [sq_nonneg (M 1 0 * v.2 + M 0 0 * v.1)]
    nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  calc norm2 (matApp M⁻¹ v) = Real.sqrt (normSq2 (matApp M⁻¹ v)) := rfl
    _ ≤ Real.sqrt ((Real.sqrt 2 * eucOpNorm M) ^ 2 * normSq2 v) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * eucOpNorm M * norm2 v := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hM0)]; rfl

lemma eucOpNorm_returnDeriv_le_stepBound {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k orb h e) (t : ℤ) :
    eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ Real.sqrt 2 * (F.sec k).stepBound (orb t) := by
  rcases hcons.2 t with ⟨_, _, _, _, _, _, hBz_ge, _, _, germFwd, _, _, _, _, _, _, _, _, hfd_bd, hfd_lin, _⟩
  set Bz := (F.sec k).stepBound (orb t)
  have hBz_pos : 0 < Bz := by linarith
  have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 } := by
    change ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 < Bz⁻¹ ^ 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    positivity
  have hnorm0 : ‖fderiv ℂ germFwd (0, 0)‖ ≤ Bz := (hfd_bd (0, 0) h0_mem).1
  refine eucOpNorm_le_of_norm2_le _ (by positivity) fun v => ?_
  have hlin := hfd_lin v.1 v.2
  set w := matApp ((F.sec k).returnDeriv (orb t)) v
  have hle := ContinuousLinearMap.le_opNorm (fderiv ℂ germFwd (0, 0)) ((v.1 : ℂ), (v.2 : ℂ))
  rw [hlin] at hle
  have hmax_w : max |w.1| |w.2| ≤ Bz * max |v.1| |v.2| := by
    have hlhs : ‖((w.1 : ℂ), (w.2 : ℂ))‖ = max |w.1| |w.2| := by
      simp [Prod.norm_def, Complex.norm_real]
    have hrhs : ‖((v.1 : ℂ), (v.2 : ℂ))‖ = max |v.1| |v.2| := by
      simp [Prod.norm_def, Complex.norm_real]
    rw [hlhs, hrhs] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_right hnorm0 (le_trans (abs_nonneg v.1) (le_max_left _ _)))
  have hv_le : max |v.1| |v.2| ≤ norm2 v := by
    apply max_le
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith)
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith)
  have hw_le : norm2 w ≤ Real.sqrt 2 * max |w.1| |w.2| := by
    have hsq : normSq2 w ≤ 2 * (max |w.1| |w.2|) ^ 2 := by
      unfold normSq2
      have h1 : w.1 ^ 2 ≤ (max |w.1| |w.2|) ^ 2 := by
        rw [← sq_abs w.1]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      have h2 : w.2 ^ 2 ≤ (max |w.1| |w.2|) ^ 2 := by
        rw [← sq_abs w.2]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      linarith
    calc norm2 w = Real.sqrt (normSq2 w) := rfl
      _ ≤ Real.sqrt (2 * (max |w.1| |w.2|) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * max |w.1| |w.2| := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_trans (abs_nonneg w.1) (le_max_left _ _))]
  calc norm2 w ≤ Real.sqrt 2 * max |w.1| |w.2| := hw_le
    _ ≤ Real.sqrt 2 * (Bz * max |v.1| |v.2|) :=
      mul_le_mul_of_nonneg_left hmax_w (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * (Bz * norm2 v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_le (by linarith)) (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * Bz * norm2 v := by ring

lemma transferMat_unit_vec {α : Type*} {M : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hdet : ∀ t : ℤ, (M (orb t)).det = 1)
    (htrans : ∀ t : ℤ, matApp (M (orb t)) (e t) = Real.exp (h (t + 1) - h t) • e (t + 1))
    (i j : ℤ) :
    matApp (transferMat M orb i j) (e i) = Real.exp (h j - h i) • e j := by
  have hfwd : ∀ (a : ℤ) (n : ℕ),
      matApp (forwardTransfer M orb a n) (e a) = Real.exp (h (a + n) - h a) • e (a + n) := by
    intro a n
    induction n with
    | zero => simp [forwardTransfer, matApp]
    | succ n ih =>
      rw [forwardTransfer, matApp_mul, ih, matApp_smul, htrans,
        smul_smul, ← Real.exp_add]
      have hidx : a + (n : ℤ) + 1 = a + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hidx]; congr 2; ring
  unfold transferMat
  split_ifs with hij
  · have h1 := hfwd i (j - i).toNat
    have heq : i + ((j - i).toNat : ℤ) = j := by omega
    rw [heq] at h1; exact h1
  · have h1 := hfwd j (i - j).toNat
    have heq : j + ((i - j).toNat : ℤ) = i := by omega
    rw [heq] at h1
    set F := forwardTransfer M orb j (i - j).toNat
    have hu : IsUnit F.det := by rw [forwardTransfer_det hdet]; exact isUnit_one
    have h2 : matApp F⁻¹ (matApp F (e j)) = e j := matApp_inv_cancel_left hu (e j)
    rw [h1, matApp_smul] at h2
    calc matApp F⁻¹ (e i) = Real.exp (h j - h i) • (Real.exp (h i - h j) • matApp F⁻¹ (e i)) := by
          rw [smul_smul, ← Real.exp_add, show (h j - h i) + (h i - h j) = 0 by ring,
            Real.exp_zero, one_smul]
      _ = Real.exp (h j - h i) • e j := by rw [h2]

private lemma norm2_smul_unit {c : ℝ} {v : ℝ × ℝ} (hc : 0 ≤ c) (hv : norm2 v = 1) :
    norm2 (c • v) = c := by
  have hv_sq : normSq2 v = 1 := by
    have := congrArg (· ^ 2) hv; rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
  change Real.sqrt ((c * v.1) ^ 2 + (c * v.2) ^ 2) = c
  rw [show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * normSq2 v by unfold normSq2; ring,
    hv_sq, mul_one, Real.sqrt_sq hc]

lemma abs_sub_height_le_log_eucOpNorm {A : Matrix (Fin 2) (Fin 2) ℝ} {e₁ e₂ : ℝ × ℝ} {Δ₁ Δ₂ : ℝ}
    (hdet : A.det = 1) (he₁ : norm2 e₁ = 1) (he₂ : norm2 e₂ = 1)
    (htrans : matApp A e₁ = Real.exp (Δ₂ - Δ₁) • e₂) :
    |Δ₂ - Δ₁| ≤ Real.log (Real.sqrt 2 * eucOpNorm A) := by
  have hfwd : Real.exp (Δ₂ - Δ₁) ≤ eucOpNorm A := by
    have h1 := norm2_matApp_le_eucOpNorm A e₁
    rwa [htrans, he₁, mul_one, norm2_smul_unit (Real.exp_pos _).le he₂] at h1
  have hnorm_pos : 0 < eucOpNorm A := lt_of_lt_of_le (Real.exp_pos _) hfwd
  have hbwd : Real.exp (Δ₁ - Δ₂) ≤ Real.sqrt 2 * eucOpNorm A := by
    have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
    have hinv_e : matApp A⁻¹ e₂ = Real.exp (Δ₁ - Δ₂) • e₁ := by
      have h1 : matApp A⁻¹ (matApp A e₁) = e₁ := matApp_inv_cancel_left hu e₁
      rw [htrans, matApp_smul] at h1
      calc matApp A⁻¹ e₂ = Real.exp (Δ₁ - Δ₂) • (Real.exp (Δ₂ - Δ₁) • matApp A⁻¹ e₂) := by
            rw [smul_smul, ← Real.exp_add, show (Δ₁ - Δ₂) + (Δ₂ - Δ₁) = 0 by ring,
              Real.exp_zero, one_smul]
        _ = Real.exp (Δ₁ - Δ₂) • e₁ := by rw [h1]
    have h1 := norm2_matApp_le_eucOpNorm A⁻¹ e₂
    rw [hinv_e, he₂, mul_one, norm2_smul_unit (Real.exp_pos _).le he₁] at h1
    exact le_trans h1 (eucOpNorm_det_one_inv_le A hdet)
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [abs_le]
  constructor
  · have h1 := Real.log_le_log (Real.exp_pos (Δ₁ - Δ₂)) hbwd
    rw [Real.log_exp] at h1; linarith
  · have h1 := Real.log_le_log (Real.exp_pos (Δ₂ - Δ₁))
      (le_trans hfwd (le_mul_of_one_le_left hnorm_pos.le hsqrt2_ge))
    rwa [Real.log_exp] at h1

/-! ## 2. Sharp Height-Frame Transfer Bound (`R21` eq. (8) / `R22` eq. (1)) -/

/-- Exact operator norm bound for `heightFrame e₂ Δ₂ * upperUnipot S * (heightFrame e₁ Δ₁)⁻¹`
in orthonormal bases `(e₁, e₁^⊥)` and `(e₂, e₂^⊥)`. -/
lemma eucOpNorm_heightFrame_upperUnipot_conj {e₁ e₂ : ℝ × ℝ} {Δ₁ Δ₂ S : ℝ}
    (he₁ : normSq2 e₁ = 1) (he₂ : normSq2 e₂ = 1) :
    eucOpNorm (heightFrame e₂ Δ₂ * upperUnipot S * (heightFrame e₁ Δ₁)⁻¹) ≤
      Real.exp (Δ₂ - Δ₁) + Real.exp (Δ₁ - Δ₂) + |S| * Real.exp (Δ₁ + Δ₂) := by
  set M := heightFrame e₂ Δ₂ * upperUnipot S * (heightFrame e₁ Δ₁)⁻¹
  have hinv : (heightFrame e₁ Δ₁)⁻¹ =
      !![Real.exp (-Δ₁) * e₁.1, Real.exp (-Δ₁) * e₁.2;
         Real.exp Δ₁ * (-e₁.2), Real.exp Δ₁ * e₁.1] := by
    rw [Matrix.inv_def, heightFrame_det he₁ Δ₁, Ring.inverse_one, one_smul,
      Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [heightFrame]
  refine eucOpNorm_le_of_norm2_le M (by positivity) fun v => ?_
  set c₁ := e₁.1 * v.1 + e₁.2 * v.2
  set c₂ := -e₁.2 * v.1 + e₁.1 * v.2
  have hcsq : c₁ ^ 2 + c₂ ^ 2 = normSq2 v := by
    dsimp [c₁, c₂, normSq2]; have hsq : e₁.1 ^ 2 + e₁.2 ^ 2 = 1 := he₁; nlinarith
  set a₁ := Real.exp (Δ₂ - Δ₁) * c₁ + S * Real.exp (Δ₁ + Δ₂) * c₂
  set a₂ := Real.exp (Δ₁ - Δ₂) * c₂
  have hMv : matApp M v = a₁ • e₂ + a₂ • rot90 e₂ := by
    have h1 : Real.exp Δ₂ * Real.exp (-Δ₁) = Real.exp (Δ₂ - Δ₁) := by rw [← Real.exp_add, sub_eq_add_neg]
    have h2 : Real.exp Δ₂ * Real.exp Δ₁ = Real.exp (Δ₁ + Δ₂) := by rw [← Real.exp_add, add_comm]
    have h3 : Real.exp (-Δ₂) * Real.exp Δ₁ = Real.exp (Δ₁ - Δ₂) := by rw [← Real.exp_add]; congr 1; ring
    apply Prod.ext
    · change (M 0 0 * v.1 + M 0 1 * v.2) = a₁ * e₂.1 + a₂ * (-e₂.2)
      dsimp only [M]; rw [hinv]
      simp only [heightFrame, upperUnipot, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [a₁, a₂, c₁, c₂]; rw [← h1, ← h2, ← h3]; ring
    · change (M 1 0 * v.1 + M 1 1 * v.2) = a₁ * e₂.2 + a₂ * e₂.1
      dsimp only [M]; rw [hinv]
      simp only [heightFrame, upperUnipot, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [a₁, a₂, c₁, c₂]; rw [← h1, ← h2, ← h3]; ring
  have hnorm_Mv : normSq2 (matApp M v) = a₁ ^ 2 + a₂ ^ 2 := by
    rw [hMv]
    change (a₁ * e₂.1 + a₂ * (-e₂.2)) ^ 2 + (a₁ * e₂.2 + a₂ * e₂.1) ^ 2 = a₁ ^ 2 + a₂ ^ 2
    have hsq : e₂.1 ^ 2 + e₂.2 ^ 2 = 1 := he₂; nlinarith
  have hc1_le : |c₁| ≤ norm2 v := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c₂])
  have hc2_le : |c₂| ≤ norm2 v := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c₁])
  have ha1 : |a₁| ≤ (Real.exp (Δ₂ - Δ₁) + |S| * Real.exp (Δ₁ + Δ₂)) * norm2 v := by
    calc |a₁| ≤ |Real.exp (Δ₂ - Δ₁) * c₁| + |S * Real.exp (Δ₁ + Δ₂) * c₂| := abs_add_le _ _
      _ = Real.exp (Δ₂ - Δ₁) * |c₁| + |S| * Real.exp (Δ₁ + Δ₂) * |c₂| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (Δ₂ - Δ₁) * norm2 v + |S| * Real.exp (Δ₁ + Δ₂) * norm2 v := by gcongr
      _ = (Real.exp (Δ₂ - Δ₁) + |S| * Real.exp (Δ₁ + Δ₂)) * norm2 v := by ring
  have ha2 : |a₂| ≤ Real.exp (Δ₁ - Δ₂) * norm2 v := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hc2_le (Real.exp_pos _).le
  have htri : norm2 (matApp M v) ≤ |a₁| + |a₂| := by
    rw [norm2, hnorm_Mv]
    calc Real.sqrt (a₁ ^ 2 + a₂ ^ 2) ≤ Real.sqrt ((|a₁| + |a₂|) ^ 2) := by
          apply Real.sqrt_le_sqrt; simp only [add_sq, sq_abs]; nlinarith [abs_nonneg a₁, abs_nonneg a₂]
      _ = |a₁| + |a₂| := Real.sqrt_sq (by positivity)
  linarith

/-- Uniform finite-sum bound for `∑_{k < N} (k + 2)^p * e^{-2 k}`. -/
private lemma sum_poly_exp_neg_two_le (p N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-2 * (k : ℝ)) ≤
      (p.factorial : ℝ) * 4 ^ p * Real.exp 1 / (1 - Real.exp (-1)) := by
  have h1m : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at this; linarith
  have hterm : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-2 * (k : ℝ)) ≤
      ((p.factorial : ℝ) * 4 ^ p * Real.exp 1) * (Real.exp (-1)) ^ k := by
    intro k
    have hfac : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have h4 : (0 : ℝ) < (4 : ℝ) ^ p := by positivity
    have h1 := Real.pow_div_factorial_le_exp (((k + 2 : ℕ) : ℝ) / 4) (by positivity) p
    rw [div_pow, div_le_iff₀ hfac, div_le_iff₀ h4] at h1
    have hpow : ((k + 2 : ℕ) : ℝ) ^ p ≤ (p.factorial : ℝ) * 4 ^ p * Real.exp (((k + 2 : ℕ) : ℝ) / 4) := by
      linarith
    calc ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-2 * (k : ℝ))
        ≤ (p.factorial : ℝ) * 4 ^ p * Real.exp (((k + 2 : ℕ) : ℝ) / 4) * Real.exp (-2 * (k : ℝ)) := by gcongr
      _ = (p.factorial : ℝ) * 4 ^ p * Real.exp ((((k + 2 : ℕ) : ℝ) / 4) + (-2 * (k : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ (p.factorial : ℝ) * 4 ^ p * Real.exp (1 + (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))
            (by positivity)
      _ = ((p.factorial : ℝ) * 4 ^ p * Real.exp 1) * (Real.exp (-1)) ^ k := by
          rw [Real.exp_add, ← Real.exp_natCast_mul, show (k : ℝ) * -1 = -(k : ℝ) by ring]; ring
  calc ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-2 * (k : ℝ))
      ≤ ∑ k ∈ Finset.range N, ((p.factorial : ℝ) * 4 ^ p * Real.exp 1) * (Real.exp (-1)) ^ k :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ((p.factorial : ℝ) * 4 ^ p * Real.exp 1) * ∑ k ∈ Finset.range N, (Real.exp (-1)) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ ((p.factorial : ℝ) * 4 ^ p * Real.exp 1) * (1 / (1 - Real.exp (-1))) := by
        gcongr
        rw [geom_sum_eq (ne_of_lt (by linarith))]
        have hrew : ((Real.exp (-1)) ^ N - 1) / (Real.exp (-1) - 1) =
            (1 - (Real.exp (-1)) ^ N) / (1 - Real.exp (-1)) := by
          have hne1 : Real.exp (-1) - 1 ≠ 0 := by linarith
          have hne2 : 1 - Real.exp (-1) ≠ 0 := by linarith
          field_simp [hne1, hne2]; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-1)).le N]) h1m.le
    _ = (p.factorial : ℝ) * 4 ^ p * Real.exp 1 / (1 - Real.exp (-1)) := by ring

/-- Inductive upper-unipotent conjugation of `forwardTransfer` in height frames (`R21` eq. (8)). -/
private lemma forwardTransfer_heightFrame_eq {α : Type*} {DR : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} {H : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {a : ℤ} :
    ∀ n : ℕ,
      (∀ r ≤ n, normSq2 (e (a + r)) = 1) →
      (∀ r < n, (DR (orb (a + r))).det = 1 ∧
        matApp (DR (orb (a + r))) (e (a + r)) = Real.exp (H (a + r + 1) - H (a + r)) • e (a + r + 1)) →
      let u (r : ℕ) : ℝ :=
        let w := matApp (DR (orb (a + r))) (rot90 (e (a + r)))
        Real.exp (-H (a + r) - H (a + r + 1)) * ((e (a + r + 1)).1 * w.1 + (e (a + r + 1)).2 * w.2)
      forwardTransfer DR orb a n * heightFrame (e a) (H a) =
        heightFrame (e (a + n)) (H (a + n)) * upperUnipot (∑ r ∈ Finset.range n, u r)
  | 0, _, _ => by simp [forwardTransfer, upperUnipot_zero]
  | n + 1, he, hstep => by
    have ih := forwardTransfer_heightFrame_eq n (fun r hr => he r (Nat.le_succ_of_le hr))
      (fun r hr => hstep r (Nat.lt_succ_of_lt hr))
    have hlast := hstep n (Nat.lt_succ_self n)
    have hconj := heightFrame_step_upperUnipot hlast.1 (he n (Nat.le_succ n))
      (by simpa [Nat.cast_add, add_assoc] using he (n + 1) le_rfl) hlast.2
    dsimp only at ih ⊢
    have hidx : a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 := by push_cast; ring
    rw [forwardTransfer, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hconj, Matrix.mul_assoc,
      upperUnipot_mul, Finset.sum_range_succ, hidx]
    congr 1; exact congrArg upperUnipot (add_comm _ _)

private lemma transferMat_height_bound_fwd {α : Type*} {DR : α → Matrix (Fin 2) (Fin 2) ℝ}
    {orb : ℤ → α} {H : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {o₁ o₂ : ℤ}
    {C_s C_e K_end S_sum : ℝ} (hCs : 1 ≤ C_s) (hCe : 1 ≤ C_e) (hKend : 1 ≤ K_end)
    (_hS_pos : 0 < S_sum)
    (hS_le : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      ((k + 2 : ℕ) : ℝ) ^ (2 * Nat.ceil C_s + 2) * Real.exp (-2 * (k : ℝ)) ≤ S_sum)
    {a b : ℤ} {m : ℝ}
    (hcons : ∀ t ∈ Set.Icc a b, (DR (orb t)).det = 1 ∧ norm2 (e t) = 1 ∧
      matApp (DR (orb t)) (e t) = Real.exp (H (t + 1) - H t) • e (t + 1))
    (hstep : ∀ t ∈ Set.Icc a b, eucOpNorm (DR (orb t)) ≤
      C_s * (2 + (min (t - o₁).natAbs (t - o₂).natAbs : ℝ)) ^ C_s)
    (hend : ∀ t ∈ Set.Icc a b,
      ((min (t - o₁).natAbs (t - o₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H t)
    (hm_le : ∀ t ∈ Set.Icc a b, m ≤ H t)
    {i' j' : ℤ} (hi' : i' ∈ Set.Icc a b) (hj' : j' ∈ Set.Icc a b) (hij' : i' ≤ j') :
    let q : ℕ := Nat.ceil C_s
    let B₁ : ℝ := 3 + (C_e * (K_end + C_e)) ^ 2
    let p : ℕ := 2 * q + 2
    eucOpNorm (transferMat DR orb i' j') ≤
      (2 + 4 * C_s * B₁ ^ (q + 1) * S_sum) * (2 + |m|) ^ p * Real.exp (H i' + H j' - 2 * m) := by
  let q : ℕ := Nat.ceil C_s
  let B₀ : ℝ := C_e * (K_end + C_e)
  let B₁ : ℝ := 3 + B₀ ^ 2
  let p : ℕ := 2 * q + 2
  have hB₀_ge : 1 ≤ B₀ := by dsimp [B₀]; nlinarith
  have hB₁_ge : 4 ≤ B₁ := by dsimp [B₁]; nlinarith
  have hq_ge : C_s ≤ (q : ℝ) := Nat.le_ceil C_s
  have he_sq : ∀ t ∈ Set.Icc a b, normSq2 (e t) = 1 := fun t ht => by
    have := congrArg (· ^ 2) (hcons t ht).2.1
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
  have hi'1 : a ≤ i' := hi'.1
  have hj'2 : j' ≤ b := hj'.2
  set n : ℕ := (j' - i').toNat
  have hjn : i' + (n : ℤ) = j' := by omega
  have hT_eq : transferMat DR orb i' j' = forwardTransfer DR orb i' n := by
    simp [transferMat, hij', n]
  have hconj := forwardTransfer_heightFrame_eq (DR := DR) (orb := orb) (H := H) (e := e) (a := i') n
    (fun r hr => he_sq (i' + r) ⟨by omega, by omega⟩)
    (fun r hr => ⟨(hcons (i' + r) ⟨by omega, by omega⟩).1,
      (hcons (i' + r) ⟨by omega, by omega⟩).2.2⟩)
  dsimp only at hconj
  set u : ℕ → ℝ := fun r =>
    let w := matApp (DR (orb (i' + r))) (rot90 (e (i' + r)))
    Real.exp (-H (i' + r) - H (i' + r + 1)) * ((e (i' + r + 1)).1 * w.1 + (e (i' + r + 1)).2 * w.2)
  have hmul : forwardTransfer DR orb i' n =
      heightFrame (e j') (H j') * upperUnipot (∑ r ∈ Finset.range n, u r) * (heightFrame (e i') (H i'))⁻¹ := by
    have hu : IsUnit (heightFrame (e i') (H i')).det := by
      rw [heightFrame_det (he_sq i' hi')]; exact isUnit_one
    rw [hjn] at hconj
    calc forwardTransfer DR orb i' n
        = (forwardTransfer DR orb i' n * heightFrame (e i') (H i')) * (heightFrame (e i') (H i'))⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = heightFrame (e j') (H j') * upperUnipot (∑ r ∈ Finset.range n, u r) * (heightFrame (e i') (H i'))⁻¹ := by
          rw [hconj]
  rw [hT_eq, hmul]
  have hnorm_conj := eucOpNorm_heightFrame_upperUnipot_conj (he_sq i' hi') (he_sq j' hj')
    (Δ₁ := H i') (Δ₂ := H j') (S := ∑ r ∈ Finset.range n, u r)
  let band (r : ℕ) : ℕ := Nat.floor (min (H (i' + r)) (H (i' + r + 1)) - m)
  let K_max : ℕ := (Finset.range n).sup band
  have hband_le : ∀ r ∈ Finset.range n, band r < K_max + 1 := fun r hr =>
    Nat.lt_succ_of_le (Finset.le_sup (f := band) hr)
  have hsum_bound : |∑ r ∈ Finset.range n, u r| ≤
      (4 * C_s * B₁ ^ (q + 1) * S_sum) * (2 + |m|) ^ p * Real.exp (-2 * m) := by
      calc |∑ r ∈ Finset.range n, u r| ≤ ∑ r ∈ Finset.range n, |u r| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (K_max + 1), ∑ r ∈ (Finset.range n).filter (fun r => band r = k), |u r| := by
            rw [Finset.sum_fiberwise_of_maps_to (fun r hr => Finset.mem_range.mpr (hband_le r hr))]
        _ ≤ ∑ k ∈ Finset.range (K_max + 1),
              (4 * C_s * B₁ ^ (q + 1) * (2 + |m|) ^ p * Real.exp (-2 * m)) *
              (((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-2 * (k : ℝ))) := by
            refine Finset.sum_le_sum fun k _ => ?_
            set S_k := (Finset.range n).filter (fun r => band r = k)
            let R_k : ℝ := (B₀ * (2 + |m|) * ((k + 2 : ℕ) : ℝ)) ^ 2 + 1
            have hR_dist : ∀ r ∈ S_k,
                (min (i' + r - o₁).natAbs (i' + r - o₂).natAbs : ℝ) ≤ R_k := by
              intro r hr
              have hr_lt : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
              have hbk : band r = k := (Finset.mem_filter.mp hr).2
              have hmin_lt : min (H (i' + r)) (H (i' + r + 1)) < m + (k : ℝ) + 1 := by
                have := Nat.lt_floor_add_one (min (H (i' + r)) (H (i' + r + 1)) - m)
                rw [show Nat.floor (min (H (i' + r)) (H (i' + r + 1)) - m) = k from hbk] at this
                linarith
              have hex_s : ∃ s : ℤ, s ∈ Set.Icc a b ∧ (s = i' + r ∨ s = i' + r + 1) ∧ H s ≤ m + (k : ℝ) + 1 := by
                rcases le_total (H (i' + r)) (H (i' + r + 1)) with hle | hle
                · exact ⟨i' + r, ⟨by omega, by omega⟩, Or.inl rfl, by linarith [min_eq_left hle]⟩
                · exact ⟨i' + r + 1, ⟨by omega, by omega⟩, Or.inr rfl, by linarith [min_eq_right hle]⟩
              obtain ⟨s, hsI, hs_eq, hHs⟩ := hex_s
              set d_s : ℝ := (min (s - o₁).natAbs (s - o₂).natAbs : ℝ)
              have hd_nn : 0 ≤ d_s := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              have hd_end := hend s hsI
              have hpow45 : d_s ^ (4 / 5 : ℝ) ≤ B₀ * (2 + |m|) * ((k + 2 : ℕ) : ℝ) := by
                have h1 : d_s ^ (4 / 5 : ℝ) ≤ C_e * (K_end * H s + C_e) := by
                  have := (div_le_iff₀ (by linarith : 0 < C_e)).mp
                    (show d_s ^ (4 / 5 : ℝ) / C_e ≤ K_end * H s + C_e by linarith)
                  linarith
                have h2 : H s ≤ |m| + (k : ℝ) + 1 := by linarith [le_abs_self m]
                have h3 : K_end * H s + C_e ≤ (K_end + C_e) * (2 + |m|) * ((k + 2 : ℕ) : ℝ) := by
                  push_cast
                  have h4 : |m| + (k : ℝ) + 1 ≤ (2 + |m|) * ((k : ℝ) + 2) := by
                    nlinarith [abs_nonneg m, Nat.cast_nonneg (α := ℝ) k]
                  have h5 : 1 ≤ (2 + |m|) * ((k : ℝ) + 2) := by
                    nlinarith [abs_nonneg m, Nat.cast_nonneg (α := ℝ) k]
                  nlinarith
                calc d_s ^ (4 / 5 : ℝ) ≤ C_e * (K_end * H s + C_e) := h1
                  _ ≤ C_e * ((K_end + C_e) * (2 + |m|) * ((k + 2 : ℕ) : ℝ)) := by gcongr
                  _ = B₀ * (2 + |m|) * ((k + 2 : ℕ) : ℝ) := by dsimp [B₀]; ring
              have hd_le : d_s ≤ (B₀ * (2 + |m|) * ((k + 2 : ℕ) : ℝ)) ^ 2 := by
                have hbase_ge : 1 ≤ B₀ * (2 + |m|) * ((k + 2 : ℕ) : ℝ) := by
                  have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
                  have h1 : (2 : ℝ) ≤ B₀ * (2 + |m|) := by nlinarith [abs_nonneg m]
                  nlinarith
                have h54 : (d_s ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) = d_s := by
                  rw [← Real.rpow_mul hd_nn]; norm_num
                rw [← h54]
                calc (d_s ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ)
                    ≤ (B₀ * (2 + |m|) * ((k + 2 : ℕ) : ℝ)) ^ (5 / 4 : ℝ) :=
                      Real.rpow_le_rpow (Real.rpow_nonneg hd_nn _) hpow45 (by norm_num)
                  _ ≤ (B₀ * (2 + |m|) * ((k + 2 : ℕ) : ℝ)) ^ (2 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hbase_ge (by norm_num)
                  _ = (B₀ * (2 + |m|) * ((k + 2 : ℕ) : ℝ)) ^ 2 := Real.rpow_two _
              have hstep1 : (min (i' + r - o₁).natAbs (i' + r - o₂).natAbs : ℝ) ≤ d_s + 1 := by
                dsimp [d_s]; rcases hs_eq with rfl | rfl
                · linarith
                · exact_mod_cast (show min (i' + r - o₁).natAbs (i' + r - o₂).natAbs ≤
                    min (i' + r + 1 - o₁).natAbs (i' + r + 1 - o₂).natAbs + 1 by omega)
              dsimp [R_k]; linarith
            have hcard : (S_k.card : ℝ) ≤ 4 * (R_k + 1) := by
              let M_int : ℤ := (Nat.floor R_k : ℤ)
              let box : Finset ℤ := Finset.Icc (o₁ - M_int) (o₁ + M_int) ∪ Finset.Icc (o₂ - M_int) (o₂ + M_int)
              have hinj : S_k.card ≤ box.card := by
                refine Finset.card_le_card_of_injOn (fun r => i' + (r : ℤ)) (fun r hr => ?_)
                  (fun r₁ _ r₂ _ h => by dsimp only at h; omega)
                have hd_nat : min (i' + r - o₁).natAbs (i' + r - o₂).natAbs ≤ Nat.floor R_k :=
                  Nat.le_floor (by simpa [Nat.cast_min] using hR_dist r hr)
                simp only [Finset.mem_coe, box, Finset.mem_union, Finset.mem_Icc]
                rcases min_choice (i' + r - o₁).natAbs (i' + r - o₂).natAbs with h1 | h2
                · left; rw [h1] at hd_nat; dsimp [M_int]; omega
                · right; rw [h2] at hd_nat; dsimp [M_int]; omega
              have hbox : box.card ≤ 2 * (2 * Nat.floor R_k + 1) := by
                have h1 := Finset.card_union_le (Finset.Icc (o₁ - M_int) (o₁ + M_int))
                  (Finset.Icc (o₂ - M_int) (o₂ + M_int))
                have h2 : (Finset.Icc (o₁ - M_int) (o₁ + M_int)).card = 2 * Nat.floor R_k + 1 := by
                  rw [Int.card_Icc]; dsimp [M_int]; omega
                have h3 : (Finset.Icc (o₂ - M_int) (o₂ + M_int)).card = 2 * Nat.floor R_k + 1 := by
                  rw [Int.card_Icc]; dsimp [M_int]; omega
                dsimp only [box]; omega
              have hfl : (Nat.floor R_k : ℝ) ≤ R_k := Nat.floor_le (by dsimp [R_k]; positivity)
              calc (S_k.card : ℝ) ≤ (2 * (2 * Nat.floor R_k + 1) : ℕ) := by exact_mod_cast le_trans hinj hbox
                _ = 4 * (Nat.floor R_k : ℝ) + 2 := by push_cast; ring
                _ ≤ 4 * (R_k + 1) := by linarith
            have hterm_r : ∀ r ∈ S_k, |u r| ≤
                C_s * (2 + R_k) ^ q * Real.exp (-2 * m) * Real.exp (-2 * (k : ℝ)) := by
              intro r hr
              have hr_lt : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
              have hbk : band r = k := (Finset.mem_filter.mp hr).2
              have htI : i' + r ∈ Set.Icc a b := ⟨by omega, by omega⟩
              have ht1I : i' + r + 1 ∈ Set.Icc a b := ⟨by omega, by omega⟩
              have hmin_ge : m + (k : ℝ) ≤ min (H (i' + r)) (H (i' + r + 1)) := by
                have h0 : 0 ≤ min (H (i' + r)) (H (i' + r + 1)) - m :=
                  sub_nonneg.mpr (le_min (hm_le _ htI) (hm_le _ ht1I))
                have := Nat.floor_le h0
                rw [show Nat.floor (min (H (i' + r)) (H (i' + r + 1)) - m) = k from hbk] at this
                linarith
              have hexp_le : Real.exp (-H (i' + r) - H (i' + r + 1)) ≤
                  Real.exp (-2 * m) * Real.exp (-2 * (k : ℝ)) := by
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by
                  linarith [min_le_left (H (i' + r)) (H (i' + r + 1)),
                    min_le_right (H (i' + r)) (H (i' + r + 1))])
              set w := matApp (DR (orb (i' + r))) (rot90 (e (i' + r)))
              have hdot_le : |(e (i' + r + 1)).1 * w.1 + (e (i' + r + 1)).2 * w.2| ≤
                  eucOpNorm (DR (orb (i' + r))) := by
                have hcs : ((e (i' + r + 1)).1 * w.1 + (e (i' + r + 1)).2 * w.2) ^ 2 ≤
                    normSq2 (e (i' + r + 1)) * normSq2 w := by
                  unfold normSq2; nlinarith [sq_nonneg ((e (i' + r + 1)).1 * w.2 - (e (i' + r + 1)).2 * w.1)]
                rw [he_sq _ ht1I, one_mul] at hcs
                have hrot : norm2 (rot90 (e (i' + r))) = 1 := by
                  unfold norm2 normSq2 rot90
                  rw [show (-(e (i' + r)).2) ^ 2 + (e (i' + r)).1 ^ 2 = normSq2 (e (i' + r)) by
                    unfold normSq2; ring, he_sq _ htI, Real.sqrt_one]
                have hw_le : norm2 w ≤ eucOpNorm (DR (orb (i' + r))) := by
                  simpa [w, hrot] using norm2_matApp_le_eucOpNorm (DR (orb (i' + r))) (rot90 (e (i' + r)))
                calc |(e (i' + r + 1)).1 * w.1 + (e (i' + r + 1)).2 * w.2|
                    = Real.sqrt (((e (i' + r + 1)).1 * w.1 + (e (i' + r + 1)).2 * w.2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                  _ ≤ Real.sqrt (normSq2 w) := Real.sqrt_le_sqrt hcs
                  _ ≤ eucOpNorm (DR (orb (i' + r))) := hw_le
              have hstep_r : eucOpNorm (DR (orb (i' + r))) ≤ C_s * (2 + R_k) ^ q := by
                have h1 := hstep (i' + r) htI
                have h2 : (2 + (min (i' + r - o₁).natAbs (i' + r - o₂).natAbs : ℝ)) ^ C_s ≤
                    (2 + R_k) ^ C_s :=
                  Real.rpow_le_rpow (by positivity) (by linarith [hR_dist r hr]) (by linarith)
                have h3 : (2 + R_k) ^ C_s ≤ (2 + R_k) ^ (q : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by dsimp [R_k]; nlinarith) hq_ge
                rw [Real.rpow_natCast] at h3
                exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 h3) (by linarith))
              dsimp only [u]
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              calc Real.exp (-H (i' + r) - H (i' + r + 1)) * |(e (i' + r + 1)).1 * w.1 + (e (i' + r + 1)).2 * w.2|
                  ≤ (Real.exp (-2 * m) * Real.exp (-2 * (k : ℝ))) * (C_s * (2 + R_k) ^ q) :=
                    mul_le_mul hexp_le (le_trans hdot_le hstep_r) (abs_nonneg _) (by positivity)
                _ = C_s * (2 + R_k) ^ q * Real.exp (-2 * m) * Real.exp (-2 * (k : ℝ)) := by ring
            have h2R : 2 + R_k ≤ B₁ * ((2 + |m|) ^ 2 * ((k + 2 : ℕ) : ℝ) ^ 2) := by
              dsimp [R_k, B₁]
              have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
              have h1 : (1 : ℝ) ≤ (2 + |m|) ^ 2 := by nlinarith [abs_nonneg m]
              have h2 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
              have hge1 : 1 ≤ (2 + |m|) ^ 2 * ((k + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
              nlinarith [show (B₀ * (2 + |m|) * ((k + 2 : ℕ) : ℝ)) ^ 2 =
                B₀ ^ 2 * ((2 + |m|) ^ 2 * ((k + 2 : ℕ) : ℝ) ^ 2) by ring]
            have hR1 : R_k + 1 ≤ B₁ * ((2 + |m|) ^ 2 * ((k + 2 : ℕ) : ℝ) ^ 2) := by linarith
            calc ∑ r ∈ S_k, |u r|
                ≤ ∑ _r ∈ S_k, (C_s * (2 + R_k) ^ q * Real.exp (-2 * m) * Real.exp (-2 * (k : ℝ))) :=
                  Finset.sum_le_sum hterm_r
              _ = (S_k.card : ℝ) * (C_s * (2 + R_k) ^ q * Real.exp (-2 * m) * Real.exp (-2 * (k : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (4 * (R_k + 1)) * (C_s * (2 + R_k) ^ q * Real.exp (-2 * m) * Real.exp (-2 * (k : ℝ))) := by gcongr
              _ ≤ (4 * (B₁ * ((2 + |m|) ^ 2 * ((k + 2 : ℕ) : ℝ) ^ 2))) *
                    (C_s * (B₁ * ((2 + |m|) ^ 2 * ((k + 2 : ℕ) : ℝ) ^ 2)) ^ q *
                      Real.exp (-2 * m) * Real.exp (-2 * (k : ℝ))) := by gcongr
              _ = (4 * C_s * B₁ ^ (q + 1) * (2 + |m|) ^ p * Real.exp (-2 * m)) *
                    (((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-2 * (k : ℝ))) := by
                  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; dsimp [p]; ring
        _ = (4 * C_s * B₁ ^ (q + 1) * (2 + |m|) ^ p * Real.exp (-2 * m)) *
              ∑ k ∈ Finset.range (K_max + 1), ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-2 * (k : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (4 * C_s * B₁ ^ (q + 1) * (2 + |m|) ^ p * Real.exp (-2 * m)) * S_sum := by
            gcongr; exact hS_le (K_max + 1)
        _ = (4 * C_s * B₁ ^ (q + 1) * S_sum) * (2 + |m|) ^ p * Real.exp (-2 * m) := by ring
  have he1 : Real.exp (H j' - H i') ≤ Real.exp (H i' + H j' - 2 * m) :=
    Real.exp_le_exp.mpr (by linarith [hm_le i' hi'])
  have he2 : Real.exp (H i' - H j') ≤ Real.exp (H i' + H j' - 2 * m) :=
    Real.exp_le_exp.mpr (by linarith [hm_le j' hj'])
  have hpow_ge1 : (1 : ℝ) ≤ (2 + |m|) ^ p := one_le_pow₀ (by linarith [abs_nonneg m])
  dsimp only
  calc eucOpNorm (heightFrame (e j') (H j') * upperUnipot (∑ r ∈ Finset.range n, u r) * (heightFrame (e i') (H i'))⁻¹)
      ≤ Real.exp (H j' - H i') + Real.exp (H i' - H j') + |∑ r ∈ Finset.range n, u r| * Real.exp (H i' + H j') :=
        hnorm_conj
    _ ≤ Real.exp (H i' + H j' - 2 * m) + Real.exp (H i' + H j' - 2 * m) +
          ((4 * C_s * B₁ ^ (q + 1) * S_sum) * (2 + |m|) ^ p * Real.exp (-2 * m)) * Real.exp (H i' + H j') := by
        gcongr
    _ = 2 * Real.exp (H i' + H j' - 2 * m) +
          (4 * C_s * B₁ ^ (q + 1) * S_sum) * (2 + |m|) ^ p * Real.exp (H i' + H j' - 2 * m) := by
        have hexp_eq : Real.exp (-2 * m) * Real.exp (H i' + H j') = Real.exp (H i' + H j' - 2 * m) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [mul_assoc _ (Real.exp (-2 * m)), hexp_eq]; ring
    _ ≤ 2 * (2 + |m|) ^ p * Real.exp (H i' + H j' - 2 * m) +
          (4 * C_s * B₁ ^ (q + 1) * S_sum) * (2 + |m|) ^ p * Real.exp (H i' + H j' - 2 * m) := by
        have h2le : 2 * Real.exp (H i' + H j' - 2 * m) ≤ 2 * (2 + |m|) ^ p * Real.exp (H i' + H j' - 2 * m) := by
          have h2p : (2 : ℝ) ≤ 2 * (2 + |m|) ^ p := by linarith [hpow_ge1]
          exact mul_le_mul_of_nonneg_right h2p (Real.exp_pos _).le
        exact add_le_add h2le le_rfl
    _ = (2 + 4 * C_s * B₁ ^ (q + 1) * S_sum) * (2 + |m|) ^ p * Real.exp (H i' + H j' - 2 * m) := by ring

/-- **Height-frame moving transfer bound (`R21` eq. (8) / `R22` eq. (1)):**
Uniform across orbits, exterior pairs, and offsets `x`, `X`, and `β₀ = x / 6` via the factor `K_end ≥ 1`. -/
theorem transferMat_height_bound
    {C_s C_e K_end : ℝ} (hCs : 1 ≤ C_s) (hCe : 1 ≤ C_e) (hKend : 1 ≤ K_end) :
    ∃ C_tr : ℝ, 1 ≤ C_tr ∧
      ∀ {α : Type*} (DR : α → Matrix (Fin 2) (Fin 2) ℝ)
        (orb : ℤ → α) (H : ℤ → ℝ) (e : ℤ → ℝ × ℝ) (o₁ o₂ a b : ℤ) (m : ℝ), a ≤ b →
        (∀ t ∈ Set.Icc a b, (DR (orb t)).det = 1 ∧ norm2 (e t) = 1 ∧
          matApp (DR (orb t)) (e t) = Real.exp (H (t + 1) - H t) • e (t + 1)) →
        (∀ t ∈ Set.Icc a b, eucOpNorm (DR (orb t)) ≤
          C_s * (2 + (min (t - o₁).natAbs (t - o₂).natAbs : ℝ)) ^ C_s) →
        (∀ t ∈ Set.Icc a b,
          ((min (t - o₁).natAbs (t - o₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H t) →
        (∀ t ∈ Set.Icc a b, m ≤ H t) →
        ∀ i ∈ Set.Icc a b, ∀ j ∈ Set.Icc a b,
          eucOpNorm (transferMat DR orb i j) ≤
            C_tr * (2 + |m|) ^ C_tr * Real.exp (H i + H j - 2 * m) := by
  let q : ℕ := Nat.ceil C_s
  let B₁ : ℝ := 3 + (C_e * (K_end + C_e)) ^ 2
  let p : ℕ := 2 * q + 2
  obtain ⟨S_sum, hS_pos, hS_le⟩ : ∃ S_sum : ℝ, 0 < S_sum ∧
      ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-2 * (k : ℝ)) ≤ S_sum := by
    have h1m : 0 < 1 - Real.exp (-1) := by
      linarith [Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num), Real.exp_zero]
    exact ⟨(p.factorial : ℝ) * 4 ^ p * Real.exp 1 / (1 - Real.exp (-1)), by positivity,
      fun N => sum_poly_exp_neg_two_le p N⟩
  let C_raw : ℝ := Real.sqrt 2 * (2 + 4 * C_s * B₁ ^ (q + 1) * S_sum)
  set C_tr : ℝ := max C_raw (p : ℝ) + 1
  have hCtr_ge1 : 1 ≤ C_tr := by
    have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    linarith [le_max_right C_raw (p : ℝ)]
  refine ⟨C_tr, hCtr_ge1, fun {α} DR orb H e o₁ o₂ a b m _ hcons hstep hend hm_le i hi j hj => ?_⟩
  have hCtr_ge_raw : C_raw ≤ C_tr := by linarith [le_max_left C_raw (p : ℝ)]
  have hCtr_ge_p : (p : ℝ) ≤ C_tr := by linarith [le_max_right C_raw (p : ℝ)]
  have hpow_rpow : (2 + |m|) ^ p ≤ (2 + |m|) ^ C_tr := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg m]) hCtr_ge_p
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpow_nn : 0 ≤ (2 + |m|) ^ p := pow_nonneg (by linarith [abs_nonneg m]) p
  have hbase_nn : 0 ≤ 2 + 4 * C_s * B₁ ^ (q + 1) * S_sum := by dsimp [B₁]; positivity
  have hfinal : C_raw * (2 + |m|) ^ p * Real.exp (H i + H j - 2 * m) ≤
      C_tr * (2 + |m|) ^ C_tr * Real.exp (H i + H j - 2 * m) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hCtr_ge_raw hpow_rpow hpow_nn (by linarith)) (Real.exp_pos _).le
  rcases le_total i j with hij | hji
  · have h1 := transferMat_height_bound_fwd hCs hCe hKend hS_pos hS_le hcons hstep hend hm_le hi hj hij
    have hcoeff : 2 + 4 * C_s * B₁ ^ (q + 1) * S_sum ≤ C_raw :=
      le_mul_of_one_le_left hbase_nn hsqrt2_ge
    have h2 : (2 + 4 * C_s * B₁ ^ (q + 1) * S_sum) * (2 + |m|) ^ p * Real.exp (H i + H j - 2 * m) ≤
        C_raw * (2 + |m|) ^ p * Real.exp (H i + H j - 2 * m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hpow_nn) (Real.exp_pos _).le
    exact le_trans (le_trans h1 h2) hfinal
  · have hdet_ji : (transferMat DR orb j i).det = 1 := by
      have hj1 : a ≤ j := hj.1; have hi2 : i ≤ b := hi.2
      have hsub : transferMat DR orb j i = forwardTransfer DR orb j (i - j).toNat := by simp [transferMat, hji]
      rw [hsub]; clear hsub
      generalize hn : (i - j).toNat = n
      have hjn : j + (n : ℤ) = i := by omega
      have hdet_r : ∀ r < n, (DR (orb (j + r))).det = 1 := fun r hr => (hcons (j + r) ⟨by omega, by omega⟩).1
      clear hn hjn
      induction n with
      | zero => simp [forwardTransfer]
      | succ n ih =>
        rw [forwardTransfer, Matrix.det_mul, hdet_r n (Nat.lt_succ_self n),
          ih (fun r hr => hdet_r r (Nat.lt_succ_of_lt hr)), one_mul]
    have hinv_eq : transferMat DR orb i j = (transferMat DR orb j i)⁻¹ := by
      rcases eq_or_lt_of_le hji with rfl | hlt
      · simp [transferMat_self]
      · simp only [transferMat, hlt.le, ↓reduceIte, not_le.mpr hlt]
    rw [hinv_eq]
    have h1 := le_trans (eucOpNorm_det_one_inv_le _ hdet_ji)
      (mul_le_mul_of_nonneg_left
        (transferMat_height_bound_fwd hCs hCe hKend hS_pos hS_le hcons hstep hend hm_le hj hi hji)
        (Real.sqrt_nonneg _))
    rw [add_comm (H j) (H i)] at h1
    have h1' : eucOpNorm (transferMat DR orb j i)⁻¹ ≤ C_raw * (2 + |m|) ^ p * Real.exp (H i + H j - 2 * m) := by
      dsimp only [C_raw]; linarith
    exact le_trans h1' hfinal

end SmallParameterStandardMap.R22.Step1
