module

public import SmallParameterStandardMap.Excursions.DiskReduction
public import SmallParameterStandardMap.TwoPeak.R18.Step6e2a1_TriangleTransfer

@[expose] public section

/-!
# `R18` Step 7b1a1: Single-Block Complex Estimates, Window Containment & Taylor Tails (`R07` eqs. (2)–(5))

Deterministic building blocks for the `R07` single-peak analytic displacement curve:
1. Complex 2×2 matrix helpers (`cMatApp`, `cMatOfReal`, `cDet2`, Euclidean/entry norm bounds)
   and symmetric `eucOpNorm` / triangle transfer bounds for `IsConsistentSectionOrbit`.
2. `R07` eq. (2) depth bounds `κ m ≤ Δ_i ≤ (2 - κ) m` and discrete end-window containment
   (`∀ i ∈ [a, b], i ≤ m^{4/3}` or `∀ i ∈ [a, b], j - i ≤ m^{4/3}` for large `m`).
3. Single-block holomorphic quadratic deviation bound and chain rule on `HasScaleTransferDisks`.
4. Univariate Cauchy Taylor tail estimate `‖g t - P_q t‖ ≤ 2 M R^{-(q+1)} ‖t‖^{q+1}` on `|t| ≤ 1`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Complex 2×2 Matrix & Symmetric Transfer Helpers -/

/-- Action of a complex `2 × 2` matrix on `ℂ × ℂ`. -/
def cMatApp (M : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (M 0 0 * w.1 + M 0 1 * w.2, M 1 0 * w.1 + M 1 1 * w.2)

/-- Lift of a real `2 × 2` matrix to `Matrix (Fin 2) (Fin 2) ℂ`. -/
def cMatOfReal (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ := M.map Complex.ofReal

/-- Complex `2 × 2` determinant `u.1 * v.2 - u.2 * v.1`. -/
def cDet2 (u v : ℂ × ℂ) : ℂ := u.1 * v.2 - u.2 * v.1

lemma cMatApp_add (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : ℂ × ℂ) :
    cMatApp M (u + v) = cMatApp M u + cMatApp M v := by ext <;> simp [cMatApp] <;> ring

lemma cMatApp_sub (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : ℂ × ℂ) :
    cMatApp M (u - v) = cMatApp M u - cMatApp M v := by ext <;> simp [cMatApp] <;> ring

lemma cMatApp_smul (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (w : ℂ × ℂ) :
    cMatApp M (c • w) = c • cMatApp M w := by ext <;> simp [cMatApp] <;> ring

lemma cMatApp_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ × ℂ) :
    cMatApp (A * B) w = cMatApp A (cMatApp B w) := by
  ext <;> simp [cMatApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma cMatApp_one (w : ℂ × ℂ) : cMatApp 1 w = w := by ext <;> simp [cMatApp]

lemma cDet2_cMatApp (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : ℂ × ℂ) :
    cDet2 (cMatApp M u) (cMatApp M v) = M.det * cDet2 u v := by
  simp only [cDet2, cMatApp, Matrix.det_fin_two]; ring

lemma cMatApp_cMatOfReal_real (M : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) :
    cMatApp (cMatOfReal M) ((u.1 : ℂ), (u.2 : ℂ)) = (((matApp M u).1 : ℂ), ((matApp M u).2 : ℂ)) := by
  ext <;> simp [cMatApp, cMatOfReal, matApp]

/-- Complex Euclidean operator-norm bound for a real `2 × 2` matrix:
`cNorm (M w) ≤ eucOpNorm M * cNorm w`. -/
lemma cNorm_cMatOfReal_app_le (M : Matrix (Fin 2) (Fin 2) ℝ) (w : ℂ × ℂ) :
    cNorm (cMatApp (cMatOfReal M) w) ≤ eucOpNorm M * cNorm w := by
  let wr : ℝ × ℝ := (w.1.re, w.2.re)
  let wi : ℝ × ℝ := (w.1.im, w.2.im)
  have hre : ((cMatApp (cMatOfReal M) w).1.re, (cMatApp (cMatOfReal M) w).2.re) = matApp M wr := by
    ext <;> simp [cMatApp, cMatOfReal, matApp, wr]
  have him : ((cMatApp (cMatOfReal M) w).1.im, (cMatApp (cMatOfReal M) w).2.im) = matApp M wi := by
    ext <;> simp [cMatApp, cMatOfReal, matApp, wi]
  have hsq_eq : ∀ z : ℂ × ℂ, cNormSq z = normSq2 (z.1.re, z.2.re) + normSq2 (z.1.im, z.2.im) := fun z => by
    unfold cNormSq normSq2
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    ring
  have hnn2 : ∀ v : ℝ × ℝ, 0 ≤ normSq2 v := fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnr : normSq2 (matApp M wr) ≤ (eucOpNorm M) ^ 2 * normSq2 wr := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (norm2_matApp_le_eucOpNorm M wr) 2
    unfold norm2 at hsq; rwa [mul_pow, Real.sq_sqrt (hnn2 _), Real.sq_sqrt (hnn2 _)] at hsq
  have hni : normSq2 (matApp M wi) ≤ (eucOpNorm M) ^ 2 * normSq2 wi := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (norm2_matApp_le_eucOpNorm M wi) 2
    unfold norm2 at hsq; rwa [mul_pow, Real.sq_sqrt (hnn2 _), Real.sq_sqrt (hnn2 _)] at hsq
  have hsq_le : cNormSq (cMatApp (cMatOfReal M) w) ≤ (eucOpNorm M * cNorm w) ^ 2 := by
    rw [hsq_eq, hre, him, mul_pow, cNorm_sq, hsq_eq w]
    linarith
  have hnn : 0 ≤ eucOpNorm M * cNorm w := mul_nonneg (norm_nonneg _) (cNorm_nonneg _)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq_le

/-- Entrywise bound for `cMatApp`: if `∀ p q, ‖M p q‖ ≤ B` (`0 ≤ B`), then
`cNorm (cMatApp M w) ≤ 2 * B * cNorm w`. -/
lemma cNorm_cMatApp_le_of_entry_le {M : Matrix (Fin 2) (Fin 2) ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ p q : Fin 2, ‖M p q‖ ≤ B) (w : ℂ × ℂ) :
    cNorm (cMatApp M w) ≤ 2 * B * cNorm w := by
  have hrow : ∀ i : Fin 2, ‖M i 0 * w.1 + M i 1 * w.2‖ ≤ Real.sqrt 2 * B * cNorm w := fun i =>
    calc ‖M i 0 * w.1 + M i 1 * w.2‖
        ≤ ‖M i 0 * w.1‖ + ‖M i 1 * w.2‖ := norm_add_le _ _
      _ = ‖M i 0‖ * ‖w.1‖ + ‖M i 1‖ * ‖w.2‖ := by rw [norm_mul, norm_mul]
      _ ≤ B * ‖w.1‖ + B * ‖w.2‖ := add_le_add
            (mul_le_mul_of_nonneg_right (hM i 0) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hM i 1) (norm_nonneg _))
      _ = B * (‖w.1‖ + ‖w.2‖) := by ring
      _ ≤ B * (Real.sqrt 2 * cNorm w) := mul_le_mul_of_nonneg_left (norm_fst_add_snd_le w) hB
      _ = Real.sqrt 2 * B * cNorm w := by ring
  have hsq : cNormSq (cMatApp M w) ≤ (2 * B * cNorm w) ^ 2 := by
    unfold cNormSq cMatApp; dsimp only
    have h0 := pow_le_pow_left₀ (norm_nonneg _) (hrow 0) 2
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hrow 1) 2
    have hrhs : (Real.sqrt 2 * B * cNorm w) ^ 2 = 2 * B ^ 2 * cNorm w ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hrhs] at h0 h1
    linarith [show (2 * B * cNorm w) ^ 2 = 4 * B ^ 2 * cNorm w ^ 2 by ring]
  have hnn : 0 ≤ 2 * B * cNorm w := mul_nonneg (mul_nonneg zero_le_two hB) (cNorm_nonneg w)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

/-- For any `SL(2, ℝ)` matrix (`det = 1`), `eucOpNorm (M⁻¹) = eucOpNorm M`. -/
lemma eucOpNorm_inv_of_det_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    eucOpNorm M⁻¹ = eucOpNorm M :=
  sl2OpNorm_inv_of_det_sq_one (by rw [hdet, one_pow])

/-- Transfer-matrix inversion identity `T_{b, a} = (T_{a, b})⁻¹` when every step has `det = 1`. -/
lemma transferMat_inv_eq {α : Type*} {M : α → Matrix (Fin 2) (Fin 2) ℝ} {orb : ℤ → α}
    (hdet : ∀ t : ℤ, (M (orb t)).det = 1) (a b : ℤ) :
    transferMat M orb b a = (transferMat M orb a b)⁻¹ := by
  have hfwd_det : ∀ (s : ℤ) (n : ℕ), (forwardTransfer M orb s n).det = 1 := fun s n => by
    induction n with
    | zero => simp [forwardTransfer]
    | succ k ih => simp [forwardTransfer, Matrix.det_mul, hdet, ih]
  unfold transferMat
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h1 : a ≤ b := hab.le
    have h2 : ¬ b ≤ a := not_le.mpr hab
    simp only [h1, h2, ↓reduceIte]
  · simp [forwardTransfer]
  · have h1 : ¬ a ≤ b := not_le.mpr hba
    have h2 : b ≤ a := hba.le
    simp only [h1, h2, ↓reduceIte]
    have hd : (forwardTransfer M orb b (a - b).toNat).det ≠ 0 := by rw [hfwd_det]; exact one_ne_zero
    exact (Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)).symm

/-- `det = 1` for every `transferMat` of a `det = 1` cocycle. -/
lemma transferMat_det_one {α : Type*} {M : α → Matrix (Fin 2) (Fin 2) ℝ} {orb : ℤ → α}
    (hdet : ∀ t : ℤ, (M (orb t)).det = 1) (a b : ℤ) :
    (transferMat M orb a b).det = 1 := by
  have hfwd_det : ∀ (s : ℤ) (n : ℕ), (forwardTransfer M orb s n).det = 1 := fun s n => by
    induction n with
    | zero => simp [forwardTransfer]
    | succ k ih => simp [forwardTransfer, Matrix.det_mul, hdet, ih]
  unfold transferMat; split_ifs
  · exact hfwd_det _ _
  · rw [Matrix.det_nonsing_inv, hfwd_det, Ring.inverse_one]

/-- `eucOpNorm` symmetry of `SL(2, ℝ)` transfer matrices: `‖T_{a, b}‖ = ‖T_{b, a}‖`. -/
lemma eucOpNorm_transferMat_symm {α : Type*} {M : α → Matrix (Fin 2) (Fin 2) ℝ} {orb : ℤ → α}
    (hdet : ∀ t : ℤ, (M (orb t)).det = 1) (a b : ℤ) :
    eucOpNorm (transferMat M orb a b) = eucOpNorm (transferMat M orb b a) := by
  rw [transferMat_inv_eq hdet a b, eucOpNorm_inv_of_det_one (transferMat_det_one hdet a b)]

/-- Cocycle identity `T_{b, c} * T_{a, b} = T_{a, c}` for `SL(2, ℝ)` transfer matrices. -/
lemma transferMat_mul_of_det_one {α : Type*} {M : α → Matrix (Fin 2) (Fin 2) ℝ} {orb : ℤ → α}
    (hdet : ∀ t : ℤ, (M (orb t)).det = 1) (a b c : ℤ) :
    transferMat M orb b c * transferMat M orb a b = transferMat M orb a c := by
  have hfwd_add : ∀ (s : ℤ) (m n : ℕ),
      forwardTransfer M orb (s + (m : ℤ)) n * forwardTransfer M orb s m =
        forwardTransfer M orb s (m + n) := fun s m n => by
    induction n with
    | zero => simp [forwardTransfer]
    | succ k ih =>
      simp only [forwardTransfer, Matrix.mul_assoc, ih]
      congr 3; change s + (m : ℤ) + (k : ℤ) = s + ((m + k : ℕ) : ℤ); push_cast; ring
  have hmul_eq : ∀ (x y : ℤ), x ≤ y → transferMat M orb x y = forwardTransfer M orb x (y - x).toNat :=
    fun x y hxy => by simp [transferMat, hxy]
  have hinv_r : ∀ (x y : ℤ), transferMat M orb x y * transferMat M orb y x = 1 := fun x y => by
    rw [transferMat_inv_eq hdet x y]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rw [transferMat_det_one hdet]; exact one_ne_zero))
  have hinv_l : ∀ (x y : ℤ), transferMat M orb y x * transferMat M orb x y = 1 := fun x y => by
    rw [transferMat_inv_eq hdet x y]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [transferMat_det_one hdet]; exact one_ne_zero))
  have hle_case : ∀ x y z : ℤ, x ≤ y → y ≤ z →
      transferMat M orb y z * transferMat M orb x y = transferMat M orb x z := fun x y z hxy hyz => by
    rw [hmul_eq x y hxy, hmul_eq y z hyz, hmul_eq x z (hxy.trans hyz)]
    have hy : x + ((y - x).toNat : ℤ) = y := by omega
    have hlen : (y - x).toNat + (z - y).toNat = (z - x).toNat := by omega
    have h := hfwd_add x (y - x).toNat (z - y).toNat
    rwa [hy, hlen] at h
  have hbase : ∀ m₀ x y : ℤ, m₀ ≤ x → m₀ ≤ y →
      transferMat M orb x y = transferMat M orb m₀ y * (transferMat M orb m₀ x)⁻¹ := fun m₀ x y hmx hmy => by
    rcases le_total x y with hxy | hyx
    · rw [← hle_case m₀ x y hmx hxy, Matrix.mul_assoc, ← transferMat_inv_eq hdet m₀ x, hinv_r, Matrix.mul_one]
    · have h := hle_case m₀ y x hmy hyx
      rw [← h, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← transferMat_inv_eq hdet m₀ y, hinv_r,
        Matrix.one_mul, ← transferMat_inv_eq hdet y x]
  let m₀ := min (min a b) c
  have hma : m₀ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hmb : m₀ ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hmc : m₀ ≤ c := min_le_right _ _
  rw [hbase m₀ b c hmb hmc, hbase m₀ a b hma hmb, hbase m₀ a c hma hmc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (transferMat M orb m₀ b)⁻¹,
    ← transferMat_inv_eq hdet m₀ b, hinv_l, Matrix.one_mul]

/-- Transport of the unit expanding direction along `IsConsistentSectionOrbit`:
`T_{a, b} (e a) = exp (h b - h a) • e b` for all `a, b : ℤ`. -/
lemma transferMat_app_e {d_plus d_minus h_mult b : ℝ → ℝ} {C k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k orb h e) (a c : ℤ) :
    matApp (transferMat (F.sec k).returnDeriv orb a c) (e a) =
      Real.exp (h c - h a) • e c := by
  have hfwd : ∀ (s : ℤ) (n : ℕ),
      matApp (forwardTransfer (F.sec k).returnDeriv orb s n) (e s) =
        Real.exp (h (s + n) - h s) • e (s + n) := fun s n => by
    induction n with
    | zero => simp [forwardTransfer, matApp]
    | succ m ih =>
      change sl2MatApp ((F.sec k).returnDeriv (orb (s + m)) * forwardTransfer (F.sec k).returnDeriv orb s m) (e s) = _
      rw [sl2MatApp_mul, show sl2MatApp (forwardTransfer (F.sec k).returnDeriv orb s m) (e s) =
        matApp (forwardTransfer (F.sec k).returnDeriv orb s m) (e s) from rfl, ih, sl2MatApp_smul]
      have hst := (hcons.2 (s + m)).2.2.2.2.2.1
      rw [show sl2MatApp ((F.sec k).returnDeriv (orb (s + m))) (e (s + m)) =
        matApp ((F.sec k).returnDeriv (orb (s + m))) (e (s + m)) from rfl, hst, smul_smul, ← Real.exp_add]
      have hidx : s + ((m + 1 : ℕ) : ℤ) = s + (m : ℤ) + 1 := by omega
      rw [hidx]; congr 2; ring
  have hdet : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1 := fun t => (hcons.2 t).2.2.2.1
  by_cases hac : a ≤ c
  · simp only [transferMat, hac, ↓reduceIte]
    have h1 := hfwd a (c - a).toNat
    rwa [show a + ((c - a).toNat : ℤ) = c by omega] at h1
  · have hca : c ≤ a := le_of_not_ge hac
    have h1 : matApp (transferMat (F.sec k).returnDeriv orb c a) (e c) = Real.exp (h a - h c) • e a := by
      simp only [transferMat, hca, ↓reduceIte]
      have h2 := hfwd c (a - c).toNat
      rwa [show c + ((a - c).toNat : ℤ) = a by omega] at h2
    have hinv : transferMat (F.sec k).returnDeriv orb a c * transferMat (F.sec k).returnDeriv orb c a = 1 := by
      rw [transferMat_mul_of_det_one hdet]; simp [transferMat, forwardTransfer]
    have h2 : matApp (transferMat (F.sec k).returnDeriv orb a c) (Real.exp (h a - h c) • e a) = e c := by
      rw [← h1]
      change sl2MatApp _ (sl2MatApp _ (e c)) = e c
      rw [← sl2MatApp_mul, hinv, sl2MatApp_one]
    have h3 : Real.exp (h a - h c) • matApp (transferMat (F.sec k).returnDeriv orb a c) (e a) = e c := by
      simpa only [show ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (v : ℝ × ℝ),
        matApp M (r • v) = r • matApp M v from fun M r v => sl2MatApp_smul M r v] using h2
    calc matApp (transferMat (F.sec k).returnDeriv orb a c) (e a)
        = Real.exp (h c - h a) • (Real.exp (h a - h c) • matApp (transferMat (F.sec k).returnDeriv orb a c) (e a)) := by
            rw [smul_smul, ← Real.exp_add, show h c - h a + (h a - h c) = 0 by ring, Real.exp_zero, one_smul]
      _ = Real.exp (h c - h a) • e c := by rw [h3]

/-- Symmetric triangle transfer bound (both `a ≤ b'` and `b' ≤ a`). -/
theorem transferMat_triangle_bound_symm {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {C_B : ℝ} (hCB : 2 ≤ C_B) :
    ∃ C_T : ℝ, 2 ≤ C_T ∧
      ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
        IsConsistentSectionOrbit F k orb h e → 2 ≤ j →
        (∀ t : ℤ, (F.sec k).stepBound (orb t) ≤
          C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
        (∀ i : ℕ, i ≤ j →
          ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
        ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
          (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
          eucOpNorm (transferMat (F.sec k).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
            C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m) := by
  obtain ⟨C_T, hCT2, htri⟩ := transferMat_triangle_bound_of_depth_and_step SD hCB
  refine ⟨C_T, hCT2, fun {orb h e u j} hcons hj hstep hdepth {a b'} {m} ha hb hm => ?_⟩
  rcases le_total a b' with hab | hba
  · exact htri hcons hj hstep hdepth hab hb fun i hi1 hi2 =>
      hm i (by omega) (by omega)
  · rw [eucOpNorm_transferMat_symm (fun t => (hcons.2 t).2.2.2.1)]
    have hbound := htri hcons hj hstep hdepth hba ha fun i hi1 hi2 => hm i (by omega) (by omega)
    simpa only [add_comm (h (b' : ℤ) - u) (h (a : ℤ) - u)] using hbound

/-! ## 2. `R07` Eq. (2) Depth Bounds & End-Window Containment -/

/-- `R07` eq. (2): if `‖T_{z, i}‖ ≤ exp ((1 - κ) m)` on a consistent section orbit with
`Δ z = h z - u = m`, then `κ m ≤ Δ i ≤ (2 - κ) m`. -/
lemma block_depth_bounds {d_plus d_minus h_mult b : ℝ → ℝ} {C k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u κ m : ℝ}
    (hcons : IsConsistentSectionOrbit F k orb h e) {z i : ℤ}
    (hz : h z - u = m)
    (hT : eucOpNorm (transferMat (F.sec k).returnDeriv orb z i) ≤ Real.exp ((1 - κ) * m)) :
    κ * m ≤ h i - u ∧ h i - u ≤ (2 - κ) * m := by
  have hez : norm2 (e z) = 1 := (hcons.2 z).2.2.2.2.1
  have hei : norm2 (e i) = 1 := (hcons.2 i).2.2.2.2.1
  have hdet : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1 := fun t => (hcons.2 t).2.2.2.1
  have hnorm_smul : ∀ (r : ℝ) (v : ℝ × ℝ), norm2 (r • v) = |r| * norm2 v := fun r v => by
    unfold norm2 normSq2
    rw [show (r • v).1 ^ 2 + (r • v).2 ^ 2 = r ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by simp; ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
  have hupper : h i - h z ≤ (1 - κ) * m := by
    have h1 := norm2_matApp_le_eucOpNorm (transferMat (F.sec k).returnDeriv orb z i) (e z)
    rw [transferMat_app_e hcons z i, hnorm_smul, abs_of_pos (Real.exp_pos _), hei, hez, mul_one, mul_one] at h1
    exact Real.exp_le_exp.mp (h1.trans hT)
  have hlower : h z - h i ≤ (1 - κ) * m := by
    have h1 := norm2_matApp_le_eucOpNorm (transferMat (F.sec k).returnDeriv orb i z) (e i)
    rw [transferMat_app_e hcons i z, hnorm_smul, abs_of_pos (Real.exp_pos _), hez, hei, mul_one, mul_one,
      ← eucOpNorm_transferMat_symm hdet z i] at h1
    exact Real.exp_le_exp.mp (h1.trans hT)
  constructor <;> linarith

/-- Explicit depth threshold `m_win(C_B)` above which any connected block `[a, b] ⊆ [0, j]`
satisfying `Δ i ≤ 2 m` and the `(4/5)` depth lower bound lies entirely within `m^{4/3}` of
either exterior end `0` or `j` (`R07` L59). -/
noncomputable def blockWinThreshold (C_B : ℝ) : ℝ :=
  max 2 ((2 * (C_B * (2 + C_B)) ^ (5 / 4 : ℝ) + 1) ^ (12 : ℕ))

lemma blockWinThreshold_ge_two (C_B : ℝ) : 2 ≤ blockWinThreshold C_B :=
  le_max_left _ _

lemma block_within_end_window {C_B : ℝ} (hCB : 2 ≤ C_B)
    {Δ : ℕ → ℝ} {j a b : ℕ} (hab : a ≤ b) (hbj : b ≤ j)
    (hdepth : ∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ Δ i)
    {m : ℝ} (hm : blockWinThreshold C_B ≤ m)
    (hΔ_le : ∀ i : ℕ, a ≤ i → i ≤ b → Δ i ≤ 2 * m) :
    (∀ i : ℕ, a ≤ i → i ≤ b → (i : ℝ) ≤ m ^ (4 / 3 : ℝ)) ∨
    (∀ i : ℕ, a ≤ i → i ≤ b → ((j - i : ℕ) : ℝ) ≤ m ^ (4 / 3 : ℝ)) := by
  have hm2 : 2 ≤ m := (blockWinThreshold_ge_two C_B).trans hm
  have hm_pos : 0 < m := by linarith
  let R : ℝ := (C_B * (2 * m + C_B)) ^ (5 / 4 : ℝ)
  have hR_nn : 0 ≤ R := by positivity
  have hnear : ∀ i : ℕ, a ≤ i → i ≤ b → (i : ℝ) ≤ R ∨ ((j - i : ℕ) : ℝ) ≤ R := fun i hi1 hi2 => by
    have hd1 : ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ 2 * m :=
      (hdepth i (hi2.trans hbj)).trans (hΔ_le i hi1 hi2)
    have hd2 : (min i (j - i) : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (2 * m + C_B) := by
      have hC_pos : 0 < C_B := by linarith
      have : ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B ≤ 2 * m + C_B := by linarith
      exact (div_le_iff₀ hC_pos).mp this |>.trans_eq (mul_comm _ _)
    have hsub_cast : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub (hi2.trans hbj)
    have hmin_nn : 0 ≤ min (i : ℝ) ((j : ℝ) - (i : ℝ)) :=
      le_min (Nat.cast_nonneg _) (by rw [← hsub_cast]; exact Nat.cast_nonneg _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hmin_nn _) hd2 (by norm_num : (0 : ℝ) ≤ 5 / 4)
    rw [← Real.rpow_mul hmin_nn, show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one, ← hsub_cast] at hpow
    rcases le_total (i : ℝ) ((j - i : ℕ) : ℝ) with hle | hle
    · left; rwa [min_eq_left hle] at hpow
    · right; rwa [min_eq_right hle] at hpow
  have h2R1_le : 2 * R + 1 ≤ m ^ (4 / 3 : ℝ) := by
    have hA_ge1 : 1 ≤ 2 * (C_B * (2 + C_B)) ^ (5 / 4 : ℝ) + 1 := by
      have : 0 ≤ (C_B * (2 + C_B)) ^ (5 / 4 : ℝ) := by positivity
      linarith
    have hm12 : (2 * (C_B * (2 + C_B)) ^ (5 / 4 : ℝ) + 1) ^ (12 : ℕ) ≤ m :=
      (le_max_right _ _).trans hm
    have hm_1_12 : 2 * (C_B * (2 + C_B)) ^ (5 / 4 : ℝ) + 1 ≤ m ^ (1 / 12 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hm12 (by norm_num : (0 : ℝ) ≤ 1 / 12)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((12 : ℕ) : ℝ) * (1 / 12 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hR_le : R ≤ (C_B * (2 + C_B)) ^ (5 / 4 : ℝ) * m ^ (5 / 4 : ℝ) := by
      dsimp only [R]
      have hlin : C_B * (2 * m + C_B) ≤ C_B * (2 + C_B) * m := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      calc (C_B * (2 * m + C_B)) ^ (5 / 4 : ℝ)
          ≤ (C_B * (2 + C_B) * m) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hlin (by norm_num)
        _ = (C_B * (2 + C_B)) ^ (5 / 4 : ℝ) * m ^ (5 / 4 : ℝ) :=
            Real.mul_rpow (by positivity) hm_pos.le
    have hm54_ge1 : 1 ≤ m ^ (5 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hsplit : m ^ (1 / 12 : ℝ) * m ^ (5 / 4 : ℝ) = m ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; congr 1; norm_num
    calc 2 * R + 1
        ≤ 2 * ((C_B * (2 + C_B)) ^ (5 / 4 : ℝ) * m ^ (5 / 4 : ℝ)) + 1 * m ^ (5 / 4 : ℝ) := by linarith
      _ = (2 * (C_B * (2 + C_B)) ^ (5 / 4 : ℝ) + 1) * m ^ (5 / 4 : ℝ) := by ring
      _ ≤ m ^ (1 / 12 : ℝ) * m ^ (5 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hm_1_12 (by positivity)
      _ = m ^ (4 / 3 : ℝ) := hsplit
  -- Discrete connectedness on `[a, b]`
  by_cases hj_le : (j : ℝ) ≤ 2 * R + 1
  · left; intro i _ hi2
    exact (Nat.cast_le.mpr (hi2.trans hbj)).trans (hj_le.trans h2R1_le)
  · push Not at hj_le
    rcases hnear a le_rfl hab with ha_left | ha_right
    · left
      have hall : ∀ d : ℕ, a + d ≤ b → ((a + d : ℕ) : ℝ) ≤ R := fun d => by
        induction d with
        | zero => intro _; simpa using ha_left
        | succ n ih =>
          intro hle
          have hprev := ih (by omega)
          rcases hnear (a + (n + 1)) (by omega) hle with hL | hR
          · exact hL
          · exfalso
            have hcast : (j : ℝ) = ((a + n : ℕ) : ℝ) + 1 + ((j - (a + (n + 1)) : ℕ) : ℝ) := by
              have h1 : a + (n + 1) ≤ j := hle.trans hbj
              have h2 : j = (a + n) + 1 + (j - (a + (n + 1))) := by omega
              exact_mod_cast h2
            linarith
      intro i hi1 hi2
      have h1 := hall (i - a) (by omega)
      rw [Nat.add_sub_of_le hi1] at h1
      linarith [hR_nn, h2R1_le]
    · right
      have hall : ∀ d : ℕ, a + d ≤ b → ((j - (a + d) : ℕ) : ℝ) ≤ R := fun d => by
        induction d with
        | zero => intro _; simpa using ha_right
        | succ n ih =>
          intro hle
          have hprev := ih (by omega)
          rcases hnear (a + (n + 1)) (by omega) hle with hL | hR
          · exfalso
            have hcast : (j : ℝ) = ((a + n : ℕ) : ℝ) + ((j - (a + n) : ℕ) : ℝ) := by
              have h1 : a + n ≤ j := (by omega : a + n ≤ b).trans hbj
              exact_mod_cast (Nat.add_sub_of_le h1).symm
            have hstep : ((a + n : ℕ) : ℝ) ≤ ((a + (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : a + n ≤ a + (n + 1))
            linarith
          · exact hR
      intro i hi1 hi2
      have h1 := hall (i - a) (by omega)
      rw [Nat.add_sub_of_le hi1] at h1
      linarith [hR_nn, h2R1_le]

/-! ## 3. Single-Block Holomorphic Quadratic Error & Chain Rule -/

/-- Quadratic deviation bound on a `HasScaleTransferDisks` segment:
`cNorm (Φ i ζ - T_{a,i} ζ) ≤ 2 * ‖T_{a,i}‖ * exp(m^{0.9}) * M_max * (cNorm ζ)²` for all `ζ ∈ cBall rad`. -/
lemma single_block_holomorphic_error {T_ai : Matrix (Fin 2) (Fin 2) ℝ}
    {rad M_max m : ℝ} (hrad : 0 < rad) (hM_nonneg : 0 ≤ M_max)
    {Φi : ℂ × ℂ → ℂ × ℂ} {DΦi : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h0 : Φi (0, 0) = (0, 0))
    (hdiff : DifferentiableOn ℂ Φi (cBall rad))
    (hjac : ∀ ζ ∈ cBall rad, ∀ w : ℂ × ℂ, fderiv ℂ Φi ζ w = cMatApp (DΦi ζ) w)
    (hder : ∀ ζ ∈ cBall rad, ∀ p q : Fin 2,
      ‖DΦi ζ p q - (T_ai p q : ℂ)‖ ≤ eucOpNorm T_ai * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm ζ))
    {ζ : ℂ × ℂ} (hζ : ζ ∈ cBall rad) :
    cNorm (Φi ζ - cMatApp (cMatOfReal T_ai) ζ) ≤
      2 * eucOpNorm T_ai * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm ζ) * cNorm ζ ∧
    cNorm (Φi ζ) ≤ eucOpNorm T_ai * (1 + 2 * Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm ζ) * cNorm ζ := by
  have hζ_lt : cNorm ζ < rad := (mem_cBall_iff hrad).mp hζ
  let K_err : ℝ := 2 * eucOpNorm T_ai * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm ζ) * cNorm ζ
  have hM_nn : 0 ≤ eucOpNorm T_ai * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm ζ) := by
    have h0' := hder (0, 0) ((mem_cBall_iff hrad).mpr (by rwa [cNorm_zero])) 0 0
    have h1' := hder ζ hζ 0 0
    exact (norm_nonneg _).trans h1'
  let ray : ℝ → ℂ × ℂ := fun s => ((s : ℂ) * ζ.1, (s : ℂ) * ζ.2)
  have hray_mem : ∀ s ∈ Icc (0 : ℝ) 1, ray s ∈ cBall rad := fun s hs => by
    rw [mem_cBall_iff hrad]
    have hsm : ray s = (s : ℂ) • ζ := rfl
    rw [hsm, cNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (cNorm_nonneg ζ) hs.2).trans_lt hζ_lt
  have hof_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := fun s =>
    Complex.ofRealCLM.hasDerivAt
  have hray_hasDeriv : ∀ s : ℝ, HasDerivAt ray ζ s := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * ζ.1) ζ.1 s := by
      simpa only [one_mul] using (hof_deriv s).mul_const ζ.1
    have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * ζ.2) ζ.2 s := by
      simpa only [one_mul] using (hof_deriv s).mul_const ζ.2
    exact h1.prodMk h2
  have hΦ_open : IsOpen (cBall rad) := isOpen_cBall rad
  let L_euc : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := toEucC2
      map_add' := toEucC2_add
      map_smul' := fun r z => by
        change toEucC2 ((r : ℂ) • z) = (r : ℂ) • toEucC2 z
        exact toEucC2_smul (r : ℂ) z
      cont := by
        have hlip : LipschitzWith 2 toEucC2 := LipschitzWith.of_dist_le_mul fun x y => by
          rw [dist_eq_norm, ← toEucC2_sub, norm_toEucC2, dist_eq_norm]
          exact (cNorm_le_sqrt_two_mul_norm (x - y)).trans
            (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (norm_nonneg _))
        exact hlip.continuous }
  let g : ℝ → EuclideanSpace ℂ (Fin 2) := fun s =>
    L_euc (Φi (ray s) - cMatApp (cMatOfReal T_ai) (ray s))
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g (L_euc (cMatApp (DΦi (ray s) - cMatOfReal T_ai) ζ)) (Icc 0 1) s := fun s hs => by
    have hΦ_at : DifferentiableAt ℂ Φi (ray s) := hdiff.differentiableAt (hΦ_open.mem_nhds (hray_mem s hs))
    have hΦ_r : HasFDerivAt Φi ((fderiv ℂ Φi (ray s)).restrictScalars ℝ) (ray s) :=
      hΦ_at.hasFDerivAt.restrictScalars ℝ
    have hcomp : HasDerivAt (fun r : ℝ => Φi (ray r)) (cMatApp (DΦi (ray s)) ζ) s := by
      have h := hΦ_r.comp_hasDerivAt s (hray_hasDeriv s)
      change HasDerivAt (fun r : ℝ => Φi (ray r)) (fderiv ℂ Φi (ray s) ζ) s at h
      rwa [hjac (ray s) (hray_mem s hs) ζ] at h
    have hlin : HasDerivAt (fun r : ℝ => cMatApp (cMatOfReal T_ai) (ray r)) (cMatApp (cMatOfReal T_ai) ζ) s := by
      let v := cMatApp (cMatOfReal T_ai) ζ
      have heq : (fun r : ℝ => cMatApp (cMatOfReal T_ai) (ray r)) =
          fun r : ℝ => ((r : ℂ) * v.1, (r : ℂ) * v.2) := by
        funext r
        change cMatApp (cMatOfReal T_ai) ((r : ℂ) • ζ) = _
        rw [cMatApp_smul]; rfl
      rw [heq]
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * v.1) v.1 s := by
        simpa only [one_mul] using (hof_deriv s).mul_const v.1
      have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * v.2) v.2 s := by
        simpa only [one_mul] using (hof_deriv s).mul_const v.2
      exact h1.prodMk h2
    have hsub : HasDerivAt (fun r : ℝ => Φi (ray r) - cMatApp (cMatOfReal T_ai) (ray r))
        (cMatApp (DΦi (ray s) - cMatOfReal T_ai) ζ) s := by
      convert hcomp.sub hlin using 1
      ext <;> simp [cMatApp] <;> ring
    exact (L_euc.hasFDerivAt.comp_hasDerivAt s hsub).hasDerivWithinAt
  have hg_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖L_euc (cMatApp (DΦi (ray s) - cMatOfReal T_ai) ζ)‖ ≤ K_err := fun s hs => by
    change ‖toEucC2 (cMatApp (DΦi (ray s) - cMatOfReal T_ai) ζ)‖ ≤ K_err
    rw [norm_toEucC2]
    refine (cNorm_cMatApp_le_of_entry_le hM_nn (fun p q => ?_) ζ).trans_eq (by dsimp only [K_err]; ring)
    have h1 := hder (ray s) (hray_mem s hs) p q
    have hsn : cNorm (ray s) ≤ cNorm ζ := by
      change cNorm ((s : ℂ) • ζ) ≤ cNorm ζ
      rw [cNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (cNorm_nonneg ζ) hs.2
    have hM_ge0 : 0 ≤ M_max := hM_nonneg
    calc ‖(DΦi (ray s) - cMatOfReal T_ai) p q‖
        = ‖DΦi (ray s) p q - (T_ai p q : ℂ)‖ := rfl
      _ ≤ eucOpNorm T_ai * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm (ray s)) := h1
      _ ≤ eucOpNorm T_ai * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm ζ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsn (mul_nonneg (Real.exp_pos _).le hM_ge0)) (norm_nonneg _)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg_norm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by
    have hr0 : ray 0 = (0, 0) := by ext <;> simp [ray]
    have hm0 : cMatApp (cMatOfReal T_ai) (0, 0) = (0, 0) := by ext <;> simp [cMatApp]
    dsimp only [g]; rw [hr0, h0, hm0, sub_self]; exact toEucC2_zero
  have hg1 : g 1 = toEucC2 (Φi ζ - cMatApp (cMatOfReal T_ai) ζ) := by
    have hr1 : ray 1 = ζ := by ext <;> simp [ray]
    dsimp only [g, L_euc]; rw [hr1]; rfl
  rw [hg1, hg0, sub_zero, norm_toEucC2, sub_zero, norm_one, mul_one] at hmvt
  refine ⟨hmvt, ?_⟩
  have htri : cNorm (Φi ζ) ≤ cNorm (cMatApp (cMatOfReal T_ai) ζ) + cNorm (Φi ζ - cMatApp (cMatOfReal T_ai) ζ) := by
    have heq : Φi ζ = cMatApp (cMatOfReal T_ai) ζ + (Φi ζ - cMatApp (cMatOfReal T_ai) ζ) := by abel
    conv_lhs => rw [heq]
    exact cNorm_triangle _ _
  have hlin := cNorm_cMatOfReal_app_le T_ai ζ
  linarith [show eucOpNorm T_ai * (1 + 2 * Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm ζ) * cNorm ζ =
    eucOpNorm T_ai * cNorm ζ + K_err by dsimp only [K_err]; ring]

/-- Complex 1D chain rule along a holomorphic curve `Z_a : ℂ → ℂ × ℂ` mapping `ball 0 R` into `cBall rad`. -/
lemma deriv_comp_scaleTransferDisk {rad R : ℝ}
    {Φi : ℂ × ℂ → ℂ × ℂ} {DΦi : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hdiff : DifferentiableOn ℂ Φi (cBall rad))
    (hjac : ∀ ζ ∈ cBall rad, ∀ w : ℂ × ℂ, fderiv ℂ Φi ζ w = cMatApp (DΦi ζ) w)
    {Z_a : ℂ → ℂ × ℂ} (hZa_diff : DifferentiableOn ℂ Z_a (ball 0 R))
    (hZa_mem : ∀ t ∈ ball (0 : ℂ) R, Z_a t ∈ cBall rad) :
    DifferentiableOn ℂ (fun t => Φi (Z_a t)) (ball 0 R) ∧
    ∀ t ∈ ball (0 : ℂ) R, deriv (fun s => Φi (Z_a s)) t = cMatApp (DΦi (Z_a t)) (deriv Z_a t) := by
  refine ⟨hdiff.comp hZa_diff hZa_mem, fun t ht => ?_⟩
  have hΦ_at : DifferentiableAt ℂ Φi (Z_a t) := hdiff.differentiableAt ((isOpen_cBall rad).mem_nhds (hZa_mem t ht))
  have hZa_at : DifferentiableAt ℂ Z_a t := hZa_diff.differentiableAt (isOpen_ball.mem_nhds ht)
  have hc := hΦ_at.hasFDerivAt.comp_hasDerivAt t hZa_at.hasDerivAt
  exact hc.deriv.trans (hjac (Z_a t) (hZa_mem t ht) (deriv Z_a t))

/-! ## 4. Univariate Cauchy Taylor Remainder Estimate on `|t| ≤ 1` (`R07` L148–150) -/

/-- Exact Cauchy Taylor remainder estimate for a holomorphic function `g : ℂ → ℂ` on `ball 0 (2 * R)`
(`2 ≤ R`) bounded by `M` on `closedBall 0 R`: for every `q : ℕ` and `‖t‖ ≤ 1`,
`‖g t - P_q t‖ ≤ 2 * M * R⁻¹ ^ (q + 1) * ‖t‖ ^ (q + 1)`. -/
lemma complex_taylor_poly_tail_le {g : ℂ → ℂ} {R M : ℝ} (hR : 2 ≤ R) (hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (ball 0 (2 * R)))
    (hgb : ∀ w ∈ closedBall (0 : ℂ) R, ‖g w‖ ≤ M) (q : ℕ) :
    let P_q : ℂ → ℂ := fun t => ∑ r ∈ Finset.range (q + 1),
      ((r.factorial : ℂ)⁻¹ * iteratedDeriv r g 0) * t ^ r
    ∀ t ∈ closedBall (0 : ℂ) 1,
      ‖g t - P_q t‖ ≤ 2 * M * R⁻¹ ^ (q + 1) * ‖t‖ ^ (q + 1) := by
  intro P_q t ht
  have hR_pos : 0 < R := by linarith
  have ht_le1 : ‖t‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using ht
  have ht_ball : t ∈ ball (0 : ℂ) (2 * R) := by
    rw [mem_ball, dist_zero_right]; linarith
  let a_n (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  have hhasSum : HasSum (fun n : ℕ => a_n n * t ^ n) (g t) := by
    have H := Complex.hasSum_taylorSeries_on_ball hg ht_ball
    convert H using 1
    ext n; simp only [a_n, sub_zero, smul_eq_mul]; ring
  have htail_sum : HasSum (fun m : ℕ => a_n (m + (q + 1)) * t ^ (m + (q + 1))) (g t - P_q t) := by
    dsimp only [P_q]
    refine (hasSum_nat_add_iff (f := fun n : ℕ => a_n n * t ^ n) (q + 1)).mpr ?_
    rw [sub_add_cancel]; exact hhasSum
  have hR_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) (2 * R) := closedBall_subset_ball (by linarith)
  have hterm_le : ∀ m : ℕ, ‖a_n (m + (q + 1)) * t ^ (m + (q + 1))‖ ≤
      (M * R⁻¹ ^ (q + 1) * ‖t‖ ^ (q + 1)) * ((2 : ℝ)⁻¹) ^ m := fun m => by
    let k := m + (q + 1)
    have hk_cauchy := SmallParameterStandardMap.KAM.norm_iteratedDeriv_le_of_closedBall
      (hg.mono hR_sub) hR_pos Subset.rfl hgb k
    have han_le : ‖a_n k‖ ≤ M / R ^ k := by
      dsimp only [a_n]; rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k g 0‖
          ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * M / R ^ k) :=
            mul_le_mul_of_nonneg_left hk_cauchy (inv_nonneg.mpr hfac_pos.le)
        _ = M / R ^ k := by field_simp [hfac_pos.ne']
    have htr : ‖t‖ / R ≤ (2 : ℝ)⁻¹ := by
      rw [div_le_iff₀ hR_pos]; linarith
    rw [norm_mul, norm_pow]
    calc ‖a_n k‖ * ‖t‖ ^ k
        ≤ (M / R ^ k) * ‖t‖ ^ k := mul_le_mul_of_nonneg_right han_le (pow_nonneg (norm_nonneg _) _)
      _ = M * (R⁻¹ ^ (q + 1) * ‖t‖ ^ (q + 1)) * (‖t‖ / R) ^ m := by
          dsimp only [k]; rw [pow_add, pow_add, div_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ ≤ M * (R⁻¹ ^ (q + 1) * ‖t‖ ^ (q + 1)) * ((2 : ℝ)⁻¹) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htr m) (by positivity)
      _ = (M * R⁻¹ ^ (q + 1) * ‖t‖ ^ (q + 1)) * ((2 : ℝ)⁻¹) ^ m := by ring
  have hgeom : HasSum (fun m : ℕ => (M * R⁻¹ ^ (q + 1) * ‖t‖ ^ (q + 1)) * ((2 : ℝ)⁻¹) ^ m)
      (2 * M * R⁻¹ ^ (q + 1) * ‖t‖ ^ (q + 1)) := by
    have hg0 : HasSum (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) 2 := by
      convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) using 1
      norm_num
    convert hg0.mul_left (M * R⁻¹ ^ (q + 1) * ‖t‖ ^ (q + 1)) using 1; ring
  have hsum_norm : Summable (fun m : ℕ => ‖a_n (m + (q + 1)) * t ^ (m + (q + 1))‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  calc ‖g t - P_q t‖
      = ‖∑' m : ℕ, a_n (m + (q + 1)) * t ^ (m + (q + 1))‖ := by rw [htail_sum.tsum_eq]
    _ ≤ ∑' m : ℕ, ‖a_n (m + (q + 1)) * t ^ (m + (q + 1))‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, (M * R⁻¹ ^ (q + 1) * ‖t‖ ^ (q + 1)) * ((2 : ℝ)⁻¹) ^ m :=
        hsum_norm.tsum_le_tsum hterm_le hgeom.summable
    _ = 2 * M * R⁻¹ ^ (q + 1) * ‖t‖ ^ (q + 1) := hgeom.tsum_eq

end SmallParameterStandardMap.TwoPeak.R18
