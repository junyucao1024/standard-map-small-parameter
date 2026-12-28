module

public import SmallParameterStandardMap.Rigidity.R11.Step3b1_TimeReversalAndUnstableMotion

@[expose] public section

/-!
# R11 Stage 3b.3: Deterministic Reverse-Time Taylor Induction and Forward Transfer (`R11` L120–150)

Purely deterministic finite-time orbit perturbation estimates on `ℝ × ℝ` along a schedule lift:
1. `revTransfer` and the exact Duhamel / variation-of-constants identity `rev_duhamel_formula`.
2. Bin transfer matrix bound `norm2_revTransfer_le` (Eq. (8) of `R11`).
3. Nonlinear downward induction `reverse_taylor_induction` for `j₀ ≤ j ≤ n`.
4. Forward transfer `forward_transfer_from_tail` and master theorem `reverse_taylor_to_canonical_endpoint`,
   bounding `‖z'_n - u_0‖ + ‖X'_0 - U_0‖ ≤ C_final (ε exp(0.002 χ₀ J) + exp(-0.717 χ₀ J))`.
-/

namespace SmallParameterStandardMap.Rigidity.R11

open Real Set Finset SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Basic `norm2`, `det2`, and `scheduleLift` Lipschitz/Taylor Bounds -/

private lemma norm2_nn_3b3 (v : ℝ × ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

private lemma norm2_sq_3b3 (v : ℝ × ℝ) : norm2 v ^ 2 = normSq2 v :=
  Real.sq_sqrt (by unfold normSq2; positivity)

private lemma abs_fst_le_norm2_3b3 (v : ℝ × ℝ) : |v.1| ≤ norm2 v :=
  abs_le_of_sq_le_sq (by rw [norm2_sq_3b3]; unfold normSq2; linarith [sq_nonneg v.2]) (norm2_nn_3b3 v)

private lemma abs_snd_le_norm2_3b3 (v : ℝ × ℝ) : |v.2| ≤ norm2 v :=
  abs_le_of_sq_le_sq (by rw [norm2_sq_3b3]; unfold normSq2; linarith [sq_nonneg v.1]) (norm2_nn_3b3 v)

private lemma norm2_le_abs_add_abs_3b3 (v : ℝ × ℝ) : norm2 v ≤ |v.1| + |v.2| := by
  have hsq : norm2 v ^ 2 ≤ (|v.1| + |v.2|) ^ 2 := by
    rw [norm2_sq_3b3]; unfold normSq2
    nlinarith [sq_abs v.1, sq_abs v.2, abs_nonneg v.1, abs_nonneg v.2]
  exact le_of_abs_le (abs_le_of_sq_le_sq hsq (by positivity))

private lemma norm2_add_le_3b3 (u v : ℝ × ℝ) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  have hcs : u.1 * v.1 + u.2 * v.2 ≤ norm2 u * norm2 v :=
    le_of_abs_le (abs_le_of_sq_le_sq (by
      rw [mul_pow, norm2_sq_3b3, norm2_sq_3b3]; unfold normSq2
      nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]) (mul_nonneg (norm2_nn_3b3 u) (norm2_nn_3b3 v)))
  have hsq : norm2 (u + v) ^ 2 ≤ (norm2 u + norm2 v) ^ 2 := by
    rw [norm2_sq_3b3, add_sq, norm2_sq_3b3, norm2_sq_3b3]; unfold normSq2; simp; linarith
  exact le_of_abs_le (abs_le_of_sq_le_sq hsq (add_nonneg (norm2_nn_3b3 u) (norm2_nn_3b3 v)))

private lemma norm2_sub_le_3b3 (u v : ℝ × ℝ) : norm2 (u - v) ≤ norm2 u + norm2 v := by
  have hneg : norm2 (-v) = norm2 v := by unfold norm2 normSq2; simp
  simpa [sub_eq_add_neg, hneg] using norm2_add_le_3b3 u (-v)

private lemma norm2_smul_3b3 (c : ℝ) (v : ℝ × ℝ) : norm2 (c • v) = |c| * norm2 v := by
  unfold norm2 normSq2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma norm2_sum_le_3b3 {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    norm2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm2, normSq2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (norm2_add_le_3b3 _ _).trans (add_le_add le_rfl ih)

private lemma abs_det2_le_3b3 (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v :=
  abs_le_of_sq_le_sq (by
    rw [mul_pow, norm2_sq_3b3, norm2_sq_3b3]; unfold det2 normSq2
    nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]) (mul_nonneg (norm2_nn_3b3 u) (norm2_nn_3b3 v))

private lemma matApp_add_3b3 (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    matApp M (u + v) = matApp M u + matApp M v := by
  ext <;> (simp [matApp]; ring)

private lemma matApp_sub_3b3 (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    matApp M (u - v) = matApp M u - matApp M v := by
  ext <;> (simp [matApp]; ring)

private lemma matApp_smul_3b3 (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (u : ℝ × ℝ) :
    matApp M (c • u) = c • matApp M u := by
  ext <;> (simp [matApp, smul_eq_mul]; ring)

private lemma matApp_sum_3b3 {ι : Type*} (M : Matrix (Fin 2) (Fin 2) ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    matApp M (∑ i ∈ s, f i) = ∑ i ∈ s, matApp M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp [matApp]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, matApp_add_3b3, ih]

/-- Lipschitz bound on `scheduleLiftDeriv A d i z` in `z`. -/
lemma norm2_scheduleLiftDeriv_sub_le (A : ℝ) (d : SineSchedule) (i : ℤ) (p q v : ℝ × ℝ)
    (hA : 0 < A) (hd_nn : 0 ≤ d.entry i.natAbs) :
    norm2 (matApp (scheduleLiftDeriv A d i p) v - matApp (scheduleLiftDeriv A d i q) v) ≤
      (A * d.entry i.natAbs) * norm2 (p - q) * norm2 v := by
  have hdiff : matApp (scheduleLiftDeriv A d i p) v - matApp (scheduleLiftDeriv A d i q) v =
      (A * d.entry i.natAbs * (Real.cos p.1 - Real.cos q.1) * v.1, 0) := by
    ext
    · simp [matApp, scheduleLiftDeriv]; ring
    · simp [matApp, scheduleLiftDeriv]
  rw [hdiff, show norm2 (A * d.entry i.natAbs * (Real.cos p.1 - Real.cos q.1) * v.1, 0) =
      |A * d.entry i.natAbs * (Real.cos p.1 - Real.cos q.1) * v.1| by
    unfold norm2 normSq2; simp [Real.sqrt_sq_eq_abs]]
  rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hA.le hd_nn)]
  have hcos : |Real.cos p.1 - Real.cos q.1| ≤ |p.1 - q.1| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_cos.dist_le_mul p.1 q.1
  have hAd_nn : 0 ≤ A * d.entry i.natAbs := mul_nonneg hA.le hd_nn
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hcos.trans (abs_fst_le_norm2_3b3 (p - q))) hAd_nn)
    (abs_fst_le_norm2_3b3 v) (abs_nonneg _) (mul_nonneg hAd_nn (norm2_nn_3b3 _))

/-- Operator norm bound on `scheduleLiftDeriv A d i p`: `‖DF(p) v‖ ≤ (4 + A * d.entry i) * ‖v‖`. -/
lemma norm2_scheduleLiftDeriv_le (A : ℝ) (d : SineSchedule) (i : ℤ) (p v : ℝ × ℝ)
    (hA : 0 < A) (hd_nn : 0 ≤ d.entry i.natAbs) :
    norm2 (matApp (scheduleLiftDeriv A d i p) v) ≤ (4 + A * d.entry i.natAbs) * norm2 v := by
  have hAd_nn : 0 ≤ A * d.entry i.natAbs := mul_nonneg hA.le hd_nn
  have hcoeff : |2 + A * d.entry i.natAbs * Real.cos p.1| ≤ 2 + A * d.entry i.natAbs := by
    calc |2 + A * d.entry i.natAbs * Real.cos p.1|
        ≤ |2| + |A * d.entry i.natAbs * Real.cos p.1| := abs_add_le _ _
      _ = 2 + A * d.entry i.natAbs * |Real.cos p.1| := by
          rw [abs_of_nonneg (by norm_num), abs_mul, abs_of_nonneg hAd_nn]
      _ ≤ 2 + A * d.entry i.natAbs := by nlinarith [Real.abs_cos_le_one p.1]
  have h1 : |((matApp (scheduleLiftDeriv A d i p) v).1)| ≤ (3 + A * d.entry i.natAbs) * norm2 v := by
    simp only [matApp, scheduleLiftDeriv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hmul : |2 + A * d.entry i.natAbs * Real.cos p.1| * |v.1| ≤
        (2 + A * d.entry i.natAbs) * norm2 v :=
      mul_le_mul hcoeff (abs_fst_le_norm2_3b3 v) (abs_nonneg _) (by linarith)
    calc |(2 + A * d.entry i.natAbs * Real.cos p.1) * v.1 + -1 * v.2|
        ≤ |(2 + A * d.entry i.natAbs * Real.cos p.1) * v.1| + |-1 * v.2| := abs_add_le _ _
      _ = |2 + A * d.entry i.natAbs * Real.cos p.1| * |v.1| + |v.2| := by
          rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul]
      _ ≤ (2 + A * d.entry i.natAbs) * norm2 v + norm2 v := add_le_add hmul (abs_snd_le_norm2_3b3 v)
      _ = (3 + A * d.entry i.natAbs) * norm2 v := by ring
  have h2 : |((matApp (scheduleLiftDeriv A d i p) v).2)| ≤ norm2 v := by
    simpa [matApp, scheduleLiftDeriv] using abs_fst_le_norm2_3b3 v
  linarith [norm2_le_abs_add_abs_3b3 (matApp (scheduleLiftDeriv A d i p) v)]

/-- Global Lipschitz bound on `scheduleLift A d i`: `‖f(p) - f(q)‖ ≤ (4 + A * d.entry i) * ‖p - q‖`. -/
lemma norm2_scheduleLift_sub_le (A : ℝ) (d : SineSchedule) (i : ℤ) (p q : ℝ × ℝ)
    (hA : 0 < A) (hd_nn : 0 ≤ d.entry i.natAbs) :
    norm2 (scheduleLift A d i p - scheduleLift A d i q) ≤
      (4 + A * d.entry i.natAbs) * norm2 (p - q) := by
  have hAd_nn : 0 ≤ A * d.entry i.natAbs := mul_nonneg hA.le hd_nn
  have hsin : |Real.sin p.1 - Real.sin q.1| ≤ norm2 (p - q) :=
    (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_sin.dist_le_mul p.1 q.1 : |Real.sin p.1 - Real.sin q.1| ≤ |p.1 - q.1|).trans
      (abs_fst_le_norm2_3b3 (p - q))
  have h1 : |(scheduleLift A d i p - scheduleLift A d i q).1| ≤
      (3 + A * d.entry i.natAbs) * norm2 (p - q) := by
    have heq : (scheduleLift A d i p - scheduleLift A d i q).1 =
        2 * (p.1 - q.1) + A * d.entry i.natAbs * (Real.sin p.1 - Real.sin q.1) - (p.2 - q.2) := by
      simp [scheduleLift]; ring
    rw [heq]
    have htri : |2 * (p.1 - q.1) + A * d.entry i.natAbs * (Real.sin p.1 - Real.sin q.1) - (p.2 - q.2)| ≤
        2 * |p.1 - q.1| + A * d.entry i.natAbs * |Real.sin p.1 - Real.sin q.1| + |p.2 - q.2| := by
      have ha := abs_sub (2 * (p.1 - q.1) + A * d.entry i.natAbs * (Real.sin p.1 - Real.sin q.1)) (p.2 - q.2)
      have hb := abs_add_le (2 * (p.1 - q.1)) (A * d.entry i.natAbs * (Real.sin p.1 - Real.sin q.1))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_of_nonneg hAd_nn] at hb
      linarith
    have hmul : A * d.entry i.natAbs * |Real.sin p.1 - Real.sin q.1| ≤ A * d.entry i.natAbs * norm2 (p - q) :=
      mul_le_mul_of_nonneg_left hsin hAd_nn
    have hp1 : |p.1 - q.1| ≤ norm2 (p - q) := by simpa only [Prod.fst_sub] using abs_fst_le_norm2_3b3 (p - q)
    have hp2 : |p.2 - q.2| ≤ norm2 (p - q) := by simpa only [Prod.snd_sub] using abs_snd_le_norm2_3b3 (p - q)
    linarith only [htri, hmul, hp1, hp2]
  have h2 : |(scheduleLift A d i p - scheduleLift A d i q).2| ≤ norm2 (p - q) := by
    simpa [scheduleLift] using abs_fst_le_norm2_3b3 (p - q)
  linarith [norm2_le_abs_add_abs_3b3 (scheduleLift A d i p - scheduleLift A d i q)]

/-- Two-point MVT Taylor defect along a third reference point `z`:
`‖f(p) - f(q) - DF(z)(p - q)‖ ≤ (A * d.entry i) * (‖p - z‖ + ‖q - z‖) * ‖p - q‖`. -/
lemma norm2_scheduleLift_diff_taylor_le (A : ℝ) (d : SineSchedule) (i : ℤ) (z p q : ℝ × ℝ)
    (hA : 0 < A) (hd_nn : 0 ≤ d.entry i.natAbs) :
    norm2 (scheduleLift A d i p - scheduleLift A d i q -
        matApp (scheduleLiftDeriv A d i z) (p - q)) ≤
      (A * d.entry i.natAbs) * (norm2 (p - z) + norm2 (q - z)) * norm2 (p - q) := by
  have hdiff : scheduleLift A d i p - scheduleLift A d i q -
        matApp (scheduleLiftDeriv A d i z) (p - q) =
      (A * d.entry i.natAbs * (Real.sin p.1 - Real.sin q.1 - Real.cos z.1 * (p.1 - q.1)), 0) := by
    ext
    · simp [scheduleLift, scheduleLiftDeriv, matApp]; ring
    · simp [scheduleLift, scheduleLiftDeriv, matApp]
  rw [hdiff, show norm2 (A * d.entry i.natAbs * (Real.sin p.1 - Real.sin q.1 - Real.cos z.1 * (p.1 - q.1)), 0) =
      |A * d.entry i.natAbs * (Real.sin p.1 - Real.sin q.1 - Real.cos z.1 * (p.1 - q.1))| by
    unfold norm2 normSq2; simp [Real.sqrt_sq_eq_abs]]
  rw [abs_mul, abs_of_nonneg (mul_nonneg hA.le hd_nn)]
  let Δ := p.1 - q.1
  let g : ℝ → ℝ := fun s => Real.sin (q.1 + s * Δ) - Real.cos z.1 * (s * Δ)
  have hg_d : ∀ s : ℝ, HasDerivAt g ((Real.cos (q.1 + s * Δ) - Real.cos z.1) * Δ) s := fun s => by
    have hlin : HasDerivAt (fun u : ℝ => q.1 + u * Δ) Δ s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).mul_const Δ).const_add q.1
    have hsin_d := (Real.hasDerivAt_sin (q.1 + s * Δ)).comp s hlin
    have hcos_d : HasDerivAt (fun u : ℝ => Real.cos z.1 * (u * Δ)) (Real.cos z.1 * Δ) s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).mul_const Δ).const_mul (Real.cos z.1)
    have hsub := hsin_d.sub hcos_d
    rwa [show Real.cos (q.1 + s * Δ) * Δ - Real.cos z.1 * Δ =
      (Real.cos (q.1 + s * Δ) - Real.cos z.1) * Δ by ring] at hsub
  have hg_bound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(Real.cos (q.1 + s * Δ) - Real.cos z.1) * Δ‖ ≤
        (norm2 (p - z) + norm2 (q - z)) * norm2 (p - q) := fun s hs => by
    rw [Real.norm_eq_abs, abs_mul]
    have hcos : |Real.cos (q.1 + s * Δ) - Real.cos z.1| ≤ |q.1 + s * Δ - z.1| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_cos.dist_le_mul (q.1 + s * Δ) z.1
    have hconv : |q.1 + s * Δ - z.1| ≤ norm2 (p - z) + norm2 (q - z) := by
      rw [show q.1 + s * Δ - z.1 = s * (p.1 - z.1) + (1 - s) * (q.1 - z.1) by dsimp [Δ]; ring]
      have htri : |s * (p.1 - z.1) + (1 - s) * (q.1 - z.1)| ≤
          s * |p.1 - z.1| + (1 - s) * |q.1 - z.1| := by
        calc |s * (p.1 - z.1) + (1 - s) * (q.1 - z.1)|
            ≤ |s * (p.1 - z.1)| + |(1 - s) * (q.1 - z.1)| := abs_add_le _ _
          _ = s * |p.1 - z.1| + (1 - s) * |q.1 - z.1| := by
              rw [abs_mul, abs_of_nonneg hs.1, abs_mul, abs_of_nonneg (show 0 ≤ 1 - s by linarith [hs.2])]
      have h1 : s * |p.1 - z.1| ≤ 1 * norm2 (p - z) :=
        mul_le_mul hs.2 (abs_fst_le_norm2_3b3 (p - z)) (abs_nonneg _) zero_le_one
      have h2 : (1 - s) * |q.1 - z.1| ≤ 1 * norm2 (q - z) :=
        mul_le_mul (by linarith [hs.1]) (abs_fst_le_norm2_3b3 (q - z)) (abs_nonneg _) zero_le_one
      linarith
    exact mul_le_mul (hcos.trans hconv) (abs_fst_le_norm2_3b3 (p - q)) (abs_nonneg _)
      (add_nonneg (norm2_nn_3b3 _) (norm2_nn_3b3 _))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hg_d s).hasDerivWithinAt)
    (fun s hs => hg_bound s hs) (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg10 : g 1 - g 0 = Real.sin p.1 - Real.sin q.1 - Real.cos z.1 * (p.1 - q.1) := by
    dsimp [g, Δ]; simp only [one_mul, zero_mul, add_zero, mul_zero, sub_zero]; ring_nf
  rw [hg10, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  have hAd_nn : 0 ≤ A * d.entry i.natAbs := mul_nonneg hA.le hd_nn
  calc A * d.entry i.natAbs * |Real.sin p.1 - Real.sin q.1 - Real.cos z.1 * (p.1 - q.1)|
      ≤ A * d.entry i.natAbs * ((norm2 (p - z) + norm2 (q - z)) * norm2 (p - q)) :=
        mul_le_mul_of_nonneg_left hmvt hAd_nn
    _ = A * d.entry i.natAbs * (norm2 (p - z) + norm2 (q - z)) * norm2 (p - q) := by ring

/-! ### 2. Transfer Matrix `revTransfer`, Exact Duhamel Identity, and Eq. (8) Bound -/

/-- Explicit adjugate inverse on `SL₂(ℝ)`. -/
def sl2Inv_3b3 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

private lemma mul_sl2Inv_3b3 {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    M * sl2Inv_3b3 M = 1 := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2Inv_3b3, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith only [hd]

private lemma sl2Inv_mul_3b3 {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    sl2Inv_3b3 M * M = 1 := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2Inv_3b3, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith only [hd]

/-- Forward transfer matrix from reverse index `l` (`n - l`) to `j` (`n - j`) along `z k`. -/
noncomputable def revTransfer (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) (n l j : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  scheduleLiftDerivIter A d i₀ (n - j) z₀ * sl2Inv_3b3 (scheduleLiftDerivIter A d i₀ (n - l) z₀)

lemma det_scheduleLiftDerivIter_3b3 (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) (k : ℕ) :
    (scheduleLiftDerivIter A d i₀ k z₀).det = 1 := by
  induction k with
  | zero => simp [scheduleLiftDerivIter]
  | succ m ihm =>
    simp only [scheduleLiftDerivIter, Matrix.det_mul, ihm, mul_one]
    simp [scheduleLiftDeriv, Matrix.det_fin_two]

lemma revTransfer_self (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) (n j : ℕ) :
    revTransfer A d i₀ z₀ n j j = 1 :=
  mul_sl2Inv_3b3 (det_scheduleLiftDerivIter_3b3 A d i₀ z₀ (n - j))

lemma revTransfer_det (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) (n l j : ℕ) :
    (revTransfer A d i₀ z₀ n l j).det = 1 := by
  unfold revTransfer
  have hdet_inv : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (sl2Inv_3b3 M).det = M.det := fun M => by
    simp [sl2Inv_3b3, Matrix.det_fin_two]; ring
  rw [Matrix.det_mul, det_scheduleLiftDerivIter_3b3, one_mul, hdet_inv,
    det_scheduleLiftDerivIter_3b3]

lemma revTransfer_step_left (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ)
    {n l j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    scheduleLiftDeriv A d (i₀ + ((n - j : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - j) z₀) *
      revTransfer A d i₀ z₀ n l j = revTransfer A d i₀ z₀ n l (j - 1) := by
  unfold revTransfer; rw [← Matrix.mul_assoc]; congr 1
  rw [show n - (j - 1) = (n - j) + 1 by omega, scheduleLiftDerivIter]

/-- Exact discrete Duhamel / variation-of-constants identity from reverse index `N` down to `j`. -/
lemma rev_duhamel_formula (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ)
    (n : ℕ) (v : ℕ → ℝ × ℝ) {j N : ℕ} (hjN : j ≤ N) (hNn : N ≤ n) :
    v j = matApp (revTransfer A d i₀ z₀ n N j) (v N) +
      ∑ m ∈ Finset.Ioc j N, matApp (revTransfer A d i₀ z₀ n (m - 1) j)
        (v (m - 1) - matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ))
          (scheduleLiftIter A d i₀ (n - m) z₀)) (v m)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjN
  induction k generalizing j with
  | zero =>
    have hEq : j = N := by omega
    subst hEq; simp [revTransfer_self, matApp]
  | succ k ih =>
    have hrec := ih (by omega : j + 1 ≤ N) (by omega)
    have hjn : j + 1 ≤ n := by omega
    let D_step := scheduleLiftDeriv A d (i₀ + ((n - (j + 1) : ℕ) : ℤ))
      (scheduleLiftIter A d i₀ (n - (j + 1)) z₀)
    let r_j1 := v j - matApp D_step (v (j + 1))
    rw [show v j = matApp D_step (v (j + 1)) + r_j1 by dsimp [r_j1]; abel,
      hrec, matApp_add_3b3, matApp_sum_3b3]
    have hstep1 : matApp D_step (matApp (revTransfer A d i₀ z₀ n N (j + 1)) (v N)) =
        matApp (revTransfer A d i₀ z₀ n N j) (v N) := by
      rw [← matApp_mul]
      simpa only [Nat.add_sub_cancel] using congrArg (fun M => matApp M (v N))
        (revTransfer_step_left A d i₀ z₀ (l := N) (j := j + 1) (by omega) hjn)
    have hstep_sum : ∑ m ∈ Finset.Ioc (j + 1) N,
          matApp D_step (matApp (revTransfer A d i₀ z₀ n (m - 1) (j + 1))
            (v (m - 1) - matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ))
              (scheduleLiftIter A d i₀ (n - m) z₀)) (v m))) =
        ∑ m ∈ Finset.Ioc (j + 1) N,
          matApp (revTransfer A d i₀ z₀ n (m - 1) j)
            (v (m - 1) - matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ))
              (scheduleLiftIter A d i₀ (n - m) z₀)) (v m)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← matApp_mul]
      simpa only [Nat.add_sub_cancel] using congrArg (fun M => matApp M _)
        (revTransfer_step_left A d i₀ z₀ (l := m - 1) (j := j + 1) (by omega) hjn)
    have hIoc : Finset.Ioc j N = insert (j + 1) (Finset.Ioc (j + 1) N) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hstep1, hstep_sum, hIoc, Finset.sum_insert (by simp : j + 1 ∉ Finset.Ioc (j + 1) N)]
    have hr : matApp (revTransfer A d i₀ z₀ n j j) r_j1 = r_j1 := by
      rw [revTransfer_self]; ext <;> simp [matApp]
    simp only [Nat.add_sub_cancel]; rw [hr]; abel

lemma matApp_revTransfer_of_derivIter (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ v₀ : ℝ × ℝ)
    (n l j : ℕ) :
    matApp (revTransfer A d i₀ z₀ n l j) (matApp (scheduleLiftDerivIter A d i₀ (n - l) z₀) v₀) =
      matApp (scheduleLiftDerivIter A d i₀ (n - j) z₀) v₀ := by
  unfold revTransfer
  rw [← matApp_mul, Matrix.mul_assoc,
    sl2Inv_mul_3b3 (det_scheduleLiftDerivIter_3b3 A d i₀ z₀ (n - l)), Matrix.mul_one]

/-- Eq. (8) transfer matrix bound: `‖T(l, j) v‖ ≤ 2 |d₀| K_b² exp(1.001 χ₀ (l - j) + 0.002 χ₀ j) ‖v‖`. -/
lemma norm2_revTransfer_le {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E_init Y_init : ℝ × ℝ}
    {n : ℕ} {d₀ K_b χ₀ : ℝ}
    (hχ₀ : 0 < χ₀) (hKb : 0 ≤ K_b) (hbr : d₀ * det2 E_init Y_init = 1)
    (hX : ∀ k ≤ n, norm2 (matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) E_init) ≤
      K_b * Real.exp (-(999 / 1000) * χ₀ * (k : ℝ)))
    (hY : ∀ k ≤ n, norm2 (matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) Y_init) ≤
      K_b * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)))
    {j l : ℕ} (hjl : j ≤ l) (hln : l ≤ n) (v : ℝ × ℝ) :
    norm2 (matApp (revTransfer A d i₀ z₀ n l j) v) ≤
      (2 * |d₀| * K_b ^ 2) *
        Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
        norm2 v := by
  let X_k : ℕ → ℝ × ℝ := fun k => matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) E_init
  let Y_k : ℕ → ℝ × ℝ := fun k => matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) Y_init
  have hdet_l : d₀ * det2 (X_k l) (Y_k l) = 1 := by
    dsimp [X_k, Y_k]; rw [det2_matApp, det_scheduleLiftDerivIter_3b3, one_mul]; exact hbr
  have hv_decomp : v = (d₀ * det2 v (Y_k l)) • X_k l + (d₀ * det2 (X_k l) v) • Y_k l := by
    apply Prod.ext
    · have : d₀ * det2 v (Y_k l) * (X_k l).1 + d₀ * det2 (X_k l) v * (Y_k l).1 =
          v.1 * (d₀ * det2 (X_k l) (Y_k l)) := by simp [det2]; ring
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [this, hdet_l, mul_one]
    · have : d₀ * det2 v (Y_k l) * (X_k l).2 + d₀ * det2 (X_k l) v * (Y_k l).2 =
          v.2 * (d₀ * det2 (X_k l) (Y_k l)) := by simp [det2]; ring
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [this, hdet_l, mul_one]
  have hTv : matApp (revTransfer A d i₀ z₀ n l j) v =
      (d₀ * det2 v (Y_k l)) • X_k j + (d₀ * det2 (X_k l) v) • Y_k j := by
    conv_lhs => rw [hv_decomp]
    rw [matApp_add_3b3, matApp_smul_3b3, matApp_smul_3b3,
      matApp_revTransfer_of_derivIter, matApp_revTransfer_of_derivIter]
  rw [hTv]
  have hjn : j ≤ n := hjl.trans hln
  have hv_nn := norm2_nn_3b3 v
  have h1 : norm2 ((d₀ * det2 v (Y_k l)) • X_k j) ≤
      (|d₀| * K_b ^ 2) *
        Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
        norm2 v := by
    rw [norm2_smul_3b3, abs_mul]
    have ha : |det2 v (Y_k l)| ≤ norm2 v * (K_b * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ))) :=
      (abs_det2_le_3b3 _ _).trans (mul_le_mul_of_nonneg_left (hY l hln) hv_nn)
    have hb : |d₀| * |det2 v (Y_k l)| * norm2 (X_k j) ≤
        |d₀| * (norm2 v * (K_b * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))) *
          (K_b * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) (hX j hjn) (norm2_nn_3b3 _) (by positivity)
    have hexp : Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) *
        Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) =
        Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |d₀| * |det2 v (Y_k l)| * norm2 (X_k j) ≤ _ := hb
      _ = (|d₀| * K_b ^ 2) *
            (Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ))) *
            norm2 v := by ring
      _ = _ := by rw [hexp]
  have h2 : norm2 ((d₀ * det2 (X_k l) v) • Y_k j) ≤
      (|d₀| * K_b ^ 2) *
        Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
        norm2 v := by
    rw [norm2_smul_3b3, abs_mul]
    have ha : |det2 (X_k l) v| ≤ (K_b * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))) * norm2 v :=
      (abs_det2_le_3b3 _ _).trans (mul_le_mul_of_nonneg_right (hX l hln) hv_nn)
    have hb : |d₀| * |det2 (X_k l) v| * norm2 (Y_k j) ≤
        |d₀| * ((K_b * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))) * norm2 v) *
          (K_b * Real.exp ((1001 / 1000) * χ₀ * (j : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) (hY j hjn) (norm2_nn_3b3 _) (by positivity)
    have hexp_le : Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) *
        Real.exp ((1001 / 1000) * χ₀ * (j : ℝ)) ≤
        Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [show (j : ℝ) ≤ (l : ℝ) from Nat.cast_le.mpr hjl])
    calc |d₀| * |det2 (X_k l) v| * norm2 (Y_k j) ≤ _ := hb
      _ = (|d₀| * K_b ^ 2) *
            (Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) * Real.exp ((1001 / 1000) * χ₀ * (j : ℝ))) *
            norm2 v := by ring
      _ ≤ (|d₀| * K_b ^ 2) *
            Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
            norm2 v := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hv_nn
  linarith [norm2_add_le_3b3 ((d₀ * det2 v (Y_k l)) • X_k j) ((d₀ * det2 (X_k l) v) • Y_k j)]

/-- Geometric tail sum bound over `Finset.Ioc j N`. -/
lemma sum_Ioc_exp_tail_le {c : ℝ} (hc : 0 < c) {j N : ℕ} (hjN : j ≤ N) :
    ∑ m ∈ Finset.Ioc j N, Real.exp (-c * (m : ℝ)) ≤
      (1 / (1 - Real.exp (-c))) * Real.exp (-c * (j : ℝ)) := by
  have hq_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 0 < 1 - Real.exp (-c) := by linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjN
  clear hjN
  have heq : ∑ m ∈ Finset.Ioc j (j + k), Real.exp (-c * (m : ℝ)) =
      Real.exp (-c * (j : ℝ)) * Real.exp (-c) * ∑ r ∈ Finset.range k, (Real.exp (-c)) ^ r := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hIoc : Finset.Ioc j (j + (k + 1)) = insert (j + k + 1) (Finset.Ioc j (j + k)) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, mul_add, add_comm]
      congr 1
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  rw [heq, geom_sum_eq hq_lt.ne]
  have hgeom : (Real.exp (-c) ^ k - 1) / (Real.exp (-c) - 1) ≤ 1 / (1 - Real.exp (-c)) := by
    rw [show (Real.exp (-c) ^ k - 1) / (Real.exp (-c) - 1) = (1 - Real.exp (-c) ^ k) / (1 - Real.exp (-c)) by
      field_simp [show Real.exp (-c) - 1 ≠ 0 by linarith, h1q.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-c)).le k]) h1q.le
  have hsum_nn : 0 ≤ (Real.exp (-c) ^ k - 1) / (Real.exp (-c) - 1) := by
    rw [← geom_sum_eq hq_lt.ne]; exact Finset.sum_nonneg fun r _ => pow_nonneg (Real.exp_pos (-c)).le r
  calc Real.exp (-c * (j : ℝ)) * Real.exp (-c) * ((Real.exp (-c) ^ k - 1) / (Real.exp (-c) - 1))
      ≤ Real.exp (-c * (j : ℝ)) * 1 * (1 / (1 - Real.exp (-c))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq_lt.le (Real.exp_pos _).le) hgeom hsum_nn (by positivity)
    _ = (1 / (1 - Real.exp (-c))) * Real.exp (-c * (j : ℝ)) := by ring

/-! ### 3. Shared Helpers for Duhamel Norm Propagation and Initial Linear Perturbation -/

private lemma lin_pert_bound {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E₀ Y₀ : ℝ × ℝ}
    {n : ℕ} {δ d₀ χ₀ K_b K_init K_δ ε : ℝ}
    (hδ_pos : 0 < δ) (hχ₀ : 0 < χ₀) (hKb : 0 ≤ K_b) (hKinit : 0 ≤ K_init) (hKδ : 0 ≤ K_δ)
    (hε_nn : 0 ≤ ε) (hbr : d₀ * det2 E₀ Y₀ = 1) (hE0 : norm2 E₀ ≤ K_init)
    (hδ_le : δ ≤ K_δ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hX : ∀ k ≤ n, norm2 (δ • matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) E₀) ≤
      K_b * Real.exp (-(999 / 1000) * χ₀ * (k : ℝ)))
    (hYa : ∀ k ≤ n, norm2 (matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) Y₀) ≤ K_b)
    (w : ℝ × ℝ) (hw : norm2 w ≤ ε * δ) {j : ℕ} (hjn : j ≤ n) :
    norm2 (matApp (revTransfer A d i₀ z₀ n n j) w) ≤
      (|d₀| * K_b * (K_b + K_init * K_δ)) * ε * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) := by
  have hw_dec : w = (d₀ * det2 w Y₀) • E₀ + (d₀ * det2 E₀ w) • Y₀ := by
    apply Prod.ext
    · have : d₀ * det2 w Y₀ * E₀.1 + d₀ * det2 E₀ w * Y₀.1 = w.1 * (d₀ * det2 E₀ Y₀) := by simp [det2]; ring
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [this, hbr, mul_one]
    · have : d₀ * det2 w Y₀ * E₀.2 + d₀ * det2 E₀ w * Y₀.2 = w.2 * (d₀ * det2 E₀ Y₀) := by simp [det2]; ring
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [this, hbr, mul_one]
  have hTn : revTransfer A d i₀ z₀ n n j = scheduleLiftDerivIter A d i₀ (n - j) z₀ := by
    unfold revTransfer; rw [Nat.sub_self, scheduleLiftDerivIter]
    have h1 : sl2Inv_3b3 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Inv_3b3]
    rw [h1, Matrix.mul_one]
  have hT_eq : matApp (revTransfer A d i₀ z₀ n n j) w =
      (d₀ * det2 w Y₀ * δ⁻¹) • (δ • matApp (scheduleLiftDerivIter A d i₀ (n - j) z₀) E₀) +
        (d₀ * det2 E₀ w) • matApp (scheduleLiftDerivIter A d i₀ (n - j) z₀) Y₀ := by
    conv_lhs => rw [hw_dec]
    rw [matApp_add_3b3, matApp_smul_3b3, matApp_smul_3b3, hTn, smul_smul, mul_assoc,
      inv_mul_cancel₀ hδ_pos.ne', mul_one]
  rw [hT_eq]
  have hY0 : norm2 Y₀ ≤ K_b := by simpa [scheduleLiftDerivIter, matApp] using hYa n le_rfl
  have h1 : norm2 ((d₀ * det2 w Y₀ * δ⁻¹) • (δ • matApp (scheduleLiftDerivIter A d i₀ (n - j) z₀) E₀)) ≤
      (|d₀| * K_b * K_b) * ε * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) := by
    rw [norm2_smul_3b3, abs_mul, abs_mul, abs_inv, abs_of_pos hδ_pos]
    have ha : |det2 w Y₀| ≤ (ε * δ) * K_b :=
      (abs_det2_le_3b3 _ _).trans (mul_le_mul hw hY0 (norm2_nn_3b3 _) (mul_nonneg hε_nn hδ_pos.le))
    have hb : |d₀| * |det2 w Y₀| * δ⁻¹ * norm2 (δ • matApp (scheduleLiftDerivIter A d i₀ (n - j) z₀) E₀) ≤
        |d₀| * ((ε * δ) * K_b) * δ⁻¹ * (K_b * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) (inv_nonneg.mpr hδ_pos.le))
        (hX j hjn) (norm2_nn_3b3 _) (by positivity)
    calc _ ≤ _ := hb
      _ = (|d₀| * K_b * K_b) * ε * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) := by field_simp [hδ_pos.ne']
  have h2 : norm2 ((d₀ * det2 E₀ w) • matApp (scheduleLiftDerivIter A d i₀ (n - j) z₀) Y₀) ≤
      (|d₀| * K_b * (K_init * K_δ)) * ε * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) := by
    rw [norm2_smul_3b3, abs_mul]
    have hexp_jn : Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) ≤
        Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [show (j : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hjn])
    have ha : |det2 E₀ w| ≤ K_init * (ε * (K_δ * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)))) :=
      (abs_det2_le_3b3 _ _).trans
        (mul_le_mul hE0 (hw.trans (mul_le_mul_of_nonneg_left
          (hδ_le.trans (mul_le_mul_of_nonneg_left hexp_jn hKδ)) hε_nn)) (norm2_nn_3b3 _) hKinit)
    have hb : |d₀| * |det2 E₀ w| * norm2 (matApp (scheduleLiftDerivIter A d i₀ (n - j) z₀) Y₀) ≤
        |d₀| * (K_init * (ε * (K_δ * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ))))) * K_b :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) (hYa j hjn) (norm2_nn_3b3 _) (by positivity)
    calc _ ≤ _ := hb
      _ = (|d₀| * K_b * (K_init * K_δ)) * ε * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) := by ring
  linarith [norm2_add_le_3b3
    ((d₀ * det2 w Y₀ * δ⁻¹) • (δ • matApp (scheduleLiftDerivIter A d i₀ (n - j) z₀) E₀))
    ((d₀ * det2 E₀ w) • matApp (scheduleLiftDerivIter A d i₀ (n - j) z₀) Y₀)]

private lemma defect_DX_le {A M_d : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ z'₀ E'₀ : ℝ × ℝ}
    {n m : ℕ} {δ : ℝ} (hA : 0 < A) (hMd_nn : 0 ≤ M_d)
    (hd : ∀ k : ℕ, 0 ≤ d.entry k ∧ d.entry k ≤ M_d) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    let D : ℕ → ℝ × ℝ := fun k => scheduleLiftIter A d i₀ (n - k) z'₀ - scheduleLiftIter A d i₀ (n - k) z₀
    let X' : ℕ → ℝ × ℝ := fun k => δ • matApp (scheduleLiftDerivIter A d i₀ (n - k) z'₀) E'₀
    let DF_m := scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z₀)
    norm2 (D (m - 1) - matApp DF_m (D m)) + norm2 (X' (m - 1) - matApp DF_m (X' m)) ≤
      (A * M_d) * (norm2 (D m) + norm2 (X' m)) ^ 2 := by
  intro D X' DF_m
  have hsub : n - (m - 1) = (n - m) + 1 := by omega
  have hd_m := hd (i₀ + ((n - m : ℕ) : ℤ)).natAbs
  have hAd_le : A * d.entry (i₀ + ((n - m : ℕ) : ℤ)).natAbs ≤ A * M_d :=
    mul_le_mul_of_nonneg_left hd_m.2 hA.le
  have hDm : D (m - 1) - matApp DF_m (D m) =
      scheduleLift A d (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z₀ + D m) -
      scheduleLift A d (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z₀) -
      matApp DF_m (D m) := by dsimp [D]; rw [hsub, scheduleLiftIter, scheduleLiftIter, add_sub_cancel]
  have hXm : X' (m - 1) - matApp DF_m (X' m) =
      matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z'₀)) (X' m) -
      matApp DF_m (X' m) := by
    dsimp [X', DF_m]; rw [hsub, scheduleLiftDerivIter, matApp_mul]; simp only [matApp_smul_3b3]
  have hD_le : norm2 (D (m - 1) - matApp DF_m (D m)) ≤ (A * M_d) * norm2 (D m) ^ 2 := by
    rw [hDm]; exact (norm2_scheduleLift_taylor_le A d _ _ _ hA hd_m.1).trans
      (mul_le_mul_of_nonneg_right hAd_le (sq_nonneg _))
  have hX_le : norm2 (X' (m - 1) - matApp DF_m (X' m)) ≤ (A * M_d) * norm2 (D m) * norm2 (X' m) := by
    rw [hXm]; exact (norm2_scheduleLiftDeriv_sub_le A d _ _ _ (X' m) hA hd_m.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAd_le (norm2_nn_3b3 _)) (norm2_nn_3b3 _))
  have hquad : norm2 (D m) ^ 2 + norm2 (D m) * norm2 (X' m) ≤ (norm2 (D m) + norm2 (X' m)) ^ 2 := by
    nlinarith [norm2_nn_3b3 (D m), norm2_nn_3b3 (X' m)]
  have hmul := mul_le_mul_of_nonneg_left hquad (mul_nonneg hA.le hMd_nn)
  linarith

/-! ### 4. Downward Nonlinear Reverse-Time Taylor Induction (`R11` L132–141) -/

/-- Downward nonlinear Taylor induction along an orbit in bin `[χ₀, 1.0001 χ₀]`. -/
theorem reverse_taylor_induction
    {A M_d : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ z'₀ E₀ Y₀ E'₀ : ℝ × ℝ}
    {n : ℕ} {δ t d₀ χ₀ K_b K_init K_δ ε : ℝ}
    (hA : 0 < A) (hMd_ge : 1 ≤ M_d) (hd : ∀ k : ℕ, 0 ≤ d.entry k ∧ d.entry k ≤ M_d)
    (hδ_pos : 0 < δ) (hχ₀ : 0 < χ₀) (hKb : 1 ≤ K_b) (hKinit : 0 ≤ K_init) (hKδ : 0 ≤ K_δ)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1)
    (hbr : d₀ * det2 E₀ Y₀ = 1) (hE0 : norm2 E₀ ≤ K_init)
    (hδ_le : δ ≤ K_δ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hX : ∀ k ≤ n, norm2 (δ • matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) E₀) ≤
      K_b * Real.exp (-(999 / 1000) * χ₀ * (k : ℝ)))
    (hYm : ∀ k ≤ n, norm2 (δ⁻¹ • matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) Y₀) ≤
      K_b * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)))
    (hYa : ∀ k ≤ n, norm2 (matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) Y₀) ≤ K_b)
    (hD_init : norm2 (z'₀ - z₀ - (δ * t) • E₀) ≤ ε * δ)
    (hE_init : norm2 (E'₀ - E₀) ≤ ε) :
    let C_T : ℝ := max 1 (2 * |d₀| * K_b ^ 2)
    let C_err : ℝ := |d₀| * K_b * (K_b + K_init * K_δ)
    let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
    let C_nl : ℝ := C_T * (A * M_d) / (1 - Real.exp (-(719 / 1000) * χ₀))
    let D : ℕ → ℝ × ℝ := fun k => scheduleLiftIter A d i₀ (n - k) z'₀ - scheduleLiftIter A d i₀ (n - k) z₀
    let X : ℕ → ℝ × ℝ := fun k => δ • matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) E₀
    let X' : ℕ → ℝ × ℝ := fun k => δ • matApp (scheduleLiftDerivIter A d i₀ (n - k) z'₀) E'₀
    ∀ j₀ : ℕ, C_nl * C_1 * Real.exp (-(858 / 1000) * χ₀ * (j₀ : ℝ)) ≤ 1 / 2 →
      ∀ j : ℕ, j₀ ≤ j → j ≤ n →
        norm2 (D j) + norm2 (X' j) ≤ C_1 * Real.exp (-(86 / 100) * χ₀ * (j : ℝ)) ∧
        norm2 (D j - t • X j) + norm2 (X' j - X j) ≤
          2 * C_err * ε * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) +
            C_nl * C_1 ^ 2 * Real.exp (-(1718 / 1000) * χ₀ * (j : ℝ)) := by
  intro C_T C_err C_1 C_nl D X X' j₀ hj₀
  have hKb_nn : 0 ≤ K_b := by linarith
  have hMd_nn : 0 ≤ M_d := by linarith
  have hCT_pos : 0 ≤ C_T := le_trans zero_le_one (le_max_left _ _)
  have hCerr_nn : 0 ≤ C_err := by dsimp [C_err]; positivity
  have hC1_nn : 0 ≤ C_1 := by dsimp [C_1]; positivity
  have h1q719 : 0 < 1 - Real.exp (-(719 / 1000) * χ₀) := by
    linarith [Real.exp_lt_one_iff.mpr (show -(719 / 1000) * χ₀ < 0 by linarith)]
  have hCnl_nn : 0 ≤ C_nl := by dsimp [C_nl]; positivity
  have hbr_mag : d₀ * det2 (δ • E₀) (δ⁻¹ • Y₀) = 1 := by
    rw [show det2 (δ • E₀) (δ⁻¹ • Y₀) = det2 E₀ Y₀ by
      unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp [hδ_pos.ne']]
    exact hbr
  have hT_bound : ∀ {j l : ℕ}, j ≤ l → l ≤ n → ∀ v : ℝ × ℝ,
      norm2 (matApp (revTransfer A d i₀ z₀ n l j) v) ≤
        C_T * Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) * norm2 v :=
    fun hjl hln v =>
      (norm2_revTransfer_le hχ₀ hKb_nn hbr_mag (fun k hk => by rw [matApp_smul_3b3]; exact hX k hk)
        (fun k hk => by rw [matApp_smul_3b3]; exact hYm k hk) hjl hln v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
          (norm2_nn_3b3 v))
  have hDn_norm : norm2 (D n - t • X n) ≤ ε * δ := by
    have heq : D n - t • X n = z'₀ - z₀ - (δ * t) • E₀ := by
      dsimp [D, X]; simp [scheduleLiftIter, scheduleLiftDerivIter, matApp, smul_smul, mul_comm]
    rw [heq]; exact hD_init
  have hXn_norm : norm2 (X' n - X n) ≤ ε * δ := by
    have heq : X' n - X n = δ • (E'₀ - E₀) := by
      dsimp [X', X]; simp [scheduleLiftDerivIter, matApp, smul_sub]
    rw [heq, norm2_smul_3b3, abs_of_pos hδ_pos]; nlinarith [hE_init]
  have hind : ∀ k : ℕ, n - k ≥ j₀ → k ≤ n →
      let j := n - k
      norm2 (D j) + norm2 (X' j) ≤ C_1 * Real.exp (-(86 / 100) * χ₀ * (j : ℝ)) ∧
      norm2 (D j - t • X j) + norm2 (X' j - X j) ≤
        2 * C_err * ε * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) +
          C_nl * C_1 ^ 2 * Real.exp (-(1718 / 1000) * χ₀ * (j : ℝ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkj₀ hkn
      set j := n - k
      have hjn : j ≤ n := Nat.sub_le n k
      have hTX_n : matApp (revTransfer A d i₀ z₀ n n j) (X n) = X j := by
        dsimp [X]; rw [matApp_smul_3b3, matApp_revTransfer_of_derivIter]
      let rD : ℕ → ℝ × ℝ := fun m => D (m - 1) - matApp (scheduleLiftDeriv A d
        (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z₀)) (D m)
      let rX : ℕ → ℝ × ℝ := fun m => X' (m - 1) - matApp (scheduleLiftDeriv A d
        (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z₀)) (X' m)
      have hD_err_eq : D j - t • X j = matApp (revTransfer A d i₀ z₀ n n j) (D n - t • X n) +
          ∑ m ∈ Finset.Ioc j n, matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rD m) := by
        have hduh := rev_duhamel_formula A d i₀ z₀ n D hjn le_rfl
        rw [matApp_sub_3b3, matApp_smul_3b3, hTX_n]; dsimp [rD]; rw [hduh]; abel
      have hX_err_eq : X' j - X j = matApp (revTransfer A d i₀ z₀ n n j) (X' n - X n) +
          ∑ m ∈ Finset.Ioc j n, matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rX m) := by
        have hduh := rev_duhamel_formula A d i₀ z₀ n X' hjn le_rfl
        rw [matApp_sub_3b3, hTX_n]; dsimp [rX]; rw [hduh]; abel
      have hlin_D := lin_pert_bound hδ_pos hχ₀ hKb_nn hKinit hKδ hε_nn hbr hE0 hδ_le hX hYa _ hDn_norm hjn
      have hlin_X := lin_pert_bound hδ_pos hχ₀ hKb_nn hKinit hKδ hε_nn hbr hE0 hδ_le hX hYa _ hXn_norm hjn
      have hterm : ∀ m ∈ Finset.Ioc j n,
          norm2 (matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rD m)) +
          norm2 (matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rX m)) ≤
          (C_T * (A * M_d) * C_1 ^ 2 * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ))) *
            Real.exp (-(719 / 1000) * χ₀ * (m : ℝ)) := fun m hm => by
        simp only [Finset.mem_Ioc] at hm
        have hm1 : 1 ≤ m := by omega
        have hih_m := (ih (n - m) (by omega) (by omega) (by omega)).1
        rw [show n - (n - m) = m by omega] at hih_m
        have hT1 := hT_bound (by omega : j ≤ m - 1) (by omega : m - 1 ≤ n) (rD m)
        have hT2 := hT_bound (by omega : j ≤ m - 1) (by omega : m - 1 ≤ n) (rX m)
        have hdef_m : norm2 (rD m) + norm2 (rX m) ≤ (A * M_d) * (norm2 (D m) + norm2 (X' m)) ^ 2 :=
          defect_DX_le hA hMd_nn hd hm1 hm.2
        have hsq_m : (norm2 (D m) + norm2 (X' m)) ^ 2 ≤ C_1 ^ 2 * Real.exp (-(172 / 100) * χ₀ * (m : ℝ)) := by
          have h1 := pow_le_pow_left₀ (add_nonneg (norm2_nn_3b3 _) (norm2_nn_3b3 _)) hih_m 2
          rw [mul_pow, ← Real.exp_natCast_mul] at h1
          rwa [show ((2 : ℕ) : ℝ) * (-(86 / 100) * χ₀ * (m : ℝ)) = -(172 / 100) * χ₀ * (m : ℝ) by
            push_cast; ring] at h1
        have hexp_le :
            Real.exp ((1001 / 1000) * χ₀ * (((m - 1 : ℕ) : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
              Real.exp (-(172 / 100) * χ₀ * (m : ℝ)) ≤
            Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) * Real.exp (-(719 / 1000) * χ₀ * (m : ℝ)) := by
          rw [Nat.cast_sub hm1, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hstep := mul_le_mul_of_nonneg_left
          (hdef_m.trans (mul_le_mul_of_nonneg_left hsq_m (mul_nonneg hA.le hMd_nn)))
          (mul_nonneg hCT_pos (Real.exp_pos ((1001 / 1000) * χ₀ * (((m - 1 : ℕ) : ℝ) - (j : ℝ)) +
            (2 / 1000) * χ₀ * (j : ℝ))).le)
        have hstep2 : (C_T * (A * M_d) * C_1 ^ 2) *
            (Real.exp ((1001 / 1000) * χ₀ * (((m - 1 : ℕ) : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
              Real.exp (-(172 / 100) * χ₀ * (m : ℝ))) ≤
            (C_T * (A * M_d) * C_1 ^ 2) *
            (Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) * Real.exp (-(719 / 1000) * χ₀ * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
        have hstep_eq : C_T * Real.exp ((1001 / 1000) * χ₀ * (((m - 1 : ℕ) : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
            ((A * M_d) * (C_1 ^ 2 * Real.exp (-(172 / 100) * χ₀ * (m : ℝ)))) =
            (C_T * (A * M_d) * C_1 ^ 2) *
            (Real.exp ((1001 / 1000) * χ₀ * (((m - 1 : ℕ) : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
              Real.exp (-(172 / 100) * χ₀ * (m : ℝ))) := by ring
        have hrhs_eq : (C_T * (A * M_d) * C_1 ^ 2) *
            (Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) * Real.exp (-(719 / 1000) * χ₀ * (m : ℝ))) =
            (C_T * (A * M_d) * C_1 ^ 2 * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ))) *
              Real.exp (-(719 / 1000) * χ₀ * (m : ℝ)) := by ring
        linarith only [hT1, hT2, hstep, hstep2, hstep_eq, hrhs_eq]
      have hnl_sum : norm2 (∑ m ∈ Finset.Ioc j n, matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rD m)) +
          norm2 (∑ m ∈ Finset.Ioc j n, matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rX m)) ≤
          C_nl * C_1 ^ 2 * Real.exp (-(1718 / 1000) * χ₀ * (j : ℝ)) := by
        have htri := add_le_add (norm2_sum_le_3b3 (Finset.Ioc j n)
            (fun m => matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rD m)))
          (norm2_sum_le_3b3 (Finset.Ioc j n)
            (fun m => matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rX m)))
        rw [← Finset.sum_add_distrib] at htri
        have htail : ∑ m ∈ Finset.Ioc j n, Real.exp (-(719 / 1000) * χ₀ * (m : ℝ)) ≤
            1 / (1 - Real.exp (-(719 / 1000) * χ₀)) * Real.exp (-(719 / 1000) * χ₀ * (j : ℝ)) := by
          have h := sum_Ioc_exp_tail_le (c := (719 / 1000) * χ₀) (by positivity) hjn
          simpa only [neg_mul] using h
        have hsum_le : ∑ m ∈ Finset.Ioc j n,
            (norm2 (matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rD m)) +
              norm2 (matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rX m))) ≤
            (C_T * (A * M_d) * C_1 ^ 2 * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ))) *
              (1 / (1 - Real.exp (-(719 / 1000) * χ₀)) * Real.exp (-(719 / 1000) * χ₀ * (j : ℝ))) := by
          calc _ ≤ ∑ m ∈ Finset.Ioc j n,
                (C_T * (A * M_d) * C_1 ^ 2 * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ))) *
                  Real.exp (-(719 / 1000) * χ₀ * (m : ℝ)) := Finset.sum_le_sum hterm
            _ = (C_T * (A * M_d) * C_1 ^ 2 * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ))) *
                  ∑ m ∈ Finset.Ioc j n, Real.exp (-(719 / 1000) * χ₀ * (m : ℝ)) := (Finset.mul_sum _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
        have heq_rhs : (C_T * (A * M_d) * C_1 ^ 2 * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ))) *
            (1 / (1 - Real.exp (-(719 / 1000) * χ₀)) * Real.exp (-(719 / 1000) * χ₀ * (j : ℝ))) =
            C_nl * C_1 ^ 2 * Real.exp (-(1718 / 1000) * χ₀ * (j : ℝ)) := by
          have hexp : Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) * Real.exp (-(719 / 1000) * χ₀ * (j : ℝ)) =
              Real.exp (-(1718 / 1000) * χ₀ * (j : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          dsimp [C_nl]
          calc _ = (C_T * (A * M_d) / (1 - Real.exp (-(719 / 1000) * χ₀))) * C_1 ^ 2 *
                (Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) * Real.exp (-(719 / 1000) * χ₀ * (j : ℝ))) := by ring
            _ = _ := by rw [hexp]
        linarith
      have herr_j : norm2 (D j - t • X j) + norm2 (X' j - X j) ≤
          2 * C_err * ε * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) +
            C_nl * C_1 ^ 2 * Real.exp (-(1718 / 1000) * χ₀ * (j : ℝ)) := by
        rw [hD_err_eq, hX_err_eq]
        linarith [norm2_add_le_3b3 (matApp (revTransfer A d i₀ z₀ n n j) (D n - t • X n))
            (∑ m ∈ Finset.Ioc j n, matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rD m)),
          norm2_add_le_3b3 (matApp (revTransfer A d i₀ z₀ n n j) (X' n - X n))
            (∑ m ∈ Finset.Ioc j n, matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rX m))]
      have hboot_j : norm2 (D j) + norm2 (X' j) ≤ C_1 * Real.exp (-(86 / 100) * χ₀ * (j : ℝ)) := by
        have hDj : norm2 (D j) ≤ |t| * norm2 (X j) + norm2 (D j - t • X j) := by
          calc norm2 (D j) = norm2 (t • X j + (D j - t • X j)) := congrArg norm2 (by abel)
            _ ≤ norm2 (t • X j) + norm2 (D j - t • X j) := norm2_add_le_3b3 _ _
            _ = |t| * norm2 (X j) + norm2 (D j - t • X j) := by rw [norm2_smul_3b3]
        have hXj : norm2 (X' j) ≤ norm2 (X j) + norm2 (X' j - X j) := by
          calc norm2 (X' j) = norm2 (X j + (X' j - X j)) := congrArg norm2 (by abel)
            _ ≤ norm2 (X j) + norm2 (X' j - X j) := norm2_add_le_3b3 _ _
        have hexp_le : Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) ≤ Real.exp (-(86 / 100) * χ₀ * (j : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hχ₀, Nat.cast_nonneg (α := ℝ) j])
        have hlin_part : ((|t| + 1) * K_b + 2 * C_err * ε) * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) ≤
            (1 / 2) * C_1 * Real.exp (-(86 / 100) * χ₀ * (j : ℝ)) :=
          mul_le_mul (by dsimp [C_1]; nlinarith only [hCerr_nn, hε_le]) hexp_le (Real.exp_pos _).le (by positivity)
        have hsmall : C_nl * C_1 * Real.exp (-(858 / 1000) * χ₀ * (j : ℝ)) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by nlinarith only [hχ₀, show (j₀ : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hkj₀]))
            (mul_nonneg hCnl_nn hC1_nn)).trans hj₀
        have hnl_part : C_nl * C_1 ^ 2 * Real.exp (-(1718 / 1000) * χ₀ * (j : ℝ)) ≤
            (1 / 2) * C_1 * Real.exp (-(86 / 100) * χ₀ * (j : ℝ)) := by
          rw [show Real.exp (-(1718 / 1000) * χ₀ * (j : ℝ)) =
            Real.exp (-(858 / 1000) * χ₀ * (j : ℝ)) * Real.exp (-(86 / 100) * χ₀ * (j : ℝ)) by
            rw [← Real.exp_add]; congr 1; ring]
          have h1 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ C_1 * Real.exp (-(86 / 100) * χ₀ * (j : ℝ)) by positivity)
          linarith only [h1]
        have hXj_le := mul_le_mul_of_nonneg_left (hX j hjn) (show 0 ≤ |t| + 1 by positivity)
        linarith only [hDj, hXj, herr_j, hlin_part, hnl_part, hXj_le]
      exact ⟨hboot_j, herr_j⟩
  intro j hj₀_le hjn
  simpa only [show n - (n - j) = j by omega] using hind (n - j) (by omega) (Nat.sub_le n j)

/-! ### 5. Forward Transfer from `l = J` to `l = 0` Against the Canonical Unstable Orbit -/

/-- Forward transfer from reverse index `J` down to `j₁` and then `j₁` fixed smooth steps to `0`. -/
theorem forward_transfer_from_tail
    {A M_d : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z₀ z'₀ E₀ Y₀ : ℝ × ℝ} (E'₀ : ℝ × ℝ) {u U : ℕ → ℝ × ℝ}
    {n J j₁ : ℕ} {δ d₀ χ₀ K_b C_1 C_u : ℝ}
    (hA : 0 < A) (hMd_ge : 1 ≤ M_d) (hd : ∀ k : ℕ, 0 ≤ d.entry k ∧ d.entry k ≤ M_d)
    (hδ_pos : 0 < δ) (hχ₀ : 0 < χ₀) (hKb : 1 ≤ K_b) (hC1 : 0 ≤ C_1) (hCu : 0 ≤ C_u)
    (hj₁J : j₁ ≤ J) (hJn : J ≤ n)
    (hbr : d₀ * det2 E₀ Y₀ = 1)
    (hX : ∀ k ≤ n, norm2 (δ • matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) E₀) ≤
      K_b * Real.exp (-(999 / 1000) * χ₀ * (k : ℝ)))
    (hYm : ∀ k ≤ n, norm2 (δ⁻¹ • matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) Y₀) ≤
      K_b * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)))
    (hu_step : ∀ m : ℕ, 1 ≤ m → m ≤ J →
      u (m - 1) = scheduleLift A d (i₀ + ((n - m : ℕ) : ℤ)) (u m))
    (hU_step : ∀ m : ℕ, 1 ≤ m → m ≤ J →
      U (m - 1) = matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (u m)) (U m))
    (hD_boot : ∀ m : ℕ, j₁ ≤ m → m ≤ J →
      norm2 (scheduleLiftIter A d i₀ (n - m) z'₀ - scheduleLiftIter A d i₀ (n - m) z₀) ≤
        C_1 * Real.exp (-(86 / 100) * χ₀ * (m : ℝ)))
    (hu_boot : ∀ m : ℕ, m ≤ J →
      norm2 (u m - scheduleLiftIter A d i₀ (n - m) z₀) + norm2 (U m) ≤
        C_u * Real.exp (-(86 / 100) * χ₀ * (m : ℝ)))
    (hj₁_small :
      let C_T : ℝ := max 1 (2 * |d₀| * K_b ^ 2)
      (C_T * (A * M_d) * (C_1 + C_u) / (1 - Real.exp (-(858 / 1000) * χ₀))) *
        Real.exp (-(858 / 1000) * χ₀ * (j₁ : ℝ)) ≤ 1 / 2) :
    let C_T : ℝ := max 1 (2 * |d₀| * K_b ^ 2)
    let L_step : ℝ := (4 + A * M_d) * (1 + C_u)
    let X' : ℕ → ℝ × ℝ := fun k => δ • matApp (scheduleLiftDerivIter A d i₀ (n - k) z'₀) E'₀
    norm2 (scheduleLiftIter A d i₀ n z'₀ - u 0) + norm2 (X' 0 - U 0) ≤
      L_step ^ j₁ * (2 * C_T * Real.exp ((1001 / 1000) * χ₀ * (J : ℝ)) *
        (norm2 (scheduleLiftIter A d i₀ (n - J) z'₀ - u J) + norm2 (X' J - U J))) := by
  intro C_T L_step X'
  let Δ : ℕ → ℝ × ℝ := fun k => scheduleLiftIter A d i₀ (n - k) z'₀ - u k
  let W : ℕ → ℝ × ℝ := fun k => X' k - U k
  let M_0 : ℝ := norm2 (Δ J) + norm2 (W J)
  have hM0_nn : 0 ≤ M_0 := add_nonneg (norm2_nn_3b3 _) (norm2_nn_3b3 _)
  have hKb_nn : 0 ≤ K_b := by linarith
  have hMd_nn : 0 ≤ M_d := by linarith
  have hCT_nn : 0 ≤ C_T := le_trans zero_le_one (le_max_left _ _)
  have h1q858 : 0 < 1 - Real.exp (-(858 / 1000) * χ₀) := by
    linarith [Real.exp_lt_one_iff.mpr (show -(858 / 1000) * χ₀ < 0 by linarith)]
  have hbr_mag : d₀ * det2 (δ • E₀) (δ⁻¹ • Y₀) = 1 := by
    rw [show det2 (δ • E₀) (δ⁻¹ • Y₀) = det2 E₀ Y₀ by
      unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp [hδ_pos.ne']]
    exact hbr
  have hT_bound : ∀ {j l : ℕ}, j ≤ l → l ≤ n → ∀ v : ℝ × ℝ,
      norm2 (matApp (revTransfer A d i₀ z₀ n l j) v) ≤
        C_T * Real.exp ((1001 / 1000) * χ₀ * ((l : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) * norm2 v :=
    fun hjl hln v =>
      (norm2_revTransfer_le hχ₀ hKb_nn hbr_mag (fun k hk => by rw [matApp_smul_3b3]; exact hX k hk)
        (fun k hk => by rw [matApp_smul_3b3]; exact hYm k hk) hjl hln v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
          (norm2_nn_3b3 v))
  let rΔ : ℕ → ℝ × ℝ := fun m => Δ (m - 1) - matApp (scheduleLiftDeriv A d
    (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z₀)) (Δ m)
  let rW : ℕ → ℝ × ℝ := fun m => W (m - 1) - matApp (scheduleLiftDeriv A d
    (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z₀)) (W m)
  have hdef_DW : ∀ m : ℕ, 1 ≤ m → j₁ ≤ m → m ≤ J →
      norm2 (rΔ m) + norm2 (rW m) ≤
        (A * M_d) * (C_1 + C_u) * Real.exp (-(86 / 100) * χ₀ * (m : ℝ)) * (norm2 (Δ m) + norm2 (W m)) := by
    intro m hm1 hmj₁ hmJ
    have hsub : n - (m - 1) = (n - m) + 1 := by omega
    have hd_m := hd (i₀ + ((n - m : ℕ) : ℤ)).natAbs
    have hAd_le : A * d.entry (i₀ + ((n - m : ℕ) : ℤ)).natAbs ≤ A * M_d :=
      mul_le_mul_of_nonneg_left hd_m.2 hA.le
    have hΔ_le : norm2 (rΔ m) ≤
        (A * M_d) * (norm2 (scheduleLiftIter A d i₀ (n - m) z'₀ - scheduleLiftIter A d i₀ (n - m) z₀) +
          norm2 (u m - scheduleLiftIter A d i₀ (n - m) z₀)) * norm2 (Δ m) := by
      have heq : rΔ m = scheduleLift A d (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z'₀) -
          scheduleLift A d (i₀ + ((n - m : ℕ) : ℤ)) (u m) -
          matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z₀))
            (scheduleLiftIter A d i₀ (n - m) z'₀ - u m) := by
        dsimp [rΔ, Δ]; rw [hsub, scheduleLiftIter, hu_step m hm1 hmJ]
      rw [heq]
      exact (norm2_scheduleLift_diff_taylor_le A d _ _ _ _ hA hd_m.1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAd_le
          (add_nonneg (norm2_nn_3b3 _) (norm2_nn_3b3 _))) (norm2_nn_3b3 _))
    have hW_le : norm2 (rW m) ≤
        (A * M_d) * norm2 (scheduleLiftIter A d i₀ (n - m) z'₀ - scheduleLiftIter A d i₀ (n - m) z₀) * norm2 (W m) +
        (A * M_d) * norm2 (Δ m) * norm2 (U m) := by
      have heq : rW m =
          (matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z'₀)) (W m) -
            matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z₀)) (W m)) +
          (matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z'₀)) (U m) -
            matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (u m)) (U m)) := by
        dsimp [rW, W, X']; rw [hsub, scheduleLiftDerivIter, matApp_mul, hU_step m hm1 hmJ]
        simp only [matApp_sub_3b3, matApp_smul_3b3]; abel
      rw [heq]
      exact (norm2_add_le_3b3 _ _).trans (add_le_add
        ((norm2_scheduleLiftDeriv_sub_le A d _ _ _ (W m) hA hd_m.1).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAd_le (norm2_nn_3b3 _)) (norm2_nn_3b3 _)))
        ((norm2_scheduleLiftDeriv_sub_le A d _ _ _ (U m) hA hd_m.1).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAd_le (norm2_nn_3b3 _)) (norm2_nn_3b3 _))))
    have hD_m := hD_boot m hmj₁ hmJ
    have hu_m := hu_boot m hmJ
    have hAd_nn : 0 ≤ A * M_d := mul_nonneg hA.le hMd_nn
    have h1 : (A * M_d) * (norm2 (scheduleLiftIter A d i₀ (n - m) z'₀ - scheduleLiftIter A d i₀ (n - m) z₀) +
        norm2 (u m - scheduleLiftIter A d i₀ (n - m) z₀) + norm2 (U m)) * norm2 (Δ m) ≤
        (A * M_d) * ((C_1 + C_u) * Real.exp (-(86 / 100) * χ₀ * (m : ℝ))) * norm2 (Δ m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hAd_nn) (norm2_nn_3b3 _)
    have h2 : (A * M_d) * norm2 (scheduleLiftIter A d i₀ (n - m) z'₀ - scheduleLiftIter A d i₀ (n - m) z₀) * norm2 (W m) ≤
        (A * M_d) * ((C_1 + C_u) * Real.exp (-(86 / 100) * χ₀ * (m : ℝ))) * norm2 (W m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith [norm2_nn_3b3 (u m - scheduleLiftIter A d i₀ (n - m) z₀), norm2_nn_3b3 (U m)]) hAd_nn)
        (norm2_nn_3b3 _)
    linarith
  -- Step 1: Downward bootstrap induction from `J` to `j₁`
  have hind : ∀ k : ℕ, J - k ≥ j₁ → k ≤ J →
      let j := J - k
      norm2 (Δ j) + norm2 (W j) ≤
        2 * C_T * M_0 * Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkj₁ hkJ
      set j := J - k
      have hjJ : j ≤ J := Nat.sub_le J k
      have hlin : norm2 (matApp (revTransfer A d i₀ z₀ n J j) (Δ J)) +
          norm2 (matApp (revTransfer A d i₀ z₀ n J j) (W J)) ≤
          C_T * M_0 * Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) := by
        dsimp [M_0]; linarith [hT_bound hjJ hJn (Δ J), hT_bound hjJ hJn (W J)]
      have hterm : ∀ m ∈ Finset.Ioc j J,
          norm2 (matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rΔ m)) +
          norm2 (matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rW m)) ≤
          (2 * C_T * M_0 * Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
            (C_T * (A * M_d) * (C_1 + C_u))) * Real.exp (-(858 / 1000) * χ₀ * (m : ℝ)) := fun m hm => by
        simp only [Finset.mem_Ioc] at hm
        have hm1 : 1 ≤ m := by omega
        have hih_m := ih (J - m) (by omega) (by omega) (by omega)
        rw [show J - (J - m) = m by omega] at hih_m
        have hT1 := hT_bound (by omega : j ≤ m - 1) (by omega : m - 1 ≤ n) (rΔ m)
        have hT2 := hT_bound (by omega : j ≤ m - 1) (by omega : m - 1 ≤ n) (rW m)
        have hdef_m := hdef_DW m hm1 (by omega) hm.2
        have hstep1 : C_T * Real.exp ((1001 / 1000) * χ₀ * (((m - 1 : ℕ) : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
            (norm2 (rΔ m) + norm2 (rW m)) ≤
            C_T * Real.exp ((1001 / 1000) * χ₀ * (((m - 1 : ℕ) : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
            ((A * M_d) * (C_1 + C_u) * Real.exp (-(86 / 100) * χ₀ * (m : ℝ)) *
              (2 * C_T * M_0 * Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (m : ℝ)) + (2 / 1000) * χ₀ * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (hdef_m.trans (mul_le_mul_of_nonneg_left hih_m (by positivity))) (by positivity)
        have hexp_le :
            Real.exp ((1001 / 1000) * χ₀ * (((m - 1 : ℕ) : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
              Real.exp (-(86 / 100) * χ₀ * (m : ℝ)) *
              Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (m : ℝ)) + (2 / 1000) * χ₀ * (m : ℝ)) ≤
            Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
              Real.exp (-(858 / 1000) * χ₀ * (m : ℝ)) := by
          rw [Nat.cast_sub hm1, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hstep2 := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ 2 * C_T * M_0 * (C_T * (A * M_d) * (C_1 + C_u)) by positivity)
        linarith
      have hsmall_j : (C_T * (A * M_d) * (C_1 + C_u) / (1 - Real.exp (-(858 / 1000) * χ₀))) *
          Real.exp (-(858 / 1000) * χ₀ * (j : ℝ)) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [show (j₁ : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hkj₁])) (by positivity)).trans hj₁_small
      have hsum_le : norm2 (∑ m ∈ Finset.Ioc j J, matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rΔ m)) +
          norm2 (∑ m ∈ Finset.Ioc j J, matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rW m)) ≤
          C_T * M_0 * Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) := by
        have htri := add_le_add (norm2_sum_le_3b3 (Finset.Ioc j J)
            (fun m => matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rΔ m)))
          (norm2_sum_le_3b3 (Finset.Ioc j J)
            (fun m => matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rW m)))
        rw [← Finset.sum_add_distrib] at htri
        have htail : ∑ m ∈ Finset.Ioc j J, Real.exp (-(858 / 1000) * χ₀ * (m : ℝ)) ≤
            1 / (1 - Real.exp (-(858 / 1000) * χ₀)) * Real.exp (-(858 / 1000) * χ₀ * (j : ℝ)) := by
          have h := sum_Ioc_exp_tail_le (c := (858 / 1000) * χ₀) (by positivity) hjJ
          simpa only [neg_mul] using h
        have hs1 : ∑ m ∈ Finset.Ioc j J,
            (norm2 (matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rΔ m)) +
              norm2 (matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rW m))) ≤
            (2 * C_T * M_0 * Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
              (C_T * (A * M_d) * (C_1 + C_u))) *
            (1 / (1 - Real.exp (-(858 / 1000) * χ₀)) * Real.exp (-(858 / 1000) * χ₀ * (j : ℝ))) := by
          calc _ ≤ ∑ m ∈ Finset.Ioc j J,
                (2 * C_T * M_0 * Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
                  (C_T * (A * M_d) * (C_1 + C_u))) * Real.exp (-(858 / 1000) * χ₀ * (m : ℝ)) :=
                Finset.sum_le_sum hterm
            _ = (2 * C_T * M_0 * Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
                  (C_T * (A * M_d) * (C_1 + C_u))) *
                ∑ m ∈ Finset.Ioc j J, Real.exp (-(858 / 1000) * χ₀ * (m : ℝ)) := (Finset.mul_sum _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
        have hs2 := mul_le_mul_of_nonneg_left hsmall_j
          (show 0 ≤ 2 * C_T * M_0 * Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) by positivity)
        have heq_fac : (2 * C_T * M_0 * Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ)) *
            (C_T * (A * M_d) * (C_1 + C_u))) *
            (1 / (1 - Real.exp (-(858 / 1000) * χ₀)) * Real.exp (-(858 / 1000) * χ₀ * (j : ℝ))) =
            (2 * C_T * M_0 * Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (j : ℝ)) + (2 / 1000) * χ₀ * (j : ℝ))) *
            ((C_T * (A * M_d) * (C_1 + C_u) / (1 - Real.exp (-(858 / 1000) * χ₀))) *
              Real.exp (-(858 / 1000) * χ₀ * (j : ℝ))) := by ring
        linarith
      have hΔ_duh : Δ j = matApp (revTransfer A d i₀ z₀ n J j) (Δ J) +
          ∑ m ∈ Finset.Ioc j J, matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rΔ m) :=
        rev_duhamel_formula A d i₀ z₀ n Δ hjJ hJn
      have hW_duh : W j = matApp (revTransfer A d i₀ z₀ n J j) (W J) +
          ∑ m ∈ Finset.Ioc j J, matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rW m) :=
        rev_duhamel_formula A d i₀ z₀ n W hjJ hJn
      change norm2 (Δ j) + norm2 (W j) ≤ _
      rw [hΔ_duh, hW_duh]
      linarith only [hlin, hsum_le,
        norm2_add_le_3b3 (matApp (revTransfer A d i₀ z₀ n J j) (Δ J))
          (∑ m ∈ Finset.Ioc j J, matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rΔ m)),
        norm2_add_le_3b3 (matApp (revTransfer A d i₀ z₀ n J j) (W J))
          (∑ m ∈ Finset.Ioc j J, matApp (revTransfer A d i₀ z₀ n (m - 1) j) (rW m))]
  have hj₁_bound : norm2 (Δ j₁) + norm2 (W j₁) ≤
      2 * C_T * Real.exp ((1001 / 1000) * χ₀ * (J : ℝ)) * M_0 := by
    have hres := hind (J - j₁) (by omega) (Nat.sub_le J j₁)
    rw [show J - (J - j₁) = j₁ by omega] at hres
    have hexp_le : Real.exp ((1001 / 1000) * χ₀ * ((J : ℝ) - (j₁ : ℝ)) + (2 / 1000) * χ₀ * (j₁ : ℝ)) ≤
        Real.exp ((1001 / 1000) * χ₀ * (J : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j₁])
    have h1 := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ 2 * C_T * M_0 by positivity)
    linarith
  -- Step 2: `j₁` smooth forward steps from `j₁` down to `0`
  have hone_step : ∀ m : ℕ, 1 ≤ m → m ≤ J →
      norm2 (Δ (m - 1)) + norm2 (W (m - 1)) ≤ L_step * (norm2 (Δ m) + norm2 (W m)) := fun m hm1 hmJ => by
    have hsub : n - (m - 1) = (n - m) + 1 := by omega
    have hd_m := hd (i₀ + ((n - m : ℕ) : ℤ)).natAbs
    have hAd_le : A * d.entry (i₀ + ((n - m : ℕ) : ℤ)).natAbs ≤ A * M_d :=
      mul_le_mul_of_nonneg_left hd_m.2 hA.le
    have hΔ_s : norm2 (Δ (m - 1)) ≤ (4 + A * M_d) * norm2 (Δ m) := by
      rw [show Δ (m - 1) = scheduleLift A d (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z'₀) -
        scheduleLift A d (i₀ + ((n - m : ℕ) : ℤ)) (u m) by dsimp [Δ]; rw [hsub, scheduleLiftIter, hu_step m hm1 hmJ]]
      exact (norm2_scheduleLift_sub_le A d _ _ _ hA hd_m.1).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm2_nn_3b3 _))
    have hU_m : norm2 (U m) ≤ C_u := by
      have hexp1 : Real.exp (-(86 / 100) * χ₀ * (m : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      nlinarith [hu_boot m hmJ, norm2_nn_3b3 (u m - scheduleLiftIter A d i₀ (n - m) z₀)]
    have hW_s : norm2 (W (m - 1)) ≤ (4 + A * M_d) * norm2 (W m) + (A * M_d) * C_u * norm2 (Δ m) := by
      have heq : W (m - 1) =
          matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z'₀)) (W m) +
          (matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (n - m) z'₀)) (U m) -
           matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (u m)) (U m)) := by
        dsimp [W, X']
        rw [hsub, scheduleLiftDerivIter, matApp_mul, hU_step m hm1 hmJ]
        simp only [matApp_sub_3b3, matApp_smul_3b3]; abel
      rw [heq]
      have h1 : norm2 (matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ))
          (scheduleLiftIter A d i₀ (n - m) z'₀)) (W m)) ≤ (4 + A * M_d) * norm2 (W m) :=
        (norm2_scheduleLiftDeriv_le A d _ _ (W m) hA hd_m.1).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hAd_le]) (norm2_nn_3b3 _))
      have h2 : norm2 (matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ))
          (scheduleLiftIter A d i₀ (n - m) z'₀)) (U m) -
          matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (u m)) (U m)) ≤
          (A * M_d) * norm2 (Δ m) * norm2 (U m) :=
        (norm2_scheduleLiftDeriv_sub_le A d (i₀ + ((n - m : ℕ) : ℤ))
          (scheduleLiftIter A d i₀ (n - m) z'₀) (u m) (U m) hA hd_m.1).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAd_le (norm2_nn_3b3 _)) (norm2_nn_3b3 _))
      have h2' : (A * M_d) * norm2 (Δ m) * norm2 (U m) ≤ (A * M_d) * C_u * norm2 (Δ m) :=
        (mul_le_mul_of_nonneg_left hU_m (mul_nonneg (mul_nonneg hA.le hMd_nn) (norm2_nn_3b3 _))).trans_eq (by ring)
      exact (norm2_add_le_3b3 _ _).trans (add_le_add h1 (h2.trans h2'))
    have hΔ_coeff : (4 + A * M_d) * norm2 (Δ m) + (A * M_d) * C_u * norm2 (Δ m) ≤ L_step * norm2 (Δ m) := by
      dsimp [L_step]; nlinarith only [norm2_nn_3b3 (Δ m), hCu]
    have hW_coeff : (4 + A * M_d) * norm2 (W m) ≤ L_step * norm2 (W m) := by
      dsimp [L_step]
      have h1 : (4 + A * M_d) * 1 ≤ (4 + A * M_d) * (1 + C_u) :=
        mul_le_mul_of_nonneg_left (by linarith only [hCu]) (by linarith only [mul_nonneg hA.le hMd_nn])
      simpa only [mul_one] using mul_le_mul_of_nonneg_right h1 (norm2_nn_3b3 (W m))
    linarith only [hΔ_s, hW_s, hΔ_coeff, hW_coeff]
  have hsteps : ∀ r : ℕ, r ≤ J →
      norm2 (Δ 0) + norm2 (W 0) ≤ L_step ^ r * (norm2 (Δ r) + norm2 (W r)) := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ihr =>
      intro hrJ
      have h1 : norm2 (Δ r) + norm2 (W r) ≤ L_step * (norm2 (Δ (r + 1)) + norm2 (W (r + 1))) := by
        simpa only [Nat.add_sub_cancel] using hone_step (r + 1) (by omega) hrJ
      have hL_nn : 0 ≤ L_step := by dsimp [L_step]; positivity
      calc norm2 (Δ 0) + norm2 (W 0)
          ≤ L_step ^ r * (norm2 (Δ r) + norm2 (W r)) := ihr (by omega)
        _ ≤ L_step ^ r * (L_step * (norm2 (Δ (r + 1)) + norm2 (W (r + 1)))) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg hL_nn r)
        _ = L_step ^ (r + 1) * (norm2 (Δ (r + 1)) + norm2 (W (r + 1))) := by rw [pow_succ]; ring
  have hL_nn : 0 ≤ L_step := by dsimp [L_step]; positivity
  simpa only [Δ, W, M_0, Nat.sub_zero] using
    (hsteps j₁ hj₁J).trans (mul_le_mul_of_nonneg_left hj₁_bound (pow_nonneg hL_nn j₁))

/-- Combined Stage 3b.3 master theorem: bounds `‖z'_n - u_0‖ + ‖X'_0 - U_0‖` by
`C_final * (ε * exp(0.002 * χ₀ * J) + exp(-0.717 * χ₀ * J))`, with `j₁` and `C_final`
depending only on the uniform bin parameters (independent of `n, J, δ, ε`). -/
theorem reverse_taylor_to_canonical_endpoint
    {A M_d : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z₀ z'₀ E₀ Y₀ E'₀ : ℝ × ℝ} {u U : ℕ → ℝ × ℝ}
    {n J j₁ : ℕ} {δ t d₀ χ₀ K_b K_init K_δ C_u C_u2 ε : ℝ}
    (hA : 0 < A) (hMd_ge : 1 ≤ M_d) (hd : ∀ k : ℕ, 0 ≤ d.entry k ∧ d.entry k ≤ M_d)
    (hδ_pos : 0 < δ) (hχ₀ : 0 < χ₀) (hKb : 1 ≤ K_b) (hKinit : 0 ≤ K_init) (hKδ : 0 ≤ K_δ)
    (hCu : 0 ≤ C_u) (_hCu2 : 0 ≤ C_u2) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1)
    (hj₁J : j₁ ≤ J) (hJn : J ≤ n)
    (hbr : d₀ * det2 E₀ Y₀ = 1) (hE0 : norm2 E₀ ≤ K_init)
    (hδ_le : δ ≤ K_δ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hX : ∀ k ≤ n, norm2 (δ • matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) E₀) ≤
      K_b * Real.exp (-(999 / 1000) * χ₀ * (k : ℝ)))
    (hYm : ∀ k ≤ n, norm2 (δ⁻¹ • matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) Y₀) ≤
      K_b * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)))
    (hYa : ∀ k ≤ n, norm2 (matApp (scheduleLiftDerivIter A d i₀ (n - k) z₀) Y₀) ≤ K_b)
    (hD_init : norm2 (z'₀ - z₀ - (δ * t) • E₀) ≤ ε * δ)
    (hE_init : norm2 (E'₀ - E₀) ≤ ε)
    (hu_step : ∀ m : ℕ, 1 ≤ m → m ≤ J →
      u (m - 1) = scheduleLift A d (i₀ + ((n - m : ℕ) : ℤ)) (u m))
    (hU_step : ∀ m : ℕ, 1 ≤ m → m ≤ J →
      U (m - 1) = matApp (scheduleLiftDeriv A d (i₀ + ((n - m : ℕ) : ℤ)) (u m)) (U m))
    (hu_boot : ∀ m : ℕ, m ≤ J →
      norm2 (u m - scheduleLiftIter A d i₀ (n - m) z₀) + norm2 (U m) ≤
        C_u * Real.exp (-(86 / 100) * χ₀ * (m : ℝ)))
    (hu_tail :
      let X_J := δ • matApp (scheduleLiftDerivIter A d i₀ (n - J) z₀) E₀
      norm2 (u J - scheduleLiftIter A d i₀ (n - J) z₀ - t • X_J) + norm2 (U J - X_J) ≤
        C_u2 * Real.exp (-(1718 / 1000) * χ₀ * (J : ℝ)))
    (hj₁_small₁ :
      let C_T : ℝ := max 1 (2 * |d₀| * K_b ^ 2)
      let C_err : ℝ := |d₀| * K_b * (K_b + K_init * K_δ)
      let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
      let C_nl : ℝ := C_T * (A * M_d) / (1 - Real.exp (-(719 / 1000) * χ₀))
      C_nl * C_1 * Real.exp (-(858 / 1000) * χ₀ * (j₁ : ℝ)) ≤ 1 / 2)
    (hj₁_small₂ :
      let C_T : ℝ := max 1 (2 * |d₀| * K_b ^ 2)
      let C_err : ℝ := |d₀| * K_b * (K_b + K_init * K_δ)
      let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
      (C_T * (A * M_d) * (C_1 + C_u) / (1 - Real.exp (-(858 / 1000) * χ₀))) *
        Real.exp (-(858 / 1000) * χ₀ * (j₁ : ℝ)) ≤ 1 / 2) :
    let C_T : ℝ := max 1 (2 * |d₀| * K_b ^ 2)
    let C_err : ℝ := |d₀| * K_b * (K_b + K_init * K_δ)
    let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
    let C_nl : ℝ := C_T * (A * M_d) / (1 - Real.exp (-(719 / 1000) * χ₀))
    let L_step : ℝ := (4 + A * M_d) * (1 + C_u)
    let X' : ℕ → ℝ × ℝ := fun k => δ • matApp (scheduleLiftDerivIter A d i₀ (n - k) z'₀) E'₀
    norm2 (scheduleLiftIter A d i₀ n z'₀ - u 0) + norm2 (X' 0 - U 0) ≤
      L_step ^ j₁ * (2 * C_T) *
        (2 * C_err * ε * Real.exp ((2 / 1000) * χ₀ * (J : ℝ)) +
          (C_nl * C_1 ^ 2 + C_u2) * Real.exp (-(717 / 1000) * χ₀ * (J : ℝ))) := by
  intro C_T C_err C_1 C_nl L_step X'
  have hrev := reverse_taylor_induction hA hMd_ge hd hδ_pos hχ₀ hKb hKinit hKδ hε_nn hε_le
    hbr hE0 hδ_le hX hYm hYa hD_init hE_init j₁ hj₁_small₁
  have hD_boot : ∀ m : ℕ, j₁ ≤ m → m ≤ J →
      norm2 (scheduleLiftIter A d i₀ (n - m) z'₀ - scheduleLiftIter A d i₀ (n - m) z₀) ≤
        C_1 * Real.exp (-(86 / 100) * χ₀ * (m : ℝ)) := fun m hmj₁ hmJ => by
    linarith [(hrev m hmj₁ (hmJ.trans hJn)).1, norm2_nn_3b3 (X' m)]
  have hC1_nn : 0 ≤ C_1 := by dsimp [C_1, C_err]; positivity
  have hfwd := forward_transfer_from_tail E'₀ hA hMd_ge hd hδ_pos hχ₀ hKb hC1_nn hCu hj₁J hJn
    hbr hX hYm hu_step hU_step hD_boot hu_boot hj₁_small₂
  have hJ_err := (hrev J hj₁J hJn).2
  set X_J := δ • matApp (scheduleLiftDerivIter A d i₀ (n - J) z₀) E₀
  have hΔJ : norm2 (scheduleLiftIter A d i₀ (n - J) z'₀ - u J) ≤
      norm2 (scheduleLiftIter A d i₀ (n - J) z'₀ - scheduleLiftIter A d i₀ (n - J) z₀ - t • X_J) +
      norm2 (u J - scheduleLiftIter A d i₀ (n - J) z₀ - t • X_J) := by
    rw [show scheduleLiftIter A d i₀ (n - J) z'₀ - u J =
      (scheduleLiftIter A d i₀ (n - J) z'₀ - scheduleLiftIter A d i₀ (n - J) z₀ - t • X_J) -
      (u J - scheduleLiftIter A d i₀ (n - J) z₀ - t • X_J) by abel]
    exact norm2_sub_le_3b3 _ _
  have hWJ : norm2 (X' J - U J) ≤ norm2 (X' J - X_J) + norm2 (U J - X_J) := by
    rw [show X' J - U J = (X' J - X_J) - (U J - X_J) by abel]; exact norm2_sub_le_3b3 _ _
  have hM0_le : norm2 (scheduleLiftIter A d i₀ (n - J) z'₀ - u J) + norm2 (X' J - U J) ≤
      2 * C_err * ε * Real.exp (-(999 / 1000) * χ₀ * (J : ℝ)) +
        (C_nl * C_1 ^ 2 + C_u2) * Real.exp (-(1718 / 1000) * χ₀ * (J : ℝ)) := by linarith
  have hL_nn : 0 ≤ L_step := by dsimp [L_step]; positivity
  have hCT_nn : 0 ≤ C_T := le_trans zero_le_one (le_max_left _ _)
  have hexp1 : Real.exp ((1001 / 1000) * χ₀ * (J : ℝ)) * Real.exp (-(999 / 1000) * χ₀ * (J : ℝ)) =
      Real.exp ((2 / 1000) * χ₀ * (J : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp ((1001 / 1000) * χ₀ * (J : ℝ)) * Real.exp (-(1718 / 1000) * χ₀ * (J : ℝ)) =
      Real.exp (-(717 / 1000) * χ₀ * (J : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left hM0_le
    (show 0 ≤ L_step ^ j₁ * (2 * C_T * Real.exp ((1001 / 1000) * χ₀ * (J : ℝ))) by positivity)
  calc norm2 (scheduleLiftIter A d i₀ n z'₀ - u 0) + norm2 (X' 0 - U 0)
      ≤ L_step ^ j₁ * (2 * C_T * Real.exp ((1001 / 1000) * χ₀ * (J : ℝ)) *
          (norm2 (scheduleLiftIter A d i₀ (n - J) z'₀ - u J) + norm2 (X' J - U J))) := hfwd
    _ = L_step ^ j₁ * (2 * C_T * Real.exp ((1001 / 1000) * χ₀ * (J : ℝ))) *
          (norm2 (scheduleLiftIter A d i₀ (n - J) z'₀ - u J) + norm2 (X' J - U J)) := by ring
    _ ≤ L_step ^ j₁ * (2 * C_T * Real.exp ((1001 / 1000) * χ₀ * (J : ℝ))) *
          (2 * C_err * ε * Real.exp (-(999 / 1000) * χ₀ * (J : ℝ)) +
            (C_nl * C_1 ^ 2 + C_u2) * Real.exp (-(1718 / 1000) * χ₀ * (J : ℝ))) := hmul
    _ = L_step ^ j₁ * (2 * C_T) *
          (2 * C_err * ε * (Real.exp ((1001 / 1000) * χ₀ * (J : ℝ)) *
              Real.exp (-(999 / 1000) * χ₀ * (J : ℝ))) +
            (C_nl * C_1 ^ 2 + C_u2) * (Real.exp ((1001 / 1000) * χ₀ * (J : ℝ)) *
              Real.exp (-(1718 / 1000) * χ₀ * (J : ℝ)))) := by ring
    _ = _ := by rw [hexp1, hexp2]

end SmallParameterStandardMap.Rigidity.R11
