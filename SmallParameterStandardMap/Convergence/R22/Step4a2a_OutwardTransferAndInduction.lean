module

public import SmallParameterStandardMap.Convergence.R22.Step4a1_GermTaylorBounds

@[expose] public section

/-!
# R22 Step 4a2: Outward Transfer, Perturbed Induction & Local Form Error (`R21` eq. (9)–(11))

Proves the deterministic outward-comparison estimates of `R21` (`1320a7e0dcfc846c`, L80–112):
1. **Outward transfer bound (`R21` eq. (9)):**
   `eucOpNorm (outTransfer A j i) ≤ 3 * C_B³ * (i + 1) * (2 + i)^C_B * exp(1.005 P_i - 0.995 P_j)`.
2. **Perturbed orbit and transfer induction (`R21` eq. (10)):**
   `norm2 (ΔZ i) ≤ 2 C_B a₀ exp(1.005 P_i)`,
   `norm2 (ΔZ i - T_i ζ) ≤ K_err a₀² exp(2.02 P_i)`,
   `eucOpNorm (T̃_i - T_i) ≤ K_err a₀ exp(2.02 P_i)`.
3. **Record lower bound and quantitative local linear form error (`R21` eq. (11)):**
   `P̃_i ≥ (0.995 / 1.005) P_i - log(2 C_B²) / 1.005` and explicit error bound for
   `|det2 (E 0) (Ẽ 0) - ℒ_N(ζ)|`.
-/

namespace SmallParameterStandardMap.R22.Step4a

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Outward Transfer Matrix & Record Maximum (`R21` eq. (9)) -/

/-- Forward product of `SL(2, ℝ)` outward step matrices from index `j` to `i` (`j ≤ i`). -/
def outTransfer (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (j i : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Nat.recOn (i - j) 1 (fun k prev => A (j + k) * prev)

lemma outTransfer_self (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (j : ℕ) :
    outTransfer A j j = 1 := by
  simp [outTransfer]

lemma outTransfer_succ (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) {j i : ℕ} (hji : j ≤ i) :
    outTransfer A j (i + 1) = A i * outTransfer A j i := by
  unfold outTransfer
  have hsub : i + 1 - j = (i - j) + 1 := by omega
  rw [hsub]
  dsimp only
  rw [show j + (i - j) = i by omega]

lemma outTransfer_comp (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) {j k i : ℕ}
    (hjk : j ≤ k) (hki : k ≤ i) :
    outTransfer A k i * outTransfer A j k = outTransfer A j i := by
  induction i with
  | zero =>
    have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0; subst hj0; simp [outTransfer]
  | succ i ih =>
    by_cases hki' : k ≤ i
    · rw [outTransfer_succ A hki', outTransfer_succ A (hjk.trans hki'), Matrix.mul_assoc, ih hki']
    · have hk_eq : k = i + 1 := by omega
      subst hk_eq; rw [outTransfer_self, Matrix.one_mul]

lemma outTransfer_det {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : ∀ k, (A k).det = 1) {j i : ℕ} (hji : j ≤ i) :
    (outTransfer A j i).det = 1 := by
  induction i with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; simp [outTransfer]
  | succ i ih =>
    by_cases hji' : j ≤ i
    · rw [outTransfer_succ A hji', Matrix.det_mul, hdet i, ih hji', one_mul]
    · have hj_eq : j = i + 1 := by omega
      subst hj_eq; simp [outTransfer]

lemma outTransfer_eval_orbit {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {E : ℕ → ℝ × ℝ}
    (hE : ∀ k, E (k + 1) = matApp (A k) (E k)) :
    ∀ i : ℕ, E i = matApp (outTransfer A 0 i) (E 0)
  | 0 => by simp [outTransfer_self, matApp_one]
  | i + 1 => by rw [hE i, outTransfer_eval_orbit hE i, outTransfer_succ A (Nat.zero_le i), matApp_mul]

/-- Running outward record maximum `P_u = max_{0 ≤ v ≤ u} (-log ‖E_v‖)`. -/
def outRecMax (E : ℕ → ℝ × ℝ) (u : ℕ) : ℝ :=
  Finset.sup' (Finset.range (u + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos u)⟩
    (fun v => -Real.log (norm2 (E v)))

lemma outRecMax_mono (E : ℕ → ℝ × ℝ) {u v : ℕ} (huv : u ≤ v) :
    outRecMax E u ≤ outRecMax E v := by
  refine Finset.sup'_le _ _ fun w hw => ?_
  exact Finset.le_sup' (fun k => -Real.log (norm2 (E k)))
    (Finset.mem_range.mpr (by have := Finset.mem_range.mp hw; omega))

lemma neg_log_norm2_le_outRecMax (E : ℕ → ℝ × ℝ) {v u : ℕ} (hvu : v ≤ u) :
    -Real.log (norm2 (E v)) ≤ outRecMax E u :=
  Finset.le_sup' (fun k => -Real.log (norm2 (E k))) (Finset.mem_range.mpr (by omega))

lemma outRecMax_nonneg {E : ℕ → ℝ × ℝ} (hE0 : norm2 (E 0) = 1) (u : ℕ) :
    0 ≤ outRecMax E u := by
  have h := neg_log_norm2_le_outRecMax E (Nat.zero_le u)
  rw [hE0, Real.log_one, neg_zero] at h
  exact h

lemma norm2_E_pos {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {E : ℕ → ℝ × ℝ}
    (hdet : ∀ k, (A k).det = 1) (hE0 : norm2 (E 0) = 1)
    (hE : ∀ k, E (k + 1) = matApp (A k) (E k)) (u : ℕ) :
    0 < norm2 (E u) := by
  induction u with
  | zero => rw [hE0]; norm_num
  | succ u ih =>
    rw [hE u]
    have hinv : matApp (A u)⁻¹ (matApp (A u) (E u)) = E u := by
      rw [← matApp_mul, Matrix.nonsing_inv_mul _ (by rw [hdet u]; exact isUnit_one), matApp_one]
    by_contra hle
    have h0 : norm2 (matApp (A u) (E u)) = 0 := le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _)
    have hzero : matApp (A u) (E u) = (0, 0) := by
      have hsq : (matApp (A u) (E u)).1 ^ 2 + (matApp (A u) (E u)).2 ^ 2 = 0 := by
        have := congrArg (· ^ 2) h0
        rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity), zero_pow (by norm_num)] at this
        exact this
      ext <;> nlinarith [sq_nonneg (matApp (A u) (E u)).1, sq_nonneg (matApp (A u) (E u)).2]
    rw [hzero] at hinv
    have hE0' : E u = (0, 0) := by simpa [matApp] using hinv.symm
    rw [hE0'] at ih
    simp [norm2, normSq2] at ih

/-- **Outward transfer bound (`R21` eq. (9), L82–87):**
for `0 ≤ j ≤ i ≤ N`, `eucOpNorm (outTransfer A j i)` is bounded by
`3 * C_B ^ 3 * (i + 1) * (2 + i) ^ C_B * exp (1.005 * P_i - 0.995 * P_j)`. -/
theorem outward_transfer_bound {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {E : ℕ → ℝ × ℝ}
    {C_B : ℝ} {N : ℕ} (hCB : 1 ≤ C_B)
    (hdet : ∀ k, (A k).det = 1) (hE0 : norm2 (E 0) = 1)
    (hE : ∀ k, E (k + 1) = matApp (A k) (E k))
    (hE_bd : ∀ u ≤ N, norm2 (E u) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E u))
    (hA_bd : ∀ u ≤ N, eucOpNorm (A u) ≤ C_B * (2 + (u : ℝ)) ^ C_B)
    {j i : ℕ} (hji : j ≤ i) (hiN : i ≤ N) :
    eucOpNorm (outTransfer A j i) ≤
      3 * C_B ^ 3 * ((i : ℝ) + 1) * (2 + (i : ℝ)) ^ C_B *
        Real.exp ((1005 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E j) := by
  let h : ℕ → ℝ := fun u => Real.log (norm2 (E u))
  let e : ℕ → ℝ × ℝ := fun u => (norm2 (E u))⁻¹ • E u
  have he_sq : ∀ u, normSq2 (e u) = 1 := fun u => by
    have hp := norm2_E_pos hdet hE0 hE u
    have h1 : norm2 (e u) = 1 := by
      dsimp [e]; rw [norm2_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have h2 := congrArg (· ^ 2) h1
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at h2
  have hstep_trans : ∀ u, matApp (A u) (e u) = Real.exp (h (u + 1) - h u) • e (u + 1) := fun u => by
    have hp1 := norm2_E_pos hdet hE0 hE u
    have hp2 := norm2_E_pos hdet hE0 hE (u + 1)
    rw [Real.exp_sub, Real.exp_log hp2, Real.exp_log hp1]
    dsimp [e]
    rw [matApp_smul, ← hE u, smul_smul]
    congr 1; field_simp [hp1.ne', hp2.ne']
  let u_off : ℕ → ℝ := fun k =>
    let w := matApp (A k) (rot90 (e k))
    Real.exp (-h k - h (k + 1)) * ((e (k + 1)).1 * w.1 + (e (k + 1)).2 * w.2)
  have hconj : ∀ m : ℕ,
      outTransfer A j (j + m) * heightFrame (e j) (h j) =
        heightFrame (e (j + m)) (h (j + m)) *
          upperUnipot (∑ k ∈ range m, u_off (j + k)) := by
    intro m
    induction m with
    | zero => simp [outTransfer, upperUnipot_zero]
    | succ m ih =>
      rw [show j + (m + 1) = (j + m) + 1 by omega, outTransfer_succ A (by omega),
        Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
        heightFrame_step_upperUnipot (hdet (j + m)) (he_sq (j + m)) (he_sq (j + m + 1))
          (hstep_trans (j + m)),
        Matrix.mul_assoc, upperUnipot_mul, sum_range_succ]
      congr 2; dsimp [u_off]; ring
  have hconj_i := hconj (i - j)
  rw [show j + (i - j) = i by omega] at hconj_i
  set S : ℝ := ∑ k ∈ range (i - j), u_off (j + k)
  let Rmat (v : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![v.1, -v.2; v.2, v.1]
  have hR_norm : ∀ v : ℝ × ℝ, normSq2 v = 1 → eucOpNorm (Rmat v) ≤ 1 := fun v hv => by
    refine eucOpNorm_le_of_norm2_le (Rmat v) zero_le_one fun w => ?_
    rw [one_mul]; unfold norm2 normSq2 Rmat matApp
    have hsq : (v.1 * w.1 + -v.2 * w.2) ^ 2 + (v.2 * w.1 + v.1 * w.2) ^ 2 =
        (v.1 ^ 2 + v.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2) := by ring
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hsq, show v.1 ^ 2 + v.2 ^ 2 = 1 from hv, one_mul]
  have hRT_norm : ∀ v : ℝ × ℝ, normSq2 v = 1 → eucOpNorm (Rmat v)ᵀ ≤ 1 := fun v hv => by
    refine eucOpNorm_le_of_norm2_le (Rmat v)ᵀ zero_le_one fun w => ?_
    rw [one_mul]; unfold norm2 normSq2 Rmat matApp
    have hsq : (v.1 * w.1 + v.2 * w.2) ^ 2 + (-v.2 * w.1 + v.1 * w.2) ^ 2 =
        (v.1 ^ 2 + v.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2) := by ring
    dsimp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hsq, show v.1 ^ 2 + v.2 ^ 2 = 1 from hv, one_mul]
  let M_tri : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.exp (h i - h j), Real.exp (h i + h j) * S;
       0, Real.exp (h j - h i)]
  have hfact : outTransfer A j i = Rmat (e i) * M_tri * (Rmat (e j))ᵀ := by
    have hhf_inv : heightFrame (e j) (h j) *
        (!![Real.exp (-h j), 0; 0, Real.exp (h j)] * (Rmat (e j))ᵀ) = 1 := by
      have hsq : (e j).1 ^ 2 + (e j).2 ^ 2 = 1 := he_sq j
      have hexp1 : Real.exp (h j) * Real.exp (-h j) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hexp2 : Real.exp (-h j) * Real.exp (h j) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp only [heightFrame, Rmat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte] <;>
        nlinarith [hsq, hexp1, hexp2]
    have hmid : (heightFrame (e i) (h i) * upperUnipot S) *
        (!![Real.exp (-h j), 0; 0, Real.exp (h j)] * (Rmat (e j))ᵀ) =
        Rmat (e i) * M_tri * (Rmat (e j))ᵀ := by
      rw [← Matrix.mul_assoc]; congr 1
      have he1 : Real.exp (h i) * Real.exp (-h j) = Real.exp (h i - h j) := by
        rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (h i) * Real.exp (h j) = Real.exp (h i + h j) := (Real.exp_add _ _).symm
      have he3 : Real.exp (-h i) * Real.exp (h j) = Real.exp (h j - h i) := by
        rw [← Real.exp_add]; ring_nf
      ext a b; fin_cases a <;> fin_cases b <;>
        (simp only [heightFrame, upperUnipot, Rmat, M_tri, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Fin.mk_one]; simp only [← he1, ← he2, ← he3]; ring)
    calc outTransfer A j i
        = outTransfer A j i * (heightFrame (e j) (h j) *
            (!![Real.exp (-h j), 0; 0, Real.exp (h j)] * (Rmat (e j))ᵀ)) := by rw [hhf_inv, Matrix.mul_one]
      _ = (outTransfer A j i * heightFrame (e j) (h j)) *
            (!![Real.exp (-h j), 0; 0, Real.exp (h j)] * (Rmat (e j))ᵀ) := by rw [Matrix.mul_assoc]
      _ = Rmat (e i) * M_tri * (Rmat (e j))ᵀ := by rw [hconj_i, hmid]
  have hPi_nn : 0 ≤ outRecMax E i := outRecMax_nonneg hE0 i
  have hPj_nn : 0 ≤ outRecMax E j := outRecMax_nonneg hE0 j
  have hPj_le_Pi : outRecMax E j ≤ outRecMax E i := outRecMax_mono E hji
  have hexp_h_ub : ∀ u ≤ N, Real.exp (h u) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E u) :=
    fun u hu => by dsimp [h]; rw [Real.exp_log (norm2_E_pos hdet hE0 hE u)]; exact hE_bd u hu
  have hexp_negh_ub : ∀ u ≤ i, Real.exp (-h u) ≤ Real.exp (outRecMax E i) := fun u hu =>
    Real.exp_le_exp.mpr (neg_log_norm2_le_outRecMax E hu)
  have hS_bd : |S| ≤ (i : ℝ) * C_B * (2 + (i : ℝ)) ^ C_B * Real.exp (2 * outRecMax E i) := by
    have hterm : ∀ k ∈ range (i - j),
        |u_off (j + k)| ≤ C_B * (2 + (i : ℝ)) ^ C_B * Real.exp (2 * outRecMax E i) := by
      intro k hk
      have hjk_lt : j + k < i := by have := Finset.mem_range.mp hk; omega
      dsimp [u_off]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hcs : |(e (j + k + 1)).1 * (matApp (A (j + k)) (rot90 (e (j + k)))).1 +
            (e (j + k + 1)).2 * (matApp (A (j + k)) (rot90 (e (j + k)))).2| ≤
          eucOpNorm (A (j + k)) := by
        have hdot : |(e (j + k + 1)).1 * (matApp (A (j + k)) (rot90 (e (j + k)))).1 +
              (e (j + k + 1)).2 * (matApp (A (j + k)) (rot90 (e (j + k)))).2| ≤
            norm2 (e (j + k + 1)) * norm2 (matApp (A (j + k)) (rot90 (e (j + k)))) := by
          have hsq : ((e (j + k + 1)).1 * (matApp (A (j + k)) (rot90 (e (j + k)))).1 +
                (e (j + k + 1)).2 * (matApp (A (j + k)) (rot90 (e (j + k)))).2) ^ 2 ≤
              normSq2 (e (j + k + 1)) * normSq2 (matApp (A (j + k)) (rot90 (e (j + k)))) := by
            unfold normSq2
            nlinarith [sq_nonneg ((e (j + k + 1)).1 * (matApp (A (j + k)) (rot90 (e (j + k)))).2 -
              (e (j + k + 1)).2 * (matApp (A (j + k)) (rot90 (e (j + k)))).1)]
          have h1 := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1
        have hne1 : norm2 (e (j + k + 1)) = 1 := by rw [norm2, he_sq (j + k + 1), Real.sqrt_one]
        have hne2 : norm2 (rot90 (e (j + k))) = 1 := by
          rw [norm2]; unfold normSq2 rot90
          have hq := he_sq (j + k); unfold normSq2 at hq
          rw [show (-(e (j + k)).2) ^ 2 + (e (j + k)).1 ^ 2 = 1 by linarith, Real.sqrt_one]
        calc _ ≤ norm2 (e (j + k + 1)) * norm2 (matApp (A (j + k)) (rot90 (e (j + k)))) := hdot
          _ = norm2 (matApp (A (j + k)) (rot90 (e (j + k)))) := by rw [hne1, one_mul]
          _ ≤ eucOpNorm (A (j + k)) * norm2 (rot90 (e (j + k))) := norm2_matApp_le_eucOpNorm _ _
          _ = eucOpNorm (A (j + k)) := by rw [hne2, mul_one]
      have hA_le : eucOpNorm (A (j + k)) ≤ C_B * (2 + (i : ℝ)) ^ C_B :=
        (hA_bd (j + k) (by omega)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show 2 + (j + k) ≤ 2 + i by omega)) (by linarith))
            (by linarith))
      have hexp_le : Real.exp (-h (j + k) - h (j + k + 1)) ≤ Real.exp (2 * outRecMax E i) := by
        rw [show -h (j + k) - h (j + k + 1) = (-h (j + k)) + (-h (j + k + 1)) by ring,
          Real.exp_add, show 2 * outRecMax E i = outRecMax E i + outRecMax E i by ring, Real.exp_add]
        exact mul_le_mul (hexp_negh_ub (j + k) (by omega)) (hexp_negh_ub (j + k + 1) (by omega))
          (Real.exp_pos _).le (Real.exp_pos _).le
      calc Real.exp (-h (j + k) - h (j + k + 1)) * _
          ≤ Real.exp (2 * outRecMax E i) * (C_B * (2 + (i : ℝ)) ^ C_B) :=
            mul_le_mul hexp_le (hcs.trans hA_le) (abs_nonneg _) (Real.exp_pos _).le
        _ = C_B * (2 + (i : ℝ)) ^ C_B * Real.exp (2 * outRecMax E i) := by ring
    have hsum_bd : |S| ≤ ((i - j : ℕ) : ℝ) * (C_B * (2 + (i : ℝ)) ^ C_B * Real.exp (2 * outRecMax E i)) := by
      calc |S| ≤ ∑ k ∈ range (i - j), |u_off (j + k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ range (i - j), (C_B * (2 + (i : ℝ)) ^ C_B * Real.exp (2 * outRecMax E i)) :=
            Finset.sum_le_sum hterm
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hij : ((i - j : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.sub_le i j
    have hfac_nn : 0 ≤ C_B * (2 + (i : ℝ)) ^ C_B * Real.exp (2 * outRecMax E i) := by positivity
    exact hsum_bd.trans (by
      have := mul_le_mul_of_nonneg_right hij hfac_nn
      linarith)
  have h2i_ge1 : (1 : ℝ) ≤ (2 + (i : ℝ)) ^ C_B :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith)
  set E_exp := Real.exp ((1005 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E j)
  have hE00 : |Real.exp (h i - h j)| ≤ C_B * E_exp := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    calc Real.exp (h i) * Real.exp (-h j)
        ≤ (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i)) * Real.exp (outRecMax E j) :=
          mul_le_mul (hexp_h_ub i hiN) (Real.exp_le_exp.mpr (neg_log_norm2_le_outRecMax E le_rfl))
            (Real.exp_pos _).le (by positivity)
      _ = C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i + outRecMax E j) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ C_B * E_exp := by dsimp [E_exp]; gcongr; linarith
  have hE11 : |Real.exp (h j - h i)| ≤ C_B * E_exp := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    calc Real.exp (h j) * Real.exp (-h i)
        ≤ (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E j)) * Real.exp (outRecMax E i) :=
          mul_le_mul (hexp_h_ub j (hji.trans hiN)) (hexp_negh_ub i le_rfl)
            (Real.exp_pos _).le (by positivity)
      _ = C_B * Real.exp (outRecMax E i - (995 / 1000 : ℝ) * outRecMax E j) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ C_B * E_exp := by dsimp [E_exp]; gcongr; linarith
  have hE01 : |Real.exp (h i + h j) * S| ≤ C_B ^ 3 * (i : ℝ) * (2 + (i : ℝ)) ^ C_B * E_exp := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_add]
    have hhi_hj : Real.exp (h i) * Real.exp (h j) ≤
        C_B ^ 2 * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E j) := by
      calc Real.exp (h i) * Real.exp (h j)
          ≤ (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i)) *
              (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E j)) :=
            mul_le_mul (hexp_h_ub i hiN) (hexp_h_ub j (hji.trans hiN)) (Real.exp_pos _).le (by positivity)
        _ = C_B ^ 2 * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E j) := by
            rw [show -(995 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E j =
              -(995 / 1000 : ℝ) * outRecMax E i + (-(995 / 1000 : ℝ) * outRecMax E j) by ring,
              Real.exp_add]; ring
    have hexp : Real.exp (-(995 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E j) *
        Real.exp (2 * outRecMax E i) = E_exp := by
      rw [← Real.exp_add]; dsimp [E_exp]; congr 1; ring
    calc Real.exp (h i) * Real.exp (h j) * |S|
        ≤ (C_B ^ 2 * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E j)) *
            ((i : ℝ) * C_B * (2 + (i : ℝ)) ^ C_B * Real.exp (2 * outRecMax E i)) :=
          mul_le_mul hhi_hj hS_bd (abs_nonneg _) (by positivity)
      _ = C_B ^ 3 * (i : ℝ) * (2 + (i : ℝ)) ^ C_B *
            (Real.exp (-(995 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E j) *
              Real.exp (2 * outRecMax E i)) := by ring
      _ = C_B ^ 3 * (i : ℝ) * (2 + (i : ℝ)) ^ C_B * E_exp := by rw [hexp]
  have hM_bd : eucOpNorm M_tri ≤ 3 * C_B ^ 3 * ((i : ℝ) + 1) * (2 + (i : ℝ)) ^ C_B * E_exp := by
    refine (eucOpNorm_le_sum_abs_entries M_tri).trans ?_
    simp only [M_tri, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, abs_zero, add_zero]
    have hCB3 : C_B ≤ C_B ^ 3 := by nlinarith [sq_nonneg C_B]
    have hfac : C_B ≤ C_B ^ 3 * (2 + (i : ℝ)) ^ C_B := by nlinarith [hCB3, h2i_ge1]
    have hE_pos : 0 < E_exp := Real.exp_pos _
    have hcoeff : 2 * C_B + C_B ^ 3 * (i : ℝ) * (2 + (i : ℝ)) ^ C_B ≤
        3 * C_B ^ 3 * ((i : ℝ) + 1) * (2 + (i : ℝ)) ^ C_B := by
      have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have h1 : C_B ^ 3 * (2 + (i : ℝ)) ^ C_B ≥ 0 := by positivity
      nlinarith [hfac, mul_nonneg hi_nn h1]
    calc |Real.exp (h i - h j)| + |Real.exp (h i + h j) * S| + |Real.exp (h j - h i)|
        ≤ C_B * E_exp + C_B ^ 3 * (i : ℝ) * (2 + (i : ℝ)) ^ C_B * E_exp + C_B * E_exp := by
          linarith [hE00, hE11, hE01]
      _ = (2 * C_B + C_B ^ 3 * (i : ℝ) * (2 + (i : ℝ)) ^ C_B) * E_exp := by ring
      _ ≤ 3 * C_B ^ 3 * ((i : ℝ) + 1) * (2 + (i : ℝ)) ^ C_B * E_exp :=
          mul_le_mul_of_nonneg_right hcoeff hE_pos.le
  rw [hfact]
  calc eucOpNorm (Rmat (e i) * M_tri * (Rmat (e j))ᵀ)
      ≤ eucOpNorm (Rmat (e i) * M_tri) * eucOpNorm (Rmat (e j))ᵀ := eucOpNorm_mul_le _ _
    _ ≤ (eucOpNorm (Rmat (e i)) * eucOpNorm M_tri) * eucOpNorm (Rmat (e j))ᵀ :=
        mul_le_mul_of_nonneg_right (eucOpNorm_mul_le _ _) (eucOpNorm_nonneg _)
    _ ≤ (1 * eucOpNorm M_tri) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hR_norm (e i) (he_sq i)) (eucOpNorm_nonneg _))
          (hRT_norm (e j) (he_sq j)) (eucOpNorm_nonneg _) (mul_nonneg zero_le_one (eucOpNorm_nonneg _))
    _ = eucOpNorm M_tri := by ring
    _ ≤ _ := hM_bd

/-! ## 2. Perturbed Orbit & Transfer Induction (`R21` eq. (10), L88–95) -/

private lemma outward_tel_Z (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (ΔZ : ℕ → ℝ × ℝ) :
    ∀ i : ℕ, ΔZ i - matApp (outTransfer A 0 i) (ΔZ 0) =
      ∑ k ∈ range i, matApp (outTransfer A (k + 1) i) (ΔZ (k + 1) - matApp (A k) (ΔZ k))
  | 0 => by simp [outTransfer_self, matApp_one]
  | i + 1 => by
      rw [sum_range_succ, outTransfer_self, matApp_one, outTransfer_succ A (Nat.zero_le i), matApp_mul]
      have hlin : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (s : Finset ℕ) (f : ℕ → ℝ × ℝ),
          matApp M (∑ k ∈ s, f k) = ∑ k ∈ s, matApp M (f k) := fun M s f => by
        induction s using Finset.cons_induction with
        | empty => simp [matApp]
        | cons x s hx ihs => rw [Finset.sum_cons, Finset.sum_cons, matApp_add, ihs]
      have hmul : ∑ k ∈ range i,
            matApp (outTransfer A (k + 1) (i + 1)) (ΔZ (k + 1) - matApp (A k) (ΔZ k)) =
          matApp (A i) (∑ k ∈ range i,
            matApp (outTransfer A (k + 1) i) (ΔZ (k + 1) - matApp (A k) (ΔZ k))) := by
        rw [hlin]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [outTransfer_succ A (by have := Finset.mem_range.mp hk; omega), matApp_mul]
      rw [hmul, ← outward_tel_Z A ΔZ i]
      ext <;> simp [matApp] <;> ring

private lemma outward_tel_T (A A_tilde : ℕ → Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ i : ℕ, outTransfer A_tilde 0 i - outTransfer A 0 i =
      ∑ k ∈ range i, outTransfer A (k + 1) i * (A_tilde k - A k) * outTransfer A_tilde 0 k
  | 0 => by simp [outTransfer_self]
  | i + 1 => by
      rw [sum_range_succ, outTransfer_self, Matrix.one_mul, outTransfer_succ A_tilde (Nat.zero_le i),
        outTransfer_succ A (Nat.zero_le i)]
      have hmul : ∑ k ∈ range i,
            outTransfer A (k + 1) (i + 1) * (A_tilde k - A k) * outTransfer A_tilde 0 k =
          A i * (∑ k ∈ range i,
            outTransfer A (k + 1) i * (A_tilde k - A k) * outTransfer A_tilde 0 k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [outTransfer_succ A (by have := Finset.mem_range.mp hk; omega),
          Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [hmul, ← outward_tel_T A A_tilde i]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel

private lemma norm2_sum_le (s : Finset ℕ) (f : ℕ → ℝ × ℝ) :
    norm2 (∑ k ∈ s, f k) ≤ ∑ k ∈ s, norm2 (f k) := by
  induction s using Finset.cons_induction with
  | empty => simp [norm2, normSq2]
  | cons x s hx ihs =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (norm2_add_le _ _).trans (add_le_add le_rfl ihs)

private lemma eucOpNorm_sum_le (s : Finset ℕ) (f : ℕ → Matrix (Fin 2) (Fin 2) ℝ) :
    eucOpNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, eucOpNorm (f k) := by
  induction s using Finset.cons_induction with
  | empty => simp [eucOpNorm_zero]
  | cons x s hx ihs =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (eucOpNorm_add_le _ _).trans (add_le_add le_rfl ihs)

/-- **Perturbed outward orbit and transfer induction (`R21` eq. (10), L88–95).** -/
theorem outward_perturbed_induction
    {A A_tilde : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {E ΔZ : ℕ → ℝ × ℝ} {C_B B_max : ℝ} {N : ℕ}
    (hCB : 1 ≤ C_B) (hBmax : 2 ≤ B_max)
    (hdet : ∀ k, (A k).det = 1) (hE0 : norm2 (E 0) = 1)
    (hE : ∀ k, E (k + 1) = matApp (A k) (E k))
    (hE_bd : ∀ u ≤ N, norm2 (E u) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E u))
    (hT_bd : ∀ u ≤ N, eucOpNorm (outTransfer A 0 u) ≤ C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E u))
    (hA_bd : ∀ u ≤ N, eucOpNorm (A u) ≤ C_B * (2 + (u : ℝ)) ^ C_B)
    (hstep_quad : ∀ k < N, norm2 (ΔZ k) ≤ B_max⁻¹ / 4 →
      norm2 (ΔZ (k + 1) - matApp (A k) (ΔZ k)) ≤ 16 * B_max ^ 2 * norm2 (ΔZ k) ^ 2 ∧
      eucOpNorm (A_tilde k - A k) ≤ 16 * B_max ^ 2 * norm2 (ΔZ k))
    (hsmall_rad : 2 * C_B * norm2 (ΔZ 0) * Real.exp ((1005 / 1000 : ℝ) * outRecMax E N) ≤ B_max⁻¹ / 4)
    (hsmall_ind :
      let K_T := 3 * C_B ^ 3 * ((N : ℝ) + 1) * (2 + (N : ℝ)) ^ C_B
      let K_err := 64 * ((N : ℝ) + 1) * K_T * B_max ^ 2 * C_B ^ 2
      K_err * norm2 (ΔZ 0) * Real.exp ((1015 / 1000 : ℝ) * outRecMax E N) ≤ 1 / 2) :
    let K_T := 3 * C_B ^ 3 * ((N : ℝ) + 1) * (2 + (N : ℝ)) ^ C_B
    let K_err := 64 * ((N : ℝ) + 1) * K_T * B_max ^ 2 * C_B ^ 2
    ∀ i ≤ N,
      norm2 (ΔZ i) ≤ 2 * C_B * norm2 (ΔZ 0) * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) ∧
      norm2 (ΔZ i - matApp (outTransfer A 0 i) (ΔZ 0)) ≤
        K_err * norm2 (ΔZ 0) ^ 2 * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) ∧
      eucOpNorm (outTransfer A_tilde 0 i - outTransfer A 0 i) ≤
        K_err * norm2 (ΔZ 0) * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) := by
  intro K_T K_err
  set a₀ := norm2 (ΔZ 0)
  have ha₀_nn : 0 ≤ a₀ := Real.sqrt_nonneg _
  have hKT_pos : 0 < K_T := by dsimp [K_T]; positivity
  have hKerr_pos : 0 < K_err := by dsimp [K_err]; positivity
  have hT_ji : ∀ j i : ℕ, j ≤ i → i ≤ N →
      eucOpNorm (outTransfer A j i) ≤
        K_T * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E j) :=
    fun j i hji hiN => by
      refine (outward_transfer_bound hCB hdet hE0 hE hE_bd hA_bd hji hiN).trans ?_
      have h1 : ((i : ℝ) + 1) ≤ ((N : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right hiN 1
      have h2 : (2 + (i : ℝ)) ^ C_B ≤ (2 + (N : ℝ)) ^ C_B :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_left hiN 2) (by linarith)
      have hcoeff : 3 * C_B ^ 3 * ((i : ℝ) + 1) * (2 + (i : ℝ)) ^ C_B ≤ K_T := by
        dsimp [K_T]; gcongr
      exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  have hind : ∀ i : ℕ, i ≤ N →
      norm2 (ΔZ i) ≤ 2 * C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) ∧
      norm2 (ΔZ i - matApp (outTransfer A 0 i) (ΔZ 0)) ≤
        K_err * a₀ ^ 2 * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) ∧
      eucOpNorm (outTransfer A_tilde 0 i - outTransfer A 0 i) ≤
        K_err * a₀ * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) ∧
      eucOpNorm (outTransfer A_tilde 0 i) ≤ 2 * C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hiN
      have hi_le : (i : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (hiN.trans (Nat.le_succ N))
      have hZ_err : norm2 (ΔZ i - matApp (outTransfer A 0 i) (ΔZ 0)) ≤
          K_err * a₀ ^ 2 * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) := by
        rw [outward_tel_Z A ΔZ i]
        refine (norm2_sum_le _ _).trans ?_
        have hterm : ∀ k ∈ range i,
            norm2 (matApp (outTransfer A (k + 1) i) (ΔZ (k + 1) - matApp (A k) (ΔZ k))) ≤
              64 * K_T * B_max ^ 2 * C_B ^ 2 * a₀ ^ 2 * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) := by
          intro k hk
          have hki : k < i := Finset.mem_range.mp hk
          have hih := ih k hki (by omega)
          have hΔk_rad : norm2 (ΔZ k) ≤ B_max⁻¹ / 4 :=
            hih.1.trans ((mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (outRecMax_mono E (by omega)) (by norm_num)))
              (by positivity)).trans hsmall_rad)
          have hq := (hstep_quad k (by omega) hΔk_rad).1
          have hPk_le := outRecMax_mono E (Nat.le_succ k)
          have hPk1_le := outRecMax_mono E (by omega : k + 1 ≤ i)
          have hexp_comb :
              Real.exp ((1005 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E (k + 1)) *
                Real.exp ((1005 / 1000 : ℝ) * outRecMax E k) ^ 2 ≤
              Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
          calc norm2 (matApp (outTransfer A (k + 1) i) (ΔZ (k + 1) - matApp (A k) (ΔZ k)))
              ≤ eucOpNorm (outTransfer A (k + 1) i) * norm2 (ΔZ (k + 1) - matApp (A k) (ΔZ k)) :=
                norm2_matApp_le_eucOpNorm _ _
            _ ≤ (K_T * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E (k + 1))) *
                (16 * B_max ^ 2 * (2 * C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E k)) ^ 2) :=
                mul_le_mul (hT_ji (k + 1) i (by omega) hiN)
                  (hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hih.1 2) (by positivity)))
                  (Real.sqrt_nonneg _) (by positivity)
            _ = 64 * K_T * B_max ^ 2 * C_B ^ 2 * a₀ ^ 2 *
                (Real.exp ((1005 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E (k + 1)) *
                  Real.exp ((1005 / 1000 : ℝ) * outRecMax E k) ^ 2) := by ring
            _ ≤ 64 * K_T * B_max ^ 2 * C_B ^ 2 * a₀ ^ 2 * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) :=
                mul_le_mul_of_nonneg_left hexp_comb (by positivity)
        have hsum_le := Finset.sum_le_sum hterm
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
        refine hsum_le.trans ?_
        have hfac_nn : 0 ≤ 64 * K_T * B_max ^ 2 * C_B ^ 2 * a₀ ^ 2 *
            Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hi_le hfac_nn
        dsimp [K_err]; linarith
      have hT_err : eucOpNorm (outTransfer A_tilde 0 i - outTransfer A 0 i) ≤
          K_err * a₀ * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) := by
        rw [outward_tel_T A A_tilde i]
        refine (eucOpNorm_sum_le _ _).trans ?_
        have hterm : ∀ k ∈ range i,
            eucOpNorm (outTransfer A (k + 1) i * (A_tilde k - A k) * outTransfer A_tilde 0 k) ≤
              64 * K_T * B_max ^ 2 * C_B ^ 2 * a₀ * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) := by
          intro k hk
          have hki : k < i := Finset.mem_range.mp hk
          have hih := ih k hki (by omega)
          have hΔk_rad : norm2 (ΔZ k) ≤ B_max⁻¹ / 4 :=
            hih.1.trans ((mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (outRecMax_mono E (by omega)) (by norm_num)))
              (by positivity)).trans hsmall_rad)
          have hdA := (hstep_quad k (by omega) hΔk_rad).2
          have hPk_le := outRecMax_mono E (Nat.le_succ k)
          have hPk1_le := outRecMax_mono E (by omega : k + 1 ≤ i)
          have hexp_comb :
              Real.exp ((1005 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E (k + 1)) *
                Real.exp ((1005 / 1000 : ℝ) * outRecMax E k) *
                Real.exp ((1005 / 1000 : ℝ) * outRecMax E k) ≤
              Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) := by
            rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          calc eucOpNorm (outTransfer A (k + 1) i * (A_tilde k - A k) * outTransfer A_tilde 0 k)
              ≤ eucOpNorm (outTransfer A (k + 1) i) * eucOpNorm (A_tilde k - A k) *
                  eucOpNorm (outTransfer A_tilde 0 k) :=
                (eucOpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (eucOpNorm_mul_le _ _) (eucOpNorm_nonneg _))
            _ ≤ (K_T * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E (k + 1))) *
                (16 * B_max ^ 2 * (2 * C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E k))) *
                (2 * C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E k)) :=
                mul_le_mul
                  (mul_le_mul (hT_ji (k + 1) i (by omega) hiN)
                    (hdA.trans (mul_le_mul_of_nonneg_left hih.1 (by positivity)))
                    (eucOpNorm_nonneg _) (by positivity))
                  hih.2.2.2 (eucOpNorm_nonneg _) (by positivity)
            _ = 64 * K_T * B_max ^ 2 * C_B ^ 2 * a₀ *
                (Real.exp ((1005 / 1000 : ℝ) * outRecMax E i - (995 / 1000 : ℝ) * outRecMax E (k + 1)) *
                  Real.exp ((1005 / 1000 : ℝ) * outRecMax E k) *
                  Real.exp ((1005 / 1000 : ℝ) * outRecMax E k)) := by ring
            _ ≤ 64 * K_T * B_max ^ 2 * C_B ^ 2 * a₀ * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) :=
                mul_le_mul_of_nonneg_left hexp_comb (by positivity)
        have hsum_le := Finset.sum_le_sum hterm
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
        refine hsum_le.trans ?_
        have hfac_nn : 0 ≤ 64 * K_T * B_max ^ 2 * C_B ^ 2 * a₀ *
            Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hi_le hfac_nn
        dsimp [K_err]; linarith
      have hsmall_i : K_err * a₀ * Real.exp ((1015 / 1000 : ℝ) * outRecMax E i) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (outRecMax_mono E hiN) (by norm_num)))
          (by positivity)).trans hsmall_ind
      have hexp_split : Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) =
          Real.exp ((1015 / 1000 : ℝ) * outRecMax E i) *
            Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by
        rw [← Real.exp_add]; congr 1; ring
      have hZ_close : norm2 (ΔZ i) ≤ 2 * C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by
        have htri : norm2 (ΔZ i) ≤ norm2 (matApp (outTransfer A 0 i) (ΔZ 0)) +
            norm2 (ΔZ i - matApp (outTransfer A 0 i) (ΔZ 0)) := by
          simpa using norm2_add_le (matApp (outTransfer A 0 i) (ΔZ 0))
            (ΔZ i - matApp (outTransfer A 0 i) (ΔZ 0))
        have hlin : norm2 (matApp (outTransfer A 0 i) (ΔZ 0)) ≤
            C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by
          calc norm2 (matApp (outTransfer A 0 i) (ΔZ 0))
              ≤ eucOpNorm (outTransfer A 0 i) * a₀ := norm2_matApp_le_eucOpNorm _ _
            _ ≤ (C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i)) * a₀ :=
                mul_le_mul_of_nonneg_right (hT_bd i hiN) ha₀_nn
            _ = C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by ring
        have hrem : K_err * a₀ ^ 2 * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) ≤
            C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by
          rw [hexp_split]
          calc K_err * a₀ ^ 2 * (Real.exp ((1015 / 1000 : ℝ) * outRecMax E i) *
                  Real.exp ((1005 / 1000 : ℝ) * outRecMax E i))
              = (K_err * a₀ * Real.exp ((1015 / 1000 : ℝ) * outRecMax E i)) *
                  (a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i)) := by ring
            _ ≤ (1 / 2) * (a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i)) :=
                mul_le_mul_of_nonneg_right hsmall_i (by positivity)
            _ ≤ C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by
                have h := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ C_B by linarith)
                  (mul_nonneg ha₀_nn (Real.exp_pos ((1005 / 1000 : ℝ) * outRecMax E i)).le)
                linarith
        linarith
      have hT_close : eucOpNorm (outTransfer A_tilde 0 i) ≤
          2 * C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by
        have htri : eucOpNorm (outTransfer A_tilde 0 i) ≤ eucOpNorm (outTransfer A 0 i) +
            eucOpNorm (outTransfer A_tilde 0 i - outTransfer A 0 i) := by
          simpa using eucOpNorm_add_le (outTransfer A 0 i) (outTransfer A_tilde 0 i - outTransfer A 0 i)
        have hrem : K_err * a₀ * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) ≤
            C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by
          rw [hexp_split]
          calc K_err * a₀ * (Real.exp ((1015 / 1000 : ℝ) * outRecMax E i) *
                  Real.exp ((1005 / 1000 : ℝ) * outRecMax E i))
              = (K_err * a₀ * Real.exp ((1015 / 1000 : ℝ) * outRecMax E i)) *
                  Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by ring
            _ ≤ (1 / 2) * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) :=
                mul_le_mul_of_nonneg_right hsmall_i (Real.exp_pos _).le
            _ ≤ C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by
                nlinarith [Real.exp_pos ((1005 / 1000 : ℝ) * outRecMax E i)]
        linarith [hT_bd i hiN]
      exact ⟨hZ_close, hZ_err, hT_err, hT_close⟩
  exact fun i hi => let h := hind i hi; ⟨h.1, h.2.1, h.2.2.1⟩


end

end SmallParameterStandardMap.R22.Step4a
