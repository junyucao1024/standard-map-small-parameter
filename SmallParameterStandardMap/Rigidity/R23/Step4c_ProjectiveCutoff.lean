module

public import SmallParameterStandardMap.Rigidity.R23.Step4b_ProjectiveJets

@[expose] public section

/-! # Track 5 (`R23` Part 4, Stage 4c, `≤ 600` lines): Finite backward `Z3` cutoff at `i_ref`. -/
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix
namespace SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 4C.1. Finite backward telescoping from `n = ⌊0.93 * log(1/d_z) / χ₀⌋₊` to `i_ref` -/

private lemma exp_succ_le_neg {a χ : ℝ} (ha : 0 ≤ a) (hχ : 0 ≤ χ) (l : ℕ) :
    Real.exp (-a * χ * ((l + 1 : ℕ) : ℝ)) ≤ Real.exp (-a * χ * (l : ℝ)) :=
  Real.exp_le_exp.mpr (by push_cast; nlinarith)

private lemma abs_snd_le_norm2 (v : ℝ × ℝ) : |v.2| ≤ norm2 v := by
  rw [norm2, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg v.1])

private lemma transfer_bin_ct {K_seq : ℤ → ℝ} {z₀ E₀ Y₀ : ℝ × ℝ} {K_f K_t χ₀ : ℝ}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hKt : K_f ≤ K_t) (hbr : (1 : ℝ) * det2 E₀ Y₀ = 1)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd K_seq z₀ n) E₀) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd K_seq z₀ n) Y₀) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    {a b : ℕ} (hab : a ≤ b) (v : ℂ × ℂ) :
    ‖matAppC (sineDerivProd K_seq z₀ a * sl2Inv (sineDerivProd K_seq z₀ b)) v‖ ≤
      binCT 1 K_t * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) +
        (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖ := by
  have hraw := (norm_transfer_bin_le hχ₀ hKf one_ne_zero hbr hE hY).2 hab v
  refine hraw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)) (norm_nonneg v))
  dsimp [binCT]; rw [abs_one]; nlinarith

private lemma finite_backward_Z3_bound {K_s : ℤ → ℝ} {z₀' : ℝ × ℝ}
    {K'_f A_hi d_max χ₀ C'_q C_w2 B_term d_z C_Y C_w0 : ℝ} {i_ref n : ℕ}
    (hχ₀ : 0 < χ₀) (hKf' : 1 ≤ K'_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq' : 0 ≤ C'_q) (hCw2 : 0 ≤ C_w2) (hBt : 0 ≤ B_term)
    (hCY : 0 ≤ C_Y) (hCw0 : 0 ≤ C_w0) (hdz : 0 ≤ d_z) (hi_n : i_ref ≤ n)
    (hTb' : ∀ {a b : ℕ}, a ≤ b → ∀ v : ℂ × ℂ,
      ‖matAppC (sineDerivProd K_s z₀' a * sl2Inv (sineDerivProd K_s z₀' b)) v‖ ≤
        binCT 1 K'_f * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) + (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖)
    (hhom_half : ∀ l ≥ i_ref, binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
      (1 - Real.exp (-(1088 / 1000) * χ₀))⁻¹ * Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) ≤ 1 / 2)
    {ΔZ3 ΔS : ℕ → ℂ × ℂ}
    (hΔZ3_step : ∀ m : ℕ, ΔZ3 m = matAppC (sl2Inv (sineDerivMat K_s (m : ℤ) (sineOrbit K_s z₀' m))) (ΔZ3 (m + 1)) + ΔS m)
    (hΔZ3_n : ‖ΔZ3 n‖ ≤ B_term * d_z * Real.exp (-(1893 / 1000) * χ₀ * (n : ℝ)))
    (hΔS_bd : ∀ m, i_ref ≤ m → m < n →
      ‖ΔS m‖ ≤ binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 * ((1 + C_Y + C_w0) * d_z) * 27 *
          Real.exp (-(1940 / 1000) * χ₀ * (m : ℝ)) +
        binCDZ3Hom K'_f A_hi d_max C'_q * Real.exp (-(199 / 1000) * χ₀ * (m : ℝ)) * ‖ΔZ3 (m + 1)‖) :
    let B_inh := binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
      (1 + C_Y + C_w0) * 27 * (1 - Real.exp (-(939 / 1000) * χ₀))⁻¹
    let M_Z3 := 2 * (binCT 1 K'_f * B_term + B_inh)
    ‖ΔZ3 i_ref‖ ≤ M_Z3 * d_z * Real.exp (-(1890 / 1000) * χ₀ * (i_ref : ℝ)) := by
  intro B_inh M_Z3
  have htel : ∀ (l K : ℕ),
      ΔZ3 l = matAppC (sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' (l + K)))
          (ΔZ3 (l + K)) +
        ∑ j ∈ Finset.range K,
          matAppC (sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' (l + j)))
            (ΔS (l + j)) := by
    intro l K; induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero,
        mul_sl2Inv (det_sineDerivProd K_s z₀' l)]; ext <;> simp [matAppC]
    | succ K ihK =>
      rw [ihK, Finset.sum_range_succ, hΔZ3_step (l + K)]
      have hlin : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℂ × ℂ),
          matAppC M (u + v) = matAppC M u + matAppC M v := fun M u v => by
        ext <;> simp [matAppC] <;> ring
      have hsl2 : ∀ A_m B_m : Matrix (Fin 2) (Fin 2) ℝ,
          sl2Inv (A_m * B_m) = sl2Inv B_m * sl2Inv A_m := fun A_m B_m => by
        ext a b; rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
          simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have hmul_id : (sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' (l + K))) *
          sl2Inv (sineDerivMat K_s ((l + K : ℕ) : ℤ) (sineOrbit K_s z₀' (l + K))) =
          sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' (l + (K + 1))) := by
        rw [show l + (K + 1) = (l + K) + 1 by omega]
        change _ = sineDerivProd K_s z₀' l *
          sl2Inv (sineDerivMat K_s ((l + K : ℕ) : ℤ) (sineOrbit K_s z₀' (l + K)) *
            sineDerivProd K_s z₀' (l + K))
        rw [hsl2, Matrix.mul_assoc]
      rw [hlin, ← matAppC_mul, hmul_id]; abel_nf
  have hrat939 : Real.exp (-(939 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrat1088 : Real.exp (-(1088 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hCT_nn : 0 ≤ binCT 1 K'_f := by dsimp [binCT]; positivity
  have hInh_nn := binCDZ3Inhom_nonneg hχ₀ le_rfl hKf' hAhi hd1 hCq' hCw2
  have hHom_nn := (binCDZ3Hom_pos hKf' hAhi hd1 hCq').le
  have h1CYw_nn : 0 ≤ 1 + C_Y + C_w0 := by linarith only [hCY, hCw0]
  have hC_inh_nn : 0 ≤ binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
      (1 + C_Y + C_w0) * 27 * d_z :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCT_nn hInh_nn) h1CYw_nn) (by norm_num)) hdz
  have hBinh_nn : 0 ≤ B_inh :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCT_nn hInh_nn) h1CYw_nn) (by norm_num))
      (inv_pos.mpr (sub_pos.mpr hrat939)).le
  have hMZ3_nn : 0 ≤ M_Z3 := mul_nonneg zero_le_two (add_nonneg (mul_nonneg hCT_nn hBt) hBinh_nn)
  have hg_sum : ∀ {q : ℝ}, 0 ≤ q → q < 1 → ∀ K : ℕ,
      ∑ j ∈ Finset.range K, q ^ j ≤ (1 - q)⁻¹ := fun hq0 hq1 K => by
    rw [← tsum_geometric_of_lt_one hq0 hq1]
    exact Summable.sum_le_tsum (Finset.range K) (fun _ _ => pow_nonneg hq0 _)
      (summable_geometric_of_lt_one hq0 hq1)
  have hind : ∀ K : ℕ, K ≤ n - i_ref →
      ‖ΔZ3 (n - K)‖ ≤ M_Z3 * d_z * Real.exp (-(1890 / 1000) * χ₀ * ((n - K : ℕ) : ℝ)) := by
    intro K; induction' K using Nat.strong_induction_on with K ih; intro hK
    set l := n - K
    have hl_le_n : l ≤ n := Nat.sub_le n K
    have hi_le_l : i_ref ≤ l := by omega
    rw [htel l K, show l + K = n by omega]
    have hln_real : (l : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hl_le_n
    have hbd_term : ‖matAppC (sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' n))
          (ΔZ3 n)‖ ≤
        (binCT 1 K'_f * B_term) * d_z * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) := by
      refine (hTb' hl_le_n (ΔZ3 n)).trans ((mul_le_mul_of_nonneg_left hΔZ3_n
        (mul_nonneg hCT_nn (Real.exp_nonneg _))).trans ?_)
      have hex : Real.exp ((1001 / 1000) * χ₀ * ((n : ℝ) - (l : ℝ)) + (2 / 1000) * χ₀ * (l : ℝ)) *
          Real.exp (-(1893 / 1000) * χ₀ * (n : ℝ)) ≤
          Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact (le_of_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hex (mul_nonneg (mul_nonneg hCT_nn hBt) hdz))
    have hbd_sum : ‖∑ j ∈ Finset.range K,
          matAppC (sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' (l + j)))
            (ΔS (l + j))‖ ≤
        (B_inh + (1 / 2 : ℝ) * M_Z3) * d_z * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_j : ∀ j ∈ Finset.range K,
          ‖matAppC (sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' (l + j)))
            (ΔS (l + j))‖ ≤
          (binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
            (1 + C_Y + C_w0) * 27 * d_z * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ))) *
            (Real.exp (-(939 / 1000) * χ₀)) ^ j +
          (binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
            Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) * M_Z3 * d_z *
            Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ))) *
            (Real.exp (-(1088 / 1000) * χ₀)) ^ j := by
        intro j hj
        have hj_lt : j < K := Finset.mem_range.mp hj
        have hsrc := hΔS_bd (l + j) (le_trans hi_le_l (Nat.le_add_right l j)) (by omega)
        have hih_m : ‖ΔZ3 (l + j + 1)‖ ≤
            M_Z3 * d_z * Real.exp (-(1890 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) := by
          have h1 := ih (K - (j + 1)) (by omega) (by omega)
          rw [show n - (K - (j + 1)) = l + j + 1 by omega] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (exp_succ_le_neg (by norm_num) hχ₀.le (l + j)) (mul_nonneg hMZ3_nn hdz))
        have hsrc2 := hsrc.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hih_m (mul_nonneg hHom_nn (Real.exp_nonneg _))))
        have hex1 : Real.exp ((1001 / 1000) * χ₀ * (((l + j : ℕ) : ℝ) - (l : ℝ)) +
              (2 / 1000) * χ₀ * (l : ℝ)) *
            Real.exp (-(1940 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) ≤
            Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) * (Real.exp (-(939 / 1000) * χ₀)) ^ j := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
        have hex2 : Real.exp ((1001 / 1000) * χ₀ * (((l + j : ℕ) : ℝ) - (l : ℝ)) +
              (2 / 1000) * χ₀ * (l : ℝ)) *
            (Real.exp (-(199 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) *
              Real.exp (-(1890 / 1000) * χ₀ * ((l + j : ℕ) : ℝ))) =
            Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) *
              Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) *
              (Real.exp (-(1088 / 1000) * χ₀)) ^ j := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1; push_cast; ring
        refine (hTb' (Nat.le_add_right l j) _).trans
          ((mul_le_mul_of_nonneg_left hsrc2 (mul_nonneg hCT_nn (Real.exp_nonneg _))).trans ?_)
        have hp1 : (binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
              (1 + C_Y + C_w0) * 27 * d_z) *
            (Real.exp ((1001 / 1000) * χ₀ * (((l + j : ℕ) : ℝ) - (l : ℝ)) +
              (2 / 1000) * χ₀ * (l : ℝ)) *
            Real.exp (-(1940 / 1000) * χ₀ * ((l + j : ℕ) : ℝ))) ≤
            (binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
              (1 + C_Y + C_w0) * 27 * d_z * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ))) *
              (Real.exp (-(939 / 1000) * χ₀)) ^ j :=
          (mul_le_mul_of_nonneg_left hex1 hC_inh_nn).trans_eq (by ring)
        have hp2 : (binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q * M_Z3 * d_z) *
            (Real.exp ((1001 / 1000) * χ₀ * (((l + j : ℕ) : ℝ) - (l : ℝ)) +
              (2 / 1000) * χ₀ * (l : ℝ)) *
            (Real.exp (-(199 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) *
              Real.exp (-(1890 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)))) =
            (binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
              Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) * M_Z3 * d_z *
              Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ))) *
              (Real.exp (-(1088 / 1000) * χ₀)) ^ j := by rw [hex2]; ring
        exact (le_of_eq (by ring)).trans (add_le_add hp1 (le_of_eq hp2))
      refine (Finset.sum_le_sum hterm_j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hs1 : (binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
            (1 + C_Y + C_w0) * 27 * d_z * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ))) *
          ∑ j ∈ Finset.range K, (Real.exp (-(939 / 1000) * χ₀)) ^ j ≤
          B_inh * d_z * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) :=
        (mul_le_mul_of_nonneg_left (hg_sum (Real.exp_nonneg _) hrat939 K)
          (mul_nonneg hC_inh_nn (Real.exp_nonneg _))).trans_eq (by dsimp [B_inh]; ring)
      have hs2 : (binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
            Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) * M_Z3 * d_z *
            Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ))) *
          ∑ j ∈ Finset.range K, (Real.exp (-(1088 / 1000) * χ₀)) ^ j ≤
          ((1 / 2 : ℝ) * M_Z3) * d_z * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) := by
        have hm1 := mul_le_mul_of_nonneg_left (hg_sum (Real.exp_nonneg (-(1088 / 1000) * χ₀)) hrat1088 K)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCT_nn hHom_nn)
            (Real.exp_nonneg (-(197 / 1000) * χ₀ * (l : ℝ)))) hMZ3_nn) hdz)
            (Real.exp_nonneg (-(1890 / 1000) * χ₀ * (l : ℝ))))
        have hm2 := mul_le_mul_of_nonneg_right (hhom_half l hi_le_l)
          (mul_nonneg (mul_nonneg hMZ3_nn hdz) (Real.exp_nonneg (-(1890 / 1000) * χ₀ * (l : ℝ))))
        exact hm1.trans ((le_of_eq (by ring)).trans (hm2.trans_eq (by ring)))
      exact (add_le_add hs1 hs2).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add hbd_term hbd_sum).trans_eq (by dsimp [M_Z3]; ring))
  have h0 := hind (n - i_ref) le_rfl; rwa [Nat.sub_sub_self hi_n] at h0

/-! ### 4C.2. Pure-analysis reparametrized displacement difference at `i_ref` -/

lemma reparam_Z_diff_at_iref (D D' : RegularOrbitData)
    {c_seq : ℤ → ℝ} {A χ₀ K_f A_hi d_max C_q C_w2 C_Y C_w0 h : ℝ} {i_cut i_ref n : ℕ}
    {z_l z_l' E_z Y_z E_z' Y_z' : ℝ × ℝ} {w2 w2' : ℕ → ℝ × ℝ}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2) (hCY_nn : 0 ≤ C_Y) (hCw0_nn : 0 ≤ C_w0)
    (hc_bd : ∀ l : ℕ, |c_seq l| ≤ d_max) (hA : 0 < A) (hA_hi : A ≤ A_hi)
    (hiref_cut : i_cut ≤ i_ref) (hi_n : i_ref ≤ n)
    (hR13 : (13 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)))
    (hDK : D.K_seq = fun l => A * c_seq l) (hD'K : D'.K_seq = fun l => A * c_seq l)
    (hbr : (1 : ℝ) * det2 E_z Y_z = 1) (hbr' : (1 : ℝ) * det2 E_z' Y_z' = 1)
    (hEY : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l l) E_z) ≤ K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
      norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l l) Y_z) ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hEY' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l' l) E_z') ≤ K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
      norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l' l) Y_z') ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hw2_step : ∀ l : ℕ, w2 (l + 1) = matApp (sineDerivMat (fun k => A * c_seq k) (l : ℤ) (sineOrbit (fun k => A * c_seq k) z_l l)) (w2 l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun k => A * c_seq k) z_l l).1 *
        ((matApp (sineDerivProd (fun k => A * c_seq k) z_l l) Y_z).1) ^ 2, 0))
    (hw2'_step : ∀ l : ℕ, w2' (l + 1) = matApp (sineDerivMat (fun k => A * c_seq k) (l : ℤ) (sineOrbit (fun k => A * c_seq k) z_l' l)) (w2' l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun k => A * c_seq k) z_l' l).1 *
        ((matApp (sineDerivProd (fun k => A * c_seq k) z_l' l) Y_z').1) ^ 2, 0))
    (hw2_late : ∀ l ≥ i_cut, norm2 (w2 l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2'_late : ∀ l ≥ i_cut, norm2 (w2' l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2_all : ∀ l : ℕ, norm2 (w2 l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2'_all : ∀ l : ℕ, norm2 (w2' l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hZ_ub : ∀ i ≥ i_cut, ∀ l ≥ i,
      ∀ ζ ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
        let Z_l := D.Γ_C (l : ℤ) ζ - toC2 (sineOrbit (fun k => A * c_seq k) z_l l)
        ‖Z_l‖ ≤ 1 ∧ ‖Z_l‖ ≤ 2 * K_f * ‖ζ‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ∧
        ‖Z_l - ζ • toC2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l l) Y_z)‖ ≤
          C_q * ‖ζ‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hZ'_ub : ∀ i ≥ i_cut, ∀ l ≥ i,
      ∀ ζ ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
        let Z_l := D'.Γ_C (l : ℤ) ζ - toC2 (sineOrbit (fun k => A * c_seq k) z_l' l)
        ‖Z_l‖ ≤ 1 ∧ ‖Z_l‖ ≤ 2 * K_f * ‖ζ‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ∧
        ‖Z_l - ζ • toC2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l' l) Y_z')‖ ≤
          C_q * ‖ζ‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hY_lip : norm2 (Y_z' - Y_z) ≤ C_Y * norm2 (z_l' - z_l))
    (hw0_lip : norm2 ((w2' 0 + h • Y_z') - w2 0) ≤ C_w0 * norm2 (z_l' - z_l))
    (hh_sixth : |h| ≤ 1 / 6)
    (hterm_n : Real.exp (-(1100 / 1000) * χ₀ * (n : ℝ)) ≤ Real.exp ((1100 / 1000) * χ₀) * norm2 (z_l' - z_l))
    (hh_exp : ∀ l ≤ n, |h| ≤ ((2 * K_f) * (binCDw2 1 (2 * K_f) A_hi d_max χ₀ C_w2 * (1 + C_Y + C_w0) +
      2 * C_w2 * Real.exp χ₀)) * Real.exp (-(997 / 1000) * χ₀ * (l : ℝ)))
    (hhom_half : ∀ l ≥ i_ref, binCT 1 (2 * K_f) *
      binCDZ3Hom (2 * K_f) A_hi d_max (4 * C_q + 2 * ((2 * K_f) * (binCDw2 1 (2 * K_f) A_hi d_max χ₀ C_w2 *
        (1 + C_Y + C_w0) + 2 * C_w2 * Real.exp χ₀)) * K_f) *
      (1 - Real.exp (-(1088 / 1000) * χ₀))⁻¹ * Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) ≤ 1 / 2) :
    let K'_f := 2 * K_f
    let C_Dw2 := binCDw2 1 K'_f A_hi d_max χ₀ C_w2 * (1 + C_Y + C_w0)
    let C_h := K'_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)
    let C'_q := 4 * C_q + 2 * C_h * K_f
    let B_term := (2 * C_h ^ 2 * K_f + 6 * C_h * C_w2 +
      8 * binC3 1 K_f A_hi d_max χ₀ C_q + binC3 1 K'_f A_hi d_max χ₀ C'_q) *
      27 * Real.exp ((1100 / 1000) * χ₀)
    let B_inh := binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
      (1 + C_Y + C_w0) * 27 * (1 - Real.exp (-(939 / 1000) * χ₀))⁻¹
    let C_ref := 3 * binCDY 1 K'_f A_hi d_max χ₀ * (1 + C_Y + C_w0) *
        Real.exp ((30 / 1000) * χ₀ * (i_ref : ℝ)) +
      9 * C_Dw2 + 2 * (binCT 1 K'_f * B_term + B_inh)
    ∀ w ∈ ball (0 : ℂ) 3,
      ‖(D'.Γ_C (i_ref : ℤ) (projParam h w) - toC2 (sineOrbit (fun k => A * c_seq k) z_l' i_ref)) -
        (D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit (fun k => A * c_seq k) z_l i_ref))‖ ≤
      C_ref * norm2 (z_l' - z_l) := by
  intro K'_f C_Dw2 C_h C'_q B_term B_inh C_ref w hw
  let K_s : ℤ → ℝ := fun k => A * c_seq k
  set d_z := norm2 (z_l' - z_l)
  have hdz_nn : 0 ≤ d_z := Real.sqrt_nonneg _
  have hKf0 : 0 ≤ K_f := by linarith only [hKf]
  have hKf' : 1 ≤ K'_f := by dsimp only [K'_f]; linarith only [hKf]
  have hKf'_nn : 0 ≤ K'_f := by linarith only [hKf']
  have hKf_le : K_f ≤ K'_f := by dsimp only [K'_f]; linarith only [hKf]
  have h1CYw_nn : 0 ≤ 1 + C_Y + C_w0 := by linarith only [hCY_nn, hCw0_nn]
  have hCDw2_raw_nn := (binCDw2_pos hχ₀ le_rfl hKf' hAhi hd1 hCw2).le
  have hCDw2_nn : 0 ≤ C_Dw2 := mul_nonneg hCDw2_raw_nn h1CYw_nn
  have hCh_nn : 0 ≤ C_h := mul_nonneg hKf'_nn
    (add_nonneg hCDw2_nn (mul_nonneg (mul_nonneg zero_le_two hCw2) (Real.exp_nonneg _)))
  have hCq' : 0 ≤ C'_q := add_nonneg (mul_nonneg (by norm_num) hCq)
    (mul_nonneg (mul_nonneg zero_le_two hCh_nn) hKf0)
  have hCq_le : C_q ≤ C'_q := by
    have : 0 ≤ 2 * C_h * K_f := mul_nonneg (mul_nonneg zero_le_two hCh_nn) hKf0
    dsimp only [C'_q]; linarith only [hCq, this]
  have hC3_1 := binC3_nonneg hχ₀ le_rfl hKf hAhi hd1 hCq
  have hC3_2 := binC3_nonneg hχ₀ le_rfl hKf' hAhi hd1 hCq'
  have hBterm_pre_nn : 0 ≤ 2 * C_h ^ 2 * K_f + 6 * C_h * C_w2 +
      8 * binC3 1 K_f A_hi d_max χ₀ C_q + binC3 1 K'_f A_hi d_max χ₀ C'_q :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg C_h)) hKf0)
      (mul_nonneg (mul_nonneg (by norm_num) hCh_nn) hCw2)) (mul_nonneg (by norm_num) hC3_1)) hC3_2
  have hBterm_nn : 0 ≤ B_term :=
    mul_nonneg (mul_nonneg hBterm_pre_nn (by norm_num)) (Real.exp_nonneg _)
  have hEY_K' : ∀ l : ℕ,
      norm2 (matApp (sineDerivProd K_s z_l l) E_z) ≤ K'_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
      norm2 (matApp (sineDerivProd K_s z_l l) Y_z) ≤ K'_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) :=
    fun l => ⟨(hEY l).1.trans (mul_le_mul_of_nonneg_right hKf_le (Real.exp_nonneg _)),
      (hEY l).2.trans (mul_le_mul_of_nonneg_right hKf_le (Real.exp_nonneg _))⟩
  have hEY'_K' : ∀ l : ℕ,
      norm2 (matApp (sineDerivProd K_s z_l' l) E_z') ≤ K'_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
      norm2 (matApp (sineDerivProd K_s z_l' l) Y_z') ≤ K'_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) :=
    fun l => ⟨(hEY' l).1.trans (mul_le_mul_of_nonneg_right hKf_le (Real.exp_nonneg _)),
      (hEY' l).2.trans (mul_le_mul_of_nonneg_right hKf_le (Real.exp_nonneg _))⟩
  obtain ⟨hw2t_step, hw2_diff_all, _⟩ := rel_proj_param_exp_bound hχ₀ hKf' hAhi hd1
    hCw2 hCY_nn hCw0_nn hc_bd hA hA_hi hbr hbr'
    (fun l => (hEY_K' l).1) (fun l => (hEY_K' l).2)
    (fun l => (hEY'_K' l).1) (fun l => (hEY'_K' l).2)
    hw2_step hw2'_step hw2_all hw2'_all hY_lip hw0_lip
  have hw_lt3 : ‖w‖ < 3 := by simpa [mem_ball, dist_zero_right] using hw
  have hp_bd := projParam_disk_bounds
    ((mul_le_mul hh_sixth hw_lt3.le (norm_nonneg w) (by norm_num)).trans_eq (by norm_num))
  set w' := projParam h w
  have hw'_lt6 : ‖w'‖ < 6 := lt_of_le_of_lt hp_bd.2.2.1 (by linarith only [hw_lt3])
  have hw'2_le : ‖w'‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg w') hp_bd.2.2.1 2).trans_eq (by ring)
  have hw'3_le : ‖w'‖ ^ 3 ≤ 8 * ‖w‖ ^ 3 :=
    (pow_le_pow_left₀ (norm_nonneg w') hp_bd.2.2.1 3).trans_eq (by ring)
  have hK_bd0 : ∀ l : ℕ, |K_s (l : ℤ)| ≤ A_hi * d_max := fun l => by
    dsimp [K_s]; rw [abs_mul, abs_of_pos hA]
    exact mul_le_mul hA_hi (hc_bd l) (abs_nonneg _) (by linarith only [hAhi])
  let Z_c : ℕ → ℂ → ℂ × ℂ := fun l ζ => D.Γ_C (l : ℤ) ζ - toC2 (sineOrbit K_s z_l l)
  let Z_c' : ℕ → ℂ → ℂ × ℂ := fun l ζ => D'.Γ_C (l : ℤ) ζ - toC2 (sineOrbit K_s z_l' l)
  have hZc_step : ∀ l : ℕ, ∀ ζ : ℂ,
      toC2 (sineOrbit K_s z_l (l + 1)) + Z_c (l + 1) ζ =
        sineStepC K_s (l : ℤ) (toC2 (sineOrbit K_s z_l l) + Z_c l ζ) := fun l ζ => by
    dsimp only [Z_c]
    rw [show ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 by omega, show K_s = D.K_seq from hDK.symm,
      D.Γ_C_step (l : ℤ)]; abel_nf
  have hZc'_step : ∀ l : ℕ, ∀ ζ : ℂ,
      toC2 (sineOrbit K_s z_l' (l + 1)) + Z_c' (l + 1) ζ =
        sineStepC K_s (l : ℤ) (toC2 (sineOrbit K_s z_l' l) + Z_c' l ζ) := fun l ζ => by
    dsimp only [Z_c']
    rw [show ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 by omega, show K_s = D'.K_seq from hD'K.symm,
      D'.Γ_C_step (l : ℤ)]; abel_nf
  have hw_3R : w ∈ ball (0 : ℂ) (3 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
    rw [mem_ball, dist_zero_right]; linarith only [hw_lt3, hR13]
  have hw'_3R : w' ∈ ball (0 : ℂ) (3 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
    rw [mem_ball, dist_zero_right]; linarith only [hw'_lt6, hR13]
  have hZ3_can := single_curve_Z3_bound_bin hχ₀ le_rfl hKf' hAhi hd1 hCq' hiref_cut
    hK_bd0 (fun l => (hEY_K' l).2)
    (fun hab v => transfer_bin_ct hχ₀ hKf hKf_le hbr (fun l => (hEY l).1) (fun l => (hEY l).2) hab v)
    hZc_step hw2_step
    (fun l hl => (hw2_late l hl).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hCq_le]) (Real.exp_nonneg _)))
    (fun l hl ζ hζ =>
      let hb := hZ_ub l (le_trans hiref_cut hl) l le_rfl ζ hζ
      ⟨hb.1, hb.2.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hKf_le]) (norm_nonneg ζ)) (Real.exp_nonneg _)),
       hb.2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCq_le (sq_nonneg _)) (Real.exp_nonneg _))⟩)
  have hZ3'_can := single_curve_Z3_bound_bin hχ₀ le_rfl hKf hAhi hd1 hCq hiref_cut
    hK_bd0 (fun l => (hEY' l).2)
    (fun hab v => transfer_bin_ct hχ₀ hKf le_rfl hbr' (fun l => (hEY' l).1) (fun l => (hEY' l).2) hab v)
    hZc'_step hw2'_step hw2'_late (fun l hl ζ hζ => hZ'_ub l (le_trans hiref_cut hl) l le_rfl ζ hζ)
  let Y_s : ℕ → ℝ × ℝ := fun l => matApp (sineDerivProd K_s z_l l) Y_z
  let Y_s' : ℕ → ℝ × ℝ := fun l => matApp (sineDerivProd K_s z_l' l) Y_z'
  let w2_t : ℕ → ℝ × ℝ := fun l => w2' l + h • Y_s' l
  let Z3_c : ℕ → ℂ × ℂ := fun l => Z_c l w - w • toC2 (Y_s l) - w ^ 2 • toC2 (w2 l)
  let Z3_t : ℕ → ℂ × ℂ := fun l => Z_c' l w' - w • toC2 (Y_s' l) - w ^ 2 • toC2 (w2_t l)
  let ΔZ3 : ℕ → ℂ × ℂ := fun l => Z3_c l - Z3_t l
  let M_s : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun l => sineDerivMat K_s (l : ℤ) (sineOrbit K_s z_l l)
  let M_s' : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun l => sineDerivMat K_s (l : ℤ) (sineOrbit K_s z_l' l)
  let ΔS : ℕ → ℂ × ℂ := fun l =>
    (matAppC (sl2Inv (M_s l)) (Z3_c (l + 1)) - matAppC (sl2Inv (M_s' l)) (Z3_c (l + 1))) +
    (z3SourceVec (K_s (l : ℤ)) (sineOrbit K_s z_l l).1 w (Y_s (l + 1)) (Z_c (l + 1) w) -
     z3SourceVec (K_s (l : ℤ)) (sineOrbit K_s z_l' l).1 w (Y_s' (l + 1)) (Z_c' (l + 1) w'))
  have hΔZ3_step : ∀ l : ℕ, ΔZ3 l = matAppC (sl2Inv (M_s' l)) (ΔZ3 (l + 1)) + ΔS l := fun l => by
    have hs1 : Z3_c l = matAppC (sl2Inv (M_s l)) (Z3_c (l + 1)) +
        z3SourceVec (K_s (l : ℤ)) (sineOrbit K_s z_l l).1 w (Y_s (l + 1)) (Z_c (l + 1) w) :=
      Z3_backward_step_eq K_s z_l l w (hZc_step l w)
        (by dsimp [Y_s, sineDerivProd]; rw [matApp_mul]) (hw2_step l)
    have hs2 : Z3_t l = matAppC (sl2Inv (M_s' l)) (Z3_t (l + 1)) +
        z3SourceVec (K_s (l : ℤ)) (sineOrbit K_s z_l' l).1 w (Y_s' (l + 1)) (Z_c' (l + 1) w') :=
      Z3_backward_step_eq K_s z_l' l w (hZc'_step l w')
        (by dsimp [Y_s', sineDerivProd]; rw [matApp_mul]) (hw2t_step l)
    have hlin : matAppC (sl2Inv (M_s' l)) (ΔZ3 (l + 1)) =
        matAppC (sl2Inv (M_s' l)) (Z3_c (l + 1)) - matAppC (sl2Inv (M_s' l)) (Z3_t (l + 1)) := by
      dsimp [ΔZ3]; ext <;> simp [matAppC] <;> ring
    dsimp only [ΔZ3, ΔS]; rw [hs1, hs2, hlin]; abel_nf
  have hw3_27 : ‖w‖ ^ 3 ≤ 27 :=
    (pow_le_pow_left₀ (norm_nonneg w) hw_lt3.le 3).trans_eq (by norm_num)
  have hΔZ3_n : ‖ΔZ3 n‖ ≤ B_term * d_z * Real.exp (-(1893 / 1000) * χ₀ * (n : ℝ)) := by
    have hh_n : |h| ≤ C_h * Real.exp (-(997 / 1000) * χ₀ * (n : ℝ)) := hh_exp n le_rfl
    have ht1 : ‖(w' - w - (h : ℂ) * w ^ 2) • toC2 (Y_s' n)‖ ≤
        (2 * C_h ^ 2 * K_f) * ‖w‖ ^ 3 * Real.exp (-(2993 / 1000) * χ₀ * (n : ℝ)) := by
      rw [norm_smul]
      have hex2 : (C_h * Real.exp (-(997 / 1000) * χ₀ * (n : ℝ))) ^ 2 =
          C_h ^ 2 * Real.exp (-(1994 / 1000) * χ₀ * (n : ℝ)) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
      have h1 : ‖w' - w - (h : ℂ) * w ^ 2‖ ≤
          (2 * C_h ^ 2 * ‖w‖ ^ 3) * Real.exp (-(1994 / 1000) * χ₀ * (n : ℝ)) :=
        hp_bd.2.2.2.2.2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg h) hh_n 2) (by norm_num))
          (pow_nonneg (norm_nonneg w) 3)).trans_eq (by rw [hex2]; ring))
      exact (mul_le_mul h1 ((norm_toC2_le_eucNorm2 _).trans (hEY' n).2)
        (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg C_h))
          (pow_nonneg (norm_nonneg w) 3)) (Real.exp_nonneg _))).trans_eq
        (by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 1 <;> [ring; (congr 1; ring)])
    have ht2 : ‖(w' ^ 2 - w ^ 2) • toC2 (w2' n)‖ ≤
        (6 * C_h * C_w2) * ‖w‖ ^ 3 * Real.exp (-(2993 / 1000) * χ₀ * (n : ℝ)) := by
      rw [norm_smul]
      have h1 : ‖w' ^ 2 - w ^ 2‖ ≤
          (6 * C_h * ‖w‖ ^ 3) * Real.exp (-(997 / 1000) * χ₀ * (n : ℝ)) :=
        hp_bd.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh_n (by norm_num)) (pow_nonneg (norm_nonneg w) 3)).trans_eq
          (by ring))
      exact (mul_le_mul h1 ((norm_toC2_le_eucNorm2 _).trans (hw2'_all n))
        (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCh_nn)
          (pow_nonneg (norm_nonneg w) 3)) (Real.exp_nonneg _))).trans_eq
        (by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 1 <;> [ring; (congr 1; ring)])
    have ht3 : ‖Z_c' n w' - w' • toC2 (Y_s' n) - w' ^ 2 • toC2 (w2' n)‖ ≤
        (8 * binC3 1 K_f A_hi d_max χ₀ C_q) * ‖w‖ ^ 3 *
          Real.exp (-(2993 / 1000) * χ₀ * (n : ℝ)) :=
      (hZ3'_can n hi_n w' hw'_3R).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw'3_le hC3_1) (Real.exp_nonneg _)).trans_eq (by ring))
    have hZt : ‖Z3_t n‖ ≤ (2 * C_h ^ 2 * K_f + 6 * C_h * C_w2 +
        8 * binC3 1 K_f A_hi d_max χ₀ C_q) * ‖w‖ ^ 3 *
        Real.exp (-(2993 / 1000) * χ₀ * (n : ℝ)) := by
      rw [show Z3_t n = (w' - w - (h : ℂ) * w ^ 2) • toC2 (Y_s' n) +
          (w' ^ 2 - w ^ 2) • toC2 (w2' n) +
          (Z_c' n w' - w' • toC2 (Y_s' n) - w' ^ 2 • toC2 (w2' n)) by
          dsimp [Z3_t, w2_t]; ext <;> simp [toC2] <;> ring]
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ht1 ht2)) ht3)).trans_eq (by ring)
    have hsum3 : ‖ΔZ3 n‖ ≤
        (2 * C_h ^ 2 * K_f + 6 * C_h * C_w2 +
          8 * binC3 1 K_f A_hi d_max χ₀ C_q + binC3 1 K'_f A_hi d_max χ₀ C'_q) *
          27 * Real.exp (-(2993 / 1000) * χ₀ * (n : ℝ)) :=
      ((norm_sub_le _ _).trans (add_le_add (hZ3_can n hi_n w hw_3R) hZt)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw3_27 hBterm_pre_nn) (Real.exp_nonneg _)))
    have hex_split : Real.exp (-(2993 / 1000) * χ₀ * (n : ℝ)) ≤
        Real.exp ((1100 / 1000) * χ₀) * d_z * Real.exp (-(1893 / 1000) * χ₀ * (n : ℝ)) := by
      rw [show -(2993 / 1000 : ℝ) * χ₀ * (n : ℝ) =
          -(1100 / 1000) * χ₀ * (n : ℝ) + -(1893 / 1000) * χ₀ * (n : ℝ) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hterm_n (Real.exp_nonneg _)
    exact (hsum3.trans (mul_le_mul_of_nonneg_left hex_split
      (mul_nonneg hBterm_pre_nn (by norm_num)))).trans_eq (by dsimp [B_term]; ring)
  set Δ_0 := (1 + C_Y + C_w0) * d_z
  have hΔ0_nn : 0 ≤ Δ_0 := mul_nonneg h1CYw_nn hdz_nn
  have hΔ1_swap : |A - A| + norm2 (z_l - z_l') + norm2 (Y_z - Y_z') ≤ Δ_0 := by
    rw [sub_self, abs_zero, zero_add, ← neg_sub z_l' z_l, norm2_neg,
      ← neg_sub Y_z' Y_z, norm2_neg]
    have h1 : d_z + norm2 (Y_z' - Y_z) ≤ (1 + C_Y) * d_z := by
      rw [show (1 + C_Y) * d_z = d_z + C_Y * d_z by ring]; exact add_le_add le_rfl hY_lip
    have h2 : (1 + C_Y) * d_z ≤ Δ_0 := by
      rw [show Δ_0 = (1 + C_Y) * d_z + C_w0 * d_z by dsimp only [Δ_0]; ring]
      exact le_add_of_nonneg_right (mul_nonneg hCw0_nn hdz_nn)
    exact h1.trans h2
  have hY_swap := fun l => two_curve_Y_diff_bound hχ₀ (K_B := 1) le_rfl hKf' hAhi hd1
    hc_bd hA hA_hi hA.le hA_hi one_ne_zero (by norm_num) hbr'
    (fun k => (hEY'_K' k).1) (fun k => (hEY'_K' k).2) (fun k => (hEY_K' k).2) hΔ1_swap l
  have hInh_nn := binCDZ3Inhom_nonneg hχ₀ le_rfl hKf' hAhi hd1 hCq' hCw2
  have hΔS_bd : ∀ l, i_ref ≤ l → l < n →
      ‖ΔS l‖ ≤ binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 * Δ_0 * 27 *
          Real.exp (-(1940 / 1000) * χ₀ * (l : ℝ)) +
        binCDZ3Hom K'_f A_hi d_max C'_q * Real.exp (-(199 / 1000) * χ₀ * (l : ℝ)) *
          ‖ΔZ3 (l + 1)‖ := by
    intro l hl_ge hl_lt
    have hl1_cut : i_cut ≤ l + 1 := le_trans hiref_cut (le_trans hl_ge (Nat.le_succ l))
    have hRl : 1 ≤ Real.exp ((800 / 1000) * χ₀ * (l : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by positivity) (Nat.cast_nonneg l))
    have hRl1 : (13 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ)) :=
      hR13.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (le_trans hl_ge (Nat.le_succ l))) (by positivity)))
    have hw_4R : w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ))) := by
      rw [mem_ball, dist_zero_right]; linarith only [hw_lt3, hRl1]
    have hw'_4R : w' ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ))) := by
      rw [mem_ball, dist_zero_right]; linarith only [hw'_lt6, hRl1]
    obtain ⟨hb_one, hb_lin, hb_q⟩ := hZ_ub (l + 1) hl1_cut (l + 1) le_rfl w hw_4R
    obtain ⟨hb'_one, hb'_lin, hb'_q⟩ := hZ'_ub (l + 1) hl1_cut (l + 1) le_rfl w' hw'_4R
    have hex999 := exp_succ_le_neg (by norm_num : (0 : ℝ) ≤ 999 / 1000) hχ₀.le l
    have hex1996 := exp_succ_le_neg (by norm_num : (0 : ℝ) ≤ 1996 / 1000) hχ₀.le l
    have hex2993 := exp_succ_le_neg (by norm_num : (0 : ℝ) ≤ 2993 / 1000) hχ₀.le l
    have hex941 := exp_succ_le_neg (by norm_num : (0 : ℝ) ≤ 941 / 1000) hχ₀.le l
    have hQt_bd : ‖(Z_c' (l + 1) w').2 - w * ((Y_s' (l + 1)).2 : ℂ)‖ ≤
        C'_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by
      have hp1 : ‖Z_c' (l + 1) w' - w' • toC2 (Y_s' (l + 1))‖ ≤
          (4 * C_q) * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ)) :=
        hb'_q.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw'2_le hCq)
          (Real.exp_nonneg _)).trans_eq (by ring))
      have hp2 : ‖(w' - w) • toC2 (Y_s' (l + 1))‖ ≤
          (2 * C_h * K_f) * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ)) := by
        rw [norm_smul]
        have hhw : ‖w' - w‖ ≤
            (2 * C_h * ‖w‖ ^ 2) * Real.exp (-(997 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ)) :=
          hp_bd.2.2.2.1.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hh_exp (l + 1) hl_lt) (by norm_num))
            (sq_nonneg _)).trans_eq (by ring))
        exact (mul_le_mul hhw ((norm_toC2_le_eucNorm2 _).trans (hEY' (l + 1)).2)
          (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCh_nn) (sq_nonneg _))
            (Real.exp_nonneg _))).trans_eq
          (by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 1 <;> [ring; (congr 1; ring)])
      have h1 : ‖Z_c' (l + 1) w' - w • toC2 (Y_s' (l + 1))‖ ≤
          C'_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ)) := by
        rw [show Z_c' (l + 1) w' - w • toC2 (Y_s' (l + 1)) =
            (Z_c' (l + 1) w' - w' • toC2 (Y_s' (l + 1))) + (w' - w) • toC2 (Y_s' (l + 1)) by
            ext <;> simp [toC2] <;> ring]
        exact ((norm_add_le _ _).trans (add_le_add hp1 hp2)).trans_eq (by dsimp [C'_q]; ring)
      rw [show (Z_c' (l + 1) w').2 - w * ((Y_s' (l + 1)).2 : ℂ) =
          (Z_c' (l + 1) w' - w • toC2 (Y_s' (l + 1))).2 by simp [toC2]]
      exact ((le_max_right _ _).trans h1).trans
        (mul_le_mul_of_nonneg_left hex1996 (mul_nonneg hCq' (sq_nonneg _)))
    have h2Kf0 : 0 ≤ 2 * K_f := mul_nonneg zero_le_two hKf0
    have h2Kf'0 : 0 ≤ 2 * K'_f := mul_nonneg zero_le_two hKf'_nn
    have hsrc_w := norm_Z3_diff_source_le hχ₀ le_rfl hKf' hAhi hd1 hCq' hCw2 hΔ0_nn
      (hc_bd l) hA hA_hi (by rw [sub_self, abs_zero]; exact hΔ0_nn)
      l w (hw_lt3.le.trans (by linarith only [hRl])) (hY_swap l).1
      ((le_max_right _ _).trans hb'_one) ((le_max_right _ _).trans hb_one)
      (((le_max_right _ _).trans hb'_lin).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left hp_bd.2.2.1 h2Kf0) hex999
          (Real.exp_nonneg _) (mul_nonneg h2Kf0 (mul_nonneg zero_le_two (norm_nonneg w)))).trans_eq
          (by dsimp [K'_f]; ring)))
      (((le_max_right _ _).trans hb_lin).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hKf_le])
          (norm_nonneg w)) hex999 (Real.exp_nonneg _) (mul_nonneg h2Kf'0 (norm_nonneg w))))
      (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left ((abs_snd_le_norm2 _).trans
            (((hEY'_K' (l + 1)).2).trans (mul_le_mul_of_nonneg_left hex999 hKf'_nn)))
            (norm_nonneg w)).trans_eq (by ring))
      (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left ((abs_snd_le_norm2 _).trans
            (((hEY_K' (l + 1)).2).trans (mul_le_mul_of_nonneg_left hex999 hKf'_nn)))
            (norm_nonneg w)).trans_eq (by ring))
      hQt_bd
      (by rw [show (Z_c (l + 1) w).2 - w * ((Y_s (l + 1)).2 : ℂ) =
              (Z_c (l + 1) w - w • toC2 (Y_s (l + 1))).2 by simp [toC2]]
          exact ((le_max_right _ _).trans hb_q).trans
            (mul_le_mul (mul_le_mul_of_nonneg_right hCq_le (sq_nonneg _))
              hex1996 (Real.exp_nonneg _) (mul_nonneg hCq' (sq_nonneg _))))
      ((hZ3_can (l + 1) (le_trans hl_ge (Nat.le_succ l)) w hw_3R).trans
        (mul_le_mul_of_nonneg_left hex2993 (mul_nonneg hC3_2 (pow_nonneg (norm_nonneg w) 3))))
      (by rw [show w * ((Y_s (l + 1)).2 : ℂ) - w * ((Y_s' (l + 1)).2 : ℂ) =
              w * (((Y_s (l + 1) - Y_s' (l + 1)).2 : ℝ) : ℂ) by
              simp only [Prod.snd_sub, Complex.ofReal_sub]; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hex30 : Real.exp ((30 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ)) =
              Real.exp ((30 / 1000) * χ₀) * Real.exp ((30 / 1000) * χ₀ * (l : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          exact (mul_le_mul_of_nonneg_left ((abs_snd_le_norm2 _).trans (hY_swap (l + 1)).2)
            (norm_nonneg w)).trans_eq (by rw [hex30]; ring))
      (by rw [show w ^ 2 * ((w2 (l + 1)).2 : ℂ) - w ^ 2 * ((w2_t (l + 1)).2 : ℂ) =
              -(w ^ 2 * (((w2_t (l + 1) - w2 (l + 1)).2 : ℝ) : ℂ)) by
              simp only [Prod.snd_sub, Complex.ofReal_sub]; ring,
            norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left ((abs_snd_le_norm2 _).trans
            ((hw2_diff_all (l + 1)).trans (mul_le_mul_of_nonneg_left hex941
              (mul_nonneg hCDw2_raw_nn hΔ0_nn)))) (sq_nonneg _)).trans_eq (by ring))
    exact hsrc_w.trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw3_27 (mul_nonneg hInh_nn hΔ0_nn)) (Real.exp_nonneg _)) le_rfl)
  have hCT_nn : 0 ≤ binCT 1 K'_f := by dsimp [binCT]; positivity
  have hrat939 : Real.exp (-(939 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχ₀])
  have hBinh_nn : 0 ≤ B_inh := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCT_nn hInh_nn)
    h1CYw_nn) (by norm_num)) (inv_pos.mpr (sub_pos.mpr hrat939)).le
  have hMZ3_dz_nn : 0 ≤ 2 * (binCT 1 K'_f * B_term + B_inh) * d_z :=
    mul_nonneg (mul_nonneg zero_le_two (add_nonneg (mul_nonneg hCT_nn hBterm_nn) hBinh_nn)) hdz_nn
  have hex_iref1 : Real.exp (-(1890 / 1000) * χ₀ * (i_ref : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hχ₀.le (Nat.cast_nonneg i_ref); linarith only [this])
  have hΔZ3_iref := (finite_backward_Z3_bound hχ₀ hKf' hAhi hd1 hCq' hCw2 hBterm_nn
    hCY_nn hCw0_nn hdz_nn hi_n
    (fun hab v => transfer_bin_ct hχ₀ hKf' le_rfl hbr'
      (fun l => (hEY'_K' l).1) (fun l => (hEY'_K' l).2) hab v)
    hhom_half hΔZ3_step hΔZ3_n hΔS_bd).trans
    (mul_le_mul_of_nonneg_left hex_iref1 hMZ3_dz_nn)
  rw [mul_one] at hΔZ3_iref
  change ‖Z_c' i_ref w' - Z_c i_ref w‖ ≤ _
  rw [show Z_c' i_ref w' - Z_c i_ref w =
      w • toC2 (Y_s' i_ref - Y_s i_ref) + w ^ 2 • toC2 (w2_t i_ref - w2 i_ref) - ΔZ3 i_ref by
      dsimp [ΔZ3, Z3_c, Z3_t]; ext <;> simp [toC2] <;> ring]
  have hp1 : ‖w • toC2 (Y_s' i_ref - Y_s i_ref)‖ ≤
      (3 * binCDY 1 K'_f A_hi d_max χ₀ * (1 + C_Y + C_w0) *
        Real.exp ((30 / 1000) * χ₀ * (i_ref : ℝ))) * d_z := by
    rw [norm_smul, ← neg_sub (Y_s i_ref) (Y_s' i_ref),
      show toC2 (-(Y_s i_ref - Y_s' i_ref)) = -toC2 (Y_s i_ref - Y_s' i_ref) by
        ext <;> simp [toC2], norm_neg]
    exact (mul_le_mul hw_lt3.le ((norm_toC2_le_eucNorm2 _).trans (hY_swap i_ref).2)
      (norm_nonneg _) (by norm_num)).trans_eq (by dsimp [Δ_0]; ring)
  have hp2 : ‖w ^ 2 • toC2 (w2_t i_ref - w2 i_ref)‖ ≤ (9 * C_Dw2) * d_z := by
    rw [norm_smul, norm_pow]
    have hw2_9 : ‖w‖ ^ 2 ≤ 9 := (pow_le_pow_left₀ (norm_nonneg w) hw_lt3.le 2).trans_eq (by norm_num)
    have hex1 : Real.exp (-(941 / 1000) * χ₀ * (i_ref : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := mul_nonneg hχ₀.le (Nat.cast_nonneg i_ref); linarith only [this])
    have hw2d : ‖toC2 (w2_t i_ref - w2 i_ref)‖ ≤ C_Dw2 * d_z :=
      ((norm_toC2_le_eucNorm2 _).trans (hw2_diff_all i_ref)).trans
        ((mul_le_mul_of_nonneg_left hex1 (mul_nonneg hCDw2_raw_nn hΔ0_nn)).trans_eq
          (by dsimp [C_Dw2, Δ_0]; ring))
    exact (mul_le_mul hw2_9 hw2d (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hp1 hp2)) hΔZ3_iref)).trans_eq (by dsimp [C_ref]; ring)

end SmallParameterStandardMap.Rigidity.R23
