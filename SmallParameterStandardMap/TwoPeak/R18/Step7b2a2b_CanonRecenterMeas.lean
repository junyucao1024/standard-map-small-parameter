module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2a2a_CanonPullbackBase

@[expose] public section

/-!
# `R18` Step 7b2a2b: Canonical Curve Pullback Convergence & Jointly Measurable `canonRecenter`

Exports:
1. `tendsto_canonPointApprox`: backward pullback convergence `canonPointApprox A d z.1.val z₀ Y t n → C.Γ 0 t`.
2. `canonLiftPoint`, `canonLiftDeriv`, `canonRecenter`: deterministic canonical recentering `X ↦ S_t X`.
3. `measurable_canonRecenter_uncurry`: joint measurability of `(ω, t) ↦ (canonRecenter t (X ω)).encode`.
4. `canonRecenter_spec_of_recentering`: exact identification of `canonRecenter t X` with any witness
   of `IsCanonicalRecentering X X' t`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Backward Pullback Convergence `canonPointApprox → C.Γ 0 t` -/

private lemma det_scheduleLiftDerivIter_one (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) (m : ℕ) :
    (scheduleLiftDerivIter A d i₀ m z₀).det = 1 := by
  induction m with
  | zero => simp [scheduleLiftDerivIter]
  | succ r ih => rw [scheduleLiftDerivIter, Matrix.det_mul, ih, mul_one]; simp [scheduleLiftDeriv, Matrix.det_fin_two]

private lemma decomp_det2_of_br {d₀ : ℝ} {E Y : ℝ × ℝ} (hb : d₀ * det2 E Y = 1) (v : ℝ × ℝ) :
    v = (d₀ * det2 v Y) • E + (d₀ * det2 E v) • Y := by
  dsimp only [det2] at hb; ext
  · dsimp only [det2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination -v.1 * hb
  · dsimp only [det2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination -v.2 * hb

private lemma canonPointApprox_downward_bounds {A d₀ χ : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z₀ E Y : ℝ × ℝ}
    (hχ : 0 < χ) (hbr : d₀ * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z₀ E Y d₀) (t : ℝ)
    {η C_EY C_w C_a C_b K_A K_tot : ℝ} (hη_pos : 0 < η) (hη_χ : η ≤ χ / 20)
    (hCEY_ge1 : 1 ≤ C_EY) (hCw_nn : 0 ≤ C_w) (hCa_nn : 0 ≤ C_a) (_hCb_nn : 0 ≤ C_b)
    (hKA_eq : K_A = |A| * max 1 (|d.entry 0| + |d.entry 1|))
    (hKtot_eq : K_tot = |d₀| * K_A * C_EY * (C_w + 1) * (2 * C_EY * Real.exp (χ + η)) ^ 2 + 1)
    (hfwd : ∀ n : ℕ,
      let E_n := matApp (scheduleLiftDerivIter A d z.1.val n z₀) E
      let Y_n := matApp (scheduleLiftDerivIter A d z.1.val n z₀) Y
      let w_n := C.Γ (n : ℤ) t - scheduleLiftIter A d z.1.val n z₀
      norm2 E_n ≤ C_EY * Real.exp ((χ + η) * (n : ℝ)) ∧
      norm2 Y_n ≤ C_EY * Real.exp (-(χ - η) * (n : ℝ)) ∧
      norm2 w_n ≤ C_w * Real.exp (-(χ - η) * (n : ℝ)) ∧
      |d₀ * det2 w_n Y_n| ≤ C_a * Real.exp (-(3 * χ - 3 * η) * (n : ℝ)) ∧
      |d₀ * det2 E_n w_n - t| ≤ C_b * Real.exp (-(χ - 3 * η) * (n : ℝ)))
    {k₀ : ℕ}
    (hk₀_half : (K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * (k₀ : ℝ)) < 1 / 2)
    (hk₀_q2 : (K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * (k₀ : ℝ)) < 1 - Real.exp (-(2 * χ - 4 * η)))
    (hk₀_small : 2 * (max C_a C_b + 1) * (2 * C_EY * Real.exp (χ + η)) * Real.exp (-(χ - 3 * η) * (k₀ : ℝ)) < 1)
    {n : ℕ} (hn : k₀ ≤ n) :
    ∀ r : ℕ, r ≤ n - k₀ →
      let k := n - r
      let E_k := matApp (scheduleLiftDerivIter A d z.1.val k z₀) E
      let Y_k := matApp (scheduleLiftDerivIter A d z.1.val k z₀) Y
      let M_n := 2 * (max C_a C_b + 1) * Real.exp (-(χ - 3 * η) * (n : ℝ))
      let u_k := scheduleLiftInvIter A d ((z.1.val : ℤ) + (k : ℤ)) (n - k)
        (scheduleLiftIter A d z.1.val n z₀ + t • matApp (scheduleLiftDerivIter A d z.1.val n z₀) Y)
      |d₀ * det2 E_k (u_k - C.Γ (k : ℤ) t)| ≤
        M_n * (1 / 2 + (K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * (k : ℝ))) ∧
      |d₀ * det2 (u_k - C.Γ (k : ℤ) t) Y_k| ≤
        M_n * Real.exp (-(2 * χ - 4 * η) * (k : ℝ)) := by
  let i₀ : ℤ := z.1.val
  let z_n (m : ℕ) : ℝ × ℝ := scheduleLiftIter A d i₀ m z₀
  let DF (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := scheduleLiftDerivIter A d i₀ m z₀
  let E_n (m : ℕ) : ℝ × ℝ := matApp (DF m) E
  let Y_n (m : ℕ) : ℝ × ℝ := matApp (DF m) Y
  let w_n (m : ℕ) : ℝ × ℝ := C.Γ (m : ℤ) t - z_n m
  let M_n : ℝ := 2 * (max C_a C_b + 1) * Real.exp (-(χ - 3 * η) * (n : ℝ))
  let u_at (k : ℕ) : ℝ × ℝ := scheduleLiftInvIter A d (i₀ + (k : ℤ)) (n - k) (z_n n + t • Y_n n)
  have hKA_nn : 0 ≤ K_A := by rw [hKA_eq]; positivity
  have hKtot_pos : 0 < K_tot := by rw [hKtot_eq]; positivity
  have hM_nn : 0 ≤ M_n := by dsimp only [M_n]; positivity
  have hq_lt1 : Real.exp (-(χ - 11 * η)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q_pos : 0 < 1 - Real.exp (-(χ - 11 * η)) := sub_pos.mpr hq_lt1
  have hdet_step : ∀ j u, (scheduleLiftDeriv A d j u).det = 1 := fun j u => by simp [scheduleLiftDeriv, Matrix.det_fin_two]
  have hbr_n : ∀ m, d₀ * det2 (E_n m) (Y_n m) = 1 := fun m => by
    have h : det2 (E_n m) (Y_n m) = (DF m).det * det2 E Y := by simp [E_n, Y_n, det2, matApp, Matrix.det_fin_two]; ring
    rw [h, det_scheduleLiftDerivIter_one, one_mul]; exact hbr
  have hdecomp : ∀ (m : ℕ) (v : ℝ × ℝ), v = (d₀ * det2 v (Y_n m)) • E_n m + (d₀ * det2 (E_n m) v) • Y_n m :=
    fun m v => decomp_det2_of_br (hbr_n m) v
  have hM_small : M_n * (2 * C_EY * Real.exp (χ + η)) ≤ 1 := by
    have hmono : Real.exp (-(χ - 3 * η) * (n : ℝ)) ≤ Real.exp (-(χ - 3 * η) * (k₀ : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr hn])
    have hc_nn : 0 ≤ 2 * (max C_a C_b + 1) * (2 * C_EY * Real.exp (χ + η)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hmono hc_nn
    have h2 : M_n * (2 * C_EY * Real.exp (χ + η)) =
        2 * (max C_a C_b + 1) * (2 * C_EY * Real.exp (χ + η)) * Real.exp (-(χ - 3 * η) * (n : ℝ)) := by dsimp only [M_n]; ring
    linarith
  intro r
  induction r with
  | zero =>
    intro _
    have hu_n : u_at n - C.Γ (n : ℤ) t = (-(d₀ * det2 (w_n n) (Y_n n))) • E_n n + (t - d₀ * det2 (E_n n) (w_n n)) • Y_n n := by
      dsimp only [u_at]; rw [Nat.sub_self]; dsimp only [scheduleLiftInvIter]
      have hw_dec := hdecomp n (w_n n)
      have h1 := congrArg Prod.fst hw_dec
      have h2 := congrArg Prod.snd hw_dec
      dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      ext
      · dsimp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have hsub : (z_n n).1 + t * (Y_n n).1 - (C.Γ (n : ℤ) t).1 = t * (Y_n n).1 - (w_n n).1 := by dsimp only [w_n, Prod.fst_sub]; ring
        rw [hsub, h1]; ring
      · dsimp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have hsub : (z_n n).2 + t * (Y_n n).2 - (C.Γ (n : ℤ) t).2 = t * (Y_n n).2 - (w_n n).2 := by dsimp only [w_n, Prod.snd_sub]; ring
        rw [hsub, h2]; ring
    have hβ_n : d₀ * det2 (E_n n) (u_at n - C.Γ (n : ℤ) t) = t - d₀ * det2 (E_n n) (w_n n) := by
      rw [hu_n]; have hb := hbr_n n
      simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hb ⊢
      linear_combination (t - d₀ * ((E_n n).1 * (w_n n).2 - (E_n n).2 * (w_n n).1)) * hb
    have hα_n : d₀ * det2 (u_at n - C.Γ (n : ℤ) t) (Y_n n) = -(d₀ * det2 (w_n n) (Y_n n)) := by
      rw [hu_n]; have hb := hbr_n n
      simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hb ⊢
      linear_combination -(d₀ * ((w_n n).1 * (Y_n n).2 - (w_n n).2 * (Y_n n).1)) * hb
    simp only [Nat.sub_zero]
    constructor
    · change |d₀ * det2 (E_n n) (u_at n - C.Γ (n : ℤ) t)| ≤ _
      rw [hβ_n, abs_sub_comm]
      have h1 : |d₀ * det2 (E_n n) (w_n n) - t| ≤ M_n * (1 / 2) := by
        dsimp only [M_n]; refine (hfwd n).2.2.2.2.trans ?_
        have hcb : C_b ≤ max C_a C_b + 1 := (le_max_right _ _).trans (by linarith)
        have := mul_le_mul_of_nonneg_right hcb (Real.exp_pos (-(χ - 3 * η) * (n : ℝ))).le
        linarith
      have h2 : 0 ≤ M_n * ((K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * (n : ℝ))) := by positivity
      linarith
    · change |d₀ * det2 (u_at n - C.Γ (n : ℤ) t) (Y_n n)| ≤ _
      rw [hα_n, abs_neg]
      refine (hfwd n).2.2.2.1.trans ?_
      have h1 : C_a ≤ 2 * (max C_a C_b + 1) := by linarith [le_max_left C_a C_b, hCa_nn]
      have h2 : Real.exp (-(3 * χ - 3 * η) * (n : ℝ)) ≤
          Real.exp (-(χ - 3 * η) * (n : ℝ)) * Real.exp (-(2 * χ - 4 * η) * (n : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hη_pos, Nat.cast_nonneg (α := ℝ) n])
      exact (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  | succ r ih =>
    intro hr
    have hr_le : r ≤ n - k₀ := Nat.le_of_succ_le hr
    obtain ⟨hβ_next, hα_next⟩ := ih hr_le
    set k := n - (r + 1)
    have hk_ge : k₀ ≤ k := by omega
    have hkn : k + 1 = n - r := by omega
    have hβ_next' : |d₀ * det2 (E_n (k + 1)) (u_at (k + 1) - C.Γ ((k + 1 : ℕ) : ℤ) t)| ≤
        M_n * (1 / 2 + (K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * ((k + 1 : ℕ) : ℝ))) := by
      simpa only [hkn] using hβ_next
    have hα_next' : |d₀ * det2 (u_at (k + 1) - C.Γ ((k + 1 : ℕ) : ℤ) t) (Y_n (k + 1))| ≤
        M_n * Real.exp (-(2 * χ - 4 * η) * ((k + 1 : ℕ) : ℝ)) := by
      simpa only [hkn] using hα_next
    have hβ_leM : |d₀ * det2 (E_n (k + 1)) (u_at (k + 1) - C.Γ ((k + 1 : ℕ) : ℤ) t)| ≤ M_n := by
      have hmono : Real.exp (-(χ - 11 * η) * ((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-(χ - 11 * η) * (k₀ : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hχ, hη_χ, Nat.cast_le (α := ℝ).mpr (show k₀ ≤ k + 1 by omega)])
      have htk : (K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * ((k + 1 : ℕ) : ℝ)) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hmono (div_nonneg hKtot_pos.le h1q_pos.le)).trans hk₀_half.le
      have hsum1 : 1 / 2 + (K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
        linarith only [htk]
      exact hβ_next'.trans ((mul_le_mul_of_nonneg_left hsum1 hM_nn).trans_eq (mul_one _))
    let δ_next : ℝ × ℝ := u_at (k + 1) - C.Γ ((k + 1 : ℕ) : ℤ) t
    have hδ_le : norm2 δ_next ≤ M_n * (2 * C_EY * Real.exp (χ + η)) * Real.exp (-(χ - 5 * η) * (k : ℝ)) := by
      rw [hdecomp (k + 1) δ_next]
      refine (norm2_add_le_cm _ _).trans ?_
      rw [norm2_smul_cm, norm2_smul_cm]
      have h1exp : 1 ≤ Real.exp (χ + η) := Real.one_le_exp (by linarith)
      have hle_MC : M_n * C_EY ≤ M_n * (C_EY * Real.exp (χ + η)) := by
        have h1 : C_EY ≤ C_EY * Real.exp (χ + η) := le_mul_of_one_le_right (by linarith) h1exp
        exact mul_le_mul_of_nonneg_left h1 hM_nn
      have ht1 : |d₀ * det2 δ_next (Y_n (k + 1))| * norm2 (E_n (k + 1)) ≤
          M_n * (C_EY * Real.exp (χ + η)) * Real.exp (-(χ - 5 * η) * (k : ℝ)) := by
        have h1 : Real.exp (-(χ - 5 * η) * ((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-(χ - 5 * η) * (k : ℝ)) :=
          Real.exp_le_exp.mpr (by push_cast; nlinarith)
        calc _ ≤ (M_n * Real.exp (-(2 * χ - 4 * η) * ((k + 1 : ℕ) : ℝ))) * (C_EY * Real.exp ((χ + η) * ((k + 1 : ℕ) : ℝ))) :=
              mul_le_mul hα_next' (hfwd (k + 1)).1 (Real.sqrt_nonneg _) (by positivity)
          _ = M_n * C_EY * Real.exp (-(χ - 5 * η) * ((k + 1 : ℕ) : ℝ)) := by
              rw [show -(χ - 5 * η) * ((k + 1 : ℕ) : ℝ) = -(2 * χ - 4 * η) * ((k + 1 : ℕ) : ℝ) + (χ + η) * ((k + 1 : ℕ) : ℝ) by ring,
                Real.exp_add]; ring
          _ ≤ M_n * (C_EY * Real.exp (χ + η)) * Real.exp (-(χ - 5 * η) * (k : ℝ)) :=
              mul_le_mul hle_MC h1 (Real.exp_pos _).le (by positivity)
      have ht2 : |d₀ * det2 (E_n (k + 1)) δ_next| * norm2 (Y_n (k + 1)) ≤
          M_n * (C_EY * Real.exp (χ + η)) * Real.exp (-(χ - 5 * η) * (k : ℝ)) := by
        have h1 : Real.exp (-(χ - η) * ((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-(χ - 5 * η) * (k : ℝ)) :=
          Real.exp_le_exp.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k])
        calc _ ≤ M_n * (C_EY * Real.exp (-(χ - η) * ((k + 1 : ℕ) : ℝ))) :=
              mul_le_mul hβ_leM (hfwd (k + 1)).2.1 (Real.sqrt_nonneg _) (by positivity)
          _ = M_n * C_EY * Real.exp (-(χ - η) * ((k + 1 : ℕ) : ℝ)) := by ring
          _ ≤ M_n * (C_EY * Real.exp (χ + η)) * Real.exp (-(χ - 5 * η) * (k : ℝ)) :=
              mul_le_mul hle_MC h1 (Real.exp_pos _).le (by positivity)
      linarith
    have hu_step : u_at k = scheduleLiftInv A d (i₀ + (k : ℤ)) (u_at (k + 1)) := by
      dsimp only [u_at]
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub]
      have hadd := scheduleLiftInvIter_add A d (i₀ + (k : ℤ)) 1 (n - (k + 1)) (z_n n + t • Y_n n)
      rw [show 1 + (n - (k + 1)) = (n - (k + 1)) + 1 by omega] at hadd
      rw [hadd, show i₀ + (k : ℤ) + ((1 : ℕ) : ℤ) = i₀ + ((k + 1 : ℕ) : ℤ) by push_cast; ring]; rfl
    have hC_step : C.Γ (k : ℤ) t = scheduleLiftInv A d (i₀ + (k : ℤ)) (C.Γ ((k + 1 : ℕ) : ℤ) t) := by
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl, C.transport (k : ℤ) t, scheduleLiftInv_scheduleLift]
    let Dinv_k := (scheduleLiftDeriv A d (i₀ + (k : ℤ)) (z_n k))⁻¹
    let Δ_k : ℝ × ℝ := (u_at k - C.Γ (k : ℤ) t) - matApp Dinv_k δ_next
    have hΔ_le : norm2 Δ_k ≤ K_A * (C_w + 1) * (2 * C_EY * Real.exp (χ + η)) ^ 2 * M_n * Real.exp (-(2 * χ - 10 * η) * (k : ℝ)) := by
      have h1 := scheduleLiftInv_step_err A d (i₀ + (k : ℤ)) (z_n k) (C.Γ ((k + 1 : ℕ) : ℤ) t) δ_next
      have h2 : C.Γ ((k + 1 : ℕ) : ℤ) t + δ_next = u_at (k + 1) := by dsimp only [δ_next]; abel
      rw [h2, ← hu_step, ← hC_step, ← hKA_eq] at h1
      have hδ_le1 : norm2 δ_next ≤ Real.exp (-(χ - 5 * η) * (k : ℝ)) :=
        hδ_le.trans ((mul_le_mul_of_nonneg_right hM_small (Real.exp_pos _).le).trans_eq (one_mul _))
      have hquad : norm2 (w_n k) * norm2 δ_next + norm2 δ_next ^ 2 ≤
          (C_w + 1) * (2 * C_EY * Real.exp (χ + η)) ^ 2 * M_n * Real.exp (-(2 * χ - 10 * η) * (k : ℝ)) := by
        have hc1 : 1 ≤ 2 * C_EY * Real.exp (χ + η) := by
          have he1 : 1 ≤ Real.exp (χ + η) := Real.one_le_exp (by linarith)
          have h1 : 1 * 1 ≤ (2 * C_EY) * Real.exp (χ + η) := mul_le_mul (by linarith) he1 zero_le_one (by linarith)
          linarith
        have hcsq : 2 * C_EY * Real.exp (χ + η) ≤ (2 * C_EY * Real.exp (χ + η)) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right (by linarith) hc1
        have hwδ : norm2 (w_n k) * norm2 δ_next ≤
            C_w * (2 * C_EY * Real.exp (χ + η)) * M_n * Real.exp (-(2 * χ - 10 * η) * (k : ℝ)) := by
          have hexp : Real.exp (-(χ - η) * (k : ℝ)) * Real.exp (-(χ - 5 * η) * (k : ℝ)) ≤ Real.exp (-(2 * χ - 10 * η) * (k : ℝ)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hη_pos, Nat.cast_nonneg (α := ℝ) k])
          calc norm2 (w_n k) * norm2 δ_next
              ≤ (C_w * Real.exp (-(χ - η) * (k : ℝ))) * (M_n * (2 * C_EY * Real.exp (χ + η)) * Real.exp (-(χ - 5 * η) * (k : ℝ))) :=
                mul_le_mul (hfwd k).2.2.1 hδ_le (Real.sqrt_nonneg _) (by positivity)
            _ = (C_w * (2 * C_EY * Real.exp (χ + η)) * M_n) * (Real.exp (-(χ - η) * (k : ℝ)) * Real.exp (-(χ - 5 * η) * (k : ℝ))) := by ring
            _ ≤ (C_w * (2 * C_EY * Real.exp (χ + η)) * M_n) * Real.exp (-(2 * χ - 10 * η) * (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
        have hδsq : norm2 δ_next ^ 2 ≤ (2 * C_EY * Real.exp (χ + η)) * M_n * Real.exp (-(2 * χ - 10 * η) * (k : ℝ)) := by
          have hexp : Real.exp (-(χ - 5 * η) * (k : ℝ)) * Real.exp (-(χ - 5 * η) * (k : ℝ)) = Real.exp (-(2 * χ - 10 * η) * (k : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [sq]
          calc norm2 δ_next * norm2 δ_next
              ≤ (M_n * (2 * C_EY * Real.exp (χ + η)) * Real.exp (-(χ - 5 * η) * (k : ℝ))) * Real.exp (-(χ - 5 * η) * (k : ℝ)) :=
                mul_le_mul hδ_le hδ_le1 (Real.sqrt_nonneg _) (by positivity)
            _ = (2 * C_EY * Real.exp (χ + η)) * M_n * (Real.exp (-(χ - 5 * η) * (k : ℝ)) * Real.exp (-(χ - 5 * η) * (k : ℝ))) := by ring
            _ = (2 * C_EY * Real.exp (χ + η)) * M_n * Real.exp (-(2 * χ - 10 * η) * (k : ℝ)) := by rw [hexp]
        have hsum_le : norm2 (w_n k) * norm2 δ_next + norm2 δ_next ^ 2 ≤
            (C_w + 1) * (2 * C_EY * Real.exp (χ + η)) * M_n * Real.exp (-(2 * χ - 10 * η) * (k : ℝ)) := by linarith only [hwδ, hδsq]
        refine hsum_le.trans ?_
        have hfact := mul_le_mul_of_nonneg_left hcsq (show 0 ≤ C_w + 1 by linarith)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfact hM_nn) (Real.exp_pos _).le
      exact h1.trans ((mul_le_mul_of_nonneg_left hquad hKA_nn).trans_eq (by ring))
    have hDinv_det : Dinv_k.det = 1 := by
      dsimp only [Dinv_k]; rw [Matrix.det_nonsing_inv, hdet_step, Ring.inverse_one]
    have hDinv_E : matApp Dinv_k (E_n (k + 1)) = E_n k := by
      dsimp only [E_n, DF, Dinv_k]; rw [scheduleLiftDerivIter]; change sl2MatApp _ (sl2MatApp (_ * _) _) = _
      rw [← sl2MatApp_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdet_step]; norm_num)), Matrix.one_mul]; rfl
    have hDinv_Y : matApp Dinv_k (Y_n (k + 1)) = Y_n k := by
      dsimp only [Y_n, DF, Dinv_k]; rw [scheduleLiftDerivIter]; change sl2MatApp _ (sl2MatApp (_ * _) _) = _
      rw [← sl2MatApp_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdet_step]; norm_num)), Matrix.one_mul]; rfl
    have hdet_inv : ∀ u v : ℝ × ℝ, det2 (matApp Dinv_k u) (matApp Dinv_k v) = det2 u v := fun u v => by
      rw [show det2 (matApp Dinv_k u) (matApp Dinv_k v) = Dinv_k.det * det2 u v by simp [det2, matApp, Matrix.det_fin_two]; ring, hDinv_det, one_mul]
    have hcoeff_le : |d₀| * K_A * C_EY * (C_w + 1) * (2 * C_EY * Real.exp (χ + η)) ^ 2 ≤ K_tot := by linarith [hKtot_eq]
    have hβ_step : |d₀ * det2 (E_n k) (u_at k - C.Γ (k : ℤ) t) - d₀ * det2 (E_n (k + 1)) δ_next| ≤
        K_tot * M_n * Real.exp (-(χ - 11 * η) * (k : ℝ)) := by
      have hdiff : d₀ * det2 (E_n k) (u_at k - C.Γ (k : ℤ) t) - d₀ * det2 (E_n (k + 1)) δ_next = d₀ * det2 (E_n k) Δ_k := by
        rw [← hdet_inv (E_n (k + 1)) δ_next, hDinv_E]; dsimp only [Δ_k, det2, Prod.fst_sub, Prod.snd_sub]; ring
      have hexp : Real.exp ((χ + η) * (k : ℝ)) * Real.exp (-(2 * χ - 10 * η) * (k : ℝ)) = Real.exp (-(χ - 11 * η) * (k : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hdiff, abs_mul]
      calc |d₀| * |det2 (E_n k) Δ_k| ≤ |d₀| * (norm2 (E_n k) * norm2 Δ_k) :=
            mul_le_mul_of_nonneg_left (abs_det2_le_cm _ _) (abs_nonneg _)
        _ ≤ |d₀| * ((C_EY * Real.exp ((χ + η) * (k : ℝ))) *
              (K_A * (C_w + 1) * (2 * C_EY * Real.exp (χ + η)) ^ 2 * M_n * Real.exp (-(2 * χ - 10 * η) * (k : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hfwd k).1 hΔ_le (Real.sqrt_nonneg _) (by positivity)) (abs_nonneg _)
        _ = (|d₀| * K_A * C_EY * (C_w + 1) * (2 * C_EY * Real.exp (χ + η)) ^ 2) * M_n *
              (Real.exp ((χ + η) * (k : ℝ)) * Real.exp (-(2 * χ - 10 * η) * (k : ℝ))) := by ring
        _ = (|d₀| * K_A * C_EY * (C_w + 1) * (2 * C_EY * Real.exp (χ + η)) ^ 2) * M_n * Real.exp (-(χ - 11 * η) * (k : ℝ)) := by rw [hexp]
        _ ≤ K_tot * M_n * Real.exp (-(χ - 11 * η) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff_le hM_nn) (Real.exp_pos _).le
    have hα_step : |d₀ * det2 (u_at k - C.Γ (k : ℤ) t) (Y_n k) - d₀ * det2 δ_next (Y_n (k + 1))| ≤
        K_tot * M_n * Real.exp (-(3 * χ - 11 * η) * (k : ℝ)) := by
      have hdiff : d₀ * det2 (u_at k - C.Γ (k : ℤ) t) (Y_n k) - d₀ * det2 δ_next (Y_n (k + 1)) = d₀ * det2 Δ_k (Y_n k) := by
        rw [← hdet_inv δ_next (Y_n (k + 1)), hDinv_Y]; dsimp only [Δ_k, det2, Prod.fst_sub, Prod.snd_sub]; ring
      have hexp : Real.exp (-(2 * χ - 10 * η) * (k : ℝ)) * Real.exp (-(χ - η) * (k : ℝ)) = Real.exp (-(3 * χ - 11 * η) * (k : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hdiff, abs_mul]
      calc |d₀| * |det2 Δ_k (Y_n k)| ≤ |d₀| * (norm2 Δ_k * norm2 (Y_n k)) :=
            mul_le_mul_of_nonneg_left (abs_det2_le_cm _ _) (abs_nonneg _)
        _ ≤ |d₀| * ((K_A * (C_w + 1) * (2 * C_EY * Real.exp (χ + η)) ^ 2 * M_n * Real.exp (-(2 * χ - 10 * η) * (k : ℝ))) *
              (C_EY * Real.exp (-(χ - η) * (k : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hΔ_le (hfwd k).2.1 (Real.sqrt_nonneg _) (by positivity)) (abs_nonneg _)
        _ = (|d₀| * K_A * C_EY * (C_w + 1) * (2 * C_EY * Real.exp (χ + η)) ^ 2) * M_n *
              (Real.exp (-(2 * χ - 10 * η) * (k : ℝ)) * Real.exp (-(χ - η) * (k : ℝ))) := by ring
        _ = (|d₀| * K_A * C_EY * (C_w + 1) * (2 * C_EY * Real.exp (χ + η)) ^ 2) * M_n * Real.exp (-(3 * χ - 11 * η) * (k : ℝ)) := by rw [hexp]
        _ ≤ K_tot * M_n * Real.exp (-(3 * χ - 11 * η) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff_le hM_nn) (Real.exp_pos _).le
    constructor
    · change |d₀ * det2 (E_n k) (u_at k - C.Γ (k : ℤ) t)| ≤ _
      have htri := abs_add_le (d₀ * det2 (E_n k) (u_at k - C.Γ (k : ℤ) t) - d₀ * det2 (E_n (k + 1)) δ_next)
        (d₀ * det2 (E_n (k + 1)) δ_next)
      rw [sub_add_cancel] at htri
      have hgeom : (K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * ((k + 1 : ℕ) : ℝ)) +
          K_tot * Real.exp (-(χ - 11 * η) * (k : ℝ)) =
          (K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * (k : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]; field_simp [h1q_pos.ne']; ring
      have hcomb : |d₀ * det2 (E_n k) (u_at k - C.Γ (k : ℤ) t)| ≤
          M_n * (1 / 2 + ((K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * ((k + 1 : ℕ) : ℝ)) +
            K_tot * Real.exp (-(χ - 11 * η) * (k : ℝ)))) := by linarith only [htri, hβ_step, hβ_next']
      rwa [hgeom] at hcomb
    · change |d₀ * det2 (u_at k - C.Γ (k : ℤ) t) (Y_n k)| ≤ _
      have htri := abs_add_le (d₀ * det2 (u_at k - C.Γ (k : ℤ) t) (Y_n k) - d₀ * det2 δ_next (Y_n (k + 1)))
        (d₀ * det2 δ_next (Y_n (k + 1)))
      rw [sub_add_cancel] at htri
      have hstep_small : K_tot * Real.exp (-(χ - 7 * η) * (k : ℝ)) ≤ 1 - Real.exp (-(2 * χ - 4 * η)) := by
        have hmono : Real.exp (-(χ - 7 * η) * (k : ℝ)) ≤ Real.exp (-(χ - 11 * η) * (k₀ : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hχ, hη_pos, hη_χ, Nat.cast_le (α := ℝ).mpr hk_ge, Nat.cast_nonneg (α := ℝ) k])
        have h1 : K_tot ≤ K_tot / (1 - Real.exp (-(χ - 11 * η))) := le_div_self hKtot_pos.le h1q_pos (by linarith [Real.exp_pos (-(χ - 11 * η))])
        exact (mul_le_mul h1 hmono (Real.exp_pos _).le (div_nonneg hKtot_pos.le h1q_pos.le)).trans hk₀_q2.le
      have hdec_step : Real.exp (-(2 * χ - 4 * η) * ((k + 1 : ℕ) : ℝ)) =
          Real.exp (-(2 * χ - 4 * η)) * Real.exp (-(2 * χ - 4 * η) * (k : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_comm]
      have h3_split : Real.exp (-(3 * χ - 11 * η) * (k : ℝ)) =
          Real.exp (-(χ - 7 * η) * (k : ℝ)) * Real.exp (-(2 * χ - 4 * η) * (k : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h3_split] at hα_step; rw [hdec_step] at hα_next'
      have hadd_le : K_tot * Real.exp (-(χ - 7 * η) * (k : ℝ)) + Real.exp (-(2 * χ - 4 * η)) ≤ 1 := by linarith only [hstep_small]
      have hmul_le := mul_le_mul_of_nonneg_right hadd_le (show 0 ≤ M_n * Real.exp (-(2 * χ - 4 * η) * (k : ℝ)) by positivity)
      linarith only [htri, hα_step, hα_next', hmul_le]

/-- Backward pullback recovery: `canonPointApprox A d z.1.val z₀ Y t n → C.Γ 0 t` as `n → ∞`. -/
theorem tendsto_canonPointApprox {A d₀ χ : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z₀ E Y : ℝ × ℝ}
    (hz₀ : radianLiftProj z₀ = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z₀ E Y d₀) (t : ℝ) :
    Tendsto (canonPointApprox A d z.1.val z₀ Y t) atTop (𝓝 (C.Γ 0 t)) := by
  obtain ⟨η, C_EY, C_w, C_a, C_b, hη_pos, hη_χ, hCEY_ge1, hCw_nn, hCa_nn, hCb_nn, hfwd⟩ :=
    canonCurve_forward_sharp_bounds hz₀ hreg hbr C t
  let i₀ : ℤ := z.1.val
  let z_n (n : ℕ) : ℝ × ℝ := scheduleLiftIter A d i₀ n z₀
  let DF (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := scheduleLiftDerivIter A d i₀ n z₀
  let E_n (n : ℕ) : ℝ × ℝ := matApp (DF n) E
  let Y_n (n : ℕ) : ℝ × ℝ := matApp (DF n) Y
  have hχ : 0 < χ := hreg.1
  have hbr_n : ∀ n, d₀ * det2 (E_n n) (Y_n n) = 1 := fun n => by
    have h : det2 (E_n n) (Y_n n) = (DF n).det * det2 E Y := by simp [E_n, Y_n, det2, matApp, Matrix.det_fin_two]; ring
    rw [h, det_scheduleLiftDerivIter_one, one_mul]; exact hbr
  have hdecomp : ∀ (n : ℕ) (v : ℝ × ℝ), v = (d₀ * det2 v (Y_n n)) • E_n n + (d₀ * det2 (E_n n) v) • Y_n n :=
    fun n v => decomp_det2_of_br (hbr_n n) v
  let K_A : ℝ := |A| * max 1 (|d.entry 0| + |d.entry 1|)
  let K_tot : ℝ := |d₀| * K_A * C_EY * (C_w + 1) * (2 * C_EY * Real.exp (χ + η)) ^ 2 + 1
  have hq_lt1 : Real.exp (-(χ - 11 * η)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htail_0 : Tendsto (fun k₀ : ℕ => (K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * (k₀ : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq_lt1).congr fun k₀ => by rw [← Real.exp_natCast_mul]; congr 1; ring).const_mul _
  have hM_0 : Tendsto (fun n : ℕ => (2 * (max C_a C_b + 1) * (2 * C_EY * Real.exp (χ + η))) * Real.exp (-(χ - 3 * η) * (n : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (show -(χ - 3 * η) < 0 by linarith))).congr fun n => by rw [← Real.exp_natCast_mul]; congr 1; ring).const_mul _
  have h1q2_pos : 0 < 1 - Real.exp (-(2 * χ - 4 * η)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨k₀, hk₀_tail, hk₀_small⟩ := ((htail_0.eventually (Iio_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 2) h1q2_pos))).and
    (hM_0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  have hk₀_half : (K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * (k₀ : ℝ)) < 1 / 2 :=
    lt_of_lt_of_le hk₀_tail (min_le_left _ _)
  have hk₀_q2 : (K_tot / (1 - Real.exp (-(χ - 11 * η)))) * Real.exp (-(χ - 11 * η) * (k₀ : ℝ)) < 1 - Real.exp (-(2 * χ - 4 * η)) :=
    lt_of_lt_of_le hk₀_tail (min_le_right _ _)
  have hu_k0_lim : Tendsto (fun n : ℕ => scheduleLiftInvIter A d (i₀ + (k₀ : ℤ)) (n - k₀) (z_n n + t • Y_n n))
      atTop (𝓝 (C.Γ (k₀ : ℤ) t)) := by
    let C_k0 : ℝ := (norm2 (E_n k₀) + norm2 (Y_n k₀)) * (2 * (max C_a C_b + 1))
    have hbd_ev : ∀ᶠ n : ℕ in atTop,
        norm2 (scheduleLiftInvIter A d (i₀ + (k₀ : ℤ)) (n - k₀) (z_n n + t • Y_n n) - C.Γ (k₀ : ℤ) t) ≤
          C_k0 * Real.exp (-(χ - 3 * η) * (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop k₀] with n hn
      obtain ⟨hβ, hα⟩ := canonPointApprox_downward_bounds hχ hbr C t hη_pos hη_χ hCEY_ge1 hCw_nn hCa_nn hCb_nn rfl rfl hfwd hk₀_half hk₀_q2 hk₀_small hn (n - k₀) le_rfl
      rw [Nat.sub_sub_self hn] at hβ hα
      have hβ1 : |d₀ * det2 (E_n k₀) (scheduleLiftInvIter A d (i₀ + (k₀ : ℤ)) (n - k₀) (z_n n + t • Y_n n) - C.Γ (k₀ : ℤ) t)| ≤
          2 * (max C_a C_b + 1) * Real.exp (-(χ - 3 * η) * (n : ℝ)) :=
        hβ.trans (by nlinarith [hk₀_half, show 0 ≤ 2 * (max C_a C_b + 1) * Real.exp (-(χ - 3 * η) * (n : ℝ)) by positivity])
      have hα1 : |d₀ * det2 (scheduleLiftInvIter A d (i₀ + (k₀ : ℤ)) (n - k₀) (z_n n + t • Y_n n) - C.Γ (k₀ : ℤ) t) (Y_n k₀)| ≤
          2 * (max C_a C_b + 1) * Real.exp (-(χ - 3 * η) * (n : ℝ)) :=
        hα.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k₀])))
      rw [hdecomp k₀ (scheduleLiftInvIter A d (i₀ + (k₀ : ℤ)) (n - k₀) (z_n n + t • Y_n n) - C.Γ (k₀ : ℤ) t)]
      refine (norm2_add_le_cm _ _).trans ?_
      rw [norm2_smul_cm, norm2_smul_cm]
      have hE_nn : 0 ≤ norm2 (E_n k₀) := Real.sqrt_nonneg _
      have hY_nn : 0 ≤ norm2 (Y_n k₀) := Real.sqrt_nonneg _
      have ht1 := mul_le_mul_of_nonneg_right hα1 hE_nn
      have ht2 := mul_le_mul_of_nonneg_right hβ1 hY_nn
      dsimp only [C_k0]; linarith
    have h0 : Tendsto (fun n : ℕ => C_k0 * Real.exp (-(χ - 3 * η) * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (Real.exp (-(χ - 3 * η))) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      simpa [mul_zero] using (h1.congr fun n => by rw [← Real.exp_natCast_mul]; congr 1; ring).const_mul C_k0
    have hnorm0 : Tendsto (fun n => norm2 (scheduleLiftInvIter A d (i₀ + (k₀ : ℤ)) (n - k₀) (z_n n + t • Y_n n) - C.Γ (k₀ : ℤ) t))
        atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hbd_ev h0
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hnorm0.eventually (Iio_mem_nhds hε)] with n hn
    let v := scheduleLiftInvIter A d (i₀ + (k₀ : ℤ)) (n - k₀) (z_n n + t • Y_n n) - C.Γ (k₀ : ℤ) t
    have hdist : dist (scheduleLiftInvIter A d (i₀ + (k₀ : ℤ)) (n - k₀) (z_n n + t • Y_n n)) (C.Γ (k₀ : ℤ) t) ≤ norm2 v := by
      change max |v.1| |v.2| ≤ Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
      exact max_le ((Real.sqrt_sq_eq_abs v.1).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg v.2))))
        ((Real.sqrt_sq_eq_abs v.2).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg v.1))))
    exact hdist.trans_lt hn
  have hcomp := ((continuous_scheduleLiftInvIter A d i₀ k₀).tendsto _).comp hu_k0_lim
  rw [scheduleLiftInvIter_canon C t k₀] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop k₀] with n hn
  dsimp only [Function.comp_apply, canonPointApprox]
  rw [← scheduleLiftInvIter_add A d i₀ k₀ (n - k₀), Nat.add_sub_of_le hn]

/-! ## 2. Jointly Measurable `canonRecenter` Operator -/

/-- Measurable canonical curve point `C.Γ 0 t` recovered from `(A, d, i₀, z₀, Y, t)`. -/
def canonLiftPoint (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ Y : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  cauchyLim2 (fun n (_ : Unit) => canonPointApprox A d i₀ z₀ Y t n) ()

/-- Measurable canonical curve derivative `deriv (C.Γ 0) t` via forward difference quotients. -/
def canonLiftDeriv (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ Y : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  cauchyLim2 (fun m (_ : Unit) =>
    ((m + 1 : ℕ) : ℝ) • (canonLiftPoint A d i₀ z₀ Y (t + (((m + 1 : ℕ) : ℝ)⁻¹)) - canonLiftPoint A d i₀ z₀ Y t)) ()

/-- Deterministic canonical recentering `X ↦ S_t X` at date `0` along `C`. -/
def canonRecenter {γ : ℝ} (t : ℝ) (X : LabeledCrossing γ) : LabeledCrossing γ :=
  let z₀ : ℝ × ℝ := radianTorusLift X.point.2
  let pt : ℝ × ℝ := canonLiftPoint X.label.scale X.label.schedule X.point.1.val z₀ X.Y t
  let z_t : Fin X.label.schedule.period × RadianTorus := (X.point.1, radianLiftProj pt)
  let Y_t : ℝ × ℝ := canonLiftDeriv X.label.scale X.label.schedule X.point.1.val z₀ X.Y t
  let E_t : ℝ × ℝ := unstableFromStable X.label.scale X.label.schedule X.label.multiplier z_t Y_t
  { label := X.label
    point := if X.label.multiplier * det2 E_t Y_t = 1 then z_t else X.point
    E := if X.label.multiplier * det2 E_t Y_t = 1 then E_t else X.E
    Y := if X.label.multiplier * det2 E_t Y_t = 1 then Y_t else X.Y
    bracket_one := by split_ifs with hbr; exact hbr; exact X.bracket_one }

private lemma measurable_matMul2 {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Fin 2) (Fin 2) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x => A x * B x) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have heq : (fun x => (A x * B x) i j) = fun x => A x i 0 * B x 0 j + A x i 1 * B x 1 j := funext fun x => by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  exact (((measurable_pi_apply 0 |>.comp (measurable_pi_apply i |>.comp hA)).mul
    (measurable_pi_apply j |>.comp (measurable_pi_apply 0 |>.comp hB))).add
    ((measurable_pi_apply 1 |>.comp (measurable_pi_apply i |>.comp hA)).mul
    (measurable_pi_apply j |>.comp (measurable_pi_apply 1 |>.comp hB))))

/-- Joint measurability of `(ω, t) ↦ (canonRecenter t (X ω)).encode` on `Ω × ℝ`. -/
theorem measurable_canonRecenter_uncurry {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X : Ω → LabeledCrossing γ} (hX : MeasurableCrossingRV X) :
    Measurable (fun p : Ω × ℝ => (canonRecenter p.2 (X p.1)).encode) := by
  have hcode : Measurable (fun p : Ω × ℝ => (X p.1).encode) := hX.comp measurable_fst
  have hb_m : Measurable (fun p : Ω × ℝ => (X p.1).label.schedule.isAlternating) := measurable_fst.comp hcode
  have hA_m : Measurable (fun p : Ω × ℝ => (X p.1).label.scale) := measurable_fst.comp (measurable_snd.comp hcode)
  have hd0_m : Measurable (fun p : Ω × ℝ => (X p.1).label.multiplier) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hcode))
  have hi0_m : Measurable (fun p : Ω × ℝ => (X p.1).point.1.val) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hcode)))
  have hpt2_m : Measurable (fun p : Ω × ℝ => (X p.1).point.2) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hcode))))
  have hY_m : Measurable (fun p : Ω × ℝ => (X p.1).Y) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hcode)))))
  have hz0_m : Measurable (fun p : Ω × ℝ => radianTorusLift (X p.1).point.2) := measurable_radianTorusLift.comp hpt2_m
  have hcoe_m : Measurable (fun x : ℝ => (x : RadianCircle)) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).measurable
  have happrox_fixed : ∀ (d : SineSchedule) (n : ℕ),
      Measurable (fun q : (ℝ × ℕ × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
        canonPointApprox q.1.1 d (q.1.2.1 : ℤ) q.1.2.2.1 q.1.2.2.2 q.2 n) := fun d n => by
    have hlift_m : ∀ (k : ℕ), Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => scheduleLiftIter q.1 d (q.2.1 : ℤ) k q.2.2) := fun k => by
      induction k with
      | zero => exact measurable_snd.comp measurable_snd
      | succ r ih =>
        have hq1 : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => q.1) := measurable_fst
        have hent : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => d.entry ((q.2.1 : ℤ) + (r : ℤ)).natAbs) :=
          (measurable_of_countable (fun j : ℕ => d.entry ((j : ℤ) + (r : ℤ)).natAbs)).comp (measurable_fst.comp measurable_snd)
        have hf1 := ((ih.fst.const_mul 2).add ((hq1.mul hent).mul (Real.continuous_sin.measurable.comp ih.fst))).sub ih.snd
        exact hf1.prodMk ih.fst
    have hderiv_m : ∀ (k : ℕ), Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => scheduleLiftDerivIter q.1 d (q.2.1 : ℤ) k q.2.2) := fun k => by
      induction k with
      | zero => exact measurable_const
      | succ r ih =>
        have hq1 : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => q.1) := measurable_fst
        have hent : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => d.entry ((q.2.1 : ℤ) + (r : ℤ)).natAbs) :=
          (measurable_of_countable (fun j : ℕ => d.entry ((j : ℤ) + (r : ℤ)).natAbs)).comp (measurable_fst.comp measurable_snd)
        have hstep : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) =>
            scheduleLiftDeriv q.1 d ((q.2.1 : ℤ) + (r : ℤ)) (scheduleLiftIter q.1 d (q.2.1 : ℤ) r q.2.2)) := by
          refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
          fin_cases a <;> fin_cases b <;> dsimp [scheduleLiftDeriv]
          · exact measurable_const.add ((hq1.mul hent).mul (Real.continuous_cos.measurable.comp (hlift_m r).fst))
          · exact measurable_const
          · exact measurable_const
          · exact measurable_const
        exact measurable_matMul2 hstep ih
    have hinv_m : ∀ (k : ℕ), Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => scheduleLiftInvIter q.1 d (q.2.1 : ℤ) k q.2.2) := fun k => by
      induction k with
      | zero => exact measurable_snd.comp measurable_snd
      | succ r ih =>
        have hq1 : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => q.1) := measurable_fst
        have hi : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => q.2.1) := measurable_fst.comp measurable_snd
        have hw : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => q.2.2) := measurable_snd.comp measurable_snd
        have hent : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => d.entry ((q.2.1 : ℤ) + (r : ℤ)).natAbs) :=
          (measurable_of_countable (fun j : ℕ => d.entry ((j : ℤ) + (r : ℤ)).natAbs)).comp hi
        have hstep : Measurable (fun q : ℝ × ℕ × (ℝ × ℝ) => scheduleLiftInv q.1 d ((q.2.1 : ℤ) + (r : ℤ)) q.2.2) :=
          hw.snd.prodMk (((hw.snd.const_mul 2).add ((hq1.mul hent).mul (Real.continuous_sin.measurable.comp hw.snd))).sub hw.fst)
        exact ih.comp (hq1.prodMk (hi.prodMk hstep))
    let base_q : (ℝ × ℕ × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ × ℕ × (ℝ × ℝ) := fun q => (q.1.1, q.1.2.1, q.1.2.2.1)
    have hbase_m : Measurable base_q := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have hD_m := (hderiv_m n).comp hbase_m
    have hY_q : Measurable (fun q : (ℝ × ℕ × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ => q.1.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have hDY_m : Measurable (fun q : (ℝ × ℕ × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ => matApp (scheduleLiftDerivIter q.1.1 d (q.1.2.1 : ℤ) n q.1.2.2.1) q.1.2.2.2) :=
      (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 0 |>.comp hD_m)).mul hY_q.fst).add
        ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 0 |>.comp hD_m)).mul hY_q.snd)).prodMk
      (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 1 |>.comp hD_m)).mul hY_q.fst).add
        ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 1 |>.comp hD_m)).mul hY_q.snd))
    have harg : Measurable (fun q : (ℝ × ℕ × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
        (q.1.1, q.1.2.1, scheduleLiftIter q.1.1 d (q.1.2.1 : ℤ) n q.1.2.2.1 + q.2 • matApp (scheduleLiftDerivIter q.1.1 d (q.1.2.1 : ℤ) n q.1.2.2.1) q.1.2.2.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          (((hlift_m n).comp hbase_m).add (measurable_snd.smul hDY_m)))
    exact (hinv_m n).comp harg
  have hpt_m : Measurable (fun p : Ω × ℝ => canonLiftPoint (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2) := by
    have hq_m : Measurable (fun p : Ω × ℝ => (((X p.1).label.scale, (X p.1).point.1.val, radianTorusLift (X p.1).point.2, (X p.1).Y), p.2)) :=
      (hA_m.prodMk (hi0_m.prodMk (hz0_m.prodMk hY_m))).prodMk measurable_snd
    have h_m : ∀ n, Measurable (fun p : Ω × ℝ => canonPointApprox (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2 n) := fun n => by
      have heq : (fun p : Ω × ℝ => canonPointApprox (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2 n) =
          fun p => if (X p.1).label.schedule.isAlternating then
            canonPointApprox (X p.1).label.scale (.alternating γ) (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2 n
          else
            canonPointApprox (X p.1).label.scale .constant (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2 n := funext fun p => by
        cases hXeq : X p.1 with | mk lbl pt E Y hbr =>
        cases lbl with | mk sch hvs sc hsp mult hmn =>
        rcases hvs with rfl | rfl <;> simp [SineSchedule.isAlternating]
      rw [heq]
      exact Measurable.ite (hb_m (measurableSet_singleton true)) ((happrox_fixed (.alternating γ) n).comp hq_m) ((happrox_fixed .constant n).comp hq_m)
    exact measurable_cauchyLim2 h_m
  have hY_t_m : Measurable (fun p : Ω × ℝ => canonLiftDeriv (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2) := by
    refine measurable_cauchyLim2 fun m => ?_
    have hsh : Measurable (fun p : Ω × ℝ => (p.1, p.2 + (((m + 1 : ℕ) : ℝ)⁻¹))) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    exact (measurable_const (a := ((m + 1 : ℕ) : ℝ))).smul ((hpt_m.comp hsh).sub hpt_m)
  have hpt_rad_m : Measurable (fun p : Ω × ℝ => radianLiftProj (canonLiftPoint (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2)) :=
    (hcoe_m.comp hpt_m.fst).prodMk (hcoe_m.comp hpt_m.snd)
  have hE_t_m : Measurable (fun p : Ω × ℝ => unstableFromStable (X p.1).label.scale (X p.1).label.schedule (X p.1).label.multiplier
      ((X p.1).point.1, radianLiftProj (canonLiftPoint (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2))
      (canonLiftDeriv (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2)) := by
    have hfixed : ∀ (d : SineSchedule) (n : ℕ),
        Measurable (fun q : ℝ × ℝ × Fin d.period × RadianTorus × (ℝ × ℝ) =>
          unstableApprox q.1 d q.2.1 (q.2.2.1, q.2.2.2.1) q.2.2.2.2 n) := fun d n => by
      have hinv1 : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => scheduleInvMap q.1 d q.2) := by
        have hrev : Measurable (scheduleRev d) := by
          unfold scheduleRev
          exact ((measurable_of_finite (fun j : Fin d.period => (⟨(j.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
        have hmap : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => scheduleMap q.1 d q.2) := by
          unfold scheduleMap
          have hidx : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) =>
              (⟨(q.2.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
            (measurable_of_finite (fun j : Fin d.period => (⟨(j.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp
              (measurable_fst.comp measurable_snd)
          have hq : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => q.2.2.1) :=
            measurable_fst.comp (measurable_snd.comp measurable_snd)
          have hp : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => q.2.2.2) :=
            measurable_snd.comp (measurable_snd.comp measurable_snd)
          have hent : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => d.entry q.2.1.val) :=
            (measurable_of_finite (fun j : Fin d.period => d.entry j.val)).comp (measurable_fst.comp measurable_snd)
          have hsin : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => sineRad q.2.2.1) :=
            continuous_sineRad.measurable.comp hq
          exact hidx.prodMk ((((hq.add hq).sub hp).add (hcoe_m.comp ((measurable_fst.mul hent).mul hsin))).prodMk hq)
        exact hrev.comp (hmap.comp (measurable_fst.prodMk (hrev.comp measurable_snd)))
      have hinv_it : ∀ k : ℕ, Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => (scheduleInvMap q.1 d)^[k] q.2) := fun k => by
        induction k with
        | zero => exact measurable_snd
        | succ r ih =>
          have h := hinv1.comp (measurable_fst.prodMk ih)
          convert h using 1; exact funext fun q => Function.iterate_succ_apply' (scheduleInvMap q.1 d) r q.2
      have hcoc : ∀ k : ℕ, Measurable (fun q : ℝ × (Fin d.period × RadianTorus) =>
          cocycleProdGen (scheduleInvMap q.1 d) (scheduleInvDerivMat q.1 d) q.2 k) := fun k => by
        induction k with
        | zero => exact measurable_const
        | succ r ih =>
          have hdmat : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => scheduleInvDerivMat q.1 d ((scheduleInvMap q.1 d)^[r] q.2)) := by
            have hpt_r := hinv_it r
            have hpt_prev := hinv1.comp (measurable_fst.prodMk hpt_r)
            have hD : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => scheduleDerivMat q.1 d (scheduleInvMap q.1 d ((scheduleInvMap q.1 d)^[r] q.2))) := by
              refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
              fin_cases a <;> fin_cases b <;> dsimp [scheduleDerivMat]
              · have hent : Measurable (fun q : ℝ × (Fin d.period × RadianTorus) => d.entry (scheduleInvMap q.1 d ((scheduleInvMap q.1 d)^[r] q.2)).1.val) :=
                  (measurable_of_finite (fun j : Fin d.period => d.entry j.val)).comp (measurable_fst.comp hpt_prev)
                exact measurable_const.add ((measurable_fst.mul hent).mul (continuous_cosRad.measurable.comp (measurable_fst.comp (measurable_snd.comp hpt_prev))))
              · exact measurable_const
              · exact measurable_const
              · exact measurable_const
            have hinv_mat : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det = 1 → M⁻¹ = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := fun M hM => by
              apply Matrix.inv_eq_right_inv; ext a b; fin_cases a <;> fin_cases b <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two] <;> rw [Matrix.det_fin_two] at hM <;> linarith
            refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
            have heq : (fun q : ℝ × (Fin d.period × RadianTorus) => scheduleInvDerivMat q.1 d ((scheduleInvMap q.1 d)^[r] q.2) a b) =
                fun q => (!![scheduleDerivMat q.1 d (scheduleInvMap q.1 d ((scheduleInvMap q.1 d)^[r] q.2)) 1 1,
                            -scheduleDerivMat q.1 d (scheduleInvMap q.1 d ((scheduleInvMap q.1 d)^[r] q.2)) 0 1;
                            -scheduleDerivMat q.1 d (scheduleInvMap q.1 d ((scheduleInvMap q.1 d)^[r] q.2)) 1 0,
                             scheduleDerivMat q.1 d (scheduleInvMap q.1 d ((scheduleInvMap q.1 d)^[r] q.2)) 0 0]) a b := funext fun q =>
              congrFun (congrFun (hinv_mat _ (scheduleDerivMat_det _ _ _)) a) b
            rw [heq]; fin_cases a <;> fin_cases b <;> dsimp only [Matrix.of_apply]
            · exact measurable_pi_apply 1 |>.comp (measurable_pi_apply 1 |>.comp hD)
            · exact (measurable_pi_apply 1 |>.comp (measurable_pi_apply 0 |>.comp hD)).neg
            · exact (measurable_pi_apply 0 |>.comp (measurable_pi_apply 1 |>.comp hD)).neg
            · exact measurable_pi_apply 0 |>.comp (measurable_pi_apply 0 |>.comp hD)
          exact measurable_matMul2 hdmat ih
      have hM_q : Measurable (fun q : ℝ × ℝ × Fin d.period × RadianTorus × (ℝ × ℝ) =>
          cocycleProdGen (scheduleInvMap q.1 d) (scheduleInvDerivMat q.1 d) (q.2.2.1, q.2.2.2.1) n) :=
        (hcoc n).comp (measurable_fst.prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
      have hd0_q : Measurable (fun q : ℝ × ℝ × Fin d.period × RadianTorus × (ℝ × ℝ) => q.2.1) := measurable_fst.comp measurable_snd
      have hY_q : Measurable (fun q : ℝ × ℝ × Fin d.period × RadianTorus × (ℝ × ℝ) => q.2.2.2.2) :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hu_q : Measurable (fun q : ℝ × ℝ × Fin d.period × RadianTorus × (ℝ × ℝ) => (q.2.1 * normSq2 q.2.2.2.2)⁻¹ • (q.2.2.2.2.2, -q.2.2.2.2.1)) :=
        (hd0_q.mul ((hY_q.fst.pow_const 2).add (hY_q.snd.pow_const 2))).inv.smul (hY_q.snd.prodMk hY_q.fst.neg)
      have hmat_app : ∀ {f : (ℝ × ℝ × Fin d.period × RadianTorus × (ℝ × ℝ)) → ℝ × ℝ}, Measurable f →
          Measurable (fun q : ℝ × ℝ × Fin d.period × RadianTorus × (ℝ × ℝ) =>
            matApp (cocycleProdGen (scheduleInvMap q.1 d) (scheduleInvDerivMat q.1 d) (q.2.2.1, q.2.2.2.1) n) (f q)) :=
        fun hf => (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 0 |>.comp hM_q)).mul hf.fst).add
          ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 0 |>.comp hM_q)).mul hf.snd)).prodMk
          (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 1 |>.comp hM_q)).mul hf.fst).add
            ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 1 |>.comp hM_q)).mul hf.snd))
      have hMu := hmat_app hu_q; have hMY := hmat_app hY_q
      exact hu_q.sub ((((hMu.fst.mul hMY.fst).add (hMu.snd.mul hMY.snd)).div
        ((hMY.fst.pow_const 2).add (hMY.snd.pow_const 2))).smul hY_q)
    refine measurable_cauchyLim2 fun n => ?_
    have heq : (fun p : Ω × ℝ => unstableApprox (X p.1).label.scale (X p.1).label.schedule (X p.1).label.multiplier
        ((X p.1).point.1, radianLiftProj (canonLiftPoint (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2))
        (canonLiftDeriv (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2) n) =
        fun p => if (X p.1).label.schedule.isAlternating then
          unstableApprox (X p.1).label.scale (.alternating γ) (X p.1).label.multiplier
            (⟨(X p.1).point.1.val % 2, Nat.mod_lt _ (by decide)⟩, radianLiftProj (canonLiftPoint (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2))
            (canonLiftDeriv (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2) n
        else
          unstableApprox (X p.1).label.scale .constant (X p.1).label.multiplier
            (⟨0, by decide⟩, radianLiftProj (canonLiftPoint (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2))
            (canonLiftDeriv (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2) n := funext fun p => by
      cases hXeq : X p.1 with | mk lbl pt E Y hbr =>
      cases lbl with | mk sch hvs sc hsp mult hmn =>
      rcases hvs with rfl | rfl
      · simp only [SineSchedule.isAlternating, Bool.false_eq_true, ↓reduceIte]
        have hlt : pt.1.val < 1 := pt.1.isLt
        have h0 : pt.1 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
        rw [h0]
      · simp only [SineSchedule.isAlternating, ↓reduceIte]
        have hmod : pt.1 = ⟨pt.1.val % 2, Nat.mod_lt _ (by decide)⟩ :=
          Fin.ext (by have := pt.1.isLt; simp only [SineSchedule.period] at this; exact (Nat.mod_eq_of_lt this).symm)
        rw [← hmod]
    rw [heq]
    have hidx2 : Measurable (fun p : Ω × ℝ => (⟨(X p.1).point.1.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin (SineSchedule.alternating γ).period)) :=
      (measurable_of_countable (fun j : ℕ => (⟨j % 2, Nat.mod_lt _ (by decide)⟩ : Fin (SineSchedule.alternating γ).period))).comp hi0_m
    exact Measurable.ite (hb_m (measurableSet_singleton true))
      ((hfixed (.alternating γ) n).comp (hA_m.prodMk (hd0_m.prodMk (hidx2.prodMk (hpt_rad_m.prodMk hY_t_m)))))
      ((hfixed .constant n).comp (hA_m.prodMk (hd0_m.prodMk (measurable_const.prodMk (hpt_rad_m.prodMk hY_t_m)))))
  let pt_rad (p : Ω × ℝ) : RadianTorus :=
    radianLiftProj (canonLiftPoint (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2)
  let Y_t (p : Ω × ℝ) : ℝ × ℝ :=
    canonLiftDeriv (X p.1).label.scale (X p.1).label.schedule (X p.1).point.1.val (radianTorusLift (X p.1).point.2) (X p.1).Y p.2
  let E_t (p : Ω × ℝ) : ℝ × ℝ :=
    unstableFromStable (X p.1).label.scale (X p.1).label.schedule (X p.1).label.multiplier ((X p.1).point.1, pt_rad p) (Y_t p)
  have hbr_set : MeasurableSet { p : Ω × ℝ | (X p.1).label.multiplier * det2 (E_t p) (Y_t p) = 1 } :=
    (hd0_m.mul ((hE_t_m.fst.mul hY_t_m.snd).sub (hE_t_m.snd.mul hY_t_m.fst))) (measurableSet_singleton 1)
  have hrec_eq : (fun p : Ω × ℝ => (canonRecenter p.2 (X p.1)).encode) =
      fun p => if (X p.1).label.multiplier * det2 (E_t p) (Y_t p) = 1 then
        ((X p.1).label.schedule.isAlternating, (X p.1).label.scale, (X p.1).label.multiplier,
          (X p.1).point.1.val, pt_rad p, E_t p, Y_t p)
      else (X p.1).encode := funext fun p => by unfold canonRecenter LabeledCrossing.encode; dsimp only [pt_rad, Y_t, E_t]; split_ifs <;> rfl
  rw [hrec_eq]
  exact Measurable.ite hbr_set
    (hb_m.prodMk (hA_m.prodMk (hd0_m.prodMk (hi0_m.prodMk (hpt_rad_m.prodMk (hE_t_m.prodMk hY_t_m)))))) hcode

private lemma coe_add_int_mul_two_pi (x : ℝ) (m : ℤ) :
    ((x + (m : ℝ) * (2 * Real.pi) : ℝ) : RadianCircle) = (x : RadianCircle) := by
  rw [QuotientAddGroup.eq]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-m, by rw [zsmul_eq_mul]; push_cast; ring⟩

private def shiftCanonCurveTwoPi {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ z₀' E Y : ℝ × ℝ} {d₀ : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E Y d₀) (m₁ m₂ : ℤ)
    (hz' : z₀' = (z₀.1 + (m₁ : ℝ) * (2 * Real.pi), z₀.2 + (m₂ : ℝ) * (2 * Real.pi))) :
    CanonicalStableCurve A d i₀ z₀' E Y d₀ := by
  let shift (k : ℤ) : ℤ := m₁ + k * (m₁ - m₂)
  have hshift_rec : ∀ k : ℤ, shift (k + 1) = 2 * shift k - shift (k - 1) := fun k => by dsimp only [shift]; ring
  let Γ' (k : ℤ) (t : ℝ) : ℝ × ℝ := ((C.Γ k t).1 + (shift k : ℝ) * (2 * Real.pi), (C.Γ k t).2 + (shift (k - 1) : ℝ) * (2 * Real.pi))
  have hiter_shift : ∀ (n : ℕ), scheduleLiftIter A d i₀ n z₀' =
      ((scheduleLiftIter A d i₀ n z₀).1 + (shift (n : ℤ) : ℝ) * (2 * Real.pi),
       (scheduleLiftIter A d i₀ n z₀).2 + (shift ((n : ℤ) - 1) : ℝ) * (2 * Real.pi)) := fun n => by
    induction n with
    | zero => rw [hz']; dsimp only [scheduleLiftIter, shift]; ext <;> simp
    | succ r ih =>
      rw [scheduleLiftIter, scheduleLiftIter, ih]; unfold scheduleLift
      have hsin : Real.sin ((scheduleLiftIter A d i₀ r z₀).1 + (shift (r : ℤ) : ℝ) * (2 * Real.pi)) =
          Real.sin (scheduleLiftIter A d i₀ r z₀).1 := Real.sin_add_int_mul_two_pi _ _
      ext
      · dsimp only; rw [hsin, show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl, hshift_rec (r : ℤ)]; push_cast; ring
      · dsimp only; rw [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by push_cast; ring]
  have hderiv_shift : ∀ (n : ℕ), scheduleLiftDerivIter A d i₀ n z₀' = scheduleLiftDerivIter A d i₀ n z₀ := fun n => by
    induction n with
    | zero => rfl
    | succ r ih =>
      rw [scheduleLiftDerivIter, scheduleLiftDerivIter, ih, hiter_shift r]; congr 1
      unfold scheduleLiftDeriv; dsimp only; rw [Real.cos_add_int_mul_two_pi]
  refine ⟨Γ', fun k => ?_, ?_, ?_, fun k t => ?_, fun t => ?_, fun t => ?_⟩
  · intro t _
    have hEq : Γ' k = fun s => C.Γ k s + ((shift k : ℝ) * (2 * Real.pi), (shift (k - 1) : ℝ) * (2 * Real.pi)) := funext fun _ => rfl
    rw [hEq]; exact (C.analytic k t (mem_univ _)).add analyticAt_const
  · dsimp only [Γ', shift]; rw [C.base, hz']; ext <;> simp
  · have hd : HasDerivAt (Γ' 0) (deriv (C.Γ 0) 0) 0 := by
      have h0 : HasDerivAt (C.Γ 0) (deriv (C.Γ 0) 0) 0 := ((C.analytic 0 0 (mem_univ _)).differentiableAt).hasDerivAt
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h0).add_const ((shift 0 : ℝ) * (2 * Real.pi))
      have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h0).add_const ((shift (0 - 1) : ℝ) * (2 * Real.pi))
      exact h1.prodMk h2
    rw [hd.deriv, C.vel0]
  · dsimp only [Γ']; rw [C.transport k t]; unfold scheduleLift
    have hsin : Real.sin ((C.Γ k t).1 + (shift k : ℝ) * (2 * Real.pi)) = Real.sin (C.Γ k t).1 :=
      Real.sin_add_int_mul_two_pi _ _
    ext
    · dsimp only; rw [hsin, hshift_rec k]; push_cast; ring
    · dsimp only; rw [show k + 1 - 1 = k by ring]
  · obtain ⟨c, hc, K, hK⟩ := C.decay t
    refine ⟨c, hc, K, fun n => ?_⟩
    have hdiff : Γ' (n : ℤ) t - scheduleLiftIter A d i₀ n z₀' = C.Γ (n : ℤ) t - scheduleLiftIter A d i₀ n z₀ := by
      rw [hiter_shift n]; ext <;> (dsimp [Γ']; ring)
    rw [hdiff]; exact hK n
  · refine (C.normalization t).congr fun n => ?_
    have hdiff : Γ' (n : ℤ) t - scheduleLiftIter A d i₀ n z₀' = C.Γ (n : ℤ) t - scheduleLiftIter A d i₀ n z₀ := by
      rw [hiter_shift n]; ext <;> (dsimp [Γ']; ring)
    rw [hdiff, hderiv_shift n]

private lemma exists_twoPi_shift {z₀ z₁ : ℝ × ℝ} (h : radianLiftProj z₀ = radianLiftProj z₁) :
    ∃ m₁ m₂ : ℤ, z₀ = (z₁.1 + (m₁ : ℝ) * (2 * Real.pi), z₁.2 + (m₂ : ℝ) * (2 * Real.pi)) := by
  have h1 : (z₀.1 : RadianCircle) = (z₁.1 : RadianCircle) := congrArg Prod.fst h
  have h2 : (z₀.2 : RadianCircle) = (z₁.2 : RadianCircle) := congrArg Prod.snd h
  rw [QuotientAddGroup.eq] at h1 h2
  obtain ⟨m₁, hm₁⟩ := AddSubgroup.mem_zmultiples_iff.mp h1
  obtain ⟨m₂, hm₂⟩ := AddSubgroup.mem_zmultiples_iff.mp h2
  exact ⟨-m₁, -m₂, Prod.ext (by rw [zsmul_eq_mul] at hm₁; push_cast; linarith)
    (by rw [zsmul_eq_mul] at hm₂; push_cast; linarith)⟩

/-- Exact identification of `canonRecenter t X` with any witness of `IsCanonicalRecentering X X' t`. -/
theorem canonRecenter_spec_of_recentering {γ : ℝ} {X X' : LabeledCrossing γ} {t : ℝ}
    (hrec : IsCanonicalRecentering X X' t) :
    IsCanonicalRecentering X (canonRecenter t X) t ∧
    SameCrossingClass (canonRecenter t X) X' ∧
    ∀ (z_lift : ℝ × ℝ) (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z_lift X.E X.Y X.label.multiplier),
      radianLiftProj z_lift = X.point.2 →
      (canonRecenter t X).point = (X.point.1, radianLiftProj (C.Γ 0 t)) ∧
      (canonRecenter t X).Y = deriv (C.Γ 0) t ∧
      ∃ χ_t : ℝ, IsScheduleRegular X.label.scale X.label.schedule (canonRecenter t X).point
        (canonRecenter t X).E (canonRecenter t X).Y χ_t := by
  rcases hrec with ⟨z_lift, E_raw, χ, χ_t, C, hbr, hz_lift, hreg, hreg_t, hsame⟩
  let z₀ : ℝ × ℝ := radianTorusLift X.point.2
  have hz₀_proj : radianLiftProj z₀ = X.point.2 := radianLiftProj_radianTorusLift X.point.2
  obtain ⟨m₁, m₂, hz₀_eq⟩ := exists_twoPi_shift (hz₀_proj.trans hz_lift.symm)
  let C₀ : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z₀ X.E X.Y X.label.multiplier :=
    shiftCanonCurveTwoPi C m₁ m₂ hz₀_eq
  have hC₀_eq : ∀ s : ℝ, C₀.Γ 0 s = ((C.Γ 0 s).1 + (m₁ : ℝ) * (2 * Real.pi), (C.Γ 0 s).2 + (m₂ : ℝ) * (2 * Real.pi)) := fun s => by
    dsimp [C₀, shiftCanonCurveTwoPi]; ext <;> ring
  have hC₀_rad : radianLiftProj (C₀.Γ 0 t) = radianLiftProj (C.Γ 0 t) := by
    rw [hC₀_eq t]; unfold radianLiftProj; exact Prod.ext (coe_add_int_mul_two_pi _ _) (coe_add_int_mul_two_pi _ _)
  have hC₀_deriv : deriv (C₀.Γ 0) t = deriv (C.Γ 0) t :=
    (by rw [show C₀.Γ 0 = fun s => C.Γ 0 s + ((m₁ : ℝ) * (2 * Real.pi), (m₂ : ℝ) * (2 * Real.pi)) from funext hC₀_eq]
        exact (((C.analytic 0 t (mem_univ _)).differentiableAt).hasDerivAt).add_const _ : HasDerivAt (C₀.Γ 0) (deriv (C.Γ 0) t) t).deriv
  have hpt_all : ∀ s : ℝ, canonLiftPoint X.label.scale X.label.schedule X.point.1.val z₀ X.Y s = C₀.Γ 0 s := fun s =>
    cauchyLim2_eq_of_tendsto (tendsto_canonPointApprox hz₀_proj hreg X.bracket_one C₀ s)
  have hY_eq : canonLiftDeriv X.label.scale X.label.schedule X.point.1.val z₀ X.Y t = deriv (C.Γ 0) t := by
    rw [← hC₀_deriv]; refine cauchyLim2_eq_of_tendsto ?_
    have hseq : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
        Eventually.of_forall fun m => Set.mem_Ioi.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m)))⟩
    exact (((((C₀.analytic 0 t (mem_univ _)).differentiableAt).hasDerivAt).tendsto_slope_zero_right).comp hseq).congr fun m => by
      dsimp only [Function.comp_apply]; rw [inv_inv, hpt_all, hpt_all]
  have hE_eq : unstableFromStable X.label.scale X.label.schedule X.label.multiplier
      (X.point.1, radianLiftProj (C₀.Γ 0 t)) (deriv (C.Γ 0) t) = E_raw := by
    rw [hC₀_rad]; exact unstableFromStable_eq_of_regular hreg_t hbr
  have ⟨hpt_val, hY_val, hE_val⟩ :
      (canonRecenter t X).point = (X.point.1, radianLiftProj (C.Γ 0 t)) ∧
      (canonRecenter t X).Y = deriv (C.Γ 0) t ∧ (canonRecenter t X).E = E_raw := by
    unfold canonRecenter; dsimp only; rw [hpt_all t, hY_eq, hE_eq, hC₀_rad]; simp only [hbr, ↓reduceIte, and_self]
  have hrec_val : canonRecenter t X =
      { label := X.label, point := (X.point.1, radianLiftProj (C.Γ 0 t)), E := E_raw, Y := deriv (C.Γ 0) t, bracket_one := hbr } :=
    (show ∀ (pt : Fin X.label.schedule.period × RadianTorus) (Ev Yv : ℝ × ℝ)
        (hb₁ : X.label.multiplier * det2 Ev Yv = 1) (hb₂ : X.label.multiplier * det2 E_raw (deriv (C.Γ 0) t) = 1),
        pt = (X.point.1, radianLiftProj (C.Γ 0 t)) → Ev = E_raw → Yv = deriv (C.Γ 0) t →
        ({ label := X.label, point := pt, E := Ev, Y := Yv, bracket_one := hb₁ } : LabeledCrossing γ) =
        { label := X.label, point := (X.point.1, radianLiftProj (C.Γ 0 t)), E := E_raw, Y := deriv (C.Γ 0) t, bracket_one := hb₂ } from by
      rintro _ _ _ _ _ rfl rfl rfl; rfl) _ _ _ _ hbr hpt_val hE_val hY_val
  refine ⟨⟨z_lift, E_raw, χ, χ_t, C, hbr, hz_lift, hreg, hreg_t, ⟨0, by rw [hrec_val]; rfl⟩⟩, by rw [hrec_val]; exact hsame, ?_⟩
  intro z_lift' C' hz_lift'
  obtain ⟨n₁, n₂, hz₀_eq'⟩ := exists_twoPi_shift (hz₀_proj.trans hz_lift'.symm)
  let C₀' : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z₀ X.E X.Y X.label.multiplier :=
    shiftCanonCurveTwoPi C' n₁ n₂ hz₀_eq'
  have hC₀'_eq : ∀ s : ℝ, C₀'.Γ 0 s = ((C'.Γ 0 s).1 + (n₁ : ℝ) * (2 * Real.pi), (C'.Γ 0 s).2 + (n₂ : ℝ) * (2 * Real.pi)) := fun s => by
    dsimp [C₀', shiftCanonCurveTwoPi]; ext <;> ring
  have hC₀_C₀' : ∀ s : ℝ, C₀.Γ 0 s = C₀'.Γ 0 s := fun s => by
    rw [← hpt_all s]; exact cauchyLim2_eq_of_tendsto (tendsto_canonPointApprox hz₀_proj hreg X.bracket_one C₀' s)
  have hrad' : radianLiftProj (C.Γ 0 t) = radianLiftProj (C'.Γ 0 t) := by
    rw [← hC₀_rad, hC₀_C₀' t, hC₀'_eq t]; unfold radianLiftProj
    exact Prod.ext (coe_add_int_mul_two_pi _ _) (coe_add_int_mul_two_pi _ _)
  have hder' : deriv (C.Γ 0) t = deriv (C'.Γ 0) t := by
    rw [← hC₀_deriv, show C₀.Γ 0 = C₀'.Γ 0 from funext hC₀_C₀']
    exact (by rw [show C₀'.Γ 0 = fun s => C'.Γ 0 s + ((n₁ : ℝ) * (2 * Real.pi), (n₂ : ℝ) * (2 * Real.pi)) from funext hC₀'_eq]
              exact (((C'.analytic 0 t (mem_univ _)).differentiableAt).hasDerivAt).add_const _ : HasDerivAt (C₀'.Γ 0) (deriv (C'.Γ 0) t) t).deriv
  rw [hpt_val, hY_val, hE_val]; exact ⟨by rw [hrad'], hder', χ_t, hreg_t⟩

end

end SmallParameterStandardMap.TwoPeak.R18
