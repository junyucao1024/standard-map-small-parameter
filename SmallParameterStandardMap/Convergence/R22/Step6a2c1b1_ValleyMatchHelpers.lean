module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c1a_ShiftedOrbitAndValleyDir

@[expose] public section

/-!
# R22 Step 6a2c1b1: Valley Match Helpers, Quarter-Deep `u_arm` & Thresholds

Helper lemmas supporting `Step6a2c1b2_ValleyPosDir`:
1. `exists_block_covering_idx`, `height_shift_bounded_steps`, `deep_arm_u_small_quarter`.
2. `valley_Z_in_and_B_z_bounds`, `clm_eq_matAppComplex_of_comp_inv`, `eucOpNorm_mul_sub_mul_le`.
3. `qSide_dist_le_two_K`, `col_peak_perturbation_for_CB`, `row_col_thresholds`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Block Covering, Height Shift & Quarter-Deep `u_arm` Bounds -/

lemma exists_block_covering_idx {N : ℕ} {idx : Fin (N + 1) → ℕ}
    (h0 : idx 0 = 0) (_hmono : StrictMono idx) (s_end : Fin (N + 1)) {m : ℕ} (hm : m < idx s_end) :
    ∃ r' : Fin N, r'.castSucc < s_end ∧ idx r'.castSucc ≤ m ∧ m < idx r'.succ := by
  have hind : ∀ k : ℕ, (hk : k ≤ s_end.val) → m < idx ⟨k, Nat.lt_of_le_of_lt hk s_end.isLt⟩ →
      ∃ r' : Fin N, r'.val < k ∧ idx r'.castSucc ≤ m ∧ m < idx r'.succ := by
    intro k; induction k with
    | zero => intro _ hlt; exfalso; rw [show (⟨0, _⟩ : Fin (N + 1)) = 0 from rfl, h0] at hlt; omega
    | succ d ih =>
      intro hdk hlt
      by_cases hle : idx ⟨d, by omega⟩ ≤ m
      · refine ⟨⟨d, by omega⟩, Nat.lt_succ_self d, hle, hlt⟩
      · obtain ⟨r', hr'lt, hr'1, hr'2⟩ := ih (by omega) (by omega)
        exact ⟨r', Nat.lt_trans hr'lt (Nat.lt_succ_self d), hr'1, hr'2⟩
  obtain ⟨r', hr'lt, hr'1, hr'2⟩ := hind s_end.val le_rfl hm
  exact ⟨r', hr'lt, hr'1, hr'2⟩

lemma height_shift_bounded_steps {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k orb h e)
    {a₁ a₂ : ℤ} {K : ℕ} {B_max : ℝ} (hB1 : 1 ≤ B_max)
    (hdist : |(a₁ - a₂ : ℤ)| ≤ (K : ℤ))
    (hsb : ∀ t : ℤ, min a₁ a₂ ≤ t → t < max a₁ a₂ → (F.sec k).stepBound (orb t) ≤ B_max) :
    |h a₁ - h a₂| ≤ (K : ℝ) * Real.log (4 * B_max) := by
  have hstep : ∀ t : ℤ, min a₁ a₂ ≤ t → t < max a₁ a₂ → |h (t + 1) - h t| ≤ Real.log (4 * B_max) := fun t ht1 ht2 => by
    have hdet := (hcons.2 t).2.2.2.1
    have het := (hcons.2 t).2.2.2.2.1
    have hetn := (hcons.2 (t + 1)).2.2.2.2.1
    have hmap := (hcons.2 t).2.2.2.2.2.1
    have hop : eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ 2 * B_max :=
      (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons t).trans (by linarith [hsb t ht1 ht2])
    have hup : Real.exp (h (t + 1) - h t) ≤ 4 * B_max := by
      have h1 : Real.exp (h (t + 1) - h t) = norm2 (matApp ((F.sec k).returnDeriv (orb t)) (e t)) := by
        rw [hmap, norm2_smul, abs_of_pos (Real.exp_pos _), hetn, mul_one]
      rw [h1]
      exact (norm2_matApp_le_eucOpNorm _ _).trans (by rw [het, mul_one]; linarith only [hop, hB1])
    have hdn : Real.exp (h t - h (t + 1)) ≤ 4 * B_max := by
      have hinv_map : matApp ((F.sec k).returnDeriv (orb t))⁻¹ (e (t + 1)) = Real.exp (h t - h (t + 1)) • e t := by
        have hinv_mul : ((F.sec k).returnDeriv (orb t))⁻¹ * (F.sec k).returnDeriv (orb t) = 1 :=
          Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one)
        have h0 := congrArg (fun v => matApp ((F.sec k).returnDeriv (orb t))⁻¹ v) hmap
        have hlin : ∀ (c : ℝ) (v : ℝ × ℝ), matApp ((F.sec k).returnDeriv (orb t))⁻¹ (c • v) =
            c • matApp ((F.sec k).returnDeriv (orb t))⁻¹ v := fun c v => by ext <;> simp [matApp] <;> ring
        have hcomp : matApp ((F.sec k).returnDeriv (orb t))⁻¹ (matApp ((F.sec k).returnDeriv (orb t)) (e t)) = e t := by
          rw [← matApp_mul, hinv_mul]; ext <;> simp [matApp]
        rw [hcomp, hlin] at h0
        have h1 := congrArg (fun v => Real.exp (h t - h (t + 1)) • v) h0.symm
        rw [smul_smul, ← Real.exp_add, show h t - h (t + 1) + (h (t + 1) - h t) = 0 by ring, Real.exp_zero, one_smul] at h1
        exact h1
      have h1 : Real.exp (h t - h (t + 1)) = norm2 (matApp ((F.sec k).returnDeriv (orb t))⁻¹ (e (t + 1))) := by
        rw [hinv_map, norm2_smul, abs_of_pos (Real.exp_pos _), het, mul_one]
      have hop_inv : eucOpNorm ((F.sec k).returnDeriv (orb t))⁻¹ ≤ 4 * B_max := by
        have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith only [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
        exact (eucOpNorm_det_one_inv_le _ hdet).trans
          ((mul_le_mul hsq2 hop (eucOpNorm_nonneg _) (by norm_num)).trans_eq (by ring))
      rw [h1]
      exact (norm2_matApp_le_eucOpNorm _ _).trans (by rw [hetn, mul_one]; exact hop_inv)
    have hlog_pos : 0 < 4 * B_max := by linarith only [hB1]
    rw [abs_le]
    refine ⟨?_, (Real.exp_le_exp.mp (by rwa [Real.exp_log hlog_pos]))⟩
    have := Real.exp_le_exp.mp (by rwa [Real.exp_log hlog_pos] : Real.exp (h t - h (t + 1)) ≤ Real.exp (Real.log (4 * B_max)))
    linarith only [this]
  have hind : ∀ N : ℕ, min a₁ a₂ + (N : ℤ) ≤ max a₁ a₂ →
      |h (min a₁ a₂ + (N : ℤ)) - h (min a₁ a₂)| ≤ (N : ℝ) * Real.log (4 * B_max) := by
    intro N; induction N with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hstep (min a₁ a₂ + (d : ℤ)) (by omega) (by omega)
      have htri : |h (min a₁ a₂ + ((d + 1 : ℕ) : ℤ)) - h (min a₁ a₂)| ≤
          |h (min a₁ a₂ + (d : ℤ) + 1) - h (min a₁ a₂ + (d : ℤ))| +
          |h (min a₁ a₂ + (d : ℤ)) - h (min a₁ a₂)| := by
        rw [show min a₁ a₂ + ((d + 1 : ℕ) : ℤ) = min a₁ a₂ + (d : ℤ) + 1 by push_cast; ring]
        exact abs_sub_le _ _ _
      push_cast at htri ⊢; linarith only [htri, h1, h2]
  have hN := hind (max a₁ a₂ - min a₁ a₂).toNat (by omega)
  rw [show min a₁ a₂ + ((max a₁ a₂ - min a₁ a₂).toNat : ℤ) = max a₁ a₂ by omega] at hN
  have hlog_nn : 0 ≤ Real.log (4 * B_max) := Real.log_nonneg (by linarith only [hB1])
  have hK_ge : ((max a₁ a₂ - min a₁ a₂).toNat : ℝ) ≤ (K : ℝ) := by
    have : (max a₁ a₂ - min a₁ a₂).toNat ≤ K := by
      have habs := abs_le.mp hdist
      rcases le_total a₁ a₂ with hle | hge
      · rw [max_eq_right hle, min_eq_left hle]; omega
      · rw [max_eq_left hge, min_eq_right hge]; omega
    exact_mod_cast this
  have heq : |h a₁ - h a₂| = |h (max a₁ a₂) - h (min a₁ a₂)| := by
    rcases le_total a₁ a₂ with hle | hge
    · rw [max_eq_right hle, min_eq_left hle, abs_sub_comm]
    · rw [max_eq_left hge, min_eq_right hge]
  rw [heq]
  exact hN.trans (mul_le_mul_of_nonneg_right hK_ge hlog_nn)

/-- Unified quarter-deep bound `norm2C (out.u_arm j z) < (4 * Bz(i)^2)⁻¹` for every step `i`
covered by blocks `r' < s_end` of a `DeepArmMotionOutput` (handles both `out_out` and `out_in`). -/
lemma deep_arm_u_small_quarter {d_plus d_minus h_mult b : ℝ → ℝ} {C lam : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {k x shift m_min K_m R_z C_tr C_adj M_cut C_B : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {J o₁ o₂ : ℤ} {goNeg : Bool} {armLen splitIdx : ℕ}
    {v0 : ℝ × ℝ} {d0 : ℝ}
    (out : DeepArmMotionOutput F k orb (fun t => h t + shift) J goNeg
      armLen splitIdx v0 d0 ((2 - lam) / 1000) C_tr C_adj M_cut)
    (s_end : Fin (out.numBlocks + 1))
    (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (_hCtr : 0 ≤ C_tr) (hCB1 : 1 ≤ C_B)
    (hm_pos : 0 < m_min) (_hKm_pos : 0 < K_m) (hRz1 : 1 ≤ R_z)
    (hm_end : m_min ≤ h (if goNeg then J - (out.idx s_end : ℤ) else J + (out.idx s_end : ℤ)) + shift)
    (hsub_oo : let u_end := if goNeg then J - (out.idx s_end : ℤ) else J + (out.idx s_end : ℤ)
      min o₁ o₂ ≤ min J u_end ∧ max J u_end ≤ max o₁ o₂)
    (hsb_x : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤
      C_B * (2 + min ((t - o₁).natAbs : ℝ) ((t - o₂).natAbs : ℝ)) ^ C_B)
    (hend_x : ∀ t : ℤ, min o₁ o₂ ≤ t → t ≤ max o₁ o₂ →
      (min ((t - o₁).natAbs : ℝ) ((t - o₂).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B - C_B ≤ x + h t)
    (hdom_Km : ∀ r' : Fin out.numBlocks, r'.castSucc < s_end →
      let u_r := if goNeg then J - (out.idx r'.castSucc : ℤ) else J + (out.idx r'.castSucc : ℤ)
      let u_next := if goNeg then J - (out.idx r'.succ : ℤ) else J + (out.idx r'.succ : ℤ)
      ∀ t ∈ Finset.Icc (min u_r u_next) (max u_r u_next),
        x + h t ≤ K_m * (h u_r + shift) + C_B)
    (hBz_ge2 : ∀ t : ℤ, 2 ≤ (F.sec k).stepBound (orb t))
    (hpoly : ∀ m : ℝ, m_min ≤ m →
      R_z ≤ Real.exp (2 * ((2 - lam) / 1000) * m) ∧
      32 * R_z * (C_B * (2 + (C_B * (K_m * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 <
        Real.exp (4 * ((2 - lam) / 1000) * m) ∧
      (max (4 * Real.sqrt 2 * C_tr) C_tr + 1) * (2 + m) ^ (max (4 * Real.sqrt 2 * C_tr) C_tr + 1) *
        Real.exp (-(m / 2)) ≤ 1 ∧
      2 + C_adj * Real.log (2 + m) ≤ m / 2)
    {z : ℂ} (hz : ‖z‖ ≤ R_z) :
    let u_end := if goNeg then J - (out.idx s_end : ℤ) else J + (out.idx s_end : ℤ)
    ∀ i : ℤ, min J u_end ≤ i → i < max J u_end →
      (out.u_arm i z).1.im = 0 ∧ (out.u_arm i z).2.im = 0 →
      (out.u_arm (i + 1) z).1.im = 0 ∧ (out.u_arm (i + 1) z).2.im = 0 →
      norm2C (out.u_arm i z) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      norm2C (out.u_arm (i + 1) z) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      out.u_arm (i + 1) z = centeredSectionLiftStep F k (orb i) (out.u_arm i z) := by
  let κ : ℝ := (2 - lam) / 1000
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith only [hlam2]
  have hκ_lt : 4 * κ ≤ 1 / 4 := by dsimp [κ]; linarith only [hlam1]
  intro u_end i hi1 hi2 _ _
  -- Find the covering block `r' < s_end` containing `[i, i + 1]`
  have hm_lt : (if goNeg then (J - (i + 1)).toNat else (i - J).toNat) < out.idx s_end := by
    dsimp only [u_end] at hi1 hi2
    cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi1 hi2 ⊢ <;> omega
  obtain ⟨r', hr'lt, hr'1, hr'2⟩ := exists_block_covering_idx out.idx_zero out.idx_strictMono s_end hm_lt
  let u_r := if goNeg then J - (out.idx r'.castSucc : ℤ) else J + (out.idx r'.castSucc : ℤ)
  let u_next := if goNeg then J - (out.idx r'.succ : ℤ) else J + (out.idx r'.succ : ℤ)
  have hi_blk : min u_r u_next ≤ i ∧ i < max u_r u_next := by
    have hle1 := out.idx_strictMono.monotone (Fin.castSucc_le_succ r')
    dsimp only [u_end] at hi1 hi2
    dsimp only [u_r, u_next]
    cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi1 hi2 hr'1 hr'2 ⊢ <;> omega
  have hblock := out.block_bounds r'
  set m_r := h u_r + shift
  have hm_ge : m_min ≤ m_r :=
    hm_end.trans (out.boundary_running_min s_end (out.idx r'.castSucc) (out.idx_strictMono.monotone (Fin.le_of_lt hr'lt)))
  have hp_mr := hpoly m_r hm_ge
  have hR₁_pos : 0 < Real.exp (4 * κ * m_r) := Real.exp_pos _
  have hz_cb : z ∈ closedBall (0 : ℂ) (Real.exp (4 * κ * m_r)) := by
    rw [mem_closedBall, dist_zero_right]
    exact hz.trans (hp_mr.1.trans (Real.exp_le_exp.mpr (by dsimp only [κ] at hκ_pos ⊢; nlinarith only [hκ_pos, hm_ge, hm_pos])))
  have hz_ball : z ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_r)) := by
    rw [mem_ball, dist_zero_right]
    exact hz.trans_lt (hp_mr.1.trans_lt (Real.exp_lt_exp.mpr (by dsimp only [κ] at hκ_pos ⊢; nlinarith only [hκ_pos, hm_ge, hm_pos])))
  have hBz_le : (F.sec k).stepBound (orb i) ≤ C_B * (2 + (C_B * (K_m * m_r + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B := by
    have hi_in : i ∈ Finset.Icc (min u_r u_next) (max u_r u_next) := Finset.mem_Icc.mpr ⟨hi_blk.1, hi_blk.2.le⟩
    have hxi : x + h i ≤ K_m * m_r + C_B := hdom_Km r' hr'lt i hi_in
    have hend := hend_x i (by omega) (by omega)
    set dm : ℝ := min ((i - o₁).natAbs : ℝ) ((i - o₂).natAbs : ℝ)
    have hdm_nn : 0 ≤ dm := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hrp : dm ^ (4 / 5 : ℝ) ≤ C_B * (K_m * m_r + 2 * C_B) := by
      have h1 : dm ^ (4 / 5 : ℝ) / C_B ≤ K_m * m_r + 2 * C_B := by linarith only [hend, hxi]
      exact ((div_le_iff₀ (by linarith only [hCB1])).mp h1).trans_eq (by ring)
    have hdm_le : dm ≤ (C_B * (K_m * m_r + 2 * C_B)) ^ (5 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hdm_nn _) hrp (by norm_num : (0 : ℝ) ≤ 5 / 4)
      rwa [← Real.rpow_mul hdm_nn, show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one] at h1
    exact (hsb_x i).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith only [hdm_nn]) (by linarith only [hdm_le]) (by linarith only [hCB1]))
      (by linarith only [hCB1]))
  have h4_div_lt : 4 * R_z / Real.exp (4 * κ * m_r) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := by
    have hBz_pos : 0 < (F.sec k).stepBound (orb i) := by linarith [hBz_ge2 i]
    have hBz_sq : ((F.sec k).stepBound (orb i)) ^ 2 ≤
        (C_B * (2 + (C_B * (K_m * m_r + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 :=
      pow_le_pow_left₀ hBz_pos.le hBz_le 2
    rw [div_lt_iff₀ hR₁_pos, mul_comm _ (Real.exp (4 * κ * m_r)), ← div_eq_mul_inv,
      lt_div_iff₀ (by positivity : 0 < 4 * ((F.sec k).stepBound (orb i)) ^ 2)]
    have h16 : 16 * R_z * ((F.sec k).stepBound (orb i)) ^ 2 < Real.exp (4 * κ * m_r) := by
      have hle : 16 * R_z * ((F.sec k).stepBound (orb i)) ^ 2 ≤
          32 * R_z * (C_B * (2 + (C_B * (K_m * m_r + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 := by
        nlinarith only [hBz_sq, hRz1]
      exact hle.trans_lt hp_mr.2.1
    linarith only [h16]
  have hbd_step : ∀ j : ℤ, min u_r u_next ≤ j → j < max u_r u_next →
      norm2C (out.u_arm j z) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := fun j hj1 hj2 => by
    have hj_mem : j ∈ Finset.Icc (min u_r u_next) (max u_r u_next) := Finset.mem_Icc.mpr ⟨hj1, hj2.le⟩
    have hsch := norm2C_le_schwarz_of_ball (R₁ := Real.exp (4 * κ * m_r)) (R₂ := Real.exp (8 * κ * m_r)) (B := 1)
      hR₁_pos (Real.exp_lt_exp.mpr (by nlinarith only [hκ_pos, hm_ge, hm_pos])) zero_le_one
      (hblock.1 j hj_mem).2.1 (hblock.1 j hj_mem).1
      (fun t ht => by
        have hst := (hblock.2 j hj1 hj2 t (closedBall_subset_ball
          (Real.exp_lt_exp.mpr (by dsimp only [κ] at hκ_pos ⊢; nlinarith only [hκ_pos, hm_ge, hm_pos])) ht)).1
        have hBj : 2 ≤ (F.sec k).stepBound (orb j) := hBz_ge2 j
        have hinv1 : ((F.sec k).stepBound (orb j))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hBj])
        have hsq : (norm2C (out.u_arm j t)) ^ 2 < 1 ^ 2 := by
          rw [norm2C_sq]; exact hst.trans_le (pow_le_pow_left₀ (by positivity) hinv1 2)
        exact (le_of_sq_le_sq hsq.le zero_le_one).trans_eq rfl)
      z hz_cb
    have h1 : (4 * 1 / Real.exp (4 * κ * m_r)) * ‖z‖ ≤ 4 * R_z / Real.exp (4 * κ * m_r) := by
      rw [mul_one, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) hR₁_pos.le
    exact (hsch.trans h1).trans_lt h4_div_lt
  have hbd_max : norm2C (out.u_arm (max u_r u_next) z) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := by
    have hbd_at : ∀ (s : Fin (out.numBlocks + 1)),
        (if goNeg then J - (out.idx s : ℤ) else J + (out.idx s : ℤ)) = max u_r u_next →
        m_min ≤ h (max u_r u_next) + shift → m_r / 2 ≤ h (max u_r u_next) + shift →
        norm2C (out.u_arm (max u_r u_next) z) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := fun s hs hm1 hm2 => by
      have hbb := out.boundary_bounds s; rw [hs] at hbb
      have hz_b : z ∈ ball (0 : ℂ) (Real.exp (8 * κ * (h (max u_r u_next) + shift))) := by
        rw [mem_ball, dist_zero_right]
        exact hz.trans_lt ((hpoly _ hm1).1.trans_lt (Real.exp_lt_exp.mpr (by dsimp only [κ] at hκ_pos ⊢; nlinarith only [hκ_pos, hm1, hm_pos])))
      have hpt := (hbb.2.2.2.1 z hz_b).2
      have hdec := (hpoly _ hm1).2.2.1
      have hle_exp : norm2C (out.u_arm (max u_r u_next) z) ≤ Real.exp (-((h (max u_r u_next) + shift) / 2)) * R_z := by
        have hsplit : Real.exp (-(h (max u_r u_next) + shift)) =
            Real.exp (-((h (max u_r u_next) + shift) / 2)) * Real.exp (-((h (max u_r u_next) + shift) / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1 : (max (4 * Real.sqrt 2 * C_tr) C_tr + 1) * (2 + (h (max u_r u_next) + shift)) ^
            (max (4 * Real.sqrt 2 * C_tr) C_tr + 1) * Real.exp (-(h (max u_r u_next) + shift)) ≤
            Real.exp (-((h (max u_r u_next) + shift) / 2)) := by
          rw [hsplit, ← mul_assoc]
          exact (mul_le_mul_of_nonneg_right hdec (Real.exp_pos _).le).trans_eq (one_mul _)
        exact hpt.trans (mul_le_mul h1 hz (norm_nonneg _) (Real.exp_pos _).le)
      have hle_inv : Real.exp (-((h (max u_r u_next) + shift) / 2)) * R_z < 4 * R_z / Real.exp (4 * κ * m_r) := by
        have hex : Real.exp (-((h (max u_r u_next) + shift) / 2)) ≤ 1 / Real.exp (4 * κ * m_r) := by
          rw [one_div, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by nlinarith only [hκ_lt, hm2, hm_ge, hm_pos])
        have h1 : Real.exp (-((h (max u_r u_next) + shift) / 2)) * R_z ≤ R_z / Real.exp (4 * κ * m_r) := by
          simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hex (by linarith only [hRz1])
        have h2 : R_z / Real.exp (4 * κ * m_r) < 4 * R_z / Real.exp (4 * κ * m_r) := by
          rw [div_lt_div_iff_of_pos_right hR₁_pos]; linarith only [hRz1]
        exact h1.trans_lt h2
      exact (hle_exp.trans_lt hle_inv).trans h4_div_lt
    have hle1 := out.idx_strictMono.monotone (Fin.castSucc_le_succ r')
    cases goNeg
    · have hmax : max u_r u_next = J + (out.idx r'.succ : ℤ) := by
        dsimp only [u_r, u_next]; simp only [Bool.false_eq_true, ↓reduceIte]; exact max_eq_right (by omega)
      have hm_next : m_min ≤ h (J + (out.idx r'.succ : ℤ)) + shift :=
        hm_end.trans (out.boundary_running_min s_end (out.idx r'.succ) (out.idx_strictMono.monotone hr'lt))
      have hdrop := (out.boundary_drop r').1
      simp only [Bool.false_eq_true, ↓reduceIte] at hdrop
      have hmr_eq : h (J + (out.idx r'.castSucc : ℤ)) + shift = m_r := rfl
      rw [hmr_eq] at hdrop
      exact hbd_at r'.succ (by simp [hmax]) (by rw [hmax]; exact hm_next)
        (by rw [hmax]; linarith only [hdrop, hp_mr.2.2.2])
    · have hmax : max u_r u_next = J - (out.idx r'.castSucc : ℤ) := by
        dsimp only [u_r, u_next]; simp only [↓reduceIte]; exact max_eq_left (by omega)
      have hmr_eq : h (J - (out.idx r'.castSucc : ℤ)) + shift = m_r := rfl
      exact hbd_at r'.castSucc (by simp [hmax]) (by rw [hmax, hmr_eq]; exact hm_ge)
        (by rw [hmax, hmr_eq]; linarith only [hm_ge, hm_pos])
  refine ⟨hbd_step i hi_blk.1 hi_blk.2, ?_, ?_⟩
  · rcases lt_or_eq_of_le (Int.add_one_le_iff.mpr hi_blk.2) with hlt | heq
    · exact hbd_step (i + 1) (by omega) hlt
    · rw [heq]; exact hbd_max
  · exact (hblock.2 i hi_blk.1 hi_blk.2 z hz_ball).2

/-! ## 2. Valley `Z_in`/`B_z` Bounds & CLM Transfer Helpers -/

lemma valley_Z_in_and_B_z_bounds {d_plus d_minus h_mult b : ℝ → ℝ} {C lam : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {k x C_tr_in C_adj_in M_cut_in : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {J : ℤ} {goNeg_in : Bool} {v : ℝ × ℝ}
    (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
      J.natAbs 0 v (det2 (e J) v) ((2 - lam) / 1000) C_tr_in C_adj_in M_cut_in)
    (_hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (_hCtr : 0 ≤ C_tr_in) (hx : 1 ≤ x)
    (hcons : IsConsistentSectionOrbit F k orb h e)
    (hord_in : if goNeg_in then 0 < J else J < 0)
    (hlast_in : out_in.idx (Fin.last out_in.numBlocks) = J.natAbs)
    {y : ℝ} (hy_rad : |y| ≤ Real.exp ((5 / 6 : ℝ) * x)) :
    let A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1
    let Z_in : ℂ → ℂ × ℂ := fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)
    let B_z : ℂ → ℂ × ℂ := fun t => (Real.exp x : ℂ) • deriv Z_in t
    norm2C (Z_in (y : ℂ)) ≤ A_maj * (2 + x / 6) ^ A_maj * Real.exp (-x) * |y| ∧
    (Z_in (y : ℂ)).1.im = 0 ∧ (Z_in (y : ℂ)).2.im = 0 ∧
    (B_z (y : ℂ)).1.im = 0 ∧ (B_z (y : ℂ)).2.im = 0 ∧
    norm2 ((B_z (y : ℂ)).1.re, (B_z (y : ℂ)).2.re) ≤ A_maj * (2 + x / 6) ^ A_maj + 2 := by
  intro A_maj Z_in B_z
  let κ : ℝ := (2 - lam) / 1000
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith only [hlam2]
  have hu0 : (if goNeg_in then J - (out_in.idx (Fin.last out_in.numBlocks) : ℤ)
      else J + (out_in.idx (Fin.last out_in.numBlocks) : ℤ)) = 0 := by
    rw [hlast_in]; cases goNeg_in <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_in ⊢ <;> omega
  have hbb := out_in.boundary_bounds (Fin.last out_in.numBlocks)
  dsimp only at hbb; rw [hu0, hcons.1, zero_add] at hbb
  let w : ℝ := Real.exp (-(5 / 6 : ℝ) * x) * y
  have hw_abs : |w| ≤ 1 := by
    dsimp [w]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(5 / 6 : ℝ) * x) * |y| ≤ Real.exp (-(5 / 6 : ℝ) * x) * Real.exp ((5 / 6 : ℝ) * x) :=
          mul_le_mul_of_nonneg_left hy_rad (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show -(5 / 6 : ℝ) * x + (5 / 6 : ℝ) * x = 0 by ring, Real.exp_zero]
  have hw_cb : (w : ℂ) ∈ closedBall (0 : ℂ) (Real.exp (4 * κ * (x / 6))) := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hw_abs.trans (Real.one_le_exp (by nlinarith only [hκ_pos, hx]))
  have hw_ball : (w : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * κ * (x / 6))) := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hw_abs.trans_lt (Real.one_lt_exp_iff.mpr (by nlinarith only [hκ_pos, hx]))
  have hZ_eq : Z_in (y : ℂ) = out_in.u_arm 0 (w : ℂ) := by dsimp [Z_in, w]; push_cast; rfl
  have hZ_norm : norm2C (Z_in (y : ℂ)) ≤ A_maj * (2 + x / 6) ^ A_maj * Real.exp (-x) * |y| := by
    rw [hZ_eq]
    have h1 := (hbb.2.2.2.1 (w : ℂ) hw_ball).2
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : Real.exp (-(x / 6)) * |w| = Real.exp (-x) * |y| := by
      dsimp [w]; rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    calc norm2C (out_in.u_arm 0 (w : ℂ))
        ≤ A_maj * (2 + x / 6) ^ A_maj * (Real.exp (-(x / 6)) * |w|) := by linarith only [h1]
      _ = A_maj * (2 + x / 6) ^ A_maj * Real.exp (-x) * |y| := by rw [h2]; ring
  have hZ_im := hbb.2.2.1 w (by simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hw_ball)
  -- Derivative `B_z (y : ℂ) = (exp (x / 6) : ℂ) • deriv (out_in.u_arm 0) (w : ℂ)`
  have hB_eq : B_z (y : ℂ) = (Real.exp (x / 6) : ℂ) • deriv (out_in.u_arm 0) (w : ℂ) := by
    have hda_u : HasDerivAt (out_in.u_arm 0) (deriv (out_in.u_arm 0) (w : ℂ)) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (y : ℂ)) := by
      rw [show ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (y : ℂ)) = (w : ℂ) by dsimp [w]; push_cast; rfl]
      exact (hbb.2.1.differentiableAt (isOpen_ball.mem_nhds hw_ball)).hasDerivAt
    have hda_lin : HasDerivAt (fun t : ℂ => (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t) (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) (y : ℂ) := by
      simpa using (hasDerivAt_id (y : ℂ)).const_mul (Real.exp (-(5 / 6 : ℝ) * x) : ℂ)
    have hder : deriv Z_in (y : ℂ) = (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) • deriv (out_in.u_arm 0) (w : ℂ) :=
      (hda_u.scomp (y : ℂ) hda_lin).deriv
    dsimp [B_z]; rw [hder]
    have hexp : (Real.exp x : ℂ) * (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) = (Real.exp (x / 6) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 1; ring
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul, ← mul_assoc, hexp]
  -- Real-valuedness of `deriv (out_in.u_arm 0) w`
  have hB_im : (B_z (y : ℂ)).1.im = 0 ∧ (B_z (y : ℂ)).2.im = 0 := by
    have hda_c : HasDerivAt (out_in.u_arm 0) (deriv (out_in.u_arm 0) (w : ℂ)) (w : ℂ) :=
      (hbb.2.1.differentiableAt (isOpen_ball.mem_nhds hw_ball)).hasDerivAt
    have hda_r : HasDerivAt (fun s : ℝ => out_in.u_arm 0 (s : ℂ)) (deriv (out_in.u_arm 0) (w : ℂ)) w := by
      have h1 := (hda_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt w
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_id w))
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using h1
    have hmem_ev : ∀ᶠ s : ℝ in 𝓝 w, |s| < Real.exp (8 * κ * (x / 6)) := by
      have hc : Continuous (fun s : ℝ => |s|) := continuous_abs
      have hwlt : |w| < Real.exp (8 * κ * (x / 6)) := by
        simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hw_ball
      exact hc.continuousAt.eventually (Iio_mem_nhds hwlt)
    have him1 : (deriv (out_in.u_arm 0) (w : ℂ)).1.im = 0 := by
      have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt w
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt w hda_r)
      have hev : (fun s : ℝ => (out_in.u_arm 0 (s : ℂ)).1.im) =ᶠ[𝓝 w] (fun _ => (0 : ℝ)) :=
        hmem_ev.mono fun s hs => (hbb.2.2.1 s hs).1
      exact (by simpa [Function.comp_def] using hd : HasDerivAt _ _ w).unique
        ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hev)
    have him2 : (deriv (out_in.u_arm 0) (w : ℂ)).2.im = 0 := by
      have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt w
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt w hda_r)
      have hev : (fun s : ℝ => (out_in.u_arm 0 (s : ℂ)).2.im) =ᶠ[𝓝 w] (fun _ => (0 : ℝ)) :=
        hmem_ev.mono fun s hs => (hbb.2.2.1 s hs).2
      exact (by simpa [Function.comp_def] using hd : HasDerivAt _ _ w).unique
        ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hev)
    rw [hB_eq]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, him1, him2, mul_zero, zero_mul, add_zero, and_self]
  -- Norm bound on `B_z (y : ℂ)` via `boundary_bounds` at `1` (for `V₀ 0`) and `w` (for `deriv - V₀ 0`)
  let V₀ := centralVel (F.sec k).returnDeriv orb (fun t => h t + x / 6) J v (det2 (e J) v)
  have h1_ball : (1 : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * κ * (x / 6))) := by
    rw [mem_ball, dist_zero_right, norm_one]; exact Real.one_lt_exp_iff.mpr (by nlinarith only [hκ_pos, hx])
  have hV0_bd : norm2C (ofReal2 (V₀ 0)) ≤ (A_maj * (2 + x / 6) ^ A_maj + 1) * Real.exp (-(x / 6)) := by
    have hdiff := (hbb.2.2.2.1 (1 : ℂ) h1_ball).1
    have htot := (hbb.2.2.2.1 (1 : ℂ) h1_ball).2
    simp only [one_smul, norm_one, one_mul, mul_one] at hdiff htot
    have htri := norm2C_add_le (out_in.u_arm 0 1) (ofReal2 (V₀ 0) - out_in.u_arm 0 1)
    rw [add_sub_cancel, ← neg_sub (out_in.u_arm 0 1), norm2C_neg] at htri
    have hex : Real.exp (-(x / 6) - 19 * κ * (x / 6)) ≤ Real.exp (-(x / 6)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hκ_pos, hx])
    linarith only [htri, htot, hdiff, hex]
  have hder_diff := hbb.2.2.2.2 (w : ℂ) hw_cb
  have hder_tot : norm2C (deriv (out_in.u_arm 0) (w : ℂ)) ≤ (A_maj * (2 + x / 6) ^ A_maj + 2) * Real.exp (-(x / 6)) := by
    have htri := norm2C_add_le (deriv (out_in.u_arm 0) (w : ℂ) - ofReal2 (V₀ 0)) (ofReal2 (V₀ 0))
    rw [sub_add_cancel] at htri
    have hex : Real.exp (-(x / 6) - 15 * κ * (x / 6)) ≤ Real.exp (-(x / 6)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hκ_pos, hx])
    linarith only [htri, hder_diff, hV0_bd, hex]
  have hB_norm : norm2 ((B_z (y : ℂ)).1.re, (B_z (y : ℂ)).2.re) ≤ A_maj * (2 + x / 6) ^ A_maj + 2 := by
    have hre_eq : norm2 ((B_z (y : ℂ)).1.re, (B_z (y : ℂ)).2.re) = norm2C (B_z (y : ℂ)) := by
      have hsq := (norm2C_sq (B_z (y : ℂ))).symm
      have hn1 : ‖(B_z (y : ℂ)).1‖ = |(B_z (y : ℂ)).1.re| := by rw [← Complex.re_add_im (B_z (y : ℂ)).1, hB_im.1]; simp
      have hn2 : ‖(B_z (y : ℂ)).2‖ = |(B_z (y : ℂ)).2.re| := by rw [← Complex.re_add_im (B_z (y : ℂ)).2, hB_im.2]; simp
      unfold norm2 normSq2 norm2C; rw [hn1, hn2, sq_abs, sq_abs]
    rw [hre_eq, hB_eq, norm2C_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (x / 6) * norm2C (deriv (out_in.u_arm 0) (w : ℂ))
        ≤ Real.exp (x / 6) * ((A_maj * (2 + x / 6) ^ A_maj + 2) * Real.exp (-(x / 6))) :=
          mul_le_mul_of_nonneg_left hder_tot (Real.exp_pos _).le
      _ = A_maj * (2 + x / 6) ^ A_maj + 2 := by
          rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact ⟨hZ_norm, by rw [hZ_eq]; exact hZ_im.1, by rw [hZ_eq]; exact hZ_im.2, hB_im.1, hB_im.2, hB_norm⟩

lemma clm_eq_matAppComplex_of_comp_inv {L R : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det ≠ 0) (hL : ∀ w : ℂ × ℂ, L w = matAppComplex M w)
    (hcomp : L.comp R = ContinuousLinearMap.id ℂ (ℂ × ℂ)) :
    ∀ w : ℂ × ℂ, R w = matAppComplex M⁻¹ w := fun w => by
  have h1 : matAppComplex M (R w) = w := by
    rw [← hL (R w)]; exact congrArg (fun f : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => f w) hcomp
  calc R w = matAppComplex (1 : Matrix (Fin 2) (Fin 2) ℝ) (R w) := (matAppComplex_one _).symm
    _ = matAppComplex (M⁻¹ * M) (R w) := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
    _ = matAppComplex M⁻¹ (matAppComplex M (R w)) := matAppComplex_mul _ _ _
    _ = matAppComplex M⁻¹ w := by rw [h1]

lemma eucOpNorm_mul_sub_mul_le {A₁ A₂ T₁ T₂ : Matrix (Fin 2) (Fin 2) ℝ} {M₁ M₂ δ₁ δ₂ : ℝ}
    (hM1 : 0 ≤ M₁) (_hM2 : 0 ≤ M₂) (hδ1 : 0 ≤ δ₁) (_hδ2 : 0 ≤ δ₂)
    (hT1 : eucOpNorm T₁ ≤ M₁) (hT2 : eucOpNorm T₂ ≤ M₂)
    (hd1 : eucOpNorm (A₁ - T₁) ≤ δ₁) (hd2 : eucOpNorm (A₂ - T₂) ≤ δ₂) :
    eucOpNorm (A₁ * A₂ - T₁ * T₂) ≤ (M₁ + δ₁) * δ₂ + δ₁ * M₂ := by
  have hrew : A₁ * A₂ - T₁ * T₂ = A₁ * (A₂ - T₂) + (A₁ - T₁) * T₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  have hA1 : eucOpNorm A₁ ≤ M₁ + δ₁ := by
    have htri := eucOpNorm_add_le (A₁ - T₁) T₁; rw [sub_add_cancel] at htri
    linarith only [htri, hd1, hT1]
  rw [hrew]
  have h1 : eucOpNorm (A₁ * (A₂ - T₂)) ≤ (M₁ + δ₁) * δ₂ :=
    (eucOpNorm_mul_le _ _).trans (mul_le_mul hA1 hd2 (eucOpNorm_nonneg _) (by linarith only [hM1, hδ1]))
  have h2 : eucOpNorm ((A₁ - T₁) * T₂) ≤ δ₁ * M₂ :=
    (eucOpNorm_mul_le _ _).trans (mul_le_mul hd1 hT2 (eucOpNorm_nonneg _) hδ1)
  linarith only [eucOpNorm_add_le (A₁ * (A₂ - T₂)) ((A₁ - T₁) * T₂), h1, h2]

/-! ## 3. Row/Column Valley Match for Any `global_motion_at_a_and_N` Witness (`R21` L148) -/

lemma qSide_dist_le_two_K {oP' oQ' t : ℤ} {K : ℕ}
    (hord : (oP' < 0 ∧ 0 < oQ' ∧ 0 ≤ t ∧ t ≤ oQ') ∨ (oQ' < 0 ∧ 0 < oP' ∧ oQ' ≤ t ∧ t ≤ 0))
    (hmin : ∀ s : ℤ, min oQ' t ≤ s → s ≤ max oQ' t → min (s - oP').natAbs (s - oQ').natAbs ≤ K) :
    (t - oQ').natAbs ≤ 2 * K + 1 := by
  by_contra hgt; push Not at hgt
  -- Consider `s` at distance `K + 1` from `oQ'` toward `t`: `(s - oQ').natAbs = K + 1 > K`, so `(s - oP').natAbs ≤ K`!
  rcases hord with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · let s : ℤ := oQ' - ((K + 1 : ℕ) : ℤ)
    have hs1 : min oQ' t ≤ s := by rw [min_eq_right h4]; omega
    have hs2 : s ≤ max oQ' t := by rw [max_eq_left h4]; omega
    have hm := hmin s hs1 hs2
    have hq : (s - oQ').natAbs = K + 1 := by dsimp [s]; omega
    have hp : (s - oP').natAbs ≤ K := by omega
    -- Since `oP' < 0 ≤ t ≤ s < oQ'`, `s - oP' > s - t`, wait: `s - oP' ≥ 0` and `t ≤ s`, so `s - oP' ≤ K` forces `s < K` and `oQ' ≤ 2 K + 1`, contradicting `oQ' - t > 2 K + 1`!
    omega
  · let s : ℤ := oQ' + ((K + 1 : ℕ) : ℤ)
    have hs1 : min oQ' t ≤ s := by rw [min_eq_left h3]; omega
    have hs2 : s ≤ max oQ' t := by rw [max_eq_right h3]; omega
    have hm := hmin s hs1 hs2
    have hq : (s - oQ').natAbs = K + 1 := by dsimp [s]; omega
    have hp : (s - oP').natAbs ≤ K := by omega
    omega

lemma col_peak_perturbation_for_CB {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k x D C_B W_const : ℝ}
    {orb' : ℤ → Torus} {h' : ℤ → ℝ} {oP' oQ' oQ tQ : ℤ} {K_sh : ℕ}
    (hCB1 : 1 ≤ C_B) (_hW1 : 1 ≤ W_const) (hD20 : 20 ≤ D)
    (h5D_ge : C_B ≤ 5 * D) (h5D_910 : (5 * D) ^ (9 / 10 : ℝ) ≤ D / 2)
    (hK_dist : 2 * ((C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + 2) + (K_sh : ℝ) + 1 ≤ W_const * (5 * D) ^ (4 / 3 : ℝ))
    (hCB_exp : 4 * C_B * Real.exp (-D / 2) ≤ 1)
    (hord : (oP' < 0 ∧ 0 < tQ ∧ tQ < oQ') ∨ (oQ' < tQ ∧ tQ < 0 ∧ 0 < oP'))
    (hoQ_diff : |(oQ' - oQ : ℤ)| ≤ (K_sh : ℤ))
    (htQ_I : tQ ∈ Finset.Icc (min (min oQ oQ') 0) (max (max oQ oQ') 0))
    (hQ_tr : ∀ i ∈ Finset.Icc (min (min oQ oQ') 0) (max (max oQ oQ') 0),
      eucOpNorm (transferMat (F.sec k).returnDeriv orb' tQ i) ≤ Real.exp (8 * D))
    (hH_hi : ∀ s : ℤ, min oQ' 0 ≤ s → s ≤ max oQ' 0 → h' s + x ≤ 4 * D + C_B)
    (hend : ∀ s : ℤ, min oP' oQ' ≤ s → s ≤ max oP' oQ' →
      (min ((s - oP').natAbs : ℝ) ((s - oQ').natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B - C_B ≤ h' s + x)
    (hdisk : HasScaleTransferDisks F k orb' oQ' W_const C_B) :
    let I_Q : Finset ℤ := Finset.Icc (min (min oQ oQ') 0) (max (max oQ oQ') 0)
    let rad_Q := Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / Real.exp (8 * D)
    let U_Q : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_Q ^ 2 }
    Real.exp (-9 * D) ≤ rad_Q ∧
    ∃ (Φ_Q : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ_Q : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ ζ ∈ U_Q, Φ_Q tQ ζ = ζ) ∧
      (∀ i ∈ I_Q, Φ_Q i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ_Q i) U_Q ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_Q → (Φ_Q i (u, v)).1.im = 0 ∧ (Φ_Q i (u, v)).2.im = 0) ∧
        (∀ ζ ∈ U_Q, ∀ w : ℂ × ℂ, fderiv ℂ (Φ_Q i) ζ w =
          (DΦ_Q i ζ 0 0 * w.1 + DΦ_Q i ζ 0 1 * w.2, DΦ_Q i ζ 1 0 * w.1 + DΦ_Q i ζ 1 1 * w.2))) ∧
      (∀ i : ℤ, min (min oQ oQ') 0 ≤ i → i < max (max oQ oQ') 0 → ∀ ζ ∈ U_Q,
        ‖(Φ_Q i ζ).1‖ ^ 2 + ‖(Φ_Q i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb' i))⁻¹ ^ 2 ∧
        Φ_Q (i + 1) ζ = centeredSectionLiftStep F k (orb' i) (Φ_Q i ζ)) ∧
      (∀ p₀ : ℝ × ℝ, norm2 p₀ ≤ C_B * Real.exp (-196 * D) → ∀ i ∈ I_Q,
        norm2 ((Φ_Q i (p₀.1, p₀.2)).1.re, (Φ_Q i (p₀.1, p₀.2)).2.re) ≤ Real.exp (-187 * D) ∧
        eucOpNorm (Matrix.of (fun p q => (DΦ_Q i (p₀.1, p₀.2) p q).re) -
          transferMat (F.sec k).returnDeriv orb' tQ i) ≤ Real.exp (-178 * D)) := by
  intro I_Q rad_Q U_Q
  have hrad_ge : Real.exp (-9 * D) ≤ rad_Q := by
    dsimp [rad_Q]; rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith only [h5D_910, hD20])
  have hrad_pos : 0 < rad_Q := by dsimp [rad_Q]; positivity
  -- Distance of endpoints of `I_Q` from `oQ'`
  have hdist_I : ∀ t ∈ I_Q, ((t - oQ').natAbs : ℝ) ≤ W_const * (5 * D) ^ (4 / 3 : ℝ) := fun t ht => by
    simp only [I_Q, Finset.mem_Icc] at ht
    have hK_bd : ∀ s : ℤ, min oQ' 0 ≤ s → s ≤ max oQ' 0 →
        min (s - oP').natAbs (s - oQ').natAbs ≤ ⌈(C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ)⌉₊ := fun s hs1 hs2 => by
      have hhi := hH_hi s hs1 hs2
      have hlo := hend s (by rcases hord with h1 | h2 <;> omega) (by rcases hord with h1 | h2 <;> omega)
      set dm : ℕ := min (s - oP').natAbs (s - oQ').natAbs
      have hcast : (dm : ℝ) = min ((s - oP').natAbs : ℝ) ((s - oQ').natAbs : ℝ) := by exact_mod_cast Nat.cast_min _ _
      have hrp : (dm : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (4 * D + 2 * C_B) := by
        rw [hcast]
        have h1 : min ((s - oP').natAbs : ℝ) ((s - oQ').natAbs : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ 4 * D + 2 * C_B := by
          linarith only [hlo, hhi]
        exact ((div_le_iff₀ (by linarith only [hCB1])).mp h1).trans_eq (by ring)
      have hle : (dm : ℝ) ≤ (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg dm) _) hrp (by norm_num : (0 : ℝ) ≤ 5 / 4)
        rwa [← Real.rpow_mul (Nat.cast_nonneg dm), show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one] at h1
      exact (Nat.cast_le (α := ℝ)).mp (hle.trans (Nat.le_ceil _))
    have h0_dist : (0 - oQ').natAbs ≤ 2 * ⌈(C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ)⌉₊ + 1 :=
      qSide_dist_le_two_K (by rcases hord with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))
        (fun s hs1 hs2 => hK_bd s hs1 hs2)
    have ht_dist : (t - oQ').natAbs ≤ 2 * ⌈(C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ)⌉₊ + K_sh + 1 := by
      have ho := abs_le.mp hoQ_diff
      rcases hord with h1 | h2 <;> omega
    have hceil_lt : (⌈(C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ)⌉₊ : ℝ) ≤ (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)).le
    have hcast : ((t - oQ').natAbs : ℝ) ≤ 2 * (⌈(C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ)⌉₊ : ℝ) + (K_sh : ℝ) + 1 := by
      exact_mod_cast ht_dist
    linarith only [hcast, hceil_lt, hK_dist]
  have htQ_mem := Finset.mem_Icc.mp htQ_I
  obtain ⟨Φ_Q, DΦ_Q, hΦ_id, hΦ_reg, hΦ_step, hΦ_err⟩ :=
    hdisk (5 * D) h5D_ge (min (min oQ oQ') 0) (max (max oQ oQ') 0) tQ htQ_mem.1 htQ_mem.2
      (hdist_I _ (Finset.mem_Icc.mpr ⟨le_rfl, htQ_mem.1.trans htQ_mem.2⟩))
      (hdist_I _ (Finset.mem_Icc.mpr ⟨htQ_mem.1.trans htQ_mem.2, le_rfl⟩))
  let hne : I_Q.Nonempty := ⟨tQ, htQ_I⟩
  let M_max : ℝ := Finset.sup' I_Q hne (fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb' tQ i))
  have hMmax_ge1 : 1 ≤ M_max := by
    have h1 := Finset.le_sup' (f := fun i => eucOpNorm (transferMat (F.sec k).returnDeriv orb' tQ i)) htQ_I
    rw [transferMat_self] at h1
    have h1_ge : (1 : ℝ) ≤ eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have := norm2_matApp_le_eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (1, 0)
      simpa [matApp, norm2, normSq2] using this
    exact h1_ge.trans h1
  have hMmax_le : M_max ≤ Real.exp (8 * D) := Finset.sup'_le hne _ hQ_tr
  have hrad_le : rad_Q ≤ Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / M_max :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith only [hMmax_ge1]) hMmax_le
  have hU_sub : U_Q ⊆ { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / M_max) ^ 2 } :=
    fun ζ hζ => lt_of_lt_of_le hζ (pow_le_pow_left₀ hrad_pos.le hrad_le 2)
  refine ⟨hrad_ge, Φ_Q, DΦ_Q, fun ζ hζ => hΦ_id ζ (hU_sub hζ),
    fun i hi => ⟨(hΦ_reg i hi).1, (hΦ_reg i hi).2.1.mono hU_sub,
      fun u v huv => (hΦ_reg i hi).2.2.1 u v (hU_sub huv),
      fun ζ hζ => (hΦ_reg i hi).2.2.2 ζ (hU_sub hζ)⟩,
    fun i hi1 hi2 ζ hζ => hΦ_step i hi1 hi2 ζ (hU_sub hζ), fun p₀ hp₀ i hi => ?_⟩
  have hp₀_lt : norm2 p₀ < Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / (4 * Real.exp (8 * D)) := by
    have h4 : 4 * C_B * Real.exp (-196 * D) < Real.exp (-9 * D) := by
      have h1 : Real.exp (-196 * D) = Real.exp (-D / 2) * Real.exp (-(195.5 : ℝ) * D) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(195.5 : ℝ) * D) < Real.exp (-9 * D) := Real.exp_lt_exp.mpr (by linarith only [hD20])
      calc 4 * C_B * Real.exp (-196 * D) = (4 * C_B * Real.exp (-D / 2)) * Real.exp (-(195.5 : ℝ) * D) := by rw [h1]; ring
        _ ≤ 1 * Real.exp (-(195.5 : ℝ) * D) := mul_le_mul_of_nonneg_right hCB_exp (Real.exp_pos _).le
        _ < Real.exp (-9 * D) := by rwa [one_mul]
    have hdiv : Real.exp (-9 * D) / 4 ≤ Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / (4 * Real.exp (8 * D)) := by
      rw [show Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / (4 * Real.exp (8 * D)) = rad_Q / 4 by dsimp [rad_Q]; ring]
      exact div_le_div_of_nonneg_right hrad_ge (by norm_num)
    exact (hp₀.trans_lt (by linarith only [h4])).trans_le hdiv
  have hpert := shortOuter_peak_perturbation_bounds (m_Q := 5 * D) (M_Q := Real.exp (8 * D))
    (by linarith only [hD20]) (Real.one_le_exp (by linarith only [hD20])) (hQ_tr i hi)
    (hΦ_reg i hi).1 ((hΦ_reg i hi).2.1.mono hU_sub)
    (fun u v huv => (hΦ_reg i hi).2.2.1 u v (hU_sub huv))
    (fun ζ hζ => (hΦ_reg i hi).2.2.2 ζ (hU_sub hζ))
    (fun ζ hζ p q => (hΦ_err i hi ζ (hU_sub hζ) p q).trans <|
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMmax_le (Real.exp_pos _).le) (Real.sqrt_nonneg _))
        (eucOpNorm_nonneg _))
    hp₀_lt
  refine ⟨hpert.1.trans ?_, hpert.2.1.trans ?_⟩
  · calc 2 * Real.exp (8 * D) * norm2 p₀ ≤ 2 * Real.exp (8 * D) * (C_B * Real.exp (-196 * D)) :=
          mul_le_mul_of_nonneg_left hp₀ (by positivity)
      _ = (2 * C_B * Real.exp (-D / 2)) * Real.exp (-187.5 * D) := by
          have hex : Real.exp (8 * D) * Real.exp (-196 * D) = Real.exp (-D / 2) * Real.exp (-187.5 * D) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc 2 * Real.exp (8 * D) * (C_B * Real.exp (-196 * D))
              = 2 * C_B * (Real.exp (8 * D) * Real.exp (-196 * D)) := by ring
            _ = _ := by rw [hex]; ring
      _ ≤ 1 * Real.exp (-187 * D) :=
          mul_le_mul (by linarith only [hCB_exp, hCB1, Real.exp_pos (-D / 2)])
            (Real.exp_le_exp.mpr (by linarith only [hD20])) (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-187 * D) := one_mul _
  · calc 4 * (Real.exp (8 * D)) ^ 2 * Real.exp ((5 * D) ^ (9 / 10 : ℝ)) * norm2 p₀
        ≤ 4 * Real.exp (16 * D) * Real.exp (D / 2) * (C_B * Real.exp (-196 * D)) := by
          have hsq : (Real.exp (8 * D)) ^ 2 = Real.exp (16 * D) := by rw [sq, ← Real.exp_add]; congr 1; ring
          rw [hsq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h5D_910) (by positivity))
            hp₀ (Real.sqrt_nonneg _) (by positivity)
      _ = (4 * C_B * Real.exp (-D / 2)) * Real.exp (-179 * D) := by
          have : Real.exp (16 * D) * Real.exp (D / 2) * Real.exp (-196 * D) = Real.exp (-D / 2) * Real.exp (-179 * D) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc 4 * Real.exp (16 * D) * Real.exp (D / 2) * (C_B * Real.exp (-196 * D))
              = 4 * C_B * (Real.exp (16 * D) * Real.exp (D / 2) * Real.exp (-196 * D)) := by ring
            _ = _ := by rw [this]; ring
      _ ≤ 1 * Real.exp (-178 * D) :=
          mul_le_mul hCB_exp (Real.exp_le_exp.mpr (by linarith only [hD20])) (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-178 * D) := one_mul _

lemma row_col_thresholds {lam C_B C_tr_out C_adj_out C_tr_in C_adj_in R_mv : ℝ}
    (K_sh : ℕ) (_hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (hCB1 : 1 ≤ C_B)
    (hCtr_o : 0 ≤ C_tr_out) (hCtr_i : 0 ≤ C_tr_in) (hRmv1 : 1 ≤ R_mv) :
    let κ : ℝ := (2 - lam) / 1000
    let A_in : ℝ := max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1
    let B_sh : ℝ := C_B * (2 + (K_sh : ℝ)) ^ C_B
    let C_hsh : ℝ := (K_sh : ℝ) * Real.log (4 * B_sh)
    (∀ᶠ D : ℝ in atTop,
      20 ≤ D ∧
      C_B ≤ 5 * D ∧
      (5 * D) ^ (9 / 10 : ℝ) ≤ D / 2 ∧
      2 * ((C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + 2) + (K_sh : ℝ) + 1 ≤ (5 * D) ^ (4 / 3 : ℝ) ∧
      4 * C_B * Real.exp (-D / 2) ≤ 1 ∧
      2 * C_B * Real.exp (-Real.sqrt D) ≤ 1 ∧
      C_B * Real.exp (-196 * D) < Real.exp (-9 * D) ∧
      8 * Real.exp (8 * D) * Real.exp (-178 * D) ≤ 1 / 2 ∧
      (Real.exp (8 * D) + Real.exp (-178 * D)) * (64 * (Real.exp (8 * D)) ^ 2 * Real.exp (-178 * D)) +
        Real.exp (-178 * D) * Real.exp (8 * D) ≤ Real.exp (-150 * D) ∧
      4 * (C_B * (2 + (2 * (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 5)) ^ C_B) ^ 2 *
        Real.exp (-187 * D) < 1) ∧
    (∀ᶠ x : ℝ in atTop,
      1000 * (C_B + 1) ≤ x ∧
      R_mv ≤ Real.exp ((5 / 6 : ℝ) * x) ∧
      R_mv < Real.exp (2 * ((2 - lam) / 10000) * x) ∧
      A_in * (2 + x / 6) ^ A_in * R_mv * Real.exp (-x) ≤ Real.exp (-(9995 / 10000 : ℝ) * x) ∧
      Real.exp (-(9995 / 10000 : ℝ) * x) + Real.exp (-187 * (x / 2)) ≤ Real.exp (-(9994 / 10000 : ℝ) * x) ∧
      (∀ m : ℝ, x / 200 ≤ m →
        R_mv ≤ Real.exp (2 * κ * m) ∧
        32 * R_mv * (C_B * (2 + (C_B * (2 * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 < Real.exp (4 * κ * m) ∧
        (max (4 * Real.sqrt 2 * C_tr_out) C_tr_out + 1) * (2 + m) ^ (max (4 * Real.sqrt 2 * C_tr_out) C_tr_out + 1) *
          Real.exp (-(m / 2)) ≤ 1 ∧
        2 + C_adj_out * Real.log (2 + m) ≤ m / 2) ∧
      (∀ m : ℝ, x / 6 ≤ m →
        (1 : ℝ) ≤ Real.exp (2 * κ * m) ∧
        32 * 1 * (C_B * (2 + (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 < Real.exp (4 * κ * m) ∧
        A_in * (2 + m) ^ A_in * Real.exp (-(m / 2)) ≤ 1 ∧
        2 + C_adj_in * Real.log (2 + m) ≤ m / 2) ∧
      Real.sqrt 2 * (Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2 +
        (4 * Real.exp (x / 100 + C_B)) * Real.exp (-(199 / 100 : ℝ) * x + C_B + C_hsh) * (A_in * (2 + x / 6) ^ A_in + 2) +
        (1 + Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2) *
          Real.exp (-(99 / 100 : ℝ) * x + C_B + C_hsh) * Real.exp (-150 * (x / 2))) ≤
        Real.exp (-(93 / 10000 : ℝ) * x)) := by
  intro κ A_in B_sh C_hsh
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith only [hlam2]
  have hAin_pos : 0 < A_in := by
    have : 0 ≤ max (4 * Real.sqrt 2 * C_tr_in) C_tr_in := le_trans hCtr_i (le_max_right _ _)
    dsimp [A_in]; linarith only [this]
  have hAo_pos : 0 < max (4 * Real.sqrt 2 * C_tr_out) C_tr_out + 1 := by
    have : 0 ≤ max (4 * Real.sqrt 2 * C_tr_out) C_tr_out := le_trans hCtr_o (le_max_right _ _)
    linarith only [this]
  -- Helper: any `(A + B * t ^ p) ^ q * exp (-c * t) → 0`
  have hpoly_zero : ∀ (c p : ℝ), 0 < c → 0 ≤ p →
      Tendsto (fun t : ℝ => (2 + t) ^ p * Real.exp (-c * t)) atTop (𝓝 0) := fun c p hc hp => by
    have h1 : Tendsto (fun t : ℝ => (2 + t) ^ p * Real.exp (-(c * (2 + t)))) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_mul] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc).comp (tendsto_atTop_add_const_left atTop 2 tendsto_id)
    have h2 : Tendsto (fun t : ℝ => Real.exp (2 * c) * ((2 + t) ^ p * Real.exp (-(c * (2 + t))))) atTop (𝓝 0) := by
      simpa using h1.const_mul (Real.exp (2 * c))
    refine h2.congr' (Eventually.of_forall fun t => ?_)
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  constructor
  · -- `D → ∞` thresholds
    have hD1 : ∀ᶠ D : ℝ in atTop, 20 ≤ D := eventually_ge_atTop 20
    have hD2 : ∀ᶠ D : ℝ in atTop, 2 * C_B * Real.exp (-Real.sqrt D) ≤ 1 := by
      have ht : Tendsto (fun D : ℝ => 2 * C_B * Real.exp (-Real.sqrt D)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Real.tendsto_sqrt_atTop)).const_mul (2 * C_B)
      exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    have hD3 : ∀ᶠ D : ℝ in atTop, C_B * Real.exp (-196 * D) < Real.exp (-9 * D) := by
      filter_upwards [eventually_gt_atTop (Real.log C_B + 1)] with D hD
      calc C_B * Real.exp (-196 * D) = Real.exp (Real.log C_B - 196 * D) := by
            rw [Real.exp_sub, Real.exp_log (by linarith only [hCB1]), div_eq_mul_inv,
              show -196 * D = -(196 * D) by ring, Real.exp_neg]
        _ < Real.exp (-9 * D) := Real.exp_lt_exp.mpr (by linarith only [hD, Real.log_nonneg hCB1])
    have hD4 : ∀ᶠ D : ℝ in atTop, 8 * Real.exp (8 * D) * Real.exp (-178 * D) ≤ 1 / 2 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
      rw [mul_assoc, ← Real.exp_add, show 8 * D + -178 * D = -170 * D by ring]
      have h16 : (16 : ℝ) ≤ Real.exp (170 * D) := by
        have := Real.add_one_le_exp (170 * D); linarith only [this, hD]
      have hinv : Real.exp (-170 * D) ≤ 1 / 16 := by
        rw [show -170 * D = -(170 * D) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h16
      linarith only [hinv]
    have hD5 : ∀ᶠ D : ℝ in atTop,
        (Real.exp (8 * D) + Real.exp (-178 * D)) * (64 * (Real.exp (8 * D)) ^ 2 * Real.exp (-178 * D)) +
          Real.exp (-178 * D) * Real.exp (8 * D) ≤ Real.exp (-150 * D) := by
      filter_upwards [eventually_ge_atTop (20 : ℝ)] with D hD
      have h1 : Real.exp (-178 * D) ≤ Real.exp (8 * D) := Real.exp_le_exp.mpr (by linarith only [hD])
      have h2 : (Real.exp (8 * D) + Real.exp (-178 * D)) * (64 * (Real.exp (8 * D)) ^ 2 * Real.exp (-178 * D)) ≤
          128 * Real.exp (-154 * D) := by
        have hsq : (Real.exp (8 * D)) ^ 2 = Real.exp (16 * D) := by rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hsq]
        have hle : (Real.exp (8 * D) + Real.exp (-178 * D)) * (64 * Real.exp (16 * D) * Real.exp (-178 * D)) ≤
            (2 * Real.exp (8 * D)) * (64 * Real.exp (16 * D) * Real.exp (-178 * D)) :=
          mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
        calc _ ≤ (2 * Real.exp (8 * D)) * (64 * Real.exp (16 * D) * Real.exp (-178 * D)) := hle
          _ = 128 * (Real.exp (8 * D) * Real.exp (16 * D) * Real.exp (-178 * D)) := by ring
          _ = 128 * Real.exp (-154 * D) := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      have h3 : Real.exp (-178 * D) * Real.exp (8 * D) ≤ Real.exp (-154 * D) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hD])
      have h129 : (129 : ℝ) ≤ Real.exp (4 * D) := by
        have h1 : (4 * D : ℝ) ≥ 80 := by linarith only [hD]
        have h2 := Real.add_one_le_exp (2 * D)
        have h3 : Real.exp (4 * D) = Real.exp (2 * D) * Real.exp (2 * D) := by rw [← Real.exp_add]; congr 1; ring
        nlinarith only [h1, h2, h3, Real.exp_pos (2 * D)]
      have hfin : 129 * Real.exp (-154 * D) ≤ Real.exp (-150 * D) := by
        calc 129 * Real.exp (-154 * D) ≤ Real.exp (4 * D) * Real.exp (-154 * D) :=
              mul_le_mul_of_nonneg_right h129 (Real.exp_pos _).le
          _ = Real.exp (-150 * D) := by rw [← Real.exp_add]; congr 1; ring
      linarith only [h2, h3, hfin]
    have hD6 : ∀ᶠ D : ℝ in atTop,
        4 * (C_B * (2 + (2 * (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 5)) ^ C_B) ^ 2 *
          Real.exp (-187 * D) < 1 := by
      let C_dom : ℝ := 2 * (5 * C_B) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 8
      have hCdom_pos : 0 < C_dom := by dsimp [C_dom]; positivity
      have hlim_ev := ((hpoly_zero 187 ((5 / 2 : ℝ) * C_B) (by norm_num) (by positivity)).const_mul
        (4 * C_B ^ 2 * C_dom ^ (2 * C_B))).eventually (gt_mem_nhds (by simp : (4 * C_B ^ 2 * C_dom ^ (2 * C_B)) * (0 : ℝ) < 1))
      filter_upwards [eventually_ge_atTop (max 1 (2 * C_B)), hlim_ev] with D hD hlim
      have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
      have hDCB : 2 * C_B ≤ D := le_trans (le_max_right _ _) hD
      have hin : 2 + (2 * (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 5) ≤ C_dom * (2 + D) ^ (5 / 4 : ℝ) := by
        have h1 : C_B * (4 * D + 2 * C_B) ≤ (5 * C_B) * (2 + D) := by nlinarith only [hCB1, hDCB]
        have h2 : (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) ≤ (5 * C_B) ^ (5 / 4 : ℝ) * (2 + D) ^ (5 / 4 : ℝ) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        have h3 : (1 : ℝ) ≤ (2 + D) ^ (5 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hD1]) (by norm_num)
        dsimp [C_dom]; nlinarith only [h2, h3, Nat.cast_nonneg (α := ℝ) K_sh]
      have hpow : (2 + (2 * (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 5)) ^ C_B ≤
          C_dom ^ C_B * (2 + D) ^ ((5 / 4 : ℝ) * C_B) := by
        rw [Real.rpow_mul (by linarith only [hD1]), ← Real.mul_rpow hCdom_pos.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hin (by linarith only [hCB1])
      have hsq : (C_B * (2 + (2 * (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 5)) ^ C_B) ^ 2 ≤
          C_B ^ 2 * C_dom ^ (2 * C_B) * (2 + D) ^ ((5 / 2 : ℝ) * C_B) := by
        have h1 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a := C_B) hpow (by linarith only [hCB1])) 2
        refine h1.trans_eq ?_
        rw [mul_pow, mul_pow, ← mul_assoc, ← Real.rpow_natCast (C_dom ^ C_B), ← Real.rpow_natCast ((2 + D) ^ _),
          ← Real.rpow_mul hCdom_pos.le, ← Real.rpow_mul (by linarith only [hD1])]
        push_cast; ring_nf
      calc 4 * (C_B * (2 + (2 * (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 5)) ^ C_B) ^ 2 * Real.exp (-187 * D)
          ≤ 4 * (C_B ^ 2 * C_dom ^ (2 * C_B) * (2 + D) ^ ((5 / 2 : ℝ) * C_B)) * Real.exp (-187 * D) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (Real.exp_pos _).le
        _ = 4 * C_B ^ 2 * C_dom ^ (2 * C_B) * ((2 + D) ^ ((5 / 2 : ℝ) * C_B) * Real.exp (-187 * D)) := by ring
        _ < 1 := by simpa [show -((187 : ℝ)) * D = -187 * D by ring] using hlim
    have hD1a : ∀ᶠ D : ℝ in atTop, C_B ≤ 5 * D :=
      (eventually_ge_atTop C_B).mono fun D hD => by linarith only [hD, hCB1]
    have hD1b : ∀ᶠ D : ℝ in atTop, (5 * D) ^ (9 / 10 : ℝ) ≤ D / 2 := by
      have ht : Tendsto (fun D : ℝ => (5 * D) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp (tendsto_id.const_mul_atTop (by norm_num))
      filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with D hD hlt
      have hpos : 0 < 5 * D := by linarith only [hD]
      have h1 : (5 * D) ^ (9 / 10 : ℝ) = (5 * D) * (5 * D) ^ (-(1 / 10 : ℝ)) := by
        rw [← Real.rpow_one_add' hpos.le (by norm_num)]; norm_num
      rw [h1]; nlinarith only [hpos, hlt]
    have hD1c : ∀ᶠ D : ℝ in atTop,
        2 * ((C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + 2) + (K_sh : ℝ) + 1 ≤ (5 * D) ^ (4 / 3 : ℝ) := by
      let C_d : ℝ := 2 * (6 * C_B) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 6
      have ht : Tendsto (fun D : ℝ => D ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)
      filter_upwards [eventually_ge_atTop (max 1 C_B),
        ht.eventually (gt_mem_nhds (div_pos one_pos (by dsimp [C_d]; positivity : 0 < C_d)))] with D hD hlt
      have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
      have hDCB : C_B ≤ D := le_trans (le_max_right _ _) hD
      have h1 : (C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) ≤ (6 * C_B) ^ (5 / 4 : ℝ) * D ^ (5 / 4 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by nlinarith only [hCB1, hDCB]) (by norm_num)
      have hD_pow1 : (1 : ℝ) ≤ D ^ (5 / 4 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
      have h2 : 2 * ((C_B * (4 * D + 2 * C_B)) ^ (5 / 4 : ℝ) + 2) + (K_sh : ℝ) + 1 ≤ C_d * D ^ (5 / 4 : ℝ) := by
        dsimp [C_d]; nlinarith only [h1, hD_pow1, Nat.cast_nonneg (α := ℝ) K_sh]
      have h3 : C_d * D ^ (5 / 4 : ℝ) ≤ D ^ (4 / 3 : ℝ) := by
        have hmul : C_d * D ^ (-(1 / 12 : ℝ)) ≤ 1 := by
          have hCdp : 0 < C_d := by dsimp [C_d]; positivity
          exact ((lt_div_iff₀' hCdp).mp hlt).le
        have hsplit : D ^ (5 / 4 : ℝ) = D ^ (-(1 / 12 : ℝ)) * D ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_add (by linarith only [hD1])]; norm_num
        rw [hsplit, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (by linarith only [hD1]) _)).trans_eq (one_mul _)
      have h4 : D ^ (4 / 3 : ℝ) ≤ (5 * D) ^ (4 / 3 : ℝ) :=
        Real.rpow_le_rpow (by linarith only [hD1]) (by linarith only [hD1]) (by norm_num)
      linarith only [h2, h3, h4]
    have hD1d : ∀ᶠ D : ℝ in atTop, 4 * C_B * Real.exp (-D / 2) ≤ 1 := by
      have ht : Tendsto (fun D : ℝ => 4 * C_B * Real.exp (-D / 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun D : ℝ => -D / 2) atTop atBot := by
          have := (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const (by norm_num : (0 : ℝ) < 2)
          simpa using this
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (4 * C_B)
      exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    filter_upwards [hD1, hD1a, hD1b, hD1c, hD1d, hD2, hD3, hD4, hD5, hD6] with D h1 h1a h1b h1c h1d h2 h3 h4 h5 h6
    exact ⟨h1, h1a, h1b, h1c, h1d, h2, h3, h4, h5, h6⟩
  · -- `x → ∞` thresholds
    have hx_pol_gen : ∀ (K_m R_z C_tr_u C_adj_u : ℝ), 0 < K_m → 1 ≤ R_z → 0 ≤ C_tr_u →
        ∀ᶠ M : ℝ in atTop, ∀ m : ℝ, M ≤ m →
          R_z ≤ Real.exp (2 * κ * m) ∧
          32 * R_z * (C_B * (2 + (C_B * (K_m * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 < Real.exp (4 * κ * m) ∧
          (max (4 * Real.sqrt 2 * C_tr_u) C_tr_u + 1) * (2 + m) ^ (max (4 * Real.sqrt 2 * C_tr_u) C_tr_u + 1) *
            Real.exp (-(m / 2)) ≤ 1 ∧
          2 + C_adj_u * Real.log (2 + m) ≤ m / 2 := by
      intro K_m R_z C_tr_u C_adj_u hKm hRz hCtr_u
      let A_u : ℝ := max (4 * Real.sqrt 2 * C_tr_u) C_tr_u + 1
      have hAu_pos : 0 < A_u := by
        have : 0 ≤ max (4 * Real.sqrt 2 * C_tr_u) C_tr_u := le_trans hCtr_u (le_max_right _ _)
        dsimp [A_u]; linarith only [this]
      let C_d : ℝ := 2 + (C_B * (K_m + 2 * C_B)) ^ (5 / 4 : ℝ)
      have hCd_pos : 0 < C_d := by dsimp [C_d]; positivity
      have ht1 : ∀ᶠ m : ℝ in atTop, R_z ≤ Real.exp (2 * κ * m) := by
        filter_upwards [eventually_ge_atTop (Real.log R_z / (2 * κ) + 1)] with m hm
        have h1 : Real.log R_z ≤ 2 * κ * m := by
          have := (div_le_iff₀ (by positivity : 0 < 2 * κ)).mp (by linarith only [hm] : Real.log R_z / (2 * κ) ≤ m)
          linarith only [this]
        rw [← Real.exp_log (by linarith only [hRz] : 0 < R_z)]; exact Real.exp_le_exp.mpr h1
      have ht2 : ∀ᶠ m : ℝ in atTop,
          32 * R_z * (C_B * (2 + (C_B * (K_m * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 < Real.exp (4 * κ * m) := by
        have hlim := ((hpoly_zero (4 * κ) ((5 / 2 : ℝ) * C_B) (by positivity) (by positivity)).const_mul
          (32 * R_z * C_B ^ 2 * C_d ^ (2 * C_B)))
        filter_upwards [eventually_ge_atTop (1 : ℝ),
          hlim.eventually (gt_mem_nhds (by simp : (32 * R_z * C_B ^ 2 * C_d ^ (2 * C_B)) * (0 : ℝ) < 1))] with m hm1 hlt
        have hin : 2 + (C_B * (K_m * m + 2 * C_B)) ^ (5 / 4 : ℝ) ≤ C_d * (2 + m) ^ (5 / 4 : ℝ) := by
          have h1 : C_B * (K_m * m + 2 * C_B) ≤ (C_B * (K_m + 2 * C_B)) * (2 + m) := by
            have h0 : K_m * m + 2 * C_B ≤ (K_m + 2 * C_B) * (2 + m) := by nlinarith only [hm1, hCB1, hKm]
            exact (mul_le_mul_of_nonneg_left h0 (by linarith only [hCB1])).trans_eq (by ring)
          have h2 : (C_B * (K_m * m + 2 * C_B)) ^ (5 / 4 : ℝ) ≤ (C_B * (K_m + 2 * C_B)) ^ (5 / 4 : ℝ) * (2 + m) ^ (5 / 4 : ℝ) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          have h3 : (1 : ℝ) ≤ (2 + m) ^ (5 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hm1]) (by norm_num)
          dsimp [C_d]; nlinarith only [h2, h3]
        have hpow : (2 + (C_B * (K_m * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B ≤ C_d ^ C_B * (2 + m) ^ ((5 / 4 : ℝ) * C_B) := by
          rw [Real.rpow_mul (by linarith only [hm1]), ← Real.mul_rpow hCd_pos.le (by positivity)]
          exact Real.rpow_le_rpow (by positivity) hin (by linarith only [hCB1])
        have hsq : (C_B * (2 + (C_B * (K_m * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 ≤
            C_B ^ 2 * C_d ^ (2 * C_B) * (2 + m) ^ ((5 / 2 : ℝ) * C_B) := by
          have h1 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a := C_B) hpow (by linarith only [hCB1])) 2
          refine h1.trans_eq ?_
          rw [mul_pow, mul_pow, ← mul_assoc, ← Real.rpow_natCast (C_d ^ C_B), ← Real.rpow_natCast ((2 + m) ^ _),
            ← Real.rpow_mul hCd_pos.le, ← Real.rpow_mul (by linarith only [hm1])]
          push_cast; ring_nf
        have hmul : 32 * R_z * (C_B * (2 + (C_B * (K_m * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 * Real.exp (-4 * κ * m) < 1 := by
          have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 32 * R_z)) (Real.exp_pos (-4 * κ * m)).le
          refine hle.trans_lt ?_
          simpa [show -(4 * κ) * m = -4 * κ * m by ring, mul_assoc] using hlt
        have hex : Real.exp (-4 * κ * m) * Real.exp (4 * κ * m) = 1 := by
          rw [← Real.exp_add, show -4 * κ * m + 4 * κ * m = 0 by ring, Real.exp_zero]
        calc 32 * R_z * (C_B * (2 + (C_B * (K_m * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2
            = (32 * R_z * (C_B * (2 + (C_B * (K_m * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 * Real.exp (-4 * κ * m)) *
                Real.exp (4 * κ * m) := by rw [mul_assoc _ (Real.exp (-4 * κ * m)), hex, mul_one]
          _ < 1 * Real.exp (4 * κ * m) := mul_lt_mul_of_pos_right hmul (Real.exp_pos _)
          _ = Real.exp (4 * κ * m) := one_mul _
      have ht3 : ∀ᶠ m : ℝ in atTop, A_u * (2 + m) ^ A_u * Real.exp (-(m / 2)) ≤ 1 := by
        have hlim := (hpoly_zero (1 / 2) A_u (by norm_num) hAu_pos.le).const_mul A_u
        refine (hlim.eventually (gt_mem_nhds (by simp : A_u * (0 : ℝ) < 1))).mono fun m hm => ?_
        rw [show -(m / 2) = -((1 / 2 : ℝ)) * m by ring, mul_assoc]
        exact hm.le
      have ht4 : ∀ᶠ m : ℝ in atTop, 2 + C_adj_u * Real.log (2 + m) ≤ m / 2 := by
        have hlim : Tendsto (fun m : ℝ => (2 + C_adj_u * Real.log (2 + m)) / (2 + m)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun m : ℝ => (2 : ℝ) / (2 + m)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 2 tendsto_id)
          have h2 : Tendsto (fun m : ℝ => C_adj_u * (Real.log (2 + m) / (2 + m))) atTop (𝓝 0) := by
            have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp (tendsto_atTop_add_const_left atTop 2 tendsto_id)
            simpa [pow_one, one_mul, add_zero] using this.const_mul C_adj_u
          simpa [add_div, mul_div_assoc] using h1.add h2
        filter_upwards [eventually_ge_atTop (10 : ℝ), hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with m hm hlt
        have hpos : 0 < 2 + m := by linarith only [hm]
        have h1 : 2 + C_adj_u * Real.log (2 + m) < (1 / 4 : ℝ) * (2 + m) := by
          have := (div_lt_iff₀ hpos).mp hlt; linarith only [this]
        linarith only [h1, hm]
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (ht1.and (ht2.and (ht3.and ht4)))
      exact eventually_atTop.mpr ⟨M₀, fun M hM m hm => hM₀ m (hM.trans hm)⟩
    have hxo := (hx_pol_gen 2 R_mv C_tr_out C_adj_out (by norm_num) hRmv1 hCtr_o).comap (fun x => x / 200)
    have hxi := (hx_pol_gen 12 1 C_tr_in C_adj_in (by norm_num) le_rfl hCtr_i).comap (fun x => x / 6)
    have hxo_ev : ∀ᶠ x : ℝ in atTop, ∀ m : ℝ, x / 200 ≤ m → _ :=
      Tendsto.eventually (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 200)) (hx_pol_gen 2 R_mv C_tr_out C_adj_out (by norm_num) hRmv1 hCtr_o)
    have hxi_ev : ∀ᶠ x : ℝ in atTop, ∀ m : ℝ, x / 6 ≤ m → _ :=
      Tendsto.eventually (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 6)) (hx_pol_gen 12 1 C_tr_in C_adj_in (by norm_num) le_rfl hCtr_i)
    have hx_Z1 : ∀ᶠ x : ℝ in atTop, A_in * (2 + x / 6) ^ A_in * R_mv * Real.exp (-x) ≤ Real.exp (-(9995 / 10000 : ℝ) * x) := by
      have hlim := ((hpoly_zero (5 / 10000) A_in (by norm_num) hAin_pos.le).const_mul (A_in * R_mv))
      filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually (gt_mem_nhds (by simp : (A_in * R_mv) * (0 : ℝ) < 1))] with x hx1 hlt
      have h1 : (2 + x / 6) ^ A_in ≤ (2 + x) ^ A_in := Real.rpow_le_rpow (by linarith only [hx1]) (by linarith only [hx1]) hAin_pos.le
      have h2 : A_in * (2 + x / 6) ^ A_in * R_mv * Real.exp (-(5 / 10000 : ℝ) * x) ≤ 1 := by
        calc A_in * (2 + x / 6) ^ A_in * R_mv * Real.exp (-(5 / 10000 : ℝ) * x)
            ≤ A_in * R_mv * ((2 + x) ^ A_in * Real.exp (-(5 / 10000 : ℝ) * x)) := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hAin_pos.le) (by positivity : 0 ≤ R_mv * Real.exp (-(5 / 10000 : ℝ) * x))
              linarith only [this]
          _ ≤ 1 := by simpa [show -((5 / 10000 : ℝ)) * x = -(5 / 10000 : ℝ) * x by ring] using hlt.le
      have hex : Real.exp (-x) = Real.exp (-(5 / 10000 : ℝ) * x) * Real.exp (-(9995 / 10000 : ℝ) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc A_in * (2 + x / 6) ^ A_in * R_mv * Real.exp (-x)
          = (A_in * (2 + x / 6) ^ A_in * R_mv * Real.exp (-(5 / 10000 : ℝ) * x)) * Real.exp (-(9995 / 10000 : ℝ) * x) := by
            rw [hex]; ring
        _ ≤ 1 * Real.exp (-(9995 / 10000 : ℝ) * x) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp (-(9995 / 10000 : ℝ) * x) := one_mul _
    have hx_Z2 : ∀ᶠ x : ℝ in atTop,
        Real.exp (-(9995 / 10000 : ℝ) * x) + Real.exp (-187 * (x / 2)) ≤ Real.exp (-(9994 / 10000 : ℝ) * x) := by
      filter_upwards [eventually_ge_atTop (10000 : ℝ)] with x hx
      have h1 : Real.exp (-187 * (x / 2)) ≤ Real.exp (-(9995 / 10000 : ℝ) * x) := Real.exp_le_exp.mpr (by linarith only [hx])
      have h2 : (2 : ℝ) ≤ Real.exp ((1 / 10000 : ℝ) * x) := by
        have := Real.add_one_le_exp ((1 / 10000 : ℝ) * x); linarith only [this, hx]
      calc Real.exp (-(9995 / 10000 : ℝ) * x) + Real.exp (-187 * (x / 2))
          ≤ 2 * Real.exp (-(9995 / 10000 : ℝ) * x) := by linarith only [h1]
        _ ≤ Real.exp ((1 / 10000 : ℝ) * x) * Real.exp (-(9995 / 10000 : ℝ) * x) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp (-(9994 / 10000 : ℝ) * x) := by rw [← Real.exp_add]; congr 1; ring
    have hx_dir : ∀ᶠ x : ℝ in atTop,
        Real.sqrt 2 * (Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2 +
          (4 * Real.exp (x / 100 + C_B)) * Real.exp (-(199 / 100 : ℝ) * x + C_B + C_hsh) * (A_in * (2 + x / 6) ^ A_in + 2) +
          (1 + Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2) *
            Real.exp (-(99 / 100 : ℝ) * x + C_B + C_hsh) * Real.exp (-150 * (x / 2))) ≤
          Real.exp (-(93 / 10000 : ℝ) * x) := by
      let C_p : ℝ := 4 * (A_in + 2) ^ 2 + 4 * Real.exp (2 * C_B + C_hsh) * (A_in + 2) + 2 * Real.exp (C_B + C_hsh)
      have hCp_pos : 0 < C_p := by dsimp [C_p]; positivity
      have hlim := ((hpoly_zero (2 / 10000) (2 * A_in) (by norm_num) (by positivity)).const_mul (Real.sqrt 2 * C_p))
      filter_upwards [eventually_ge_atTop (10000 : ℝ),
        hlim.eventually (gt_mem_nhds (by simp : (Real.sqrt 2 * C_p) * (0 : ℝ) < 1))] with x hx hlt
      have hP_le : A_in * (2 + x / 6) ^ A_in + 2 ≤ (A_in + 2) * (2 + x) ^ A_in := by
        have h1 : (2 + x / 6) ^ A_in ≤ (2 + x) ^ A_in := Real.rpow_le_rpow (by linarith only [hx]) (by linarith only [hx]) hAin_pos.le
        have h2 : (1 : ℝ) ≤ (2 + x) ^ A_in := Real.one_le_rpow (by linarith only [hx]) hAin_pos.le
        nlinarith only [h1, h2, hAin_pos]
      have hP2_le : (A_in * (2 + x / 6) ^ A_in + 2) ^ 2 ≤ (A_in + 2) ^ 2 * (2 + x) ^ (2 * A_in) := by
        have h1 := pow_le_pow_left₀ (by positivity) hP_le 2
        refine h1.trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast ((2 + x) ^ A_in), ← Real.rpow_mul (by linarith only [hx])]; push_cast; ring_nf
      have hP1_le : A_in * (2 + x / 6) ^ A_in + 2 ≤ (A_in + 2) * (2 + x) ^ (2 * A_in) := by
        have h1 : (2 + x) ^ A_in ≤ (2 + x) ^ (2 * A_in) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by linarith only [hAin_pos])
        exact hP_le.trans (mul_le_mul_of_nonneg_left h1 (by linarith only [hAin_pos]))
      have hge1 : (1 : ℝ) ≤ (2 + x) ^ (2 * A_in) := Real.one_le_rpow (by linarith only [hx]) (by positivity)
      have ht1 : Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2 ≤
          (A_in + 2) ^ 2 * (2 + x) ^ (2 * A_in) * Real.exp (-(95 / 10000 : ℝ) * x) := by
        have := mul_le_mul_of_nonneg_left hP2_le (Real.exp_pos (-(95 / 10000 : ℝ) * x)).le; linarith only [this]
      have ht2 : (4 * Real.exp (x / 100 + C_B)) * Real.exp (-(199 / 100 : ℝ) * x + C_B + C_hsh) * (A_in * (2 + x / 6) ^ A_in + 2) ≤
          4 * Real.exp (2 * C_B + C_hsh) * (A_in + 2) * (2 + x) ^ (2 * A_in) * Real.exp (-(95 / 10000 : ℝ) * x) := by
        have hex : Real.exp (x / 100 + C_B) * Real.exp (-(199 / 100 : ℝ) * x + C_B + C_hsh) ≤
            Real.exp (2 * C_B + C_hsh) * Real.exp (-(95 / 10000 : ℝ) * x) := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx])
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hex (by norm_num : (0 : ℝ) ≤ 4)) hP1_le (by positivity) (by positivity)
        linarith only [hmul]
      have ht3_pre : Real.exp (-(99 / 100 : ℝ) * x + C_B + C_hsh) * Real.exp (-150 * (x / 2)) ≤
          Real.exp (C_B + C_hsh) * Real.exp (-(95 / 10000 : ℝ) * x) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx])
      have ht3_1 : Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2 ≤ 1 := by
        have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith only [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
        have hlt2 : (A_in + 2) ^ 2 * ((2 + x) ^ (2 * A_in) * Real.exp (-(2 / 10000 : ℝ) * x)) ≤ 1 := by
          have hCp_ge : (A_in + 2) ^ 2 ≤ C_p := by
            dsimp [C_p]
            have h1 : 0 ≤ (A_in + 2) ^ 2 := sq_nonneg _
            have h2 : 0 ≤ 4 * Real.exp (2 * C_B + C_hsh) * (A_in + 2) := by positivity
            have h3 : 0 ≤ 2 * Real.exp (C_B + C_hsh) := by positivity
            linarith only [h1, h2, h3]
          have hle1 : (A_in + 2) ^ 2 ≤ Real.sqrt 2 * C_p := by nlinarith only [hsq2, hCp_ge, sq_nonneg (A_in + 2)]
          have h0 : 0 ≤ (2 + x) ^ (2 * A_in) * Real.exp (-(2 / 10000 : ℝ) * x) := by positivity
          calc (A_in + 2) ^ 2 * ((2 + x) ^ (2 * A_in) * Real.exp (-(2 / 10000 : ℝ) * x))
              ≤ (Real.sqrt 2 * C_p) * ((2 + x) ^ (2 * A_in) * Real.exp (-(2 / 10000 : ℝ) * x)) :=
                mul_le_mul_of_nonneg_right hle1 h0
            _ ≤ 1 := by simpa [show -((2 / 10000 : ℝ)) * x = -(2 / 10000 : ℝ) * x by ring] using hlt.le
        have hex : Real.exp (-(95 / 10000 : ℝ) * x) ≤ Real.exp (-(2 / 10000 : ℝ) * x) := Real.exp_le_exp.mpr (by linarith only [hx])
        exact ht1.trans (by
          have := mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ (A_in + 2) ^ 2 * (2 + x) ^ (2 * A_in))
          linarith only [this, hlt2])
      have ht3 : (1 + Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2) *
          Real.exp (-(99 / 100 : ℝ) * x + C_B + C_hsh) * Real.exp (-150 * (x / 2)) ≤
          2 * Real.exp (C_B + C_hsh) * (2 + x) ^ (2 * A_in) * Real.exp (-(95 / 10000 : ℝ) * x) := by
        have h1 : (1 + Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2) *
            (Real.exp (-(99 / 100 : ℝ) * x + C_B + C_hsh) * Real.exp (-150 * (x / 2))) ≤
            2 * (Real.exp (C_B + C_hsh) * Real.exp (-(95 / 10000 : ℝ) * x)) :=
          mul_le_mul (by linarith only [ht3_1]) ht3_pre (by positivity) (by norm_num)
        have h2 : 2 * Real.exp (C_B + C_hsh) * Real.exp (-(95 / 10000 : ℝ) * x) ≤
            2 * Real.exp (C_B + C_hsh) * (2 + x) ^ (2 * A_in) * Real.exp (-(95 / 10000 : ℝ) * x) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge1 (by positivity : 0 ≤ 2 * Real.exp (C_B + C_hsh)))
            (Real.exp_pos (-(95 / 10000 : ℝ) * x)).le
          linarith only [this]
        linarith only [h1, h2]
      have hsum : Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2 +
          (4 * Real.exp (x / 100 + C_B)) * Real.exp (-(199 / 100 : ℝ) * x + C_B + C_hsh) * (A_in * (2 + x / 6) ^ A_in + 2) +
          (1 + Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2) *
            Real.exp (-(99 / 100 : ℝ) * x + C_B + C_hsh) * Real.exp (-150 * (x / 2)) ≤
          C_p * (2 + x) ^ (2 * A_in) * Real.exp (-(95 / 10000 : ℝ) * x) := by
        dsimp [C_p]; nlinarith only [ht1, ht2, ht3, hAin_pos, hge1, Real.exp_pos (-(95 / 10000 : ℝ) * x)]
      have hex : Real.exp (-(95 / 10000 : ℝ) * x) = Real.exp (-(2 / 10000 : ℝ) * x) * Real.exp (-(93 / 10000 : ℝ) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.sqrt 2 * _ ≤ Real.sqrt 2 * (C_p * (2 + x) ^ (2 * A_in) * Real.exp (-(95 / 10000 : ℝ) * x)) :=
            mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
        _ = (Real.sqrt 2 * C_p * ((2 + x) ^ (2 * A_in) * Real.exp (-(2 / 10000 : ℝ) * x))) *
              Real.exp (-(93 / 10000 : ℝ) * x) := by rw [hex]; ring
        _ ≤ 1 * Real.exp (-(93 / 10000 : ℝ) * x) :=
            mul_le_mul_of_nonneg_right (by simpa [show -((2 / 10000 : ℝ)) * x = -(2 / 10000 : ℝ) * x by ring] using hlt.le) (Real.exp_pos _).le
        _ = Real.exp (-(93 / 10000 : ℝ) * x) := one_mul _
    filter_upwards [eventually_ge_atTop (1000 * (C_B + 1)),
      eventually_ge_atTop (Real.log R_mv / (5 / 6 : ℝ) + 1),
      eventually_gt_atTop (Real.log R_mv / (2 * ((2 - lam) / 10000)) + 1),
      hx_Z1, hx_Z2, hxo_ev, hxi_ev, hx_dir] with x h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨h1, ?_, ?_, h4, h5, h6, h7, h8⟩
    · rw [← Real.exp_log (by linarith only [hRmv1] : 0 < R_mv)]
      exact Real.exp_le_exp.mpr (by
        have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 5 / 6)).mp (by linarith only [h2] : Real.log R_mv / (5 / 6 : ℝ) ≤ x)
        linarith only [this])
    · rw [← Real.exp_log (by linarith only [hRmv1] : 0 < R_mv)]
      exact Real.exp_lt_exp.mpr (by
        have hpos : 0 < 2 * ((2 - lam) / 10000) := by linarith only [hlam2]
        have := (div_lt_iff₀ hpos).mp (by linarith only [h3] : Real.log R_mv / (2 * ((2 - lam) / 10000)) < x)
        linarith only [this])

end

end SmallParameterStandardMap.R22.Step6
