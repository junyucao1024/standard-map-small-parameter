module

public import SmallParameterStandardMap.Rigidity.R09.Step2c3b1a_BlockConesAndSlopes

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2c3b1b): Uniform Middle-Segment Hyperbolic Lines & Contraction

Imports `Step2c3b1a_BlockConesAndSlopes` and pushes the block-level cone trapping, `7×` block
expansion, uniform block-endpoint angle `(3 * S.C)⁻¹`, and exponential slope convergence through
the `r ≤ S.n` single steps inside each block to prove `middle_segment_uniform_lines` for ALL
`0 ≤ j ≤ M * S.n` and ALL `M ≥ 1`:
1. Uniform angle lower bound `c_mid ≤ |det2 (unitU w_j) (unitS w_j)|` (supplying `c₀ = c_mid`
   at both endpoints `j = 0` and `j = M * S.n` for the past and future tail theorems).
2. Exponential stable & unstable line agreement with `p_tor` at rate `exp (-β_mid * min j (M*n - j))`.
3. Uniform forward-stable & backward-unstable contraction at rate `χ_mid = log 7 / S.n`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10

private lemma pushforward_unit_det_le {A : ℝ} {d : SineSchedule}
    {w p_tor : Fin d.period × RadianTorus} {k n r : ℕ} {K_n : ℝ}
    (hKn_pos : 0 < K_n)
    (hMw_bd : matNorm2 (cocycleStep A d w ((k * n : ℕ) : ℤ) ((k * n + r : ℕ) : ℤ)) ≤ K_n)
    (hMw_inv : matNorm2 (cocycleStep A d w ((k * n + r : ℕ) : ℤ) ((k * n : ℕ) : ℤ)) ≤ K_n)
    (hMp_inv : matNorm2 (cocycleStep A d p_tor r 0) ≤ K_n)
    {a_w a_p u_w u_p : ℝ × ℝ}
    (huw1 : norm2 u_w = 1) (hup1 : norm2 u_p = 1)
    (hcw : det2 (matApp (cocycleStep A d w ((k * n : ℕ) : ℤ) ((k * n + r : ℕ) : ℤ)) a_w) u_w = 0)
    (hcp : det2 (matApp (cocycleStep A d p_tor 0 r) a_p) u_p = 0)
    (haw_lo : 1 / 2 ≤ norm2 a_w) (hap_lo : 1 / 2 ≤ norm2 a_p) (hap_hi : norm2 a_p ≤ 3 / 2) :
    |det2 u_w u_p| ≤ 6 * K_n ^ 2 * norm2 (a_w - a_p) +
      6 * K_n * matNorm2 (cocycleStep A d w ((k * n : ℕ) : ℤ) ((k * n + r : ℕ) : ℤ) - cocycleStep A d p_tor 0 r) := by
  set Mw := cocycleStep A d w ((k * n : ℕ) : ℤ) ((k * n + r : ℕ) : ℤ)
  set Mp := cocycleStep A d p_tor 0 r
  have hvw_lo : (2 * K_n)⁻¹ ≤ norm2 (matApp Mw a_w) := by
    have h1 : matApp (cocycleStep A d w ((k * n + r : ℕ) : ℤ) ((k * n : ℕ) : ℤ)) (matApp Mw a_w) = a_w := by
      rw [← matApp_mul_eq', cocycleStep_comp, cocycleStep_self, matApp_one]
    have h2 : 1 / 2 ≤ K_n * norm2 (matApp Mw a_w) := by
      calc (1 / 2 : ℝ) ≤ norm2 a_w := haw_lo
        _ = norm2 (matApp (cocycleStep A d w ((k * n + r : ℕ) : ℤ) ((k * n : ℕ) : ℤ)) (matApp Mw a_w)) := by rw [h1]
        _ ≤ matNorm2 _ * norm2 (matApp Mw a_w) := norm2_matApp_le _ _
        _ ≤ K_n * norm2 (matApp Mw a_w) := mul_le_mul_of_nonneg_right hMw_inv (norm2_nonneg' _)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith only [h2]
  have hvp_lo : (2 * K_n)⁻¹ ≤ norm2 (matApp Mp a_p) := by
    have h1 : matApp (cocycleStep A d p_tor r 0) (matApp Mp a_p) = a_p := by
      rw [← matApp_mul_eq', cocycleStep_comp, cocycleStep_self, matApp_one]
    have h2 : 1 / 2 ≤ K_n * norm2 (matApp Mp a_p) := by
      calc (1 / 2 : ℝ) ≤ norm2 a_p := hap_lo
        _ = norm2 (matApp (cocycleStep A d p_tor r 0) (matApp Mp a_p)) := by rw [h1]
        _ ≤ matNorm2 _ * norm2 (matApp Mp a_p) := norm2_matApp_le _ _
        _ ≤ K_n * norm2 (matApp Mp a_p) := mul_le_mul_of_nonneg_right hMp_inv (norm2_nonneg' _)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith only [h2]
  have huw_ne : u_w ≠ 0 := fun h0 => by rw [h0] at huw1; simp [norm2, normSq2] at huw1
  have hup_ne : u_p ≠ 0 := fun h0 => by rw [h0] at hup1; simp [norm2, normSq2] at hup1
  obtain ⟨cw, hcw'⟩ := exists_smul_of_det2_zero huw_ne hcw
  obtain ⟨cp, hcp'⟩ := exists_smul_of_det2_zero hup_ne hcp
  have hnw : norm2 (matApp Mw a_w) = |cw| := by rw [hcw', norm2_smul', huw1, mul_one]
  have hnp : norm2 (matApp Mp a_p) = |cp| := by rw [hcp', norm2_smul', hup1, mul_one]
  have hvw_pos : 0 < norm2 (matApp Mw a_w) := lt_of_lt_of_le (by positivity) hvw_lo
  have hvp_pos : 0 < norm2 (matApp Mp a_p) := lt_of_lt_of_le (by positivity) hvp_lo
  have hcw_ne : |cw| ≠ 0 := by linarith only [hnw, hvw_pos]
  have hcp_ne : |cp| ≠ 0 := by linarith only [hnp, hvp_pos]
  have hdet_rew : |det2 u_w u_p| = |det2 (matApp Mw a_w) (matApp Mp a_p)| / (norm2 (matApp Mw a_w) * norm2 (matApp Mp a_p)) := by
    rw [hnw, hnp, hcw', hcp', show det2 (cw • u_w) (cp • u_p) = (cw * cp) * det2 u_w u_p by unfold det2; simp; ring,
      abs_mul, abs_mul]; field_simp [hcw_ne, hcp_ne]
  have hdiff_v : norm2 (matApp Mw a_w - matApp Mp a_p) ≤ K_n * norm2 (a_w - a_p) + (3 / 2 : ℝ) * matNorm2 (Mw - Mp) := by
    have hsp : matApp Mw a_w - matApp Mp a_p = matApp Mw (a_w - a_p) + matApp (Mw - Mp) a_p := by
      ext <;> simp [matApp, Matrix.sub_apply] <;> ring
    rw [hsp]
    refine (norm2_add_le' _ _).trans (add_le_add ?_ ?_)
    · exact (norm2_matApp_le _ _).trans (mul_le_mul_of_nonneg_right hMw_bd (norm2_nonneg' _))
    · exact (norm2_matApp_le _ _).trans ((mul_le_mul_of_nonneg_left hap_hi (matNorm2_nonneg _)).trans_eq (mul_comm _ _))
  have hdet_num : |det2 (matApp Mw a_w) (matApp Mp a_p)| ≤
      (K_n * norm2 (a_w - a_p) + (3 / 2 : ℝ) * matNorm2 (Mw - Mp)) * norm2 (matApp Mp a_p) := by
    rw [show det2 (matApp Mw a_w) (matApp Mp a_p) = det2 (matApp Mw a_w - matApp Mp a_p) (matApp Mp a_p) by unfold det2; simp; ring]
    exact (det2_le_norm2_mul _ _).trans (mul_le_mul_of_nonneg_right hdiff_v (norm2_nonneg' _))
  rw [hdet_rew]
  calc _ ≤ ((K_n * norm2 (a_w - a_p) + (3 / 2 : ℝ) * matNorm2 (Mw - Mp)) * norm2 (matApp Mp a_p)) /
        (norm2 (matApp Mw a_w) * norm2 (matApp Mp a_p)) := div_le_div_of_nonneg_right hdet_num (by positivity)
    _ = (K_n * norm2 (a_w - a_p) + (3 / 2 : ℝ) * matNorm2 (Mw - Mp)) / norm2 (matApp Mw a_w) :=
        mul_div_mul_right _ _ hvp_pos.ne'
    _ ≤ (K_n * norm2 (a_w - a_p) + (3 / 2 : ℝ) * matNorm2 (Mw - Mp)) / (2 * K_n)⁻¹ :=
        div_le_div_of_nonneg_left (by have := norm2_nonneg' (a_w - a_p); have := matNorm2_nonneg (Mw - Mp); positivity)
          (by positivity) hvw_lo
    _ = 2 * K_n ^ 2 * norm2 (a_w - a_p) + 3 * K_n * matNorm2 (Mw - Mp) := by field_simp [hKn_pos.ne']
    _ ≤ 6 * K_n ^ 2 * norm2 (a_w - a_p) + 6 * K_n * matNorm2 (Mw - Mp) := by
        have h1 := norm2_nonneg' (a_w - a_p); have h2 := matNorm2_nonneg (Mw - Mp)
        nlinarith only [h1, h2, hKn_pos]

private lemma norm2_unit_add_half_smul {e y : ℝ × ℝ} (he : norm2 e = 1) (hy : norm2 y = 1)
    {m : ℝ} (hm : |m| ≤ 1 / 2) :
    1 / 2 ≤ norm2 (e + m • y) ∧ norm2 (e + m • y) ≤ 3 / 2 := by
  refine ⟨?_, (norm2_add_le' _ _).trans (by rw [he, norm2_smul', hy, mul_one]; linarith only [hm])⟩
  have htri := norm2_add_le' (e + m • y) (-(m • y))
  rw [add_neg_cancel_right, he, show -(m • y) = (-m) • y by simp, norm2_smul', abs_neg, hy, mul_one] at htri
  linarith only [htri, hm]

private lemma middle_angle_lb {A : ℝ} {d : SineSchedule}
    {w : Fin d.period × RadianTorus} (hw_r : w ∈ scheduleRegSet A d)
    {M n : ℕ} (hn : 0 < n) {C K_n : ℝ} (hKn : 0 < K_n)
    (hcoc_bd : ∀ {l j : ℤ}, (j - l).natAbs ≤ n → matNorm2 (cocycleStep A d w l j) ≤ K_n)
    (hang_blk : ∀ k : ℕ, k ≤ M → (3 * C)⁻¹ ≤
      |det2 (unitU A d (orbitAt A d w ((k * n : ℕ) : ℤ))) (unitS A d (orbitAt A d w ((k * n : ℕ) : ℤ)))|)
    {j : ℕ} (hj : j ≤ M * n) :
    (3 * C * K_n ^ 2)⁻¹ ≤ |det2 (unitU A d (orbitAt A d w j)) (unitS A d (orbitAt A d w j))| := by
  set k := min (j / n) M
  have hk_le : k ≤ M := min_le_right _ _
  have hdist : ((j : ℤ) - ((k * n : ℕ) : ℤ)).natAbs ≤ n := by
    by_cases hlt : j / n < M
    · rw [show k = j / n from Nat.min_eq_left hlt.le]
      have hrem : j / n * n + j % n = j := by rw [mul_comm]; exact Nat.div_add_mod j n
      have hmod := Nat.mod_lt j hn
      have hsub : (j : ℤ) - ((j / n * n : ℕ) : ℤ) = ((j % n : ℕ) : ℤ) := by omega
      rw [hsub, Int.natAbs_natCast]; exact hmod.le
    · have heq : j = M * n := by
        have h1 : M * n ≤ j := (Nat.le_div_iff_mul_le hn).mp (not_lt.mp hlt); omega
      rw [show k = M from Nat.min_eq_right (not_lt.mp hlt), heq]; simp
  have hM_bd : matNorm2 (cocycleStep A d w ((k * n : ℕ) : ℤ) j) ≤ K_n := hcoc_bd hdist
  have hwk := scheduleRegSet_orbitAt hw_r ((k * n : ℕ) : ℤ)
  have hwj := scheduleRegSet_orbitAt hw_r j
  have hu_ne : unitU A d (orbitAt A d w j) ≠ 0 := fun h0 => by
    have := (unitU_unitS_spec hwj).1; rw [h0] at this; simp [norm2, normSq2] at this
  have hs_ne : unitS A d (orbitAt A d w j) ≠ 0 := fun h0 => by
    have := (unitU_unitS_spec hwj).2.1; rw [h0] at this; simp [norm2, normSq2] at this
  obtain ⟨cu, hcu⟩ := exists_smul_of_det2_zero hu_ne (cocycleStep_unitU_collinear hw_r ((k * n : ℕ) : ℤ) j)
  obtain ⟨cs, hcs⟩ := exists_smul_of_det2_zero hs_ne (cocycleStep_unitS_collinear hw_r ((k * n : ℕ) : ℤ) j)
  have hcu_bd : |cu| ≤ K_n := by
    have h1 : |cu| = norm2 (matApp (cocycleStep A d w ((k * n : ℕ) : ℤ) j) (unitU A d (orbitAt A d w ((k * n : ℕ) : ℤ)))) := by
      rw [hcu, norm2_smul', (unitU_unitS_spec hwj).1, mul_one]
    rw [h1]; exact (norm2_matApp_le _ _).trans (by rw [(unitU_unitS_spec hwk).1, mul_one]; exact hM_bd)
  have hcs_bd : |cs| ≤ K_n := by
    have h1 : |cs| = norm2 (matApp (cocycleStep A d w ((k * n : ℕ) : ℤ) j) (unitS A d (orbitAt A d w ((k * n : ℕ) : ℤ)))) := by
      rw [hcs, norm2_smul', (unitU_unitS_spec hwj).2.1, mul_one]
    rw [h1]; exact (norm2_matApp_le _ _).trans (by rw [(unitU_unitS_spec hwk).2.1, mul_one]; exact hM_bd)
  have hdet_eq : |det2 (unitU A d (orbitAt A d w ((k * n : ℕ) : ℤ))) (unitS A d (orbitAt A d w ((k * n : ℕ) : ℤ)))| =
      (|cu| * |cs|) * |det2 (unitU A d (orbitAt A d w j)) (unitS A d (orbitAt A d w j))| := by
    have h := det2_matApp_eq (cocycleStep A d w ((k * n : ℕ) : ℤ) j)
      (unitU A d (orbitAt A d w ((k * n : ℕ) : ℤ))) (unitS A d (orbitAt A d w ((k * n : ℕ) : ℤ)))
    rw [cocycleStep_det_one, one_mul, hcu, hcs] at h
    rw [← h, show det2 (cu • _) (cs • _) = (cu * cs) * det2 _ _ by unfold det2; simp; ring, abs_mul, abs_mul]
  have h1 := hang_blk k hk_le
  rw [hdet_eq] at h1
  have hprod : |cu| * |cs| ≤ K_n ^ 2 := by rw [sq]; exact mul_le_mul hcu_bd hcs_bd (abs_nonneg _) hKn.le
  have h2 : (3 * C)⁻¹ ≤ K_n ^ 2 * |det2 (unitU A d (orbitAt A d w j)) (unitS A d (orbitAt A d w j))| :=
    h1.trans (mul_le_mul_of_nonneg_right hprod (abs_nonneg _))
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg K_n))
  calc (3 * C * K_n ^ 2)⁻¹ = (K_n ^ 2)⁻¹ * (3 * C)⁻¹ := by rw [mul_inv, mul_comm]
    _ ≤ (K_n ^ 2)⁻¹ * (K_n ^ 2 * |det2 (unitU A d (orbitAt A d w j)) (unitS A d (orbitAt A d w j))|) := h3
    _ = |det2 (unitU A d (orbitAt A d w j)) (unitS A d (orbitAt A d w j))| := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hKn.ne'), one_mul]

private lemma middle_contraction {A : ℝ} {d : SineSchedule}
    {w : Fin d.period × RadianTorus} (hw_r : w ∈ scheduleRegSet A d)
    {E₀ Y₀ : ℝ × ℝ} {M n : ℕ} (hn : 0 < n) {C K_n : ℝ} (hC : 0 < C) (hKn : 0 < K_n)
    (hE1 : norm2 E₀ = 1) (hY1 : norm2 Y₀ = 1) (hdet0 : C⁻¹ ≤ |det2 E₀ Y₀|)
    (hcoc_bd : ∀ {l j : ℤ}, (j - l).natAbs ≤ n → matNorm2 (cocycleStep A d w l j) ≤ K_n)
    (hcone : ∀ k : ℕ, k ≤ M →
      let U_k := matApp (cocycleStep A d w 0 ((k * n : ℕ) : ℤ)) (unitU A d w)
      let S_k := matApp (cocycleStep A d w ((M * n : ℕ) : ℤ) ((k * n : ℕ) : ℤ))
        (unitS A d (orbitAt A d w ((M * n : ℕ) : ℤ)))
      |sCoord E₀ Y₀ U_k| ≤ (1 / 2 : ℝ) * |uCoord E₀ Y₀ U_k| ∧ 0 < |uCoord E₀ Y₀ U_k| ∧
      |uCoord E₀ Y₀ S_k| ≤ (1 / 2 : ℝ) * |sCoord E₀ Y₀ S_k| ∧ 0 < |sCoord E₀ Y₀ S_k|)
    (hexp : ∀ k : ℕ, k < M →
      let U_k := fun j => matApp (cocycleStep A d w 0 ((j * n : ℕ) : ℤ)) (unitU A d w)
      let S_k := fun j => matApp (cocycleStep A d w ((M * n : ℕ) : ℤ) ((j * n : ℕ) : ℤ))
        (unitS A d (orbitAt A d w ((M * n : ℕ) : ℤ)))
      7 * |uCoord E₀ Y₀ (U_k k)| ≤ |uCoord E₀ Y₀ (U_k (k + 1))| ∧
      7 * |sCoord E₀ Y₀ (S_k (k + 1))| ≤ |sCoord E₀ Y₀ (S_k k)|)
    {l k : ℕ} (hlk : l ≤ k) (hkM : k ≤ M * n) :
    let χ_mid : ℝ := Real.log 7 / (n : ℝ)
    let C_con : ℝ := 3 * C * K_n ^ 2 * 7 + 1
    norm2 (matApp (cocycleStep A d w l k) (unitS A d (orbitAt A d w l))) ≤
      C_con * Real.exp (-χ_mid * ((k - l : ℕ) : ℝ)) ∧
    norm2 (matApp (cocycleStep A d w k l) (unitU A d (orbitAt A d w k))) ≤
      C_con * Real.exp (-χ_mid * ((k - l : ℕ) : ℝ)) := by
  intro χ_mid C_con
  have hdet0_ne : det2 E₀ Y₀ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr hC) hdet0)
  have hinv_det : |det2 E₀ Y₀|⁻¹ ≤ C := by have := inv_anti₀ (inv_pos.mpr hC) hdet0; rwa [inv_inv] at this
  set U_k : ℕ → ℝ × ℝ := fun j => matApp (cocycleStep A d w 0 ((j * n : ℕ) : ℤ)) (unitU A d w)
  set S_k : ℕ → ℝ × ℝ := fun j => matApp (cocycleStep A d w ((M * n : ℕ) : ℤ) ((j * n : ℕ) : ℤ))
    (unitS A d (orbitAt A d w ((M * n : ℕ) : ℤ)))
  have hU_norm : ∀ m : ℕ, m ≤ M →
      C⁻¹ * |uCoord E₀ Y₀ (U_k m)| ≤ norm2 (U_k m) ∧ norm2 (U_k m) ≤ (3 / 2 : ℝ) * |uCoord E₀ Y₀ (U_k m)| := fun m hm => by
    have hck := (hcone m hm).1
    refine ⟨?_, ?_⟩
    · have h1 : |uCoord E₀ Y₀ (U_k m)| ≤ C * norm2 (U_k m) := by
        unfold uCoord; rw [abs_div, div_eq_inv_mul]
        calc |det2 E₀ Y₀|⁻¹ * |det2 (U_k m) Y₀| ≤ C * (norm2 (U_k m) * norm2 Y₀) :=
              mul_le_mul hinv_det (det2_le_norm2_mul _ _) (abs_nonneg _) hC.le
          _ = C * norm2 (U_k m) := by rw [hY1, mul_one]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at h2
    · conv_lhs => rw [frame_decomp hdet0_ne (U_k m)]
      refine (norm2_add_le' _ _).trans ?_
      rw [norm2_smul', norm2_smul', hE1, hY1, mul_one, mul_one]; linarith only [hck]
  have hS_norm : ∀ m : ℕ, m ≤ M →
      C⁻¹ * |sCoord E₀ Y₀ (S_k m)| ≤ norm2 (S_k m) ∧ norm2 (S_k m) ≤ (3 / 2 : ℝ) * |sCoord E₀ Y₀ (S_k m)| := fun m hm => by
    have hck := (hcone m hm).2.2.1
    refine ⟨?_, ?_⟩
    · have h1 : |sCoord E₀ Y₀ (S_k m)| ≤ C * norm2 (S_k m) := by
        unfold sCoord; rw [abs_div, div_eq_inv_mul]
        calc |det2 E₀ Y₀|⁻¹ * |det2 E₀ (S_k m)| ≤ C * (norm2 E₀ * norm2 (S_k m)) :=
              mul_le_mul hinv_det (det2_le_norm2_mul _ _) (abs_nonneg _) hC.le
          _ = C * norm2 (S_k m) := by rw [hE1, one_mul]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at h2
    · conv_lhs => rw [frame_decomp hdet0_ne (S_k m)]
      refine (norm2_add_le' _ _).trans ?_
      rw [norm2_smul', norm2_smul', hE1, hY1, mul_one, mul_one]; linarith only [hck]
  set kl := min (l / n) M
  set kk := min (k / n) M
  have hkl_le_kk : kl ≤ kk := min_le_min (Nat.div_le_div_right hlk) le_rfl
  have hkk_le : kk ≤ M := min_le_right _ _
  have hkl_le : kl ≤ M := hkl_le_kk.trans hkk_le
  have hdl : (((kl * n : ℕ) : ℤ) - (l : ℤ)).natAbs ≤ n := by
    by_cases hlt : l / n < M
    · rw [show kl = l / n from Nat.min_eq_left hlt.le]
      have hrem : l / n * n + l % n = l := by rw [mul_comm]; exact Nat.div_add_mod l n
      have hmod := Nat.mod_lt l hn; omega
    · have heq : l = M * n := by have := (Nat.le_div_iff_mul_le hn).mp (not_lt.mp hlt); omega
      rw [show kl = M from Nat.min_eq_right (not_lt.mp hlt), heq]; simp
  have hdk : ((k : ℤ) - ((kk * n : ℕ) : ℤ)).natAbs ≤ n := by
    by_cases hlt : k / n < M
    · rw [show kk = k / n from Nat.min_eq_left hlt.le]
      have hrem : k / n * n + k % n = k := by rw [mul_comm]; exact Nat.div_add_mod k n
      have hmod := Nat.mod_lt k hn; omega
    · have heq : k = M * n := by have := (Nat.le_div_iff_mul_le hn).mp (not_lt.mp hlt); omega
      rw [show kk = M from Nat.min_eq_right (not_lt.mp hlt), heq]; simp
  have hblk_pow_S : 7 ^ (kk - kl) * |sCoord E₀ Y₀ (S_k kk)| ≤ |sCoord E₀ Y₀ (S_k kl)| := by
    have hind : ∀ t : ℕ, kl + t ≤ M → 7 ^ t * |sCoord E₀ Y₀ (S_k (kl + t))| ≤ |sCoord E₀ Y₀ (S_k kl)| := fun t => by
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        calc 7 ^ (t + 1) * |sCoord E₀ Y₀ (S_k (kl + (t + 1)))|
            = 7 ^ t * (7 * |sCoord E₀ Y₀ (S_k (kl + t + 1))|) := by rw [← Nat.add_assoc]; ring
          _ ≤ 7 ^ t * |sCoord E₀ Y₀ (S_k (kl + t))| := mul_le_mul_of_nonneg_left (hexp (kl + t) (by omega)).2 (by positivity)
          _ ≤ |sCoord E₀ Y₀ (S_k kl)| := ih (by omega)
    simpa only [Nat.add_sub_of_le hkl_le_kk] using hind (kk - kl) (by omega)
  have hblk_pow_U : 7 ^ (kk - kl) * |uCoord E₀ Y₀ (U_k kl)| ≤ |uCoord E₀ Y₀ (U_k kk)| := by
    have hind : ∀ t : ℕ, kl + t ≤ M → 7 ^ t * |uCoord E₀ Y₀ (U_k kl)| ≤ |uCoord E₀ Y₀ (U_k (kl + t))| := fun t => by
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        calc 7 ^ (t + 1) * |uCoord E₀ Y₀ (U_k kl)|
            = 7 * (7 ^ t * |uCoord E₀ Y₀ (U_k kl)|) := by ring
          _ ≤ 7 * |uCoord E₀ Y₀ (U_k (kl + t))| := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
          _ ≤ |uCoord E₀ Y₀ (U_k (kl + t + 1))| := (hexp (kl + t) (by omega)).1
    simpa only [Nat.add_sub_of_le hkl_le_kk] using hind (kk - kl) (by omega)
  have hpow_exp : ((7 : ℝ) ^ (kk - kl))⁻¹ ≤ 7 * Real.exp (-χ_mid * ((k - l : ℕ) : ℝ)) := by
    have hkl_diff : k - l ≤ (kk - kl + 1) * n := by
      have h1 : k ≤ kk * n + n := by
        dsimp only [kk]; by_cases hlt : k / n < M
        · rw [Nat.min_eq_left hlt.le]
          have hrem : k / n * n + k % n = k := by rw [mul_comm]; exact Nat.div_add_mod k n
          have := Nat.mod_lt k hn; omega
        · rw [Nat.min_eq_right (not_lt.mp hlt)]; omega
      have h2 : kl * n ≤ l :=
        (Nat.mul_le_mul_right n (min_le_left _ _)).trans (Nat.div_mul_le_self l n)
      have h3 : kk * n + n - kl * n = (kk - kl + 1) * n := by
        rw [add_mul, one_mul, Nat.sub_mul]; have := Nat.mul_le_mul_right n hkl_le_kk; omega
      omega
    have h7eq : ((7 : ℝ) ^ (kk - kl))⁻¹ = Real.exp (-Real.log 7 * ((kk - kl : ℕ) : ℝ)) := by
      rw [show -Real.log 7 * ((kk - kl : ℕ) : ℝ) = -(((kk - kl : ℕ) : ℝ) * Real.log 7) by ring,
        Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have h7' : (7 : ℝ) = Real.exp (Real.log 7) := (Real.exp_log (by norm_num)).symm
    rw [h7eq]; conv_rhs => rw [h7', ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcast : ((k - l : ℕ) : ℝ) ≤ (((kk - kl : ℕ) : ℝ) + 1) * (n : ℝ) := by exact_mod_cast hkl_diff
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hχn : χ_mid * (n : ℝ) = Real.log 7 := div_mul_cancel₀ _ hnpos.ne'
    have hχpos : 0 < χ_mid := div_pos (Real.log_pos (by norm_num)) hnpos
    have hlog7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
    nlinarith only [hcast, hχn, hχpos, hlog7]
  constructor
  · have hstep1 := cocycleStep_unitS_norm_mul hw_r l ((kl * n : ℕ) : ℤ) ((kk * n : ℕ) : ℤ)
    have hstep2 := cocycleStep_unitS_norm_mul hw_r l ((kk * n : ℕ) : ℤ) k
    have hM1 : norm2 (matApp (cocycleStep A d w l ((kl * n : ℕ) : ℤ)) (unitS A d (orbitAt A d w l))) ≤ K_n :=
      (norm2_matApp_le _ _).trans (by rw [(unitU_unitS_spec (scheduleRegSet_orbitAt hw_r l)).2.1, mul_one]; exact hcoc_bd hdl)
    have hM3 : norm2 (matApp (cocycleStep A d w ((kk * n : ℕ) : ℤ) k) (unitS A d (orbitAt A d w ((kk * n : ℕ) : ℤ)))) ≤ K_n :=
      (norm2_matApp_le _ _).trans (by rw [(unitU_unitS_spec (scheduleRegSet_orbitAt hw_r ((kk * n : ℕ) : ℤ))).2.1, mul_one]; exact hcoc_bd hdk)
    have hM2 : norm2 (matApp (cocycleStep A d w ((kl * n : ℕ) : ℤ) ((kk * n : ℕ) : ℤ)) (unitS A d (orbitAt A d w ((kl * n : ℕ) : ℤ)))) ≤
        (3 / 2 : ℝ) * C * ((7 : ℝ) ^ (kk - kl))⁻¹ := by
      have hpos_kl : 0 < norm2 (S_k kl) := lt_of_lt_of_le (mul_pos (inv_pos.mpr hC) (hcone kl hkl_le).2.2.2) (hS_norm kl hkl_le).1
      have hmul := cocycleStep_unitS_norm_mul hw_r ((M * n : ℕ) : ℤ) ((kl * n : ℕ) : ℤ) ((kk * n : ℕ) : ℤ)
      have heq : norm2 (matApp (cocycleStep A d w ((kl * n : ℕ) : ℤ) ((kk * n : ℕ) : ℤ)) (unitS A d (orbitAt A d w ((kl * n : ℕ) : ℤ)))) =
          norm2 (S_k kk) / norm2 (S_k kl) := eq_div_of_mul_eq hpos_kl.ne' (by dsimp only [S_k]; linarith only [hmul])
      rw [heq]
      calc norm2 (S_k kk) / norm2 (S_k kl)
          ≤ ((3 / 2 : ℝ) * |sCoord E₀ Y₀ (S_k kk)|) / (C⁻¹ * |sCoord E₀ Y₀ (S_k kl)|) :=
            div_le_div₀ (by positivity) (hS_norm kk hkk_le).2 (mul_pos (inv_pos.mpr hC) (hcone kl hkl_le).2.2.2) (hS_norm kl hkl_le).1
        _ = (3 / 2 : ℝ) * C * (|sCoord E₀ Y₀ (S_k kk)| / |sCoord E₀ Y₀ (S_k kl)|) := by
            field_simp [hC.ne', (hcone kl hkl_le).2.2.2.ne']
        _ ≤ (3 / 2 : ℝ) * C * ((7 : ℝ) ^ (kk - kl))⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (hcone kl hkl_le).2.2.2]
            have h1 := mul_le_mul_of_nonneg_left hblk_pow_S (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (7 : ℝ) ^ (kk - kl)))
            rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (kk - kl) (by norm_num : (7 : ℝ) ≠ 0)), one_mul] at h1
            exact h1
    rw [hstep2, hstep1]
    calc _ ≤ (K_n * ((3 / 2 : ℝ) * C * ((7 : ℝ) ^ (kk - kl))⁻¹)) * K_n :=
          mul_le_mul (mul_le_mul hM1 hM2 (norm2_nonneg' _) hKn.le) hM3 (norm2_nonneg' _) (by positivity)
      _ = (3 / 2 : ℝ) * C * K_n ^ 2 * ((7 : ℝ) ^ (kk - kl))⁻¹ := by ring
      _ ≤ (3 / 2 : ℝ) * C * K_n ^ 2 * (7 * Real.exp (-χ_mid * ((k - l : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_exp (by positivity)
      _ ≤ C_con * Real.exp (-χ_mid * ((k - l : ℕ) : ℝ)) := by
          rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          dsimp only [C_con]; nlinarith only [hC, hKn]
  · have hstep1 := cocycleStep_unitU_norm_mul hw_r k ((kk * n : ℕ) : ℤ) ((kl * n : ℕ) : ℤ)
    have hstep2 := cocycleStep_unitU_norm_mul hw_r k ((kl * n : ℕ) : ℤ) l
    have hdk' : (((kk * n : ℕ) : ℤ) - (k : ℤ)).natAbs ≤ n := by rwa [← Int.natAbs_neg, neg_sub]
    have hdl' : ((l : ℤ) - ((kl * n : ℕ) : ℤ)).natAbs ≤ n := by rwa [← Int.natAbs_neg, neg_sub]
    have hM1 : norm2 (matApp (cocycleStep A d w k ((kk * n : ℕ) : ℤ)) (unitU A d (orbitAt A d w k))) ≤ K_n :=
      (norm2_matApp_le _ _).trans (by rw [(unitU_unitS_spec (scheduleRegSet_orbitAt hw_r k)).1, mul_one]; exact hcoc_bd hdk')
    have hM3 : norm2 (matApp (cocycleStep A d w ((kl * n : ℕ) : ℤ) l) (unitU A d (orbitAt A d w ((kl * n : ℕ) : ℤ)))) ≤ K_n :=
      (norm2_matApp_le _ _).trans (by rw [(unitU_unitS_spec (scheduleRegSet_orbitAt hw_r ((kl * n : ℕ) : ℤ))).1, mul_one]; exact hcoc_bd hdl')
    have hM2 : norm2 (matApp (cocycleStep A d w ((kk * n : ℕ) : ℤ) ((kl * n : ℕ) : ℤ)) (unitU A d (orbitAt A d w ((kk * n : ℕ) : ℤ)))) ≤
        (3 / 2 : ℝ) * C * ((7 : ℝ) ^ (kk - kl))⁻¹ := by
      have hpos_kk : 0 < norm2 (U_k kk) := lt_of_lt_of_le (mul_pos (inv_pos.mpr hC) (hcone kk hkk_le).2.1) (hU_norm kk hkk_le).1
      have hmul := cocycleStep_unitU_norm_mul hw_r 0 ((kk * n : ℕ) : ℤ) ((kl * n : ℕ) : ℤ)
      rw [orbitAt_zero] at hmul
      have heq : norm2 (matApp (cocycleStep A d w ((kk * n : ℕ) : ℤ) ((kl * n : ℕ) : ℤ)) (unitU A d (orbitAt A d w ((kk * n : ℕ) : ℤ)))) =
          norm2 (U_k kl) / norm2 (U_k kk) := eq_div_of_mul_eq hpos_kk.ne' (by dsimp only [U_k]; linarith only [hmul])
      rw [heq]
      calc norm2 (U_k kl) / norm2 (U_k kk)
          ≤ ((3 / 2 : ℝ) * |uCoord E₀ Y₀ (U_k kl)|) / (C⁻¹ * |uCoord E₀ Y₀ (U_k kk)|) :=
            div_le_div₀ (by positivity) (hU_norm kl hkl_le).2 (mul_pos (inv_pos.mpr hC) (hcone kk hkk_le).2.1) (hU_norm kk hkk_le).1
        _ = (3 / 2 : ℝ) * C * (|uCoord E₀ Y₀ (U_k kl)| / |uCoord E₀ Y₀ (U_k kk)|) := by
            field_simp [hC.ne', (hcone kk hkk_le).2.1.ne']
        _ ≤ (3 / 2 : ℝ) * C * ((7 : ℝ) ^ (kk - kl))⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (hcone kk hkk_le).2.1]
            have h1 := mul_le_mul_of_nonneg_left hblk_pow_U (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (7 : ℝ) ^ (kk - kl)))
            rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (kk - kl) (by norm_num : (7 : ℝ) ≠ 0)), one_mul] at h1
            exact h1
    rw [hstep2, hstep1]
    calc _ ≤ (K_n * ((3 / 2 : ℝ) * C * ((7 : ℝ) ^ (kk - kl))⁻¹)) * K_n :=
          mul_le_mul (mul_le_mul hM1 hM2 (norm2_nonneg' _) hKn.le) hM3 (norm2_nonneg' _) (by positivity)
      _ = (3 / 2 : ℝ) * C * K_n ^ 2 * ((7 : ℝ) ^ (kk - kl))⁻¹ := by ring
      _ ≤ (3 / 2 : ℝ) * C * K_n ^ 2 * (7 * Real.exp (-χ_mid * ((k - l : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_exp (by positivity)
      _ ≤ C_con * Real.exp (-χ_mid * ((k - l : ℕ) : ℝ)) := by
          rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          dsimp only [C_con]; nlinarith only [hC, hKn]

theorem middle_segment_uniform_lines {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} (S : RepeatedClosingSetup A d X N)
    (hsm : HasSmallArcEndpoints S)
    (hw_reg : ∀ M : ℕ, 1 ≤ M → (S.P.i₀, radianLiftProj (S.w_lift M)) ∈ scheduleRegSet A d) :
    let p_tor : Fin d.period × RadianTorus := (S.P.i₀, radianLiftProj S.p_lift)
    ∃ (c_mid C_mid β_mid C_con χ_mid : ℝ),
      0 < c_mid ∧ 0 < C_mid ∧ 0 < β_mid ∧ 0 < C_con ∧ 0 < χ_mid ∧
      ∀ M : ℕ, 1 ≤ M →
        let w : Fin d.period × RadianTorus := (S.P.i₀, radianLiftProj (S.w_lift M))
        (∀ j : ℕ, j ≤ M * S.n →
          c_mid ≤ |det2 (unitU A d (orbitAt A d w j)) (unitS A d (orbitAt A d w j))|) ∧
        (∀ j : ℕ, j ≤ M * S.n →
          |det2 (unitS A d (orbitAt A d w j)) (unitS A d (orbitAt A d p_tor j))| ≤
            C_mid * Real.exp (-β_mid * ((min j (M * S.n - j) : ℕ) : ℝ)) ∧
          |det2 (unitU A d (orbitAt A d w j)) (unitU A d (orbitAt A d p_tor j))| ≤
            C_mid * Real.exp (-β_mid * ((min j (M * S.n - j) : ℕ) : ℝ))) ∧
        (∀ l k : ℕ, l ≤ k → k ≤ M * S.n →
          norm2 (matApp (cocycleStep A d w l k) (unitS A d (orbitAt A d w l))) ≤
            C_con * Real.exp (-χ_mid * ((k - l : ℕ) : ℝ)) ∧
          norm2 (matApp (cocycleStep A d w k l) (unitU A d (orbitAt A d w k))) ≤
            C_con * Real.exp (-χ_mid * ((k - l : ℕ) : ℝ))) := by
  intro p_tor
  have hC_pos : 0 < S.C := lt_of_lt_of_le zero_lt_one S.hC
  have hE1 : norm2 S.E₀ = 1 := S.hTup0.1
  have hY1 : norm2 S.Y₀ = 1 := S.hTup0.2.1
  have hdet0_lo : S.C⁻¹ ≤ |det2 S.E₀ S.Y₀| := S.hTup0.2.2.1
  have hdet0_ne : det2 S.E₀ S.Y₀ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr hC_pos) hdet0_lo)
  have hn : 0 < S.n := by have := S.hn_pos; omega
  obtain ⟨hp_per, hp_reg, _⟩ := periodic_saddle_regular S
  obtain ⟨m_u_star, m_s_star, C_slope, β_blk, hmu_st_bd, hms_st_bd, hCsl_pos, hβblk_pos, hcol_u_st, hcol_s_st, hblks⟩ :=
    block_cones_and_slopes hA S hsm hw_reg
  obtain ⟨hCB_pos, hblk_diff⟩ := block_matrix_diff_le S
  set L₁ : ℝ := 4 + |A| * scheduleMaxK d
  have hL1_ge1 : 1 ≤ L₁ := by have := one_le_scheduleMaxK d; dsimp only [L₁]; nlinarith [abs_nonneg A]
  set K_n : ℝ := 2 * (4 * L₁) ^ S.n
  have hKn_pos : 0 < K_n := by positivity
  set C_B : ℝ := 2 * (S.n : ℝ) * L₁ ^ S.n * (|A| * scheduleMaxK d * S.C_sh) + 1
  set c_mid : ℝ := (3 * S.C * K_n ^ 2)⁻¹
  set β_mid : ℝ := min (β_blk / (S.n : ℝ)) S.β_sh
  have hβmid_pos : 0 < β_mid := lt_min (div_pos hβblk_pos (Nat.cast_pos.mpr hn)) S.hβ_sh
  set C_mid : ℝ := (6 * K_n ^ 2 * C_slope + 6 * K_n * C_B) * Real.exp (β_blk + S.β_sh * (S.n : ℝ)) + 1
  set χ_mid : ℝ := Real.log 7 / (S.n : ℝ)
  have hχmid_pos : 0 < χ_mid := div_pos (Real.log_pos (by norm_num)) (Nat.cast_pos.mpr hn)
  set C_con : ℝ := 3 * S.C * K_n ^ 2 * 7 + 1
  refine ⟨c_mid, C_mid, β_mid, C_con, χ_mid, by positivity, by positivity, hβmid_pos, by positivity, hχmid_pos, ?_⟩
  intro M hM w
  have hw_r := hw_reg M hM
  obtain ⟨hblk_k, hblk_exp⟩ := hblks M hM
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact middle_angle_lb hw_r hn hKn_pos (fun h => matNorm2_cocycleStep_le_pow A d w h)
      (fun k hk => (hblk_k k hk).2.2.2.2.1) hj
  · intro j hj
    set k := if j = M * S.n then M - 1 else j / S.n
    set r := j - k * S.n
    have hk_lt : k < M := by
      dsimp only [k]; split_ifs with h
      · omega
      · exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    have hr_le : r ≤ S.n := by
      dsimp only [r, k]; split_ifs with h
      · have : (M - 1) * S.n + S.n = M * S.n := by rw [← Nat.succ_mul, show (M - 1).succ = M by omega]
        omega
      · have hrem : j / S.n * S.n + j % S.n = j := by rw [mul_comm]; exact Nat.div_add_mod j S.n
        have := Nat.mod_lt j hn; omega
    have hj_eq : j = k * S.n + r := by
      dsimp only [r, k]; split_ifs with h
      · have : (M - 1) * S.n ≤ M * S.n := Nat.mul_le_mul_right S.n (Nat.sub_le M 1); omega
      · have := Nat.div_mul_le_self j S.n; omega
    have hMw_bd : matNorm2 (cocycleStep A d w ((k * S.n : ℕ) : ℤ) ((k * S.n + r : ℕ) : ℤ)) ≤ K_n :=
      matNorm2_cocycleStep_le_pow A d w (by rw [Nat.cast_add, add_sub_cancel_left]; simpa using hr_le)
    have hMw_inv : matNorm2 (cocycleStep A d w ((k * S.n + r : ℕ) : ℤ) ((k * S.n : ℕ) : ℤ)) ≤ K_n :=
      matNorm2_cocycleStep_le_pow A d w (by rw [Nat.cast_add, sub_add_cancel_left]; simpa using hr_le)
    have hMp_inv : matNorm2 (cocycleStep A d p_tor r 0) ≤ K_n :=
      matNorm2_cocycleStep_le_pow A d p_tor (by rw [zero_sub]; simpa using hr_le)
    have hM_diff := hblk_diff M hM k hk_lt r hr_le
    have hexp1 : Real.exp (-β_blk * ((min k (M - k) : ℕ) : ℝ)) ≤
        Real.exp β_blk * Real.exp (-β_mid * ((min j (M * S.n - j) : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hmin_le : min j (M * S.n - j) ≤ (min k (M - k) + 1) * S.n := by
        have h1 : j ≤ (k + 1) * S.n := by rw [hj_eq, Nat.succ_mul]; omega
        have h2 : M * S.n - j ≤ (M - k) * S.n := by
          have : k * S.n + (M - k) * S.n = M * S.n := by rw [← add_mul, Nat.add_sub_of_le hk_lt.le]
          omega
        rcases le_total k (M - k) with hle | hle
        · rw [Nat.min_eq_left hle]; exact (min_le_left _ _).trans h1
        · rw [Nat.min_eq_right hle]; exact (min_le_right _ _).trans (h2.trans (Nat.mul_le_mul_right S.n (Nat.le_succ _)))
      have hβ1 : β_mid * (S.n : ℝ) ≤ β_blk := by
        have := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp (min_le_left (β_blk / (S.n : ℝ)) S.β_sh)
        linarith only [this]
      have hcast : ((min j (M * S.n - j) : ℕ) : ℝ) ≤ (((min k (M - k) : ℕ) : ℝ) + 1) * (S.n : ℝ) := by exact_mod_cast hmin_le
      nlinarith only [hβ1, hcast, hβmid_pos, hβblk_pos]
    have hexp2 : Real.exp (-S.β_sh * ((min (k * S.n) ((M - 1 - k) * S.n) : ℕ) : ℝ)) ≤
        Real.exp (S.β_sh * (S.n : ℝ)) * Real.exp (-β_mid * ((min j (M * S.n - j) : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hmin_le : min j (M * S.n - j) ≤ min (k * S.n) ((M - 1 - k) * S.n) + S.n := by
        have h1 : j ≤ k * S.n + S.n := by omega
        have h2 : M * S.n - j ≤ (M - 1 - k) * S.n + S.n := by
          have : (M - 1 - k) * S.n + S.n + k * S.n = M * S.n := by
            rw [show (M - 1 - k) * S.n + S.n = (M - 1 - k + 1) * S.n by ring, ← add_mul,
              show M - 1 - k + 1 + k = M by omega]
          omega
        rcases le_total (k * S.n) ((M - 1 - k) * S.n) with hle | hle
        · rw [Nat.min_eq_left hle]; exact (min_le_left _ _).trans h1
        · rw [Nat.min_eq_right hle]; exact (min_le_right _ _).trans h2
      have hβ2 : β_mid ≤ S.β_sh := min_le_right _ _
      have hcast : ((min j (M * S.n - j) : ℕ) : ℝ) ≤ ((min (k * S.n) ((M - 1 - k) * S.n) : ℕ) : ℝ) + (S.n : ℝ) := by
        exact_mod_cast hmin_le
      nlinarith only [hβ2, hcast, S.hβ_sh, Nat.cast_nonneg (α := ℝ) (min j (M * S.n - j))]
    have hp_j_eq : orbitAt A d p_tor j = orbitAt A d p_tor r := by
      have hkn : ∀ m : ℕ, (scheduleMap A d)^[m * S.n] p_tor = p_tor := fun m => by
        induction m with
        | zero => simp
        | succ m' ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hp_per]
      rw [orbitAt_nat, orbitAt_nat, hj_eq, add_comm (k * S.n), Function.iterate_add_apply, hkn k]
    have hbk := hblk_k k hk_lt.le
    set U_k := matApp (cocycleStep A d w 0 ((k * S.n : ℕ) : ℤ)) (unitU A d w)
    set S_k := matApp (cocycleStep A d w ((M * S.n : ℕ) : ℤ) ((k * S.n : ℕ) : ℤ))
      (unitS A d (orbitAt A d w ((M * S.n : ℕ) : ℤ)))
    set mu_k := sCoord S.E₀ S.Y₀ U_k / uCoord S.E₀ S.Y₀ U_k
    set ms_k := uCoord S.E₀ S.Y₀ S_k / sCoord S.E₀ S.Y₀ S_k
    have hmuk_bd : |mu_k| ≤ 1 / 2 := by dsimp only [mu_k]; rw [abs_div, div_le_iff₀ hbk.2.1]; exact hbk.1
    have hmsk_bd : |ms_k| ≤ 1 / 2 := by dsimp only [ms_k]; rw [abs_div, div_le_iff₀ hbk.2.2.2.1]; exact hbk.2.2.1
    have hwj_r := scheduleRegSet_orbitAt hw_r j
    have hpj_r := scheduleRegSet_orbitAt hp_reg r
    have hcombine : ∀ {d_sl : ℝ}, d_sl ≤ C_slope * Real.exp (-β_blk * ((min k (M - k) : ℕ) : ℝ)) →
        6 * K_n ^ 2 * d_sl + 6 * K_n * matNorm2 (cocycleStep A d w ((k * S.n : ℕ) : ℤ) ((k * S.n + r : ℕ) : ℤ) -
          cocycleStep A d p_tor 0 r) ≤ C_mid * Real.exp (-β_mid * ((min j (M * S.n - j) : ℕ) : ℝ)) := fun {d_sl} hd_sl => by
      have h1 : 6 * K_n ^ 2 * d_sl ≤ (6 * K_n ^ 2 * C_slope * Real.exp β_blk) * Real.exp (-β_mid * ((min j (M * S.n - j) : ℕ) : ℝ)) := by
        calc _ ≤ 6 * K_n ^ 2 * (C_slope * Real.exp (-β_blk * ((min k (M - k) : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hd_sl (by positivity)
          _ ≤ 6 * K_n ^ 2 * (C_slope * (Real.exp β_blk * Real.exp (-β_mid * ((min j (M * S.n - j) : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 hCsl_pos.le) (by positivity)
          _ = _ := by ring
      have h2 : 6 * K_n * matNorm2 (cocycleStep A d w ((k * S.n : ℕ) : ℤ) ((k * S.n + r : ℕ) : ℤ) - cocycleStep A d p_tor 0 r) ≤
          (6 * K_n * C_B * Real.exp (S.β_sh * (S.n : ℝ))) * Real.exp (-β_mid * ((min j (M * S.n - j) : ℕ) : ℝ)) := by
        calc _ ≤ 6 * K_n * (C_B * Real.exp (-S.β_sh * ((min (k * S.n) ((M - 1 - k) * S.n) : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hM_diff (by positivity)
          _ ≤ 6 * K_n * (C_B * (Real.exp (S.β_sh * (S.n : ℝ)) * Real.exp (-β_mid * ((min j (M * S.n - j) : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 (show 0 ≤ C_B from hCB_pos.le)) (by positivity)
          _ = _ := by ring
      have he1 : Real.exp β_blk ≤ Real.exp (β_blk + S.β_sh * (S.n : ℝ)) :=
        Real.exp_le_exp.mpr (by have := S.hβ_sh; have := Nat.cast_nonneg (α := ℝ) S.n; nlinarith)
      have he2 : Real.exp (S.β_sh * (S.n : ℝ)) ≤ Real.exp (β_blk + S.β_sh * (S.n : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith only [hβblk_pos])
      refine (add_le_add h1 h2).trans ?_
      rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      have hA1 : 6 * K_n ^ 2 * C_slope * Real.exp β_blk ≤ 6 * K_n ^ 2 * C_slope * Real.exp (β_blk + S.β_sh * (S.n : ℝ)) :=
        mul_le_mul_of_nonneg_left he1 (by positivity)
      have hA2 : 6 * K_n * C_B * Real.exp (S.β_sh * (S.n : ℝ)) ≤ 6 * K_n * C_B * Real.exp (β_blk + S.β_sh * (S.n : ℝ)) :=
        mul_le_mul_of_nonneg_left he2 (by positivity)
      dsimp only [C_mid]; linarith only [hA1, hA2]
    have hdet_smul : ∀ (c : ℝ) (v₁ v₂ : ℝ × ℝ), det2 (c • v₁) v₂ = c * det2 v₁ v₂ := fun c v₁ v₂ => by
      unfold det2; simp; ring
    constructor
    · rw [hp_j_eq]
      have hcw : det2 (matApp (cocycleStep A d w ((k * S.n : ℕ) : ℤ) ((k * S.n + r : ℕ) : ℤ)) (ms_k • S.E₀ + S.Y₀))
          (unitS A d (orbitAt A d w j)) = 0 := by
        have hs_ne : sCoord S.E₀ S.Y₀ S_k ≠ 0 := abs_pos.mp hbk.2.2.2.1
        have hsp : ms_k • S.E₀ + S.Y₀ = (sCoord S.E₀ S.Y₀ S_k)⁻¹ • S_k := by
          conv_rhs => arg 2; rw [frame_decomp hdet0_ne S_k]
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
          dsimp only [ms_k]; rw [div_eq_inv_mul]
        have hcomp : matApp (cocycleStep A d w ((k * S.n : ℕ) : ℤ) ((k * S.n + r : ℕ) : ℤ)) S_k =
            matApp (cocycleStep A d w ((M * S.n : ℕ) : ℤ) j) (unitS A d (orbitAt A d w ((M * S.n : ℕ) : ℤ))) := by
          dsimp only [S_k]; rw [← matApp_mul_eq', cocycleStep_comp, ← hj_eq]
        rw [hsp, matApp_smul, hdet_smul, hcomp, cocycleStep_unitS_collinear hw_r ((M * S.n : ℕ) : ℤ) j, mul_zero]
      have hcp : det2 (matApp (cocycleStep A d p_tor 0 r) (m_s_star • S.E₀ + S.Y₀))
          (unitS A d (orbitAt A d p_tor r)) = 0 := by
        have hsp_ne : unitS A d p_tor ≠ 0 := fun h0 => by
          have := (unitU_unitS_spec hp_reg).2.1; rw [h0] at this; simp [norm2, normSq2] at this
        obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hsp_ne (by
          rw [show det2 (m_s_star • S.E₀ + S.Y₀) (unitS A d p_tor) = -det2 (unitS A d p_tor) (m_s_star • S.E₀ + S.Y₀) by unfold det2; ring,
            hcol_s_st, neg_zero])
        have hcol := cocycleStep_unitS_collinear hp_reg 0 r; rw [orbitAt_zero] at hcol
        rw [hc, matApp_smul, hdet_smul, hcol, mul_zero]
      have h1 := pushforward_unit_det_le hKn_pos hMw_bd hMw_inv hMp_inv
        (unitU_unitS_spec hwj_r).2.1 (unitU_unitS_spec hpj_r).2.1 hcw hcp
        (by rw [add_comm]; exact (norm2_unit_add_half_smul hY1 hE1 hmsk_bd).1)
        (by rw [add_comm]; exact (norm2_unit_add_half_smul hY1 hE1 hms_st_bd).1)
        (by rw [add_comm]; exact (norm2_unit_add_half_smul hY1 hE1 hms_st_bd).2)
      have hdiff_a : norm2 ((ms_k • S.E₀ + S.Y₀) - (m_s_star • S.E₀ + S.Y₀)) = |ms_k - m_s_star| := by
        rw [show (ms_k • S.E₀ + S.Y₀) - (m_s_star • S.E₀ + S.Y₀) = (ms_k - m_s_star) • S.E₀ by ext <;> simp <;> ring,
          norm2_smul', hE1, mul_one]
      rw [hdiff_a] at h1
      exact h1.trans (hcombine hbk.2.2.2.2.2.2)
    · rw [hp_j_eq]
      have hcw : det2 (matApp (cocycleStep A d w ((k * S.n : ℕ) : ℤ) ((k * S.n + r : ℕ) : ℤ)) (S.E₀ + mu_k • S.Y₀))
          (unitU A d (orbitAt A d w j)) = 0 := by
        have hu_ne : uCoord S.E₀ S.Y₀ U_k ≠ 0 := abs_pos.mp hbk.2.1
        have hsp : S.E₀ + mu_k • S.Y₀ = (uCoord S.E₀ S.Y₀ U_k)⁻¹ • U_k := by
          conv_rhs => arg 2; rw [frame_decomp hdet0_ne U_k]
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hu_ne, one_smul]
          dsimp only [mu_k]; rw [div_eq_inv_mul]
        have hcomp : matApp (cocycleStep A d w ((k * S.n : ℕ) : ℤ) ((k * S.n + r : ℕ) : ℤ)) U_k =
            matApp (cocycleStep A d w 0 j) (unitU A d w) := by
          dsimp only [U_k]; rw [← matApp_mul_eq', cocycleStep_comp, ← hj_eq]
        have hcol := cocycleStep_unitU_collinear hw_r 0 j; rw [orbitAt_zero] at hcol
        rw [hsp, matApp_smul, hdet_smul, hcomp, hcol, mul_zero]
      have hcp : det2 (matApp (cocycleStep A d p_tor 0 r) (S.E₀ + m_u_star • S.Y₀))
          (unitU A d (orbitAt A d p_tor r)) = 0 := by
        have hup_ne : unitU A d p_tor ≠ 0 := fun h0 => by
          have := (unitU_unitS_spec hp_reg).1; rw [h0] at this; simp [norm2, normSq2] at this
        obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hup_ne (by
          rw [show det2 (S.E₀ + m_u_star • S.Y₀) (unitU A d p_tor) = -det2 (unitU A d p_tor) (S.E₀ + m_u_star • S.Y₀) by unfold det2; ring,
            hcol_u_st, neg_zero])
        have hcol := cocycleStep_unitU_collinear hp_reg 0 r; rw [orbitAt_zero] at hcol
        rw [hc, matApp_smul, hdet_smul, hcol, mul_zero]
      have h1 := pushforward_unit_det_le hKn_pos hMw_bd hMw_inv hMp_inv
        (unitU_unitS_spec hwj_r).1 (unitU_unitS_spec hpj_r).1 hcw hcp
        (norm2_unit_add_half_smul hE1 hY1 hmuk_bd).1
        (norm2_unit_add_half_smul hE1 hY1 hmu_st_bd).1
        (norm2_unit_add_half_smul hE1 hY1 hmu_st_bd).2
      have hdiff_a : norm2 ((S.E₀ + mu_k • S.Y₀) - (S.E₀ + m_u_star • S.Y₀)) = |mu_k - m_u_star| := by
        rw [show (S.E₀ + mu_k • S.Y₀) - (S.E₀ + m_u_star • S.Y₀) = (mu_k - m_u_star) • S.Y₀ by ext <;> simp <;> ring,
          norm2_smul', hY1, mul_one]
      rw [hdiff_a] at h1
      exact h1.trans (hcombine hbk.2.2.2.2.2.1)
  · intro l k hlk hkM
    exact middle_contraction hw_r hn hC_pos hKn_pos hE1 hY1 hdet0_lo
      (fun h => matNorm2_cocycleStep_le_pow A d w h)
      (fun m hm => ⟨(hblk_k m hm).1, (hblk_k m hm).2.1, (hblk_k m hm).2.2.1, (hblk_k m hm).2.2.2.1⟩)
      hblk_exp hlk hkM

end SmallParameterStandardMap.Rigidity.R09
