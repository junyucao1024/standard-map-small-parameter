module

public import SmallParameterStandardMap.Rigidity.R09.Step2c1_BlockConesAndCoboundary
public import SmallParameterStandardMap.Rigidity.R09.Step2c3a1_MatrixAndRegular
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2c3a2): Periodic Saddle Regularity & Fixed-Slope Hyperbolicity

Proves `periodic_saddle_regular`: for any `S : RepeatedClosingSetup A d X N`, the periodic
closing point `p_tor = (S.P.i₀, radianLiftProj S.p_lift)` lies in `scheduleRegSet A d` with
invariant unstable and stable slopes `m_u, m_s ∈ [-1/2, 1/2]` in the `(S.E₀, S.Y₀)` frame,
and satisfies uniform periodic angle and exponential contraction/expansion bounds along
`orbitAt A d p_tor`.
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

private lemma exists_fixedPoint_Icc_half {f : ℝ → ℝ}
    (hmap : ∀ x : ℝ, |x| ≤ 1 / 2 → |f x| ≤ 1 / 2)
    (hlip : ∀ x y : ℝ, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → |f x - f y| ≤ (1 / 49 : ℝ) * |x - y|) :
    ∃ m : ℝ, |m| ≤ 1 / 2 ∧ f m = m := by
  let seq : ℕ → ℝ := fun k => f^[k] 0
  have hmem : ∀ k : ℕ, |seq k| ≤ 1 / 2 := fun k => by
    induction k with
    | zero => simp [seq]
    | succ k ih => rw [show seq (k + 1) = f (seq k) from Function.iterate_succ_apply' f k 0]; exact hmap _ ih
  have hstep : ∀ k : ℕ, dist (seq k) (seq (k + 1)) ≤ 1 * (1 / 49 : ℝ) ^ k := fun k => by
    induction k with
    | zero =>
      simp only [pow_zero, mul_one, Real.dist_eq, show seq 0 = 0 from rfl, zero_sub, abs_neg]
      exact (hmem 1).trans (by norm_num)
    | succ k ih =>
      rw [Real.dist_eq, show seq (k + 1) = f (seq k) from Function.iterate_succ_apply' f k 0,
        show seq (k + 2) = f (seq (k + 1)) from Function.iterate_succ_apply' f (k + 1) 0]
      calc |f (seq k) - f (seq (k + 1))|
          ≤ (1 / 49 : ℝ) * |seq k - seq (k + 1)| := hlip _ _ (hmem k) (hmem (k + 1))
        _ = (1 / 49 : ℝ) * dist (seq k) (seq (k + 1)) := by rw [Real.dist_eq]
        _ ≤ (1 / 49 : ℝ) * (1 * (1 / 49 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 1 * (1 / 49 : ℝ) ^ (k + 1) := by ring
  have hcauchy : CauchySeq seq := cauchySeq_of_le_geometric (1 / 49 : ℝ) 1 (by norm_num) hstep
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hm_bd : |m| ≤ 1 / 2 :=
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hm) (Eventually.of_forall hmem)
  have hfm : f m = m := by
    have hd0 : dist (f m) m ≤ 0 := by
      have h1 : Tendsto (fun k => (1 / 49 : ℝ) * dist (seq k) m + dist (seq (k + 1)) m) atTop (𝓝 0) := by
        have ht1 : Tendsto (fun k => (1 / 49 : ℝ) * dist (seq k) m) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hm)
        have ht2 : Tendsto (fun k => dist (seq (k + 1)) m) atTop (𝓝 0) :=
          (tendsto_iff_dist_tendsto_zero.mp hm).comp (tendsto_add_atTop_nat 1)
        simpa using ht1.add ht2
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds h1 fun k => ?_
      have htri := dist_triangle (f m) (seq (k + 1)) m
      have hlip_k : dist (f m) (seq (k + 1)) ≤ (1 / 49 : ℝ) * dist (seq k) m := by
        rw [Real.dist_eq, show seq (k + 1) = f (seq k) from Function.iterate_succ_apply' f k 0,
          dist_comm, Real.dist_eq]
        exact hlip m (seq k) hm_bd (hmem k)
      linarith only [htri, hlip_k]
    exact dist_eq_zero.mp (le_antisymm hd0 dist_nonneg)
  exact ⟨m, hm_bd, hfm⟩

/-- Uniform `matNorm2` bound on `cocycleStep A d w l j` over bounded step lengths `|j - l| ≤ N`. -/
lemma matNorm2_cocycleStep_le_pow (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus)
    {N : ℕ} {l j : ℤ} (hdist : (j - l).natAbs ≤ N) :
    matNorm2 (cocycleStep A d w l j) ≤ 2 * (4 * (4 + |A| * scheduleMaxK d)) ^ N := by
  set L₁ : ℝ := 4 * (4 + |A| * scheduleMaxK d)
  have hL1_ge1 : 1 ≤ L₁ := by have := one_le_scheduleMaxK d; dsimp only [L₁]; nlinarith [abs_nonneg A]
  have hgen : ∀ (m : ℕ),
      (∀ z, matNorm2 (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z m) ≤ 2 * L₁ ^ m) ∧
      (∀ z, matNorm2 (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z m) ≤ 2 * L₁ ^ m) := fun m => by
    induction m with
    | zero => simp [cocycleProdGen, matNorm2_one]
    | succ m ih =>
      constructor <;> intro z
      · simp only [cocycleProdGen]
        calc matNorm2 _ ≤ matNorm2 (scheduleDerivMat A d _) * matNorm2 _ := matNorm2_mul_le _ _
          _ ≤ L₁ * (2 * L₁ ^ m) := mul_le_mul ((matNorm2_scheduleDerivMat_le A d _).trans (by
                have := one_le_scheduleMaxK d; dsimp only [L₁]; nlinarith [abs_nonneg A]))
              (ih.1 z) (matNorm2_nonneg _) (by positivity)
          _ = 2 * L₁ ^ (m + 1) := by ring
      · simp only [cocycleProdGen]
        calc matNorm2 _ ≤ matNorm2 (scheduleInvDerivMat A d _) * matNorm2 _ := matNorm2_mul_le _ _
          _ ≤ L₁ * (2 * L₁ ^ m) := mul_le_mul (matNorm2_scheduleInvDerivMat_le A d _)
              (ih.2 z) (matNorm2_nonneg _) (by positivity)
          _ = 2 * L₁ ^ (m + 1) := by ring
  have hmono : ∀ m ≤ N, 2 * L₁ ^ m ≤ 2 * L₁ ^ N := fun m hm =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1_ge1 hm) zero_le_two
  unfold cocycleStep; split_ifs with h
  · have hle : (j - l).toNat ≤ N := by omega
    exact ((hgen _).1 _).trans (hmono _ hle)
  · have hle : (l - j).toNat ≤ N := by omega
    exact ((hgen _).2 _).trans (hmono _ hle)

/-- The closing periodic orbit `p_tor` is regular with unstable/stable fixed slopes in `[-1/2, 1/2]`. -/
theorem periodic_saddle_regular {A : ℝ} {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)} (S : RepeatedClosingSetup A d X N) :
    let p_tor := (S.P.i₀, radianLiftProj S.p_lift)
    (scheduleMap A d)^[S.n] p_tor = p_tor ∧
    p_tor ∈ scheduleRegSet A d ∧
    (∃ m_u m_s : ℝ, |m_u| ≤ 1 / 2 ∧ |m_s| ≤ 1 / 2 ∧
      det2 (unitU A d p_tor) (S.E₀ + m_u • S.Y₀) = 0 ∧
      det2 (unitS A d p_tor) (m_s • S.E₀ + S.Y₀) = 0) := by
  set p_tor := (S.P.i₀, radianLiftProj S.p_lift)
  have hper_map : (scheduleMap A d)^[S.n] p_tor = p_tor := by
    dsimp only [p_tor]
    rw [scheduleLiftIter_proj A d S.P.i₀ S.n S.p_lift, S.hp_per]
    refine Prod.ext (Fin.ext ?_) ?_
    · dsimp only; obtain ⟨q, hq⟩ := S.hn_per
      rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt S.P.i₀.isLt]
    · ext
      · dsimp only [radianLiftProj, Prod.fst_add]
        rw [QuotientAddGroup.eq]; refine ⟨-S.k_q, ?_⟩; simp only [zsmul_eq_mul, Int.cast_neg]; ring
      · dsimp only [radianLiftProj, Prod.snd_add]
        rw [QuotientAddGroup.eq]; refine ⟨-S.k_p, ?_⟩; simp only [zsmul_eq_mul, Int.cast_neg]; ring
  set M_p := scheduleLiftDerivIter A d S.P.i₀.val S.n S.p_lift
  have hMp_eq : cocycleStep A d p_tor 0 S.n = M_p := by
    simp only [cocycleStep, Int.natCast_nonneg, ↓reduceIte, sub_zero, Int.toNat_natCast, orbitAt_zero]
    exact (scheduleLiftDerivIter_eq_cocycleProdGen A d S.P.i₀ S.n S.p_lift).symm
  have hblk := block_cone_matrix_bounds S S.hp_star_box.1 S.hp_star_box.2
  rw [← S.hp_lift_def] at hblk
  set a11 := uCoord S.E₀ S.Y₀ (matApp M_p S.E₀)
  set a12 := uCoord S.E₀ S.Y₀ (matApp M_p S.Y₀)
  set a21 := sCoord S.E₀ S.Y₀ (matApp M_p S.E₀)
  set a22 := sCoord S.E₀ S.Y₀ (matApp M_p S.Y₀)
  obtain ⟨_, hdet, ha11, ha21, ha12, _⟩ := hblk
  obtain ⟨hfwd, hflip_u, hbwd, hflip_s⟩ := cone_step_expansion_and_slope hdet ha11 ha21 ha12
  have hdet0_ne : det2 S.E₀ S.Y₀ ≠ 0 := by
    have h1 := S.hTup0.2.2.1; have hC : 0 < S.C := by linarith only [S.hC]
    exact abs_pos.mp (lt_of_lt_of_le (by positivity) h1)
  have hME : matApp M_p S.E₀ = a11 • S.E₀ + a21 • S.Y₀ := frame_decomp hdet0_ne _
  have hMY : matApp M_p S.Y₀ = a12 • S.E₀ + a22 • S.Y₀ := frame_decomp hdet0_ne _
  obtain ⟨m_u, hmu_bd, hmu_fix⟩ := exists_fixedPoint_Icc_half
    (f := fun m => (a21 + a22 * m) / (a11 + a12 * m))
    (fun m hm => by
      obtain ⟨hexp, hcon⟩ := hfwd 1 m (by simpa using hm.trans (by norm_num))
      simp only [mul_one, abs_one] at hexp hcon
      have hpos : 0 < |a11 + a12 * m| := by linarith only [hexp]
      rw [abs_div, div_le_iff₀ hpos]; linarith only [hcon])
    hflip_u
  obtain ⟨m_s, hms_bd, hms_fix⟩ := exists_fixedPoint_Icc_half
    (f := fun m => (-a12 + a22 * m) / (a11 - a21 * m))
    (fun m hm => by
      obtain ⟨hexp, hcon⟩ := hbwd m 1 (by simpa using hm.trans (by norm_num))
      simp only [mul_one, abs_one] at hexp hcon
      have hpos : 0 < |a11 - a21 * m| := by linarith only [hexp]
      rw [abs_div, div_le_iff₀ hpos]
      have hneg : |-a12 + a22 * m| = |a22 * m - a12| := by ring_nf
      rw [hneg]; linarith only [hcon])
    hflip_s
  set v_u := S.E₀ + m_u • S.Y₀
  set v_s := m_s • S.E₀ + S.Y₀
  set lam_u := a11 + a12 * m_u
  set lam_s_inv := a11 - a21 * m_s
  have hlamu_ge : 7 ≤ |lam_u| := by
    simpa [lam_u] using (hfwd 1 m_u (by simpa using hmu_bd.trans (by norm_num))).1
  have hlams_ge : 7 ≤ |lam_s_inv| := by
    simpa [lam_s_inv] using (hbwd m_s 1 (by simpa using hms_bd.trans (by norm_num))).1
  have hlamu_ne : lam_u ≠ 0 := abs_pos.mp (by linarith only [hlamu_ge])
  have hlams_ne : lam_s_inv ≠ 0 := abs_pos.mp (by linarith only [hlams_ge])
  have heig_u : matApp M_p v_u = lam_u • v_u := by
    have h2 : a21 + a22 * m_u = lam_u * m_u := by
      have := (div_eq_iff hlamu_ne).mp hmu_fix; linarith only [this]
    dsimp only [v_u]; rw [matApp_add, matApp_smul, hME, hMY]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc (a11 * S.E₀.1 + a21 * S.Y₀.1) + m_u * (a12 * S.E₀.1 + a22 * S.Y₀.1)
          = (a11 + a12 * m_u) * S.E₀.1 + (a21 + a22 * m_u) * S.Y₀.1 := by ring
        _ = lam_u * (S.E₀.1 + m_u * S.Y₀.1) := by rw [h2]; dsimp only [lam_u]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc (a11 * S.E₀.2 + a21 * S.Y₀.2) + m_u * (a12 * S.E₀.2 + a22 * S.Y₀.2)
          = (a11 + a12 * m_u) * S.E₀.2 + (a21 + a22 * m_u) * S.Y₀.2 := by ring
        _ = lam_u * (S.E₀.2 + m_u * S.Y₀.2) := by rw [h2]; dsimp only [lam_u]; ring
  have heig_s : matApp M_p v_s = lam_s_inv⁻¹ • v_s := by
    have h2 : -a12 + a22 * m_s = lam_s_inv * m_s := by
      have := (div_eq_iff hlams_ne).mp hms_fix; linarith only [this]
    have ha_u : a11 * m_s + a12 = lam_s_inv⁻¹ * m_s := by
      rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hlams_ne]
      calc m_s = (a11 * a22 - a12 * a21) * m_s := by rw [hdet, one_mul]
        _ = a11 * (-a12 + a22 * m_s) + a12 * (a11 - a21 * m_s) := by ring
        _ = a11 * (lam_s_inv * m_s) + a12 * lam_s_inv := by rw [h2]
        _ = lam_s_inv * (a11 * m_s + a12) := by ring
    have ha_s : a21 * m_s + a22 = lam_s_inv⁻¹ := by
      have h1 : lam_s_inv * (a21 * m_s + a22) = 1 := by
        calc lam_s_inv * (a21 * m_s + a22)
            = (a11 * a22 - a12 * a21) + a21 * (lam_s_inv * m_s - (-a12 + a22 * m_s)) := by
              dsimp only [lam_s_inv]; ring
          _ = 1 := by rw [hdet, h2, sub_self, mul_zero, add_zero]
      exact eq_inv_of_mul_eq_one_right h1
    dsimp only [v_s]; rw [matApp_add, matApp_smul, hME, hMY]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc m_s * (a11 * S.E₀.1 + a21 * S.Y₀.1) + (a12 * S.E₀.1 + a22 * S.Y₀.1)
          = (a11 * m_s + a12) * S.E₀.1 + (a21 * m_s + a22) * S.Y₀.1 := by ring
        _ = lam_s_inv⁻¹ * (m_s * S.E₀.1 + S.Y₀.1) := by rw [ha_u, ha_s]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc m_s * (a11 * S.E₀.2 + a21 * S.Y₀.2) + (a12 * S.E₀.2 + a22 * S.Y₀.2)
          = (a11 * m_s + a12) * S.E₀.2 + (a21 * m_s + a22) * S.Y₀.2 := by ring
        _ = lam_s_inv⁻¹ * (m_s * S.E₀.2 + S.Y₀.2) := by rw [ha_u, ha_s]; ring
  have hdet_vs : det2 v_u v_s ≠ 0 := by
    have hprod : det2 v_u v_s = (1 - m_u * m_s) * det2 S.E₀ S.Y₀ := by
      dsimp only [v_u, v_s]; unfold det2; simp; ring
    have h1m : 1 - m_u * m_s ≠ 0 := by
      have : |m_u * m_s| ≤ 1 / 4 := by
        rw [abs_mul]; exact (mul_le_mul hmu_bd hms_bd (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      linarith only [(abs_le.mp this).2]
    rw [hprod]; exact mul_ne_zero h1m hdet0_ne
  have hlam_eq : lam_u = lam_s_inv := by
    have h1 := det2_matApp_eq M_p v_u v_s
    have hdetMp : M_p.det = 1 := by rw [← hMp_eq]; exact cocycleStep_det_one A d p_tor 0 S.n
    rw [hdetMp, one_mul, heig_u, heig_s, show det2 (lam_u • v_u) (lam_s_inv⁻¹ • v_s) =
      (lam_u * lam_s_inv⁻¹) * det2 v_u v_s by unfold det2; simp; ring] at h1
    have hmul : lam_u * lam_s_inv⁻¹ = 1 := mul_right_cancel₀ hdet_vs (by linarith only [h1])
    calc lam_u = lam_u * (lam_s_inv⁻¹ * lam_s_inv) := by rw [inv_mul_cancel₀ hlams_ne, mul_one]
      _ = (lam_u * lam_s_inv⁻¹) * lam_s_inv := by rw [mul_assoc]
      _ = lam_s_inv := by rw [hmul, one_mul]
  set χ_p : ℝ := Real.log |lam_u| / (S.n : ℝ)
  have hχp_pos : 0 < χ_p := div_pos (Real.log_pos (by linarith only [hlamu_ge]))
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one S.hn_pos))
  have hMp_pow : ∀ k : ℕ, cocycleStep A d p_tor 0 ((k * S.n : ℕ) : ℤ) = M_p ^ k := fun k => by
    induction k with
    | zero => simp [cocycleStep_self]
    | succ k ih =>
      rw [show (((k + 1) * S.n : ℕ) : ℤ) = ((k * S.n : ℕ) : ℤ) + (S.n : ℤ) by push_cast; ring,
        ← cocycleStep_comp A d p_tor 0 ((k * S.n : ℕ) : ℤ) _, ih, pow_succ']
      congr 1
      have horb : orbitAt A d p_tor ((k * S.n : ℕ) : ℤ) = p_tor := by
        rw [orbitAt_nat, mul_comm, Function.iterate_mul]; exact Function.IsFixedPt.iterate hper_map k
      have hsh : cocycleStep A d p_tor ((k * S.n : ℕ) : ℤ) (((k * S.n : ℕ) : ℤ) + (S.n : ℤ)) =
          cocycleStep A d (orbitAt A d p_tor ((k * S.n : ℕ) : ℤ)) 0 (S.n : ℤ) := by
        rw [cocycleStep_shift, add_zero]
      rw [hsh, horb, hMp_eq]
  have hpow_u : ∀ k : ℕ, matApp (cocycleStep A d p_tor 0 ((k * S.n : ℕ) : ℤ)) v_u = lam_u ^ k • v_u := fun k => by
    rw [hMp_pow]; induction k with
    | zero => simp [matApp_one]
    | succ k ih => rw [pow_succ', matApp_mul_eq', ih, matApp_smul, heig_u, smul_smul, ← pow_succ]
  have hpow_s : ∀ k : ℕ, matApp (cocycleStep A d p_tor 0 ((k * S.n : ℕ) : ℤ)) v_s = lam_u⁻¹ ^ k • v_s := fun k => by
    rw [hMp_pow]; induction k with
    | zero => simp [matApp_one]
    | succ k ih =>
      rw [pow_succ', matApp_mul_eq', ih, matApp_smul, heig_s, ← hlam_eq, smul_smul, ← pow_succ]
  have hMp_pow_neg : ∀ k : ℕ,
      matApp (cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ))) v_u = lam_u⁻¹ ^ k • v_u ∧
      matApp (cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ))) v_s = lam_u ^ k • v_s := fun k => by
    have hsh2 : cocycleStep A d p_tor ((k * S.n : ℕ) : ℤ) 0 =
        cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ)) := by
      have := cocycleStep_shift A d p_tor ((k * S.n : ℕ) : ℤ) 0 (-((k * S.n : ℕ) : ℤ))
      have ho : orbitAt A d p_tor ((k * S.n : ℕ) : ℤ) = p_tor := by
        rw [orbitAt_nat, mul_comm, Function.iterate_mul]; exact Function.IsFixedPt.iterate hper_map k
      rw [ho, add_zero, add_neg_cancel] at this; exact this.symm
    have hinv_cancel : cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ)) *
        cocycleStep A d p_tor 0 ((k * S.n : ℕ) : ℤ) = 1 := by
      rw [← hsh2, cocycleStep_comp, cocycleStep_self]
    constructor
    · calc matApp (cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ))) v_u
          = lam_u⁻¹ ^ k • matApp (cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ)))
              (matApp (cocycleStep A d p_tor 0 ((k * S.n : ℕ) : ℤ)) v_u) := by
              rw [hpow_u k, matApp_smul, smul_smul, ← mul_pow, inv_mul_cancel₀ hlamu_ne, one_pow, one_smul]
        _ = lam_u⁻¹ ^ k • v_u := by rw [← matApp_mul_eq', hinv_cancel, matApp_one]
    · calc matApp (cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ))) v_s
          = lam_u ^ k • matApp (cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ)))
              (matApp (cocycleStep A d p_tor 0 ((k * S.n : ℕ) : ℤ)) v_s) := by
              rw [hpow_s k, matApp_smul, smul_smul, ← mul_pow, mul_inv_cancel₀ hlamu_ne, one_pow, one_smul]
        _ = lam_u ^ k • v_s := by rw [← matApp_mul_eq', hinv_cancel, matApp_one]
  set K_step : ℝ := 2 * (4 * (4 + |A| * scheduleMaxK d)) ^ S.n
  have hK1 : 1 ≤ K_step := by
    have hL1 : 1 ≤ 4 * (4 + |A| * scheduleMaxK d) := by
      have := one_le_scheduleMaxK d; nlinarith [abs_nonneg A]
    dsimp only [K_step]; nlinarith [one_le_pow₀ hL1 (n := S.n)]
  have hbd_fwd : ∀ (x : ℝ × ℝ) (k r : ℕ), r < S.n →
      K_step⁻¹ * norm2 (matApp (cocycleStep A d p_tor 0 ((k * S.n : ℕ) : ℤ)) x) ≤
        norm2 (matApp (cocycleStep A d p_tor 0 (((k * S.n + r : ℕ) : ℤ))) x) ∧
      norm2 (matApp (cocycleStep A d p_tor 0 (((k * S.n + r : ℕ) : ℤ))) x) ≤
        K_step * norm2 (matApp (cocycleStep A d p_tor 0 ((k * S.n : ℕ) : ℤ)) x) := fun x k r hr => by
    have h1 : matApp (cocycleStep A d p_tor 0 (((k * S.n + r : ℕ) : ℤ))) x =
        matApp (cocycleStep A d p_tor ((k * S.n : ℕ) : ℤ) (((k * S.n + r : ℕ) : ℤ)))
          (matApp (cocycleStep A d p_tor 0 ((k * S.n : ℕ) : ℤ)) x) := by
      rw [← matApp_mul_eq', cocycleStep_comp]
    have h2 : matApp (cocycleStep A d p_tor 0 ((k * S.n : ℕ) : ℤ)) x =
        matApp (cocycleStep A d p_tor (((k * S.n + r : ℕ) : ℤ)) ((k * S.n : ℕ) : ℤ))
          (matApp (cocycleStep A d p_tor 0 (((k * S.n + r : ℕ) : ℤ))) x) := by
      rw [← matApp_mul_eq', cocycleStep_comp]
    have hhi := (norm2_matApp_le (cocycleStep A d p_tor ((k * S.n : ℕ) : ℤ) (((k * S.n + r : ℕ) : ℤ)))
      (matApp (cocycleStep A d p_tor 0 ((k * S.n : ℕ) : ℤ)) x)).trans (mul_le_mul_of_nonneg_right
      (matNorm2_cocycleStep_le_pow A d p_tor (N := S.n) (l := ((k * S.n : ℕ) : ℤ))
        (j := (((k * S.n + r : ℕ) : ℤ))) (by omega)) (norm2_nonneg' _))
    have hlo' := (norm2_matApp_le (cocycleStep A d p_tor (((k * S.n + r : ℕ) : ℤ)) ((k * S.n : ℕ) : ℤ))
      (matApp (cocycleStep A d p_tor 0 (((k * S.n + r : ℕ) : ℤ))) x)).trans (mul_le_mul_of_nonneg_right
      (matNorm2_cocycleStep_le_pow A d p_tor (N := S.n) (l := (((k * S.n + r : ℕ) : ℤ)))
        (j := ((k * S.n : ℕ) : ℤ)) (by omega)) (norm2_nonneg' _))
    rw [← h1] at hhi; rw [← h2] at hlo'
    exact ⟨(inv_mul_le_iff₀ (by linarith only [hK1])).mpr hlo', hhi⟩
  have hbd_bwd : ∀ (x : ℝ × ℝ) (k r : ℕ), r < S.n →
      K_step⁻¹ * norm2 (matApp (cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ))) x) ≤
        norm2 (matApp (cocycleStep A d p_tor 0 (-(((k * S.n + r : ℕ) : ℤ)))) x) ∧
      norm2 (matApp (cocycleStep A d p_tor 0 (-(((k * S.n + r : ℕ) : ℤ)))) x) ≤
        K_step * norm2 (matApp (cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ))) x) := fun x k r hr => by
    have h1 : matApp (cocycleStep A d p_tor 0 (-(((k * S.n + r : ℕ) : ℤ)))) x =
        matApp (cocycleStep A d p_tor (-((k * S.n : ℕ) : ℤ)) (-(((k * S.n + r : ℕ) : ℤ))))
          (matApp (cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ))) x) := by
      rw [← matApp_mul_eq', cocycleStep_comp]
    have h2 : matApp (cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ))) x =
        matApp (cocycleStep A d p_tor (-(((k * S.n + r : ℕ) : ℤ))) (-((k * S.n : ℕ) : ℤ)))
          (matApp (cocycleStep A d p_tor 0 (-(((k * S.n + r : ℕ) : ℤ)))) x) := by
      rw [← matApp_mul_eq', cocycleStep_comp]
    have hhi := (norm2_matApp_le (cocycleStep A d p_tor (-((k * S.n : ℕ) : ℤ)) (-(((k * S.n + r : ℕ) : ℤ))))
      (matApp (cocycleStep A d p_tor 0 (-((k * S.n : ℕ) : ℤ))) x)).trans (mul_le_mul_of_nonneg_right
      (matNorm2_cocycleStep_le_pow A d p_tor (N := S.n) (l := -((k * S.n : ℕ) : ℤ))
        (j := -(((k * S.n + r : ℕ) : ℤ))) (by omega)) (norm2_nonneg' _))
    have hlo' := (norm2_matApp_le (cocycleStep A d p_tor (-(((k * S.n + r : ℕ) : ℤ))) (-((k * S.n : ℕ) : ℤ)))
      (matApp (cocycleStep A d p_tor 0 (-(((k * S.n + r : ℕ) : ℤ)))) x)).trans (mul_le_mul_of_nonneg_right
      (matNorm2_cocycleStep_le_pow A d p_tor (N := S.n) (l := -(((k * S.n + r : ℕ) : ℤ)))
        (j := -((k * S.n : ℕ) : ℤ)) (by omega)) (norm2_nonneg' _))
    rw [← h1] at hhi; rw [← h2] at hlo'
    exact ⟨(inv_mul_le_iff₀ (by linarith only [hK1])).mpr hlo', hhi⟩
  have hlim_eig : ∀ (F_coc : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) (lam : ℝ),
      v ≠ 0 → lam ≠ 0 →
      (∀ k : ℕ, matApp (F_coc (k * S.n)) v = lam ^ k • v) →
      (∀ (k r : ℕ), r < S.n →
        K_step⁻¹ * norm2 (matApp (F_coc (k * S.n)) v) ≤ norm2 (matApp (F_coc (k * S.n + r)) v) ∧
        norm2 (matApp (F_coc (k * S.n + r)) v) ≤ K_step * norm2 (matApp (F_coc (k * S.n)) v)) →
      Tendsto (fun m : ℕ => Real.log (norm2 (matApp (F_coc m) v)) / (m : ℝ))
        atTop (𝓝 (Real.log |lam| / (S.n : ℝ))) := by
    intro F_coc v lam hv hlam hpow hstep_bd
    have hnv : 0 < norm2 v := lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm (mt (norm2_eq_zero_iff' _).mp hv))
    have hn_pos : 0 < S.n := Nat.lt_of_lt_of_le Nat.zero_lt_one S.hn_pos
    have hK_pos : 0 < K_step := by linarith only [hK1]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun m : ℕ => (Real.log K_step + |Real.log (norm2 v)| + |(Real.log |lam|)|) / (m : ℝ))
      ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    rw [Real.norm_eq_abs]
    set k := m / S.n; set r := m % S.n
    have hm_eq : m = k * S.n + r := by dsimp only [k, r]; rw [mul_comm, Nat.div_add_mod]
    have hr_lt : r < S.n := Nat.mod_lt m hn_pos
    obtain ⟨hlo, hhi⟩ := hstep_bd k r hr_lt
    rw [← hm_eq, hpow k, norm2_smul', abs_pow] at hlo hhi
    have hpos_m : 0 < norm2 (matApp (F_coc m) v) :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr hK_pos) (mul_pos (pow_pos (abs_pos.mpr hlam) k) hnv)) hlo
    have hlog_lo : -Real.log K_step + (k : ℝ) * Real.log |lam| + Real.log (norm2 v) ≤
        Real.log (norm2 (matApp (F_coc m) v)) := by
      have := Real.log_le_log (mul_pos (inv_pos.mpr hK_pos) (mul_pos (pow_pos (abs_pos.mpr hlam) k) hnv)) hlo
      rw [Real.log_mul (inv_ne_zero hK_pos.ne') (mul_ne_zero (pow_ne_zero k (abs_pos.mpr hlam).ne') hnv.ne'),
        Real.log_inv, Real.log_mul (pow_ne_zero k (abs_pos.mpr hlam).ne') hnv.ne', Real.log_pow] at this
      linarith only [this]
    have hlog_hi : Real.log (norm2 (matApp (F_coc m) v)) ≤
        Real.log K_step + (k : ℝ) * Real.log |lam| + Real.log (norm2 v) := by
      have := Real.log_le_log hpos_m hhi
      rw [Real.log_mul hK_pos.ne' (mul_ne_zero (pow_ne_zero k (abs_pos.mpr hlam).ne') hnv.ne'),
        Real.log_mul (pow_ne_zero k (abs_pos.mpr hlam).ne') hnv.ne', Real.log_pow] at this
      linarith only [this]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos' : (0 : ℝ) < (S.n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hr_bd : |(k : ℝ) - (m : ℝ) / (S.n : ℝ)| ≤ 1 := by
      have hm_r : (m : ℝ) = (k : ℝ) * (S.n : ℝ) + (r : ℝ) := by exact_mod_cast hm_eq
      have hdiff : (k : ℝ) - (m : ℝ) / (S.n : ℝ) = -((r : ℝ) / (S.n : ℝ)) := by
        rw [hm_r]; field_simp [hn_pos'.ne']; ring
      rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg r) hn_pos'.le), div_le_one hn_pos']
      exact_mod_cast hr_lt.le
    have hdiff_bd : |Real.log (norm2 (matApp (F_coc m) v)) - (m : ℝ) * (Real.log |lam| / (S.n : ℝ))| ≤
        Real.log K_step + |Real.log (norm2 v)| + |(Real.log |lam|)| := by
      have hsp : Real.log (norm2 (matApp (F_coc m) v)) - (m : ℝ) * (Real.log |lam| / (S.n : ℝ)) =
          (Real.log (norm2 (matApp (F_coc m) v)) - (k : ℝ) * Real.log |lam| - Real.log (norm2 v)) +
          Real.log (norm2 v) + ((k : ℝ) - (m : ℝ) / (S.n : ℝ)) * Real.log |lam| := by ring
      rw [hsp]
      have h1 : |Real.log (norm2 (matApp (F_coc m) v)) - (k : ℝ) * Real.log |lam| - Real.log (norm2 v)| ≤
          Real.log K_step := abs_le.mpr ⟨by linarith only [hlog_lo], by linarith only [hlog_hi]⟩
      have h3 : |(((k : ℝ) - (m : ℝ) / (S.n : ℝ)) * Real.log |lam|)| ≤ |(Real.log |lam|)| := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hr_bd (abs_nonneg _)).trans_eq (one_mul _)
      exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h3).trans (by linarith only [h1]))
    have heq : Real.log (norm2 (matApp (F_coc m) v)) / (m : ℝ) - Real.log |lam| / (S.n : ℝ) =
        (Real.log (norm2 (matApp (F_coc m) v)) - (m : ℝ) * (Real.log |lam| / (S.n : ℝ))) / (m : ℝ) := by
      field_simp [hm_pos.ne']
    rw [heq, Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos hm_pos]
    exact div_le_div_of_nonneg_right hdiff_bd hm_pos.le
  have hvu_ne : v_u ≠ 0 := fun h0 => hdet_vs (by rw [h0]; simp [det2])
  have hvs_ne : v_s ≠ 0 := fun h0 => hdet_vs (by rw [h0]; simp [det2])
  have hreg_p : IsScheduleRegular A d p_tor v_u v_s χ_p := by
    have hlog_inv : Real.log |lam_u⁻¹| / (S.n : ℝ) = -χ_p := by rw [abs_inv, Real.log_inv, neg_div]
    refine ⟨hχp_pos, hdet_vs, ?_, ?_, ?_, ?_⟩
    · have h := hlim_eig (fun m => cocycleStep A d p_tor 0 m) v_u lam_u hvu_ne hlamu_ne hpow_u (hbd_fwd v_u)
      simpa only [cocycleStep, Int.natCast_nonneg, ↓reduceIte, sub_zero, Int.toNat_natCast, orbitAt_zero] using h
    · rw [← hlog_inv]
      have h := hlim_eig (fun m => cocycleStep A d p_tor 0 m) v_s lam_u⁻¹ hvs_ne (inv_ne_zero hlamu_ne) hpow_s (hbd_fwd v_s)
      simpa only [cocycleStep, Int.natCast_nonneg, ↓reduceIte, sub_zero, Int.toNat_natCast, orbitAt_zero] using h
    · rw [← hlog_inv]
      refine (hlim_eig (fun m => cocycleStep A d p_tor 0 (-(m : ℤ))) v_u lam_u⁻¹ hvu_ne (inv_ne_zero hlamu_ne)
        (fun k => (hMp_pow_neg k).1) (hbd_bwd v_u)).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm0 : m ≠ 0 := by omega
      simp [cocycleStep, hm0, orbitAt_zero]
    · refine (hlim_eig (fun m => cocycleStep A d p_tor 0 (-(m : ℤ))) v_s lam_u hvs_ne hlamu_ne
        (fun k => (hMp_pow_neg k).2) (hbd_bwd v_s)).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm0 : m ≠ 0 := by omega
      simp [cocycleStep, hm0, orbitAt_zero]
  have hp_reg : p_tor ∈ scheduleRegSet A d := ⟨v_u, v_s, χ_p, hreg_p⟩
  have hcol_s : det2 v_s (unitS A d p_tor) = 0 := by
    refine collinear_unitS_of_fwd_bounded hp_reg (C := K_step * norm2 v_s) fun m => ?_
    set k := m / S.n; set r := m % S.n
    have hm_eq : m = k * S.n + r := by dsimp only [k, r]; rw [mul_comm, Nat.div_add_mod]
    have h1 := (hbd_fwd v_s k r (Nat.mod_lt m (Nat.lt_of_lt_of_le Nat.zero_lt_one S.hn_pos))).2
    rw [← hm_eq, hpow_s k, norm2_smul', abs_pow, abs_inv] at h1
    have hpow1 : (|lam_u|⁻¹) ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (abs_nonneg _))
      ((inv_le_one₀ (by linarith only [hlamu_ge])).mpr (by linarith only [hlamu_ge]))
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm2_nonneg' _) hpow1) (by linarith only [hK1]))
  have hcol_u : det2 v_u (unitU A d p_tor) = 0 := by
    refine collinear_unitU_of_bwd_bounded hp_reg (C := K_step * norm2 v_u) fun m => ?_
    set k := m / S.n; set r := m % S.n
    have hm_eq : m = k * S.n + r := by dsimp only [k, r]; rw [mul_comm, Nat.div_add_mod]
    have h1 := (hbd_bwd v_u k r (Nat.mod_lt m (Nat.lt_of_lt_of_le Nat.zero_lt_one S.hn_pos))).2
    rw [← hm_eq, (hMp_pow_neg k).1, norm2_smul', abs_pow, abs_inv] at h1
    have hpow1 : (|lam_u|⁻¹) ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (abs_nonneg _))
      ((inv_le_one₀ (by linarith only [hlamu_ge])).mpr (by linarith only [hlamu_ge]))
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm2_nonneg' _) hpow1) (by linarith only [hK1]))
  refine ⟨hper_map, hp_reg, m_u, m_s, hmu_bd, hms_bd, ?_, ?_⟩
  · rw [show det2 (unitU A d p_tor) v_u = -det2 v_u (unitU A d p_tor) by unfold det2; ring, hcol_u, neg_zero]
  · rw [show det2 (unitS A d p_tor) v_s = -det2 v_s (unitS A d p_tor) by unfold det2; ring, hcol_s, neg_zero]

end SmallParameterStandardMap.Rigidity.R09
