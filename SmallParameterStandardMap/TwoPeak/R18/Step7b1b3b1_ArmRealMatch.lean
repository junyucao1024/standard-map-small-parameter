module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1a2b2_ArmPropShear
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b3a1_GlobalBadBranch
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b3a2_DerivAndParam

@[expose] public section

/-!
# `R18` Step 7b1b3b1: Canonical Arm Block Jacobians, Glued Arm Curve & Real Matching

1. `exists_blockDisk_for_prop`: recovers the `HasScaleTransferDisks` germs `(Φ, DΦ)` on each
   large block `k : Fin ch.K` of a `LargeBlockPropData ch` and proves by the identity theorem
   on `ball 0 (exp (ε m_k))` that `P.Z_blk k (i : ℤ) t = Φ (i : ℤ) (P.Z_bdry k.castSucc t)`.
2. `arm_canonical_prop_and_transferMat`: replaces `P.M_blk` with `DΦ_k (ch.b k.succ) (P.Z_bdry k.castSucc t)`
   to obtain a `LargeBlockPropData ch` whose composed arm matrix equals
   `cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' ctx.p b_end)` whenever a genuine
   `goodCarrier` orbit `orb'` matches `glueArmZ P (t₀ : ℂ)` along the arm at real `t₀`.
3. `glueArmZ` & `arm_real_branch_match`: glues `P.Z_blk` across all blocks of a monotone arm
   into a single real sequence `Z_arm : ℤ → ℂ × ℂ` on `[min p b_end, max p b_end]` satisfying the
   `sectionLiftStep` recursion, and applies `real_branch_consistency_seg` to deduce full-arm
   matching from matching at `p` with `orb' p ∉ B_torus`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma cMatOfReal_mul' (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    cMatOfReal (A * B) = cMatOfReal A * cMatOfReal B := by
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [cMatOfReal, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## 1. Recovering `HasScaleTransferDisks` Germs & Identity Theorem on Each Block -/

/-- Per-block `HasScaleTransferDisks` realization synchronized with `P.Z_blk`. -/
structure BlockDiskSync {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (P : ArmBlockCtx.LargeBlockPropData ch) (k : Fin ch.K) where
  M_max : ℝ
  rad : ℝ
  Φ : ℤ → ℂ × ℂ → ℂ × ℂ
  DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  hM_ge1 : 1 ≤ M_max
  hM_le : M_max ≤ Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b k.castSucc))
  hrad_pos : 0 < rad
  hΦa : ∀ ζ ∈ cBall rad, Φ (ch.b k.castSucc : ℤ) ζ = ζ
  hΦreg : ∀ i ∈ Finset.Icc ((min (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ)
      ((max (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ),
    Φ i (0, 0) = (0, 0) ∧
    DifferentiableOn ℂ (Φ i) (cBall rad) ∧
    (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall rad → (Φ i (u, v)).1.im = 0 ∧ (Φ i (u, v)).2.im = 0) ∧
    (∀ ζ ∈ cBall rad, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) ζ w = cMatApp (DΦ i ζ) w)
  hΦstep : ∀ i : ℤ, ((min (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) ≤ i →
    i < ((max (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) → ∀ ζ ∈ cBall rad,
    ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 ∧
    let x₀ : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
    let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
    let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
    let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
    let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Φ i ζ).1, w₀ + (Φ i ζ).2)
    Φ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)
  hΦder : ∀ i ∈ Finset.Icc ((min (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ)
      ((max (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ),
    ∀ ζ ∈ cBall rad,
      let T_ai := transferMat (F.sec k_s).returnDeriv ctx.orb (ch.b k.castSucc : ℤ) i
      ∀ p q : Fin 2, ‖DΦ i ζ p q - (T_ai p q : ℂ)‖ ≤
        eucOpNorm T_ai * (Real.exp ((ctx.Δ (ch.b k.castSucc)) ^ (9 / 10 : ℝ)) * M_max * cNorm ζ)
  hDΦ_det1 : ∀ i ∈ Finset.Icc ((min (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ)
      ((max (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ),
    ∀ ζ ∈ cBall rad, (DΦ i ζ).det = 1
  hZprev_mem : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
    P.Z_bdry k.castSucc t ∈ cBall rad
  hratio : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
    Real.exp ((ctx.Δ (ch.b k.castSucc)) ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry k.castSucc t) ≤
      (1 / 2 : ℝ) * Real.exp (-10 * ctx.ε * ctx.Δ (ch.b k.castSucc))
  hZ_sync : ∀ i : ℕ, inSeg (ch.b k.castSucc) (ch.b k.succ) i →
    ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
      P.Z_blk k (i : ℤ) t = Φ (i : ℤ) (P.Z_bdry k.castSucc t)

/-- Builds a synchronized `BlockDiskSync P k` for every block `k : Fin ch.K`. -/
theorem exists_blockDisk_for_prop {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (h0_nn : 0 ≤ ctx.Δ ctx.p) (P : ArmBlockCtx.LargeBlockPropData ch) (k : Fin ch.K) :
    Nonempty (BlockDiskSync P k) := by
  let z : ℕ := ch.b k.castSucc
  let z' : ℕ := ch.b k.succ
  let a_blk : ℕ := min z z'
  let b_blk : ℕ := max z z'
  have hab : a_blk ≤ b_blk := min_le_max
  have hb_j : b_blk ≤ ctx.j := max_le (ch.b_le_j k.castSucc) (ch.b_le_j k.succ)
  have h₁ : (a_blk : ℤ) ≤ (z : ℤ) := by exact_mod_cast min_le_left z z'
  have h₂ : (z : ℤ) ≤ (b_blk : ℤ) := by exact_mod_cast le_max_left z z'
  set m : ℝ := ctx.Δ z
  have hm_cut : ctx.M_cut ≤ m := ch.depth_ge_cut k
  have hm2 : 2 ≤ m := ctx.M_cut_ge_two.trans hm_cut
  have hε_pos : 0 < ctx.ε := ctx.ε_pos
  have hC5_pos : 0 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two]
  have hm_rpow : m ^ (9 / 10 : ℝ) ≤ ctx.ε * m :=
    rpow_nine_tenths_le_mul hε_pos (by linarith) (ctx.M_cut_ge_rpow.trans hm_cut)
  have h_p1 : 2 * ctx.C_5 * (2 + m) ^ ctx.C_5 ≤ Real.exp (13 * ctx.ε * m) :=
    poly_le_exp_of_ge (by positivity) hC5_pos (by positivity) (ctx.M_cut_ge_p1.trans hm_cut)
  have hΔ_le2m : ∀ i : ℕ, a_blk ≤ i → i ≤ b_blk → ctx.Δ i ≤ 2 * m := fun i hi1 hi2 => by
    have hbd := (block_depth_bounds ctx.hcons rfl (ch.block_norm k i ⟨hi1, hi2⟩)).2
    change ctx.Δ i ≤ (2 - ctx.κ) * m at hbd; nlinarith [ctx.hκ_pos]
  have hwin := block_within_end_window ctx.hCB hab hb_j ctx.hdepth (ctx.M_cut_ge_win.trans hm_cut) hΔ_le2m
  let I_seg : Finset ℤ := Finset.Icc (a_blk : ℤ) (b_blk : ℤ)
  have h_ne : I_seg.Nonempty := ⟨(z : ℤ), Finset.mem_Icc.mpr ⟨h₁, h₂⟩⟩
  let M_max : ℝ := Finset.sup' I_seg h_ne (fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) i))
  let rad : ℝ := Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max
  have hdisk_ex : ∃ (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ ζ ∈ cBall rad, Φ (z : ℤ) ζ = ζ) ∧
      (∀ i ∈ I_seg, Φ i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ i) (cBall rad) ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall rad → (Φ i (u, v)).1.im = 0 ∧ (Φ i (u, v)).2.im = 0) ∧
        (∀ ζ ∈ cBall rad, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) ζ w = cMatApp (DΦ i ζ) w)) ∧
      (∀ i : ℤ, (a_blk : ℤ) ≤ i → i < (b_blk : ℤ) → ∀ ζ ∈ cBall rad,
        ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 ∧
        let x₀ : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
        let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
        let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
        let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Φ i ζ).1, w₀ + (Φ i ζ).2)
        Φ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      (∀ i ∈ I_seg, ∀ ζ ∈ cBall rad,
        let T_ai := transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) i
        ∀ p q : Fin 2, ‖DΦ i ζ p q - (T_ai p q : ℂ)‖ ≤
          eucOpNorm T_ai * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm ζ)) := by
    rcases hwin with hL | hR
    · exact ctx.hdisk0 m (ctx.M_cut_ge_m_cut.trans hm_cut) (a_blk : ℤ) (b_blk : ℤ) (z : ℤ) h₁ h₂
        (by simpa only [sub_zero, Int.natAbs_natCast] using (hL a_blk le_rfl hab).trans (le_mul_of_one_le_left (by positivity) ctx.hW1))
        (by simpa only [sub_zero, Int.natAbs_natCast] using (hL b_blk hab le_rfl).trans (le_mul_of_one_le_left (by positivity) ctx.hW1))
    · exact ctx.hdiskj m (ctx.M_cut_ge_m_cut.trans hm_cut) (a_blk : ℤ) (b_blk : ℤ) (z : ℤ) h₁ h₂
        (by rw [show ((a_blk : ℤ) - (ctx.j : ℤ)).natAbs = ctx.j - a_blk by omega]; exact (hR a_blk le_rfl hab).trans (le_mul_of_one_le_left (by positivity) ctx.hW1))
        (by rw [show ((b_blk : ℤ) - (ctx.j : ℤ)).natAbs = ctx.j - b_blk by omega]; exact (hR b_blk hab le_rfl).trans (le_mul_of_one_le_left (by positivity) ctx.hW1))
  obtain ⟨Φ, DΦ, hΦa, hΦreg, hΦstep, hΦder⟩ := hdisk_ex
  have hM_ge1 : 1 ≤ M_max := by
    have h1 : eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) (z : ℤ)) = 1 := by
      rw [show transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) (z : ℤ) = 1 by simp [transferMat, forwardTransfer]]
      exact sl2OpNorm_one
    exact h1 ▸ Finset.le_sup' (f := fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) i))
      (Finset.mem_Icc.mpr ⟨h₁, h₂⟩)
  have hM_le : M_max ≤ Real.exp ((1 - ctx.κ) * m) := by
    refine Finset.sup'_le h_ne _ fun i hi => ?_
    rw [Finset.mem_Icc] at hi; rw [show i = (i.toNat : ℤ) by omega]
    exact ch.block_norm k i.toNat ⟨by omega, by omega⟩
  have hrad_pos : 0 < rad := div_pos (Real.exp_pos _) (by linarith)
  have hDΦ_det1 : ∀ i ∈ I_seg, ∀ ζ ∈ cBall rad, (DΦ i ζ).det = 1 :=
    hasScaleTransferDisks_DΦ_det_one SD h₁ h₂ (fun i hi1 hi2 => ctx.hdense i (by omega) (by omega))
      hrad_pos hΦa (fun i hi => (hΦreg i hi).2.1) (fun i hi => (hΦreg i hi).2.2.2) hΦstep
  have hZprev_diff : DifferentiableOn ℂ (P.Z_bdry k.castSucc) (ball 0 (Real.exp (ctx.ε * m))) := by
    by_cases hk0 : k.val = 0
    · have : k.castSucc = 0 := Fin.ext (by simp [hk0])
      rw [this, show P.Z_bdry 0 = fun t : ℂ => t • ctx.X₀_c ctx.p from funext P.Z_zero_eq]
      exact (differentiable_id.smul_const _).differentiableOn
    · have hle : m ≤ ctx.Δ (ch.b ⟨k.castSucc.val - 1, by omega⟩) :=
        ch.depth_antitone (show (⟨k.castSucc.val - 1, by omega⟩ : Fin (ch.K + 1)) ≤ k.castSucc by
          change k.castSucc.val - 1 ≤ k.castSucc.val; omega)
      have hsub : ball (0 : ℂ) (Real.exp (ctx.ε * m)) ⊆
          ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨k.castSucc.val - 1, by omega⟩))) :=
        ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hε_pos.le))
      exact (P.Z_bdry_diff k.castSucc).mono (by simpa only [Fin.val_castSucc, hk0, ↓reduceDIte] using hsub)
  have hZprev_le : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)),
      cNorm (P.Z_bdry k.castSucc t) ≤ ctx.C_5 * (2 + m) ^ ctx.C_5 * ‖t‖ * Real.exp (-m) := fun t ht => by
    by_cases hk0 : k.val = 0
    · have hc0 : k.castSucc = 0 := Fin.ext (by simp [hk0])
      have hm_eq : m = ctx.Δ ctx.p := by dsimp only [m, z]; rw [hc0, ch.b_zero]
      have hnorm0 : cNorm (ctx.X₀_c ctx.p) ≤ ctx.C_4 * (2 + m) ^ ctx.C_4 * Real.exp (-m) := by
        rw [ctx.cNorm_X₀_c_eq, hm_eq]
        have hmin : ∀ i : ℕ, inSeg ctx.p ctx.p i → ctx.Δ ctx.p ≤ ctx.Δ i := fun i hi => by
          dsimp only [inSeg] at hi; rw [min_self, max_self] at hi; rw [show i = ctx.p by omega]
        simpa only [abs_of_nonneg h0_nn] using ctx.norm2_X₀_le ctx.hpj hmin
      have hC45 : ctx.C_4 * (2 + m) ^ ctx.C_4 ≤ ctx.C_5 * (2 + m) ^ ctx.C_5 :=
        mul_le_mul (by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two])
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two]))
          (by positivity) hC5_pos
      rw [hc0, P.Z_zero_eq t, cNorm_smul]
      calc ‖t‖ * cNorm (ctx.X₀_c ctx.p)
          ≤ ‖t‖ * (ctx.C_5 * (2 + m) ^ ctx.C_5 * Real.exp (-m)) :=
            mul_le_mul_of_nonneg_left (hnorm0.trans (mul_le_mul_of_nonneg_right hC45 (Real.exp_pos _).le)) (norm_nonneg t)
        _ = ctx.C_5 * (2 + m) ^ ctx.C_5 * ‖t‖ * Real.exp (-m) := by ring
    · have hle : m ≤ ctx.Δ (ch.b ⟨k.castSucc.val - 1, by omega⟩) :=
        ch.depth_antitone (show (⟨k.castSucc.val - 1, by omega⟩ : Fin (ch.K + 1)) ≤ k.castSucc by
          change k.castSucc.val - 1 ≤ k.castSucc.val; omega)
      have hsub : ball (0 : ℂ) (Real.exp (ctx.ε * m)) ⊆
          ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨k.castSucc.val - 1, by omega⟩))) :=
        ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hε_pos.le))
      exact P.Z_bdry_le k.castSucc t (by simpa only [Fin.val_castSucc, hk0, ↓reduceDIte] using hsub ht)
  have hratio : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)),
      Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry k.castSucc t) ≤
        (1 / 2 : ℝ) * Real.exp (-10 * ctx.ε * m) := fun t ht => by
    have ht_lt : ‖t‖ < Real.exp (ctx.ε * m) := by simpa only [mem_ball, dist_zero_right] using ht
    have h25 : ctx.κ = 25 * ctx.ε := by dsimp only [ArmBlockCtx.ε, armPropEps]; ring
    have hsharp : Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry k.castSucc t) ≤
        ctx.C_5 * (2 + m) ^ ctx.C_5 * Real.exp (-23 * ctx.ε * m) :=
      calc Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry k.castSucc t)
          ≤ Real.exp (ctx.ε * m) * Real.exp ((1 - ctx.κ) * m) *
              (ctx.C_5 * (2 + m) ^ ctx.C_5 * Real.exp (ctx.ε * m) * Real.exp (-m)) :=
            mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hm_rpow) hM_le (by linarith) (Real.exp_pos _).le)
              ((hZprev_le t ht).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ht_lt.le (by positivity)) (Real.exp_pos _).le))
              (cNorm_nonneg _) (by positivity)
        _ = (ctx.C_5 * (2 + m) ^ ctx.C_5) * Real.exp (-23 * ctx.ε * m) := by
            have h1 : Real.exp (ctx.ε * m) * Real.exp ((1 - ctx.κ) * m) *
                (ctx.C_5 * (2 + m) ^ ctx.C_5 * Real.exp (ctx.ε * m) * Real.exp (-m)) =
                (ctx.C_5 * (2 + m) ^ ctx.C_5) *
                ((Real.exp (ctx.ε * m) * Real.exp ((1 - ctx.κ) * m)) * (Real.exp (ctx.ε * m) * Real.exp (-m))) := by ring
            rw [h1, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; rw [h25]; ring
    exact hsharp.trans <|
      (mul_le_mul_of_nonneg_right (by linarith : ctx.C_5 * (2 + m) ^ ctx.C_5 ≤ (1 / 2 : ℝ) * Real.exp (13 * ctx.ε * m))
        (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hZprev_mem : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)), P.Z_bdry k.castSucc t ∈ cBall rad := fun t ht => by
    rw [mem_cBall_iff hrad_pos]
    have hlt1 : Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry k.castSucc t) < 1 :=
      (hratio t ht).trans_lt (by have := Real.exp_lt_one_iff.mpr (show -10 * ctx.ε * m < 0 by nlinarith); linarith)
    dsimp only [rad]
    rw [lt_div_iff₀ (by linarith : 0 < M_max), Real.exp_neg,
      ← mul_lt_mul_iff_right₀ (Real.exp_pos (m ^ (9 / 10 : ℝ))), mul_inv_cancel₀ (Real.exp_pos _).ne']
    linarith
  let U : Set ℂ := ball (0 : ℂ) (Real.exp (ctx.ε * m))
  have h0U : (0 : ℂ) ∈ U := mem_ball_self (Real.exp_pos _)
  have hZ_sync : ∀ i : ℕ, inSeg z z' i → ∀ t ∈ U,
      P.Z_blk k (i : ℤ) t = Φ (i : ℤ) (P.Z_bdry k.castSucc t) := by
    let f1 (i : ℕ) (t : ℂ) : ℂ × ℂ := P.Z_blk k (i : ℤ) t
    let f2 (i : ℕ) (t : ℂ) : ℂ × ℂ := Φ (i : ℤ) (P.Z_bdry k.castSucc t)
    have hf1_diff : ∀ i : ℕ, inSeg z z' i → DifferentiableOn ℂ (f1 i) U := fun i hi => P.Z_blk_diff k i hi
    have hf2_diff : ∀ i : ℕ, inSeg z z' i → DifferentiableOn ℂ (f2 i) U := fun i hi =>
      (hΦreg (i : ℤ) (Finset.mem_Icc.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩)).2.1.comp
        hZprev_diff (fun t ht => hZprev_mem t ht)
    have hf1_zero : ∀ i : ℕ, inSeg z z' i → f1 i 0 = (0, 0) := fun i hi => by
      have hle := P.Z_blk_le k i hi 0 h0U
      rw [norm_zero, mul_zero, zero_mul] at hle
      have h0 : cNorm (f1 i 0) = 0 := le_antisymm hle (cNorm_nonneg _)
      have hsq0 : ‖(f1 i 0).1‖ ^ 2 + ‖(f1 i 0).2‖ ^ 2 = 0 := by
        have h := congrArg (· ^ 2) h0; rw [cNorm_sq, zero_pow two_ne_zero] at h; exact h
      exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(f1 i 0).1‖, sq_nonneg ‖(f1 i 0).2‖, norm_nonneg (f1 i 0).1]))
        (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(f1 i 0).1‖, sq_nonneg ‖(f1 i 0).2‖, norm_nonneg (f1 i 0).2]))
    have hf2_zero : ∀ i : ℕ, inSeg z z' i → f2 i 0 = (0, 0) := fun i hi => by
      dsimp only [f2]; rw [P.Z_bdry_zero k.castSucc]
      exact (hΦreg (i : ℤ) (Finset.mem_Icc.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩)).1
    have hev_small : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), t ∈ U ∧
        ∀ i ∈ Finset.Icc a_blk b_blk,
          f1 i t ∈ cBall (2 * ((F.sec k_s).stepBound (ctx.orb (i : ℤ))) ^ 2)⁻¹ ∧
          f2 i t ∈ cBall (2 * ((F.sec k_s).stepBound (ctx.orb (i : ℤ))) ^ 2)⁻¹ :=
      Filter.Eventually.and (isOpen_ball.mem_nhds h0U)
        ((Filter.eventually_all_finset (Finset.Icc a_blk b_blk)).mpr fun i hi => by
          have hin : inSeg z z' i := Finset.mem_Icc.mp hi
          have hB2 : 2 ≤ (F.sec k_s).stepBound (ctx.orb (i : ℤ)) :=
            (SD.germ_spec (ctx.hdense (i : ℤ) (Int.natCast_nonneg i)
              (by exact_mod_cast (Finset.mem_Icc.mp hi).2.trans hb_j)).1).1
          have hpos : 0 < (2 * ((F.sec k_s).stepBound (ctx.orb (i : ℤ))) ^ 2)⁻¹ := inv_pos.mpr (by nlinarith)
          have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ cBall (2 * ((F.sec k_s).stepBound (ctx.orb (i : ℤ))) ^ 2)⁻¹ := by
            rw [mem_cBall_iff hpos]; simpa [cNorm, cNormSq] using hpos
          have hc1 : ContinuousAt (f1 i) 0 := (hf1_diff i hin).continuousOn.continuousAt (isOpen_ball.mem_nhds h0U)
          have hc2 : ContinuousAt (f2 i) 0 := (hf2_diff i hin).continuousOn.continuousAt (isOpen_ball.mem_nhds h0U)
          exact Filter.Eventually.and (hc1.eventually (by rw [hf1_zero i hin]; exact (isOpen_cBall _).mem_nhds h0_mem))
            (hc2.eventually (by rw [hf2_zero i hin]; exact (isOpen_cBall _).mem_nhds h0_mem)))
    have hev_eq_all : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), ∀ i ∈ Finset.Icc a_blk b_blk, f1 i t = f2 i t := by
      filter_upwards [hev_small] with t ⟨htU, htsm⟩
      have hbase : f1 z t = f2 z t := by
        dsimp only [f1, f2]; rw [P.Z_blk_start k t htU, hΦa _ (hZprev_mem t htU)]
      have hfwd : ∀ n : ℕ, z + n ≤ b_blk → f1 (z + n) t = f2 (z + n) t := fun n => by
        induction n with
        | zero => intro _; simpa using hbase
        | succ r ih =>
          intro hr
          have heq_r := ih (by omega)
          have hstep1 := P.Z_blk_step k (z + r) (by omega) (by omega) t htU
          have hstep2 := hΦstep ((z + r : ℕ) : ℤ) (by exact_mod_cast (by omega : a_blk ≤ z + r))
            (by exact_mod_cast (by omega : z + r < b_blk)) (P.Z_bdry k.castSucc t) (hZprev_mem t htU)
          dsimp only [f1, f2] at heq_r ⊢
          rw [show ((z + (r + 1) : ℕ) : ℤ) = ((z + r : ℕ) : ℤ) + 1 by push_cast; ring, hstep1.2, hstep2.2, heq_r]
      have hbwd : ∀ n : ℕ, a_blk ≤ z - n → n ≤ z → f1 (z - n) t = f2 (z - n) t := fun n => by
        induction n with
        | zero => intro _ _; simpa using hbase
        | succ r ih =>
          intro ha hn
          let j := z - (r + 1)
          have hj_succ : j + 1 = z - r := by omega
          have heq_next : f1 (j + 1) t = f2 (j + 1) t := by rw [hj_succ]; exact ih (by omega) (by omega)
          have hstep1 := P.Z_blk_step k j (by omega) (by omega) t htU
          have hstep2 := hΦstep (j : ℤ) (by exact_mod_cast (by omega : a_blk ≤ j))
            (by exact_mod_cast (by omega : j < b_blk)) (P.Z_bdry k.castSucc t) (hZprev_mem t htU)
          have hg := SD.germ_spec (ctx.hdense (j : ℤ) (by omega) (by omega)).1
          have hsm_j := htsm j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hg1 : SD.germFwd (ctx.orb (j : ℤ)) (f1 j t) = f1 (j + 1) t := by
            dsimp only [f1]; rw [Nat.cast_add, Nat.cast_one, hstep1.2]; exact hg.2.2.2.1 _ hstep1.1
          have hg2 : SD.germFwd (ctx.orb (j : ℤ)) (f2 j t) = f2 (j + 1) t := by
            dsimp only [f2]; rw [Nat.cast_add, Nat.cast_one, hstep2.2]; exact hg.2.2.2.1 _ hstep2.1
          have hinv1 := (hg.2.2.2.2.2.2.1 _ hsm_j.1).2.1
          have hinv2 := (hg.2.2.2.2.2.2.1 _ hsm_j.2).2.1
          calc f1 j t = SD.germInv (ctx.orb (j : ℤ)) (SD.germFwd (ctx.orb (j : ℤ)) (f1 j t)) := hinv1.symm
            _ = SD.germInv (ctx.orb (j : ℤ)) (f1 (j + 1) t) := by rw [hg1]
            _ = SD.germInv (ctx.orb (j : ℤ)) (f2 (j + 1) t) := by rw [heq_next]
            _ = SD.germInv (ctx.orb (j : ℤ)) (SD.germFwd (ctx.orb (j : ℤ)) (f2 j t)) := by rw [hg2]
            _ = f2 j t := hinv2
      intro i hi
      have ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      by_cases hzi : z ≤ i
      · simpa only [show z + (i - z) = i by omega] using hfwd (i - z) (by omega)
      · simpa only [show z - (z - i) = i by omega] using hbwd (z - i) (by omega) (by omega)
    intro i hi t ht
    have hev_i : f1 i =ᶠ[𝓝 (0 : ℂ)] f2 i := hev_eq_all.mono fun s hs => hs i (Finset.mem_Icc.mpr hi)
    have hconn : IsPreconnected U := (convex_ball (0 : ℂ) (Real.exp (ctx.ε * m))).isPreconnected
    have h1 : (f1 i t).1 = (f2 i t).1 :=
      ((differentiable_fst.comp_differentiableOn (hf1_diff i hi)).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        ((differentiable_fst.comp_differentiableOn (hf2_diff i hi)).analyticOnNhd isOpen_ball)
        hconn h0U (hev_i.mono fun s hs => congrArg Prod.fst hs) ht
    have h2 : (f1 i t).2 = (f2 i t).2 :=
      ((differentiable_snd.comp_differentiableOn (hf1_diff i hi)).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        ((differentiable_snd.comp_differentiableOn (hf2_diff i hi)).analyticOnNhd isOpen_ball)
        hconn h0U (hev_i.mono fun s hs => congrArg Prod.snd hs) ht
    exact Prod.ext h1 h2
  exact ⟨⟨M_max, rad, Φ, DΦ, hM_ge1, hM_le, hrad_pos, hΦa, hΦreg, hΦstep, hΦder, hDΦ_det1,
    hZprev_mem, hratio, hZ_sync⟩⟩

/-! ## 2. Monotone Chain Coverage & Glued Arm Curve -/

private lemma chain_mono_le {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} (ch : ArmBlockCtx.LargeBlockChain ctx)
    {r s : Fin (ch.K + 1)} (hrs : r ≤ s) :
    ((∀ u : Fin ch.K, ch.b u.castSucc ≤ ch.b u.succ) → ch.b r ≤ ch.b s) ∧
    ((∀ u : Fin ch.K, ch.b u.succ ≤ ch.b u.castSucc) → ch.b s ≤ ch.b r) := by
  constructor <;> intro hmon
  · have hfin : ∀ n : ℕ, ∀ h : r.val + n < ch.K + 1, ch.b r ≤ ch.b ⟨r.val + n, h⟩ := fun n => by
      induction n with
      | zero => intro _; exact le_rfl
      | succ m ih => intro h; exact (ih (by omega)).trans (hmon ⟨r.val + m, by omega⟩)
    convert hfin (s.val - r.val) (by omega) using 2; ext; dsimp only; omega
  · have hfin : ∀ n : ℕ, ∀ h : r.val + n < ch.K + 1, ch.b ⟨r.val + n, h⟩ ≤ ch.b r := fun n => by
      induction n with
      | zero => intro _; exact le_rfl
      | succ m ih => intro h; exact (hmon ⟨r.val + m, by omega⟩).trans (ih (by omega))
    convert hfin (s.val - r.val) (by omega) using 2; ext; dsimp only; omega

private lemma exists_arm_block_of_lt {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} (ch : ArmBlockCtx.LargeBlockChain ctx) {i : ℕ}
    (hi1 : min ctx.p (ch.b (Fin.last ch.K)) ≤ i) (hi2 : i < max ctx.p (ch.b (Fin.last ch.K))) :
    ∃ k : Fin ch.K, min (ch.b k.castSucc) (ch.b k.succ) ≤ i ∧ i < max (ch.b k.castSucc) (ch.b k.succ) := by
  classical
  let b_end := ch.b (Fin.last ch.K)
  have hKpos : 0 < ch.K := by
    by_contra h0; have hK0 : ch.K = 0 := by omega
    have hbe : ch.b (Fin.last ch.K) = ctx.p := by rw [show Fin.last ch.K = 0 from Fin.ext hK0, ch.b_zero]
    rw [hbe, min_self] at hi1; rw [hbe, max_self] at hi2; omega
  rcases ch.monotone_arm with hinc | hdec
  · have hpb : ctx.p ≤ b_end := by rw [← ch.b_zero]; exact (chain_mono_le ch (Fin.zero_le _)).1 hinc
    rw [min_eq_left hpb] at hi1; rw [max_eq_right hpb] at hi2
    have hex_gt : ∃ r : ℕ, ∃ hr : r < ch.K + 1, i < ch.b ⟨r, hr⟩ := ⟨ch.K, Nat.lt_succ_self _, hi2⟩
    set r₀ := Nat.find hex_gt with hr₀_def
    have hr₀_spec := Nat.find_spec hex_gt; rw [← hr₀_def] at hr₀_spec
    obtain ⟨hr₀_lt, hr₀_gt⟩ := hr₀_spec
    have hr₀_pos : 0 < r₀ := by
      by_contra h0; have hz : r₀ = 0 := by omega
      have hbe : ch.b ⟨r₀, hr₀_lt⟩ = ctx.p := by convert ch.b_zero using 2; exact Fin.ext hz
      omega
    let k : Fin ch.K := ⟨r₀ - 1, by omega⟩
    have hge : ch.b k.castSucc ≤ i := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex_gt (show r₀ - 1 < Nat.find hex_gt by rw [← hr₀_def]; omega) ⟨by omega, hlt⟩
    have hlt : i < ch.b k.succ := by
      convert hr₀_gt using 2; exact Fin.ext (by simp [k]; omega)
    exact ⟨k, by rw [min_eq_left (hinc k)]; exact hge, by rw [max_eq_right (hinc k)]; exact hlt⟩
  · have hbp : b_end ≤ ctx.p := by rw [← ch.b_zero]; exact (chain_mono_le ch (Fin.zero_le _)).2 hdec
    rw [min_eq_right hbp] at hi1; rw [max_eq_left hbp] at hi2
    have hex_le : ∃ r : ℕ, ∃ hr : r < ch.K + 1, ch.b ⟨r, hr⟩ ≤ i := ⟨ch.K, Nat.lt_succ_self _, hi1⟩
    set r₀ := Nat.find hex_le with hr₀_def
    have hr₀_spec := Nat.find_spec hex_le; rw [← hr₀_def] at hr₀_spec
    obtain ⟨hr₀_lt, hr₀_le⟩ := hr₀_spec
    have hr₀_pos : 0 < r₀ := by
      by_contra h0; have hz : r₀ = 0 := by omega
      have hbe : ch.b ⟨r₀, hr₀_lt⟩ = ctx.p := by convert ch.b_zero using 2; exact Fin.ext hz
      omega
    let k : Fin ch.K := ⟨r₀ - 1, by omega⟩
    have hlt : i < ch.b k.castSucc := by
      by_contra hge; push Not at hge
      exact Nat.find_min hex_le (show r₀ - 1 < Nat.find hex_le by rw [← hr₀_def]; omega) ⟨by omega, hge⟩
    have hge : ch.b k.succ ≤ i := by
      convert hr₀_le using 2; exact Fin.ext (by simp [k]; omega)
    exact ⟨k, by rw [min_eq_right (hdec k)]; exact hge, by rw [max_eq_left (hdec k)]; exact hlt⟩

/-- Glued real/complex displacement curve along all blocks of a monotone `LargeBlockChain`. -/
def glueArmZ {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (P : ArmBlockCtx.LargeBlockPropData ch) (t : ℂ) (i : ℤ) : ℂ × ℂ :=
  open scoped Classical in
  if h : ∃ k : Fin ch.K, inSeg (ch.b k.castSucc) (ch.b k.succ) i.toNat ∧ 0 ≤ i then
    P.Z_blk h.choose i t
  else if i = (ctx.p : ℤ) then
    t • ctx.X₀_c ctx.p
  else
    (0, 0)

private lemma glueArmZ_block_agree {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (P : ArmBlockCtx.LargeBlockPropData ch)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)))
    {k₁ k₂ : Fin ch.K} {i : ℕ}
    (h1 : inSeg (ch.b k₁.castSucc) (ch.b k₁.succ) i)
    (h2 : inSeg (ch.b k₂.castSucc) (ch.b k₂.succ) i) :
    P.Z_blk k₁ (i : ℤ) t = P.Z_blk k₂ (i : ℤ) t := by
  have ht_k : ∀ k : Fin ch.K, t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) := fun k =>
    ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k) ctx.ε_pos.le)) ht
  have hb_inj : Function.Injective ch.b := fun r s hrs => by
    by_contra hne
    have hdrop : ∀ u v : Fin (ch.K + 1), u < v → ctx.Δ (ch.b v) ≤ ctx.Δ (ch.b u) - 1 := fun u v huv => by
      let ku : Fin ch.K := ⟨u.val, by omega⟩
      have hkc : ku.castSucc = u := Fin.ext rfl
      have hks : ku.succ = ⟨u.val + 1, by omega⟩ := Fin.ext rfl
      have hd := ch.depth_drop ku; rw [hkc, hks] at hd
      have hant := ch.depth_antitone (show (⟨u.val + 1, by omega⟩ : Fin (ch.K + 1)) ≤ v from huv)
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hdrop r s hlt; rw [hrs] at this; linarith
    · have := hdrop s r hgt; rw [hrs] at this; linarith
  have haux : ∀ k a : Fin ch.K, k.val < a.val →
      inSeg (ch.b k.castSucc) (ch.b k.succ) i → inSeg (ch.b a.castSucc) (ch.b a.succ) i →
      P.Z_blk k (i : ℤ) t = P.Z_blk a (i : ℤ) t := fun k a hlt hk ha => by
    have hks_le : k.succ ≤ a.castSucc := by change k.val + 1 ≤ a.val; omega
    rcases ch.monotone_arm with hinc | hdec
    · have h1le : i ≤ ch.b k.succ := by have := hk.2; rwa [max_eq_right (hinc k)] at this
      have h2ge : ch.b a.castSucc ≤ i := by have := ha.1; rwa [min_eq_left (hinc a)] at this
      have hmid : ch.b k.succ ≤ ch.b a.castSucc := (chain_mono_le ch hks_le).1 hinc
      have heq_idx : k.succ = a.castSucc := hb_inj (by omega)
      have hi_eq : i = ch.b k.succ := by omega
      rw [hi_eq, P.Z_blk_end k t (ht_k k), heq_idx, P.Z_blk_start a t (ht_k a)]
    · have h1ge : ch.b k.succ ≤ i := by have := hk.1; rwa [min_eq_right (hdec k)] at this
      have h2le : i ≤ ch.b a.castSucc := by have := ha.2; rwa [max_eq_left (hdec a)] at this
      have hmid : ch.b a.castSucc ≤ ch.b k.succ := (chain_mono_le ch hks_le).2 hdec
      have heq_idx : k.succ = a.castSucc := hb_inj (by omega)
      have hi_eq : i = ch.b k.succ := by omega
      rw [hi_eq, P.Z_blk_end k t (ht_k k), heq_idx, P.Z_blk_start a t (ht_k a)]
  rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
  · exact haux k₁ k₂ hlt h1 h2
  · rw [Fin.ext heq]
  · exact (haux k₂ k₁ hgt h2 h1).symm

/-- `glueArmZ P t` agrees with `P.Z_blk k i t` on every block `k` and with `P.Z_bdry r t` at
every block boundary `ch.b r`, and satisfies the forward `sectionLiftStep` equation across the
entire arm `[min p b_end, max p b_end]`. -/
lemma glueArmZ_spec {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (P : ArmBlockCtx.LargeBlockPropData ch)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut))) :
    let b_end : ℕ := ch.b (Fin.last ch.K)
    (∀ k : Fin ch.K, ∀ i : ℕ, inSeg (ch.b k.castSucc) (ch.b k.succ) i →
      glueArmZ P t (i : ℤ) = P.Z_blk k (i : ℤ) t) ∧
    (∀ r : Fin (ch.K + 1), glueArmZ P t (ch.b r : ℤ) = P.Z_bdry r t) ∧
    (∀ i : ℤ, ((min ctx.p b_end : ℕ) : ℤ) ≤ i → i < ((max ctx.p b_end : ℕ) : ℤ) →
      ‖(glueArmZ P t i).1‖ ^ 2 + ‖(glueArmZ P t i).2‖ ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 ∧
      let x₀ : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (glueArmZ P t i).1, w₀ + (glueArmZ P t i).2)
      glueArmZ P t (i + 1) = (shifted.1 - base.1, shifted.2 - base.2)) := by
  intro b_end
  have ht_k : ∀ k : Fin ch.K, t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) := fun k =>
    ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k) ctx.ε_pos.le)) ht
  have hblk_eq : ∀ k : Fin ch.K, ∀ i : ℕ, inSeg (ch.b k.castSucc) (ch.b k.succ) i →
      glueArmZ P t (i : ℤ) = P.Z_blk k (i : ℤ) t := fun k i hi => by
    have hex : ∃ k' : Fin ch.K, inSeg (ch.b k'.castSucc) (ch.b k'.succ) (i : ℤ).toNat ∧ (0 : ℤ) ≤ (i : ℤ) :=
      ⟨k, by simpa using hi, Int.natCast_nonneg i⟩
    simp only [glueArmZ, hex, ↓reduceDIte]
    have hch : inSeg (ch.b hex.choose.castSucc) (ch.b hex.choose.succ) i := by
      simpa only [Int.toNat_natCast] using hex.choose_spec.1
    exact glueArmZ_block_agree P ht hch hi
  have hbdry_eq : ∀ r : Fin (ch.K + 1), glueArmZ P t (ch.b r : ℤ) = P.Z_bdry r t := fun r => by
    by_cases hK0 : ch.K = 0
    · have hr0 : r = 0 := Fin.ext (by omega)
      subst hr0; rw [ch.b_zero, P.Z_zero_eq]
      have hno : ¬ ∃ k' : Fin ch.K, inSeg (ch.b k'.castSucc) (ch.b k'.succ) (ctx.p : ℤ).toNat ∧ (0 : ℤ) ≤ (ctx.p : ℤ) :=
        fun ⟨k', _⟩ => absurd k'.isLt (by omega)
      simp only [glueArmZ, hno, ↓reduceDIte, ↓reduceIte]
    · by_cases hrK : r.val < ch.K
      · let k : Fin ch.K := ⟨r.val, hrK⟩
        have hkc : k.castSucc = r := Fin.ext rfl
        rw [← hkc, hblk_eq k (ch.b k.castSucc) ⟨min_le_left _ _, le_max_left _ _⟩, P.Z_blk_start k t (ht_k k)]
      · let k : Fin ch.K := ⟨r.val - 1, by omega⟩
        have hks : k.succ = r := Fin.ext (by simp only [Fin.val_succ, k]; omega)
        rw [← hks, hblk_eq k (ch.b k.succ) ⟨min_le_right _ _, le_max_right _ _⟩, P.Z_blk_end k t (ht_k k)]
  refine ⟨hblk_eq, hbdry_eq, fun i hi1 hi2 => ?_⟩
  have hi_nn : 0 ≤ i := le_trans (Int.natCast_nonneg _) hi1
  let n : ℕ := i.toNat
  have hin : (n : ℤ) = i := Int.toNat_of_nonneg hi_nn
  obtain ⟨k, hk1, hk2⟩ := exists_arm_block_of_lt ch (i := n) (by omega) (by omega)
  have hst := P.Z_blk_step k n hk1 hk2 t (ht_k k)
  have h1 := hblk_eq k n ⟨hk1, hk2.le⟩
  have h2 := hblk_eq k (n + 1) ⟨by omega, hk2⟩
  rw [hin] at h1 hst; rw [Nat.cast_add, Nat.cast_one, hin] at h2
  rw [h1, h2]; exact hst

/-! ## 3. Canonical Arm Jacobians & Full-Arm Real Branch Consistency -/

/-- Replaces `P.M_blk` with the canonical `HasScaleTransferDisks` block Jacobians `DΦ_k`,
yielding a `LargeBlockPropData ch` whose composed arm matrix equals
`cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' ctx.p b_end)` whenever `orb'` matches
`glueArmZ P (t₀ : ℂ)` along the arm. -/
theorem arm_canonical_prop_and_transferMat {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (h0_nn : 0 ≤ ctx.Δ ctx.p) (P : ArmBlockCtx.LargeBlockPropData ch) :
    ∃ P_can : ArmBlockCtx.LargeBlockPropData ch,
      P_can.Z_bdry = P.Z_bdry ∧
      P_can.Z_blk = P.Z_blk ∧
      (∀ {orb' : ℤ → Torus} {t₀ : ℝ},
        |t₀| < Real.exp (ctx.ε * ctx.M_cut) →
        (∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i)) →
        (∀ i : ℤ, ((min ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) ≤ i →
          i ≤ ((max ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) →
          (glueArmZ P (t₀ : ℂ) i).1.im = 0 ∧ (glueArmZ P (t₀ : ℂ) i).2.im = 0 ∧
          (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (ctx.orb i) ∧
          (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (ctx.orb i) = (glueArmZ P (t₀ : ℂ) i).2.re ∧
          (∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (ctx.orb i) = (glueArmZ P (t₀ : ℂ) i).1.re) ∧
          |(glueArmZ P (t₀ : ℂ) i).2.re| < ((F.sec k_s).stepBound (ctx.orb i))⁻¹) →
        armComposeMat (fun k => P_can.M_blk k (t₀ : ℂ)) =
          cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' (ctx.p : ℤ) (ch.b (Fin.last ch.K) : ℤ))) := by
  classical
  let S (k : Fin ch.K) : BlockDiskSync P k := (exists_blockDisk_for_prop h0_nn P k).some
  let M_can (k : Fin ch.K) (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
    (S k).DΦ (ch.b k.succ : ℤ) (P.Z_bdry k.castSucc t)
  have hZprev_diff : ∀ k : Fin ch.K, DifferentiableOn ℂ (P.Z_bdry k.castSucc)
      (ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc)))) := fun k => by
    by_cases hk0 : k.val = 0
    · have : k.castSucc = 0 := Fin.ext (by simp [hk0])
      rw [this, show P.Z_bdry 0 = fun t : ℂ => t • ctx.X₀_c ctx.p from funext P.Z_zero_eq]
      exact (differentiable_id.smul_const _).differentiableOn
    · have hle : ctx.Δ (ch.b k.castSucc) ≤ ctx.Δ (ch.b ⟨k.castSucc.val - 1, by omega⟩) :=
        ch.depth_antitone (show (⟨k.castSucc.val - 1, by omega⟩ : Fin (ch.K + 1)) ≤ k.castSucc by
          change k.castSucc.val - 1 ≤ k.castSucc.val; omega)
      have hsub : ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) ⊆
          ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨k.castSucc.val - 1, by omega⟩))) :=
        ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle ctx.ε_pos.le))
      exact (P.Z_bdry_diff k.castSucc).mono (by simpa only [Fin.val_castSucc, hk0, ↓reduceDIte] using hsub)
  have hM_diff : ∀ (k : Fin ch.K) (p q : Fin 2),
      DifferentiableOn ℂ (fun t => M_can k t p q) (ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc)))) := fun k p q => by
    have hmem_seg : (ch.b k.succ : ℤ) ∈ Finset.Icc ((min (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ)
        ((max (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) :=
      Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_right _ _, by exact_mod_cast le_max_right _ _⟩
    have hΦ_diff := ((S k).hΦreg _ hmem_seg).2.1
    have h1 : DifferentiableOn ℂ (fun ζ => ((S k).Φ (ch.b k.succ : ℤ) ζ).1) (cBall (S k).rad) :=
      differentiable_fst.comp_differentiableOn hΦ_diff
    have h2 : DifferentiableOn ℂ (fun ζ => ((S k).Φ (ch.b k.succ : ℤ) ζ).2) (cBall (S k).rad) :=
      differentiable_snd.comp_differentiableOn hΦ_diff
    have ho := isOpen_cBall (S k).rad
    have hD_diff : DifferentiableOn ℂ (fun ζ => (S k).DΦ (ch.b k.succ : ℤ) ζ p q) (cBall (S k).rad) := by
      have heq : ∀ ζ ∈ cBall (S k).rad, (S k).DΦ (ch.b k.succ : ℤ) ζ p q =
          fderiv ℂ (fun w => if p = 0 then ((S k).Φ (ch.b k.succ : ℤ) w).1 else ((S k).Φ (ch.b k.succ : ℤ) w).2)
            ζ (if q = 0 then (1, 0) else (0, 1)) := fun ζ hζ => by
        have ha := hΦ_diff.differentiableAt (ho.mem_nhds hζ)
        have hjac := ((S k).hΦreg _ hmem_seg).2.2.2 ζ hζ
        have hf1 : fderiv ℂ (fun w => ((S k).Φ (ch.b k.succ : ℤ) w).1) ζ =
            (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ ((S k).Φ (ch.b k.succ : ℤ)) ζ) :=
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
        have hf2 : fderiv ℂ (fun w => ((S k).Φ (ch.b k.succ : ℤ) w).2) ζ =
            (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ ((S k).Φ (ch.b k.succ : ℤ)) ζ) :=
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
        fin_cases p <;> fin_cases q
        · simp only [Fin.zero_eta, ↓reduceIte]; rw [hf1, ContinuousLinearMap.comp_apply, hjac (1, 0)]; simp [cMatApp]
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; rw [hf1, ContinuousLinearMap.comp_apply, hjac (0, 1)]; simp [cMatApp]
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; rw [hf2, ContinuousLinearMap.comp_apply, hjac (1, 0)]; simp [cMatApp]
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte]; rw [hf2, ContinuousLinearMap.comp_apply, hjac (0, 1)]; simp [cMatApp]
      refine DifferentiableOn.congr ?_ heq
      fin_cases p <;> [exact h1.fderiv_apply_prod ho _; exact h2.fderiv_apply_prod ho _]
    exact hD_diff.comp (hZprev_diff k) (fun t ht => (S k).hZprev_mem t ht)
  have hM_det : ∀ (k : Fin ch.K), ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
      (M_can k t).det = 1 := fun k t ht =>
    (S k).hDΦ_det1 _ (Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_right _ _, by exact_mod_cast le_max_right _ _⟩)
      _ ((S k).hZprev_mem t ht)
  have hM_deriv : ∀ (k : Fin ch.K), ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
      deriv (P.Z_bdry k.succ) t = cMatApp (M_can k t) (deriv (P.Z_bdry k.castSucc) t) := fun k t ht => by
    have hmem_seg : (ch.b k.succ : ℤ) ∈ Finset.Icc ((min (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ)
        ((max (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) :=
      Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_right _ _, by exact_mod_cast le_max_right _ _⟩
    have hev : P.Z_bdry k.succ =ᶠ[𝓝 t] fun s => (S k).Φ (ch.b k.succ : ℤ) (P.Z_bdry k.castSucc s) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun s hs => by
        rw [← P.Z_blk_end k s hs, (S k).hZ_sync (ch.b k.succ) ⟨min_le_right _ _, le_max_right _ _⟩ s hs]
    have hda := (hZprev_diff k).differentiableAt (isOpen_ball.mem_nhds ht)
    have hdg := ((S k).hΦreg _ hmem_seg).2.1.differentiableAt ((isOpen_cBall _).mem_nhds ((S k).hZprev_mem t ht))
    rw [hev.deriv_eq]
    change deriv ((S k).Φ (ch.b k.succ : ℤ) ∘ P.Z_bdry k.castSucc) t = _
    rw [(hdg.hasFDerivAt.comp_hasDerivAt t hda.hasDerivAt).deriv]
    exact ((S k).hΦreg _ hmem_seg).2.2.2 _ ((S k).hZprev_mem t ht) _
  have hM_entry : ∀ (k : Fin ch.K), ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
      ∀ p q : Fin 2, ‖M_can k t p q‖ ≤ 2 * Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b k.castSucc)) := fun k t ht p q => by
    have hmem_seg : (ch.b k.succ : ℤ) ∈ Finset.Icc ((min (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ)
        ((max (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) :=
      Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_right _ _, by exact_mod_cast le_max_right _ _⟩
    have hd := (S k).hΦder _ hmem_seg _ ((S k).hZprev_mem t ht) p q
    have hT_le : eucOpNorm (ctx.T (ch.b k.castSucc) (ch.b k.succ)) ≤
        Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b k.castSucc)) :=
      ch.block_norm k (ch.b k.succ) ⟨min_le_right _ _, le_max_right _ _⟩
    have hrat1 : Real.exp ((ctx.Δ (ch.b k.castSucc)) ^ (9 / 10 : ℝ)) * (S k).M_max *
        cNorm (P.Z_bdry k.castSucc t) ≤ 1 := by
      have hm_pos : 0 < ctx.Δ (ch.b k.castSucc) := by linarith [ctx.M_cut_ge_two, ch.depth_ge_cut k]
      have hexp1 : Real.exp (-10 * ctx.ε * ctx.Δ (ch.b k.castSucc)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ctx.ε_pos])
      exact ((S k).hratio t ht).trans (by linarith)
    have hdiff_le : ‖M_can k t p q - ((ctx.T (ch.b k.castSucc) (ch.b k.succ) p q : ℝ) : ℂ)‖ ≤
        Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b k.castSucc)) :=
      hd.trans ((mul_le_of_le_one_right (norm_nonneg _) hrat1).trans hT_le)
    have hT_ent : ‖((ctx.T (ch.b k.castSucc) (ch.b k.succ) p q : ℝ) : ℂ)‖ ≤
        Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b k.castSucc)) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (ArmBlockCtx.abs_entry_le_eucOpNorm _ p q).trans hT_le
    calc ‖M_can k t p q‖ = ‖(M_can k t p q - ((ctx.T (ch.b k.castSucc) (ch.b k.succ) p q : ℝ) : ℂ)) +
            ((ctx.T (ch.b k.castSucc) (ch.b k.succ) p q : ℝ) : ℂ)‖ := by abel_nf
      _ ≤ ‖M_can k t p q - ((ctx.T (ch.b k.castSucc) (ch.b k.succ) p q : ℝ) : ℂ)‖ +
            ‖((ctx.T (ch.b k.castSucc) (ch.b k.succ) p q : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b k.castSucc)) := by linarith
  let P_can : ArmBlockCtx.LargeBlockPropData ch := {
    Z_bdry := P.Z_bdry, Z_blk := P.Z_blk, M_blk := M_can, err := P.err,
    Z_zero_eq := P.Z_zero_eq, Z_bdry_zero := P.Z_bdry_zero, Z_bdry_real := P.Z_bdry_real,
    Z_bdry_diff := P.Z_bdry_diff, Z_blk_diff := P.Z_blk_diff, Z_blk_start := P.Z_blk_start,
    Z_blk_end := P.Z_blk_end, Z_blk_real := P.Z_blk_real, Z_blk_step := P.Z_blk_step,
    M_blk_diff := hM_diff, M_blk_det := hM_det, M_blk_deriv := hM_deriv, M_blk_entry_le := hM_entry,
    err_le := P.err_le, telescope_eq := P.telescope_eq, Z_bdry_err_le := P.Z_bdry_err_le,
    Z_bdry_le := P.Z_bdry_le, Z_blk_le := P.Z_blk_le, X_blk_le := P.X_blk_le, X_bdry_err_le := P.X_bdry_err_le
  }
  refine ⟨P_can, rfl, rfl, ?_⟩
  intro orb' t₀ ht₀ horb' hmatch
  have ht₀_ball : (t₀ : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := by
    simpa [mem_ball, dist_zero_right] using ht₀
  have hspec := glueArmZ_spec P ht₀_ball
  have hblk_tr : ∀ k : Fin ch.K, M_can k (t₀ : ℂ) =
      cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' (ch.b k.castSucc : ℤ) (ch.b k.succ : ℤ)) := fun k => by
    have ht_k : (t₀ : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) :=
      ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k) ctx.ε_pos.le)) ht₀_ball
    have ha_le : ((min (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) ≤ (ch.b k.castSucc : ℤ) := by exact_mod_cast min_le_left _ _
    have hb_ge : (ch.b k.castSucc : ℤ) ≤ ((max (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) := by exact_mod_cast le_max_left _ _
    have hseg_sub : ∀ i : ℤ, ((min (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) ≤ i →
        i ≤ ((max (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) →
        ((min ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) ≤ i ∧ i ≤ ((max ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) := fun i hi1 hi2 => by
      have hi_nn : 0 ≤ i := le_trans (Int.natCast_nonneg _) hi1
      have h1 : inSeg (ch.b k.castSucc) (ch.b k.succ) i.toNat := ⟨by omega, by omega⟩
      have h2 : inSeg ctx.p (ch.b k.succ) i.toNat := ch.inSeg_mono (Nat.le_succ _) h1
      have h3 : inSeg ctx.p (ch.b (Fin.last ch.K)) i.toNat := by
        rcases ch.monotone_arm with hinc | hdec
        · have hle1 : ctx.p ≤ ch.b k.succ := by rw [← ch.b_zero]; exact (chain_mono_le ch (Fin.zero_le _)).1 hinc
          have hle2 : ch.b k.succ ≤ ch.b (Fin.last ch.K) := (chain_mono_le ch (Fin.le_last _)).1 hinc
          have h1' := h2.1; have h2' := h2.2
          rw [min_eq_left hle1] at h1'; rw [max_eq_right hle1] at h2'
          exact ⟨by rw [min_eq_left (hle1.trans hle2)]; exact h1', by rw [max_eq_right (hle1.trans hle2)]; exact h2'.trans hle2⟩
        · have hge1 : ch.b k.succ ≤ ctx.p := by rw [← ch.b_zero]; exact (chain_mono_le ch (Fin.zero_le _)).2 hdec
          have hge2 : ch.b (Fin.last ch.K) ≤ ch.b k.succ := (chain_mono_le ch (Fin.le_last _)).2 hdec
          have h1' := h2.1; have h2' := h2.2
          rw [min_eq_right hge1] at h1'; rw [max_eq_left hge1] at h2'
          exact ⟨by rw [min_eq_right (hge2.trans hge1)]; exact hge2.trans h1', by rw [max_eq_left (hge2.trans hge1)]; exact h2'⟩
      exact ⟨by have := h3.1; omega, by have := h3.2; omega⟩
    have hmatch_k : ∀ i : ℤ, ((min (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) ≤ i →
        i ≤ ((max (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) →
        ((S k).Φ i (P.Z_bdry k.castSucc (t₀ : ℂ))).1.im = 0 ∧
        ((S k).Φ i (P.Z_bdry k.castSucc (t₀ : ℂ))).2.im = 0 ∧
        (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (ctx.orb i) ∧
        (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (ctx.orb i) = ((S k).Φ i (P.Z_bdry k.castSucc (t₀ : ℂ))).2.re ∧
        (∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (ctx.orb i) =
          ((S k).Φ i (P.Z_bdry k.castSucc (t₀ : ℂ))).1.re) ∧
        |((S k).Φ i (P.Z_bdry k.castSucc (t₀ : ℂ))).2.re| < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ := fun i hi1 hi2 => by
      have hi_nn : 0 ≤ i := le_trans (Int.natCast_nonneg _) hi1
      have hin : inSeg (ch.b k.castSucc) (ch.b k.succ) i.toNat := ⟨by omega, by omega⟩
      have hgl : glueArmZ P (t₀ : ℂ) i = (S k).Φ i (P.Z_bdry k.castSucc (t₀ : ℂ)) := by
        rw [← Int.toNat_of_nonneg hi_nn, hspec.1 k i.toNat hin, (S k).hZ_sync i.toNat hin (t₀ : ℂ) ht_k]
      rw [← hgl]
      exact hmatch i (hseg_sub i hi1 hi2).1 (hseg_sub i hi1 hi2).2
    have horb_gc : ∀ i : ℤ, ctx.orb i ∈ F.goodCarrier k_s ∧ ctx.orb (i + 1) = (F.sec k_s).returnMap (ctx.orb i) :=
      fun i => ⟨(ctx.hcons.2 i).1, (ctx.hcons.2 i).2.2.1⟩
    exact holo_seg_jacobian_eq_transferMat SD ha_le hb_ge horb_gc horb'
      (S k).hΦa (fun i hi => ((S k).hΦreg i hi).2.1) (fun i hi => ((S k).hΦreg i hi).2.2.2)
      (S k).hΦstep ((S k).hZprev_mem (t₀ : ℂ) ht_k) hmatch_k (ch.b k.succ : ℤ)
      (Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_right _ _, by exact_mod_cast le_max_right _ _⟩)
  have hdet' : ∀ t : ℤ, ((F.sec k_s).returnDeriv (orb' t)).det = 1 :=
    fun t => (SD.good_germs (orb' t) (horb' t).1).2.2.2.2.1
  have hcomp : ∀ (n : ℕ) (hn : n ≤ ch.K),
      armComposeMat (fun k : Fin n => M_can ⟨k.val, by omega⟩ (t₀ : ℂ)) =
        cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' (ch.b 0 : ℤ) (ch.b ⟨n, by omega⟩ : ℤ)) := fun n => by
    induction n with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (ch.K + 1)) = 0 := rfl
      rw [h0]; simp only [armComposeMat, transferMat, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, forwardTransfer]
      ext p q; fin_cases p <;> fin_cases q <;> simp [cMatOfReal]
    | succ m ih =>
      intro hm; dsimp only [armComposeMat]
      have hlast_eq : (⟨(Fin.last m).val, by omega⟩ : Fin ch.K) = ⟨m, by omega⟩ := Fin.ext rfl
      rw [hlast_eq, hblk_tr ⟨m, by omega⟩]
      have hcast_eq : (fun k : Fin m => M_can ⟨k.castSucc.val, by omega⟩ (t₀ : ℂ)) =
          fun k : Fin m => M_can ⟨k.val, by omega⟩ (t₀ : ℂ) := rfl
      have hmc : (⟨m, by omega⟩ : Fin ch.K).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
      have hms : (⟨m, by omega⟩ : Fin ch.K).succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
      rw [hcast_eq, ih (by omega), ← cMatOfReal_mul', hmc, hms, transferMat_mul_of_det_one hdet']
  simpa only [ch.b_zero, Fin.last] using hcomp ch.K le_rfl

/-- Full-arm real branch consistency: if `orb'` matches `t₀ • X₀ p` at `p` with `orb' p ∉ B_torus`
and the single-point `stepBound⁻¹` ball condition holds at `max p b_end`, then `orb'` matches
`glueArmZ P (t₀ : ℂ)` at EVERY `i ∈ [min p b_end, max p b_end]`. -/
theorem arm_real_branch_match {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (n : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift n → ∀ m : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (m : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (n + 1))
    (hB_avoid : ∀ (n : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift n)
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (P : ArmBlockCtx.LargeBlockPropData ch)
    {orb' : ℤ → Torus} {t₀ : ℝ}
    (ht₀ : |t₀| < Real.exp (ctx.ε * ctx.M_cut))
    (horb' : ∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i))
    (hnotB : orb' (ctx.p : ℤ) ∉ B_torus)
    (hmax_ball :
      let m_end : ℕ := max ctx.p (ch.b (Fin.last ch.K))
      (glueArmZ P (t₀ : ℂ) (m_end : ℤ)).1.re ^ 2 + (glueArmZ P (t₀ : ℂ) (m_end : ℤ)).2.re ^ 2 <
        ((F.sec k_s).stepBound (ctx.orb (m_end : ℤ)))⁻¹ ^ 2)
    (hanchor : (F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
      (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (t₀ • ctx.X₀ ctx.p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
        (t₀ • ctx.X₀ ctx.p).1) :
    ∀ i : ℤ, ((min ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) ≤ i →
      i ≤ ((max ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) →
      (glueArmZ P (t₀ : ℂ) i).1.im = 0 ∧ (glueArmZ P (t₀ : ℂ) i).2.im = 0 ∧
      (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (ctx.orb i) ∧
      (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (ctx.orb i) = (glueArmZ P (t₀ : ℂ) i).2.re ∧
      (∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (ctx.orb i) = (glueArmZ P (t₀ : ℂ) i).1.re) ∧
      |(glueArmZ P (t₀ : ℂ) i).2.re| < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ := by
  have ht₀_ball : (t₀ : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := by
    simpa [mem_ball, dist_zero_right] using ht₀
  have hspec := glueArmZ_spec P ht₀_ball
  let b_end := ch.b (Fin.last ch.K)
  have hZ_real : ∀ i : ℤ, ((min ctx.p b_end : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p b_end : ℕ) : ℤ) →
      (glueArmZ P (t₀ : ℂ) i).1.im = 0 ∧ (glueArmZ P (t₀ : ℂ) i).2.im = 0 := fun i hi1 hi2 => by
    by_cases hlt : i < ((max ctx.p b_end : ℕ) : ℤ)
    · have hi_nn : 0 ≤ i := le_trans (Int.natCast_nonneg _) hi1
      obtain ⟨k, hk1, hk2⟩ := exists_arm_block_of_lt ch (i := i.toNat) (by omega) (by omega)
      rw [← Int.toNat_of_nonneg hi_nn, hspec.1 k i.toNat ⟨hk1, hk2.le⟩]
      exact P.Z_blk_real k i.toNat ⟨hk1, hk2.le⟩ t₀
        (ht₀.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k) ctx.ε_pos.le)))
    · have hi_eq : i = ((max ctx.p b_end : ℕ) : ℤ) := by omega
      rw [hi_eq]
      by_cases hpb : ctx.p ≤ b_end
      · rw [max_eq_right hpb, show b_end = ch.b (Fin.last ch.K) from rfl, hspec.2.1 (Fin.last ch.K)]
        exact P.Z_bdry_real (Fin.last ch.K) t₀ ht₀
      · rw [max_eq_left (by omega), ← ch.b_zero, hspec.2.1 0]
        exact P.Z_bdry_real 0 t₀ ht₀
  have hZ_small : ∀ i : ℤ, ((min ctx.p b_end : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p b_end : ℕ) : ℤ) →
      (glueArmZ P (t₀ : ℂ) i).1.re ^ 2 + (glueArmZ P (t₀ : ℂ) i).2.re ^ 2 <
        ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 := fun i hi1 hi2 => by
    by_cases hlt : i < ((max ctx.p b_end : ℕ) : ℤ)
    · have hst := (hspec.2.2 i hi1 hlt).1
      have hre := hZ_real i hi1 hi2
      have h1 : ‖(glueArmZ P (t₀ : ℂ) i).1‖ ^ 2 = (glueArmZ P (t₀ : ℂ) i).1.re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre.1]; ring
      have h2 : ‖(glueArmZ P (t₀ : ℂ) i).2‖ ^ 2 = (glueArmZ P (t₀ : ℂ) i).2.re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre.2]; ring
      rwa [h1, h2] at hst
    · rw [show i = ((max ctx.p b_end : ℕ) : ℤ) by omega]; exact hmax_ball
  have hanc : (F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
      (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) =
        (glueArmZ P (t₀ : ℂ) (ctx.p : ℤ)).2.re ∧
      ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
        (glueArmZ P (t₀ : ℂ) (ctx.p : ℤ)).1.re := by
    have hp_eq : glueArmZ P (t₀ : ℂ) (ctx.p : ℤ) = (t₀ : ℂ) • ctx.X₀_c ctx.p := by
      conv_lhs => rw [← ch.b_zero]
      rw [hspec.2.1 0, P.Z_zero_eq]
    rw [hp_eq]
    simpa [ArmBlockCtx.X₀_c, Complex.ofReal_mul] using hanchor
  have horb_gc : ∀ i : ℤ, ctx.orb i ∈ F.goodCarrier k_s ∧ ctx.orb (i + 1) = (F.sec k_s).returnMap (ctx.orb i) :=
    fun i => ⟨(ctx.hcons.2 i).1, (ctx.hcons.2 i).2.2.1⟩
  have hseg := real_branch_consistency_seg SD hB0 hB_step hB_avoid
    (by exact_mod_cast min_le_left ctx.p b_end) (by exact_mod_cast le_max_left ctx.p b_end)
    horb_gc horb' hnotB hZ_real hZ_small (fun i hi1 hi2 => (hspec.2.2 i hi1 hi2).2) hanc
  intro i hi1 hi2
  have hre := hZ_real i hi1 hi2
  have hsm := hZ_small i hi1 hi2
  have hbr := hseg i hi1 hi2
  have hB2 : 2 ≤ (F.sec k_s).stepBound (ctx.orb i) := (SD.germ_spec (horb_gc i).1).1
  have habs2 : |(glueArmZ P (t₀ : ℂ) i).2.re| < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ := by
    have hsq : |(glueArmZ P (t₀ : ℂ) i).2.re| ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (glueArmZ P (t₀ : ℂ) i).1.re]
    nlinarith [abs_nonneg (glueArmZ P (t₀ : ℂ) i).2.re, inv_pos.mpr (show 0 < (F.sec k_s).stepBound (ctx.orb i) by linarith)]
  exact ⟨hre.1, hre.2, hbr.1, hbr.2.1, hbr.2.2, habs2⟩

end

end SmallParameterStandardMap.TwoPeak.R18
