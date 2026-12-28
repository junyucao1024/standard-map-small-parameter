module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b3b2a_EndTransferSetup

@[expose] public section

/-!
# `R18` Step 7b1b4a2: Target-Date Real Match, Exponential Decay & Asymptotic Bracket (`R07` L111–137)

Combines `LargeBlockPropData` up to `z = ch.b (Fin.last ch.K)` with one `HasScaleTransferDisks`
+ `single_block_holomorphic_error` step across `inSeg z r` to obtain real branch matching at `r`,
exponential decay `norm2 ζ_r ≤ |t₀| * exp (-(1 - 16 ε) * m_min)`, and asymptotic bracket
`|det2 (ctx.E r) ζ_r - t₀| ≤ (|t₀| + 2 * |t₀|^2) * exp (-3 ε * m_min)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 2. Final Single-Block Decay, Bracket & Real Branch Match at Target Date `r` -/

private lemma det2_le_norm2_mul (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1
  exact h1

private lemma arm_target_real_match {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (n : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift n → ∀ m : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (m : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (n + 1))
    (hB_avoid : ∀ (n : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift n)
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx} (P : ArmBlockCtx.LargeBlockPropData ch)
    {r : ℕ} (hdir : (r ≤ ch.b (Fin.last ch.K) ∧ ch.b (Fin.last ch.K) ≤ ctx.p) ∨
      (ctx.p ≤ ch.b (Fin.last ch.K) ∧ ch.b (Fin.last ch.K) ≤ r))
    {m_min : ℝ} (hm_cut : ctx.M_cut ≤ m_min) (hm_min_le_mz : m_min ≤ ctx.Δ (ch.b (Fin.last ch.K)))
    (hstep_end : (F.sec k_s).stepBound (ctx.orb ((max ctx.p r : ℕ) : ℤ)) <
      Real.exp ((1 - 17 * ctx.ε) * m_min))
    {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} {orb' : ℤ → Torus} {t₀ : ℝ}
    (ht₀ : |t₀| < Real.exp (ctx.ε * ctx.M_cut))
    (hΦa : Φ (ch.b (Fin.last ch.K) : ℤ) (P.Z_bdry (Fin.last ch.K) (t₀ : ℂ)) =
      P.Z_bdry (Fin.last ch.K) (t₀ : ℂ))
    (hΦ_re : ∀ i ∈ Finset.Icc ((min (ch.b (Fin.last ch.K)) r : ℕ) : ℤ) ((max (ch.b (Fin.last ch.K)) r : ℕ) : ℤ),
      (Φ i (P.Z_bdry (Fin.last ch.K) (t₀ : ℂ))).1.im = 0 ∧ (Φ i (P.Z_bdry (Fin.last ch.K) (t₀ : ℂ))).2.im = 0)
    (hΦstep : ∀ i : ℤ, ((min (ch.b (Fin.last ch.K)) r : ℕ) : ℤ) ≤ i → i < ((max (ch.b (Fin.last ch.K)) r : ℕ) : ℤ) →
      ‖(Φ i (P.Z_bdry (Fin.last ch.K) (t₀ : ℂ))).1‖ ^ 2 + ‖(Φ i (P.Z_bdry (Fin.last ch.K) (t₀ : ℂ))).2‖ ^ 2 <
        ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 ∧
      let x₀ : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Φ i (P.Z_bdry (Fin.last ch.K) (t₀ : ℂ))).1,
        w₀ + (Φ i (P.Z_bdry (Fin.last ch.K) (t₀ : ℂ))).2)
      Φ (i + 1) (P.Z_bdry (Fin.last ch.K) (t₀ : ℂ)) = (shifted.1 - base.1, shifted.2 - base.2))
    (hdecay_c : cNorm (Φ (r : ℤ) (P.Z_bdry (Fin.last ch.K) (t₀ : ℂ))) ≤
      |t₀| * Real.exp (-(1 - 16 * ctx.ε) * m_min))
    (horb' : ∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i))
    (hnotB : orb' (ctx.p : ℤ) ∉ B_torus)
    (hanc : (F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
      (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (t₀ • ctx.X₀ ctx.p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
        (t₀ • ctx.X₀ ctx.p).1) :
    (F.sec k_s).sheet (orb' (r : ℤ)) = (F.sec k_s).sheet (ctx.orb (r : ℤ)) ∧
    (F.sec k_s).energy (orb' (r : ℤ)) - (F.sec k_s).energy (ctx.orb (r : ℤ)) =
      (Φ (r : ℤ) (P.Z_bdry (Fin.last ch.K) (t₀ : ℂ))).2.re ∧
    ∃ m_r : ℤ, F.phaseLift k_s (orb' (r : ℤ)) + (m_r : ℝ) - F.phaseLift k_s (ctx.orb (r : ℤ)) =
      (Φ (r : ℤ) (P.Z_bdry (Fin.last ch.K) (t₀ : ℂ))).1.re := by
  let z : ℕ := ch.b (Fin.last ch.K)
  let Z_z : ℂ × ℂ := P.Z_bdry (Fin.last ch.K) (t₀ : ℂ)
  have hε_pos : 0 < ctx.ε := ctx.ε_pos
  have hε_lt : 25 * ctx.ε < 1 := by
    have : 25 * ctx.ε = ctx.κ := by dsimp only [ArmBlockCtx.ε, armPropEps]; ring
    linarith [ctx.hκ_lt1]
  have hm_pos : 0 < m_min := by linarith [ctx.M_cut_ge_two]
  have hC5_ge4 : 4 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two]
  have ht₀_ball : (t₀ : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀
  have ht₀_exp_m : |t₀| < Real.exp (ctx.ε * m_min) :=
    ht₀.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_cut hε_pos.le))
  have hsp := glueArmZ_spec P ht₀_ball
  let Z_tot (i : ℤ) : ℂ × ℂ :=
    if ((min z r : ℕ) : ℤ) ≤ i ∧ i ≤ ((max z r : ℕ) : ℤ) then Φ i Z_z else glueArmZ P (t₀ : ℂ) i
  have hZt_blk : ∀ i : ℤ, ((min z r : ℕ) : ℤ) ≤ i → i ≤ ((max z r : ℕ) : ℤ) → Z_tot i = Φ i Z_z :=
    fun i hi1 hi2 => by simp only [Z_tot, hi1, hi2, and_self, ↓reduceIte]
  have hZt_arm : ∀ i : ℤ, ((min ctx.p z : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p z : ℕ) : ℤ) →
      Z_tot i = glueArmZ P (t₀ : ℂ) i := fun i hi1 hi2 => by
    by_cases hmem : ((min z r : ℕ) : ℤ) ≤ i ∧ i ≤ ((max z r : ℕ) : ℤ)
    · have hiz : i = (z : ℤ) := by rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      subst hiz; rw [hZt_blk (z : ℤ) (by exact_mod_cast min_le_left z r) (by exact_mod_cast le_max_left z r), hΦa]
      exact (hsp.2.1 (Fin.last ch.K)).symm
    · simp only [Z_tot, hmem, ↓reduceIte]
  have hZt_re : ∀ i : ℤ, ((min ctx.p r : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p r : ℕ) : ℤ) →
      (Z_tot i).1.im = 0 ∧ (Z_tot i).2.im = 0 := fun i hi1 hi2 => by
    by_cases hmem : ((min z r : ℕ) : ℤ) ≤ i ∧ i ≤ ((max z r : ℕ) : ℤ)
    · rw [hZt_blk i hmem.1 hmem.2]; exact hΦ_re i (Finset.mem_Icc.mpr hmem)
    · rw [show Z_tot i = glueArmZ P (t₀ : ℂ) i by simp only [Z_tot, hmem, ↓reduceIte]]
      exact glueArmZ_real_all P ht₀ i
  have hZt_small : ∀ i : ℤ, ((min ctx.p r : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p r : ℕ) : ℤ) →
      (Z_tot i).1.re ^ 2 + (Z_tot i).2.re ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 := fun i hi1 hi2 => by
    have hre := hZt_re i hi1 hi2
    by_cases hlt : i < ((max ctx.p r : ℕ) : ℤ)
    · by_cases hblk_i : ((min z r : ℕ) : ℤ) ≤ i ∧ i < ((max z r : ℕ) : ℤ)
      · rw [hZt_blk i hblk_i.1 hblk_i.2.le]
        have hst := (hΦstep i hblk_i.1 hblk_i.2).1
        have hre_i := hΦ_re i (Finset.mem_Icc.mpr ⟨hblk_i.1, hblk_i.2.le⟩)
        rw [Complex.sq_norm, Complex.normSq_apply, hre_i.1, Complex.sq_norm, Complex.normSq_apply, hre_i.2] at hst
        linarith
      · have harm_i : ((min ctx.p z : ℕ) : ℤ) ≤ i ∧ i < ((max ctx.p z : ℕ) : ℤ) := by
          rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        rw [hZt_arm i harm_i.1 harm_i.2.le]
        have hst := (hsp.2.2 i harm_i.1 harm_i.2).1
        have hre' := glueArmZ_real_all P ht₀ i
        rw [Complex.sq_norm, Complex.normSq_apply, hre'.1, Complex.sq_norm, Complex.normSq_apply, hre'.2] at hst
        linarith
    · have hieq : i = ((max ctx.p r : ℕ) : ℤ) := by omega
      subst hieq
      have hB_pos : 0 < (F.sec k_s).stepBound (ctx.orb ((max ctx.p r : ℕ) : ℤ)) := by
        have := (SD.germ_spec (ctx.hcons.2 ((max ctx.p r : ℕ) : ℤ)).1).1; linarith
      have hexp_lt : Real.exp (-(1 - 17 * ctx.ε) * m_min) <
          ((F.sec k_s).stepBound (ctx.orb ((max ctx.p r : ℕ) : ℤ)))⁻¹ := by
        rw [show -(1 - 17 * ctx.ε) * m_min = -((1 - 17 * ctx.ε) * m_min) by ring, Real.exp_neg]
        exact inv_strictAnti₀ hB_pos hstep_end
      have hcNorm_lt : cNorm (Z_tot ((max ctx.p r : ℕ) : ℤ)) <
          ((F.sec k_s).stepBound (ctx.orb ((max ctx.p r : ℕ) : ℤ)))⁻¹ := by
        rcases hdir with ⟨hrz, hzp⟩ | ⟨hpz, hzr⟩
        · have hmax_p : max ctx.p r = ctx.p := max_eq_left (hrz.trans hzp)
          have hZ_p : Z_tot (ctx.p : ℤ) = (t₀ : ℂ) • ctx.X₀_c ctx.p := by
            rw [hZt_arm (ctx.p : ℤ) (by exact_mod_cast min_le_left ctx.p z) (by exact_mod_cast le_max_left ctx.p z)]
            conv_lhs => rw [← ch.b_zero]
            rw [hsp.2.1 0, P.Z_zero_eq]
          have hΔp_ge : m_min ≤ ctx.Δ ctx.p :=
            hm_min_le_mz.trans (ch.running_min (Fin.last ch.K) ctx.p ⟨min_le_left _ _, le_max_left _ _⟩)
          have hp_raw : cNorm (Z_tot (ctx.p : ℤ)) ≤ ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 * |t₀| * Real.exp (-ctx.Δ ctx.p) := by
            have h1 := P.Z_bdry_le 0 (t₀ : ℂ) (by simpa only [Fin.val_zero, ↓reduceDIte] using ht₀_ball)
            rw [P.Z_zero_eq, ch.b_zero, Complex.norm_real, Real.norm_eq_abs] at h1
            rwa [hZ_p]
          have hp1 : 2 * ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 ≤ Real.exp (13 * ctx.ε * ctx.Δ ctx.p) :=
            poly_le_exp_of_ge (by positivity) (by linarith) (by positivity) (ctx.M_cut_ge_p1.trans (hm_cut.trans hΔp_ge))
          have hle_p : cNorm (Z_tot (ctx.p : ℤ)) ≤ (1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - 13 * ctx.ε) * m_min) := by
            calc cNorm (Z_tot (ctx.p : ℤ))
                ≤ (1 / 2 : ℝ) * (2 * ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5) * |t₀| * Real.exp (-ctx.Δ ctx.p) := by linarith
              _ ≤ (1 / 2 : ℝ) * Real.exp (13 * ctx.ε * ctx.Δ ctx.p) * |t₀| * Real.exp (-ctx.Δ ctx.p) := by
                  have := mul_le_mul_of_nonneg_left hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (abs_nonneg _)) (Real.exp_pos _).le
              _ = (1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - 13 * ctx.ε) * ctx.Δ ctx.p) := by
                  have hex : Real.exp (13 * ctx.ε * ctx.Δ ctx.p) * Real.exp (-ctx.Δ ctx.p) =
                      Real.exp (-(1 - 13 * ctx.ε) * ctx.Δ ctx.p) := by rw [← Real.exp_add]; congr 1; ring
                  calc (1 / 2 : ℝ) * Real.exp (13 * ctx.ε * ctx.Δ ctx.p) * |t₀| * Real.exp (-ctx.Δ ctx.p)
                      = (1 / 2 : ℝ) * |t₀| * (Real.exp (13 * ctx.ε * ctx.Δ ctx.p) * Real.exp (-ctx.Δ ctx.p)) := by ring
                    _ = _ := by rw [hex]
              _ ≤ (1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - 13 * ctx.ε) * m_min) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
          rw [hmax_p] at hexp_lt ⊢
          calc cNorm (Z_tot (ctx.p : ℤ))
              ≤ (1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - 13 * ctx.ε) * m_min) := hle_p
            _ ≤ Real.exp (ctx.ε * m_min) * Real.exp (-(1 - 13 * ctx.ε) * m_min) := by
                have := ht₀_exp_m.le; nlinarith [Real.exp_pos (-(1 - 13 * ctx.ε) * m_min), Real.exp_pos (ctx.ε * m_min)]
            _ = Real.exp (-(1 - 14 * ctx.ε) * m_min) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(1 - 17 * ctx.ε) * m_min) := Real.exp_le_exp.mpr (by nlinarith)
            _ < _ := hexp_lt
        · have hmax_r : max ctx.p r = r := max_eq_right (hpz.trans hzr)
          rw [hmax_r] at hexp_lt ⊢
          rw [hZt_blk (r : ℤ) (by exact_mod_cast min_le_right z r) (by exact_mod_cast le_max_right z r)]
          calc cNorm (Φ (r : ℤ) Z_z)
              ≤ |t₀| * Real.exp (-(1 - 16 * ctx.ε) * m_min) := hdecay_c
            _ ≤ Real.exp (ctx.ε * m_min) * Real.exp (-(1 - 16 * ctx.ε) * m_min) :=
                mul_le_mul_of_nonneg_right ht₀_exp_m.le (Real.exp_pos _).le
            _ = Real.exp (-(1 - 17 * ctx.ε) * m_min) := by rw [← Real.exp_add]; congr 1; ring
            _ < _ := hexp_lt
      have hsq := pow_lt_pow_left₀ hcNorm_lt (cNorm_nonneg _) two_ne_zero
      rw [cNorm_sq] at hsq; unfold cNormSq at hsq
      rw [Complex.sq_norm, Complex.normSq_apply, hre.1, Complex.sq_norm, Complex.normSq_apply, hre.2] at hsq
      linarith
  have hZt_step : ∀ i : ℤ, ((min ctx.p r : ℕ) : ℤ) ≤ i → i < ((max ctx.p r : ℕ) : ℤ) →
      let x₀ : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Z_tot i).1, w₀ + (Z_tot i).2)
      Z_tot (i + 1) = (shifted.1 - base.1, shifted.2 - base.2) := fun i hi1 hi2 => by
    by_cases hblk_i : ((min z r : ℕ) : ℤ) ≤ i ∧ i < ((max z r : ℕ) : ℤ)
    · rw [hZt_blk i hblk_i.1 hblk_i.2.le, hZt_blk (i + 1) (by omega) hblk_i.2]
      exact (hΦstep i hblk_i.1 hblk_i.2).2
    · have harm_i : ((min ctx.p z : ℕ) : ℤ) ≤ i ∧ i < ((max ctx.p z : ℕ) : ℤ) := by
        rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rw [hZt_arm i harm_i.1 harm_i.2.le, hZt_arm (i + 1) (by omega) harm_i.2]
      exact (hsp.2.2 i harm_i.1 harm_i.2).2
  have hZt_anc : (F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
      (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (Z_tot (ctx.p : ℤ)).2.re ∧
      ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
        (Z_tot (ctx.p : ℤ)).1.re := by
    have hp_eq : Z_tot (ctx.p : ℤ) = (t₀ : ℂ) • ctx.X₀_c ctx.p := by
      rw [hZt_arm (ctx.p : ℤ) (by exact_mod_cast min_le_left ctx.p z) (by exact_mod_cast le_max_left ctx.p z)]
      conv_lhs => rw [← ch.b_zero]
      rw [hsp.2.1 0, P.Z_zero_eq]
    rw [hp_eq]; simpa [ArmBlockCtx.X₀_c, Complex.ofReal_mul] using hanc
  have hbr := real_branch_consistency_seg SD hB0 hB_step hB_avoid
    (by exact_mod_cast min_le_left ctx.p r) (by exact_mod_cast le_max_left ctx.p r)
    (fun i => ⟨(ctx.hcons.2 i).1, (ctx.hcons.2 i).2.2.1⟩) horb' hnotB hZt_re hZt_small hZt_step hZt_anc
  have hbr_r := hbr (r : ℤ) (by exact_mod_cast min_le_right ctx.p r) (by exact_mod_cast le_max_right ctx.p r)
  rwa [hZt_blk (r : ℤ) (by exact_mod_cast min_le_right z r) (by exact_mod_cast le_max_right z r)] at hbr_r

/-- Combines a monotone `LargeBlockPropData` chain ending at `z = ch.b (Fin.last ch.K)` with one
`HasScaleTransferDisks` + `single_block_holomorphic_error` step across `inSeg z r` (where
`m_min ≤ ctx.Δ i ≤ (1 + ctx.ε / 4) * m_min` and `ctx.M_cut ≤ m_min`), establishing:
1. real branch matching of `orb'` at `r` with `ζ_r := ((Φ r Z_z).1.re, (Φ r Z_z).2.re)`,
2. exponential decay `norm2 ζ_r ≤ |t₀| * exp (-(1 - 16 * ctx.ε) * m_min)`,
3. asymptotic bracket `|det2 (ctx.E r) ζ_r - t₀| ≤ (|t₀| + 2 * |t₀|^2) * exp (-3 * ctx.ε * m_min)`. -/
theorem arm_target_decay_and_bracket {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (n : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift n → ∀ m : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (m : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (n + 1))
    (hB_avoid : ∀ (n : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift n)
    {ctx : ArmBlockCtx SD}
    {ch : ArmBlockCtx.LargeBlockChain ctx} (P : ArmBlockCtx.LargeBlockPropData ch)
    {r : ℕ} (hrj : r ≤ ctx.j)
    (hdir : (r ≤ ch.b (Fin.last ch.K) ∧ ch.b (Fin.last ch.K) ≤ ctx.p) ∨
            (ctx.p ≤ ch.b (Fin.last ch.K) ∧ ch.b (Fin.last ch.K) ≤ r))
    {m_min : ℝ} (hm_cut : ctx.M_cut ≤ m_min)
    (hlo : ∀ i : ℕ, inSeg (ch.b (Fin.last ch.K)) r i → m_min ≤ ctx.Δ i)
    (hhi : ∀ i : ℕ, inSeg (ch.b (Fin.last ch.K)) r i → ctx.Δ i ≤ (1 + ctx.ε / 4) * m_min)
    (hstep_end : (F.sec k_s).stepBound (ctx.orb ((max ctx.p r : ℕ) : ℤ)) <
      Real.exp ((1 - 17 * ctx.ε) * m_min))
    {orb' : ℤ → Torus} {t₀ : ℝ} (ht₀ : |t₀| < Real.exp (ctx.ε * ctx.M_cut))
    (horb' : ∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i))
    (hnotB : orb' (ctx.p : ℤ) ∉ B_torus)
    (hanc : (F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
      (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (t₀ • ctx.X₀ ctx.p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
        (t₀ • ctx.X₀ ctx.p).1) :
    ∃ ζ_r : ℝ × ℝ,
      (F.sec k_s).sheet (orb' (r : ℤ)) = (F.sec k_s).sheet (ctx.orb (r : ℤ)) ∧
      (F.sec k_s).energy (orb' (r : ℤ)) - (F.sec k_s).energy (ctx.orb (r : ℤ)) = ζ_r.2 ∧
      (∃ m_r : ℤ, F.phaseLift k_s (orb' (r : ℤ)) + (m_r : ℝ) - F.phaseLift k_s (ctx.orb (r : ℤ)) = ζ_r.1) ∧
      norm2 ζ_r ≤ |t₀| * Real.exp (-(1 - 16 * ctx.ε) * m_min) ∧
      |det2 (ctx.E r) ζ_r - t₀| ≤ (|t₀| + 2 * |t₀| ^ 2) * Real.exp (-3 * ctx.ε * m_min) := by
  let z : ℕ := ch.b (Fin.last ch.K)
  have hzj : z ≤ ctx.j := ch.b_le_j (Fin.last ch.K)
  have hε_pos : 0 < ctx.ε := ctx.ε_pos
  have h25ε : 25 * ctx.ε = ctx.κ := by dsimp only [ArmBlockCtx.ε, armPropEps]; ring
  have hε_lt : 25 * ctx.ε < 1 := by linarith [ctx.hκ_lt1]
  have hm2 : 2 ≤ m_min := ctx.M_cut_ge_two.trans hm_cut
  have hm_pos : 0 < m_min := by linarith
  have hz_mem : inSeg z r z := ⟨min_le_left _ _, le_max_left _ _⟩
  have hr_mem : inSeg z r r := ⟨min_le_right _ _, le_max_right _ _⟩
  set m_z : ℝ := ctx.Δ z
  have hm_min_le_mz : m_min ≤ m_z := hlo z hz_mem
  have hmz_le : m_z ≤ (1 + ctx.ε / 4) * m_min := hhi z hz_mem
  have hΔr_le : ctx.Δ r ≤ (1 + ctx.ε / 4) * m_min := hhi r hr_mem
  have hmz_cut : ctx.M_cut ≤ m_z := hm_cut.trans hm_min_le_mz
  have hC4_ge2 : 2 ≤ ctx.C_4 := ctx.C_4_ge_two
  have hC5_ge4 : 4 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith
  -- 1. Operator norm bound `eucOpNorm (ctx.T z i) ≤ exp ((5 / 2) * ε * m_min)` on `inSeg z r`.
  have hCT_exp : ctx.C_T * (2 + m_min) ^ ctx.C_T ≤ Real.exp (2 * ctx.ε * m_min) := by
    have hden_pos : 0 < 1 - Real.exp (-8 * ctx.ε) := by
      have : Real.exp (-8 * ctx.ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hden_le1 : 1 - Real.exp (-8 * ctx.ε) ≤ 1 := by linarith [Real.exp_pos (-8 * ctx.ε)]
    have hC_le : ctx.C_T ≤ ctx.C_4 / (1 - Real.exp (-8 * ctx.ε)) :=
      ctx.C_T_le_C_4.trans (le_div_iff₀ hden_pos |>.mpr (by nlinarith))
    have hpow : (2 + m_min) ^ ctx.C_T ≤ (2 + m_min) ^ ctx.C_4 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) ctx.C_T_le_C_4
    calc ctx.C_T * (2 + m_min) ^ ctx.C_T
        ≤ (ctx.C_4 / (1 - Real.exp (-8 * ctx.ε))) * (2 + m_min) ^ ctx.C_4 :=
          mul_le_mul hC_le hpow (by positivity) (by positivity)
      _ ≤ Real.exp (2 * ctx.ε * m_min) :=
          poly_le_exp_of_ge (by positivity) (by linarith) (by positivity) (ctx.M_cut_ge_p3.trans hm_cut)
  have hT_le : ∀ i : ℕ, inSeg z r i → eucOpNorm (ctx.T z i) ≤ Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) := fun i hi => by
    have hij : i ≤ ctx.j := hi.2.trans (max_le hzj hrj)
    have hmin_i : ∀ u : ℕ, min z i ≤ u → u ≤ max z i → m_min ≤ ctx.Δ u := fun u hu1 hu2 =>
      hlo u ⟨by dsimp only [inSeg] at hi; omega, by dsimp only [inSeg] at hi; omega⟩
    have hT := ctx.htri hzj hij hmin_i
    rw [abs_of_pos hm_pos] at hT
    calc eucOpNorm (ctx.T z i)
        ≤ ctx.C_T * (2 + m_min) ^ ctx.C_T * Real.exp (m_z + ctx.Δ i - 2 * m_min) := hT
      _ ≤ Real.exp (2 * ctx.ε * m_min) * Real.exp ((1 / 2 : ℝ) * ctx.ε * m_min) :=
          mul_le_mul hCT_exp (Real.exp_le_exp.mpr (by linarith [hhi i hi])) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) := by rw [← Real.exp_add]; congr 1; ring
  -- 2. Obtain `HasScaleTransferDisks` `(Φ, DΦ)` on `I_seg = [min z r, max z r]` at scale `m_min`.
  let a_blk : ℕ := min z r
  let b_blk : ℕ := max z r
  have hab : a_blk ≤ b_blk := min_le_max
  have hbj : b_blk ≤ ctx.j := max_le hzj hrj
  have hΔ_le2m : ∀ i : ℕ, a_blk ≤ i → i ≤ b_blk → ctx.Δ i ≤ 2 * m_min := fun i hi1 hi2 => by
    have := hhi i ⟨hi1, hi2⟩; nlinarith
  have hwin := block_within_end_window ctx.hCB hab hbj ctx.hdepth (ctx.M_cut_ge_win.trans hm_cut) hΔ_le2m
  let I_seg : Finset ℤ := Finset.Icc (a_blk : ℤ) (b_blk : ℤ)
  have h₁ : (a_blk : ℤ) ≤ (z : ℤ) := by exact_mod_cast min_le_left z r
  have h₂ : (z : ℤ) ≤ (b_blk : ℤ) := by exact_mod_cast le_max_left z r
  let h_ne : I_seg.Nonempty := ⟨(z : ℤ), Finset.mem_Icc.mpr ⟨h₁, h₂⟩⟩
  let M_max : ℝ := Finset.sup' I_seg h_ne (fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) i))
  let rad : ℝ := Real.exp (-(m_min ^ (9 / 10 : ℝ))) / M_max
  have hM_ge1 : 1 ≤ M_max := by
    have h1 : eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) (z : ℤ)) = 1 := by
      rw [show transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) (z : ℤ) = 1 by simp [transferMat, forwardTransfer]]
      exact sl2OpNorm_one
    exact h1 ▸ Finset.le_sup' (f := fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) i))
      (Finset.mem_Icc.mpr ⟨h₁, h₂⟩)
  have hM_le : M_max ≤ Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) :=
    Finset.sup'_le h_ne _ fun i hi => by
      rw [Finset.mem_Icc] at hi; rw [show i = (i.toNat : ℤ) by omega]
      exact hT_le i.toNat ⟨by omega, by omega⟩
  have hrad_pos : 0 < rad := div_pos (Real.exp_pos _) (by linarith)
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
          eucOpNorm T_ai * (Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm ζ)) := by
    rcases hwin with hL | hR
    · exact ctx.hdisk0 m_min (ctx.M_cut_ge_m_cut.trans hm_cut) (a_blk : ℤ) (b_blk : ℤ) (z : ℤ) h₁ h₂
        (by simpa only [sub_zero, Int.natAbs_natCast] using (hL a_blk le_rfl hab).trans (le_mul_of_one_le_left (by positivity) ctx.hW1))
        (by simpa only [sub_zero, Int.natAbs_natCast] using (hL b_blk hab le_rfl).trans (le_mul_of_one_le_left (by positivity) ctx.hW1))
    · exact ctx.hdiskj m_min (ctx.M_cut_ge_m_cut.trans hm_cut) (a_blk : ℤ) (b_blk : ℤ) (z : ℤ) h₁ h₂
        (by rw [show ((a_blk : ℤ) - (ctx.j : ℤ)).natAbs = ctx.j - a_blk by omega]; exact (hR a_blk le_rfl hab).trans (le_mul_of_one_le_left (by positivity) ctx.hW1))
        (by rw [show ((b_blk : ℤ) - (ctx.j : ℤ)).natAbs = ctx.j - b_blk by omega]; exact (hR b_blk hab le_rfl).trans (le_mul_of_one_le_left (by positivity) ctx.hW1))
  obtain ⟨Φ, DΦ, hΦa, hΦreg, hΦstep, hΦder⟩ := hdisk_ex
  -- 3. Bound `Z_z := P.Z_bdry (Fin.last ch.K) t₀` and its error from `t₀ • ctx.X₀_c z`.
  let Z_z : ℂ × ℂ := P.Z_bdry (Fin.last ch.K) (t₀ : ℂ)
  have ht₀_ball : (t₀ : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀
  have ht₀_last : (t₀ : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * (if _hk : (Fin.last ch.K).val = 0 then ctx.M_cut
      else ctx.Δ (ch.b ⟨(Fin.last ch.K).val - 1, by omega⟩)))) := by
    by_cases hK0 : ch.K = 0
    · simpa only [Fin.val_last, hK0, ↓reduceDIte] using ht₀_ball
    · simp only [Fin.val_last, hK0, ↓reduceDIte]
      have hprev_cut : ctx.M_cut ≤ ctx.Δ (ch.b ⟨ch.K - 1, by omega⟩) :=
        ch.depth_ge_cut ⟨ch.K - 1, by omega⟩
      exact ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hprev_cut hε_pos.le)) ht₀_ball
  have hZz_raw : cNorm Z_z ≤ ctx.C_5 * (2 + m_z) ^ ctx.C_5 * |t₀| * Real.exp (-m_z) := by
    have h1 := P.Z_bdry_le (Fin.last ch.K) (t₀ : ℂ) ht₀_last
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h1
  have hZz_le : cNorm Z_z ≤ (1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - 13 * ctx.ε) * m_min) := by
    have hp1 : 2 * ctx.C_5 * (2 + m_z) ^ ctx.C_5 ≤ Real.exp (13 * ctx.ε * m_z) :=
      poly_le_exp_of_ge (by positivity) (by linarith) (by positivity) (ctx.M_cut_ge_p1.trans hmz_cut)
    have h1 : cNorm Z_z ≤ (1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - 13 * ctx.ε) * m_z) := by
      calc cNorm Z_z ≤ ctx.C_5 * (2 + m_z) ^ ctx.C_5 * |t₀| * Real.exp (-m_z) := hZz_raw
        _ = (1 / 2 : ℝ) * (2 * ctx.C_5 * (2 + m_z) ^ ctx.C_5) * |t₀| * Real.exp (-m_z) := by ring
        _ ≤ (1 / 2 : ℝ) * Real.exp (13 * ctx.ε * m_z) * |t₀| * Real.exp (-m_z) := by
            have := mul_le_mul_of_nonneg_left hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (abs_nonneg _)) (Real.exp_pos _).le
        _ = (1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - 13 * ctx.ε) * m_z) := by
            have hex : Real.exp (13 * ctx.ε * m_z) * Real.exp (-m_z) = Real.exp (-(1 - 13 * ctx.ε) * m_z) := by
              rw [← Real.exp_add]; congr 1; ring
            calc (1 / 2 : ℝ) * Real.exp (13 * ctx.ε * m_z) * |t₀| * Real.exp (-m_z)
                = (1 / 2 : ℝ) * |t₀| * (Real.exp (13 * ctx.ε * m_z) * Real.exp (-m_z)) := by ring
              _ = _ := by rw [hex]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by
        have hpos : 0 ≤ 1 - 13 * ctx.ε := by linarith
        nlinarith)) (by positivity))
  have hZz_sq_le : (cNorm Z_z) ^ 2 ≤ |t₀| ^ 2 * Real.exp (-(2 - 15 * ctx.ε) * m_min) := by
    have hp2 : 2 * ctx.C_4 * ctx.C_5 ^ 2 * (2 + m_z) ^ (ctx.C_4 + 2 * ctx.C_5) ≤ Real.exp (15 * ctx.ε * m_z) :=
      poly_le_exp_of_ge (by positivity) (by linarith) (by positivity) (ctx.M_cut_ge_p2.trans hmz_cut)
    have hC5_sq : ctx.C_5 ^ 2 * (2 + m_z) ^ (2 * ctx.C_5) ≤ Real.exp (15 * ctx.ε * m_z) := by
      have h2ge1 : (1 : ℝ) ≤ 2 + m_z := by linarith
      have hpow : (2 + m_z) ^ (2 * ctx.C_5) ≤ (2 + m_z) ^ (ctx.C_4 + 2 * ctx.C_5) :=
        Real.rpow_le_rpow_of_exponent_le h2ge1 (by linarith)
      have hcoef : ctx.C_5 ^ 2 ≤ 2 * ctx.C_4 * ctx.C_5 ^ 2 := by nlinarith [sq_nonneg ctx.C_5]
      exact (mul_le_mul hcoef hpow (by positivity) (by positivity)).trans hp2
    have hsq1 := pow_le_pow_left₀ (cNorm_nonneg Z_z) hZz_raw 2
    have hrhs_eq : (ctx.C_5 * (2 + m_z) ^ ctx.C_5 * |t₀| * Real.exp (-m_z)) ^ 2 =
        (ctx.C_5 ^ 2 * (2 + m_z) ^ (2 * ctx.C_5)) * |t₀| ^ 2 * Real.exp (-2 * m_z) := by
      have hrp : ((2 + m_z) ^ ctx.C_5) ^ 2 = (2 + m_z) ^ (2 * ctx.C_5) := by
        rw [← Real.rpow_natCast ((2 + m_z) ^ ctx.C_5) 2, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
      have hex : (Real.exp (-m_z)) ^ 2 = Real.exp (-2 * m_z) := by rw [sq, ← Real.exp_add]; congr 1; ring
      calc (ctx.C_5 * (2 + m_z) ^ ctx.C_5 * |t₀| * Real.exp (-m_z)) ^ 2
          = ctx.C_5 ^ 2 * ((2 + m_z) ^ ctx.C_5) ^ 2 * |t₀| ^ 2 * (Real.exp (-m_z)) ^ 2 := by ring
        _ = _ := by rw [hrp, hex]
    rw [hrhs_eq] at hsq1
    calc (cNorm Z_z) ^ 2
        ≤ Real.exp (15 * ctx.ε * m_z) * |t₀| ^ 2 * Real.exp (-2 * m_z) :=
          hsq1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC5_sq (sq_nonneg _)) (Real.exp_pos _).le)
      _ = |t₀| ^ 2 * Real.exp (-(2 - 15 * ctx.ε) * m_z) := by
          rw [mul_comm (Real.exp (15 * ctx.ε * m_z)), mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ |t₀| ^ 2 * Real.exp (-(2 - 15 * ctx.ε) * m_min) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            have hneg : -(2 - 15 * ctx.ε) ≤ 0 := by linarith
            exact mul_le_mul_of_nonpos_left hm_min_le_mz hneg)) (sq_nonneg _)
  have hZz_err : cNorm (Z_z - (t₀ : ℂ) • ctx.X₀_c z) ≤ |t₀| * Real.exp (-m_min - 6 * ctx.ε * m_min) := by
    by_cases hK0 : ch.K = 0
    · have h0 : Fin.last ch.K = 0 := Fin.ext (by simp [hK0])
      have hzeq : z = ctx.p := by dsimp only [z]; rw [h0, ch.b_zero]
      have hZeq : Z_z = (t₀ : ℂ) • ctx.X₀_c z := by dsimp only [Z_z]; rw [h0, P.Z_zero_eq, hzeq]
      rw [hZeq, sub_self, ArmBlockCtx.cNorm_zero_prod]; positivity
    · let k_prev : Fin ch.K := ⟨ch.K - 1, by omega⟩
      have hsucc : k_prev.succ = Fin.last ch.K := Fin.ext (by simp only [Fin.val_succ, Fin.val_last, k_prev]; omega)
      have hm_prev_ge : m_min ≤ ctx.Δ (ch.b k_prev.castSucc) := by
        have hd := ch.depth_drop k_prev; rw [hsucc] at hd; change m_z ≤ ctx.Δ (ch.b k_prev.castSucc) - 1 at hd; linarith
      have ht_prev : (t₀ : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k_prev.castSucc))) :=
        ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k_prev) hε_pos.le)) ht₀_ball
      have herr := P.Z_bdry_err_le k_prev (t₀ : ℂ) ht_prev
      rw [hsucc, Complex.norm_real, Real.norm_eq_abs] at herr
      exact herr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have h1 : 6 * ctx.ε * m_min ≤ 6 * ctx.ε * ctx.Δ (ch.b k_prev.castSucc) :=
          mul_le_mul_of_nonneg_left hm_prev_ge (by linarith)
        linarith)) (abs_nonneg _))
  -- 4. Show `Z_z ∈ cBall rad` and apply `single_block_holomorphic_error` at `r`.
  have hm_rpow : m_min ^ (9 / 10 : ℝ) ≤ ctx.ε * m_min :=
    rpow_nine_tenths_le_mul hε_pos (by linarith) (ctx.M_cut_ge_rpow.trans hm_cut)
  have ht₀_exp_m : |t₀| < Real.exp (ctx.ε * m_min) :=
    ht₀.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_cut hε_pos.le))
  have hratio_lt : Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm Z_z < 1 / 2 := by
    calc Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm Z_z
        ≤ Real.exp (ctx.ε * m_min) * Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) *
            ((1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - 13 * ctx.ε) * m_min)) :=
          mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hm_rpow) hM_le (by linarith) (Real.exp_pos _).le)
            hZz_le (cNorm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - (33 / 2 : ℝ) * ctx.ε) * m_min) := by
          have : Real.exp (ctx.ε * m_min) * Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) *
              Real.exp (-(1 - 13 * ctx.ε) * m_min) = Real.exp (-(1 - (33 / 2 : ℝ) * ctx.ε) * m_min) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc _ = (1 / 2 : ℝ) * |t₀| * (Real.exp (ctx.ε * m_min) * Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) *
                Real.exp (-(1 - 13 * ctx.ε) * m_min)) := by ring
            _ = _ := by rw [this]
      _ < (1 / 2 : ℝ) * Real.exp (ctx.ε * m_min) * Real.exp (-(1 - (33 / 2 : ℝ) * ctx.ε) * m_min) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ht₀_exp_m (by norm_num)) (Real.exp_pos _)
      _ = (1 / 2 : ℝ) * Real.exp (-(1 - (35 / 2 : ℝ) * ctx.ε) * m_min) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 1 / 2 := by
          have hneg : -(1 - (35 / 2 : ℝ) * ctx.ε) * m_min ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) hm_pos.le
          have hex1 : Real.exp (-(1 - (35 / 2 : ℝ) * ctx.ε) * m_min) ≤ 1 :=
            Real.exp_le_one_iff.mpr hneg
          linarith
  have hZz_mem : Z_z ∈ cBall rad := by
    rw [mem_cBall_iff hrad_pos]; dsimp only [rad]
    rw [lt_div_iff₀ (by linarith : 0 < M_max), Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
    have heq : cNorm Z_z * M_max * Real.exp (m_min ^ (9 / 10 : ℝ)) =
        Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm Z_z := by ring
    linarith
  have hr_I : (r : ℤ) ∈ I_seg := Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_right z r, by exact_mod_cast le_max_right z r⟩
  have hquad := single_block_holomorphic_error hrad_pos (by linarith : 0 ≤ M_max)
    (hΦreg (r : ℤ) hr_I).1 (hΦreg (r : ℤ) hr_I).2.1 (hΦreg (r : ℤ) hr_I).2.2.2 (hΦder (r : ℤ) hr_I) hZz_mem
  let Z_r : ℂ × ℂ := Φ (r : ℤ) Z_z
  have hZz_re : Z_z.1.im = 0 ∧ Z_z.2.im = 0 := P.Z_bdry_real (Fin.last ch.K) t₀ ht₀
  have hZz_cEq : Z_z = ((Z_z.1.re : ℂ), (Z_z.2.re : ℂ)) := by
    ext <;> simp [Complex.ext_iff, hZz_re.1, hZz_re.2]
  have hΦ_re : ∀ i ∈ I_seg, (Φ i Z_z).1.im = 0 ∧ (Φ i Z_z).2.im = 0 := fun i hi => by
    rw [hZz_cEq]; exact (hΦreg i hi).2.2.1 Z_z.1.re Z_z.2.re (hZz_cEq ▸ hZz_mem)
  have hZr_re : Z_r.1.im = 0 ∧ Z_r.2.im = 0 := hΦ_re (r : ℤ) hr_I
  let ζ_r : ℝ × ℝ := (Z_r.1.re, Z_r.2.re)
  have hnorm_ζr : norm2 ζ_r = cNorm Z_r := by
    unfold norm2 normSq2 cNorm cNormSq ζ_r
    rw [Complex.sq_norm, Complex.normSq_apply, hZr_re.1, Complex.sq_norm, Complex.normSq_apply, hZr_re.2]; ring_nf
  -- 5. Decay bound `norm2 ζ_r ≤ |t₀| * exp (-(1 - 16 * ctx.ε) * m_min)`.
  have hdecay : norm2 ζ_r ≤ |t₀| * Real.exp (-(1 - 16 * ctx.ε) * m_min) := by
    rw [hnorm_ζr]
    calc cNorm Z_r
        ≤ eucOpNorm (ctx.T z r) * (1 + 2 * Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm Z_z) * cNorm Z_z := hquad.2
      _ ≤ Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * 2 * ((1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - 13 * ctx.ε) * m_min)) := by
          have hfac : 1 + 2 * Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm Z_z ≤ 2 := by linarith
          have hfac_nn : 0 ≤ 1 + 2 * Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm Z_z :=
            add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) (by linarith)) (cNorm_nonneg _))
          exact mul_le_mul (mul_le_mul (hT_le r hr_mem) hfac hfac_nn (Real.exp_pos _).le)
            hZz_le (cNorm_nonneg _) (by positivity)
      _ = |t₀| * Real.exp (-(1 - (31 / 2 : ℝ) * ctx.ε) * m_min) := by
          have hex : Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * Real.exp (-(1 - 13 * ctx.ε) * m_min) =
              Real.exp (-(1 - (31 / 2 : ℝ) * ctx.ε) * m_min) := by rw [← Real.exp_add]; congr 1; ring
          calc _ = |t₀| * (Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * Real.exp (-(1 - 13 * ctx.ε) * m_min)) := by ring
            _ = _ := by rw [hex]
      _ ≤ |t₀| * Real.exp (-(1 - 16 * ctx.ε) * m_min) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hm_pos.le)) (abs_nonneg _)
  -- 6. Bracket bound `|det2 (ctx.E r) ζ_r - t₀| ≤ (|t₀| + 2 * |t₀|^2) * exp (-3 * ctx.ε * m_min)`.
  have hbracket : |det2 (ctx.E r) ζ_r - t₀| ≤ (|t₀| + 2 * |t₀| ^ 2) * Real.exp (-3 * ctx.ε * m_min) := by
    have hsplit : Z_r - (t₀ : ℂ) • ctx.X₀_c r =
        (Z_r - cMatApp (cMatOfReal (ctx.T z r)) Z_z) +
          cMatApp (cMatOfReal (ctx.T z r)) (Z_z - (t₀ : ℂ) • ctx.X₀_c z) := by
      rw [cMatApp_sub, cMatApp_smul, ctx.X₀_c_trans z r]; abel
    have hnonlin : cNorm (Z_r - cMatApp (cMatOfReal (ctx.T z r)) Z_z) ≤
        2 * |t₀| ^ 2 * Real.exp (-(2 - 21 * ctx.ε) * m_min) := by
      calc cNorm (Z_r - cMatApp (cMatOfReal (ctx.T z r)) Z_z)
          ≤ 2 * eucOpNorm (ctx.T z r) * (Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm Z_z) * cNorm Z_z := hquad.1
        _ = 2 * eucOpNorm (ctx.T z r) * Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * (cNorm Z_z) ^ 2 := by ring
        _ ≤ 2 * Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * Real.exp (ctx.ε * m_min) *
              Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * (|t₀| ^ 2 * Real.exp (-(2 - 15 * ctx.ε) * m_min)) := by
            have h1 := mul_le_mul_of_nonneg_left (hT_le r hr_mem) zero_le_two
            have h2 := mul_le_mul h1 (Real.exp_le_exp.mpr hm_rpow) (Real.exp_pos _).le (by positivity)
            have h3 := mul_le_mul h2 hM_le (by linarith) (by positivity)
            exact mul_le_mul h3 hZz_sq_le (sq_nonneg _) (by positivity)
        _ = 2 * |t₀| ^ 2 * Real.exp (-(2 - 21 * ctx.ε) * m_min) := by
            have hex : Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * Real.exp (ctx.ε * m_min) *
                Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * Real.exp (-(2 - 15 * ctx.ε) * m_min) =
                Real.exp (-(2 - 21 * ctx.ε) * m_min) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc _ = 2 * |t₀| ^ 2 * (Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * Real.exp (ctx.ε * m_min) *
                  Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * Real.exp (-(2 - 15 * ctx.ε) * m_min)) := by ring
              _ = _ := by rw [hex]
    have hlin : cNorm (cMatApp (cMatOfReal (ctx.T z r)) (Z_z - (t₀ : ℂ) • ctx.X₀_c z)) ≤
        |t₀| * Real.exp (-(1 + (7 / 2 : ℝ) * ctx.ε) * m_min) := by
      calc cNorm (cMatApp (cMatOfReal (ctx.T z r)) (Z_z - (t₀ : ℂ) • ctx.X₀_c z))
          ≤ eucOpNorm (ctx.T z r) * cNorm (Z_z - (t₀ : ℂ) • ctx.X₀_c z) := cNorm_cMatOfReal_app_le _ _
        _ ≤ Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * (|t₀| * Real.exp (-m_min - 6 * ctx.ε * m_min)) :=
            mul_le_mul (hT_le r hr_mem) hZz_err (cNorm_nonneg _) (Real.exp_pos _).le
        _ = |t₀| * Real.exp (-(1 + (7 / 2 : ℝ) * ctx.ε) * m_min) := by
            rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
    have hdiff_cNorm : norm2 (ζ_r - t₀ • ctx.X₀ r) = cNorm (Z_r - (t₀ : ℂ) • ctx.X₀_c r) := by
      unfold norm2 normSq2 cNorm cNormSq ζ_r ArmBlockCtx.X₀_c
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp [hZr_re.1, hZr_re.2]; ring_nf
    have hdet_sub : det2 (ctx.E r) ζ_r - t₀ = det2 (ctx.E r) (ζ_r - t₀ • ctx.X₀ r) := by
      have h1 : det2 (ctx.E r) (t₀ • ctx.X₀ r) = t₀ := by
        have hlin_d : det2 (ctx.E r) (t₀ • ctx.X₀ r) = t₀ * det2 (ctx.E r) (ctx.X₀ r) := by
          simp [det2]; ring
        rw [hlin_d, ctx.det2_E_X₀ r, mul_one]
      conv_lhs => rw [← h1]
      simp [det2]; ring
    have hE_norm : norm2 (ctx.E r) = Real.exp (ctx.Δ r) := by
      have he1 : norm2 (ctx.e (r : ℤ)) = 1 := (ctx.hcons.2 (r : ℤ)).2.2.2.2.1
      unfold norm2 normSq2 ArmBlockCtx.E
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show (Real.exp (ctx.Δ r) * (ctx.e (r : ℤ)).1) ^ 2 + (Real.exp (ctx.Δ r) * (ctx.e (r : ℤ)).2) ^ 2 =
          Real.exp (ctx.Δ r) ^ 2 * ((ctx.e (r : ℤ)).1 ^ 2 + (ctx.e (r : ℤ)).2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
      exact (congrArg (Real.exp (ctx.Δ r) * ·) he1).trans (mul_one _)
    have htot := (cNorm_triangle _ _).trans (add_le_add hnonlin hlin)
    rw [← hsplit] at htot
    calc |det2 (ctx.E r) ζ_r - t₀|
        = |det2 (ctx.E r) (ζ_r - t₀ • ctx.X₀ r)| := by rw [hdet_sub]
      _ ≤ norm2 (ctx.E r) * norm2 (ζ_r - t₀ • ctx.X₀ r) := det2_le_norm2_mul _ _
      _ = Real.exp (ctx.Δ r) * cNorm (Z_r - (t₀ : ℂ) • ctx.X₀_c r) := by rw [hE_norm, hdiff_cNorm]
      _ ≤ Real.exp ((1 + ctx.ε / 4) * m_min) *
            (2 * |t₀| ^ 2 * Real.exp (-(2 - 21 * ctx.ε) * m_min) +
             |t₀| * Real.exp (-(1 + (7 / 2 : ℝ) * ctx.ε) * m_min)) :=
          mul_le_mul (Real.exp_le_exp.mpr hΔr_le) htot (cNorm_nonneg _) (Real.exp_pos _).le
      _ = 2 * |t₀| ^ 2 * Real.exp (-(1 - (85 / 4 : ℝ) * ctx.ε) * m_min) +
            |t₀| * Real.exp (-(13 / 4 : ℝ) * ctx.ε * m_min) := by
          rw [mul_add]
          have h1 : Real.exp ((1 + ctx.ε / 4) * m_min) * (2 * |t₀| ^ 2 * Real.exp (-(2 - 21 * ctx.ε) * m_min)) =
              2 * |t₀| ^ 2 * Real.exp (-(1 - (85 / 4 : ℝ) * ctx.ε) * m_min) := by
            rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
          have h2 : Real.exp ((1 + ctx.ε / 4) * m_min) * (|t₀| * Real.exp (-(1 + (7 / 2 : ℝ) * ctx.ε) * m_min)) =
              |t₀| * Real.exp (-(13 / 4 : ℝ) * ctx.ε * m_min) := by
            rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [h1, h2]
      _ ≤ 2 * |t₀| ^ 2 * Real.exp (-3 * ctx.ε * m_min) + |t₀| * Real.exp (-3 * ctx.ε * m_min) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hm_pos.le)) (by positivity))
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hm_pos.le)) (abs_nonneg _))
      _ = (|t₀| + 2 * |t₀| ^ 2) * Real.exp (-3 * ctx.ε * m_min) := by ring
  -- 7. Real branch consistency across `[min ctx.p r, max ctx.p r]` anchored at `ctx.p`.
  have hbr_r := arm_target_real_match SD hB0 hB_step hB_avoid P hdir hm_cut hm_min_le_mz hstep_end ht₀
    (hΦa Z_z hZz_mem) hΦ_re (fun i hi1 hi2 => hΦstep i hi1 hi2 Z_z hZz_mem) (hnorm_ζr ▸ hdecay) horb' hnotB hanc
  exact ⟨ζ_r, hbr_r.1, hbr_r.2.1, hbr_r.2.2, hdecay, hbracket⟩

end

end SmallParameterStandardMap.TwoPeak.R18
