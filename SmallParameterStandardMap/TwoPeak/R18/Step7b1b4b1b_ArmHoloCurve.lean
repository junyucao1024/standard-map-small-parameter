module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4a1_GreedyChain
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4a2_TargetDecayBracket

@[expose] public section

/-!
# `R18` Step 7b1b4b1b: Cutoff Inflation & Holomorphic Arm Target Curve (`R07` L111–128)

1. `ArmBlockCtx.withCutoff`: raises `ctx.m_cut` to any `m_new ≥ ctx.m_cut` without changing any
   dynamical data, making `Real.exp (ctx'.ε * ctx'.M_cut)` arbitrarily large (uniformly in `n`).
2. `arm_holo_target_curve`: extends `LargeBlockPropData` across one final `HasScaleTransferDisks`
   block `inSeg z r` (where `m_min ≤ Δ i ≤ (1 + ε / 4) * m_min`), returning the full holomorphic
   displaced segment `Z_seg : ℤ → ℂ → ℂ × ℂ` on `ball 0 (Real.exp (ctx.ε * ctx.M_cut))` with
   complex decay, real bracket, real branch matching at `r`, and exact chain-rule velocity identity
   `deriv (Z_seg r) t₀ = cMatApp (cMatOfReal (transferMat orb' p r)) (ctx.X₀_c p)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Raise `ctx.m_cut` to any `m_new ≥ ctx.m_cut` while keeping all orbit/arm data unchanged. -/
def ArmBlockCtx.withCutoff {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (ctx : ArmBlockCtx SD) (m_new : ℝ) (hm : ctx.m_cut ≤ m_new) : ArmBlockCtx SD where
  orb := ctx.orb
  H := ctx.H
  e := ctx.e
  hcons := ctx.hcons
  j := ctx.j
  hj2 := ctx.hj2
  p := ctx.p
  hpj := ctx.hpj
  hdense := ctx.hdense
  u := ctx.u
  v := ctx.v
  hv := ctx.hv
  d := ctx.d
  d_min := ctx.d_min
  hd_min_pos := ctx.hd_min_pos
  hd_ge := ctx.hd_ge
  hdet_pk := ctx.hdet_pk
  C_B := ctx.C_B
  hCB := ctx.hCB
  C_T := ctx.C_T
  hCT := ctx.hCT
  htri := ctx.htri
  hdepth := ctx.hdepth
  κ := ctx.κ
  hκ_pos := ctx.hκ_pos
  hκ_lt1 := ctx.hκ_lt1
  W_const := ctx.W_const
  hW1 := ctx.hW1
  m_cut := m_new
  hdisk0 := fun m h => ctx.hdisk0 m (hm.trans h)
  hdiskj := fun m h => ctx.hdiskj m (hm.trans h)

private lemma deriv_Z_bdry_last_eq_armCompose {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (P : ArmBlockCtx.LargeBlockPropData ch) {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut))) :
    deriv (P.Z_bdry (Fin.last ch.K)) t =
      cMatApp (armComposeMat (fun k => P.M_blk k t)) (ctx.X₀_c ctx.p) := by
  have hstep : ∀ k : Fin ch.K,
      deriv (P.Z_bdry k.succ) t = cMatApp (P.M_blk k t) (deriv (P.Z_bdry k.castSucc) t) := fun k =>
    P.M_blk_deriv k t
      (ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k) ctx.ε_pos.le)) ht)
  have h0 : deriv (P.Z_bdry 0) t = ctx.X₀_c ctx.p := by
    have heq : P.Z_bdry 0 = fun s : ℂ => (s * (ctx.X₀_c ctx.p).1, s * (ctx.X₀_c ctx.p).2) :=
      funext fun s => by rw [P.Z_zero_eq]; rfl
    rw [heq]
    have hd1 : HasDerivAt (fun s : ℂ => s * (ctx.X₀_c ctx.p).1) (ctx.X₀_c ctx.p).1 t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (ctx.X₀_c ctx.p).1
    have hd2 : HasDerivAt (fun s : ℂ => s * (ctx.X₀_c ctx.p).2) (ctx.X₀_c ctx.p).2 t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (ctx.X₀_c ctx.p).2
    exact (hd1.prodMk hd2).deriv
  simpa only [h0] using armComposeMat_app (X := fun k => deriv (P.Z_bdry k) t) hstep

private lemma glueArmZ_diff_all {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (P : ArmBlockCtx.LargeBlockPropData ch) (i : ℤ) :
    DifferentiableOn ℂ (fun t => glueArmZ P t i) (ball 0 (Real.exp (ctx.ε * ctx.M_cut))) := by
  have hsub : ∀ k : Fin ch.K, ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) ⊆
      ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) := fun k =>
    ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k) ctx.ε_pos.le))
  by_cases h1 : ∃ k : Fin ch.K, inSeg (ch.b k.castSucc) (ch.b k.succ) i.toNat ∧ 0 ≤ i
  · let k := h1.choose
    have hk := h1.choose_spec
    have heq : (fun t => glueArmZ P t i) = P.Z_blk k i := by
      funext t; unfold glueArmZ; simp only [h1, ↓reduceDIte]; rfl
    rw [heq, ← Int.toNat_of_nonneg hk.2]
    exact (P.Z_blk_diff k i.toNat hk.1).mono (hsub k)
  · by_cases h2 : i = (ctx.p : ℤ)
    · have heq : (fun t => glueArmZ P t i) = fun t => t • ctx.X₀_c ctx.p := by
        funext t; unfold glueArmZ; simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]
      rw [heq]
      exact (differentiable_id.smul_const _).differentiableOn
    · have heq : (fun t => glueArmZ P t i) = fun _ => (0, 0) := by
        funext t; unfold glueArmZ; simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]
      rw [heq]
      exact differentiableOn_const _

private lemma det2_le_norm2_mul' (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1
  exact h1

/-- Factored real branch match + chain-rule velocity identity for `arm_holo_target_curve`. -/
private lemma arm_holo_target_matched_vel {d_plus d_minus h_mult b : ℝ → ℝ}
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
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    {P Pc : ArmBlockCtx.LargeBlockPropData ch}
    (hPc_bdry : Pc.Z_bdry = P.Z_bdry)
    (hPc_tr : ∀ {orb' : ℤ → Torus} {t₀ : ℝ}, |t₀| < Real.exp (ctx.ε * ctx.M_cut) →
      (∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i)) →
      (∀ i : ℤ, ((min ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) ≤ i →
          i ≤ ((max ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) →
        (glueArmZ P (t₀ : ℂ) i).1.im = 0 ∧ (glueArmZ P (t₀ : ℂ) i).2.im = 0 ∧
        (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (ctx.orb i) ∧
        (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (ctx.orb i) = (glueArmZ P (t₀ : ℂ) i).2.re ∧
        (∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (ctx.orb i) =
          (glueArmZ P (t₀ : ℂ) i).1.re) ∧
        |(glueArmZ P (t₀ : ℂ) i).2.re| < ((F.sec k_s).stepBound (ctx.orb i))⁻¹) →
      armComposeMat (fun k => Pc.M_blk k (t₀ : ℂ)) =
        cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' (ctx.p : ℤ) (ch.b (Fin.last ch.K) : ℤ)))
    {r : ℕ} {m_min rad : ℝ}
    (hdir : (r ≤ ch.b (Fin.last ch.K) ∧ ch.b (Fin.last ch.K) ≤ ctx.p) ∨
            (ctx.p ≤ ch.b (Fin.last ch.K) ∧ ch.b (Fin.last ch.K) ≤ r))
    (hm_cut : ctx.M_cut ≤ m_min) (hm_min_le_mz : m_min ≤ ctx.Δ (ch.b (Fin.last ch.K)))
    (hstep_end : (F.sec k_s).stepBound (ctx.orb ((max ctx.p r : ℕ) : ℤ)) <
      Real.exp ((1 - 17 * ctx.ε) * (if r ≤ ctx.p then ctx.Δ ctx.p else m_min)))
    {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} {DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Z_seg : ℤ → ℂ → ℂ × ℂ}
    (hΦa : ∀ ζ ∈ cBall rad, Φ (ch.b (Fin.last ch.K) : ℤ) ζ = ζ)
    (hΦreg : ∀ i ∈ Finset.Icc ((min (ch.b (Fin.last ch.K)) r : ℕ) : ℤ) ((max (ch.b (Fin.last ch.K)) r : ℕ) : ℤ),
      Φ i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ i) (cBall rad) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall rad → (Φ i (u, v)).1.im = 0 ∧ (Φ i (u, v)).2.im = 0) ∧
      (∀ ζ ∈ cBall rad, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) ζ w = cMatApp (DΦ i ζ) w))
    (hΦstep : ∀ i : ℤ, ((min (ch.b (Fin.last ch.K)) r : ℕ) : ℤ) ≤ i →
      i < ((max (ch.b (Fin.last ch.K)) r : ℕ) : ℤ) → ∀ ζ ∈ cBall rad,
        ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 ∧
        let x₀ : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
        let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
        let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
        let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Φ i ζ).1, w₀ + (Φ i ζ).2)
        Φ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2))
    (hZlast_diff : DifferentiableOn ℂ (P.Z_bdry (Fin.last ch.K)) (ball 0 (Real.exp (ctx.ε * ctx.M_cut))))
    (hZz_mem_ball : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)), P.Z_bdry (Fin.last ch.K) t ∈ cBall rad)
    (hZs_blk : ∀ i : ℤ, ((min (ch.b (Fin.last ch.K)) r : ℕ) : ℤ) ≤ i →
      i ≤ ((max (ch.b (Fin.last ch.K)) r : ℕ) : ℤ) → Z_seg i = fun t => Φ i (P.Z_bdry (Fin.last ch.K) t))
    (hZs_arm : ∀ i : ℤ, ((min ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) ≤ i →
      i ≤ ((max ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) →
      ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)), Z_seg i t = glueArmZ P t i)
    (hdecay_ball : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)),
      cNorm (Z_seg (r : ℤ) t) ≤ ‖t‖ * Real.exp (-(1 - 16 * ctx.ε) * m_min))
    {orb' : ℤ → Torus} {t₀ : ℝ} (ht₀ : |t₀| < Real.exp (ctx.ε * ctx.M_cut))
    (horb' : ∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i))
    (hnotB : orb' (ctx.p : ℤ) ∉ B_torus)
    (hanc : (F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
      (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (t₀ • ctx.X₀ ctx.p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
        (t₀ • ctx.X₀ ctx.p).1) :
    (F.sec k_s).sheet (orb' (r : ℤ)) = (F.sec k_s).sheet (ctx.orb (r : ℤ)) ∧
    (F.sec k_s).energy (orb' (r : ℤ)) - (F.sec k_s).energy (ctx.orb (r : ℤ)) = (Z_seg (r : ℤ) (t₀ : ℂ)).2.re ∧
    (∃ m_r : ℤ, F.phaseLift k_s (orb' (r : ℤ)) + (m_r : ℝ) - F.phaseLift k_s (ctx.orb (r : ℤ)) =
      (Z_seg (r : ℤ) (t₀ : ℂ)).1.re) ∧
    deriv (Z_seg (r : ℤ)) (t₀ : ℂ) =
      cMatApp (cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' (ctx.p : ℤ) (r : ℤ))) (ctx.X₀_c ctx.p) := by
  let z : ℕ := ch.b (Fin.last ch.K)
  let I_seg : Finset ℤ := Finset.Icc ((min z r : ℕ) : ℤ) ((max z r : ℕ) : ℤ)
  have h₁ : ((min z r : ℕ) : ℤ) ≤ (z : ℤ) := by exact_mod_cast min_le_left z r
  have h₂ : (z : ℤ) ≤ ((max z r : ℕ) : ℤ) := by exact_mod_cast le_max_left z r
  have hr_I : (r : ℤ) ∈ I_seg := Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_right z r, by exact_mod_cast le_max_right z r⟩
  have hZr_eq : Z_seg (r : ℤ) = fun t => Φ (r : ℤ) (P.Z_bdry (Fin.last ch.K) t) :=
    hZs_blk (r : ℤ) (by exact_mod_cast min_le_right z r) (by exact_mod_cast le_max_right z r)
  have hε_pos : 0 < ctx.ε := ctx.ε_pos
  have hm_pos : 0 < m_min := lt_of_lt_of_le (by linarith [ctx.M_cut_ge_two]) hm_cut
  have ht₀_b : (t₀ : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀
  have hsp := glueArmZ_spec P ht₀_b
  set Z_z := P.Z_bdry (Fin.last ch.K) (t₀ : ℂ)
  have hZz_re := P.Z_bdry_real (Fin.last ch.K) t₀ ht₀
  have hZz_cEq : Z_z = ((Z_z.1.re : ℂ), (Z_z.2.re : ℂ)) :=
    Prod.ext (Complex.ext rfl hZz_re.1) (Complex.ext rfl hZz_re.2)
  have hΦ_re : ∀ i ∈ I_seg, (Φ i Z_z).1.im = 0 ∧ (Φ i Z_z).2.im = 0 := fun i hi => by
    rw [hZz_cEq]; exact (hΦreg i hi).2.2.1 Z_z.1.re Z_z.2.re (hZz_cEq ▸ hZz_mem_ball _ ht₀_b)
  have hZt_re : ∀ i : ℤ, ((min ctx.p r : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p r : ℕ) : ℤ) →
      (Z_seg i (t₀ : ℂ)).1.im = 0 ∧ (Z_seg i (t₀ : ℂ)).2.im = 0 := fun i hi1 hi2 => by
    by_cases hmem : ((min z r : ℕ) : ℤ) ≤ i ∧ i ≤ ((max z r : ℕ) : ℤ)
    · rw [hZs_blk i hmem.1 hmem.2]; exact hΦ_re i (Finset.mem_Icc.mpr hmem)
    · have harm : ((min ctx.p z : ℕ) : ℤ) ≤ i ∧ i ≤ ((max ctx.p z : ℕ) : ℤ) := by
        rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rw [hZs_arm i harm.1 harm.2 _ ht₀_b]; exact glueArmZ_real_all P ht₀ i
  have hZt_small : ∀ i : ℤ, ((min ctx.p r : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p r : ℕ) : ℤ) →
      (Z_seg i (t₀ : ℂ)).1.re ^ 2 + (Z_seg i (t₀ : ℂ)).2.re ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 := fun i hi1 hi2 => by
    have hre := hZt_re i hi1 hi2
    by_cases hlt : i < ((max ctx.p r : ℕ) : ℤ)
    · by_cases hblk_i : ((min z r : ℕ) : ℤ) ≤ i ∧ i < ((max z r : ℕ) : ℤ)
      · rw [hZs_blk i hblk_i.1 hblk_i.2.le]
        have hst := (hΦstep i hblk_i.1 hblk_i.2 Z_z (hZz_mem_ball _ ht₀_b)).1
        have hre_i := hΦ_re i (Finset.mem_Icc.mpr ⟨hblk_i.1, hblk_i.2.le⟩)
        rw [Complex.sq_norm, Complex.normSq_apply, hre_i.1, Complex.sq_norm, Complex.normSq_apply, hre_i.2] at hst; linarith
      · have harm_i : ((min ctx.p z : ℕ) : ℤ) ≤ i ∧ i < ((max ctx.p z : ℕ) : ℤ) := by
          rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        rw [hZs_arm i harm_i.1 harm_i.2.le _ ht₀_b]
        have hst := (hsp.2.2 i harm_i.1 harm_i.2).1
        have hre' := glueArmZ_real_all P ht₀ i
        rw [Complex.sq_norm, Complex.normSq_apply, hre'.1, Complex.sq_norm, Complex.normSq_apply, hre'.2] at hst; linarith
    · have hieq : i = ((max ctx.p r : ℕ) : ℤ) := by omega
      subst hieq
      have hB_pos : 0 < (F.sec k_s).stepBound (ctx.orb ((max ctx.p r : ℕ) : ℤ)) := by
        have := (SD.germ_spec (ctx.hcons.2 ((max ctx.p r : ℕ) : ℤ)).1).1; linarith
      have hcNorm_lt : cNorm (Z_seg ((max ctx.p r : ℕ) : ℤ) (t₀ : ℂ)) <
          ((F.sec k_s).stepBound (ctx.orb ((max ctx.p r : ℕ) : ℤ)))⁻¹ := by
        by_cases hrp : r ≤ ctx.p
        · have hmax_p : max ctx.p r = ctx.p := max_eq_left hrp
          simp only [hrp, ↓reduceIte, hmax_p] at hstep_end hB_pos ⊢
          have hexp_lt : Real.exp (-(1 - 17 * ctx.ε) * ctx.Δ ctx.p) <
              ((F.sec k_s).stepBound (ctx.orb (ctx.p : ℤ)))⁻¹ := by
            rw [show -(1 - 17 * ctx.ε) * ctx.Δ ctx.p = -((1 - 17 * ctx.ε) * ctx.Δ ctx.p) by ring, Real.exp_neg]
            exact inv_strictAnti₀ hB_pos hstep_end
          have hZ_p : Z_seg (ctx.p : ℤ) (t₀ : ℂ) = (t₀ : ℂ) • ctx.X₀_c ctx.p := by
            rw [hZs_arm (ctx.p : ℤ) (by exact_mod_cast min_le_left ctx.p z) (by exact_mod_cast le_max_left ctx.p z) _ ht₀_b]
            conv_lhs => rw [← ch.b_zero]; rw [hsp.2.1 0, P.Z_zero_eq]
          have hΔp_ge : m_min ≤ ctx.Δ ctx.p :=
            hm_min_le_mz.trans (ch.running_min (Fin.last ch.K) ctx.p ⟨min_le_left _ _, le_max_left _ _⟩)
          have ht₀_exp_p : |t₀| < Real.exp (ctx.ε * ctx.Δ ctx.p) :=
            ht₀.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm_cut.trans hΔp_ge) hε_pos.le))
          have hp_raw : cNorm (Z_seg (ctx.p : ℤ) (t₀ : ℂ)) ≤ ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 * |t₀| * Real.exp (-ctx.Δ ctx.p) := by
            have h1 := P.Z_bdry_le 0 (t₀ : ℂ) (by simpa only [Fin.val_zero, ↓reduceDIte] using ht₀_b)
            rw [P.Z_zero_eq, ch.b_zero, Complex.norm_real, Real.norm_eq_abs] at h1; rwa [hZ_p]
          have hC4_ge2 : 2 ≤ ctx.C_4 := ctx.C_4_ge_two
          have hC5_ge4 : 4 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith
          have hp1_p : 2 * ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 ≤ Real.exp (13 * ctx.ε * ctx.Δ ctx.p) :=
            poly_le_exp_of_ge (by positivity) (by linarith) (by positivity) (ctx.M_cut_ge_p1.trans (hm_cut.trans hΔp_ge))
          have hle_p : cNorm (Z_seg (ctx.p : ℤ) (t₀ : ℂ)) ≤ (1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - 13 * ctx.ε) * ctx.Δ ctx.p) := by
            calc cNorm (Z_seg (ctx.p : ℤ) (t₀ : ℂ))
                ≤ (1 / 2 : ℝ) * (2 * ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5) * |t₀| * Real.exp (-ctx.Δ ctx.p) := by linarith
              _ ≤ (1 / 2 : ℝ) * Real.exp (13 * ctx.ε * ctx.Δ ctx.p) * |t₀| * Real.exp (-ctx.Δ ctx.p) := by
                  have := mul_le_mul_of_nonneg_left hp1_p (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (abs_nonneg _)) (Real.exp_pos _).le
              _ = (1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - 13 * ctx.ε) * ctx.Δ ctx.p) := by
                  have hex : Real.exp (13 * ctx.ε * ctx.Δ ctx.p) * Real.exp (-ctx.Δ ctx.p) =
                      Real.exp (-(1 - 13 * ctx.ε) * ctx.Δ ctx.p) := by rw [← Real.exp_add]; congr 1; ring
                  calc _ = (1 / 2 : ℝ) * |t₀| * (Real.exp (13 * ctx.ε * ctx.Δ ctx.p) * Real.exp (-ctx.Δ ctx.p)) := by ring
                    _ = _ := by rw [hex]
          calc cNorm (Z_seg (ctx.p : ℤ) (t₀ : ℂ))
              ≤ (1 / 2 : ℝ) * |t₀| * Real.exp (-(1 - 13 * ctx.ε) * ctx.Δ ctx.p) := hle_p
            _ ≤ Real.exp (ctx.ε * ctx.Δ ctx.p) * Real.exp (-(1 - 13 * ctx.ε) * ctx.Δ ctx.p) := by
                have := ht₀_exp_p.le; nlinarith [Real.exp_pos (-(1 - 13 * ctx.ε) * ctx.Δ ctx.p), Real.exp_pos (ctx.ε * ctx.Δ ctx.p)]
            _ = Real.exp (-(1 - 14 * ctx.ε) * ctx.Δ ctx.p) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(1 - 17 * ctx.ε) * ctx.Δ ctx.p) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (hm_pos.trans_le hΔp_ge).le)
            _ < _ := hexp_lt
        · have hmax_r : max ctx.p r = r := max_eq_right (by omega)
          simp only [hrp, ↓reduceIte, hmax_r] at hstep_end hB_pos ⊢
          have hexp_lt : Real.exp (-(1 - 17 * ctx.ε) * m_min) <
              ((F.sec k_s).stepBound (ctx.orb (r : ℤ)))⁻¹ := by
            rw [show -(1 - 17 * ctx.ε) * m_min = -((1 - 17 * ctx.ε) * m_min) by ring, Real.exp_neg]
            exact inv_strictAnti₀ hB_pos hstep_end
          have ht₀_exp_m : |t₀| < Real.exp (ctx.ε * m_min) :=
            ht₀.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_cut hε_pos.le))
          have hd := hdecay_ball (t₀ : ℂ) ht₀_b; rw [Complex.norm_real, Real.norm_eq_abs] at hd
          calc cNorm (Z_seg (r : ℤ) (t₀ : ℂ))
              ≤ |t₀| * Real.exp (-(1 - 16 * ctx.ε) * m_min) := hd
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
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Z_seg i (t₀ : ℂ)).1, w₀ + (Z_seg i (t₀ : ℂ)).2)
      Z_seg (i + 1) (t₀ : ℂ) = (shifted.1 - base.1, shifted.2 - base.2) := fun i hi1 hi2 => by
    by_cases hblk_i : ((min z r : ℕ) : ℤ) ≤ i ∧ i < ((max z r : ℕ) : ℤ)
    · rw [hZs_blk i hblk_i.1 hblk_i.2.le, hZs_blk (i + 1) (by omega) hblk_i.2]
      exact (hΦstep i hblk_i.1 hblk_i.2 Z_z (hZz_mem_ball _ ht₀_b)).2
    · have harm_i : ((min ctx.p z : ℕ) : ℤ) ≤ i ∧ i < ((max ctx.p z : ℕ) : ℤ) := by
        rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rw [hZs_arm i harm_i.1 harm_i.2.le _ ht₀_b, hZs_arm (i + 1) (by omega) harm_i.2 _ ht₀_b]
      exact (hsp.2.2 i harm_i.1 harm_i.2).2
  have hZt_anc : (F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
      (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (Z_seg (ctx.p : ℤ) (t₀ : ℂ)).2.re ∧
      ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
        (Z_seg (ctx.p : ℤ) (t₀ : ℂ)).1.re := by
    have hp_eq : Z_seg (ctx.p : ℤ) (t₀ : ℂ) = (t₀ : ℂ) • ctx.X₀_c ctx.p := by
      rw [hZs_arm (ctx.p : ℤ) (by exact_mod_cast min_le_left ctx.p z) (by exact_mod_cast le_max_left ctx.p z) _ ht₀_b]
      conv_lhs => rw [← ch.b_zero]; rw [hsp.2.1 0, P.Z_zero_eq]
    rw [hp_eq]; simpa [ArmBlockCtx.X₀_c, Complex.ofReal_mul] using hanc
  have horb_gc : ∀ i : ℤ, ctx.orb i ∈ F.goodCarrier k_s ∧ ctx.orb (i + 1) = (F.sec k_s).returnMap (ctx.orb i) :=
    fun i => ⟨(ctx.hcons.2 i).1, (ctx.hcons.2 i).2.2.1⟩
  have hbr := real_branch_consistency_seg SD hB0 hB_step hB_avoid
    (by exact_mod_cast min_le_left ctx.p r) (by exact_mod_cast le_max_left ctx.p r)
    horb_gc horb' hnotB hZt_re hZt_small hZt_step hZt_anc
  have hmatch_all : ∀ i : ℤ, ((min ctx.p r : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p r : ℕ) : ℤ) →
      (Z_seg i (t₀ : ℂ)).1.im = 0 ∧ (Z_seg i (t₀ : ℂ)).2.im = 0 ∧
      (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (ctx.orb i) ∧
      (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (ctx.orb i) = (Z_seg i (t₀ : ℂ)).2.re ∧
      (∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (ctx.orb i) = (Z_seg i (t₀ : ℂ)).1.re) ∧
      |(Z_seg i (t₀ : ℂ)).2.re| < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ := fun i hi1 hi2 => by
    have hre := hZt_re i hi1 hi2; have hsm := hZt_small i hi1 hi2; have hbi := hbr i hi1 hi2
    have hB2i : 2 ≤ (F.sec k_s).stepBound (ctx.orb i) := (SD.germ_spec (horb_gc i).1).1
    have hinv_pos : 0 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ := inv_pos.mpr (by linarith)
    have habs : |(Z_seg i (t₀ : ℂ)).2.re| < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ := by
      have hsq : |(Z_seg i (t₀ : ℂ)).2.re| ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 := by
        rw [sq_abs]; linarith [sq_nonneg (Z_seg i (t₀ : ℂ)).1.re]
      by_contra hge; push Not at hge
      exact (not_le_of_gt hsq) (pow_le_pow_left₀ hinv_pos.le hge 2)
    exact ⟨hre.1, hre.2, hbi.1, hbi.2.1, hbi.2.2, habs⟩
  have hbr_r := hbr (r : ℤ) (by exact_mod_cast min_le_right ctx.p r) (by exact_mod_cast le_max_right ctx.p r)
  have hDΦ_tr : DΦ (r : ℤ) Z_z = cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' (z : ℤ) (r : ℤ)) :=
    holo_seg_jacobian_eq_transferMat SD h₁ h₂ horb_gc horb' hΦa
      (fun i hi => (hΦreg i hi).2.1) (fun i hi => (hΦreg i hi).2.2.2) hΦstep (hZz_mem_ball _ ht₀_b)
      (fun i hi1 hi2 => by
        have hi_pr : ((min ctx.p r : ℕ) : ℤ) ≤ i ∧ i ≤ ((max ctx.p r : ℕ) : ℤ) := by
          rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have hm := hmatch_all i hi_pr.1 hi_pr.2
        rwa [hZs_blk i hi1 hi2] at hm)
      (r : ℤ) hr_I
  have harm_tr : armComposeMat (fun k => Pc.M_blk k (t₀ : ℂ)) =
      cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' (ctx.p : ℤ) (z : ℤ)) :=
    hPc_tr ht₀ horb' fun i hi1 hi2 => by
      have hi_pr : ((min ctx.p r : ℕ) : ℤ) ≤ i ∧ i ≤ ((max ctx.p r : ℕ) : ℤ) := by
        rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hm := hmatch_all i hi_pr.1 hi_pr.2
      rwa [hZs_arm i hi1 hi2 _ ht₀_b] at hm
  have hder_r : deriv (Z_seg (r : ℤ)) (t₀ : ℂ) =
      cMatApp (DΦ (r : ℤ) Z_z) (deriv (P.Z_bdry (Fin.last ch.K)) (t₀ : ℂ)) := by
    rw [hZr_eq]
    exact (deriv_comp_scaleTransferDisk (hΦreg (r : ℤ) hr_I).2.1 (hΦreg (r : ℤ) hr_I).2.2.2
      hZlast_diff hZz_mem_ball).2 (t₀ : ℂ) ht₀_b
  have hder_z : deriv (P.Z_bdry (Fin.last ch.K)) (t₀ : ℂ) =
      cMatApp (armComposeMat (fun k => Pc.M_blk k (t₀ : ℂ))) (ctx.X₀_c ctx.p) := by
    rw [← hPc_bdry]; exact deriv_Z_bdry_last_eq_armCompose Pc ht₀_b
  have hdet' : ∀ i : ℤ, ((F.sec k_s).returnDeriv (orb' i)).det = 1 :=
    fun i => (SD.good_germs (orb' i) (horb' i).1).2.2.2.2.1
  refine ⟨hbr_r.1, hbr_r.2.1, hbr_r.2.2, ?_⟩
  rw [hder_r, hder_z, hDΦ_tr, harm_tr, ← cMatApp_mul, ← cMatOfReal_mul_end,
    transferMat_mul_of_det_one hdet' (ctx.p : ℤ) (z : ℤ) (r : ℤ)]

/-- Full holomorphic displaced segment `Z_seg : ℤ → ℂ → ℂ × ℂ` on `ball 0 (Real.exp (ctx.ε * ctx.M_cut))`
extending `LargeBlockPropData` across one final `HasScaleTransferDisks` block `inSeg z r`, with
complex decay, real bracket, real branch matching, and exact chain-rule velocity identity at `r`. -/
theorem arm_holo_target_curve {d_plus d_minus h_mult b : ℝ → ℝ}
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
    {ctx : ArmBlockCtx SD} (h0_nn : 0 ≤ ctx.Δ ctx.p)
    {ch : ArmBlockCtx.LargeBlockChain ctx} (P : ArmBlockCtx.LargeBlockPropData ch)
    {r : ℕ} (hrj : r ≤ ctx.j)
    (hdir : (r ≤ ch.b (Fin.last ch.K) ∧ ch.b (Fin.last ch.K) ≤ ctx.p) ∨
            (ctx.p ≤ ch.b (Fin.last ch.K) ∧ ch.b (Fin.last ch.K) ≤ r))
    {m_min : ℝ} (hm_cut : ctx.M_cut ≤ m_min)
    (hlo : ∀ i : ℕ, inSeg (ch.b (Fin.last ch.K)) r i → m_min ≤ ctx.Δ i)
    (hhi : ∀ i : ℕ, inSeg (ch.b (Fin.last ch.K)) r i → ctx.Δ i ≤ (1 + ctx.ε / 4) * m_min)
    (hstep_end : (F.sec k_s).stepBound (ctx.orb ((max ctx.p r : ℕ) : ℤ)) <
      Real.exp ((1 - 17 * ctx.ε) * (if r ≤ ctx.p then ctx.Δ ctx.p else m_min))) :
    let R_dom : ℝ := Real.exp (ctx.ε * ctx.M_cut)
    ∃ Z_seg : ℤ → ℂ → ℂ × ℂ,
      (∀ t ∈ ball (0 : ℂ) R_dom, Z_seg (ctx.p : ℤ) t = t • ctx.X₀_c ctx.p) ∧
      (∀ i : ℤ, ((min ctx.p r : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p r : ℕ) : ℤ) →
        Z_seg i 0 = (0, 0) ∧ DifferentiableOn ℂ (Z_seg i) (ball 0 R_dom)) ∧
      (∀ i : ℤ, ((min ctx.p r : ℕ) : ℤ) ≤ i → i < ((max ctx.p r : ℕ) : ℤ) →
        ∀ t ∈ ball (0 : ℂ) R_dom,
          let x₀ : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
          let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
          let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
          let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
          let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Z_seg i t).1, w₀ + (Z_seg i t).2)
          Z_seg (i + 1) t = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      (∀ t ∈ ball (0 : ℂ) R_dom,
        cNorm (Z_seg (r : ℤ) t) ≤ ‖t‖ * Real.exp (-(1 - 16 * ctx.ε) * m_min)) ∧
      (∀ t₀ : ℝ, |t₀| < R_dom →
        (Z_seg (r : ℤ) (t₀ : ℂ)).1.im = 0 ∧ (Z_seg (r : ℤ) (t₀ : ℂ)).2.im = 0 ∧
        |det2 (ctx.E r) ((Z_seg (r : ℤ) (t₀ : ℂ)).1.re, (Z_seg (r : ℤ) (t₀ : ℂ)).2.re) - t₀| ≤
          (|t₀| + 2 * |t₀| ^ 2) * Real.exp (-3 * ctx.ε * m_min)) ∧
      (∀ {orb' : ℤ → Torus} {t₀ : ℝ}, |t₀| < R_dom →
        (∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i)) →
        orb' (ctx.p : ℤ) ∉ B_torus →
        ((F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
         (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (t₀ • ctx.X₀ ctx.p).2 ∧
         ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
           (t₀ • ctx.X₀ ctx.p).1) →
        (F.sec k_s).sheet (orb' (r : ℤ)) = (F.sec k_s).sheet (ctx.orb (r : ℤ)) ∧
        (F.sec k_s).energy (orb' (r : ℤ)) - (F.sec k_s).energy (ctx.orb (r : ℤ)) = (Z_seg (r : ℤ) (t₀ : ℂ)).2.re ∧
        (∃ m_r : ℤ, F.phaseLift k_s (orb' (r : ℤ)) + (m_r : ℝ) - F.phaseLift k_s (ctx.orb (r : ℤ)) =
          (Z_seg (r : ℤ) (t₀ : ℂ)).1.re) ∧
        deriv (Z_seg (r : ℤ)) (t₀ : ℂ) =
          cMatApp (cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' (ctx.p : ℤ) (r : ℤ))) (ctx.X₀_c ctx.p)) := by
  intro R_dom
  obtain ⟨Pc, hPc_bdry, hPc_blk, hPc_tr⟩ := arm_canonical_prop_and_transferMat h0_nn P
  let z : ℕ := ch.b (Fin.last ch.K)
  have hzj : z ≤ ctx.j := ch.b_le_j (Fin.last ch.K)
  have hε_pos : 0 < ctx.ε := ctx.ε_pos
  have hε_lt : 25 * ctx.ε < 1 := by
    have : 25 * ctx.ε = ctx.κ := by dsimp only [ArmBlockCtx.ε, armPropEps]; ring
    linarith [ctx.hκ_lt1]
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
  -- Operator norm bound on `inSeg z r`
  have hCT_exp : ctx.C_T * (2 + m_min) ^ ctx.C_T ≤ Real.exp (2 * ctx.ε * m_min) := by
    have hden_pos : 0 < 1 - Real.exp (-8 * ctx.ε) := by
      have : Real.exp (-8 * ctx.ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hden_le1 : 1 - Real.exp (-8 * ctx.ε) ≤ 1 := by linarith [Real.exp_pos (-8 * ctx.ε)]
    have hC_le : ctx.C_T ≤ ctx.C_4 / (1 - Real.exp (-8 * ctx.ε)) :=
      ctx.C_T_le_C_4.trans (le_div_iff₀ hden_pos |>.mpr (by nlinarith))
    have hpow : (2 + m_min) ^ ctx.C_T ≤ (2 + m_min) ^ ctx.C_4 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) ctx.C_T_le_C_4
    exact (mul_le_mul hC_le hpow (by positivity) (by positivity)).trans
      (poly_le_exp_of_ge (by positivity) (by linarith) (by positivity) (ctx.M_cut_ge_p3.trans hm_cut))
  have hT_le : ∀ i : ℕ, inSeg z r i → eucOpNorm (ctx.T z i) ≤ Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) := fun i hi => by
    have hij : i ≤ ctx.j := hi.2.trans (max_le hzj hrj)
    have hT := ctx.htri hzj hij fun u hu1 hu2 =>
      hlo u ⟨by dsimp only [inSeg] at hi; omega, by dsimp only [inSeg] at hi; omega⟩
    rw [abs_of_pos hm_pos] at hT
    calc eucOpNorm (ctx.T z i)
        ≤ ctx.C_T * (2 + m_min) ^ ctx.C_T * Real.exp (m_z + ctx.Δ i - 2 * m_min) := hT
      _ ≤ Real.exp (2 * ctx.ε * m_min) * Real.exp ((1 / 2 : ℝ) * ctx.ε * m_min) :=
          mul_le_mul hCT_exp (Real.exp_le_exp.mpr (by linarith [hhi i hi])) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) := by rw [← Real.exp_add]; congr 1; ring
  let a_blk : ℕ := min z r
  let b_blk : ℕ := max z r
  have hab : a_blk ≤ b_blk := min_le_max
  have hbj : b_blk ≤ ctx.j := max_le hzj hrj
  have hwin := block_within_end_window ctx.hCB hab hbj ctx.hdepth (ctx.M_cut_ge_win.trans hm_cut)
    fun i hi1 hi2 => by change ctx.Δ i ≤ 2 * m_min; have := hhi i ⟨hi1, hi2⟩; nlinarith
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
  have hsub_last : ball (0 : ℂ) R_dom ⊆ ball 0 (Real.exp (ctx.ε * (if _hk : (Fin.last ch.K).val = 0 then ctx.M_cut
      else ctx.Δ (ch.b ⟨(Fin.last ch.K).val - 1, by omega⟩)))) := by
    by_cases hK0 : ch.K = 0
    · simp only [Fin.val_last, hK0, ↓reduceDIte]; exact Subset.rfl
    · simp only [Fin.val_last, hK0, ↓reduceDIte]
      exact ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut ⟨ch.K - 1, by omega⟩) hε_pos.le))
  have hZlast_diff : DifferentiableOn ℂ (P.Z_bdry (Fin.last ch.K)) (ball 0 R_dom) :=
    (P.Z_bdry_diff (Fin.last ch.K)).mono hsub_last
  have hp1 : 2 * ctx.C_5 * (2 + m_z) ^ ctx.C_5 ≤ Real.exp (13 * ctx.ε * m_z) :=
    poly_le_exp_of_ge (by positivity) (by linarith) (by positivity) (ctx.M_cut_ge_p1.trans hmz_cut)
  have hm_rpow : m_min ^ (9 / 10 : ℝ) ≤ ctx.ε * m_min :=
    rpow_nine_tenths_le_mul hε_pos (by linarith) (ctx.M_cut_ge_rpow.trans hm_cut)
  have hZz_le_ball : ∀ t ∈ ball (0 : ℂ) R_dom,
      cNorm (P.Z_bdry (Fin.last ch.K) t) ≤ (1 / 2 : ℝ) * ‖t‖ * Real.exp (-(1 - 13 * ctx.ε) * m_min) := fun t ht => by
    have hraw := P.Z_bdry_le (Fin.last ch.K) t (hsub_last ht)
    have h1 : cNorm (P.Z_bdry (Fin.last ch.K) t) ≤ (1 / 2 : ℝ) * ‖t‖ * Real.exp (-(1 - 13 * ctx.ε) * m_z) := by
      calc cNorm (P.Z_bdry (Fin.last ch.K) t)
          ≤ (1 / 2 : ℝ) * (2 * ctx.C_5 * (2 + m_z) ^ ctx.C_5) * ‖t‖ * Real.exp (-m_z) := by linarith
        _ ≤ (1 / 2 : ℝ) * Real.exp (13 * ctx.ε * m_z) * ‖t‖ * Real.exp (-m_z) := by
            have := mul_le_mul_of_nonneg_left hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (norm_nonneg _)) (Real.exp_pos _).le
        _ = (1 / 2 : ℝ) * ‖t‖ * Real.exp (-(1 - 13 * ctx.ε) * m_z) := by
            have hex : Real.exp (13 * ctx.ε * m_z) * Real.exp (-m_z) = Real.exp (-(1 - 13 * ctx.ε) * m_z) := by
              rw [← Real.exp_add]; congr 1; ring
            calc _ = (1 / 2 : ℝ) * ‖t‖ * (Real.exp (13 * ctx.ε * m_z) * Real.exp (-m_z)) := by ring
              _ = _ := by rw [hex]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm_min_le_mz (by linarith))) (by positivity))
  have hratio_ball : ∀ t ∈ ball (0 : ℂ) R_dom,
      Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry (Fin.last ch.K) t) < 1 / 2 := fun t ht => by
    have ht_lt : ‖t‖ < Real.exp (ctx.ε * m_min) := by
      rw [mem_ball, dist_zero_right] at ht
      exact ht.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_cut hε_pos.le))
    calc Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry (Fin.last ch.K) t)
        ≤ Real.exp (ctx.ε * m_min) * Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) *
            ((1 / 2 : ℝ) * ‖t‖ * Real.exp (-(1 - 13 * ctx.ε) * m_min)) :=
          mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hm_rpow) hM_le (by linarith) (Real.exp_pos _).le)
            (hZz_le_ball t ht) (cNorm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * ‖t‖ * Real.exp (-(1 - (33 / 2 : ℝ) * ctx.ε) * m_min) := by
          have hex : Real.exp (ctx.ε * m_min) * Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) *
              Real.exp (-(1 - 13 * ctx.ε) * m_min) = Real.exp (-(1 - (33 / 2 : ℝ) * ctx.ε) * m_min) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc _ = (1 / 2 : ℝ) * ‖t‖ * (Real.exp (ctx.ε * m_min) * Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) *
                Real.exp (-(1 - 13 * ctx.ε) * m_min)) := by ring
            _ = _ := by rw [hex]
      _ < (1 / 2 : ℝ) * Real.exp (ctx.ε * m_min) * Real.exp (-(1 - (33 / 2 : ℝ) * ctx.ε) * m_min) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ht_lt (by norm_num)) (Real.exp_pos _)
      _ = (1 / 2 : ℝ) * Real.exp (-(1 - (35 / 2 : ℝ) * ctx.ε) * m_min) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 1 / 2 := by
          have hex1 : Real.exp (-(1 - (35 / 2 : ℝ) * ctx.ε) * m_min) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hm_pos.le)
          linarith
  have hZz_mem_ball : ∀ t ∈ ball (0 : ℂ) R_dom, P.Z_bdry (Fin.last ch.K) t ∈ cBall rad := fun t ht => by
    rw [mem_cBall_iff hrad_pos]; dsimp only [rad]
    rw [lt_div_iff₀ (by linarith : 0 < M_max), Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
    have heq : cNorm (P.Z_bdry (Fin.last ch.K) t) * M_max * Real.exp (m_min ^ (9 / 10 : ℝ)) =
        Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry (Fin.last ch.K) t) := by ring
    linarith [hratio_ball t ht]
  let Z_seg (i : ℤ) (t : ℂ) : ℂ × ℂ :=
    if ((min z r : ℕ) : ℤ) ≤ i ∧ i ≤ ((max z r : ℕ) : ℤ) then
      Φ i (P.Z_bdry (Fin.last ch.K) t)
    else glueArmZ P t i
  have hZs_blk : ∀ i : ℤ, ((min z r : ℕ) : ℤ) ≤ i → i ≤ ((max z r : ℕ) : ℤ) →
      Z_seg i = fun t => Φ i (P.Z_bdry (Fin.last ch.K) t) := fun i hi1 hi2 => by
    funext t; simp only [Z_seg, hi1, hi2, and_self, ↓reduceIte]
  have hZs_arm : ∀ i : ℤ, ((min ctx.p z : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p z : ℕ) : ℤ) →
      ∀ t ∈ ball (0 : ℂ) R_dom, Z_seg i t = glueArmZ P t i := fun i hi1 hi2 t ht => by
    by_cases hmem : ((min z r : ℕ) : ℤ) ≤ i ∧ i ≤ ((max z r : ℕ) : ℤ)
    · have hiz : i = (z : ℤ) := by rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      subst hiz; rw [hZs_blk (z : ℤ) h₁ h₂]; dsimp only; rw [hΦa _ (hZz_mem_ball t ht)]
      exact ((glueArmZ_spec P ht).2.1 (Fin.last ch.K)).symm
    · simp only [Z_seg, hmem, ↓reduceIte]
  have hr_I : (r : ℤ) ∈ I_seg := Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_right z r, by exact_mod_cast le_max_right z r⟩
  have hZr_eq : Z_seg (r : ℤ) = fun t => Φ (r : ℤ) (P.Z_bdry (Fin.last ch.K) t) :=
    hZs_blk (r : ℤ) (by exact_mod_cast min_le_right z r) (by exact_mod_cast le_max_right z r)
  have hdecay_ball : ∀ t ∈ ball (0 : ℂ) R_dom,
      cNorm (Z_seg (r : ℤ) t) ≤ ‖t‖ * Real.exp (-(1 - 16 * ctx.ε) * m_min) := fun t ht => by
    rw [hZr_eq]
    have hq := single_block_holomorphic_error hrad_pos (by linarith : 0 ≤ M_max)
      (hΦreg (r : ℤ) hr_I).1 (hΦreg (r : ℤ) hr_I).2.1 (hΦreg (r : ℤ) hr_I).2.2.2 (hΦder (r : ℤ) hr_I) (hZz_mem_ball t ht)
    have hfac_le : 1 + 2 * Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry (Fin.last ch.K) t) ≤ 2 := by
      linarith [hratio_ball t ht]
    have hfac_nn : 0 ≤ 1 + 2 * Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry (Fin.last ch.K) t) :=
      add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) (by linarith)) (cNorm_nonneg _))
    calc cNorm (Φ (r : ℤ) (P.Z_bdry (Fin.last ch.K) t))
        ≤ eucOpNorm (ctx.T z r) * (1 + 2 * Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry (Fin.last ch.K) t)) *
            cNorm (P.Z_bdry (Fin.last ch.K) t) := hq.2
      _ ≤ Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * 2 * ((1 / 2 : ℝ) * ‖t‖ * Real.exp (-(1 - 13 * ctx.ε) * m_min)) :=
          mul_le_mul (mul_le_mul (hT_le r hr_mem) hfac_le hfac_nn (Real.exp_pos _).le) (hZz_le_ball t ht) (cNorm_nonneg _) (by positivity)
      _ = ‖t‖ * Real.exp (-(1 - (31 / 2 : ℝ) * ctx.ε) * m_min) := by
          have hex : Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * Real.exp (-(1 - 13 * ctx.ε) * m_min) =
              Real.exp (-(1 - (31 / 2 : ℝ) * ctx.ε) * m_min) := by rw [← Real.exp_add]; congr 1; ring
          calc _ = ‖t‖ * (Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * Real.exp (-(1 - 13 * ctx.ε) * m_min)) := by ring
            _ = _ := by rw [hex]
      _ ≤ ‖t‖ * Real.exp (-(1 - 16 * ctx.ε) * m_min) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hm_pos.le)) (norm_nonneg _)
  refine ⟨Z_seg, ?_, ?_, ?_, hdecay_ball, ?_, ?_⟩
  · -- Anchor at `ctx.p`
    intro t ht
    rw [hZs_arm (ctx.p : ℤ) (by exact_mod_cast min_le_left ctx.p z) (by exact_mod_cast le_max_left ctx.p z) t ht]
    conv_lhs => rw [← ch.b_zero]
    rw [(glueArmZ_spec P ht).2.1 0, P.Z_zero_eq]
  · -- Zero at `0` and holomorphic on `ball 0 R_dom`
    intro i hi1 hi2
    by_cases hmem : ((min z r : ℕ) : ℤ) ≤ i ∧ i ≤ ((max z r : ℕ) : ℤ)
    · rw [hZs_blk i hmem.1 hmem.2]
      exact ⟨by dsimp only; rw [P.Z_bdry_zero, (hΦreg i (Finset.mem_Icc.mpr hmem)).1],
        (hΦreg i (Finset.mem_Icc.mpr hmem)).2.1.comp hZlast_diff hZz_mem_ball⟩
    · have harm : ((min ctx.p z : ℕ) : ℤ) ≤ i ∧ i ≤ ((max ctx.p z : ℕ) : ℤ) := by
        rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have heq : Z_seg i = fun t => glueArmZ P t i := by funext t; simp only [Z_seg, hmem, ↓reduceIte]
      rw [heq]
      exact ⟨glueArmZ_zero_all P i, glueArmZ_diff_all P i⟩
  · -- One-step `sectionLiftStep` equation on `[min ctx.p r, max ctx.p r)`
    intro i hi1 hi2 t ht
    by_cases hblk_i : ((min z r : ℕ) : ℤ) ≤ i ∧ i < ((max z r : ℕ) : ℤ)
    · rw [hZs_blk i hblk_i.1 hblk_i.2.le, hZs_blk (i + 1) (by omega) hblk_i.2]
      exact (hΦstep i hblk_i.1 hblk_i.2 _ (hZz_mem_ball t ht)).2
    · have harm_i : ((min ctx.p z : ℕ) : ℤ) ≤ i ∧ i < ((max ctx.p z : ℕ) : ℤ) := by
        rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rw [hZs_arm i harm_i.1 harm_i.2.le t ht, hZs_arm (i + 1) (by omega) harm_i.2 t ht]
      exact ((glueArmZ_spec P ht).2.2 i harm_i.1 harm_i.2).2
  · -- Reality & real bracket at `r`
    intro t₀ ht₀
    have ht₀_b : (t₀ : ℂ) ∈ ball (0 : ℂ) R_dom := by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀
    set Z_z := P.Z_bdry (Fin.last ch.K) (t₀ : ℂ)
    have hZz_re := P.Z_bdry_real (Fin.last ch.K) t₀ ht₀
    have hZz_cEq : Z_z = ((Z_z.1.re : ℂ), (Z_z.2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl hZz_re.1) (Complex.ext rfl hZz_re.2)
    have hZr_re : (Z_seg (r : ℤ) (t₀ : ℂ)).1.im = 0 ∧ (Z_seg (r : ℤ) (t₀ : ℂ)).2.im = 0 := by
      rw [hZr_eq]; dsimp only; rw [show P.Z_bdry (Fin.last ch.K) (t₀ : ℂ) = Z_z from rfl, hZz_cEq]
      exact (hΦreg (r : ℤ) hr_I).2.2.1 Z_z.1.re Z_z.2.re (hZz_cEq ▸ hZz_mem_ball _ ht₀_b)
    -- Use `arm_target_decay_and_bracket`? No, prove the bracket directly from `hΦder` + `P.Z_bdry_err_le`!
    have hp2 : 2 * ctx.C_4 * ctx.C_5 ^ 2 * (2 + m_z) ^ (ctx.C_4 + 2 * ctx.C_5) ≤ Real.exp (15 * ctx.ε * m_z) :=
      poly_le_exp_of_ge (by positivity) (by linarith) (by positivity) (ctx.M_cut_ge_p2.trans hmz_cut)
    have hZz_sq_le : (cNorm Z_z) ^ 2 ≤ |t₀| ^ 2 * Real.exp (-(2 - 15 * ctx.ε) * m_min) := by
      have hraw : cNorm Z_z ≤ ctx.C_5 * (2 + m_z) ^ ctx.C_5 * |t₀| * Real.exp (-m_z) := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using P.Z_bdry_le (Fin.last ch.K) (t₀ : ℂ) (hsub_last ht₀_b)
      have hC5_sq : ctx.C_5 ^ 2 * (2 + m_z) ^ (2 * ctx.C_5) ≤ Real.exp (15 * ctx.ε * m_z) :=
        (mul_le_mul (by nlinarith [sq_nonneg ctx.C_5]) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          (Real.rpow_nonneg (by linarith) _) (by positivity)).trans hp2
      have hsq1 := pow_le_pow_left₀ (cNorm_nonneg Z_z) hraw 2
      have hrhs_eq : (ctx.C_5 * (2 + m_z) ^ ctx.C_5 * |t₀| * Real.exp (-m_z)) ^ 2 =
          (ctx.C_5 ^ 2 * (2 + m_z) ^ (2 * ctx.C_5)) * |t₀| ^ 2 * Real.exp (-2 * m_z) := by
        have hrp : ((2 + m_z) ^ ctx.C_5) ^ 2 = (2 + m_z) ^ (2 * ctx.C_5) := by
          rw [← Real.rpow_natCast ((2 + m_z) ^ ctx.C_5) 2, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
        have hex : (Real.exp (-m_z)) ^ 2 = Real.exp (-2 * m_z) := by rw [sq, ← Real.exp_add]; congr 1; ring
        calc _ = ctx.C_5 ^ 2 * ((2 + m_z) ^ ctx.C_5) ^ 2 * |t₀| ^ 2 * (Real.exp (-m_z)) ^ 2 := by ring
          _ = _ := by rw [hrp, hex]
      rw [hrhs_eq] at hsq1
      calc (cNorm Z_z) ^ 2 ≤ Real.exp (15 * ctx.ε * m_z) * |t₀| ^ 2 * Real.exp (-2 * m_z) :=
            hsq1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC5_sq (sq_nonneg _)) (Real.exp_pos _).le)
        _ = |t₀| ^ 2 * Real.exp (-(2 - 15 * ctx.ε) * m_z) := by
            rw [mul_comm (Real.exp (15 * ctx.ε * m_z)), mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ |t₀| ^ 2 * Real.exp (-(2 - 15 * ctx.ε) * m_min) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm_min_le_mz (by linarith))) (sq_nonneg _)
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
          ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k_prev) hε_pos.le)) ht₀_b
        have herr := P.Z_bdry_err_le k_prev (t₀ : ℂ) ht_prev
        rw [hsucc, Complex.norm_real, Real.norm_eq_abs] at herr
        exact herr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_left hm_prev_ge (show 0 ≤ 6 * ctx.ε by linarith); linarith)) (abs_nonneg _))
    have hq := single_block_holomorphic_error hrad_pos (by linarith : 0 ≤ M_max)
      (hΦreg (r : ℤ) hr_I).1 (hΦreg (r : ℤ) hr_I).2.1 (hΦreg (r : ℤ) hr_I).2.2.2 (hΦder (r : ℤ) hr_I) (hZz_mem_ball _ ht₀_b)
    let Z_r := Z_seg (r : ℤ) (t₀ : ℂ)
    have hZr_def : Z_r = Φ (r : ℤ) Z_z := by dsimp only [Z_r, Z_z]; rw [hZr_eq]
    have hsplit : Z_r - (t₀ : ℂ) • ctx.X₀_c r =
        (Z_r - cMatApp (cMatOfReal (ctx.T z r)) Z_z) + cMatApp (cMatOfReal (ctx.T z r)) (Z_z - (t₀ : ℂ) • ctx.X₀_c z) := by
      rw [cMatApp_sub, cMatApp_smul, ctx.X₀_c_trans z r]; abel
    have hnonlin : cNorm (Z_r - cMatApp (cMatOfReal (ctx.T z r)) Z_z) ≤
        2 * |t₀| ^ 2 * Real.exp (-(2 - 21 * ctx.ε) * m_min) := by
      rw [hZr_def]
      calc cNorm (Φ (r : ℤ) Z_z - cMatApp (cMatOfReal (ctx.T z r)) Z_z)
          ≤ 2 * eucOpNorm (ctx.T z r) * (Real.exp (m_min ^ (9 / 10 : ℝ)) * M_max * cNorm Z_z) * cNorm Z_z := hq.1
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
                Real.exp (-(2 - 21 * ctx.ε) * m_min) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc _ = 2 * |t₀| ^ 2 * (Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * Real.exp (ctx.ε * m_min) *
                  Real.exp ((5 / 2 : ℝ) * ctx.ε * m_min) * Real.exp (-(2 - 15 * ctx.ε) * m_min)) := by ring
              _ = _ := by rw [hex]
    have hlin : cNorm (cMatApp (cMatOfReal (ctx.T z r)) (Z_z - (t₀ : ℂ) • ctx.X₀_c z)) ≤
        |t₀| * Real.exp (-(1 + (7 / 2 : ℝ) * ctx.ε) * m_min) :=
      (cNorm_cMatOfReal_app_le _ _).trans <|
        (mul_le_mul (hT_le r hr_mem) hZz_err (cNorm_nonneg _) (Real.exp_pos _).le).trans_eq (by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring)
    have hdiff_cNorm : norm2 ((Z_r.1.re, Z_r.2.re) - t₀ • ctx.X₀ r) = cNorm (Z_r - (t₀ : ℂ) • ctx.X₀_c r) := by
      unfold norm2 normSq2 cNorm cNormSq ArmBlockCtx.X₀_c
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      have h1 : Z_r.1.im = 0 := hZr_re.1
      have h2 : Z_r.2.im = 0 := hZr_re.2
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, h1, h2, mul_zero, sub_zero, add_zero, zero_mul]
      ring_nf
    have hdet_sub : det2 (ctx.E r) (Z_r.1.re, Z_r.2.re) - t₀ = det2 (ctx.E r) ((Z_r.1.re, Z_r.2.re) - t₀ • ctx.X₀ r) := by
      have h1 : det2 (ctx.E r) (t₀ • ctx.X₀ r) = t₀ := by
        have : det2 (ctx.E r) (t₀ • ctx.X₀ r) = t₀ * det2 (ctx.E r) (ctx.X₀ r) := by simp [det2]; ring
        rw [this, ctx.det2_E_X₀ r, mul_one]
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
    refine ⟨hZr_re.1, hZr_re.2, ?_⟩
    calc |det2 (ctx.E r) (Z_r.1.re, Z_r.2.re) - t₀|
        = |det2 (ctx.E r) ((Z_r.1.re, Z_r.2.re) - t₀ • ctx.X₀ r)| := by rw [hdet_sub]
      _ ≤ Real.exp (ctx.Δ r) * cNorm (Z_r - (t₀ : ℂ) • ctx.X₀_c r) := by rw [← hE_norm, ← hdiff_cNorm]; exact det2_le_norm2_mul' _ _
      _ ≤ Real.exp ((1 + ctx.ε / 4) * m_min) *
            (2 * |t₀| ^ 2 * Real.exp (-(2 - 21 * ctx.ε) * m_min) + |t₀| * Real.exp (-(1 + (7 / 2 : ℝ) * ctx.ε) * m_min)) :=
          mul_le_mul (Real.exp_le_exp.mpr hΔr_le) htot (cNorm_nonneg _) (Real.exp_pos _).le
      _ = 2 * |t₀| ^ 2 * Real.exp (-(1 - (85 / 4 : ℝ) * ctx.ε) * m_min) + |t₀| * Real.exp (-(13 / 4 : ℝ) * ctx.ε * m_min) := by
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
  · -- Real branch match + exact chain-rule velocity identity at `r`
    intro orb' t₀ ht₀ horb' hnotB hanc
    exact arm_holo_target_matched_vel SD hB0 hB_step hB_avoid hPc_bdry hPc_tr hdir hm_cut
      hm_min_le_mz hstep_end hΦa hΦreg hΦstep hZlast_diff hZz_mem_ball hZs_blk hZs_arm
      hdecay_ball ht₀ horb' hnotB hanc

end

end SmallParameterStandardMap.TwoPeak.R18
