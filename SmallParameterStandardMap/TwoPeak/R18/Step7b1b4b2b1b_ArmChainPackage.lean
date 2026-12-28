module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b1b_ArmHoloCurve

@[expose] public section

/-!
# `R18` Step 7b1b4b2b1b: Block Depth Sandwich (`R07` eq. (2)) & Single-Chain Arm Package

Exports:
1. `block_depth_sandwich`: eq. (2) of `R07` (`κ * Δ a ≤ Δ i ≤ (2 - κ) * Δ a` on every block).
2. `arm_chain_holo_and_matched_vel`: single greedy `LargeBlockChain` from `ctx.p` toward `b_end`
   stopping at `ctx.M_cut`, together with `glueArmZ P`, interior exponential decay, boundary
   brackets, and real branch matching + exact chain-rule velocity identity at `z_end`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma norm2_smul_c (c : ℝ) (u : ℝ × ℝ) : norm2 (c • u) = |c| * norm2 u := by
  unfold norm2 normSq2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * u.1) ^ 2 + (c * u.2) ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma abs_det2_le_c (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1

/-- Equation `(2)` of `R07`: on any block `k` of a `LargeBlockChain` with start depth
`m = ctx.Δ (ch.b k.castSucc)`, every `i ∈ inSeg (ch.b k.castSucc) (ch.b k.succ)` satisfies
`ctx.κ * m ≤ ctx.Δ i ≤ (2 - ctx.κ) * m`. -/
lemma block_depth_sandwich {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} (ch : ArmBlockCtx.LargeBlockChain ctx)
    (k : Fin ch.K) {i : ℕ} (hi : inSeg (ch.b k.castSucc) (ch.b k.succ) i) :
    ctx.κ * ctx.Δ (ch.b k.castSucc) ≤ ctx.Δ i ∧
    ctx.Δ i ≤ (2 - ctx.κ) * ctx.Δ (ch.b k.castSucc) := by
  let a : ℕ := ch.b k.castSucc
  have hnorm : eucOpNorm (ctx.T a i) ≤ Real.exp ((1 - ctx.κ) * ctx.Δ a) := ch.block_norm k i hi
  have hE_norm : ∀ u : ℕ, norm2 (ctx.E u) = Real.exp (ctx.Δ u) := fun u => by
    have he1 : norm2 (ctx.e (u : ℤ)) = 1 := (ctx.hcons.2 (u : ℤ)).2.2.2.2.1
    rw [ArmBlockCtx.E, norm2_smul_c, abs_of_pos (Real.exp_pos _), he1, mul_one]
  have hdet_orb : ∀ t : ℤ, ((F.sec k_s).returnDeriv (ctx.orb t)).det = 1 :=
    fun t => (SD.good_germs (ctx.orb t) (ctx.hcons.2 t).1).2.2.2.2.1
  have hE_tr : ∀ u v : ℕ, matApp (ctx.T u v) (ctx.E u) = ctx.E v := fun u v => by
    have htr : matApp (ctx.T u v) (ctx.e (u : ℤ)) = Real.exp (ctx.H (v : ℤ) - ctx.H (u : ℤ)) • ctx.e (v : ℤ) :=
      transferMat_app_e ctx.hcons (u : ℤ) (v : ℤ)
    change matApp (ctx.T u v) (Real.exp (ctx.H (u : ℤ) - ctx.u) • ctx.e (u : ℤ)) =
      Real.exp (ctx.H (v : ℤ) - ctx.u) • ctx.e (v : ℤ)
    rw [show matApp (ctx.T u v) (Real.exp (ctx.H (u : ℤ) - ctx.u) • ctx.e (u : ℤ)) =
        Real.exp (ctx.H (u : ℤ) - ctx.u) • matApp (ctx.T u v) (ctx.e (u : ℤ)) from sl2MatApp_smul _ _ _,
      htr, smul_smul, ← Real.exp_add]
    congr 2; ring
  have hup : ctx.Δ i ≤ (2 - ctx.κ) * ctx.Δ a := by
    have hle : Real.exp (ctx.Δ i) ≤ Real.exp ((2 - ctx.κ) * ctx.Δ a) := by
      calc Real.exp (ctx.Δ i) = norm2 (ctx.E i) := (hE_norm i).symm
        _ = norm2 (matApp (ctx.T a i) (ctx.E a)) := by rw [hE_tr a i]
        _ ≤ eucOpNorm (ctx.T a i) * norm2 (ctx.E a) := norm2_matApp_le_eucOpNorm _ _
        _ ≤ Real.exp ((1 - ctx.κ) * ctx.Δ a) * Real.exp (ctx.Δ a) := by
            rw [hE_norm a]; exact mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le
        _ = Real.exp ((2 - ctx.κ) * ctx.Δ a) := by rw [← Real.exp_add]; congr 1; ring
    exact Real.exp_le_exp.mp hle
  have hlo : ctx.κ * ctx.Δ a ≤ ctx.Δ i := by
    have hT_inv : ctx.T i a = (ctx.T a i)⁻¹ := transferMat_inv_eq hdet_orb (a : ℤ) (i : ℤ)
    have hT_det : (ctx.T a i).det = 1 := transferMat_det_one hdet_orb (a : ℤ) (i : ℤ)
    have hnorm_inv : eucOpNorm (ctx.T i a) = eucOpNorm (ctx.T a i) := by
      rw [hT_inv]; exact eucOpNorm_inv_of_det_one hT_det
    have hle : Real.exp (ctx.Δ a) ≤ Real.exp ((1 - ctx.κ) * ctx.Δ a + ctx.Δ i) := by
      calc Real.exp (ctx.Δ a) = norm2 (ctx.E a) := (hE_norm a).symm
        _ = norm2 (matApp (ctx.T i a) (ctx.E i)) := by rw [hE_tr i a]
        _ ≤ eucOpNorm (ctx.T i a) * norm2 (ctx.E i) := norm2_matApp_le_eucOpNorm _ _
        _ ≤ Real.exp ((1 - ctx.κ) * ctx.Δ a) * Real.exp (ctx.Δ i) := by
            rw [hnorm_inv, hE_norm i]; exact mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le
        _ = Real.exp ((1 - ctx.κ) * ctx.Δ a + ctx.Δ i) := (Real.exp_add _ _).symm
    have h1 := Real.exp_le_exp.mp hle; linarith
  exact ⟨hlo, hup⟩

private lemma deriv_Z_bdry_last_eq_c {d_plus d_minus h_mult b : ℝ → ℝ}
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

private lemma glueArmZ_diff_c {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (P : ArmBlockCtx.LargeBlockPropData ch) (i : ℤ) :
    DifferentiableOn ℂ (fun t => glueArmZ P t i) (ball 0 (Real.exp (ctx.ε * ctx.M_cut))) := by
  have hsub : ∀ k : Fin ch.K, ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) ⊆
      ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) := fun k =>
    ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k) ctx.ε_pos.le))
  by_cases h1 : ∃ k : Fin ch.K, inSeg (ch.b k.castSucc) (ch.b k.succ) i.toNat ∧ 0 ≤ i
  · let k := h1.choose; have hk := h1.choose_spec
    have heq : (fun t => glueArmZ P t i) = P.Z_blk k i := by funext t; unfold glueArmZ; simp only [h1, ↓reduceDIte]; rfl
    rw [heq, ← Int.toNat_of_nonneg hk.2]; exact (P.Z_blk_diff k i.toNat hk.1).mono (hsub k)
  · by_cases h2 : i = (ctx.p : ℤ)
    · have heq : (fun t => glueArmZ P t i) = fun t => t • ctx.X₀_c ctx.p := by
        funext t; unfold glueArmZ; simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]
      rw [heq]; exact (differentiable_id.smul_const _).differentiableOn
    · have heq : (fun t => glueArmZ P t i) = fun _ => (0, 0) := by
        funext t; unfold glueArmZ; simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]
      rw [heq]; exact differentiableOn_const _

/-- Single greedy `LargeBlockChain` from `ctx.p` toward `b_end` stopping at `ctx.M_cut`, together
with `Z_arm = glueArmZ P`, interior exponential decay, boundary brackets, and real branch matching
+ exact chain-rule velocity identity at `z_end = ch.b (Fin.last ch.K)`. -/
theorem arm_chain_holo_and_matched_vel {d_plus d_minus h_mult b : ℝ → ℝ}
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
    (ctx : ArmBlockCtx SD) (hΔp_cut : ctx.M_cut ≤ ctx.Δ ctx.p)
    {b_end : ℕ} (_hbj : b_end ≤ ctx.j)
    (hblk : HasArmBlockChain ctx.Δ ctx.T ctx.j ctx.p b_end ctx.κ ctx.M_cut) :
    let R_dom : ℝ := Real.exp (ctx.ε * ctx.M_cut)
    ∃ (ch : ArmBlockCtx.LargeBlockChain ctx) (Z_arm : ℤ → ℂ → ℂ × ℂ),
      (b_end ≤ ctx.p → ∀ k : Fin ch.K, ch.b k.succ ≤ ch.b k.castSucc) ∧
      (ctx.p ≤ b_end → ∀ k : Fin ch.K, ch.b k.castSucc ≤ ch.b k.succ) ∧
      inSeg ctx.p b_end (ch.b (Fin.last ch.K)) ∧
      (ctx.Δ (ch.b (Fin.last ch.K)) ≤ ctx.M_cut ∨
        ∀ i : ℕ, inSeg (ch.b (Fin.last ch.K)) b_end i → ctx.Δ (ch.b (Fin.last ch.K)) - 1 < ctx.Δ i) ∧
      (∀ i : ℤ, Z_arm i 0 = (0, 0) ∧ DifferentiableOn ℂ (Z_arm i) (ball 0 R_dom)) ∧
      (∀ t₀ : ℝ, |t₀| < R_dom → ∀ i : ℤ, (Z_arm i (t₀ : ℂ)).1.im = 0 ∧ (Z_arm i (t₀ : ℂ)).2.im = 0) ∧
      (∀ i : ℤ, ((min ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) ≤ i →
        i < ((max ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) → ∀ t ∈ ball (0 : ℂ) R_dom,
          let x₀ : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
          let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
          let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
          let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
          let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Z_arm i t).1, w₀ + (Z_arm i t).2)
          Z_arm (i + 1) t = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      (∀ i : ℕ, inSeg ctx.p (ch.b (Fin.last ch.K)) i → ∀ t ∈ ball (0 : ℂ) R_dom,
        cNorm (Z_arm (i : ℤ) t) ≤ ‖t‖ * Real.exp (-(ctx.κ / 2) * max ctx.M_cut (ctx.Δ i / 2))) ∧
      (∀ k : Fin ch.K, ∀ t₀ : ℝ, |t₀| < R_dom →
        |det2 (ctx.E (ch.b k.succ)) ((Z_arm (ch.b k.succ : ℤ) (t₀ : ℂ)).1.re,
            (Z_arm (ch.b k.succ : ℤ) (t₀ : ℂ)).2.re) - t₀| ≤
          |t₀| * Real.exp (-6 * ctx.ε * ctx.Δ (ch.b k.castSucc))) ∧
      (∀ {orb' : ℤ → Torus} {t₀ : ℝ}, |t₀| < R_dom →
        (F.sec k_s).stepBound (ctx.orb ((max ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ)) <
          Real.exp (if ch.b (Fin.last ch.K) ≤ ctx.p then (1 - 14 * ctx.ε) * ctx.Δ ctx.p
                    else (ctx.κ / 3) * ctx.M_cut) →
        (∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i)) →
        orb' (ctx.p : ℤ) ∉ B_torus →
        ((F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
         (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (t₀ • ctx.X₀ ctx.p).2 ∧
         ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
           (t₀ • ctx.X₀ ctx.p).1) →
        let z_end : ℕ := ch.b (Fin.last ch.K)
        (F.sec k_s).sheet (orb' (z_end : ℤ)) = (F.sec k_s).sheet (ctx.orb (z_end : ℤ)) ∧
        (F.sec k_s).energy (orb' (z_end : ℤ)) - (F.sec k_s).energy (ctx.orb (z_end : ℤ)) =
          (Z_arm (z_end : ℤ) (t₀ : ℂ)).2.re ∧
        (∃ m_z : ℤ, F.phaseLift k_s (orb' (z_end : ℤ)) + (m_z : ℝ) - F.phaseLift k_s (ctx.orb (z_end : ℤ)) =
          (Z_arm (z_end : ℤ) (t₀ : ℂ)).1.re) ∧
        deriv (Z_arm (z_end : ℤ)) (t₀ : ℂ) =
          cMatApp (cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' (ctx.p : ℤ) (z_end : ℤ)))
            (ctx.X₀_c ctx.p)) := by
  intro R_dom
  have h0_nn : 0 ≤ ctx.Δ ctx.p := (by linarith [ctx.M_cut_ge_two] : (0 : ℝ) ≤ ctx.M_cut).trans hΔp_cut
  obtain ⟨ch, hdec, hinc, hseg, hstop⟩ := hblk.toLargeBlockChain ctx
  obtain ⟨P⟩ := ArmBlockCtx.arm_large_block_propagation ch h0_nn
  obtain ⟨Pc, hPc_bdry, _, hPc_tr⟩ := arm_canonical_prop_and_transferMat h0_nn P
  let Z_arm : ℤ → ℂ → ℂ × ℂ := fun i t => glueArmZ P t i
  have hC4_ge2 : 2 ≤ ctx.C_4 := ctx.C_4_ge_two
  have hC5_ge4 : 4 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith
  have hε_pos : 0 < ctx.ε := ctx.ε_pos
  have hε_lt : 25 * ctx.ε < 1 := by
    have : 25 * ctx.ε = ctx.κ := by dsimp only [ArmBlockCtx.ε, armPropEps]; ring
    linarith [ctx.hκ_lt1]
  have hdecay_all : ∀ i : ℕ, inSeg ctx.p (ch.b (Fin.last ch.K)) i → ∀ t ∈ ball (0 : ℂ) R_dom,
      cNorm (Z_arm (i : ℤ) t) ≤ ‖t‖ * Real.exp (-(ctx.κ / 2) * max ctx.M_cut (ctx.Δ i / 2)) := by
    intro i hi t ht
    by_cases hK0 : ch.K = 0
    · have h0 : Fin.last ch.K = 0 := Fin.ext (by simp [hK0])
      have hzeq : ch.b (Fin.last ch.K) = ctx.p := by rw [h0, ch.b_zero]
      have hip : i = ctx.p := by dsimp only [inSeg] at hi; rw [hzeq, min_self, max_self] at hi; omega
      subst hip
      have hZp : Z_arm (ctx.p : ℤ) t = t • ctx.X₀_c ctx.p := by
        dsimp only [Z_arm]; conv_lhs => rw [← ch.b_zero]
        rw [(glueArmZ_spec P ht).2.1 0, P.Z_zero_eq]
      have hraw : cNorm (Z_arm (ctx.p : ℤ) t) ≤ ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 * ‖t‖ * Real.exp (-ctx.Δ ctx.p) := by
        have h1 := P.Z_bdry_le 0 t (by simpa only [Fin.val_zero, ↓reduceDIte] using ht)
        rwa [P.Z_zero_eq, ch.b_zero, ← hZp] at h1
      have hp4 : 12 * ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 ≤ Real.exp ((ctx.κ / 2) * ctx.Δ ctx.p) :=
        poly_le_exp_of_ge (by positivity) (by linarith) (half_pos ctx.hκ_pos) (ctx.M_cut_ge_p4.trans hΔp_cut)
      have hrate : ctx.κ / 2 * max ctx.M_cut (ctx.Δ ctx.p / 2) ≤ (1 - ctx.κ / 2) * ctx.Δ ctx.p := by
        have hmax_le : max ctx.M_cut (ctx.Δ ctx.p / 2) ≤ ctx.Δ ctx.p := max_le hΔp_cut (by linarith)
        have h1 : ctx.κ / 2 * max ctx.M_cut (ctx.Δ ctx.p / 2) ≤ (ctx.κ / 2) * ctx.Δ ctx.p :=
          mul_le_mul_of_nonneg_left hmax_le (by linarith [ctx.hκ_pos])
        have h2 : ctx.κ / 2 ≤ 1 - ctx.κ / 2 := by linarith [ctx.hκ_lt1]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 h0_nn)
      calc cNorm (Z_arm (ctx.p : ℤ) t)
          ≤ (12 * ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5) * ‖t‖ * Real.exp (-ctx.Δ ctx.p) := by
            have : 0 ≤ ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 * ‖t‖ * Real.exp (-ctx.Δ ctx.p) := by positivity
            linarith
        _ ≤ Real.exp ((ctx.κ / 2) * ctx.Δ ctx.p) * ‖t‖ * Real.exp (-ctx.Δ ctx.p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp4 (norm_nonneg _)) (Real.exp_pos _).le
        _ = ‖t‖ * Real.exp (-(1 - ctx.κ / 2) * ctx.Δ ctx.p) := by
            rw [mul_comm (Real.exp ((ctx.κ / 2) * ctx.Δ ctx.p)), mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ ‖t‖ * Real.exp (-(ctx.κ / 2) * max ctx.M_cut (ctx.Δ ctx.p / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
    · have hex_k : ∃ k : Fin ch.K, inSeg (ch.b k.castSucc) (ch.b k.succ) i := by
        have hcov : ∀ m : ℕ, ∀ hm : m ≤ ch.K, inSeg ctx.p (ch.b ⟨m, Nat.lt_succ_of_le hm⟩) i →
            m = 0 ∨ ∃ k : Fin ch.K, inSeg (ch.b k.castSucc) (ch.b k.succ) i := fun m => by
          induction m with
          | zero => intro _ _; exact Or.inl rfl
          | succ r ih =>
            intro hr hir
            let kr : Fin ch.K := ⟨r, hr⟩
            by_cases h1 : inSeg (ch.b kr.castSucc) (ch.b kr.succ) i
            · exact Or.inr ⟨kr, h1⟩
            · have hir' : inSeg ctx.p (ch.b ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩) i := by
                rcases ch.monotone_arm with hinc' | hdec'
                · have hmono : ∀ a b : Fin (ch.K + 1), a ≤ b → ch.b a ≤ ch.b b := fun a b hab => by
                    have : ∀ d : ℕ, ∀ (x : Fin (ch.K + 1)) (hxd : x.val + d ≤ ch.K),
                        ch.b x ≤ ch.b ⟨x.val + d, Nat.lt_succ_of_le hxd⟩ := fun d => by
                      induction d with
                      | zero => intro x _; exact le_rfl
                      | succ s ihs => intro x hxs; exact (ihs x (by omega)).trans (hinc' ⟨x.val + s, by omega⟩)
                    have h := this (b.val - a.val) a (by omega)
                    have hbe : (⟨a.val + (b.val - a.val), Nat.lt_succ_of_le (by omega)⟩ : Fin (ch.K + 1)) = b :=
                      Fin.ext (by dsimp only; omega)
                    rwa [hbe] at h
                  have hpa : ctx.p ≤ ch.b kr.castSucc := ch.b_zero ▸ hmono 0 kr.castSucc (Fin.zero_le _)
                  have hab : ch.b kr.castSucc ≤ ch.b kr.succ := hinc' kr
                  change inSeg ctx.p (ch.b kr.castSucc) i
                  dsimp only [inSeg] at hir h1 ⊢; change min ctx.p (ch.b kr.succ) ≤ i ∧ i ≤ max ctx.p (ch.b kr.succ) at hir; omega
                · have hmono : ∀ a b : Fin (ch.K + 1), a ≤ b → ch.b b ≤ ch.b a := fun a b hab => by
                    have : ∀ d : ℕ, ∀ (x : Fin (ch.K + 1)) (hxd : x.val + d ≤ ch.K),
                        ch.b ⟨x.val + d, Nat.lt_succ_of_le hxd⟩ ≤ ch.b x := fun d => by
                      induction d with
                      | zero => intro x _; exact le_rfl
                      | succ s ihs => intro x hxs; exact (hdec' ⟨x.val + s, by omega⟩).trans (ihs x (by omega))
                    have h := this (b.val - a.val) a (by omega)
                    have hbe : (⟨a.val + (b.val - a.val), Nat.lt_succ_of_le (by omega)⟩ : Fin (ch.K + 1)) = b :=
                      Fin.ext (by dsimp only; omega)
                    rwa [hbe] at h
                  have hpa : ch.b kr.castSucc ≤ ctx.p := ch.b_zero ▸ hmono 0 kr.castSucc (Fin.zero_le _)
                  have hab : ch.b kr.succ ≤ ch.b kr.castSucc := hdec' kr
                  change inSeg ctx.p (ch.b kr.castSucc) i
                  dsimp only [inSeg] at hir h1 ⊢; change min ctx.p (ch.b kr.succ) ≤ i ∧ i ≤ max ctx.p (ch.b kr.succ) at hir; omega
              rcases ih (Nat.le_of_succ_le hr) hir' with rfl | hk
              · have hip : i = ctx.p := by
                  dsimp only [inSeg] at hir'
                  rw [show (⟨0, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ : Fin (ch.K + 1)) = 0 from rfl,
                    ch.b_zero, min_self, max_self] at hir'; omega
                exact Or.inr ⟨⟨0, Nat.pos_of_ne_zero hK0⟩, by
                  rw [hip, show (⟨0, Nat.pos_of_ne_zero hK0⟩ : Fin ch.K).castSucc = 0 from rfl, ch.b_zero]
                  exact ⟨min_le_left _ _, le_max_left _ _⟩⟩
              · exact Or.inr hk
        rcases hcov ch.K le_rfl hi with h0 | hk
        · exact absurd h0 hK0
        · exact hk
      obtain ⟨k, hk⟩ := hex_k
      have hmk_cut : ctx.M_cut ≤ ctx.Δ (ch.b k.castSucc) := ch.depth_ge_cut k
      have hsand := block_depth_sandwich ch k hk
      have hmk_ge : max ctx.M_cut (ctx.Δ i / 2) ≤ ctx.Δ (ch.b k.castSucc) :=
        max_le hmk_cut (by nlinarith [hsand.2, ctx.hκ_pos, ctx.M_cut_ge_two])
      have htk : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) :=
        ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmk_cut hε_pos.le)) ht
      have hZ_eq : Z_arm (i : ℤ) t = P.Z_blk k (i : ℤ) t := (glueArmZ_spec P ht).1 k i hk
      have hraw := P.Z_blk_le k i hk t htk
      have hp4 : 12 * ctx.C_5 * (2 + ctx.Δ (ch.b k.castSucc)) ^ ctx.C_5 ≤
          Real.exp ((ctx.κ / 2) * ctx.Δ (ch.b k.castSucc)) :=
        poly_le_exp_of_ge (by positivity) (by linarith) (half_pos ctx.hκ_pos) (ctx.M_cut_ge_p4.trans hmk_cut)
      rw [hZ_eq]
      calc cNorm (P.Z_blk k (i : ℤ) t)
          ≤ (12 * ctx.C_5 * (2 + ctx.Δ (ch.b k.castSucc)) ^ ctx.C_5) * ‖t‖ * Real.exp (-ctx.κ * ctx.Δ (ch.b k.castSucc)) := by
            have hrp : 0 ≤ (2 + ctx.Δ (ch.b k.castSucc)) ^ ctx.C_5 := Real.rpow_nonneg (by linarith [ctx.M_cut_ge_two]) _
            have : 0 ≤ ctx.C_5 * (2 + ctx.Δ (ch.b k.castSucc)) ^ ctx.C_5 * ‖t‖ * Real.exp (-ctx.κ * ctx.Δ (ch.b k.castSucc)) :=
              mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hrp) (norm_nonneg _)) (Real.exp_pos _).le
            linarith
        _ ≤ Real.exp ((ctx.κ / 2) * ctx.Δ (ch.b k.castSucc)) * ‖t‖ * Real.exp (-ctx.κ * ctx.Δ (ch.b k.castSucc)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp4 (norm_nonneg _)) (Real.exp_pos _).le
        _ = ‖t‖ * Real.exp (-(ctx.κ / 2) * ctx.Δ (ch.b k.castSucc)) := by
            rw [mul_comm (Real.exp ((ctx.κ / 2) * _)), mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ ‖t‖ * Real.exp (-(ctx.κ / 2) * max ctx.M_cut (ctx.Δ i / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ctx.hκ_pos])) (norm_nonneg _)
  refine ⟨ch, Z_arm, hdec, hinc, hseg, hstop,
    fun i => ⟨glueArmZ_zero_all P i, glueArmZ_diff_c P i⟩,
    fun t₀ ht₀ i => glueArmZ_real_all P ht₀ i,
    fun i hi1 hi2 t ht => ((glueArmZ_spec P ht).2.2 i hi1 hi2).2,
    hdecay_all, ?_, ?_⟩
  · intro k t₀ ht₀
    have ht₀_b : (t₀ : ℂ) ∈ ball (0 : ℂ) R_dom := by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀
    have ht_k : (t₀ : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) :=
      ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k) hε_pos.le)) ht₀_b
    have hZ_eq : Z_arm (ch.b k.succ : ℤ) (t₀ : ℂ) = P.Z_bdry k.succ (t₀ : ℂ) := (glueArmZ_spec P ht₀_b).2.1 k.succ
    rw [hZ_eq]
    set Z_s := P.Z_bdry k.succ (t₀ : ℂ)
    have hZs_re := P.Z_bdry_real k.succ t₀ ht₀
    have herr := P.Z_bdry_err_le k (t₀ : ℂ) ht_k
    rw [Complex.norm_real, Real.norm_eq_abs] at herr
    have hdiff_cNorm : norm2 ((Z_s.1.re, Z_s.2.re) - t₀ • ctx.X₀ (ch.b k.succ)) =
        cNorm (Z_s - (t₀ : ℂ) • ctx.X₀_c (ch.b k.succ)) := by
      unfold norm2 normSq2 cNorm cNormSq ArmBlockCtx.X₀_c
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      have h1 : Z_s.1.im = 0 := hZs_re.1; have h2 : Z_s.2.im = 0 := hZs_re.2
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, h1, h2, mul_zero, sub_zero, add_zero, zero_mul]
      ring_nf
    have hdet_sub : det2 (ctx.E (ch.b k.succ)) (Z_s.1.re, Z_s.2.re) - t₀ =
        det2 (ctx.E (ch.b k.succ)) ((Z_s.1.re, Z_s.2.re) - t₀ • ctx.X₀ (ch.b k.succ)) := by
      have h1 : det2 (ctx.E (ch.b k.succ)) (t₀ • ctx.X₀ (ch.b k.succ)) = t₀ := by
        have : det2 (ctx.E (ch.b k.succ)) (t₀ • ctx.X₀ (ch.b k.succ)) =
            t₀ * det2 (ctx.E (ch.b k.succ)) (ctx.X₀ (ch.b k.succ)) := by simp [det2]; ring
        rw [this, ctx.det2_E_X₀ _, mul_one]
      conv_lhs => rw [← h1]
      simp [det2]; ring
    have hE_norm : norm2 (ctx.E (ch.b k.succ)) = Real.exp (ctx.Δ (ch.b k.succ)) := by
      rw [ArmBlockCtx.E, norm2_smul_c, abs_of_pos (Real.exp_pos _), (ctx.hcons.2 _).2.2.2.2.1, mul_one]
    calc |det2 (ctx.E (ch.b k.succ)) (Z_s.1.re, Z_s.2.re) - t₀|
        = |det2 (ctx.E (ch.b k.succ)) ((Z_s.1.re, Z_s.2.re) - t₀ • ctx.X₀ (ch.b k.succ))| := by rw [hdet_sub]
      _ ≤ Real.exp (ctx.Δ (ch.b k.succ)) * cNorm (Z_s - (t₀ : ℂ) • ctx.X₀_c (ch.b k.succ)) := by
          rw [← hE_norm, ← hdiff_cNorm]; exact abs_det2_le_c _ _
      _ ≤ Real.exp (ctx.Δ (ch.b k.succ)) * (|t₀| * Real.exp (-ctx.Δ (ch.b k.succ) - 6 * ctx.ε * ctx.Δ (ch.b k.castSucc))) :=
          mul_le_mul_of_nonneg_left herr (Real.exp_pos _).le
      _ = |t₀| * Real.exp (-6 * ctx.ε * ctx.Δ (ch.b k.castSucc)) := by
          rw [mul_comm (Real.exp (ctx.Δ _)), mul_assoc, ← Real.exp_add]; congr 2; ring
  · intro orb' t₀ ht₀ hstep_max horb' hnotB hanc
    let z_end : ℕ := ch.b (Fin.last ch.K)
    have ht₀_b : (t₀ : ℂ) ∈ ball (0 : ℂ) R_dom := by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀
    have hsp := glueArmZ_spec P ht₀_b
    have hZt_re : ∀ i : ℤ, ((min ctx.p z_end : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p z_end : ℕ) : ℤ) →
        (Z_arm i (t₀ : ℂ)).1.im = 0 ∧ (Z_arm i (t₀ : ℂ)).2.im = 0 := fun i _ _ => glueArmZ_real_all P ht₀ i
    have hZt_small : ∀ i : ℤ, ((min ctx.p z_end : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p z_end : ℕ) : ℤ) →
        (Z_arm i (t₀ : ℂ)).1.re ^ 2 + (Z_arm i (t₀ : ℂ)).2.re ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 := fun i hi1 hi2 => by
      have hre := hZt_re i hi1 hi2
      by_cases hlt : i < ((max ctx.p z_end : ℕ) : ℤ)
      · have hst := (hsp.2.2 i hi1 hlt).1
        rw [Complex.sq_norm, Complex.normSq_apply, hre.1, Complex.sq_norm, Complex.normSq_apply, hre.2] at hst; linarith
      · have hieq : i = ((max ctx.p z_end : ℕ) : ℤ) := by omega
        subst hieq
        have hB_pos : 0 < (F.sec k_s).stepBound (ctx.orb ((max ctx.p z_end : ℕ) : ℤ)) := by
          have := (SD.germ_spec (ctx.hcons.2 ((max ctx.p z_end : ℕ) : ℤ)).1).1; linarith
        have hcNorm_lt : cNorm (Z_arm ((max ctx.p z_end : ℕ) : ℤ) (t₀ : ℂ)) <
            ((F.sec k_s).stepBound (ctx.orb ((max ctx.p z_end : ℕ) : ℤ)))⁻¹ := by
          by_cases hzp : z_end ≤ ctx.p
          · have hmax_p : max ctx.p z_end = ctx.p := max_eq_left hzp
            have hstep_p : (F.sec k_s).stepBound (ctx.orb (ctx.p : ℤ)) < Real.exp ((1 - 14 * ctx.ε) * ctx.Δ ctx.p) := by
              change (F.sec k_s).stepBound (ctx.orb ((max ctx.p z_end : ℕ) : ℤ)) <
                Real.exp (if z_end ≤ ctx.p then (1 - 14 * ctx.ε) * ctx.Δ ctx.p else (ctx.κ / 3) * ctx.M_cut) at hstep_max
              simpa only [hzp, ↓reduceIte, hmax_p] using hstep_max
            rw [hmax_p] at hB_pos ⊢
            have hexp_lt : Real.exp (-(1 - 14 * ctx.ε) * ctx.Δ ctx.p) < ((F.sec k_s).stepBound (ctx.orb (ctx.p : ℤ)))⁻¹ := by
              rw [show -(1 - 14 * ctx.ε) * ctx.Δ ctx.p = -((1 - 14 * ctx.ε) * ctx.Δ ctx.p) by ring, Real.exp_neg]
              exact inv_strictAnti₀ hB_pos hstep_p
            have hZp : Z_arm (ctx.p : ℤ) (t₀ : ℂ) = (t₀ : ℂ) • ctx.X₀_c ctx.p := by
              dsimp only [Z_arm]; conv_lhs => rw [← ch.b_zero]; rw [hsp.2.1 0, P.Z_zero_eq]
            have hraw : cNorm (Z_arm (ctx.p : ℤ) (t₀ : ℂ)) ≤ ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 * |t₀| * Real.exp (-ctx.Δ ctx.p) := by
              have h1 := P.Z_bdry_le 0 (t₀ : ℂ) (by simpa only [Fin.val_zero, ↓reduceDIte] using ht₀_b)
              rw [P.Z_zero_eq, ch.b_zero, Complex.norm_real, Real.norm_eq_abs] at h1; rwa [hZp]
            have hp1 : 2 * ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 ≤ Real.exp (13 * ctx.ε * ctx.Δ ctx.p) :=
              poly_le_exp_of_ge (by positivity) (by linarith) (by positivity) (ctx.M_cut_ge_p1.trans hΔp_cut)
            have ht₀_p : |t₀| < Real.exp (ctx.ε * ctx.Δ ctx.p) :=
              ht₀.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΔp_cut hε_pos.le))
            calc cNorm (Z_arm (ctx.p : ℤ) (t₀ : ℂ))
                ≤ (1 / 2 : ℝ) * (2 * ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5) * |t₀| * Real.exp (-ctx.Δ ctx.p) := by linarith
              _ ≤ (1 / 2 : ℝ) * Real.exp (13 * ctx.ε * ctx.Δ ctx.p) * |t₀| * Real.exp (-ctx.Δ ctx.p) := by
                  have := mul_le_mul_of_nonneg_left hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (abs_nonneg _)) (Real.exp_pos _).le
              _ ≤ Real.exp (13 * ctx.ε * ctx.Δ ctx.p) * Real.exp (ctx.ε * ctx.Δ ctx.p) * Real.exp (-ctx.Δ ctx.p) := by
                  have h1 : (1 / 2 : ℝ) * |t₀| ≤ Real.exp (ctx.ε * ctx.Δ ctx.p) := by linarith [Real.exp_pos (ctx.ε * ctx.Δ ctx.p)]
                  have h2 : (1 / 2 : ℝ) * Real.exp (13 * ctx.ε * ctx.Δ ctx.p) * |t₀| =
                      Real.exp (13 * ctx.ε * ctx.Δ ctx.p) * ((1 / 2 : ℝ) * |t₀|) := by ring
                  rw [h2]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
              _ = Real.exp (-(1 - 14 * ctx.ε) * ctx.Δ ctx.p) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              _ < _ := hexp_lt
          · have hmax_z : max ctx.p z_end = z_end := max_eq_right (by omega)
            have hstep_z : (F.sec k_s).stepBound (ctx.orb (z_end : ℤ)) < Real.exp ((ctx.κ / 3) * ctx.M_cut) := by
              change (F.sec k_s).stepBound (ctx.orb ((max ctx.p z_end : ℕ) : ℤ)) <
                Real.exp (if z_end ≤ ctx.p then (1 - 14 * ctx.ε) * ctx.Δ ctx.p else (ctx.κ / 3) * ctx.M_cut) at hstep_max
              simpa only [hzp, ↓reduceIte, hmax_z] using hstep_max
            rw [hmax_z] at hB_pos ⊢
            have hexp_lt : Real.exp (-(ctx.κ / 3) * ctx.M_cut) < ((F.sec k_s).stepBound (ctx.orb (z_end : ℤ)))⁻¹ := by
              rw [show -(ctx.κ / 3) * ctx.M_cut = -((ctx.κ / 3) * ctx.M_cut) by ring, Real.exp_neg]
              exact inv_strictAnti₀ hB_pos hstep_z
            have hd := hdecay_all z_end ⟨min_le_right _ _, le_max_right _ _⟩ (t₀ : ℂ) ht₀_b
            rw [Complex.norm_real, Real.norm_eq_abs] at hd
            have hM_pos : 0 < ctx.M_cut := by linarith [ctx.M_cut_ge_two]
            have hrate : ctx.κ / 2 - ctx.ε ≥ ctx.κ / 3 := by
              have : 25 * ctx.ε = ctx.κ := by dsimp only [ArmBlockCtx.ε, armPropEps]; ring
              linarith [ctx.hκ_pos]
            calc cNorm (Z_arm (z_end : ℤ) (t₀ : ℂ))
                ≤ |t₀| * Real.exp (-(ctx.κ / 2) * max ctx.M_cut (ctx.Δ z_end / 2)) := hd
              _ ≤ Real.exp (ctx.ε * ctx.M_cut) * Real.exp (-(ctx.κ / 2) * ctx.M_cut) :=
                  mul_le_mul ht₀.le (Real.exp_le_exp.mpr (by nlinarith [le_max_left ctx.M_cut (ctx.Δ z_end / 2), ctx.hκ_pos]))
                    (Real.exp_pos _).le (Real.exp_pos _).le
              _ = Real.exp (-(ctx.κ / 2 - ctx.ε) * ctx.M_cut) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (-(ctx.κ / 3) * ctx.M_cut) := Real.exp_le_exp.mpr (by nlinarith)
              _ < _ := hexp_lt
        have hsq := pow_lt_pow_left₀ hcNorm_lt (cNorm_nonneg _) two_ne_zero
        rw [cNorm_sq] at hsq; unfold cNormSq at hsq
        rw [Complex.sq_norm, Complex.normSq_apply, hre.1, Complex.sq_norm, Complex.normSq_apply, hre.2] at hsq
        linarith
    have hZt_anc : (F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
        (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (Z_arm (ctx.p : ℤ) (t₀ : ℂ)).2.re ∧
        ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
          (Z_arm (ctx.p : ℤ) (t₀ : ℂ)).1.re := by
      have hp_eq : Z_arm (ctx.p : ℤ) (t₀ : ℂ) = (t₀ : ℂ) • ctx.X₀_c ctx.p := by
        dsimp only [Z_arm]; conv_lhs => rw [← ch.b_zero]; rw [hsp.2.1 0, P.Z_zero_eq]
      rw [hp_eq]; simpa [ArmBlockCtx.X₀_c, Complex.ofReal_mul] using hanc
    have horb_gc : ∀ i : ℤ, ctx.orb i ∈ F.goodCarrier k_s ∧ ctx.orb (i + 1) = (F.sec k_s).returnMap (ctx.orb i) :=
      fun i => ⟨(ctx.hcons.2 i).1, (ctx.hcons.2 i).2.2.1⟩
    have hbr := real_branch_consistency_seg SD hB0 hB_step hB_avoid
      (by exact_mod_cast min_le_left ctx.p z_end) (by exact_mod_cast le_max_left ctx.p z_end)
      horb_gc horb' hnotB hZt_re hZt_small (fun i hi1 hi2 => (hsp.2.2 i hi1 hi2).2) hZt_anc
    have hmatch_all : ∀ i : ℤ, ((min ctx.p z_end : ℕ) : ℤ) ≤ i → i ≤ ((max ctx.p z_end : ℕ) : ℤ) →
        (Z_arm i (t₀ : ℂ)).1.im = 0 ∧ (Z_arm i (t₀ : ℂ)).2.im = 0 ∧
        (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (ctx.orb i) ∧
        (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (ctx.orb i) = (Z_arm i (t₀ : ℂ)).2.re ∧
        (∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (ctx.orb i) = (Z_arm i (t₀ : ℂ)).1.re) ∧
        |(Z_arm i (t₀ : ℂ)).2.re| < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ := fun i hi1 hi2 => by
      have hre := hZt_re i hi1 hi2; have hsm := hZt_small i hi1 hi2; have hbi := hbr i hi1 hi2
      have hB2i : 2 ≤ (F.sec k_s).stepBound (ctx.orb i) := (SD.germ_spec (horb_gc i).1).1
      have hinv_pos : 0 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ := inv_pos.mpr (by linarith)
      have habs : |(Z_arm i (t₀ : ℂ)).2.re| < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ := by
        have hsq : |(Z_arm i (t₀ : ℂ)).2.re| ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 := by
          rw [sq_abs]; linarith [sq_nonneg (Z_arm i (t₀ : ℂ)).1.re]
        by_contra hge; push Not at hge
        exact (not_le_of_gt hsq) (pow_le_pow_left₀ hinv_pos.le hge 2)
      exact ⟨hre.1, hre.2, hbi.1, hbi.2.1, hbi.2.2, habs⟩
    have hbr_z := hbr (z_end : ℤ) (by exact_mod_cast min_le_right ctx.p z_end) (by exact_mod_cast le_max_right ctx.p z_end)
    have hZ_eq_nhds : Z_arm (z_end : ℤ) =ᶠ[𝓝 (t₀ : ℂ)] P.Z_bdry (Fin.last ch.K) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ht₀_b) fun t ht => (glueArmZ_spec P ht).2.1 (Fin.last ch.K)
    have hder_z : deriv (Z_arm (z_end : ℤ)) (t₀ : ℂ) =
        cMatApp (armComposeMat (fun k => Pc.M_blk k (t₀ : ℂ))) (ctx.X₀_c ctx.p) := by
      rw [hZ_eq_nhds.deriv_eq, ← hPc_bdry]; exact deriv_Z_bdry_last_eq_c Pc ht₀_b
    have harm_tr := hPc_tr ht₀ horb' hmatch_all
    refine ⟨hbr_z.1, hbr_z.2.1, hbr_z.2.2, ?_⟩
    rw [hder_z, harm_tr]

end

end SmallParameterStandardMap.TwoPeak.R18
