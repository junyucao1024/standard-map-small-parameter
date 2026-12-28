module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b2b2c_ArmDispConv

@[expose] public section

/-!
# `R18` Step 7b1b4b3a: Interior Holomorphic Velocity Decay Along a Greedy Chain (`R07` L130)

Exports `arm_interior_vel_decay`: along a single greedy `LargeBlockChain` stopping at `ctx.M_cut`,
for every `i ∈ inSeg ctx.p z_end` and real `|t₀| ≤ 2 * exp (ctx.ε * ctx.M_cut / 2)`,
`norm2 (matApp (transferMat returnDeriv orb' p i) (ctx.X₀ p)) ≤ 6 * exp (-(ctx.κ / 2) * max ctx.M_cut (ctx.Δ i / 2))`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma cNorm_ofReal_pair (v : ℝ × ℝ) : cNorm ((v.1 : ℂ), (v.2 : ℂ)) = norm2 v := by
  unfold cNorm cNormSq norm2 normSq2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]; ring_nf

private lemma cMatApp_cMatOfReal_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    cMatApp (cMatOfReal M) ((v.1 : ℂ), (v.2 : ℂ)) = (((matApp M v).1 : ℂ), ((matApp M v).2 : ℂ)) := by
  ext <;> simp [cMatApp, cMatOfReal, matApp]

private lemma cMatOfReal_mul_er (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    cMatOfReal (A * B) = cMatOfReal A * cMatOfReal B := by
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [cMatOfReal, Matrix.mul_apply, Fin.sum_univ_two]

private lemma transferMat_self_er {α : Type*} (M : α → Matrix (Fin 2) (Fin 2) ℝ) (orb : ℤ → α) (a : ℤ) :
    transferMat M orb a a = 1 := by
  simp [transferMat, forwardTransfer]

private lemma transferMat_step_right_er {α : Type*} {M : α → Matrix (Fin 2) (Fin 2) ℝ} {orb : ℤ → α}
    (hdet : ∀ k : ℤ, (M (orb k)).det = 1) (a b : ℤ) :
    M (orb b) * transferMat M orb a b = transferMat M orb a (b + 1) := by
  have h1 : transferMat M orb b (b + 1) = M (orb b) := by
    unfold transferMat
    simp only [show b ≤ b + 1 by omega, ↓reduceIte, show (b + 1 - b).toNat = 1 by omega,
      forwardTransfer, Nat.cast_zero, add_zero, Matrix.mul_one]
  rw [← h1]; exact transferMat_mul_of_det_one hdet a b (b + 1)

private lemma glueArmZ_deriv_eq_transferMat {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (P : ArmBlockCtx.LargeBlockPropData ch)
    {orb' : ℤ → Torus} {t₀ : ℝ}
    (ht₀_b : (t₀ : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)))
    (horb' : ∀ k : ℤ, orb' k ∈ F.goodCarrier k_s ∧ orb' (k + 1) = (F.sec k_s).returnMap (orb' k))
    (hdiff_g : ∀ k : ℤ, DifferentiableOn ℂ (fun t => glueArmZ P t k) (ball 0 (Real.exp (ctx.ε * ctx.M_cut))))
    (hZg_re : ∀ k : ℤ, ((min ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) ≤ k → k ≤ ((max ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) →
      (glueArmZ P (t₀ : ℂ) k).1.im = 0 ∧ (glueArmZ P (t₀ : ℂ) k).2.im = 0)
    (hZg_small : ∀ k : ℤ, ((min ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) ≤ k → k ≤ ((max ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) →
      (glueArmZ P (t₀ : ℂ) k).1.re ^ 2 + (glueArmZ P (t₀ : ℂ) k).2.re ^ 2 < ((F.sec k_s).stepBound (ctx.orb k))⁻¹ ^ 2)
    (hbr : ∀ k : ℤ, ((min ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) ≤ k → k ≤ ((max ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) →
      (F.sec k_s).sheet (orb' k) = (F.sec k_s).sheet (ctx.orb k) ∧
      (F.sec k_s).energy (orb' k) - (F.sec k_s).energy (ctx.orb k) = (glueArmZ P (t₀ : ℂ) k).2.re ∧
      ∃ m_k : ℤ, F.phaseLift k_s (orb' k) + (m_k : ℝ) - F.phaseLift k_s (ctx.orb k) = (glueArmZ P (t₀ : ℂ) k).1.re)
    {i : ℕ} (hi : inSeg ctx.p (ch.b (Fin.last ch.K)) i) :
    deriv (fun t => glueArmZ P t (i : ℤ)) (t₀ : ℂ) =
      cMatApp (cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' (ctx.p : ℤ) (i : ℤ))) (ctx.X₀_c ctx.p) := by
  let z_end : ℕ := ch.b (Fin.last ch.K)
  let Z_g : ℤ → ℂ → ℂ × ℂ := fun k t => glueArmZ P t k
  have horb_gc : ∀ k : ℤ, ctx.orb k ∈ F.goodCarrier k_s ∧ ctx.orb (k + 1) = (F.sec k_s).returnMap (ctx.orb k) :=
    fun k => ⟨(ctx.hcons.2 k).1, (ctx.hcons.2 k).2.2.1⟩
  have hderiv_step : ∀ k : ℤ, ((min ctx.p z_end : ℕ) : ℤ) ≤ k → k < ((max ctx.p z_end : ℕ) : ℤ) →
      deriv (Z_g (k + 1)) (t₀ : ℂ) =
        cMatApp (cMatOfReal ((F.sec k_s).returnDeriv (orb' k))) (deriv (Z_g k) (t₀ : ℂ)) := fun k hk1 hk2 => by
    have hre_k := hZg_re k hk1 (le_of_lt hk2); have hsm_k := hZg_small k hk1 (le_of_lt hk2)
    have hsm_k1 := hZg_small (k + 1) (by omega) (by omega)
    have hbr_k := hbr k hk1 (le_of_lt hk2); have hbr_k1 := hbr (k + 1) (by omega) (by omega)
    have hBz : 2 ≤ (F.sec k_s).stepBound (ctx.orb k) := (SD.germ_spec (horb_gc k).1).1
    have hBz1 : 2 ≤ (F.sec k_s).stepBound (ctx.orb (k + 1)) := (SD.germ_spec (horb_gc (k + 1)).1).1
    have hball_k : (((Z_g k (t₀ : ℂ)).1.re : ℂ), ((Z_g k (t₀ : ℂ)).2.re : ℂ)) ∈
        cBall ((F.sec k_s).stepBound (ctx.orb k))⁻¹ := by
      rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
      have h1 : cNorm (((Z_g k (t₀ : ℂ)).1.re : ℂ), ((Z_g k (t₀ : ℂ)).2.re : ℂ)) ^ 2 <
          (((F.sec k_s).stepBound (ctx.orb k))⁻¹) ^ 2 := by
        rw [cNorm_sq]; unfold cNormSq
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        simpa only [sq, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero] using hsm_k
      nlinarith [cNorm_nonneg (((Z_g k (t₀ : ℂ)).1.re : ℂ), ((Z_g k (t₀ : ℂ)).2.re : ℂ)),
        inv_pos.mpr (by linarith : 0 < (F.sec k_s).stepBound (ctx.orb k))]
    have hζ1_sm : |(F.sec k_s).energy ((F.sec k_s).returnMap (orb' k)) -
        (F.sec k_s).energy ((F.sec k_s).returnMap (ctx.orb k))| <
        ((F.sec k_s).stepBound ((F.sec k_s).returnMap (ctx.orb k)))⁻¹ := by
      rw [← (horb' k).2, ← (horb_gc k).2, hbr_k1.2.1]
      have hsq : |(Z_g (k + 1) (t₀ : ℂ)).2.re| ^ 2 < (((F.sec k_s).stepBound (ctx.orb (k + 1)))⁻¹) ^ 2 := by
        rw [sq_abs]; linarith [sq_nonneg (Z_g (k + 1) (t₀ : ℂ)).1.re]
      nlinarith [abs_nonneg (Z_g (k + 1) (t₀ : ℂ)).2.re, inv_pos.mpr (by linarith : 0 < (F.sec k_s).stepBound (ctx.orb (k + 1)))]
    obtain ⟨m_k, hm_k⟩ := hbr_k.2.2
    have hfd_g := holo_step_deriv_eq_returnDeriv SD (horb_gc k).1 (horb' k).1 hbr_k.1 hm_k hbr_k.2.1
      hball_k hζ1_sm (SD.germ_spec (horb_gc k).1).2.1 (SD.germ_spec (horb_gc k).1).2.2.2.1
    have hZk_eq : Z_g k (t₀ : ℂ) = (((Z_g k (t₀ : ℂ)).1.re : ℂ), ((Z_g k (t₀ : ℂ)).2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl hre_k.1) (Complex.ext rfl hre_k.2)
    have hcomp_nhds : Z_g (k + 1) =ᶠ[𝓝 (t₀ : ℂ)] SD.germFwd (ctx.orb k) ∘ Z_g k := by
      filter_upwards [isOpen_ball.mem_nhds ht₀_b] with t ht
      have hsp_t := (glueArmZ_spec P ht).2.2 k hk1 hk2
      have hmem : Z_g k t ∈ cBall ((F.sec k_s).stepBound (ctx.orb k))⁻¹ := by
        rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
        have h1 : cNorm (Z_g k t) ^ 2 < (((F.sec k_s).stepBound (ctx.orb k))⁻¹) ^ 2 := by rw [cNorm_sq]; exact hsp_t.1
        nlinarith [cNorm_nonneg (Z_g k t), inv_pos.mpr (by linarith : 0 < (F.sec k_s).stepBound (ctx.orb k))]
      dsimp only [Function.comp_apply]; rw [(SD.germ_spec (horb_gc k).1).2.2.2.1 _ hmem]; exact hsp_t.2
    have hfd_fwd : HasFDerivAt (SD.germFwd (ctx.orb k)) (fderiv ℂ (SD.germFwd (ctx.orb k)) (Z_g k (t₀ : ℂ))) (Z_g k (t₀ : ℂ)) :=
      ((SD.germ_spec (horb_gc k).1).2.1.differentiableAt ((isOpen_cBall _).mem_nhds (hZk_eq ▸ hball_k))).hasFDerivAt
    have hd_k : HasDerivAt (Z_g k) (deriv (Z_g k) (t₀ : ℂ)) (t₀ : ℂ) :=
      ((hdiff_g k).differentiableAt (isOpen_ball.mem_nhds ht₀_b)).hasDerivAt
    rw [hcomp_nhds.deriv_eq, (hfd_fwd.comp_hasDerivAt (t₀ : ℂ) hd_k).deriv, hZk_eq]; exact hfd_g _
  have hderiv_p : deriv (Z_g (ctx.p : ℤ)) (t₀ : ℂ) = ctx.X₀_c ctx.p := by
    have heq : Z_g (ctx.p : ℤ) =ᶠ[𝓝 (t₀ : ℂ)] fun s : ℂ => (s * (ctx.X₀_c ctx.p).1, s * (ctx.X₀_c ctx.p).2) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ht₀_b) fun s hs => by
        dsimp only [Z_g]; conv_lhs => rw [← ch.b_zero]; rw [(glueArmZ_spec P hs).2.1 0, P.Z_zero_eq]
        exact Prod.ext (smul_eq_mul _ _) (smul_eq_mul _ _)
    rw [heq.deriv_eq]
    have hd1 : HasDerivAt (fun s : ℂ => s * (ctx.X₀_c ctx.p).1) (ctx.X₀_c ctx.p).1 (t₀ : ℂ) := by
      simpa only [one_mul] using (hasDerivAt_id' (t₀ : ℂ)).mul_const (ctx.X₀_c ctx.p).1
    have hd2 : HasDerivAt (fun s : ℂ => s * (ctx.X₀_c ctx.p).2) (ctx.X₀_c ctx.p).2 (t₀ : ℂ) := by
      simpa only [one_mul] using (hasDerivAt_id' (t₀ : ℂ)).mul_const (ctx.X₀_c ctx.p).2
    exact (hd1.prodMk hd2).deriv
  have hdet' : ∀ k : ℤ, ((F.sec k_s).returnDeriv (orb' k)).det = 1 :=
    fun k => (SD.good_germs (orb' k) (horb' k).1).2.2.2.2.1
  by_cases hip : ctx.p ≤ i
  · have hfwd : ∀ d : ℕ, ctx.p + d ≤ max ctx.p z_end →
        deriv (Z_g ((ctx.p + d : ℕ) : ℤ)) (t₀ : ℂ) =
          cMatApp (cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' (ctx.p : ℤ) ((ctx.p + d : ℕ) : ℤ))) (ctx.X₀_c ctx.p) := by
      intro d; induction d with
      | zero =>
        intro _; rw [Nat.add_zero, transferMat_self_er, hderiv_p]; ext <;> simp [cMatOfReal, cMatApp]
      | succ r ih =>
        intro hr
        rw [show ((ctx.p + (r + 1) : ℕ) : ℤ) = ((ctx.p + r : ℕ) : ℤ) + 1 by push_cast; ring,
          hderiv_step _ (by omega) (by omega), ih (by omega), ← cMatApp_mul, ← cMatOfReal_mul_er,
          transferMat_step_right_er hdet' (ctx.p : ℤ) ((ctx.p + r : ℕ) : ℤ)]
    simpa only [show ctx.p + (i - ctx.p) = i by omega] using hfwd (i - ctx.p) (by dsimp only [inSeg] at hi; omega)
  · have hbwd : ∀ d : ℕ, min ctx.p z_end ≤ ctx.p - d → d ≤ ctx.p →
        deriv (Z_g ((ctx.p - d : ℕ) : ℤ)) (t₀ : ℂ) =
          cMatApp (cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' (ctx.p : ℤ) ((ctx.p - d : ℕ) : ℤ))) (ctx.X₀_c ctx.p) := by
      intro d; induction d with
      | zero =>
        intro _ _; rw [Nat.sub_zero, transferMat_self_er, hderiv_p]; ext <;> simp [cMatOfReal, cMatApp]
      | succ r ih =>
        intro hlo hle
        have h1 := hderiv_step ((ctx.p - (r + 1) : ℕ) : ℤ) (by omega) (by omega)
        have hsucc : ((ctx.p - (r + 1) : ℕ) : ℤ) + 1 = ((ctx.p - r : ℕ) : ℤ) := by omega
        rw [hsucc, ih (by omega) (by omega)] at h1
        have hinv := congrArg (cMatApp (cMatOfReal ((F.sec k_s).returnDeriv (orb' ((ctx.p - (r + 1) : ℕ) : ℤ)))⁻¹)) h1
        have h1M : cMatOfReal (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [cMatOfReal]
        rw [← cMatApp_mul, ← cMatOfReal_mul_er, ← cMatApp_mul, ← cMatOfReal_mul_er,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdet']; norm_num)), h1M, cMatApp_one] at hinv
        rw [← hinv]
        have htr := transferMat_step_right_er hdet' (ctx.p : ℤ) ((ctx.p - (r + 1) : ℕ) : ℤ)
        rw [hsucc] at htr
        have hmul := congrArg (((F.sec k_s).returnDeriv (orb' ((ctx.p - (r + 1) : ℕ) : ℤ)))⁻¹ * ·) htr
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdet']; norm_num)), Matrix.one_mul] at hmul
        rw [← hmul]
    simpa only [show ctx.p - (ctx.p - i) = i by omega] using hbwd (ctx.p - i) (by dsimp only [inSeg] at hi; omega) (by omega)

/-- Interior exponential velocity decay along a single greedy `LargeBlockChain`: for every
`i ∈ inSeg ctx.p z_end` and real `|t₀| ≤ 2 * exp (ctx.ε * ctx.M_cut / 2)`,
`norm2 (matApp (transferMat returnDeriv orb' p i) (ctx.X₀ p)) ≤ 6 * exp (-(ctx.κ / 2) * max ctx.M_cut (ctx.Δ i / 2))`. -/
theorem arm_interior_vel_decay {d_plus d_minus h_mult b : ℝ → ℝ}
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
    ∃ (ch : ArmBlockCtx.LargeBlockChain ctx),
      inSeg ctx.p b_end (ch.b (Fin.last ch.K)) ∧
      (ctx.Δ (ch.b (Fin.last ch.K)) ≤ ctx.M_cut ∨
        ∀ i : ℕ, inSeg (ch.b (Fin.last ch.K)) b_end i → ctx.Δ (ch.b (Fin.last ch.K)) - 1 < ctx.Δ i) ∧
      ∀ {orb' : ℤ → Torus} {t₀ : ℝ},
        |t₀| ≤ 2 * Real.exp (ctx.ε * ctx.M_cut / 2) →
        (F.sec k_s).stepBound (ctx.orb ((max ctx.p (ch.b (Fin.last ch.K)) : ℕ) : ℤ)) <
          Real.exp (if ch.b (Fin.last ch.K) ≤ ctx.p then (1 - 14 * ctx.ε) * ctx.Δ ctx.p
                    else (ctx.κ / 3) * ctx.M_cut) →
        (∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i)) →
        orb' (ctx.p : ℤ) ∉ B_torus →
        ((F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
         (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (t₀ • ctx.X₀ ctx.p).2 ∧
         ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
           (t₀ • ctx.X₀ ctx.p).1) →
        ∀ i : ℕ, inSeg ctx.p (ch.b (Fin.last ch.K)) i →
          norm2 (matApp (transferMat (F.sec k_s).returnDeriv orb' (ctx.p : ℤ) (i : ℤ)) (ctx.X₀ ctx.p)) ≤
            6 * Real.exp (-(ctx.κ / 2) * max ctx.M_cut (ctx.Δ i / 2)) := by
  have h4 : 4 ≤ Real.exp (ctx.ε * ctx.M_cut / 2) := by
    have := (div_le_iff₀ ctx.ε_pos).mp ctx.M_cut_ge_eight_div_eps
    linarith [Real.add_one_le_exp (ctx.ε * ctx.M_cut / 2)]
  have hsq_e : Real.exp (ctx.ε * ctx.M_cut / 2) * Real.exp (ctx.ε * ctx.M_cut / 2) = Real.exp (ctx.ε * ctx.M_cut) := by
    rw [← Real.exp_add]; congr 1; ring
  have h0_nn : 0 ≤ ctx.Δ ctx.p := (by linarith [ctx.M_cut_ge_two] : (0 : ℝ) ≤ ctx.M_cut).trans hΔp_cut
  obtain ⟨ch, _, _, hseg, hstop⟩ := hblk.toLargeBlockChain ctx
  let z_end : ℕ := ch.b (Fin.last ch.K)
  let R_dom : ℝ := Real.exp (ctx.ε * ctx.M_cut)
  refine ⟨ch, hseg, hstop, fun {orb' t₀} ht₀_cb hstep_max horb' hnotB hanc i hi => ?_⟩
  have ht₀_lt : |t₀| < R_dom := by dsimp only [R_dom]; nlinarith
  have ht₀_b : (t₀ : ℂ) ∈ ball (0 : ℂ) R_dom := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀_lt
  obtain ⟨P⟩ := ArmBlockCtx.arm_large_block_propagation ch h0_nn
  let Z_g : ℤ → ℂ → ℂ × ℂ := fun k t => glueArmZ P t k
  have hsp := glueArmZ_spec P ht₀_b
  have hdiff_g : ∀ k : ℤ, DifferentiableOn ℂ (Z_g k) (ball 0 R_dom) := fun k => by
    have hsub : ∀ j : Fin ch.K, ball (0 : ℂ) R_dom ⊆ ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b j.castSucc))) := fun j =>
      ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut j) ctx.ε_pos.le))
    by_cases h1 : ∃ j : Fin ch.K, inSeg (ch.b j.castSucc) (ch.b j.succ) k.toNat ∧ 0 ≤ k
    · let j := h1.choose; have hj := h1.choose_spec
      have heq : Z_g k = P.Z_blk j k := by funext t; unfold Z_g glueArmZ; simp only [h1, ↓reduceDIte]; rfl
      rw [heq, ← Int.toNat_of_nonneg hj.2]; exact (P.Z_blk_diff j k.toNat hj.1).mono (hsub j)
    · by_cases h2 : k = (ctx.p : ℤ)
      · have heq : Z_g k = fun t => t • ctx.X₀_c ctx.p := by
          funext t; unfold Z_g glueArmZ; simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]
        rw [heq]; exact ((differentiableOn_id.mul_const _).prodMk (differentiableOn_id.mul_const _))
      · have heq : Z_g k = fun _ => (0, 0) := by
          funext t; unfold Z_g glueArmZ; simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]
        rw [heq]; exact differentiableOn_const _
  have hZg_re : ∀ k : ℤ, ((min ctx.p z_end : ℕ) : ℤ) ≤ k → k ≤ ((max ctx.p z_end : ℕ) : ℤ) →
      (Z_g k (t₀ : ℂ)).1.im = 0 ∧ (Z_g k (t₀ : ℂ)).2.im = 0 := fun k _ _ => glueArmZ_real_all P ht₀_lt k
  have hdec_g : ∀ u : ℕ, inSeg ctx.p z_end u → ∀ t ∈ ball (0 : ℂ) R_dom,
      cNorm (Z_g (u : ℤ) t) ≤ ‖t‖ * Real.exp (-(ctx.κ / 2) * max ctx.M_cut (ctx.Δ u / 2)) := by
    intro u hu t ht
    by_cases hK0 : ch.K = 0
    · have h0 : Fin.last ch.K = 0 := Fin.ext (by simp [hK0])
      have hzeq : z_end = ctx.p := by dsimp only [z_end]; rw [h0, ch.b_zero]
      have hup : u = ctx.p := by dsimp only [inSeg] at hu; rw [hzeq, min_self, max_self] at hu; omega
      subst hup
      have hZp : Z_g (ctx.p : ℤ) t = t • ctx.X₀_c ctx.p := by
        dsimp only [Z_g]; conv_lhs => rw [← ch.b_zero]; rw [(glueArmZ_spec P ht).2.1 0, P.Z_zero_eq]
      have hraw := P.Z_bdry_le 0 t (by simpa only [Fin.val_zero, ↓reduceDIte] using ht)
      rw [P.Z_zero_eq, ch.b_zero] at hraw; rw [hZp]
      have hp4 : 12 * ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 ≤ Real.exp ((ctx.κ / 2) * ctx.Δ ctx.p) :=
        poly_le_exp_of_ge (by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two])
          (by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two])
          (half_pos ctx.hκ_pos) (ctx.M_cut_ge_p4.trans hΔp_cut)
      have hmax_le : max ctx.M_cut (ctx.Δ ctx.p / 2) ≤ ctx.Δ ctx.p := max_le hΔp_cut (by linarith)
      have hrate : ctx.κ / 2 * max ctx.M_cut (ctx.Δ ctx.p / 2) ≤ (1 - ctx.κ / 2) * ctx.Δ ctx.p := by
        nlinarith [ctx.hκ_pos, ctx.hκ_lt1]
      calc cNorm (t • ctx.X₀_c ctx.p) ≤ (12 * ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5) * ‖t‖ * Real.exp (-ctx.Δ ctx.p) := by
            have hnn : 0 ≤ ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 * ‖t‖ * Real.exp (-ctx.Δ ctx.p) := by
              have : 0 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two]
              have : 0 ≤ (2 + ctx.Δ ctx.p) ^ ctx.C_5 := Real.rpow_nonneg (by linarith) _
              positivity
            linarith
        _ ≤ Real.exp ((ctx.κ / 2) * ctx.Δ ctx.p) * ‖t‖ * Real.exp (-ctx.Δ ctx.p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp4 (norm_nonneg _)) (Real.exp_pos _).le
        _ = ‖t‖ * Real.exp (-(1 - ctx.κ / 2) * ctx.Δ ctx.p) := by rw [mul_comm _ ‖t‖, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ ‖t‖ * Real.exp (-(ctx.κ / 2) * max ctx.M_cut (ctx.Δ ctx.p / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
    · obtain ⟨k, hk⟩ : ∃ k : Fin ch.K, inSeg (ch.b k.castSucc) (ch.b k.succ) u := by
        have hstep_cov : ∀ (m : ℕ) (hm : m ≤ ch.K), ∀ x : ℕ, inSeg (ch.b 0) (ch.b ⟨m, Nat.lt_succ_of_le hm⟩) x →
            (∃ k : Fin ch.K, inSeg (ch.b k.castSucc) (ch.b k.succ) x) ∨ x = ch.b 0 := by
          intro m; induction m with
          | zero =>
            intro _ x hx; right; dsimp only [inSeg] at hx
            have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le ch.K)⟩ : Fin (ch.K + 1)) = 0 := Fin.ext rfl
            rw [h0, min_self, max_self] at hx; omega
          | succ r ih =>
            intro hr x hx
            by_cases hlast : inSeg (ch.b ⟨r, by omega⟩) (ch.b ⟨r + 1, Nat.lt_succ_of_le hr⟩) x
            · exact Or.inl ⟨⟨r, by omega⟩, hlast⟩
            · refine ih (by omega) x ?_
              rcases ch.monotone_arm with hinc' | hdec'
              · have h1 : ch.b 0 ≤ ch.b ⟨r, by omega⟩ := by
                  clear ih hlast hx; induction r with | zero => exact le_rfl | succ s ihs => exact (ihs (by omega)).trans (hinc' ⟨s, by omega⟩)
                have h2 := hinc' ⟨r, by omega⟩; dsimp only [inSeg] at hx hlast ⊢; omega
              · have h1 : ch.b ⟨r, by omega⟩ ≤ ch.b 0 := by
                  clear ih hlast hx; induction r with | zero => exact le_rfl | succ s ihs => exact (hdec' ⟨s, by omega⟩).trans (ihs (by omega))
                have h2 := hdec' ⟨r, by omega⟩; dsimp only [inSeg] at hx hlast ⊢; omega
        rcases hstep_cov ch.K le_rfl u (by rwa [ch.b_zero]) with ⟨k, hk⟩ | hu0
        · exact ⟨k, hk⟩
        · exact ⟨⟨0, Nat.pos_of_ne_zero hK0⟩, by rw [hu0]; exact ⟨min_le_left _ _, le_max_left _ _⟩⟩
      have hmk : ctx.M_cut ≤ ctx.Δ (ch.b k.castSucc) := ch.depth_ge_cut k
      have htk : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) :=
        ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmk ctx.ε_pos.le)) ht
      have hgl : Z_g (u : ℤ) t = P.Z_blk k (u : ℤ) t := by
        have h1 : ∃ j : Fin ch.K, inSeg (ch.b j.castSucc) (ch.b j.succ) (u : ℤ).toNat ∧ (0 : ℤ) ≤ (u : ℤ) :=
          ⟨k, by simpa using hk, Int.natCast_nonneg u⟩
        have hj_eq : P.Z_blk h1.choose (u : ℤ) t = P.Z_blk k (u : ℤ) t := by
          have := (glueArmZ_spec P ht).1 k u hk; unfold glueArmZ at this; simp only [h1, ↓reduceDIte] at this; exact this
        dsimp only [Z_g]; unfold glueArmZ; simp only [h1, ↓reduceDIte]; exact hj_eq
      rw [hgl]
      have hraw := P.Z_blk_le k u hk t htk
      have hp4 : 12 * ctx.C_5 * (2 + ctx.Δ (ch.b k.castSucc)) ^ ctx.C_5 ≤ Real.exp ((ctx.κ / 2) * ctx.Δ (ch.b k.castSucc)) :=
        poly_le_exp_of_ge (by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two])
          (by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two])
          (half_pos ctx.hκ_pos) (ctx.M_cut_ge_p4.trans hmk)
      have hsw := block_depth_sandwich ch k hk
      have hΔk_nn : 0 ≤ ctx.Δ (ch.b k.castSucc) := by linarith [ctx.M_cut_ge_two, hmk]
      have hrate : ctx.κ / 2 * max ctx.M_cut (ctx.Δ u / 2) ≤ (ctx.κ / 2) * ctx.Δ (ch.b k.castSucc) :=
        mul_le_mul_of_nonneg_left (max_le hmk (by nlinarith [hsw.2, ctx.hκ_pos])) (half_pos ctx.hκ_pos).le
      have h2le12 : 2 * ctx.C_5 * (2 + ctx.Δ (ch.b k.castSucc)) ^ ctx.C_5 ≤ Real.exp ((ctx.κ / 2) * ctx.Δ (ch.b k.castSucc)) := by
        have hC5_nn : 0 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two]
        have hrp_nn : 0 ≤ (2 + ctx.Δ (ch.b k.castSucc)) ^ ctx.C_5 := Real.rpow_nonneg (by linarith) _
        linarith [mul_nonneg hC5_nn hrp_nn]
      calc cNorm (P.Z_blk k (u : ℤ) t)
          ≤ Real.exp ((ctx.κ / 2) * ctx.Δ (ch.b k.castSucc)) * ‖t‖ * Real.exp (-ctx.κ * ctx.Δ (ch.b k.castSucc)) :=
            hraw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le12 (norm_nonneg _)) (Real.exp_pos _).le)
        _ = ‖t‖ * Real.exp (-(ctx.κ / 2) * ctx.Δ (ch.b k.castSucc)) := by rw [mul_comm _ ‖t‖, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ ‖t‖ * Real.exp (-(ctx.κ / 2) * max ctx.M_cut (ctx.Δ u / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
  have hZg_small : ∀ k : ℤ, ((min ctx.p z_end : ℕ) : ℤ) ≤ k → k ≤ ((max ctx.p z_end : ℕ) : ℤ) →
      (Z_g k (t₀ : ℂ)).1.re ^ 2 + (Z_g k (t₀ : ℂ)).2.re ^ 2 < ((F.sec k_s).stepBound (ctx.orb k))⁻¹ ^ 2 := fun k hk1 hk2 => by
    have hre := hZg_re k hk1 hk2
    by_cases hlt : k < ((max ctx.p z_end : ℕ) : ℤ)
    · have hst := (hsp.2.2 k hk1 hlt).1
      rw [Complex.sq_norm, Complex.normSq_apply, hre.1, Complex.sq_norm, Complex.normSq_apply, hre.2] at hst; linarith
    · have hkeq : k = ((max ctx.p z_end : ℕ) : ℤ) := by omega
      subst hkeq
      have hB_pos : 0 < (F.sec k_s).stepBound (ctx.orb ((max ctx.p z_end : ℕ) : ℤ)) := by
        have := (SD.germ_spec (ctx.hcons.2 ((max ctx.p z_end : ℕ) : ℤ)).1).1; linarith
      have hcNorm_lt : cNorm (Z_g ((max ctx.p z_end : ℕ) : ℤ) (t₀ : ℂ)) <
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
          have hZp : Z_g (ctx.p : ℤ) (t₀ : ℂ) = (t₀ : ℂ) • ctx.X₀_c ctx.p := by
            dsimp only [Z_g]; conv_lhs => rw [← ch.b_zero]; rw [hsp.2.1 0, P.Z_zero_eq]
          have hraw := P.Z_bdry_le 0 (t₀ : ℂ) (by simpa only [Fin.val_zero, ↓reduceDIte] using ht₀_b)
          rw [P.Z_zero_eq, ch.b_zero, Complex.norm_real, Real.norm_eq_abs] at hraw; rw [hZp]
          have hp1 : 2 * ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5 ≤ Real.exp (13 * ctx.ε * ctx.Δ ctx.p) :=
            poly_le_exp_of_ge (by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two])
              (by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two])
              (by linarith [ctx.ε_pos]) (ctx.M_cut_ge_p1.trans hΔp_cut)
          have ht₀_p : |t₀| < Real.exp (ctx.ε * ctx.Δ ctx.p) :=
            ht₀_lt.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΔp_cut ctx.ε_pos.le))
          calc cNorm ((t₀ : ℂ) • ctx.X₀_c ctx.p)
              ≤ (1 / 2 : ℝ) * (2 * ctx.C_5 * (2 + ctx.Δ ctx.p) ^ ctx.C_5) * |t₀| * Real.exp (-ctx.Δ ctx.p) := by linarith
            _ ≤ (1 / 2 : ℝ) * Real.exp (13 * ctx.ε * ctx.Δ ctx.p) * |t₀| * Real.exp (-ctx.Δ ctx.p) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hp1 (by norm_num)) (abs_nonneg _)) (Real.exp_pos _).le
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
          have hd := hdec_g z_end ⟨min_le_right _ _, le_max_right _ _⟩ (t₀ : ℂ) ht₀_b
          rw [Complex.norm_real, Real.norm_eq_abs] at hd
          have hrate : ctx.κ / 2 - ctx.ε ≥ ctx.κ / 3 := by
            have : 25 * ctx.ε = ctx.κ := by dsimp only [ArmBlockCtx.ε, armPropEps]; ring
            linarith [ctx.hκ_pos]
          calc cNorm (Z_g (z_end : ℤ) (t₀ : ℂ))
              ≤ Real.exp (ctx.ε * ctx.M_cut) * Real.exp (-(ctx.κ / 2) * ctx.M_cut) :=
                hd.trans (mul_le_mul ht₀_lt.le (Real.exp_le_exp.mpr
                  (by nlinarith [le_max_left ctx.M_cut (ctx.Δ z_end / 2), ctx.hκ_pos])) (Real.exp_pos _).le (Real.exp_pos _).le)
            _ = Real.exp (-(ctx.κ / 2 - ctx.ε) * ctx.M_cut) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(ctx.κ / 3) * ctx.M_cut) := Real.exp_le_exp.mpr (by nlinarith [ctx.M_cut_ge_two])
            _ < _ := hexp_lt
      have hsq := pow_lt_pow_left₀ hcNorm_lt (cNorm_nonneg _) two_ne_zero
      rw [cNorm_sq] at hsq; unfold cNormSq at hsq
      rw [Complex.sq_norm, Complex.normSq_apply, hre.1, Complex.sq_norm, Complex.normSq_apply, hre.2] at hsq; linarith
  have horb_gc : ∀ k : ℤ, ctx.orb k ∈ F.goodCarrier k_s ∧ ctx.orb (k + 1) = (F.sec k_s).returnMap (ctx.orb k) :=
    fun k => ⟨(ctx.hcons.2 k).1, (ctx.hcons.2 k).2.2.1⟩
  have hZt_anc : (F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
      (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (Z_g (ctx.p : ℤ) (t₀ : ℂ)).2.re ∧
      ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
        (Z_g (ctx.p : ℤ) (t₀ : ℂ)).1.re := by
    have hp_eq : Z_g (ctx.p : ℤ) (t₀ : ℂ) = (t₀ : ℂ) • ctx.X₀_c ctx.p := by
      dsimp only [Z_g]; conv_lhs => rw [← ch.b_zero]; rw [hsp.2.1 0, P.Z_zero_eq]
    rw [hp_eq]; simpa [ArmBlockCtx.X₀_c, Complex.ofReal_mul] using hanc
  have hbr := real_branch_consistency_seg SD hB0 hB_step hB_avoid
    (by exact_mod_cast min_le_left ctx.p z_end) (by exact_mod_cast le_max_left ctx.p z_end)
    horb_gc horb' hnotB hZg_re hZg_small (fun k hk1 hk2 => (hsp.2.2 k hk1 hk2).2) hZt_anc
  have hderiv_i := glueArmZ_deriv_eq_transferMat SD P ht₀_b horb' hdiff_g hZg_re hZg_small hbr hi
  let B_i : ℝ := R_dom * Real.exp (-(ctx.κ / 2) * max ctx.M_cut (ctx.Δ i / 2))
  have hgb : ∀ s ∈ ball (0 : ℂ) R_dom, cNorm (Z_g (i : ℤ) s) ≤ B_i := fun s hs =>
    (hdec_g i hi s hs).trans (mul_le_mul_of_nonneg_right (by rw [mem_ball, dist_zero_right] at hs; exact hs.le) (Real.exp_pos _).le)
  have hcauchy := ArmBlockCtx.cNorm_deriv_le_of_ball h4 (hdiff_g (i : ℤ)) hgb
    (by rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀_cb)
  have hnorm_eq : cNorm (deriv (Z_g (i : ℤ)) (t₀ : ℂ)) =
      norm2 (matApp (transferMat (F.sec k_s).returnDeriv orb' (ctx.p : ℤ) (i : ℤ)) (ctx.X₀ ctx.p)) := by
    rw [hderiv_i]; dsimp only [ArmBlockCtx.X₀_c]; rw [cMatApp_cMatOfReal_eq, cNorm_ofReal_pair]
  rw [hnorm_eq] at hcauchy
  refine hcauchy.trans_eq ?_; dsimp only [B_i, R_dom]; field_simp [(Real.exp_pos (ctx.ε * ctx.M_cut)).ne']

end

end SmallParameterStandardMap.TwoPeak.R18
