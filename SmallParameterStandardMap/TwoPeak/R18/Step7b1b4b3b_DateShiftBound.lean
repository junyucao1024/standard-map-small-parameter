module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b3a_InteriorVelDecay

@[expose] public section

/-!
# `R18` Step 7b1b4b3b: Exterior Date-Shift Bound & Canonical Curve Velocity Decay (`R07` L130)

Exports:
1. `arm_eventually_interior_vel_decay`: single threshold `R₀ : ℕ` for eventual exponential decay of
   `norm2 (matApp (transferMat orb' p i) (X₀ p))` on `inSeg p (if isLeft then R₀ else j - R₀)`.
2. `arm_ext_date_shift_upper_bounded`: one-sided exterior date-shift upper bound
   `o'_L(n) ≤ R_max` (`isLeft = true`) and `j_n - o'_R(n) ≤ R_max` (`isLeft = false`).
3. `canon_curve_deriv_tendsto_zero`: forward decay `norm2 (deriv (C_curv.Γ r) τ) → 0` as `r → ∞`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma abs_det2_le_ds (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1

/-- Shared eventual interior velocity decay package: produces a single threshold `R₀ : ℕ` such that
eventually for all `n` and all `i ∈ inSeg p (if isLeft then R₀ else j - R₀)`,
`norm2 (transferMat orb' p i • X₀ p) ≤ 6 * exp (-(κ / 2) * (Δ i / 2))`. -/
theorem arm_eventually_interior_vel_decay {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (hC : 0 < C) {ks : ℕ → ℝ} (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {B_lift : ℕ → ℕ → Set (ℝ × ℝ)} {B_torus : ℕ → Set Torus}
    (hB0 : ∀ n (sh : Bool), (SD n).chartBadPer sh ⊆ B_lift n 0)
    (hB_step : ∀ n (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier (ks n) → p ∈ stepBall F (ks n) z →
      p ∈ B_lift n m → ∀ k_int : ℤ,
        ((stepMapReal F (ks n) ((F.sec (ks n)).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F (ks n) ((F.sec (ks n)).sheet z) p).2) ∈ B_lift n (m + 1))
    (hB_avoid : ∀ n (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier (ks n) → z' ∉ B_torus n →
      (F.phaseLift (ks n) z', (F.sec (ks n)).energy z') ∉ B_lift n m)
    (isLeft : Bool) (ctx : ∀ n, ArmBlockCtx (SD n))
    {C_B C_T d_min κ m_cut : ℝ}
    (hCB_eq : ∀ n, (ctx n).C_B = C_B) (hCT_eq : ∀ n, (ctx n).C_T = C_T)
    (hdmin_eq : ∀ n, (ctx n).d_min = d_min) (hκ_eq : ∀ n, (ctx n).κ = κ)
    (hmcut_eq : ∀ n, (ctx n).m_cut = m_cut)
    (hp_top : Tendsto (fun n => (ctx n).p) atTop atTop)
    (hjp_top : Tendsto (fun n => (ctx n).j - (ctx n).p) atTop atTop)
    (hblk : ∀ n, HasArmBlockChain (ctx n).Δ (ctx n).T (ctx n).j (ctx n).p
      (if isLeft then 0 else (ctx n).j) (ctx n).κ (ctx n).M_cut)
    (hstep_pk : ∀ᶠ n in atTop, (F.sec (ks n)).stepBound ((ctx n).orb ((ctx n).p : ℤ)) <
      Real.exp ((1 - 14 * armPropEps κ) * (ctx n).Δ (ctx n).p))
    {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC) (u_lim : ℝ)
    (hfast : ∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ks n)
      ((ctx n).orb ((if isLeft then 0 else ((ctx n).j : ℤ)) + i))) atTop (𝓝 (limX w i)))
    (hH_lim : ∀ i : ℤ, Tendsto (fun n =>
      (ctx n).H ((if isLeft then 0 else ((ctx n).j : ℤ)) + i) - (ctx n).u) atTop
      (𝓝 (limH D_plus D_minus C₁ w i - u_lim)))
    {orb' : ℕ → ℤ → Torus} {t_seq : ℕ → ℝ} {τ : ℝ}
    (ht_lim : Tendsto t_seq atTop (𝓝 τ))
    (horb' : ∀ n (i : ℤ), orb' n i ∈ F.goodCarrier (ks n) ∧ orb' n (i + 1) = (F.sec (ks n)).returnMap (orb' n i))
    (hnotB : ∀ n, orb' n ((ctx n).p : ℤ) ∉ B_torus n)
    (hanc : ∀ n,
      (F.sec (ks n)).sheet (orb' n ((ctx n).p : ℤ)) = (F.sec (ks n)).sheet ((ctx n).orb ((ctx n).p : ℤ)) ∧
      (F.sec (ks n)).energy (orb' n ((ctx n).p : ℤ)) - (F.sec (ks n)).energy ((ctx n).orb ((ctx n).p : ℤ)) =
        (t_seq n • (ctx n).X₀ (ctx n).p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift (ks n) (orb' n ((ctx n).p : ℤ)) + (m₀ : ℝ) -
        F.phaseLift (ks n) ((ctx n).orb ((ctx n).p : ℤ)) = (t_seq n • (ctx n).X₀ (ctx n).p).1) :
    ∃ R₀ : ℕ, ∀ᶠ n in atTop, ∀ i : ℕ,
      (if isLeft then R₀ ≤ i ∧ i ≤ (ctx n).p else (ctx n).p ≤ i ∧ i + R₀ ≤ (ctx n).j) →
      norm2 (matApp (transferMat (F.sec (ks n)).returnDeriv (orb' n) ((ctx n).p : ℤ) (i : ℤ))
        ((ctx n).X₀ (ctx n).p)) ≤ 6 * Real.exp (-(κ / 2) * ((ctx n).Δ i / 2)) := by
  have hκ_pos : 0 < κ := hκ_eq 0 ▸ (ctx 0).hκ_pos
  have hCB2 : 2 ≤ C_B := hCB_eq 0 ▸ (ctx 0).hCB
  let ε : ℝ := armPropEps κ; have hε_pos : 0 < ε := by dsimp only [ε, armPropEps]; linarith
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  set s₀ : ℝ := (limX w 0).1; have hs0 : s₀ ≠ 0 := hG0.1
  let B_lim : ℝ := max 1 (C₁ * (1 + |s₀|⁻¹ + |s₀|⁻¹) + 1)
  let m_new : ℝ := max (max m_cut (2 * Real.log (|τ| + 2) / ε + 1))
    (max (Real.log B_lim / (κ / 3) + 1) (|limH D_plus D_minus C₁ w 0 - u_lim| + 2))
  let ctx' : ∀ n, ArmBlockCtx (SD n) := fun n =>
    (ctx n).withCutoff m_new (by rw [hmcut_eq n]; exact (le_max_left _ _).trans (le_max_left _ _))
  let M_cut' : ℝ := armPropCutoff κ C_B C_T d_min m_new
  have hMcut'_eq : ∀ n, (ctx' n).M_cut = M_cut' := fun n => by
    dsimp only [ArmBlockCtx.M_cut, ctx', ArmBlockCtx.withCutoff]; rw [hκ_eq n, hCB_eq n, hCT_eq n, hdmin_eq n]
  have hMcut_le : ∀ n, (ctx n).M_cut ≤ M_cut' := fun n => by
    rw [← hMcut'_eq n]; dsimp only [ArmBlockCtx.M_cut, armPropCutoff, ctx', ArmBlockCtx.withCutoff]
    have hm_le : (ctx n).m_cut ≤ m_new := by rw [hmcut_eq n]; exact (le_max_left _ _).trans (le_max_left _ _)
    gcongr
  have hMcut'_ge_mnew : m_new ≤ M_cut' := hMcut'_eq 0 ▸ (ctx' 0).M_cut_ge_m_cut
  have htau_lt : |τ| + 2 ≤ 2 * Real.exp (ε * M_cut' / 2) := by
    have h1 : 2 * Real.log (|τ| + 2) / ε + 1 ≤ M_cut' := ((le_max_right _ _).trans (le_max_left _ _)).trans hMcut'_ge_mnew
    have h2 : Real.log (|τ| + 2) ≤ ε * M_cut' / 2 := by
      have := mul_le_mul_of_nonneg_left h1 hε_pos.le; rw [mul_add, mul_div_cancel₀ _ hε_pos.ne'] at this; linarith
    linarith [Real.exp_pos (ε * M_cut' / 2), (Real.exp_log (by positivity : 0 < |τ| + 2)).symm.trans_le (Real.exp_le_exp.mpr h2)]
  have hB_lim_lt : B_lim < Real.exp ((κ / 3) * M_cut') := by
    have h1 : Real.log B_lim / (κ / 3) + 1 ≤ M_cut' := ((le_max_left _ _).trans (le_max_right _ _)).trans hMcut'_ge_mnew
    have h2 : Real.log B_lim < (κ / 3) * M_cut' := by
      have hkp : 0 < κ / 3 := by linarith
      have := mul_le_mul_of_nonneg_left h1 hkp.le; rw [mul_add, mul_div_cancel₀ _ hkp.ne'] at this; linarith
    calc B_lim = Real.exp (Real.log B_lim) := (Real.exp_log (by positivity)).symm
      _ < Real.exp ((κ / 3) * M_cut') := Real.exp_lt_exp.mpr h2
  let R_of : ℝ → ℕ := fun M => Nat.ceil ((max 0 (C_B * (M + C_B))) ^ (5 / 4 : ℝ))
  have hdist_of_Δ : ∀ n (i : ℕ) (M : ℝ), i ≤ (ctx n).j → (ctx n).Δ i ≤ M → min i ((ctx n).j - i) ≤ R_of M :=
    fun n i M hij hΔ => by
      have h1 := (ctx n).hdepth i hij; rw [hCB_eq n, ← Nat.cast_sub hij, ← Nat.cast_min] at h1
      change (ctx n).H (i : ℤ) - (ctx n).u ≤ M at hΔ
      have hpow : (((min i ((ctx n).j - i) : ℕ) : ℝ) ^ (4 / 5 : ℝ)) ≤ max 0 (C_B * (M + C_B)) :=
        (by have := (div_le_iff₀ (by linarith : 0 < C_B)).mp (show _ ≤ M + C_B by linarith); exact (by linarith : _ ≤ C_B * (M + C_B)).trans (le_max_right 0 _))
      have hnn : (0 : ℝ) ≤ ((min i ((ctx n).j - i) : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
      rw [← Real.rpow_mul hnn, show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      exact (Nat.cast_le (α := ℝ)).mp (h2.trans (Nat.le_ceil _))
  have hΔp_top : Tendsto (fun n => (ctx n).Δ (ctx n).p) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    have hmin_top : Tendsto (fun n => min (ctx n).p ((ctx n).j - (ctx n).p)) atTop atTop :=
      tendsto_atTop.mpr fun K => ((hp_top.eventually_ge_atTop K).and (hjp_top.eventually_ge_atTop K)).mono
        fun _ ⟨h1, h2⟩ => le_min h1 h2
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hmin_top (R_of M + 1)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := (ctx n).hdepth (ctx n).p (ctx n).hpj; rw [hCB_eq n, ← Nat.cast_sub (ctx n).hpj, ← Nat.cast_min] at h1
    have hge : (max 0 (C_B * (M + C_B))) ^ (5 / 4 : ℝ) ≤ ((min (ctx n).p ((ctx n).j - (ctx n).p) : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans (hN n hn))
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (le_max_left 0 _) _) hge (by norm_num : (0 : ℝ) ≤ 4 / 5)
    rw [← Real.rpow_mul (le_max_left 0 _), show (5 / 4 : ℝ) * (4 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at hrp
    have hdiv : M + C_B ≤ (((min (ctx n).p ((ctx n).j - (ctx n).p) : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / C_B := by
      rw [le_div_iff₀ (by linarith : 0 < C_B), mul_comm]; exact (le_max_right 0 _).trans hrp
    change M ≤ (ctx n).H ((ctx n).p : ℤ) - (ctx n).u; linarith
  have hsb_fin : ∀ᶠ n in atTop, isLeft = false → ∀ u ≤ R_of (M_cut' + 1),
      (F.sec (ks n)).stepBound ((ctx n).orb (((ctx n).j - u : ℕ) : ℤ)) < Real.exp ((κ / 3) * M_cut') := by
    cases isLeft
    · have hsingle : ∀ u : ℕ, ∀ᶠ n in atTop,
          (F.sec (ks n)).stepBound ((ctx n).orb (((ctx n).j - u : ℕ) : ℤ)) < Real.exp ((κ / 3) * M_cut') := fun u => by
        have hsb_lim : Tendsto (fun n => (F.sec (ks n)).stepBound
            ((ctx n).orb (((ctx n).j : ℤ) + -(u : ℤ)))) atTop (𝓝 (C₁ * (1 + |s₀|⁻¹ + |s₀|⁻¹))) := by
          have hs1 : Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n))
              ((ctx n).orb (((ctx n).j : ℤ) + -(u : ℤ)))) atTop (𝓝 s₀) := by
            have h1 := (continuous_fst.tendsto _).comp (hfast (-(u : ℤ)))
            simp only [Bool.false_eq_true, ↓reduceIte] at h1; rwa [limX_fst_eq hw] at h1
          have hs2 : Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n))
              ((F.sec (ks n)).returnMap ((ctx n).orb (((ctx n).j : ℤ) + -(u : ℤ))))) atTop (𝓝 s₀) := by
            have h1 := (continuous_fst.tendsto _).comp (hfast (-(u : ℤ) + 1))
            simp only [Bool.false_eq_true, ↓reduceIte] at h1; rw [limX_fst_eq hw] at h1
            exact h1.congr fun n => by
              dsimp only [Function.comp_apply, fastLiftOf]
              rw [show ((ctx n).j : ℤ) + (-(u : ℤ) + 1) = (((ctx n).j : ℤ) + -(u : ℤ)) + 1 by ring,
                ((ctx n).hcons.2 _).2.2.1]
          have hinv_c : ContinuousAt (fun x : ℝ => |x|⁻¹) s₀ := continuous_abs.continuousAt.inv₀ (abs_ne_zero.mpr hs0)
          exact ((tendsto_const_nhds (x := C₁)).mul (((tendsto_const_nhds (x := (1 : ℝ))).add
            (hinv_c.tendsto.comp hs1)).add (hinv_c.tendsto.comp hs2))).congr fun n =>
            ((SD n).stepBound_good _ ((ctx n).hcons.2 _).1).2.2.symm
        filter_upwards [hsb_lim.eventually (Iio_mem_nhds (lt_of_le_of_lt
          (by linarith [le_max_right (1 : ℝ) (C₁ * (1 + |s₀|⁻¹ + |s₀|⁻¹) + 1)] : C₁ * (1 + |s₀|⁻¹ + |s₀|⁻¹) ≤ B_lim)
          hB_lim_lt)), hp_top.eventually_ge_atTop (u + 1), hjp_top.eventually_ge_atTop (u + 1)] with n hlt _ _
        have hc : (((ctx n).j - u : ℕ) : ℤ) = ((ctx n).j : ℤ) + -(u : ℤ) := by have := (ctx n).hpj; omega
        rw [hc]; exact hlt
      exact ((Filter.eventually_all_finset (Finset.range (R_of (M_cut' + 1) + 1))).mpr fun u _ => hsingle u).mono
        fun n hn _ u hu => hn u (Finset.mem_range.mpr (Nat.lt_succ_of_le hu))
    · exact Eventually.of_forall fun _ h => Bool.noConfusion h
  let R₀ : ℕ := R_of (M_cut' + 1) + 1
  refine ⟨R₀, ?_⟩
  filter_upwards [hΔp_top.eventually_ge_atTop (M_cut' + 2),
    (hH_lim 0).eventually (Iio_mem_nhds (by
      have : |limH D_plus D_minus C₁ w 0 - u_lim| + 2 ≤ M_cut' := ((le_max_right _ _).trans (le_max_right _ _)).trans hMcut'_ge_mnew
      linarith [le_abs_self (limH D_plus D_minus C₁ w 0 - u_lim)] : limH D_plus D_minus C₁ w 0 - u_lim < M_cut' - 1)),
    hstep_pk, hp_top.eventually_ge_atTop (R₀ + 2), hjp_top.eventually_ge_atTop (R₀ + 2),
    ht_lim.eventually (Ioo_mem_nhds (by linarith : τ - 1 < τ) (by linarith : τ < τ + 1)), hsb_fin] with
      n hΔp_n hΔ0_n hst_pk hp_n hjp_n ht_n hsb_n
  let b_end : ℕ := if isLeft then 0 else (ctx n).j
  have hbj : b_end ≤ (ctx n).j := by dsimp only [b_end]; split_ifs <;> omega
  have hΔp_cut : (ctx' n).M_cut ≤ (ctx' n).Δ (ctx' n).p := by rw [hMcut'_eq n]; change M_cut' ≤ (ctx n).Δ (ctx n).p; linarith
  have hblk' : HasArmBlockChain (ctx' n).Δ (ctx' n).T (ctx' n).j (ctx' n).p
      b_end (ctx' n).κ (ctx' n).M_cut :=
    (hblk n).mono_cutoff ((hMcut_le n).trans_eq (hMcut'_eq n).symm)
  obtain ⟨ch, hseg, hstop, hvel_dec⟩ :=
    arm_interior_vel_decay (SD n) (hB0 n) (hB_step n) (hB_avoid n) (ctx' n) hΔp_cut hbj hblk'
  let z_end : ℕ := ch.b (Fin.last ch.K)
  have hΔz : (ctx n).Δ z_end ≤ M_cut' + 1 := by
    rcases hstop with h1 | h2
    · rw [hMcut'_eq n] at h1; change (ctx n).Δ z_end ≤ M_cut' at h1; linarith
    · have hlt := h2 b_end ⟨min_le_right _ _, le_max_right _ _⟩
      have hb_eq : (ctx' n).Δ b_end = (ctx n).H ((if isLeft then 0 else ((ctx n).j : ℤ)) + 0) - (ctx n).u := by
        dsimp only [ArmBlockCtx.Δ, ctx', ArmBlockCtx.withCutoff, b_end]; cases isLeft <;> simp
      rw [hb_eq] at hlt; change (ctx n).Δ z_end - 1 < _ at hlt; linarith
  have hz_dist : (if isLeft then z_end else (ctx n).j - z_end) ≤ R_of (M_cut' + 1) := by
    have hmin := hdist_of_Δ n z_end (M_cut' + 1) (ch.b_le_j _) hΔz
    have hpj := (ctx n).hpj; dsimp only [inSeg, b_end, ctx', ArmBlockCtx.withCutoff] at hseg
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hseg ⊢; rwa [min_eq_right (by omega)] at hmin
    · simp only [↓reduceIte] at hseg ⊢; rwa [min_eq_left (by omega)] at hmin
  have hstep_max : (F.sec (ks n)).stepBound ((ctx' n).orb ((max (ctx' n).p z_end : ℕ) : ℤ)) <
      Real.exp (if z_end ≤ (ctx' n).p then (1 - 14 * (ctx' n).ε) * (ctx' n).Δ (ctx' n).p
                else ((ctx' n).κ / 3) * (ctx' n).M_cut) := by
    rw [show (ctx' n).ε = ε from by dsimp only [ArmBlockCtx.ε, ctx', ArmBlockCtx.withCutoff]; rw [hκ_eq n],
      show (ctx' n).κ = κ from hκ_eq n, hMcut'_eq n]
    have hpj := (ctx n).hpj; dsimp only [inSeg, b_end, ctx', ArmBlockCtx.withCutoff] at hseg ⊢
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hseg hz_dist ⊢
      have hnot : ¬ z_end ≤ (ctx n).p := by omega
      have hmax : max (ctx n).p z_end = z_end := max_eq_right (by omega)
      simp only [hnot, ↓reduceIte]; rw [hmax, show z_end = (ctx n).j - ((ctx n).j - z_end) by omega]
      exact hsb_n rfl ((ctx n).j - z_end) hz_dist
    · simp only [↓reduceIte] at hseg hz_dist ⊢
      have hle : z_end ≤ (ctx n).p := by omega
      have hmax : max (ctx n).p z_end = (ctx n).p := max_eq_left hle
      simp only [hle, ↓reduceIte]; rw [hmax]; exact hst_pk
  have ht_cb : |t_seq n| ≤ 2 * Real.exp ((ctx' n).ε * (ctx' n).M_cut / 2) := by
    rw [show (ctx' n).ε = ε from by dsimp only [ArmBlockCtx.ε, ctx', ArmBlockCtx.withCutoff]; rw [hκ_eq n], hMcut'_eq n]
    have hdiff : |t_seq n - τ| < 1 := abs_lt.mpr ⟨by linarith [ht_n.1], by linarith [ht_n.2]⟩
    linarith [abs_sub_abs_le_abs_sub (t_seq n) τ, htau_lt]
  intro i hi_rng
  have hi_in : inSeg (ctx' n).p z_end i := by
    have hpj := (ctx n).hpj; dsimp only [inSeg, b_end, ctx', ArmBlockCtx.withCutoff, R₀] at hseg hi_rng ⊢
    cases isLeft <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hseg hz_dist hi_rng; omega)
  have hvel := hvel_dec ht_cb hstep_max (horb' n) (hnotB n) (hanc n) i hi_in
  rw [show (ctx' n).κ = κ from hκ_eq n, hMcut'_eq n] at hvel
  have hΔ_eq : (ctx' n).Δ i = (ctx n).Δ i := rfl
  rw [hΔ_eq] at hvel
  exact hvel.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [le_max_right M_cut' ((ctx n).Δ i / 2), hκ_pos])) (by norm_num))

/-- One-sided exterior date-shift upper bound (`R07` L130):
`o'_L(n) ≤ R_max` (`isLeft = true`) and `j_n - o'_R(n) ≤ R_max` (`isLeft = false`). -/
theorem arm_ext_date_shift_upper_bounded {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (hC : 0 < C) {ks : ℕ → ℝ} (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {B_lift : ℕ → ℕ → Set (ℝ × ℝ)} {B_torus : ℕ → Set Torus}
    (hB0 : ∀ n (sh : Bool), (SD n).chartBadPer sh ⊆ B_lift n 0)
    (hB_step : ∀ n (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier (ks n) → p ∈ stepBall F (ks n) z →
      p ∈ B_lift n m → ∀ k_int : ℤ,
        ((stepMapReal F (ks n) ((F.sec (ks n)).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F (ks n) ((F.sec (ks n)).sheet z) p).2) ∈ B_lift n (m + 1))
    (hB_avoid : ∀ n (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier (ks n) → z' ∉ B_torus n →
      (F.phaseLift (ks n) z', (F.sec (ks n)).energy z') ∉ B_lift n m)
    (isLeft : Bool) (ctx : ∀ n, ArmBlockCtx (SD n))
    {C_B C_T d_min κ m_cut : ℝ}
    (hCB_eq : ∀ n, (ctx n).C_B = C_B) (hCT_eq : ∀ n, (ctx n).C_T = C_T)
    (hdmin_eq : ∀ n, (ctx n).d_min = d_min) (hκ_eq : ∀ n, (ctx n).κ = κ)
    (hmcut_eq : ∀ n, (ctx n).m_cut = m_cut)
    (hp_top : Tendsto (fun n => (ctx n).p) atTop atTop)
    (hjp_top : Tendsto (fun n => (ctx n).j - (ctx n).p) atTop atTop)
    (hblk : ∀ n, HasArmBlockChain (ctx n).Δ (ctx n).T (ctx n).j (ctx n).p
      (if isLeft then 0 else (ctx n).j) (ctx n).κ (ctx n).M_cut)
    (hstep_pk : ∀ᶠ n in atTop, (F.sec (ks n)).stepBound ((ctx n).orb ((ctx n).p : ℤ)) <
      Real.exp ((1 - 14 * armPropEps κ) * (ctx n).Δ (ctx n).p))
    {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC) (u_lim : ℝ)
    (hfast : ∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ks n)
      ((ctx n).orb ((if isLeft then 0 else ((ctx n).j : ℤ)) + i))) atTop (𝓝 (limX w i)))
    (hH_lim : ∀ i : ℤ, Tendsto (fun n =>
      (ctx n).H ((if isLeft then 0 else ((ctx n).j : ℤ)) + i) - (ctx n).u) atTop
      (𝓝 (limH D_plus D_minus C₁ w i - u_lim)))
    {orb' : ℕ → ℤ → Torus} {t_seq : ℕ → ℝ} {τ : ℝ}
    (ht_lim : Tendsto t_seq atTop (𝓝 τ))
    (horb' : ∀ n (i : ℤ), orb' n i ∈ F.goodCarrier (ks n) ∧ orb' n (i + 1) = (F.sec (ks n)).returnMap (orb' n i))
    (hnotB : ∀ n, orb' n ((ctx n).p : ℤ) ∉ B_torus n)
    (hanc : ∀ n,
      (F.sec (ks n)).sheet (orb' n ((ctx n).p : ℤ)) = (F.sec (ks n)).sheet ((ctx n).orb ((ctx n).p : ℤ)) ∧
      (F.sec (ks n)).energy (orb' n ((ctx n).p : ℤ)) - (F.sec (ks n)).energy ((ctx n).orb ((ctx n).p : ℤ)) =
        (t_seq n • (ctx n).X₀ (ctx n).p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift (ks n) (orb' n ((ctx n).p : ℤ)) + (m₀ : ℝ) -
        F.phaseLift (ks n) ((ctx n).orb ((ctx n).p : ℤ)) = (t_seq n • (ctx n).X₀ (ctx n).p).1)
    {o'_end : ℕ → ℤ} {E'_end : ℕ → ℝ × ℝ} {M_E : ℝ} (hME_pos : 0 < M_E)
    (ho'_side : ∀ n, if isLeft then o'_end n ≤ ((ctx n).p : ℤ) else ((ctx n).p : ℤ) ≤ o'_end n)
    (hE'_le : ∀ᶠ n in atTop, norm2 (E'_end n) ≤ M_E)
    (hdet_ge : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ |det2 (E'_end n)
      (matApp (transferMat (F.sec (ks n)).returnDeriv (orb' n) ((ctx n).p : ℤ) (o'_end n))
        ((ctx n).X₀ (ctx n).p))|) :
    ∃ R_max : ℕ, ∀ᶠ n in atTop,
      (if isLeft then o'_end n else ((ctx n).j : ℤ) - o'_end n) ≤ (R_max : ℤ) := by
  have hκ_pos : 0 < κ := hκ_eq 0 ▸ (ctx 0).hκ_pos
  have hCB2 : 2 ≤ C_B := hCB_eq 0 ▸ (ctx 0).hCB
  obtain ⟨R₀, hR₀⟩ := arm_eventually_interior_vel_decay hC SD hB0 hB_step hB_avoid isLeft ctx
    hCB_eq hCT_eq hdmin_eq hκ_eq hmcut_eq hp_top hjp_top hblk hstep_pk hw u_lim hfast hH_lim ht_lim horb' hnotB hanc
  let M_big : ℝ := 4 * Real.log (max 1 (24 * M_E)) / κ + 1
  have hMbig_err : 6 * M_E * Real.exp (-(κ / 2) * (M_big / 2)) < 1 / 2 := by
    have h1 : Real.log (24 * M_E) < (κ / 4) * M_big := by
      have h3 : (κ / 4) * M_big = Real.log (max 1 (24 * M_E)) + κ / 4 := by dsimp only [M_big]; field_simp [hκ_pos.ne']
      linarith [Real.log_le_log (by positivity : 0 < 24 * M_E) (le_max_right 1 (24 * M_E))]
    have h2 := Real.exp_lt_exp.mpr h1; rw [Real.exp_log (by positivity)] at h2
    rw [show -(κ / 2) * (M_big / 2) = -((κ / 4) * M_big) by ring, Real.exp_neg]
    have h3 : 24 * M_E * (Real.exp ((κ / 4) * M_big))⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]; exact h2
    linarith
  let R_big : ℕ := Nat.ceil ((max 0 (C_B * (M_big + C_B))) ^ (5 / 4 : ℝ))
  let R_max : ℕ := max R₀ R_big + 1
  refine ⟨R_max, ?_⟩
  filter_upwards [hR₀, hp_top.eventually_ge_atTop (R_max + 2), hjp_top.eventually_ge_atTop (R_max + 2),
    hE'_le, hdet_ge] with n hvel_n hp_n hjp_n hE_n hdet_n
  by_contra hgt; push Not at hgt
  have hside_n := ho'_side n; have hpj := (ctx n).hpj
  have ho_nn : 0 ≤ o'_end n := by cases isLeft <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hside_n hgt; omega)
  let i₀ : ℕ := (o'_end n).toNat
  have hi₀_cast : (i₀ : ℤ) = o'_end n := Int.toNat_of_nonneg ho_nn
  have hi₀_rng : if isLeft then R₀ ≤ i₀ ∧ i₀ ≤ (ctx n).p else (ctx n).p ≤ i₀ ∧ i₀ + R₀ ≤ (ctx n).j := by
    cases isLeft <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hside_n hgt ⊢; omega)
  have hi₀_j : i₀ ≤ (ctx n).j := by cases isLeft <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hside_n hgt; omega)
  have hΔi₀_gt : M_big < (ctx n).Δ i₀ := by
    by_contra hle; push Not at hle
    have h1 := (ctx n).hdepth i₀ hi₀_j; rw [hCB_eq n, ← Nat.cast_sub hi₀_j, ← Nat.cast_min] at h1
    change (ctx n).H (i₀ : ℤ) - (ctx n).u ≤ M_big at hle
    have hpow : (((min i₀ ((ctx n).j - i₀) : ℕ) : ℝ) ^ (4 / 5 : ℝ)) ≤ max 0 (C_B * (M_big + C_B)) :=
      (by have := (div_le_iff₀ (by linarith : 0 < C_B)).mp (show _ ≤ M_big + C_B by linarith); exact (by linarith : _ ≤ C_B * (M_big + C_B)).trans (le_max_right 0 _))
    have hnn : (0 : ℝ) ≤ ((min i₀ ((ctx n).j - i₀) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
    rw [← Real.rpow_mul hnn, show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hmin : min i₀ ((ctx n).j - i₀) ≤ R_big := (Nat.cast_le (α := ℝ)).mp (h2.trans (Nat.le_ceil _))
    cases isLeft <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hside_n hgt; omega)
  have hvel := hvel_n i₀ hi₀_rng; rw [hi₀_cast] at hvel
  have hvel_le : norm2 (matApp (transferMat (F.sec (ks n)).returnDeriv (orb' n) ((ctx n).p : ℤ) (o'_end n))
      ((ctx n).X₀ (ctx n).p)) ≤ 6 * Real.exp (-(κ / 2) * (M_big / 2)) :=
    hvel.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num))
  have hdet_ub : |det2 (E'_end n) (matApp (transferMat (F.sec (ks n)).returnDeriv (orb' n) ((ctx n).p : ℤ) (o'_end n))
      ((ctx n).X₀ (ctx n).p))| ≤ M_E * (6 * Real.exp (-(κ / 2) * (M_big / 2))) :=
    (abs_det2_le_ds _ _).trans (mul_le_mul hE_n hvel_le (Real.sqrt_nonneg _) hME_pos.le)
  linarith [hdet_n, hMbig_err]

/-- Forward decay `norm2 (deriv (C_curv.Γ r) τ) → 0` as `r → ∞` for any `CanonicalStableCurve`
arising as the displaced arm limit. -/
theorem canon_curve_deriv_tendsto_zero {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {B_lift : ℕ → ℕ → Set (ℝ × ℝ)} {B_torus : ℕ → Set Torus}
    (hB0 : ∀ n (sh : Bool), (SD n).chartBadPer sh ⊆ B_lift n 0)
    (hB_step : ∀ n (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier (ks n) → p ∈ stepBall F (ks n) z →
      p ∈ B_lift n m → ∀ k_int : ℤ,
        ((stepMapReal F (ks n) ((F.sec (ks n)).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F (ks n) ((F.sec (ks n)).sheet z) p).2) ∈ B_lift n (m + 1))
    (hB_avoid : ∀ n (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier (ks n) → z' ∉ B_torus n →
      (F.phaseLift (ks n) z', (F.sec (ks n)).energy z') ∉ B_lift n m)
    (isLeft : Bool) (ctx : ∀ n, ArmBlockCtx (SD n))
    {C_B C_T d_min κ m_cut : ℝ}
    (hCB_eq : ∀ n, (ctx n).C_B = C_B) (hCT_eq : ∀ n, (ctx n).C_T = C_T)
    (hdmin_eq : ∀ n, (ctx n).d_min = d_min) (hκ_eq : ∀ n, (ctx n).κ = κ)
    (hmcut_eq : ∀ n, (ctx n).m_cut = m_cut)
    (hp_top : Tendsto (fun n => (ctx n).p) atTop atTop)
    (hjp_top : Tendsto (fun n => (ctx n).j - (ctx n).p) atTop atTop)
    (hblk : ∀ n, HasArmBlockChain (ctx n).Δ (ctx n).T (ctx n).j (ctx n).p
      (if isLeft then 0 else (ctx n).j) (ctx n).κ (ctx n).M_cut)
    (hstep_pk : ∀ᶠ n in atTop, (F.sec (ks n)).stepBound ((ctx n).orb ((ctx n).p : ℤ)) <
      Real.exp ((1 - 14 * armPropEps κ) * (ctx n).Δ (ctx n).p))
    {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC) (u_lim : ℝ)
    {z₀ : ℝ × ℝ} (hz₀ : radianLiftProj z₀ = (limInwardState isLeft (limX w 0)).2.2)
    {χ : ℝ}
    (hreg : IsScheduleRegular (limInwardCrossing hDp hDm hC isLeft w u_lim).label.scale
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.schedule
      (limInwardCrossing hDp hDm hC isLeft w u_lim).point
      (limInwardCrossing hDp hDm hC isLeft w u_lim).E
      (limInwardCrossing hDp hDm hC isLeft w u_lim).Y χ)
    (hXE : (limInwardCrossing hDp hDm hC isLeft w u_lim).E = limInwardVec isLeft w u_lim)
    (C_curv : CanonicalStableCurve (limInwardCrossing hDp hDm hC isLeft w u_lim).label.scale
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.schedule
      (limInwardCrossing hDp hDm hC isLeft w u_lim).point.1.val z₀
      (limInwardCrossing hDp hDm hC isLeft w u_lim).E
      (limInwardCrossing hDp hDm hC isLeft w u_lim).Y
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.multiplier)
    (hfast : ∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ks n)
      ((ctx n).orb ((if isLeft then 0 else ((ctx n).j : ℤ)) + i))) atTop (𝓝 (limX w i)))
    (hH_lim : ∀ i : ℤ, Tendsto (fun n =>
      (ctx n).H ((if isLeft then 0 else ((ctx n).j : ℤ)) + i) - (ctx n).u) atTop
      (𝓝 (limH D_plus D_minus C₁ w i - u_lim)))
    (he_lim : ∀ i : ℤ, Tendsto (fun n =>
      (ctx n).e ((if isLeft then 0 else ((ctx n).j : ℤ)) + i)) atTop (𝓝 (limE w i)))
    {orb' : ℕ → ℤ → Torus} {t_seq : ℕ → ℝ} {τ : ℝ}
    (ht_lim : Tendsto t_seq atTop (𝓝 τ))
    (horb' : ∀ n (i : ℤ), orb' n i ∈ F.goodCarrier (ks n) ∧ orb' n (i + 1) = (F.sec (ks n)).returnMap (orb' n i))
    (hnotB : ∀ n, orb' n ((ctx n).p : ℤ) ∉ B_torus n)
    (hanc : ∀ n,
      (F.sec (ks n)).sheet (orb' n ((ctx n).p : ℤ)) = (F.sec (ks n)).sheet ((ctx n).orb ((ctx n).p : ℤ)) ∧
      (F.sec (ks n)).energy (orb' n ((ctx n).p : ℤ)) - (F.sec (ks n)).energy ((ctx n).orb ((ctx n).p : ℤ)) =
        (t_seq n • (ctx n).X₀ (ctx n).p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift (ks n) (orb' n ((ctx n).p : ℤ)) + (m₀ : ℝ) -
        F.phaseLift (ks n) ((ctx n).orb ((ctx n).p : ℤ)) = (t_seq n • (ctx n).X₀ (ctx n).p).1) :
    Tendsto (fun r : ℕ => norm2 (deriv (C_curv.Γ (r : ℤ)) τ)) atTop (𝓝 0) := by
  have hκ_pos : 0 < κ := hκ_eq 0 ▸ (ctx 0).hκ_pos
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  set s₀ : ℝ := (limX w 0).1; have hs0 : s₀ ≠ 0 := hG0.1
  let base : ℕ → ℤ := fun n => if isLeft then 0 else ((ctx n).j : ℤ)
  let h_inw : ℕ → ℝ := fun r => limH D_plus D_minus C₁ w (if isLeft then (r : ℤ) else -(r : ℤ)) - u_lim
  have hdisp := arm_displaced_orbit_and_vel_tendsto hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid isLeft ctx hCB_eq hCT_eq hdmin_eq hκ_eq hmcut_eq hp_top hjp_top hblk hstep_pk
    hw u_lim hz₀ hreg hXE C_curv hfast hH_lim he_lim ht_lim horb' hnotB hanc
  obtain ⟨R₀, hR₀⟩ := arm_eventually_interior_vel_decay hC SD hB0 hB_step hB_avoid isLeft ctx
    hCB_eq hCT_eq hdmin_eq hκ_eq hmcut_eq hp_top hjp_top hblk hstep_pk hw u_lim hfast hH_lim ht_lim horb' hnotB hanc
  have hspeed := inward_E_transport_and_speed hDp hDm hC isLeft hw u_lim hz₀ hreg hXE
  have hh_top : Tendsto h_inw atTop atTop := by
    have h1 : ∀ᶠ r : ℕ in atTop, (χ / 2) * (r : ℝ) ≤ h_inw r := by
      filter_upwards [hspeed.2.eventually (Ioi_mem_nhds (by linarith [hreg.1] : χ / 2 < χ)),
        eventually_gt_atTop (0 : ℕ)] with r hr hr0
      exact ((lt_div_iff₀ (Nat.cast_pos.mpr hr0)).mp hr).le
    exact tendsto_atTop_mono' atTop h1 (Filter.Tendsto.const_mul_atTop (half_pos hreg.1) tendsto_natCast_atTop_atTop)
  have hbd_r : ∀ r : ℕ, R₀ ≤ r →
      norm2 (matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ (r : ℤ)) τ)) ≤
        6 * Real.exp (-(κ / 2) * (h_inw r / 2)) := fun r hr => by
    let r_i : ℤ := if isLeft then (r : ℤ) else -(r : ℤ)
    have hlhs : Tendsto (fun n => norm2 (matApp (transferMat (F.sec (ks n)).returnDeriv (orb' n)
        ((ctx n).p : ℤ) (base n + r_i)) ((ctx n).X₀ (ctx n).p))) atTop
        (𝓝 (norm2 (matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ (r : ℤ)) τ)))) := by
      have hcont : Continuous norm2 := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
      have h1 := (hcont.tendsto _).comp (hdisp r_i).2.2
      have hr_eq : (if isLeft = true then r_i else -r_i) = (r : ℤ) := by dsimp only [r_i]; cases isLeft <;> simp
      rwa [hr_eq] at h1
    have hrhs : Tendsto (fun n => 6 * Real.exp (-(κ / 2) * (((ctx n).H (base n + r_i) - (ctx n).u) / 2))) atTop
        (𝓝 (6 * Real.exp (-(κ / 2) * (h_inw r / 2)))) :=
      tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp (tendsto_const_nhds.mul ((hH_lim r_i).div_const 2)))
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [hR₀, hp_top.eventually_ge_atTop (r + 1), hjp_top.eventually_ge_atTop (r + 1)] with n hvel hp1 hjp1
    let idx_r : ℕ := if isLeft then r else (ctx n).j - r
    have hpj := (ctx n).hpj
    have hidx_cast : (idx_r : ℤ) = base n + r_i := by
      dsimp only [idx_r, base, r_i]; cases isLeft <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have hrng : if isLeft then R₀ ≤ idx_r ∧ idx_r ≤ (ctx n).p else (ctx n).p ≤ idx_r ∧ idx_r + R₀ ≤ (ctx n).j := by
      dsimp only [idx_r]; cases isLeft <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have h1 := hvel idx_r hrng
    rwa [ArmBlockCtx.Δ, hidx_cast] at h1
  have hdetF : (limInwardFrame isLeft s₀).det ≠ 0 := by
    rw [limInwardFrame_det]; exact div_ne_zero (mul_ne_zero (by cases isLeft <;> norm_num) hs0) (pow_ne_zero 2 Real.two_pi_pos.ne')
  have hinvL : limInwardFrameInv isLeft s₀ * limInwardFrame isLeft s₀ = 1 := by
    rw [limInwardFrameInv_eq hs0]; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetF)
  have hdom_zero : Tendsto (fun r : ℕ => eucOpNorm (limInwardFrameInv isLeft s₀) * (6 * Real.exp (-(κ / 2) * (h_inw r / 2))))
      atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun r : ℕ => Real.exp (-(κ / 2) * (h_inw r / 2))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -(κ / 4) < 0) hh_top)).congr
        fun r => by dsimp only [Function.comp_apply]; congr 1; ring
    simpa only [mul_zero] using (hexp0.const_mul 6).const_mul (eucOpNorm (limInwardFrameInv isLeft s₀))
  refine squeeze_zero' (Eventually.of_forall fun r => Real.sqrt_nonneg _) ?_ hdom_zero
  filter_upwards [eventually_ge_atTop R₀] with r hr
  have hrec : deriv (C_curv.Γ (r : ℤ)) τ = matApp (limInwardFrameInv isLeft s₀)
      (matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ (r : ℤ)) τ)) := by
    change _ = sl2MatApp _ (sl2MatApp _ _); rw [← sl2MatApp_mul, hinvL, sl2MatApp_one]
  rw [hrec]
  exact (norm2_matApp_le_eucOpNorm _ _).trans (mul_le_mul_of_nonneg_left (hbd_r r hr)
    (by dsimp only [eucOpNorm]; exact norm_nonneg _))

end

end SmallParameterStandardMap.TwoPeak.R18
