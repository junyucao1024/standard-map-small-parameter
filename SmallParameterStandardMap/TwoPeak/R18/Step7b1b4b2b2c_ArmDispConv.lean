module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b1_HoloCompactness
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b2b2b_MontelIdent

@[expose] public section

/-!
# `R18` Step 7b1b4b2b2c: Displaced Arm Orbit & Velocity Convergence (`R07` L111–137)

Exports `arm_displaced_orbit_and_vel_tendsto`: for both left and right arms, at EVERY fixed date
`i : ℤ` around the exterior end, the displaced orbit `orb' n (base n + i)`, its `returnDeriv`,
and its transported peak velocity `transferMat orb' p (base + i) • X₀ p` converge to the
canonical curve's physical state, derivative, and velocity at parameter `τ`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma tendsto_of_subseq_subseq_top {α : Type*} [TopologicalSpace α]
    {f : ℕ → α} {x : α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun n => f (φ (ψ n))) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  by_contra hnot
  rw [Filter.tendsto_def] at hnot; push Not at hnot
  obtain ⟨U, hU_nhds, hU_not⟩ := hnot
  have hfreq : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n ∉ U := by
    intro N; by_contra hall; push Not at hall
    exact hU_not (Filter.eventually_atTop.mpr ⟨N, hall⟩)
  let φ : ℕ → ℕ := fun k => Nat.recOn k (Classical.choose (hfreq 0)) (fun _ prev => Classical.choose (hfreq (prev + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => (Classical.choose_spec (hfreq (φ k + 1))).1
  have hφ_out : ∀ k, f (φ k) ∉ U := fun k => by
    cases k with
    | zero => exact (Classical.choose_spec (hfreq 0)).2
    | succ k => exact (Classical.choose_spec (hfreq (φ k + 1))).2
  obtain ⟨ψ, _, hψ_lim⟩ := h φ hφ_mono
  obtain ⟨k, hk⟩ := (hψ_lim.eventually hU_nhds).exists
  exact hφ_out (ψ k) hk

/-- Full displaced arm orbit, derivative, and transported velocity convergence at EVERY fixed date
`i : ℤ` around an exterior end (`isLeft = true` for `0`, `isLeft = false` for `j_n`). -/
theorem arm_displaced_orbit_and_vel_tendsto {d_plus d_minus h_mult b : ℝ → ℝ}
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
    let base : ℕ → ℤ := fun n => if isLeft then 0 else ((ctx n).j : ℤ)
    let x' := canonPhysState hDp hDm hC isLeft w u_lim C_curv τ
    ∀ i : ℤ,
      Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb' n (base n + i))) atTop (𝓝 (x' i)) ∧
      Tendsto (fun n => (F.sec (ks n)).returnDeriv (orb' n (base n + i))) atTop
        (𝓝 (limitingPhysDeriv D_plus D_minus (x' i))) ∧
      Tendsto (fun n => matApp (transferMat (F.sec (ks n)).returnDeriv (orb' n) ((ctx n).p : ℤ) (base n + i))
        ((ctx n).X₀ (ctx n).p)) atTop
        (𝓝 (matApp (limInwardFrame isLeft (limX w 0).1) (deriv (C_curv.Γ (if isLeft then i else -i)) τ))) := by
  intro base x'
  have hκ_pos : 0 < κ := hκ_eq 0 ▸ (ctx 0).hκ_pos
  have hCB2 : 2 ≤ C_B := hCB_eq 0 ▸ (ctx 0).hCB
  let ε : ℝ := armPropEps κ
  have hε_pos : 0 < ε := by dsimp only [ε, armPropEps]; linarith
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  set s₀ : ℝ := (limX w 0).1
  have hs0 : s₀ ≠ 0 := hG0.1
  have hs0_le : |s₀| ≤ C := hG0.2.le
  let h_inw : ℕ → ℝ := fun r => limH D_plus D_minus C₁ w (if isLeft then (r : ℤ) else -(r : ℤ)) - u_lim
  have hcanon := canonCurve_phys_state_and_vel hDp hDm hC isLeft hw u_lim hz₀ C_curv τ
  have hdet_x' : ∀ k : ℤ, (limitingPhysDeriv D_plus D_minus (x' k)).det = 1 := fun k => by
    have hne : (x' k).1 ≠ 0 := (hcanon.1 k).symm ▸ hs0
    unfold limitingPhysDeriv; simp only [hne, ↓reduceIte]
    have hdetA : (actionFrame (x' k).1).det ≠ 0 := by
      rw [actionFrame_det, hcanon.1 k]; exact div_ne_zero (neg_ne_zero.mpr hs0) (pow_ne_zero 2 Real.two_pi_pos.ne')
    have hdetL : (limitingAngleDeriv D_plus D_minus (x' k)).det = 1 := by
      simp only [limitingAngleDeriv, hne, ↓reduceIte, Matrix.det_fin_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [Matrix.det_mul, Matrix.det_mul, hdetL, mul_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hdetA]
  -- Inflate cutoff so `4 * R_hol < exp (ε * M_cut')` and `B_lim < exp ((κ / 3) * M_cut')`
  let R_hol : ℝ := 2 * |τ| + 4
  have hR_hol_pos : 0 < R_hol := by dsimp only [R_hol]; positivity
  let B_lim : ℝ := max 1 (C₁ * (1 + |s₀|⁻¹ + |s₀|⁻¹) + 1)
  let m_new : ℝ := max (max m_cut (Real.log (4 * R_hol) / ε + 1))
    (max (Real.log B_lim / (κ / 3) + 1) (|h_inw 0| + 2))
  let ctx' : ∀ n, ArmBlockCtx (SD n) := fun n =>
    (ctx n).withCutoff m_new (by rw [hmcut_eq n]; exact (le_max_left _ _).trans (le_max_left _ _))
  let M_cut' : ℝ := armPropCutoff κ C_B C_T d_min m_new
  have hMcut'_eq : ∀ n, (ctx' n).M_cut = M_cut' := fun n => by
    dsimp only [ArmBlockCtx.M_cut, ctx', ArmBlockCtx.withCutoff]
    rw [hκ_eq n, hCB_eq n, hCT_eq n, hdmin_eq n]
  have hε'_eq : ∀ n, (ctx' n).ε = ε := fun n => by dsimp only [ArmBlockCtx.ε, ctx', ArmBlockCtx.withCutoff]; rw [hκ_eq n]
  have hMcut_le_Mcut' : ∀ n, (ctx n).M_cut ≤ M_cut' := fun n => by
    rw [← hMcut'_eq n]; dsimp only [ArmBlockCtx.M_cut, armPropCutoff, ctx', ArmBlockCtx.withCutoff]
    have hm_le : (ctx n).m_cut ≤ m_new := by rw [hmcut_eq n]; exact (le_max_left _ _).trans (le_max_left _ _)
    gcongr
  have hMcut'_ge_mnew : m_new ≤ M_cut' := hMcut'_eq 0 ▸ (ctx' 0).M_cut_ge_m_cut
  have hR_dom_gt : 4 * R_hol < Real.exp (ε * M_cut') := by
    have h1 : Real.log (4 * R_hol) / ε + 1 ≤ M_cut' :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hMcut'_ge_mnew
    have h2 : Real.log (4 * R_hol) < ε * M_cut' := by
      have := mul_le_mul_of_nonneg_left h1 hε_pos.le
      rw [mul_add, mul_div_cancel₀ _ hε_pos.ne'] at this; linarith
    calc 4 * R_hol = Real.exp (Real.log (4 * R_hol)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp (ε * M_cut') := Real.exp_lt_exp.mpr h2
  have hB_lim_lt : B_lim < Real.exp ((κ / 3) * M_cut') := by
    have h1 : Real.log B_lim / (κ / 3) + 1 ≤ M_cut' :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hMcut'_ge_mnew
    have h2 : Real.log B_lim < (κ / 3) * M_cut' := by
      have hkp : 0 < κ / 3 := by linarith
      have := mul_le_mul_of_nonneg_left h1 hkp.le
      rw [mul_add, mul_div_cancel₀ _ hkp.ne'] at this; linarith
    calc B_lim = Real.exp (Real.log B_lim) := (Real.exp_log (by positivity)).symm
      _ < Real.exp ((κ / 3) * M_cut') := Real.exp_lt_exp.mpr h2
  have hΔp_top : Tendsto (fun n => (ctx n).Δ (ctx n).p) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    have hmin_top : Tendsto (fun n => min (ctx n).p ((ctx n).j - (ctx n).p)) atTop atTop :=
      tendsto_atTop.mpr fun K => ((hp_top.eventually_ge_atTop K).and (hjp_top.eventually_ge_atTop K)).mono
        fun _ ⟨h1, h2⟩ => le_min h1 h2
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hmin_top (Nat.ceil ((max 0 (C_B * (M + C_B))) ^ (5 / 4 : ℝ)) + 1)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := (ctx n).hdepth (ctx n).p (ctx n).hpj; rw [hCB_eq n] at h1
    have hcast_min : min ((ctx n).p : ℝ) ((ctx n).j - ((ctx n).p : ℝ)) =
        ((min (ctx n).p ((ctx n).j - (ctx n).p) : ℕ) : ℝ) := by
      rw [Nat.cast_min, Nat.cast_sub (ctx n).hpj]
    rw [hcast_min] at h1
    have hge : (max 0 (C_B * (M + C_B))) ^ (5 / 4 : ℝ) ≤ ((min (ctx n).p ((ctx n).j - (ctx n).p) : ℕ) : ℝ) := by
      have hcast : (Nat.ceil ((max 0 (C_B * (M + C_B))) ^ (5 / 4 : ℝ)) : ℝ) ≤
          ((min (ctx n).p ((ctx n).j - (ctx n).p) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans (hN n hn)
      exact (Nat.le_ceil _).trans hcast
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (le_max_left 0 _) _) hge (by norm_num : (0 : ℝ) ≤ 4 / 5)
    rw [← Real.rpow_mul (le_max_left 0 _), show (5 / 4 : ℝ) * (4 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at hrp
    have hdiv : M + C_B ≤ (((min (ctx n).p ((ctx n).j - (ctx n).p) : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / C_B := by
      rw [le_div_iff₀ (by linarith : 0 < C_B), mul_comm]
      exact (le_max_right 0 _).trans hrp
    change M ≤ (ctx n).H ((ctx n).p : ℤ) - (ctx n).u; linarith
  let R_of : ℝ → ℕ := fun M => Nat.ceil ((max 0 (C_B * (M + C_B))) ^ (5 / 4 : ℝ))
  have hdist_of_Δ : ∀ n (i : ℕ) (M : ℝ), i ≤ (ctx n).j → (ctx n).Δ i ≤ M →
      min i ((ctx n).j - i) ≤ R_of M := fun n i M hij hΔ => by
    have h1 := (ctx n).hdepth i hij; rw [hCB_eq n] at h1
    have hcast_min : min (i : ℝ) ((ctx n).j - (i : ℝ)) = ((min i ((ctx n).j - i) : ℕ) : ℝ) := by
      rw [Nat.cast_min, Nat.cast_sub hij]
    rw [hcast_min] at h1
    change (ctx n).H (i : ℤ) - (ctx n).u ≤ M at hΔ
    have hpow : (((min i ((ctx n).j - i) : ℕ) : ℝ) ^ (4 / 5 : ℝ)) ≤ max 0 (C_B * (M + C_B)) :=
      (by have : (((min i ((ctx n).j - i) : ℕ) : ℝ) ^ (4 / 5 : ℝ)) ≤ C_B * (M + C_B) := by
            have := (div_le_iff₀ (by linarith : 0 < C_B)).mp (show _ ≤ M + C_B by linarith)
            linarith
          exact this.trans (le_max_right 0 _))
    have hnn : (0 : ℝ) ≤ ((min i ((ctx n).j - i) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
    rw [← Real.rpow_mul hnn, show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    exact (Nat.cast_le (α := ℝ)).mp (h2.trans (Nat.le_ceil _))
  -- Subsequence-of-subsequence engine
  have hsub_all : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ i : ℤ,
        Tendsto (fun n => fastLiftOf h_mult F (ks (φ (ψ n))) (orb' (φ (ψ n)) (base (φ (ψ n)) + i))) atTop (𝓝 (x' i)) ∧
        Tendsto (fun n => (F.sec (ks (φ (ψ n)))).returnDeriv (orb' (φ (ψ n)) (base (φ (ψ n)) + i))) atTop
          (𝓝 (limitingPhysDeriv D_plus D_minus (x' i))) ∧
        Tendsto (fun n => matApp (transferMat (F.sec (ks (φ (ψ n)))).returnDeriv (orb' (φ (ψ n)))
            ((ctx (φ (ψ n))).p : ℤ) (base (φ (ψ n)) + i)) ((ctx (φ (ψ n))).X₀ (ctx (φ (ψ n))).p)) atTop
          (𝓝 (matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ (if isLeft then i else -i)) τ))) := by
    intro φ hφ
    let b_end (n : ℕ) : ℕ := if isLeft then 0 else (ctx n).j
    have hbj : ∀ n, b_end n ≤ (ctx n).j := fun n => by dsimp only [b_end]; split_ifs <;> omega
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((hΔp_top.eventually_ge_atTop (M_cut' + 2)).and
        (((hH_lim 0).eventually (Iio_mem_nhds (by
          have : |h_inw 0| + 2 ≤ M_cut' := ((le_max_right _ _).trans (le_max_right _ _)).trans hMcut'_ge_mnew
          have h0_eq : limH D_plus D_minus C₁ w 0 - u_lim = h_inw 0 := by simp [h_inw]
          rw [h0_eq]; linarith [le_abs_self (h_inw 0)] : limH D_plus D_minus C₁ w 0 - u_lim < M_cut' - 1))).and
          (hstep_pk.and ((hp_top.eventually_ge_atTop (R_of (M_cut' + 1) + 2)).and
            (hjp_top.eventually_ge_atTop (R_of (M_cut' + 1) + 2))))))
    have hchain_ex : ∀ m : ℕ, ∃ (ch : ArmBlockCtx.LargeBlockChain (ctx' (φ (m + N₀)))) (Z_arm : ℤ → ℂ → ℂ × ℂ),
        inSeg (ctx' (φ (m + N₀))).p (b_end (φ (m + N₀))) (ch.b (Fin.last ch.K)) ∧
        (ctx' (φ (m + N₀))).Δ (ch.b (Fin.last ch.K)) ≤ M_cut' + 1 ∧
        (∀ i : ℤ, Z_arm i 0 = (0, 0) ∧ DifferentiableOn ℂ (Z_arm i) (ball 0 (Real.exp (ε * M_cut')))) ∧
        (∀ t₀ : ℝ, |t₀| < Real.exp (ε * M_cut') → ∀ i : ℤ, (Z_arm i (t₀ : ℂ)).1.im = 0 ∧ (Z_arm i (t₀ : ℂ)).2.im = 0) ∧
        (∀ i : ℤ, ((min (ctx' (φ (m + N₀))).p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) ≤ i →
          i < ((max (ctx' (φ (m + N₀))).p (ch.b (Fin.last ch.K)) : ℕ) : ℤ) → ∀ t ∈ ball (0 : ℂ) (Real.exp (ε * M_cut')),
            let k_s := ks (φ (m + N₀))
            let x₀ : ℂ := (F.phaseLift k_s ((ctx (φ (m + N₀))).orb i) : ℂ)
            let w₀ : ℂ := ((F.sec k_s).energy ((ctx (φ (m + N₀))).orb i) : ℂ)
            let sh₀ : Bool := (F.sec k_s).sheet ((ctx (φ (m + N₀))).orb i)
            let base_s := F.sectionLiftStep k_s sh₀ (x₀, w₀)
            let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Z_arm i t).1, w₀ + (Z_arm i t).2)
            Z_arm (i + 1) t = (shifted.1 - base_s.1, shifted.2 - base_s.2)) ∧
        (∀ i : ℕ, inSeg (ctx' (φ (m + N₀))).p (ch.b (Fin.last ch.K)) i → ∀ t ∈ ball (0 : ℂ) (Real.exp (ε * M_cut')),
          cNorm (Z_arm (i : ℤ) t) ≤ ‖t‖ * Real.exp (-(κ / 2) * max M_cut' ((ctx (φ (m + N₀))).Δ i / 2))) ∧
        (∀ k : Fin ch.K, ∀ t₀ : ℝ, |t₀| < Real.exp (ε * M_cut') →
          |det2 ((ctx (φ (m + N₀))).E (ch.b k.succ)) ((Z_arm (ch.b k.succ : ℤ) (t₀ : ℂ)).1.re,
              (Z_arm (ch.b k.succ : ℤ) (t₀ : ℂ)).2.re) - t₀| ≤
            |t₀| * Real.exp (-6 * ε * (ctx (φ (m + N₀))).Δ (ch.b k.castSucc))) ∧
        (∀ {t₀ : ℝ}, |t₀| < Real.exp (ε * M_cut') →
          (F.sec (ks (φ (m + N₀)))).stepBound ((ctx (φ (m + N₀))).orb ((max (ctx (φ (m + N₀))).p (ch.b (Fin.last ch.K)) : ℕ) : ℤ)) <
            Real.exp (if ch.b (Fin.last ch.K) ≤ (ctx (φ (m + N₀))).p then (1 - 14 * ε) * (ctx (φ (m + N₀))).Δ (ctx (φ (m + N₀))).p
                      else (κ / 3) * M_cut') →
          t₀ = t_seq (φ (m + N₀)) →
          let z_end : ℕ := ch.b (Fin.last ch.K)
          (F.sec (ks (φ (m + N₀)))).sheet (orb' (φ (m + N₀)) (z_end : ℤ)) =
            (F.sec (ks (φ (m + N₀)))).sheet ((ctx (φ (m + N₀))).orb (z_end : ℤ)) ∧
          (F.sec (ks (φ (m + N₀)))).energy (orb' (φ (m + N₀)) (z_end : ℤ)) -
            (F.sec (ks (φ (m + N₀)))).energy ((ctx (φ (m + N₀))).orb (z_end : ℤ)) =
            (Z_arm (z_end : ℤ) (t₀ : ℂ)).2.re ∧
          (∃ m_z : ℤ, F.phaseLift (ks (φ (m + N₀))) (orb' (φ (m + N₀)) (z_end : ℤ)) + (m_z : ℝ) -
            F.phaseLift (ks (φ (m + N₀))) ((ctx (φ (m + N₀))).orb (z_end : ℤ)) =
            (Z_arm (z_end : ℤ) (t₀ : ℂ)).1.re) ∧
          deriv (Z_arm (z_end : ℤ)) (t₀ : ℂ) =
            cMatApp (cMatOfReal (transferMat (F.sec (ks (φ (m + N₀)))).returnDeriv (orb' (φ (m + N₀)))
              ((ctx (φ (m + N₀))).p : ℤ) (z_end : ℤ))) ((ctx (φ (m + N₀))).X₀_c (ctx (φ (m + N₀))).p)) := by
      intro m
      let idx := φ (m + N₀)
      obtain ⟨hΔp_idx, hΔ0_idx, _, _, _⟩ := hN₀ idx ((Nat.le_add_left N₀ m).trans (hφ.id_le _))
      have hΔp_cut : (ctx' idx).M_cut ≤ (ctx' idx).Δ (ctx' idx).p := by rw [hMcut'_eq idx]; change M_cut' ≤ (ctx idx).Δ (ctx idx).p; linarith
      have hblk' : HasArmBlockChain (ctx' idx).Δ (ctx' idx).T (ctx' idx).j (ctx' idx).p
          (b_end idx) (ctx' idx).κ (ctx' idx).M_cut :=
        (hblk idx).mono_cutoff ((hMcut_le_Mcut' idx).trans_eq (hMcut'_eq idx).symm)
      obtain ⟨ch, Z_arm, _, _, hseg, hstop, hregZ, hreZ, hstepZ, hdecZ, hbrZ, hmatZ⟩ :=
        arm_chain_holo_and_matched_vel (SD idx) (hB0 idx) (hB_step idx) (hB_avoid idx)
          (ctx' idx) hΔp_cut (hbj idx) hblk'
      have hΔ_stop : (ctx' idx).Δ (ch.b (Fin.last ch.K)) ≤ M_cut' + 1 := by
        rcases hstop with h1 | h2
        · rw [hMcut'_eq idx] at h1; linarith
        · have hlt := h2 (b_end idx) ⟨min_le_right _ _, le_max_right _ _⟩
          have hb_eq : (ctx' idx).Δ (b_end idx) = (ctx idx).H (base idx + 0) - (ctx idx).u := by
            dsimp only [ArmBlockCtx.Δ, ctx', ArmBlockCtx.withCutoff, b_end, base]; cases isLeft <;> simp
          rw [hb_eq] at hlt; linarith
      rw [hε'_eq idx, hMcut'_eq idx] at hregZ hreZ hstepZ hdecZ hbrZ hmatZ
      refine ⟨ch, Z_arm, hseg, hΔ_stop, hregZ, hreZ, hstepZ, ?_, hbrZ, ?_⟩
      · intro i hi t ht
        have h := hdecZ i hi t ht; rw [show (ctx' idx).κ = κ from hκ_eq idx] at h; exact h
      · intro t₀ ht₀ hst ht0_eq
        rw [ht0_eq] at ht₀ ⊢
        rw [show (ctx' idx).κ = κ from hκ_eq idx] at hmatZ
        exact hmatZ ht₀ hst (horb' idx) (hnotB idx) (hanc idx)
    choose ch_s Z_s hseg_s hΔz_s hreg_s hre_s hstep_s hdecay_s hbr_s hmat_s using hchain_ex
    -- Pigeonhole to fix `d_end = r_star` along `ψ₁`
    let d_end (m : ℕ) : ℕ :=
      if isLeft then (ch_s m).b (Fin.last (ch_s m).K)
      else (ctx (φ (m + N₀))).j - (ch_s m).b (Fin.last (ch_s m).K)
    have hd_end_le : ∀ m, d_end m ≤ R_of (M_cut' + 1) := fun m => by
      let idx := φ (m + N₀)
      obtain ⟨_, _, _, hp_big, hjp_big⟩ := hN₀ idx ((Nat.le_add_left N₀ m).trans (hφ.id_le _))
      let z := (ch_s m).b (Fin.last (ch_s m).K)
      have hmin_le := hdist_of_Δ idx z (M_cut' + 1) ((ch_s m).b_le_j _) (hΔz_s m)
      have hseg_m := hseg_s m
      dsimp only [inSeg, b_end, d_end, ctx', ArmBlockCtx.withCutoff, idx, z] at hseg_m hp_big hjp_big hmin_le ⊢
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hseg_m ⊢
        have hlt : (ctx (φ (m + N₀))).j - (ch_s m).b (Fin.last (ch_s m).K) ≤ (ch_s m).b (Fin.last (ch_s m).K) := by
          have := (ctx (φ (m + N₀))).hpj; omega
        rwa [min_eq_right hlt] at hmin_le
      · simp only [↓reduceIte] at hseg_m ⊢
        have hlt : (ch_s m).b (Fin.last (ch_s m).K) ≤ (ctx (φ (m + N₀))).j - (ch_s m).b (Fin.last (ch_s m).K) := by omega
        rwa [min_eq_left hlt] at hmin_le
    obtain ⟨ψ₁, r_star, hψ₁_mono, _, hψ₁_eq⟩ := exists_subseq_const_of_le hd_end_le
    let idx₁ (n : ℕ) : ℕ := φ (ψ₁ n + N₀)
    have hidx₁_mono : StrictMono idx₁ := hφ.comp (fun a b hab => Nat.add_lt_add_right (hψ₁_mono hab) N₀)
    let idxAt (n r : ℕ) : ℕ := if isLeft then r else (ctx (idx₁ n)).j - r
    have hz_eq₁ : ∀ n, (ch_s (ψ₁ n)).b (Fin.last (ch_s (ψ₁ n)).K) = idxAt n r_star := fun n => by
      have heq := hψ₁_eq n; dsimp only [d_end] at heq
      have hzj := (ch_s (ψ₁ n)).b_le_j (Fin.last (ch_s (ψ₁ n)).K)
      dsimp only [idxAt, idx₁, ctx', ArmBlockCtx.withCutoff] at hzj ⊢; cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢; omega
      · simpa only [↓reduceIte] using heq
    -- Apply Montel compactness (`holo_pair_family_subseq_tendsto`) on `ball 0 (2 * R_hol)`
    let N_of_r : { r : ℕ // r_star ≤ r } → ℕ := fun r =>
      (Filter.eventually_atTop.mp (((hp_top.comp hidx₁_mono.tendsto_atTop).eventually_ge_atTop (r.val + 1)).and
        ((hjp_top.comp hidx₁_mono.tendsto_atTop).eventually_ge_atTop (r.val + 1)))).choose
    have hN_of_r : ∀ r : { r : ℕ // r_star ≤ r }, ∀ n ≥ N_of_r r,
        r.val + 1 ≤ (ctx (idx₁ n)).p ∧ r.val + 1 ≤ (ctx (idx₁ n)).j - (ctx (idx₁ n)).p := fun r =>
      (Filter.eventually_atTop.mp (((hp_top.comp hidx₁_mono.tendsto_atTop).eventually_ge_atTop (r.val + 1)).and
        ((hjp_top.comp hidx₁_mono.tendsto_atTop).eventually_ge_atTop (r.val + 1)))).choose_spec
    let f_fam (r : { r : ℕ // r_star ≤ r }) (n : ℕ) (t : ℂ) : ℂ × ℂ := Z_s (ψ₁ n) (idxAt n r.val : ℤ) t
    have hdiff_fam : ∀ r : { r : ℕ // r_star ≤ r }, ∀ n ≥ N_of_r r,
        DifferentiableOn ℂ (f_fam r n) (ball 0 (2 * R_hol)) := fun r n _ =>
      (hreg_s (ψ₁ n) (idxAt n r.val : ℤ)).2.mono (ball_subset_ball (by linarith))
    have hbdd_fam : ∀ r : { r : ℕ // r_star ≤ r }, ∀ n ≥ N_of_r r, ∀ t ∈ closedBall (0 : ℂ) R_hol,
        cNorm (f_fam r n t) ≤ R_hol := fun r n hn t ht => by
      have ht_b : t ∈ ball (0 : ℂ) (Real.exp (ε * M_cut')) := by
        rw [mem_ball, dist_zero_right]; rw [mem_closedBall, dist_zero_right] at ht; linarith
      obtain ⟨hp1, hjp1⟩ := hN_of_r r n hn
      have hin : inSeg (ctx' (idx₁ n)).p ((ch_s (ψ₁ n)).b (Fin.last (ch_s (ψ₁ n)).K)) (idxAt n r.val) := by
        rw [hz_eq₁ n]; dsimp only [inSeg, idxAt, ctx', ArmBlockCtx.withCutoff]
        cases isLeft <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      have h1 := hdecay_s (ψ₁ n) (idxAt n r.val) hin t ht_b
      have hnorm_t : ‖t‖ ≤ R_hol := by simpa only [mem_closedBall, dist_zero_right] using ht
      have hexp_le1 : Real.exp (-(κ / 2) * max M_cut' ((ctx (idx₁ n)).Δ (idxAt n r.val) / 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hM_nn : 0 ≤ M_cut' := by linarith [(ctx' 0).M_cut_ge_two, hMcut'_eq 0]
        nlinarith [le_max_left M_cut' ((ctx (idx₁ n)).Δ (idxAt n r.val) / 2)]
      exact h1.trans ((mul_le_mul hnorm_t hexp_le1 (Real.exp_pos _).le hR_hol_pos.le).trans_eq (mul_one _))
    obtain ⟨ψ₂, g_lim, hψ₂_mono, hg_diff, hg_unif, hdg_unif⟩ :=
      holo_pair_family_subseq_tendsto hR_hol_pos hR_hol_pos.le N_of_r hdiff_fam hbdd_fam
    let ψ (n : ℕ) : ℕ := ψ₁ (ψ₂ n) + N₀
    have hψ_mono : StrictMono ψ := fun a b hab => Nat.add_lt_add_right ((hψ₁_mono.comp hψ₂_mono) hab) N₀
    let idx₂ (n : ℕ) : ℕ := φ (ψ n)
    have hidx₂_mono : StrictMono idx₂ := hφ.comp hψ_mono
    -- Identify `g_lim r t₀` with `C_curv.Γ r t₀` for every real `|t₀| < R_hol / 2` via `arm_holo_limit_eq_canon`!
    have hg_ident : ∀ t₀ : ℝ, |t₀| < R_hol / 2 → ∀ r : { r : ℕ // r_star ≤ r },
        ((g_lim r (t₀ : ℂ)).1.re, (g_lim r (t₀ : ℂ)).2.re) =
          matApp (limInwardFrame isLeft s₀)
            (C_curv.Γ (r.val : ℤ) t₀ - inwardBaseLift hDp hDm isLeft w z₀ (r.val : ℤ)) := fun t₀ ht₀ => by
      have ht₀_cb : (t₀ : ℂ) ∈ closedBall (0 : ℂ) (R_hol / 2) := by
        rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀.le
      have ht₀_dom : |t₀| < Real.exp (ε * M_cut') := by linarith
      exact arm_holo_limit_eq_canon hDp hDm hC
        (fun n => hks_pos (idx₂ n)) (hks_lim.comp hidx₂_mono.tendsto_atTop)
        (hDp_lim.comp hidx₂_mono.tendsto_atTop) (hDm_lim.comp hidx₂_mono.tendsto_atTop)
        (fun n => SD (idx₂ n)) isLeft (fun n => ctx' (idx₂ n))
        (fun n => hCB_eq (idx₂ n)) (fun n => hκ_eq (idx₂ n))
        (hp_top.comp hidx₂_mono.tendsto_atTop) (hjp_top.comp hidx₂_mono.tendsto_atTop)
        (hΔp_top.comp hidx₂_mono.tendsto_atTop) hw u_lim hz₀ hreg hXE C_curv
        (fun i => (hfast i).comp hidx₂_mono.tendsto_atTop)
        (fun i => (hH_lim i).comp hidx₂_mono.tendsto_atTop)
        (fun i => (he_lim i).comp hidx₂_mono.tendsto_atTop)
        (fun n => ch_s (ψ₁ (ψ₂ n))) (fun n => Z_s (ψ₁ (ψ₂ n)))
        (fun n => hz_eq₁ (ψ₂ n)) (fun n => hseg_s (ψ₁ (ψ₂ n))) (fun n => hΔz_s (ψ₁ (ψ₂ n)))
        (fun n i => hre_s (ψ₁ (ψ₂ n)) t₀ ht₀_dom i)
        (fun n i hi1 hi2 => hstep_s (ψ₁ (ψ₂ n)) i hi1 hi2 (t₀ : ℂ)
          (by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀_dom))
        (fun n i hi => by
          have h := hdecay_s (ψ₁ (ψ₂ n)) i hi (t₀ : ℂ)
            (by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀_dom)
          rwa [Complex.norm_real, Real.norm_eq_abs] at h)
        (fun n k => hbr_s (ψ₁ (ψ₂ n)) k t₀ ht₀_dom)
        (fun r => (hg_unif r).tendsto_at ht₀_cb)
    -- Differentiate `hg_ident` at `τ` using `real_deriv_eq_re_complex_deriv`
    have hτ_lt : |τ| < R_hol / 2 := by dsimp only [R_hol]; linarith [abs_nonneg τ]
    have hdg_τ : ((deriv (g_lim ⟨r_star, le_rfl⟩) (τ : ℂ)).1.re, (deriv (g_lim ⟨r_star, le_rfl⟩) (τ : ℂ)).2.re) =
        matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ (r_star : ℤ)) τ) := by
      rw [← real_deriv_eq_re_complex_deriv (hg_diff ⟨r_star, le_rfl⟩) (by linarith)]
      have heq_nhds : (fun t : ℝ => ((g_lim ⟨r_star, le_rfl⟩ (t : ℂ)).1.re, (g_lim ⟨r_star, le_rfl⟩ (t : ℂ)).2.re)) =ᶠ[𝓝 τ]
          fun t : ℝ => matApp (limInwardFrame isLeft s₀)
            (C_curv.Γ (r_star : ℤ) t - inwardBaseLift hDp hDm isLeft w z₀ (r_star : ℤ)) :=
        Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [neg_abs_le τ]) (by linarith [le_abs_self τ]))
          fun t ht => hg_ident t (abs_lt.mpr ht) ⟨r_star, le_rfl⟩
      rw [heq_nhds.deriv_eq]
      have hC_at : HasDerivAt (C_curv.Γ (r_star : ℤ)) (deriv (C_curv.Γ (r_star : ℤ)) τ) τ :=
        ((C_curv.analytic (r_star : ℤ) τ (mem_univ _)).differentiableAt).hasDerivAt
      have hsub_at : HasDerivAt (fun t => C_curv.Γ (r_star : ℤ) t - inwardBaseLift hDp hDm isLeft w z₀ (r_star : ℤ))
          (deriv (C_curv.Γ (r_star : ℤ)) τ) τ := hC_at.sub_const _
      let M := limInwardFrame isLeft s₀
      have h1 : HasDerivAt (fun t => (C_curv.Γ (r_star : ℤ) t - inwardBaseLift hDp hDm isLeft w z₀ (r_star : ℤ)).1)
          (deriv (C_curv.Γ (r_star : ℤ)) τ).1 τ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hsub_at
      have h2 : HasDerivAt (fun t => (C_curv.Γ (r_star : ℤ) t - inwardBaseLift hDp hDm isLeft w z₀ (r_star : ℤ)).2)
          (deriv (C_curv.Γ (r_star : ℤ)) τ).2 τ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hsub_at
      exact (((h1.const_mul (M 0 0)).add (h2.const_mul (M 0 1))).prodMk
        ((h1.const_mul (M 1 0)).add (h2.const_mul (M 1 1)))).deriv
    -- Evaluate `f_fam r_star` and its derivative at `t_seq (idx₂ n) → τ`, match with `orb'` at `r_star`
    have ht_ev_cb : ∀ᶠ n in atTop, (t_seq (idx₂ n) : ℂ) ∈ closedBall (0 : ℂ) (R_hol / 2) := by
      have h1 := (ht_lim.comp hidx₂_mono.tendsto_atTop).eventually
        (Ioo_mem_nhds (by linarith [neg_abs_le τ] : -(R_hol / 2) < τ) (by linarith [le_abs_self τ] : τ < R_hol / 2))
      exact h1.mono fun n hn => by
        rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.mpr hn).le
    have hf_τ : Tendsto (fun n => f_fam ⟨r_star, le_rfl⟩ (ψ₂ n) (t_seq (idx₂ n) : ℂ)) atTop
        (𝓝 (g_lim ⟨r_star, le_rfl⟩ (τ : ℂ))) :=
      tendsto_eval_of_tendstoUniformlyOn (hg_unif ⟨r_star, le_rfl⟩)
        ((hg_diff ⟨r_star, le_rfl⟩).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith)))
        ht_ev_cb (Complex.continuous_ofReal.tendsto _ |>.comp (ht_lim.comp hidx₂_mono.tendsto_atTop))
    have hdf_τ : Tendsto (fun n => deriv (f_fam ⟨r_star, le_rfl⟩ (ψ₂ n)) (t_seq (idx₂ n) : ℂ)) atTop
        (𝓝 (deriv (g_lim ⟨r_star, le_rfl⟩) (τ : ℂ))) :=
      tendsto_eval_of_tendstoUniformlyOn (hdg_unif ⟨r_star, le_rfl⟩)
        (((hg_diff ⟨r_star, le_rfl⟩).deriv isOpen_ball).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith)))
        ht_ev_cb (Complex.continuous_ofReal.tendsto _ |>.comp (ht_lim.comp hidx₂_mono.tendsto_atTop))
    have hr0_cast_ev : ∀ᶠ n in atTop,
        ((idxAt (ψ₂ n) r_star : ℕ) : ℤ) = base (idx₂ n) + (if isLeft then (r_star : ℤ) else -(r_star : ℤ)) :=
      (hψ₂_mono.tendsto_atTop.eventually_ge_atTop (N_of_r ⟨r_star, le_rfl⟩)).mono fun n hn => by
        obtain ⟨hp1, hjp1⟩ := hN_of_r ⟨r_star, le_rfl⟩ (ψ₂ n) hn
        dsimp only [idxAt, base, idx₂, idx₁, ψ] at hp1 hjp1 ⊢; cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte, zero_add]
    have hstep_max_ev : ∀ᶠ n in atTop,
        (F.sec (ks (idx₂ n))).stepBound ((ctx (idx₂ n)).orb ((max (ctx (idx₂ n)).p (idxAt (ψ₂ n) r_star) : ℕ) : ℤ)) <
          Real.exp (if idxAt (ψ₂ n) r_star ≤ (ctx (idx₂ n)).p then (1 - 14 * ε) * (ctx (idx₂ n)).Δ (ctx (idx₂ n)).p
                    else (κ / 3) * M_cut') := by
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hψ₂_mono.tendsto_atTop.eventually_ge_atTop (N_of_r ⟨r_star, le_rfl⟩))
      cases isLeft
      · have hsb_lim : Tendsto (fun n => (F.sec (ks (idx₂ n))).stepBound
            ((ctx (idx₂ n)).orb (base (idx₂ n) + -(r_star : ℤ)))) atTop
            (𝓝 (C₁ * (1 + |s₀|⁻¹ + |s₀|⁻¹))) := by
          have hs_lim1 : Tendsto (fun n => (F.sec (ks (idx₂ n))).action (h_mult (ks (idx₂ n)))
              ((ctx (idx₂ n)).orb (base (idx₂ n) + -(r_star : ℤ)))) atTop (𝓝 s₀) := by
            have h1 := (continuous_fst.tendsto _).comp ((hfast (-(r_star : ℤ))).comp hidx₂_mono.tendsto_atTop)
            rwa [limX_fst_eq hw] at h1
          have hs_lim2 : Tendsto (fun n => (F.sec (ks (idx₂ n))).action (h_mult (ks (idx₂ n)))
              ((F.sec (ks (idx₂ n))).returnMap ((ctx (idx₂ n)).orb (base (idx₂ n) + -(r_star : ℤ))))) atTop (𝓝 s₀) := by
            have h1 := (continuous_fst.tendsto _).comp ((hfast (-(r_star : ℤ) + 1)).comp hidx₂_mono.tendsto_atTop)
            rw [limX_fst_eq hw] at h1
            exact h1.congr fun n => by
              dsimp only [Function.comp_apply, fastLiftOf]
              rw [show base (idx₂ n) + (-(r_star : ℤ) + 1) = (base (idx₂ n) + -(r_star : ℤ)) + 1 by ring,
                ((ctx (idx₂ n)).hcons.2 _).2.2.1]
          have hinv_cont : ContinuousAt (fun x : ℝ => |x|⁻¹) s₀ :=
            continuous_abs.continuousAt.inv₀ (abs_ne_zero.mpr hs0)
          exact ((tendsto_const_nhds (x := C₁)).mul
            (((tendsto_const_nhds (x := (1 : ℝ))).add (hinv_cont.tendsto.comp hs_lim1)).add
              (hinv_cont.tendsto.comp hs_lim2))).congr fun n =>
            ((SD (idx₂ n)).stepBound_good _ ((ctx (idx₂ n)).hcons.2 _).1).2.2.symm
        obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
          (hsb_lim.eventually (Iio_mem_nhds (lt_of_le_of_lt
            (by linarith [le_max_right (1 : ℝ) (C₁ * (1 + |s₀|⁻¹ + |s₀|⁻¹) + 1)] : C₁ * (1 + |s₀|⁻¹ + |s₀|⁻¹) ≤ B_lim) hB_lim_lt)))
        filter_upwards [hr0_cast_ev, Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn => hn⟩] with n hc hn
        obtain ⟨hp1, hjp1⟩ := hN_of_r ⟨r_star, le_rfl⟩ (ψ₂ n) (hN₁ n (le_trans (le_max_left _ _) hn))
        have hnot_le : ¬ idxAt (ψ₂ n) r_star ≤ (ctx (idx₂ n)).p := by
          dsimp only [idxAt, idx₂, idx₁, ψ] at hp1 hjp1 ⊢; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        have hmax_eq : max (ctx (idx₂ n)).p (idxAt (ψ₂ n) r_star) = idxAt (ψ₂ n) r_star := max_eq_right (by omega)
        simp only [hnot_le, ↓reduceIte, hmax_eq]; simp only [Bool.false_eq_true, ↓reduceIte] at hc
        rw [hc]; exact hN₂ n (le_trans (le_max_right _ _) hn)
      · refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
        obtain ⟨hp1, _⟩ := hN_of_r ⟨r_star, le_rfl⟩ (ψ₂ n) (hN₁ n hn)
        have hle : idxAt (ψ₂ n) r_star ≤ (ctx (idx₂ n)).p := by
          dsimp only [idxAt, idx₂, idx₁, ψ] at hp1 ⊢; simp only [↓reduceIte]; omega
        have hmax_eq : max (ctx (idx₂ n)).p (idxAt (ψ₂ n) r_star) = (ctx (idx₂ n)).p := max_eq_left hle
        simp only [hle, ↓reduceIte, hmax_eq]
        exact (hN₀ (idx₂ n) ((Nat.le_add_left N₀ _).trans (hφ.id_le _))).2.2.1
    have hmatch_ev : ∀ᶠ n in atTop,
        (F.sec (ks (idx₂ n))).sheet (orb' (idx₂ n) (idxAt (ψ₂ n) r_star : ℤ)) =
          (F.sec (ks (idx₂ n))).sheet ((ctx (idx₂ n)).orb (idxAt (ψ₂ n) r_star : ℤ)) ∧
        (F.sec (ks (idx₂ n))).energy (orb' (idx₂ n) (idxAt (ψ₂ n) r_star : ℤ)) -
          (F.sec (ks (idx₂ n))).energy ((ctx (idx₂ n)).orb (idxAt (ψ₂ n) r_star : ℤ)) =
          (f_fam ⟨r_star, le_rfl⟩ (ψ₂ n) (t_seq (idx₂ n) : ℂ)).2.re ∧
        (∃ m_z : ℤ, F.phaseLift (ks (idx₂ n)) (orb' (idx₂ n) (idxAt (ψ₂ n) r_star : ℤ)) + (m_z : ℝ) -
          F.phaseLift (ks (idx₂ n)) ((ctx (idx₂ n)).orb (idxAt (ψ₂ n) r_star : ℤ)) =
          (f_fam ⟨r_star, le_rfl⟩ (ψ₂ n) (t_seq (idx₂ n) : ℂ)).1.re) ∧
        deriv (f_fam ⟨r_star, le_rfl⟩ (ψ₂ n)) (t_seq (idx₂ n) : ℂ) =
          cMatApp (cMatOfReal (transferMat (F.sec (ks (idx₂ n))).returnDeriv (orb' (idx₂ n))
            ((ctx (idx₂ n)).p : ℤ) (idxAt (ψ₂ n) r_star : ℤ))) ((ctx (idx₂ n)).X₀_c (ctx (idx₂ n)).p) := by
      filter_upwards [ht_ev_cb, hstep_max_ev] with n htc hst
      have ht_dom : |t_seq (idx₂ n)| < Real.exp (ε * M_cut') := by
        rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at htc; linarith
      have hm := hmat_s (ψ₁ (ψ₂ n)) ht_dom (by rw [hz_eq₁ (ψ₂ n)]; exact hst) rfl
      rw [hz_eq₁ (ψ₂ n)] at hm; exact hm
    -- Apply `real_displaced_fastLift_tendsto` at `r₀` and propagate via `fastLift_orbit_tendsto_all`!
    let r₀ : ℤ := if isLeft then (r_star : ℤ) else -(r_star : ℤ)
    obtain ⟨q₀, hq₀⟩ := QuotientAddGroup.mk_surjective (limX w r₀).2.2.1
    obtain ⟨p₀, hp₀⟩ := QuotientAddGroup.mk_surjective (limX w r₀).2.2.2
    have hqp₀ : ((q₀ : RadianCircle), (p₀ : RadianCircle)) = (limX w r₀).2.2 := Prod.ext hq₀ hp₀
    have hlimX_r0_eq : limX w r₀ = (s₀, (limX w r₀).2.1, (q₀ : RadianCircle), (p₀ : RadianCircle)) :=
      Prod.ext (limX_fst_eq hw r₀) (Prod.ext rfl hqp₀.symm)
    let m_int (n : ℕ) : ℤ := by
      classical
      exact if h : ∃ m_z : ℤ, F.phaseLift (ks (idx₂ n)) (orb' (idx₂ n) (base (idx₂ n) + r₀)) + (m_z : ℝ) -
          F.phaseLift (ks (idx₂ n)) ((ctx (idx₂ n)).orb (base (idx₂ n) + r₀)) =
          (f_fam ⟨r_star, le_rfl⟩ (ψ₂ n) (t_seq (idx₂ n) : ℂ)).1.re then h.choose else 0
    have hdisp_r0 := real_displaced_fastLift_tendsto (fun n => hks_pos (idx₂ n))
      (hks_lim.comp hidx₂_mono.tendsto_atTop) (hh_lim.comp hidx₂_mono.tendsto_atTop)
      (hDp_lim.comp hidx₂_mono.tendsto_atTop) (hDm_lim.comp hidx₂_mono.tendsto_atTop)
      (fun n => SD (idx₂ n)) (zs := fun n => (ctx (idx₂ n)).orb (base (idx₂ n) + r₀))
      (zs' := fun n => orb' (idx₂ n) (base (idx₂ n) + r₀)) (m_int := m_int)
      (u := (g_lim ⟨r_star, le_rfl⟩ (τ : ℂ)).1.re) (v := (g_lim ⟨r_star, le_rfl⟩ (τ : ℂ)).2.re)
      hs0 hs0_le (fun n => (horb' (idx₂ n) _).1)
      (hlimX_r0_eq ▸ ((hfast r₀).comp hidx₂_mono.tendsto_atTop))
      (by filter_upwards [hmatch_ev, hr0_cast_ev] with n hm hc; rw [← hc]; exact hm.1)
      (by
        refine ((Complex.continuous_re.comp continuous_fst).tendsto _ |>.comp hf_τ).congr' ?_
        filter_upwards [hmatch_ev, hr0_cast_ev] with n hm hc
        have hex : ∃ m_z : ℤ, F.phaseLift (ks (idx₂ n)) (orb' (idx₂ n) (base (idx₂ n) + r₀)) + (m_z : ℝ) -
            F.phaseLift (ks (idx₂ n)) ((ctx (idx₂ n)).orb (base (idx₂ n) + r₀)) =
            (f_fam ⟨r_star, le_rfl⟩ (ψ₂ n) (t_seq (idx₂ n) : ℂ)).1.re := by rw [← hc]; exact hm.2.2.1
        dsimp only [Function.comp_apply, m_int]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.symm)
      (by
        refine ((Complex.continuous_re.comp continuous_snd).tendsto _ |>.comp hf_τ).congr' ?_
        filter_upwards [hmatch_ev, hr0_cast_ev] with n hm hc
        dsimp only [Function.comp_apply]; rw [← hc]; exact hm.2.1.symm)
    have hx'_r0_eq : (s₀, (limX w r₀).2.1,
        ((q₀ + (matApp (actionFrame s₀)⁻¹ ((g_lim ⟨r_star, le_rfl⟩ (τ : ℂ)).1.re,
          (g_lim ⟨r_star, le_rfl⟩ (τ : ℂ)).2.re)).1 : ℝ) : RadianCircle),
        ((p₀ + (matApp (actionFrame s₀)⁻¹ ((g_lim ⟨r_star, le_rfl⟩ (τ : ℂ)).1.re,
          (g_lim ⟨r_star, le_rfl⟩ (τ : ℂ)).2.re)).2 : ℝ) : RadianCircle)) = x' r₀ := by
      rw [hg_ident τ hτ_lt ⟨r_star, le_rfl⟩]; exact (hcanon.2.2.1 r_star q₀ p₀ hqp₀).symm
    dsimp only at hdisp_r0; rw [hx'_r0_eq] at hdisp_r0
    have hall_orb := fastLift_orbit_tendsto_all (fun n => hks_pos (idx₂ n))
      (hks_lim.comp hidx₂_mono.tendsto_atTop) (hh_lim.comp hidx₂_mono.tendsto_atTop)
      (hDp_lim.comp hidx₂_mono.tendsto_atTop) (hDm_lim.comp hidx₂_mono.tendsto_atTop)
      (fun n => SD (idx₂ n)) (orb' := fun n => orb' (idx₂ n)) (base := fun n => base (idx₂ n))
      (x' := x') (r₀ := r₀) (by rw [hcanon.1]; exact hs0) (by rw [hcanon.1]; exact hs0_le)
      hcanon.2.1 (fun n => horb' (idx₂ n)) hdisp_r0.1
    have hvel_r0 : Tendsto (fun n => matApp (transferMat (F.sec (ks (idx₂ n))).returnDeriv (orb' (idx₂ n))
        ((ctx (idx₂ n)).p : ℤ) (base (idx₂ n) + r₀)) ((ctx (idx₂ n)).X₀ (ctx (idx₂ n)).p)) atTop
        (𝓝 (matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ (r_star : ℤ)) τ))) := by
      have h1 : Tendsto (fun n =>
          ((deriv (f_fam ⟨r_star, le_rfl⟩ (ψ₂ n)) (t_seq (idx₂ n) : ℂ)).1.re,
           (deriv (f_fam ⟨r_star, le_rfl⟩ (ψ₂ n)) (t_seq (idx₂ n) : ℂ)).2.re)) atTop
          (𝓝 (matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ (r_star : ℤ)) τ))) := by
        rw [← hdg_τ]
        exact ((Complex.continuous_re.comp continuous_fst).prodMk (Complex.continuous_re.comp continuous_snd)).tendsto _ |>.comp hdf_τ
      refine h1.congr' ?_
      filter_upwards [hmatch_ev, hr0_cast_ev] with n hm hc
      rw [hm.2.2.2, hc]
      ext <;> simp [cMatApp, cMatOfReal, ArmBlockCtx.X₀_c, matApp, r₀]
    refine ⟨ψ, hψ_mono, fun i => ⟨(hall_orb i).1, (hall_orb i).2, ?_⟩⟩
    have htr_lim := tendsto_transferMat_of_returnDeriv (fun n => SD (idx₂ n))
      (fun n k => (horb' (idx₂ n) k).1) hdet_x' (fun k => (hall_orb k).2) r₀ i
    have hmat_cont : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => matApp p.1 p.2) :=
      ((continuous_apply_apply (0 : Fin 2) 0 |>.comp continuous_fst).mul (continuous_fst.comp continuous_snd) |>.add
        ((continuous_apply_apply (0 : Fin 2) 1 |>.comp continuous_fst).mul (continuous_snd.comp continuous_snd))).prodMk
      ((continuous_apply_apply (1 : Fin 2) 0 |>.comp continuous_fst).mul (continuous_fst.comp continuous_snd) |>.add
        ((continuous_apply_apply (1 : Fin 2) 1 |>.comp continuous_fst).mul (continuous_snd.comp continuous_snd)))
    have hprod_lim := (hmat_cont.tendsto _).comp (htr_lim.prodMk_nhds hvel_r0)
    rw [hcanon.2.2.2 r_star i] at hprod_lim
    refine hprod_lim.congr fun n => ?_
    have hdet_n : ∀ k : ℤ, ((F.sec (ks (idx₂ n))).returnDeriv (orb' (idx₂ n) k)).det = 1 :=
      fun k => ((SD (idx₂ n)).good_germs _ (horb' (idx₂ n) k).1).2.2.2.2.1
    change sl2MatApp _ (sl2MatApp _ _) = sl2MatApp _ _
    rw [← sl2MatApp_mul, transferMat_mul_of_det_one hdet_n ((ctx (idx₂ n)).p : ℤ) (base (idx₂ n) + r₀) (base (idx₂ n) + i)]
  intro i
  refine ⟨tendsto_of_subseq_subseq_top (fun φ hφ => let ⟨ψ, hψ, h⟩ := hsub_all φ hφ; ⟨ψ, hψ, (h i).1⟩),
    tendsto_of_subseq_subseq_top (fun φ hφ => let ⟨ψ, hψ, h⟩ := hsub_all φ hφ; ⟨ψ, hψ, (h i).2.1⟩),
    tendsto_of_subseq_subseq_top (fun φ hφ => let ⟨ψ, hψ, h⟩ := hsub_all φ hφ; ⟨ψ, hψ, (h i).2.2⟩)⟩

end

end SmallParameterStandardMap.TwoPeak.R18
