module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b2b1a_DecayBootstrap
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b2b1b_ArmChainPackage
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b2b2a_InwardStepOne

@[expose] public section

/-!
# `R18` Step 7b1b4b2b2b: Montel Limit Identification with `CanonicalStableCurve` (`R07` L111–113)

Exports `arm_holo_limit_eq_canon`: given a sequence of cutoff-inflated `ArmBlockCtx` with a fixed
terminal inward distance `r_star`, greedy large-block chains `ch_s`, holomorphic arm curves `Z_s`,
and a pointwise limit `g_lim r t₀` at a real parameter `t₀`, proves via `inward_centered_step_one`,
`scheduleOrbit_det2_limit_of_exp_decay`, one-level boundary pigeonhole (`block_depth_sandwich`),
and `canonicalStableCurve_orbit_unique` that
`((g_lim r t₀).1.re, (g_lim r t₀).2.re) = matApp (limInwardFrame isLeft s₀) (C_curv.Γ r t₀ - z_inw r)`
for every `r ≥ r_star`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma chain_b_mono_inc {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} (ch : ArmBlockCtx.LargeBlockChain ctx)
    (hinc : ∀ k : Fin ch.K, ch.b k.castSucc ≤ ch.b k.succ)
    {a b_i : Fin (ch.K + 1)} (hab : a ≤ b_i) : ch.b a ≤ ch.b b_i := by
  have hstep : ∀ d : ℕ, ∀ (x : Fin (ch.K + 1)) (hxd : x.val + d ≤ ch.K),
      ch.b x ≤ ch.b ⟨x.val + d, Nat.lt_succ_of_le hxd⟩ := fun d => by
    induction d with
    | zero => intro x _; exact le_rfl
    | succ s ih => intro x hxs; exact (ih x (by omega)).trans (hinc ⟨x.val + s, by omega⟩)
  have h := hstep (b_i.val - a.val) a (by omega)
  have heq : (⟨a.val + (b_i.val - a.val), Nat.lt_succ_of_le (by omega)⟩ : Fin (ch.K + 1)) = b_i :=
    Fin.ext (by dsimp only; omega)
  rwa [heq] at h

private lemma chain_b_mono_dec {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} (ch : ArmBlockCtx.LargeBlockChain ctx)
    (hdec : ∀ k : Fin ch.K, ch.b k.succ ≤ ch.b k.castSucc)
    {a b_i : Fin (ch.K + 1)} (hab : a ≤ b_i) : ch.b b_i ≤ ch.b a := by
  have hstep : ∀ d : ℕ, ∀ (x : Fin (ch.K + 1)) (hxd : x.val + d ≤ ch.K),
      ch.b ⟨x.val + d, Nat.lt_succ_of_le hxd⟩ ≤ ch.b x := fun d => by
    induction d with
    | zero => intro x _; exact le_rfl
    | succ s ih => intro x hxs; exact (hdec ⟨x.val + s, by omega⟩).trans (ih x (by omega))
  have h := hstep (b_i.val - a.val) a (by omega)
  have heq : (⟨a.val + (b_i.val - a.val), Nat.lt_succ_of_le (by omega)⟩ : Fin (ch.K + 1)) = b_i :=
    Fin.ext (by dsimp only; omega)
  rwa [heq] at h

private lemma arm_holo_bracket_eq_t0 {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    (isLeft : Bool) (ctx : ∀ n, ArmBlockCtx (SD n))
    {κ M_cut' : ℝ} (hκ_eq : ∀ n, (ctx n).κ = κ) (hκ_pos : 0 < κ) (hε_pos : 0 < armPropEps κ)
    (hp_top : Tendsto (fun n => (ctx n).p) atTop atTop)
    (hjp_top : Tendsto (fun n => (ctx n).j - (ctx n).p) atTop atTop)
    (hΔp_top : Tendsto (fun n => (ctx n).Δ (ctx n).p) atTop atTop)
    {w : KLimPath} (u_lim : ℝ)
    (hH_lim : ∀ i : ℤ, Tendsto (fun n =>
      (ctx n).H ((if isLeft then 0 else ((ctx n).j : ℤ)) + i) - (ctx n).u) atTop
      (𝓝 (limH D_plus D_minus C₁ w i - u_lim)))
    (he_lim : ∀ i : ℤ, Tendsto (fun n =>
      (ctx n).e ((if isLeft then 0 else ((ctx n).j : ℤ)) + i)) atTop (𝓝 (limE w i)))
    {r_star : ℕ}
    (ch_s : ∀ n, ArmBlockCtx.LargeBlockChain (ctx n))
    (Z_s : ℕ → ℤ → ℂ → ℂ × ℂ)
    (hz_eq : ∀ n, (ch_s n).b (Fin.last (ch_s n).K) = if isLeft then r_star else (ctx n).j - r_star)
    (hseg_s : ∀ n, inSeg (ctx n).p (if isLeft then 0 else (ctx n).j) ((ch_s n).b (Fin.last (ch_s n).K)))
    (hΔz_s : ∀ n, (ctx n).Δ ((ch_s n).b (Fin.last (ch_s n).K)) ≤ M_cut' + 1)
    {t₀ : ℝ}
    (hbr_s : ∀ n (k : Fin (ch_s n).K),
      |det2 ((ctx n).E ((ch_s n).b k.succ))
          ((Z_s n ((ch_s n).b k.succ : ℤ) (t₀ : ℂ)).1.re,
           (Z_s n ((ch_s n).b k.succ : ℤ) (t₀ : ℂ)).2.re) - t₀| ≤
        |t₀| * Real.exp (-6 * armPropEps κ * (ctx n).Δ ((ch_s n).b k.castSucc)))
    {g_lim : { r : ℕ // r_star ≤ r } → ℂ × ℂ}
    (hg_pt : ∀ r : { r : ℕ // r_star ≤ r },
      Tendsto (fun n => Z_s n ((if isLeft then r.val else (ctx n).j - r.val : ℕ) : ℤ) (t₀ : ℂ))
        atTop (𝓝 (g_lim r)))
    {R_of : ℝ → ℕ}
    (hdist_of_Δ : ∀ n (i : ℕ) (M : ℝ), i ≤ (ctx n).j → (ctx n).Δ i ≤ M →
      min i ((ctx n).j - i) ≤ R_of M)
    {L_br : ℝ} {brSeq : ℕ → ℝ}
    (hL_br : Tendsto brSeq atTop (𝓝 L_br))
    (hbr_eq_phys : ∀ r : { r : ℕ // r_star ≤ r },
      brSeq r.val =
        det2 (Real.exp (limH D_plus D_minus C₁ w (if isLeft then (r.val : ℤ) else -(r.val : ℤ)) - u_lim) •
          limE w (if isLeft then (r.val : ℤ) else -(r.val : ℤ)))
          ((g_lim r).1.re, (g_lim r).2.re)) :
    L_br = t₀ := by
  let ε : ℝ := armPropEps κ
  let h_inw : ℕ → ℝ := fun r => limH D_plus D_minus C₁ w (if isLeft then (r : ℤ) else -(r : ℤ)) - u_lim
  let base : ℕ → ℤ := fun n => if isLeft then 0 else ((ctx n).j : ℤ)
  let idxAt : ℕ → ℕ → ℕ := fun n r => if isLeft then r else (ctx n).j - r
  let ζ_g (r : { r : ℕ // r_star ≤ r }) : ℝ × ℝ := ((g_lim r).1.re, (g_lim r).2.re)
  by_contra hne
  let ε_tol : ℝ := |L_br - t₀| / 2
  have hε_tol : 0 < ε_tol := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨R_L, hR_L⟩ := (Metric.tendsto_atTop.mp hL_br) (ε_tol / 2) (half_pos hε_tol)
  let H_cap : ℝ := (Finset.range (max R_L r_star + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ h_inw
  let M_big : ℝ := max (max (M_cut' + 2) ((H_cap + 1) / κ))
    (Real.log (max 1 (2 * |t₀| / ε_tol)) / (6 * ε) + 1)
  have hM_big_gt : M_cut' + 1 < M_big := by
    have : M_cut' + 2 ≤ M_big := (le_max_left _ _).trans (le_max_left _ _); linarith
  have hM_big_err : |t₀| * Real.exp (-6 * ε * M_big) ≤ ε_tol / 2 := by
    by_cases ht0 : t₀ = 0
    · rw [ht0, abs_zero, zero_mul]; exact (half_pos hε_tol).le
    · have h1 : Real.log (2 * |t₀| / ε_tol) ≤ 6 * ε * M_big := by
        have hge : Real.log (max 1 (2 * |t₀| / ε_tol)) / (6 * ε) + 1 ≤ M_big := le_max_right _ _
        have h6 : 0 < 6 * ε := by positivity
        have h2 := mul_le_mul_of_nonneg_left hge h6.le
        rw [mul_add, mul_div_cancel₀ _ h6.ne'] at h2
        have h3 : Real.log (2 * |t₀| / ε_tol) ≤ Real.log (max 1 (2 * |t₀| / ε_tol)) :=
          Real.log_le_log (by positivity) (le_max_right _ _)
        linarith
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity)] at h2
      rw [show -6 * ε * M_big = -(6 * ε * M_big) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      have h3 := (div_le_iff₀ hε_tol).mp h2; linarith
  obtain ⟨N_M, hN_M⟩ := Filter.eventually_atTop.mp
    ((hΔp_top.eventually_gt_atTop (M_big + 1)).and
      ((hp_top.eventually_ge_atTop (R_of M_big + 2)).and (hjp_top.eventually_ge_atTop (R_of M_big + 2))))
  have hbdry_ex : ∀ m : ℕ, ∃ k : Fin (ch_s (m + N_M)).K,
      M_big < (ctx (m + N_M)).Δ ((ch_s (m + N_M)).b k.castSucc) ∧
      (ctx (m + N_M)).Δ ((ch_s (m + N_M)).b k.succ) ≤ M_big := by
    intro m
    have hΔp_gt : M_big + 1 < (ctx (m + N_M)).Δ (ctx (m + N_M)).p := (hN_M (m + N_M) (Nat.le_add_left N_M m)).1
    have hΔz_lt : (ctx (m + N_M)).Δ ((ch_s (m + N_M)).b (Fin.last (ch_s (m + N_M)).K)) ≤ M_big :=
      (hΔz_s (m + N_M)).trans hM_big_gt.le
    let S : Finset (Fin ((ch_s (m + N_M)).K + 1)) :=
      Finset.univ.filter (fun i => (ctx (m + N_M)).Δ ((ch_s (m + N_M)).b i) ≤ M_big)
    have hS_ne : S.Nonempty := ⟨Fin.last (ch_s (m + N_M)).K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΔz_lt⟩⟩
    let i_min := S.min' hS_ne
    have hi_le : (ctx (m + N_M)).Δ ((ch_s (m + N_M)).b i_min) ≤ M_big :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hi_pos : 0 < i_min.val := by
      by_contra h0
      have hi0 : i_min = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hi0, (ch_s (m + N_M)).b_zero] at hi_le; linarith
    let k : Fin (ch_s (m + N_M)).K := ⟨i_min.val - 1, by omega⟩
    have hk_succ : k.succ = i_min := Fin.ext (by simp [k]; omega)
    have hk_gt : M_big < (ctx (m + N_M)).Δ ((ch_s (m + N_M)).b k.castSucc) := by
      by_contra hle; push Not at hle
      have hmin := Finset.min'_le S k.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have : i_min.val ≤ k.castSucc.val := hmin
      simp only [Fin.val_castSucc, k] at this; omega
    exact ⟨k, hk_gt, hk_succ ▸ hi_le⟩
  choose k_M hk_M_gt hk_M_le using hbdry_ex
  let d_M (m : ℕ) : ℕ :=
    if isLeft then (ch_s (m + N_M)).b (k_M m).succ else (ctx (m + N_M)).j - (ch_s (m + N_M)).b (k_M m).succ
  have hd_M_le : ∀ m, d_M m ≤ R_of M_big := fun m => by
    have hzj : (ch_s (m + N_M)).b (k_M m).succ ≤ (ctx (m + N_M)).j := (ch_s (m + N_M)).b_le_j _
    have hmin := hdist_of_Δ (m + N_M) ((ch_s (m + N_M)).b (k_M m).succ) M_big hzj (hk_M_le m)
    obtain ⟨_, hp_b, hjp_b⟩ := hN_M (m + N_M) (Nat.le_add_left N_M m)
    have hpj := (ctx (m + N_M)).hpj
    have hz_in : inSeg (ctx (m + N_M)).p (if isLeft then 0 else (ctx (m + N_M)).j)
        ((ch_s (m + N_M)).b (k_M m).succ) := by
      have hseg_n := hseg_s (m + N_M)
      rcases (ch_s (m + N_M)).monotone_arm with hinc' | hdec'
      · have h1 := (ch_s (m + N_M)).b_zero ▸ chain_b_mono_inc (ch_s (m + N_M)) hinc' (Fin.zero_le (k_M m).succ)
        have h2 := chain_b_mono_inc (ch_s (m + N_M)) hinc' (Fin.le_last (k_M m).succ)
        dsimp only [inSeg] at hseg_n ⊢; cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hseg_n ⊢ <;> omega
      · have h1 := (ch_s (m + N_M)).b_zero ▸ chain_b_mono_dec (ch_s (m + N_M)) hdec' (Fin.zero_le (k_M m).succ)
        have h2 := chain_b_mono_dec (ch_s (m + N_M)) hdec' (Fin.le_last (k_M m).succ)
        dsimp only [inSeg] at hseg_n ⊢; cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hseg_n ⊢ <;> omega
    dsimp only [inSeg, d_M] at hz_in ⊢
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hz_in ⊢
      have hlt : (ctx (m + N_M)).j - (ch_s (m + N_M)).b (k_M m).succ ≤ (ch_s (m + N_M)).b (k_M m).succ := by omega
      rwa [min_eq_right hlt] at hmin
    · simp only [↓reduceIte] at hz_in ⊢
      have hlt : (ch_s (m + N_M)).b (k_M m).succ ≤ (ctx (m + N_M)).j - (ch_s (m + N_M)).b (k_M m).succ := by omega
      rwa [min_eq_left hlt] at hmin
  obtain ⟨ψ_M, r_M, hψM_mono, hrM_le, hψM_eq⟩ := exists_subseq_const_of_le hd_M_le
  let n_M (m : ℕ) : ℕ := ψ_M m + N_M
  have hnM_mono : StrictMono n_M := fun a b hab => Nat.add_lt_add_right (hψM_mono hab) N_M
  have hch_b_eq : ∀ m, (ch_s (n_M m)).b (k_M (ψ_M m)).succ = idxAt (n_M m) r_M := fun m => by
    have heq := hψM_eq m; dsimp only [d_M] at heq
    have hzj := (ch_s (n_M m)).b_le_j (k_M (ψ_M m)).succ
    dsimp only [idxAt, n_M] at hzj ⊢; cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢; omega
    · simpa only [↓reduceIte] using heq
  have hrM_ge : r_star ≤ r_M := by
    have hseg0 := hseg_s (n_M 0)
    have hpj0 := (ctx (n_M 0)).hpj
    obtain ⟨hgt0, hp0, hjp0⟩ := hN_M (n_M 0) (Nat.le_add_left N_M _)
    rcases (ch_s (n_M 0)).monotone_arm with hinc' | hdec'
    · have hle := chain_b_mono_inc (ch_s (n_M 0)) hinc' (Fin.le_last (k_M (ψ_M 0)).succ)
      rw [hch_b_eq 0, hz_eq (n_M 0)] at hle
      dsimp only [idxAt, inSeg] at hle hseg0
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hle hseg0; omega
      · exfalso
        have h0 := (ch_s (n_M 0)).b_zero ▸ chain_b_mono_inc (ch_s (n_M 0)) hinc' (Fin.zero_le (Fin.last _))
        have hΔz := hΔz_s (n_M 0)
        simp only [↓reduceIte] at hseg0
        have : (ch_s (n_M 0)).b (Fin.last _) = (ctx (n_M 0)).p := by omega
        rw [this] at hΔz; linarith
    · have hle := chain_b_mono_dec (ch_s (n_M 0)) hdec' (Fin.le_last (k_M (ψ_M 0)).succ)
      rw [hch_b_eq 0, hz_eq (n_M 0)] at hle
      dsimp only [idxAt, inSeg] at hle hseg0
      cases isLeft
      · exfalso
        have h0 := (ch_s (n_M 0)).b_zero ▸ chain_b_mono_dec (ch_s (n_M 0)) hdec' (Fin.zero_le (Fin.last _))
        have hΔz := hΔz_s (n_M 0)
        simp only [Bool.false_eq_true, ↓reduceIte] at hseg0
        have : (ch_s (n_M 0)).b (Fin.last _) = (ctx (n_M 0)).p := by omega
        rw [this] at hΔz; linarith
      · simp only [↓reduceIte] at hle hseg0; omega
  have hh_rM_ge : κ * M_big ≤ h_inw r_M := by
    have hΔ_lim : Tendsto (fun m => (ctx (n_M m)).Δ (idxAt (n_M m) r_M)) atTop (𝓝 (h_inw r_M)) := by
      refine ((hH_lim (if isLeft then (r_M : ℤ) else -(r_M : ℤ))).comp hnM_mono.tendsto_atTop).congr' ?_
      filter_upwards [(hp_top.comp hnM_mono.tendsto_atTop).eventually_ge_atTop (r_M + 1),
        (hjp_top.comp hnM_mono.tendsto_atTop).eventually_ge_atTop (r_M + 1)] with m hp1 hjp1
      dsimp only [Function.comp_apply, ArmBlockCtx.Δ, idxAt, base] at hp1 hjp1 ⊢
      have hpj := (ctx (n_M m)).hpj
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; omega
      · simp only [↓reduceIte, zero_add]
    refine ge_of_tendsto hΔ_lim (Filter.Eventually.of_forall fun m => ?_)
    have hs := (block_depth_sandwich (ch_s (n_M m)) (k_M (ψ_M m)) ⟨min_le_right _ _, le_max_right _ _⟩).1
    rw [hκ_eq _, hch_b_eq m] at hs
    exact (mul_le_mul_of_nonneg_left (hk_M_gt (ψ_M m)).le hκ_pos.le).trans hs
  have hrM_ge_RL : R_L ≤ r_M := by
    by_contra hlt
    have hle := Finset.le_sup' (f := h_inw) (Finset.mem_range.mpr (by omega : r_M < max R_L r_star + 1))
    have hM_ge : (H_cap + 1) / κ ≤ M_big := (le_max_right _ _).trans (le_max_left _ _)
    have : H_cap + 1 ≤ κ * M_big := (div_le_iff₀ hκ_pos).mp hM_ge |>.trans_eq (mul_comm _ _)
    linarith
  have hdist_L : |det2 (Real.exp (h_inw r_M) • limE w (if isLeft then (r_M : ℤ) else -(r_M : ℤ)))
      (ζ_g ⟨r_M, hrM_ge⟩) - L_br| < ε_tol / 2 := by
    rw [← hbr_eq_phys ⟨r_M, hrM_ge⟩, ← Real.dist_eq]; exact hR_L r_M hrM_ge_RL
  have hdet_lim : Tendsto (fun m =>
      |det2 ((ctx (n_M m)).E (idxAt (n_M m) r_M))
          ((Z_s (n_M m) (idxAt (n_M m) r_M : ℤ) (t₀ : ℂ)).1.re,
           (Z_s (n_M m) (idxAt (n_M m) r_M : ℤ) (t₀ : ℂ)).2.re) - t₀|) atTop
      (𝓝 |det2 (Real.exp (h_inw r_M) • limE w (if isLeft then (r_M : ℤ) else -(r_M : ℤ)))
          (ζ_g ⟨r_M, hrM_ge⟩) - t₀|) := by
    have hE_lim : Tendsto (fun m => (ctx (n_M m)).E (idxAt (n_M m) r_M)) atTop
        (𝓝 (Real.exp (h_inw r_M) • limE w (if isLeft then (r_M : ℤ) else -(r_M : ℤ)))) := by
      have h1 := ((Real.continuous_exp.tendsto _ |>.comp
        ((hH_lim (if isLeft then (r_M : ℤ) else -(r_M : ℤ))).comp hnM_mono.tendsto_atTop)).smul
        ((he_lim (if isLeft then (r_M : ℤ) else -(r_M : ℤ))).comp hnM_mono.tendsto_atTop))
      refine h1.congr' ?_
      filter_upwards [(hp_top.comp hnM_mono.tendsto_atTop).eventually_ge_atTop (r_M + 1),
        (hjp_top.comp hnM_mono.tendsto_atTop).eventually_ge_atTop (r_M + 1)] with m hp1 hjp1
      dsimp only [Function.comp_apply, ArmBlockCtx.E, ArmBlockCtx.Δ, idxAt, base] at hp1 hjp1 ⊢
      have hpj := (ctx (n_M m)).hpj
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hc : (((ctx (n_M m)).j - r_M : ℕ) : ℤ) = ((ctx (n_M m)).j : ℤ) + -(r_M : ℤ) := by omega
        rw [hc]
      · simp only [↓reduceIte, zero_add]
    have hζ_lim : Tendsto (fun m =>
        ((Z_s (n_M m) (idxAt (n_M m) r_M : ℤ) (t₀ : ℂ)).1.re,
         (Z_s (n_M m) (idxAt (n_M m) r_M : ℤ) (t₀ : ℂ)).2.re)) atTop (𝓝 (ζ_g ⟨r_M, hrM_ge⟩)) :=
      ((Complex.continuous_re.comp continuous_fst).prodMk (Complex.continuous_re.comp continuous_snd)).tendsto _ |>.comp
        ((hg_pt ⟨r_M, hrM_ge⟩).comp hnM_mono.tendsto_atTop)
    have hdet_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |det2 p.1 p.2 - t₀|) :=
      continuous_abs.comp (((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_snd) |>.sub
        ((continuous_snd.comp continuous_fst).mul (continuous_fst.comp continuous_snd))).sub continuous_const)
    exact hdet_cont.tendsto _ |>.comp (hE_lim.prodMk_nhds hζ_lim)
  have hdist_t0 : |det2 (Real.exp (h_inw r_M) • limE w (if isLeft then (r_M : ℤ) else -(r_M : ℤ)))
      (ζ_g ⟨r_M, hrM_ge⟩) - t₀| ≤ ε_tol / 2 := by
    refine le_of_tendsto hdet_lim (Filter.Eventually.of_forall fun m => ?_)
    have hb := hbr_s (n_M m) (k_M (ψ_M m))
    rw [hch_b_eq m] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [hk_M_gt (ψ_M m)])) (abs_nonneg _)).trans hM_big_err)
  have htri : |L_br - t₀| < ε_tol := by
    have := abs_sub_le L_br
      (det2 (Real.exp (h_inw r_M) • limE w (if isLeft then (r_M : ℤ) else -(r_M : ℤ))) (ζ_g ⟨r_M, hrM_ge⟩)) t₀
    rw [abs_sub_comm] at hdist_L; linarith
  dsimp only [ε_tol] at htri; linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]

/-- Identifies any pointwise limit `g_lim r t₀` (`r ≥ r_star`) of cutoff-inflated greedy arm curves
at a real parameter `t₀` with the `CanonicalStableCurve` displacement in physical coordinates. -/
theorem arm_holo_limit_eq_canon {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    (isLeft : Bool) (ctx : ∀ n, ArmBlockCtx (SD n))
    {C_B κ M_cut' : ℝ}
    (hCB_eq : ∀ n, (ctx n).C_B = C_B) (hκ_eq : ∀ n, (ctx n).κ = κ)
    (hp_top : Tendsto (fun n => (ctx n).p) atTop atTop)
    (hjp_top : Tendsto (fun n => (ctx n).j - (ctx n).p) atTop atTop)
    (hΔp_top : Tendsto (fun n => (ctx n).Δ (ctx n).p) atTop atTop)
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
    {r_star : ℕ}
    (ch_s : ∀ n, ArmBlockCtx.LargeBlockChain (ctx n))
    (Z_s : ℕ → ℤ → ℂ → ℂ × ℂ)
    (hz_eq : ∀ n, (ch_s n).b (Fin.last (ch_s n).K) = if isLeft then r_star else (ctx n).j - r_star)
    (hseg_s : ∀ n, inSeg (ctx n).p (if isLeft then 0 else (ctx n).j) ((ch_s n).b (Fin.last (ch_s n).K)))
    (hΔz_s : ∀ n, (ctx n).Δ ((ch_s n).b (Fin.last (ch_s n).K)) ≤ M_cut' + 1)
    {t₀ : ℝ}
    (hre_s : ∀ n (i : ℤ), (Z_s n i (t₀ : ℂ)).1.im = 0 ∧ (Z_s n i (t₀ : ℂ)).2.im = 0)
    (hstep_s : ∀ n (i : ℤ),
      ((min (ctx n).p ((ch_s n).b (Fin.last (ch_s n).K)) : ℕ) : ℤ) ≤ i →
      i < ((max (ctx n).p ((ch_s n).b (Fin.last (ch_s n).K)) : ℕ) : ℤ) →
        let x₀ : ℂ := (F.phaseLift (ks n) ((ctx n).orb i) : ℂ)
        let w₀ : ℂ := ((F.sec (ks n)).energy ((ctx n).orb i) : ℂ)
        let sh₀ : Bool := (F.sec (ks n)).sheet ((ctx n).orb i)
        let base_s := F.sectionLiftStep (ks n) sh₀ (x₀, w₀)
        let shifted := F.sectionLiftStep (ks n) sh₀ (x₀ + (Z_s n i (t₀ : ℂ)).1, w₀ + (Z_s n i (t₀ : ℂ)).2)
        Z_s n (i + 1) (t₀ : ℂ) = (shifted.1 - base_s.1, shifted.2 - base_s.2))
    (hdecay_s : ∀ n (i : ℕ), inSeg (ctx n).p ((ch_s n).b (Fin.last (ch_s n).K)) i →
      cNorm (Z_s n (i : ℤ) (t₀ : ℂ)) ≤ |t₀| * Real.exp (-(κ / 2) * max M_cut' ((ctx n).Δ i / 2)))
    (hbr_s : ∀ n (k : Fin (ch_s n).K),
      |det2 ((ctx n).E ((ch_s n).b k.succ))
          ((Z_s n ((ch_s n).b k.succ : ℤ) (t₀ : ℂ)).1.re,
           (Z_s n ((ch_s n).b k.succ : ℤ) (t₀ : ℂ)).2.re) - t₀| ≤
        |t₀| * Real.exp (-6 * armPropEps κ * (ctx n).Δ ((ch_s n).b k.castSucc)))
    {g_lim : { r : ℕ // r_star ≤ r } → ℂ × ℂ}
    (hg_pt : ∀ r : { r : ℕ // r_star ≤ r },
      Tendsto (fun n => Z_s n ((if isLeft then r.val else (ctx n).j - r.val : ℕ) : ℤ) (t₀ : ℂ))
        atTop (𝓝 (g_lim r))) :
    ∀ r : { r : ℕ // r_star ≤ r },
      ((g_lim r).1.re, (g_lim r).2.re) =
        matApp (limInwardFrame isLeft (limX w 0).1)
          (C_curv.Γ (r.val : ℤ) t₀ - inwardBaseLift hDp hDm isLeft w z₀ (r.val : ℤ)) := by
  let ε : ℝ := armPropEps κ
  have hκ_pos : 0 < κ := hκ_eq 0 ▸ (ctx 0).hκ_pos
  have hε_pos : 0 < ε := by dsimp only [ε, armPropEps]; linarith
  have hCB2 : 2 ≤ C_B := hCB_eq 0 ▸ (ctx 0).hCB
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  set s₀ : ℝ := (limX w 0).1
  have hs0 : s₀ ≠ 0 := hG0.1
  have hs0_le : |s₀| ≤ C := hG0.2.le
  let X := limInwardCrossing hDp hDm hC isLeft w u_lim
  have hχ_pos : 0 < χ := hreg.1
  have hspeed := inward_E_transport_and_speed hDp hDm hC isLeft hw u_lim hz₀ hreg hXE
  let h_inw : ℕ → ℝ := fun r => limH D_plus D_minus C₁ w (if isLeft then (r : ℤ) else -(r : ℤ)) - u_lim
  let base : ℕ → ℤ := fun n => if isLeft then 0 else ((ctx n).j : ℤ)
  let idxAt : ℕ → ℕ → ℕ := fun n r => if isLeft then r else (ctx n).j - r
  let z_inw : ℤ → ℝ × ℝ := inwardBaseLift hDp hDm isLeft w z₀
  have hdetF : (limInwardFrame isLeft s₀).det ≠ 0 := by
    rw [limInwardFrame_det]
    exact div_ne_zero (mul_ne_zero (by cases isLeft <;> norm_num) hs0) (pow_ne_zero 2 Real.two_pi_pos.ne')
  have hinvF_R : limInwardFrame isLeft s₀ * limInwardFrameInv isLeft s₀ = 1 := by
    rw [limInwardFrameInv_eq hs0]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetF)
  -- Distance bound `R_of M` from `hdepth`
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
  -- Reality of `g_lim r`
  have hg_re : ∀ r : { r : ℕ // r_star ≤ r }, (g_lim r).1.im = 0 ∧ (g_lim r).2.im = 0 := fun r => by
    have h1 : Tendsto (fun n => (Z_s n (idxAt n r.val : ℤ) (t₀ : ℂ)).1.im) atTop (𝓝 (g_lim r).1.im) :=
      (Complex.continuous_im.comp continuous_fst).tendsto _ |>.comp (hg_pt r)
    have h2 : Tendsto (fun n => (Z_s n (idxAt n r.val : ℤ) (t₀ : ℂ)).2.im) atTop (𝓝 (g_lim r).2.im) :=
      (Complex.continuous_im.comp continuous_snd).tendsto _ |>.comp (hg_pt r)
    have h0_1 : (fun n => (Z_s n (idxAt n r.val : ℤ) (t₀ : ℂ)).1.im) = fun _ => 0 := funext fun n => (hre_s n _).1
    have h0_2 : (fun n => (Z_s n (idxAt n r.val : ℤ) (t₀ : ℂ)).2.im) = fun _ => 0 := funext fun n => (hre_s n _).2
    rw [h0_1] at h1; rw [h0_2] at h2
    exact ⟨tendsto_nhds_unique h1 tendsto_const_nhds, tendsto_nhds_unique h2 tendsto_const_nhds⟩
  let ζ_g (r : { r : ℕ // r_star ≤ r }) : ℝ × ℝ := ((g_lim r).1.re, (g_lim r).2.re)
  let z_start : ℝ × ℝ := z_inw (r_star : ℤ) + matApp (limInwardFrameInv isLeft s₀) (ζ_g ⟨r_star, le_rfl⟩)
  let i₀ : ℤ := (X.point.1.val : ℤ)
  let Z_inw : ℤ → ℝ × ℝ := fun i =>
    if h : (r_star : ℤ) ≤ i then
      z_inw i + matApp (limInwardFrameInv isLeft s₀) (ζ_g ⟨i.toNat, by omega⟩)
    else
      scheduleLiftPast X.label.scale X.label.schedule (i₀ + (r_star : ℤ)) ((r_star : ℤ) - i).toNat z_start
  -- Step 1: Verify `Z_inw` is a full two-sided `scheduleLift` orbit via `inward_centered_step_one`
  have hZ_inw_step_ge : ∀ (r : ℕ) (hr : r_star ≤ r),
      z_inw ((r + 1 : ℕ) : ℤ) + matApp (limInwardFrameInv isLeft s₀) (ζ_g ⟨r + 1, by omega⟩) =
        scheduleLift X.label.scale X.label.schedule (i₀ + (r : ℤ))
          (z_inw (r : ℤ) + matApp (limInwardFrameInv isLeft s₀) (ζ_g ⟨r, hr⟩)) := by
    intro r hr
    have hgr_eq : g_lim ⟨r, hr⟩ = (((ζ_g ⟨r, hr⟩).1 : ℂ), ((ζ_g ⟨r, hr⟩).2 : ℂ)) :=
      Prod.ext (Complex.ext rfl (hg_re ⟨r, hr⟩).1) (Complex.ext rfl (hg_re ⟨r, hr⟩).2)
    have hgr1_eq : g_lim ⟨r + 1, by omega⟩ = (((ζ_g ⟨r + 1, by omega⟩).1 : ℂ), ((ζ_g ⟨r + 1, by omega⟩).2 : ℂ)) :=
      Prod.ext (Complex.ext rfl (hg_re ⟨r + 1, by omega⟩).1) (Complex.ext rfl (hg_re ⟨r + 1, by omega⟩).2)
    have h1 := inward_centered_step_one hDp hDm hC isLeft hw hz₀ r (ζ_curr := ζ_g ⟨r, hr⟩) (ζ_next := ζ_g ⟨r + 1, by omega⟩)
      (fun qk pk => by
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro hqp
          have hfast_r1 : Tendsto (fun n => fastLiftOf h_mult F (ks n)
              ((ctx n).orb (base n + (-((r + 1 : ℕ) : ℤ))))) atTop
              (𝓝 ((limX w (-((r + 1 : ℕ) : ℤ))).1, (limX w (-((r + 1 : ℕ) : ℤ))).2.1,
                  (qk : RadianCircle), (pk : RadianCircle))) := by
            rw [hqp]; exact hfast (-((r + 1 : ℕ) : ℤ))
          have hcs := centered_step_tendsto_of_tendsto hks_pos hks_lim hDp_lim hDm_lim
            (by rw [limX_fst_eq hw]; exact hs0) (by rw [limX_fst_eq hw]; exact hs0_le)
            hfast_r1 (hg_pt ⟨r + 1, by omega⟩)
          have hev_eq : ∀ᶠ n in atTop,
              (let k := ks n
               let z_n := (ctx n).orb (base n + (-((r + 1 : ℕ) : ℤ)))
               let x₀ : ℂ := (F.phaseLift k z_n : ℂ)
               let w₀ : ℂ := ((F.sec k).energy z_n : ℂ)
               let sh₀ : Bool := (F.sec k).sheet z_n
               let base_s := F.sectionLiftStep k sh₀ (x₀, w₀)
               let shifted := F.sectionLiftStep k sh₀ (x₀ + (Z_s n (idxAt n (r + 1) : ℤ) (t₀ : ℂ)).1,
                 w₀ + (Z_s n (idxAt n (r + 1) : ℤ) (t₀ : ℂ)).2)
               (shifted.1 - base_s.1, shifted.2 - base_s.2)) = Z_s n (idxAt n r : ℤ) (t₀ : ℂ) := by
            filter_upwards [hp_top.eventually_ge_atTop (r + 2), hjp_top.eventually_ge_atTop (r + 2)] with n hp1 hjp1
            have hcast1 : ((idxAt n (r + 1) : ℕ) : ℤ) = base n + (-((r + 1 : ℕ) : ℤ)) := by
              dsimp only [idxAt, base]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
            have hstep_n := hstep_s n ((idxAt n (r + 1) : ℕ) : ℤ)
              (by rw [hz_eq n]; dsimp only [idxAt]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              (by rw [hz_eq n]; dsimp only [idxAt]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
            have hsucc_eq : ((idxAt n (r + 1) : ℕ) : ℤ) + 1 = ((idxAt n r : ℕ) : ℤ) := by
              dsimp only [idxAt]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
            rw [hsucc_eq] at hstep_n
            rw [← hcast1, ← hstep_n]
          have hlim_eq := tendsto_nhds_unique (hcs.congr' hev_eq) (hg_pt ⟨r, hr⟩)
          rw [hgr_eq, hgr1_eq] at hlim_eq; exact hlim_eq.symm
        · simp only [↓reduceIte]
          intro hqp
          have hfast_r : Tendsto (fun n => fastLiftOf h_mult F (ks n) ((ctx n).orb (base n + (r : ℤ)))) atTop
              (𝓝 ((limX w (r : ℤ)).1, (limX w (r : ℤ)).2.1, (qk : RadianCircle), (pk : RadianCircle))) := by
            rw [hqp]; exact hfast (r : ℤ)
          have hcs := centered_step_tendsto_of_tendsto hks_pos hks_lim hDp_lim hDm_lim
            (by rw [limX_fst_eq hw]; exact hs0) (by rw [limX_fst_eq hw]; exact hs0_le)
            hfast_r (hg_pt ⟨r, hr⟩)
          have hev_eq : ∀ᶠ n in atTop,
              (let k := ks n
               let z_n := (ctx n).orb (base n + (r : ℤ))
               let x₀ : ℂ := (F.phaseLift k z_n : ℂ)
               let w₀ : ℂ := ((F.sec k).energy z_n : ℂ)
               let sh₀ : Bool := (F.sec k).sheet z_n
               let base_s := F.sectionLiftStep k sh₀ (x₀, w₀)
               let shifted := F.sectionLiftStep k sh₀ (x₀ + (Z_s n (idxAt n r : ℤ) (t₀ : ℂ)).1,
                 w₀ + (Z_s n (idxAt n r : ℤ) (t₀ : ℂ)).2)
               (shifted.1 - base_s.1, shifted.2 - base_s.2)) = Z_s n (idxAt n (r + 1) : ℤ) (t₀ : ℂ) := by
            filter_upwards [hp_top.eventually_ge_atTop (r + 2)] with n hp1
            have hstep_n := hstep_s n (r : ℤ)
              (by rw [hz_eq n]; simp only [↓reduceIte]; omega)
              (by rw [hz_eq n]; simp only [↓reduceIte]; omega)
            dsimp only [idxAt, base]; simp only [↓reduceIte, zero_add] at hstep_n ⊢
            rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl, ← hstep_n]
          have hlim_eq := tendsto_nhds_unique (hcs.congr' hev_eq) (hg_pt ⟨r + 1, by omega⟩)
          rw [hgr_eq, hgr1_eq] at hlim_eq; exact hlim_eq.symm)
    have hlbl_eq : limLabel hDp hDm isLeft (limInwardState isLeft (limX w 0)) = X.label := rfl
    have hi0_eq : (limIdxValAt (limInwardState isLeft (limX w 0)).1 (limInwardState isLeft (limX w 0)).2.1 : ℤ) = i₀ := rfl
    have hw0_s : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
    dsimp only at h1; rw [hlbl_eq, hi0_eq, hw0_s] at h1; exact h1
  have hZ_orb : ∀ i : ℤ, Z_inw (i + 1) = scheduleLift X.label.scale X.label.schedule (i₀ + i) (Z_inw i) := by
    intro i
    by_cases hi : (r_star : ℤ) ≤ i
    · have hi1 : (r_star : ℤ) ≤ i + 1 := by omega
      simp only [Z_inw, hi, hi1, ↓reduceDIte]
      have h1 := hZ_inw_step_ge i.toNat (by omega)
      have hcast1 : ((i.toNat : ℕ) : ℤ) = i := by omega
      have hcast2 : (((i.toNat + 1 : ℕ) : ℕ) : ℤ) = i + 1 := by omega
      have hto : (i + 1).toNat = i.toNat + 1 := by omega
      rw [hcast1, hcast2] at h1; simpa only [hto] using h1
    · by_cases hi1 : (r_star : ℤ) ≤ i + 1
      · have hieq : i = (r_star : ℤ) - 1 := by omega
        subst hieq
        have h1 : ¬ (r_star : ℤ) ≤ (r_star : ℤ) - 1 := by omega
        have h2 : (r_star : ℤ) ≤ (r_star : ℤ) - 1 + 1 := by omega
        have hto1 : ((r_star : ℤ) - ((r_star : ℤ) - 1)).toNat = 1 := by omega
        simp only [Z_inw, h1, h2, ↓reduceDIte, hto1, scheduleLiftPast]
        rw [show i₀ + (r_star : ℤ) - ((0 + 1 : ℕ) : ℤ) = i₀ + ((r_star : ℤ) - 1) by push_cast; ring,
          scheduleLift_right_inv]; dsimp only [z_start]; simp only [sub_add_cancel, Int.toNat_natCast]
      · simp only [Z_inw, hi, hi1, ↓reduceDIte]
        have hto : ((r_star : ℤ) - i).toNat = ((r_star : ℤ) - (i + 1)).toNat + 1 := by omega
        rw [hto, scheduleLiftPast,
          show i₀ + (r_star : ℤ) - ((((r_star : ℤ) - (i + 1)).toNat + 1 : ℕ) : ℤ) = i₀ + i by omega,
          scheduleLift_right_inv]
  -- Step 2: Forward exponential decay of `Z_inw`
  have hZ_dec : ∃ β : ℝ, 0 < β ∧ ∃ C₀ : ℝ, ∀ r : ℕ,
      norm2 (Z_inw r - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val r z₀) ≤
        C₀ * Real.exp (-β * (r : ℝ)) := by
    obtain ⟨R_sp, hR_sp⟩ := Filter.eventually_atTop.mp (hspeed.2.eventually (Ioi_mem_nhds (by linarith : χ / 2 < χ)))
    let R_dec : ℕ := max (max r_star R_sp) 1
    let β : ℝ := κ * χ / 8
    have hβ_pos : 0 < β := by dsimp only [β]; positivity
    let B_f : ℝ := eucOpNorm (limInwardFrameInv isLeft s₀)
    have htail_dec : ∀ r : ℕ, R_dec ≤ r →
        norm2 (Z_inw r - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val r z₀) ≤
          (B_f * |t₀|) * Real.exp (-β * (r : ℝ)) := fun r hr => by
      have hr_st : r_star ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
      have hr_sp : R_sp ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr ((le_max_right _ _).trans hr)
      have hh_ge : (χ / 2) * (r : ℝ) ≤ h_inw r := ((lt_div_iff₀ hr_pos).mp (hR_sp r hr_sp)).le
      have hZ_eq_r : Z_inw (r : ℤ) - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val r z₀ =
          matApp (limInwardFrameInv isLeft s₀) (ζ_g ⟨r, hr_st⟩) := by
        have h1 : (r_star : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr_st
        simp only [Z_inw, h1, ↓reduceDIte, Int.toNat_natCast]
        have hz_r : z_inw (r : ℤ) = scheduleLiftIter X.label.scale X.label.schedule X.point.1.val r z₀ := by
          dsimp only [z_inw, inwardBaseLift]; simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]; rfl
        rw [hz_r]; ext <;> simp
      rw [hZ_eq_r]
      have hζ_norm_le : norm2 (ζ_g ⟨r, hr_st⟩) ≤ |t₀| * Real.exp (-β * (r : ℝ)) := by
        have hnorm_lim : Tendsto (fun n => cNorm (Z_s n (idxAt n r : ℤ) (t₀ : ℂ))) atTop (𝓝 (norm2 (ζ_g ⟨r, hr_st⟩))) := by
          have hcont : Continuous cNorm := by
            unfold cNorm cNormSq
            exact Real.continuous_sqrt.comp ((continuous_norm.comp continuous_fst |>.pow 2).add
              (continuous_norm.comp continuous_snd |>.pow 2))
          have hval : cNorm (g_lim ⟨r, hr_st⟩) = norm2 (ζ_g ⟨r, hr_st⟩) := by
            unfold cNorm cNormSq norm2 normSq2 ζ_g
            rw [Complex.sq_norm, Complex.normSq_apply, (hg_re ⟨r, hr_st⟩).1,
              Complex.sq_norm, Complex.normSq_apply, (hg_re ⟨r, hr_st⟩).2]; ring_nf
          rw [← hval]; exact hcont.tendsto _ |>.comp (hg_pt ⟨r, hr_st⟩)
        have hΔ_lim : Tendsto (fun n => (ctx n).Δ (idxAt n r)) atTop (𝓝 (h_inw r)) := by
          refine (hH_lim (if isLeft then (r : ℤ) else -(r : ℤ))).congr' ?_
          filter_upwards [hp_top.eventually_ge_atTop (r + 1), hjp_top.eventually_ge_atTop (r + 1)] with n hp1 hjp1
          dsimp only [ArmBlockCtx.Δ, idxAt, base]
          cases isLeft
          · simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; omega
          · simp only [↓reduceIte, zero_add]
        have hrhs_lim : Tendsto (fun n => |t₀| * Real.exp (-(κ / 2) * ((ctx n).Δ (idxAt n r) / 2)))
            atTop (𝓝 (|t₀| * Real.exp (-(κ / 2) * (h_inw r / 2)))) :=
          tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp
            (tendsto_const_nhds.mul (hΔ_lim.div_const 2)))
        have hev_le : ∀ᶠ n in atTop, cNorm (Z_s n (idxAt n r : ℤ) (t₀ : ℂ)) ≤
            |t₀| * Real.exp (-(κ / 2) * ((ctx n).Δ (idxAt n r) / 2)) := by
          filter_upwards [hp_top.eventually_ge_atTop (r + 1), hjp_top.eventually_ge_atTop (r + 1)] with n hp1 hjp1
          have hin : inSeg (ctx n).p ((ch_s n).b (Fin.last (ch_s n).K)) (idxAt n r) := by
            rw [hz_eq n]; dsimp only [inSeg, idxAt]
            cases isLeft <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          exact (hdecay_s n (idxAt n r) hin).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by nlinarith [le_max_right M_cut' ((ctx n).Δ (idxAt n r) / 2)])) (abs_nonneg _))
        exact (le_of_tendsto_of_tendsto hnorm_lim hrhs_lim hev_le).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [β]; nlinarith)) (abs_nonneg _))
      calc norm2 (matApp (limInwardFrameInv isLeft s₀) (ζ_g ⟨r, hr_st⟩))
          ≤ B_f * norm2 (ζ_g ⟨r, hr_st⟩) := norm2_matApp_le_eucOpNorm _ _
        _ ≤ B_f * (|t₀| * Real.exp (-β * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hζ_norm_le (by dsimp only [B_f, eucOpNorm]; exact norm_nonneg _)
        _ = (B_f * |t₀|) * Real.exp (-β * (r : ℝ)) := by ring
    let C_pref : ℝ := (Finset.range R_dec).sup' ⟨0, Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))⟩
      (fun r => norm2 (Z_inw r - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val r z₀) *
        Real.exp (β * (r : ℝ)))
    refine ⟨β, hβ_pos, max (B_f * |t₀|) C_pref, fun r => ?_⟩
    by_cases hr : R_dec ≤ r
    · exact (htail_dec r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hmem : r ∈ Finset.range R_dec := Finset.mem_range.mpr (by omega)
      have hle := (Finset.le_sup' (f := fun k : ℕ =>
        norm2 (Z_inw (k : ℤ) - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val k z₀) * Real.exp (β * (k : ℝ)))
        hmem).trans (le_max_right (B_f * |t₀|) C_pref)
      calc norm2 (Z_inw r - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val r z₀)
          = (norm2 (Z_inw r - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val r z₀) *
              Real.exp (β * (r : ℝ))) * Real.exp (-β * (r : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ max (B_f * |t₀|) C_pref * Real.exp (-β * (r : ℝ)) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  -- Step 3: Automatic bracket limit `L_br`, then prove `L_br = t₀` by one-level boundary pigeonhole!
  obtain ⟨L_br, hL_br⟩ := scheduleOrbit_det2_limit_of_exp_decay hz₀ hreg X.bracket_one hZ_orb hZ_dec
  have hbr_eq_phys : ∀ r : { r : ℕ // r_star ≤ r },
      X.label.multiplier * det2 (matApp (scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val r.val z₀) X.E)
          (Z_inw (r.val : ℤ) - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val r.val z₀) =
        det2 (Real.exp (h_inw r.val) • limE w (if isLeft then (r.val : ℤ) else -(r.val : ℤ))) (ζ_g r) := fun r => by
    have hZ_diff : Z_inw (r.val : ℤ) - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val r.val z₀ =
        matApp (limInwardFrameInv isLeft s₀) (ζ_g r) := by
      have h1 : (r_star : ℤ) ≤ (r.val : ℤ) := by exact_mod_cast r.property
      simp only [Z_inw, h1, ↓reduceDIte, Int.toNat_natCast]
      have hz_r : z_inw (r.val : ℤ) = scheduleLiftIter X.label.scale X.label.schedule X.point.1.val r.val z₀ := by
        dsimp only [z_inw, inwardBaseLift]; simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]; rfl
      rw [hz_r]; ext <;> simp
    rw [hspeed.1 r.val, hZ_diff]
    have hdet_inv : (limInwardFrameInv isLeft s₀).det = (X.label.multiplier)⁻¹ := by
      have hmul := congrArg Matrix.det hinvF_R
      rw [Matrix.det_mul, Matrix.det_one] at hmul
      have hfd : (limInwardFrame isLeft s₀).det = X.label.multiplier := by
        dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limMult]
        have hw0_s : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
        rw [hw0_s, limInwardFrame_det]; simp only [hs0, ↓reduceIte]
      rw [hfd] at hmul; exact eq_inv_of_mul_eq_one_right hmul
    have hmult_ne : X.label.multiplier ≠ 0 := by
      intro h0; have := X.bracket_one; rw [h0, zero_mul] at this; norm_num at this
    have hdet_mat : det2 (matApp (limInwardFrameInv isLeft s₀)
        (Real.exp (h_inw r.val) • limE w (if isLeft then (r.val : ℤ) else -(r.val : ℤ))))
        (matApp (limInwardFrameInv isLeft s₀) (ζ_g r)) =
        (X.label.multiplier)⁻¹ * det2 (Real.exp (h_inw r.val) • limE w (if isLeft then (r.val : ℤ) else -(r.val : ℤ))) (ζ_g r) := by
      rw [← hdet_inv]; simp only [det2, matApp, Matrix.det_fin_two]; ring
    have hsm : Real.exp (h_inw r.val) • matApp (limInwardFrameInv isLeft s₀)
        (limE w (if isLeft then (r.val : ℤ) else -(r.val : ℤ))) =
        matApp (limInwardFrameInv isLeft s₀)
          (Real.exp (h_inw r.val) • limE w (if isLeft then (r.val : ℤ) else -(r.val : ℤ))) :=
      (sl2MatApp_smul _ _ _).symm
    rw [hsm, hdet_mat, ← mul_assoc, mul_inv_cancel₀ hmult_ne, one_mul]
  have hL_eq : L_br = t₀ := arm_holo_bracket_eq_t0 SD isLeft ctx hκ_eq hκ_pos hε_pos
    hp_top hjp_top hΔp_top u_lim hH_lim he_lim ch_s Z_s hz_eq hseg_s hΔz_s hbr_s hg_pt hdist_of_Δ hL_br hbr_eq_phys
  have hZ_eq_C := canonicalStableCurve_orbit_unique hz₀ hreg X.bracket_one C_curv hZ_orb hZ_dec (hL_eq ▸ hL_br)
  intro r
  have h1 := hZ_eq_C (r.val : ℤ)
  have hge : (r_star : ℤ) ≤ (r.val : ℤ) := by exact_mod_cast r.property
  simp only [Z_inw, hge, ↓reduceDIte, Int.toNat_natCast] at h1
  have hdiff : matApp (limInwardFrameInv isLeft s₀) (ζ_g r) = C_curv.Γ (r.val : ℤ) t₀ - z_inw (r.val : ℤ) := by
    rw [← h1]; ext <;> simp
  have h2 := congrArg (sl2MatApp (limInwardFrame isLeft s₀)) hdiff
  change sl2MatApp (limInwardFrame isLeft s₀) (sl2MatApp (limInwardFrameInv isLeft s₀) (ζ_g r)) = _ at h2
  rw [← sl2MatApp_mul, hinvF_R, sl2MatApp_one] at h2
  exact h2

end

end SmallParameterStandardMap.TwoPeak.R18
