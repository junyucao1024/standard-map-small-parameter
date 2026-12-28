module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2a2_GlobalA
public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a1a_RealOrbitBase
public import Mathlib.Data.Nat.Nth

@[expose] public section

/-!
# R22 Step 6a2b2a2b1a: `X`-Arm Subsequence, Converging Anchor `S_a`, and Terminal Maps `Ψ`

Exports:
1. `ConvergingExteriorSeq.subseq`: precomposes a `ConvergingExteriorSeq` with a `StrictMono` map.
2. `exists_converging_subseq_at_a`: extracts a `StrictMono` sub-subsequence `σ = ψ ∘ φ` making
   `(ks ∘ T.sub ∘ σ, mainOrb ∘ σ, a_n ∘ σ)` a `ConvergingExteriorSeq F` `S_a` (`s₀ ≠ 0`, `|s₀| ≤ C`).
3. `dist_peak_ext_X_tendsto_atTop`: proves `(date*_n - ext*_X).natAbs → ∞` on both `P` and `Q` sides.
4. `build_X_arm_subseq`: builds the `X`-outer arm `out_X` (`H_X = h + 99 x / 100`) at fixed cutoff
   `M_X`, extracts a further subsequence with constant terminal depth `K_fix ≥ 1`, applies
   `exists_terminal_outward_maps` to `S_a`, and proves the uniform deep-step `< (2 B_z²)⁻¹` bound
   on `ball 0 (R_X + 2)` needed for `X`-probe real-orbit propagation.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

private lemma norm2_exp_smul_unit {x : ℝ} {v : ℝ × ℝ} (hv : norm2 v = 1) :
    norm2 (Real.exp x • v) = Real.exp x := by
  unfold norm2 normSq2 at hv ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (Real.exp x * v.1) ^ 2 + (Real.exp x * v.2) ^ 2 = Real.exp x ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, hv, mul_one]

/-- Precompose a `ConvergingExteriorSeq` with a `StrictMono` subsequence. -/
def ConvergingExteriorSeq.subseq {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (S : ConvergingExteriorSeq F) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ConvergingExteriorSeq F :=
  { D_plus := S.D_plus, D_minus := S.D_minus, ks := S.ks ∘ φ,
    hks_pos := fun m => S.hks_pos (φ m), hks_lim := S.hks_lim.comp hφ.tendsto_atTop,
    hh_lim := S.hh_lim.comp hφ.tendsto_atTop, hDp := S.hDp.comp hφ.tendsto_atTop,
    hDm := S.hDm.comp hφ.tendsto_atTop, orb := S.orb ∘ φ, o_ext := S.o_ext ∘ φ,
    inwardFwd := S.inwardFwd, s₀ := S.s₀, q₀ := S.q₀, p₀ := S.p₀, i₀ := S.i₀,
    hs₀ := S.hs₀, hs₀_le := S.hs₀_le, horb_good := hφ.tendsto_atTop.eventually S.horb_good,
    horb_step := hφ.tendsto_atTop.eventually S.horb_step, hsh0 := hφ.tendsto_atTop.eventually S.hsh0,
    hs0 := S.hs0.comp hφ.tendsto_atTop, hq0 := S.hq0.comp hφ.tendsto_atTop,
    hp0 := S.hp0.comp hφ.tendsto_atTop }

/-- Extract a `StrictMono` sub-subsequence `σ = ψ ∘ φ` along which the intermediate anchor `a_n`
(`ext*_X`) forms a `ConvergingExteriorSeq F` with nonzero limiting action `s₀` (`|s₀| ≤ C`). -/
theorem exists_converging_subseq_at_a {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) (isP : Bool)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    let a_n : ℕ → ℤ := fun n => if isP then T.extP_X n r c ω else T.extQ_X n r c ω
    let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (S_a : ConvergingExteriorSeq F),
        S_a.D_plus = D_plus ∧ S_a.D_minus = D_minus ∧
        S_a.ks = (fun m => ks (T.sub (ψ (φ m)))) ∧
        S_a.orb = (fun m => T.mainOrb (ψ (φ m)) r c ω) ∧
        S_a.o_ext = (fun m => a_n (ψ (φ m))) ∧
        S_a.inwardFwd = goNeg_out := by
  intro a_n goNeg_out
  obtain ⟨C_B, _, n₀, hCB1, _, hlaw⟩ := hω.array_laws
  have hks_sub : Tendsto (fun n => ks (T.sub (ψ n))) atTop (𝓝 0) := hks_lim.comp (T.strictMono_sub.comp hψ).tendsto_atTop
  have hks_nhds : Tendsto (fun n => ks (T.sub (ψ n))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_sub (Eventually.of_forall fun n => hks_pos (T.sub (ψ n)))
  have hh_lim : Tendsto (fun n => h_mult (ks (T.sub (ψ n)))) atTop (𝓝 0) := (h_mult_tendsto_zero hSplit).comp hks_nhds
  obtain ⟨M₀, hM₀_nn, hfc_ev⟩ := F.flat_chart
  obtain ⟨C₁, _, hC₁, _, hsb_ev⟩ := F.stepBound_tail
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  let c₀ : ℝ := 2 / (C_B * (2 : ℝ) ^ C_B); have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let k_s : ℕ → ℝ := fun n => ks (T.sub (ψ n))
  let z_s : ℕ → Torus := fun n => T.mainOrb (ψ n) r c ω (a_n (ψ n))
  let act_s : ℕ → ℝ := fun n => (F.sec (k_s n)).action (h_mult (k_s n)) (z_s n)
  let sh_s : ℕ → Bool := fun n => (F.sec (k_s n)).sheet (z_s n)
  let q_s : ℕ → RadianCircle := fun n =>
    ((2 * Real.pi * (F.phaseLift (k_s n) (z_s n) + if act_s n < 0 then (1 / 2 : ℝ) else 0) : ℝ) : RadianCircle)
  let p_s : ℕ → RadianCircle := fun n =>
    let q_r := 2 * Real.pi * (F.phaseLift (k_s n) (z_s n) + if act_s n < 0 then (1 / 2 : ℝ) else 0)
    ((q_r - 2 * Real.pi * F.delay (k_s n) (sh_s n) ((F.sec (k_s n)).energy (z_s n)) : ℝ) : RadianCircle)
  have hψ_ge : ∀ᶠ n in atTop, n₀ ≤ ψ n := hψ.tendsto_atTop.eventually (eventually_ge_atTop n₀)
  have hact_bds : ∀ᶠ n in atTop, c₀ ≤ |act_s n| ∧ |act_s n| ≤ C + M₀ * h_mult (k_s n) ∧ |act_s n| ≤ C + 1 := by
    have hM₀_small : ∀ᶠ n in atTop, M₀ * h_mult (k_s n) ≤ 1 := by
      have h1 : Tendsto (fun n => M₀ * h_mult (k_s n)) atTop (𝓝 0) := by simpa using hh_lim.const_mul M₀
      exact h1.eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [hψ_ge, hks_nhds.eventually hSplit.pos_h, hks_nhds.eventually hfc_ev,
      hks_nhds.eventually hsb_ev, hM₀_small] with n hn hhp hfc hsb hM1
    have hrc := (hlaw (ψ n) hn).2.2.2.2.2.2.2.2.2 r hr c hc
    have hz_good : z_s n ∈ F.goodCarrier (k_s n) := (hrc.1.2 (a_n (ψ n))).1
    obtain ⟨_, _, _, _, hgc_e, _, _⟩ := hfc.2
    have hact_lt : |act_s n| < C + M₀ * h_mult (k_s n) := by
      dsimp only [act_s, ReturnSection.action]; rw [abs_mul, abs_of_pos hhp]
      have h1 := mul_lt_mul_of_pos_left (hgc_e (z_s n) hz_good).1 hhp
      rwa [mul_add, mul_div_cancel₀ _ hhp.ne', mul_comm (h_mult (k_s n)) M₀] at h1
    have hsb_a : (F.sec (k_s n)).stepBound (z_s n) ≤ C_B * (2 : ℝ) ^ C_B := by
      have h2 := (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a_n (ψ n))).2
      have hmin0 : min ((a_n (ψ n) - T.extP_X (ψ n) r c ω).natAbs : ℝ)
          ((a_n (ψ n) - T.extQ_X (ψ n) r c ω).natAbs : ℝ) = 0 := by
        dsimp only [a_n]; cases isP <;> simp
      simpa only [hmin0, add_zero] using h2
    obtain ⟨hs_ne, _, hsb_eq⟩ := hsb.1 (z_s n) hz_good
    have hact_lb : c₀ ≤ |act_s n| := by
      have hinv_le : |act_s n|⁻¹ ≤ (C_B * (2 : ℝ) ^ C_B) / 2 := by
        have h1 : 0 ≤ |(F.sec (k_s n)).action (h_mult (k_s n)) ((F.sec (k_s n)).returnMap (z_s n))|⁻¹ := by positivity
        have h2 : 2 * |act_s n|⁻¹ ≤ C₁ * (1 + |act_s n|⁻¹ + |(F.sec (k_s n)).action (h_mult (k_s n)) ((F.sec (k_s n)).returnMap (z_s n))|⁻¹) := by
          nlinarith [hC₁, h1, inv_nonneg.mpr (abs_nonneg (act_s n))]
        linarith [hsb_eq, hsb_a]
      have hle := inv_anti₀ (inv_pos.mpr (abs_pos.mpr hs_ne)) hinv_le
      rwa [inv_inv, inv_div] at hle
    exact ⟨hact_lb, hact_lt.le, by linarith⟩
  let K_set : Set (Bool × ℝ × RadianCircle × RadianCircle) :=
    Set.univ ×ˢ (Set.Icc (-(C + 1)) (C + 1) ×ˢ (Set.univ ×ˢ Set.univ))
  have hK_comp : IsCompact K_set :=
    isCompact_univ.prod (isCompact_Icc.prod (isCompact_univ.prod isCompact_univ))
  let x_seq : ℕ → Bool × ℝ × RadianCircle × RadianCircle := fun n =>
    (sh_s n, max (-(C + 1)) (min (C + 1) (act_s n)), q_s n, p_s n)
  have hx_mem : ∀ n, x_seq n ∈ K_set := fun n =>
    ⟨trivial, ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, trivial, trivial⟩
  obtain ⟨⟨i₀, s₀, q₀_c, p₀_c⟩, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hx_mem
  have hsh_ev : ∀ᶠ m in atTop, sh_s (φ m) = i₀ :=
    ((continuous_fst.tendsto _).comp hφ_lim).eventually ((isOpen_discrete {i₀}).mem_nhds rfl)
  have hact_clamp_eq : ∀ᶠ m in atTop, max (-(C + 1)) (min (C + 1) (act_s (φ m))) = act_s (φ m) :=
    (hφ_mono.tendsto_atTop.eventually hact_bds).mono fun m hm => by
      have hle := abs_le.mp hm.2.2; rw [min_eq_right hle.2, max_eq_right hle.1]
  have hs_lim : Tendsto (fun m => act_s (φ m)) atTop (𝓝 s₀) :=
    (((continuous_fst.comp continuous_snd).tendsto _).comp hφ_lim).congr' hact_clamp_eq
  have hs₀_lb : c₀ ≤ |s₀| :=
    ge_of_tendsto (continuous_abs.tendsto s₀ |>.comp hs_lim)
      ((hφ_mono.tendsto_atTop.eventually hact_bds).mono fun _ hm => hm.1)
  have hs₀_ne : s₀ ≠ 0 := by intro h0; rw [h0, abs_zero] at hs₀_lb; linarith
  have hs₀_le : |s₀| ≤ C := by
    have hlim_rhs : Tendsto (fun m => C + M₀ * h_mult (k_s (φ m))) atTop (𝓝 C) := by
      have h1 : Tendsto (fun m => M₀ * h_mult (k_s (φ m))) atTop (𝓝 0) := by
        simpa using (hh_lim.comp hφ_mono.tendsto_atTop).const_mul M₀
      simpa using h1.const_add C
    exact le_of_tendsto_of_tendsto (continuous_abs.tendsto s₀ |>.comp hs_lim) hlim_rhs
      ((hφ_mono.tendsto_atTop.eventually hact_bds).mono fun _ hm => hm.2.1)
  let q₀ : ℝ := Quotient.out q₀_c
  let p₀ : ℝ := Quotient.out p₀_c
  have hq_lim : Tendsto (fun m => q_s (φ m)) atTop (𝓝 (q₀ : RadianCircle)) := by
    have h1 := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hφ_lim
    have hout : (q₀ : RadianCircle) = q₀_c := QuotientAddGroup.out_eq' q₀_c
    rwa [hout]
  have hp_lim : Tendsto (fun m => p_s (φ m)) atTop (𝓝 (p₀ : RadianCircle)) := by
    have h1 := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hφ_lim
    have hout : (p₀ : RadianCircle) = p₀_c := QuotientAddGroup.out_eq' p₀_c
    rwa [hout]
  have hφψ_ge : ∀ᶠ m in atTop, n₀ ≤ ψ (φ m) := hφ_mono.tendsto_atTop.eventually hψ_ge
  let S_a : ConvergingExteriorSeq F :=
    { D_plus := D_plus, D_minus := D_minus,
      ks := fun m => ks (T.sub (ψ (φ m))),
      hks_pos := fun m => hks_pos (T.sub (ψ (φ m))),
      hks_lim := hks_sub.comp hφ_mono.tendsto_atTop,
      hh_lim := hh_lim.comp hφ_mono.tendsto_atTop,
      hDp := hDp.comp ((T.strictMono_sub.comp hψ).comp hφ_mono).tendsto_atTop,
      hDm := hDm.comp ((T.strictMono_sub.comp hψ).comp hφ_mono).tendsto_atTop,
      orb := fun m => T.mainOrb (ψ (φ m)) r c ω,
      o_ext := fun m => a_n (ψ (φ m)),
      inwardFwd := goNeg_out,
      s₀ := s₀, q₀ := q₀, p₀ := p₀, i₀ := i₀, hs₀ := hs₀_ne, hs₀_le := hs₀_le,
      horb_good := hφψ_ge.mono fun m hm t => ((hlaw (ψ (φ m)) hm).2.2.2.2.2.2.2.2.2 r hr c hc).1.2 t |>.1,
      horb_step := (hφψ_ge.and (hφ_mono.tendsto_atTop.eventually (hks_nhds.eventually hgerms))).mono fun m ⟨hm, hg⟩ t => by
        have hc_m := ((hlaw (ψ (φ m)) hm).2.2.2.2.2.2.2.2.2 r hr c hc).1.2 t
        exact ⟨hc_m.2.2.1, by rw [hc_m.2.2.1]; exact (hg.2.2.2.2.2 _ hc_m.1).2.2.1.symm⟩,
      hsh0 := hsh_ev, hs0 := hs_lim, hq0 := hq_lim, hp0 := hp_lim }
  exact ⟨φ, hφ_mono, S_a, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Distance between each peak date and its intermediate `X`-anchor tends to `∞`. -/
theorem dist_peak_ext_X_tendsto_atTop {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) :
    Tendsto (fun n => (T.dateP n r c ω - T.extP_X n r c ω).natAbs) atTop atTop ∧
    Tendsto (fun n => (T.dateQ n r c ω - T.extQ_X n r c ω).natAbs) atTop atTop := by
  obtain ⟨C_B, _, n₀, hCB1, _, hlaw⟩ := hω.array_laws
  have hside : ∀ isP : Bool, Tendsto (fun n =>
      ((if isP then T.dateP n r c ω else T.dateQ n r c ω) -
        (if isP then T.extP_X n r c ω else T.extQ_X n r c ω)).natAbs) atTop atTop := fun isP => by
    rw [Filter.tendsto_atTop]; intro N
    let B_N : ℝ := (N : ℝ) * Real.log (Real.sqrt 2 * (2 * C_B * (2 + (N : ℝ)) ^ C_B)) + C_B + 2
    filter_upwards [eventually_ge_atTop n₀,
      (goodOmega_x_off_top hω).1.eventually (eventually_gt_atTop (2 * max 0 B_N))] with n hn hx
    have hrc := (hlaw n hn).2.2.2.2.2.2.2.2.2 r hr c hc; have hcons := hrc.1
    set J := if isP then T.dateP n r c ω else T.dateQ n r c ω
    set a := if isP then T.extP_X n r c ω else T.extQ_X n r c ω
    set h := T.mainH n r c ω; set x := T.x_off n ω
    by_contra hlt; push Not at hlt
    have hstep_bd : ∀ t : ℤ, min J a ≤ t → t < max J a →
        |h (t + 1) - h t| ≤ Real.log (Real.sqrt 2 * (2 * C_B * (2 + (N : ℝ)) ^ C_B)) := fun t ht1 ht2 => by
      have hdist_le : min ((t - T.extP_X n r c ω).natAbs : ℝ) ((t - T.extQ_X n r c ω).natAbs : ℝ) ≤ (N : ℝ) := by
        have hta : ((t - a).natAbs : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show (t - a).natAbs ≤ N by omega)
        dsimp only [a] at hta; cases isP; exact (min_le_right _ _).trans hta; exact (min_le_left _ _).trans hta
      have hsb_t : (F.sec (ks (T.sub n))).stepBound (T.mainOrb n r c ω t) ≤ C_B * (2 + (N : ℝ)) ^ C_B :=
        (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t).2.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (by linarith only [hdist_le] : 2 + min ((t - T.extP_X n r c ω).natAbs : ℝ) ((t - T.extQ_X n r c ω).natAbs : ℝ) ≤ 2 + (N : ℝ))
            (by linarith only [hCB1])) (by linarith only [hCB1]))
      have hop : eucOpNorm ((F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n r c ω t)) ≤ 2 * C_B * (2 + (N : ℝ)) ^ C_B :=
        (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons t).trans (by nlinarith only [hsb_t])
      have hct := hcons.2 t
      have hlog := abs_sub_height_le_log_eucOpNorm hct.2.2.2.1 hct.2.2.2.2.1 (hcons.2 (t + 1)).2.2.2.2.1 hct.2.2.2.2.2.1
      have hpos_op : 0 < eucOpNorm ((F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n r c ω t)) := by
        have h1 := norm2_matApp_le_eucOpNorm ((F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n r c ω t)) (T.mainVec n r c ω t)
        rw [hct.2.2.2.2.2.1, hct.2.2.2.2.1, mul_one, norm2_exp_smul_unit (hcons.2 (t + 1)).2.2.2.2.1] at h1
        exact lt_of_lt_of_le (Real.exp_pos _) h1
      exact hlog.trans (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg 2)))
    have hdiff_le : |h (max J a) - h (min J a)| ≤
        ((max J a - min J a).toNat : ℝ) * Real.log (Real.sqrt 2 * (2 * C_B * (2 + (N : ℝ)) ^ C_B)) := by
      have htel : ∀ m : ℕ, ∀ t₀ : ℤ, min J a ≤ t₀ → t₀ + m ≤ max J a →
          |h (t₀ + m) - h t₀| ≤ (m : ℝ) * Real.log (Real.sqrt 2 * (2 * C_B * (2 + (N : ℝ)) ^ C_B)) := fun m => by
        induction m with
        | zero => intro t₀ _ _; simp
        | succ m ih =>
          intro t₀ ht1 ht2
          have h1 := ih t₀ ht1 (by omega); have h2 := hstep_bd (t₀ + m) (by omega) (by omega)
          have htri : |h (t₀ + (m + 1 : ℕ)) - h t₀| ≤ |h (t₀ + m + 1) - h (t₀ + m)| + |h (t₀ + m) - h t₀| := by
            rw [show t₀ + ((m + 1 : ℕ) : ℤ) = t₀ + m + 1 by push_cast; ring]
            simpa only [sub_add_sub_cancel] using abs_add_le (h (t₀ + m + 1) - h (t₀ + m)) (h (t₀ + m) - h t₀)
          push_cast at htri ⊢; linarith only [h1, h2, htri]
      have h := htel (max J a - min J a).toNat (min J a) le_rfl (by omega)
      rwa [show min J a + ((max J a - min J a).toNat : ℤ) = max J a by omega] at h
    have hlog_nn : 0 ≤ Real.log (Real.sqrt 2 * (2 * C_B * (2 + (N : ℝ)) ^ C_B)) := Real.log_nonneg (by
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
      have hpow1 : (1 : ℝ) ≤ (2 + (N : ℝ)) ^ C_B := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith)
      have hprod1 : 1 ≤ 2 * C_B * (2 + (N : ℝ)) ^ C_B := by nlinarith only [hCB1, hpow1]
      nlinarith only [hsq2, hprod1])
    have hdiff_N : |h J - h a| ≤ (N : ℝ) * Real.log (Real.sqrt 2 * (2 * C_B * (2 + (N : ℝ)) ^ C_B)) := by
      have habs : |h J - h a| = |h (max J a) - h (min J a)| := by
        rcases le_total J a with hle | hle
        · rw [max_eq_right hle, min_eq_left hle, abs_sub_comm]
        · rw [max_eq_left hle, min_eq_right hle]
      rw [habs]; exact hdiff_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show (max J a - min J a).toNat ≤ N by omega)) hlog_nn)
    have hhJ_nn : 0 ≤ h J := by
      dsimp only [J, h]; cases isP
      · exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (T.dateQ n r c ω) (by omega) (by omega)).1
      · exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (T.dateP n r c ω) (by omega) (by omega)).1
    have hha_bd : |h a + (99 / 100 : ℝ) * x| ≤ C_B := by
      dsimp only [a, h, x]; cases isP
      · exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hB_le : B_N ≤ max 0 B_N := le_max_right _ _; have hB_nn : 0 ≤ max 0 B_N := le_max_left _ _
    dsimp only [B_N] at hB_le; linarith [le_abs_self (h a + (99 / 100 : ℝ) * x), le_abs_self (h J - h a)]
  exact ⟨by simpa using hside true, by simpa using hside false⟩

private lemma exists_deep_small_cutoff {C_B C_tr0 C_adj A_maj lam R_X : ℝ}
    (hCB1 : 1 ≤ C_B) (hCtr0 : 1 ≤ C_tr0) (hAmaj : 1 ≤ A_maj)
    (hlam2 : lam < 2) (hRX : 1 ≤ R_X) :
    ∃ M_sm : ℝ, 4 ≤ M_sm ∧ ∀ m_r : ℝ, M_sm ≤ m_r →
      2 * A_maj * (2 + m_r) ^ A_maj *
        (C_tr0 * (2 + m_r) ^ C_tr0 * Real.exp (4 + C_B + (2 * C_adj) * Real.log (2 + m_r) - (2 - lam) * m_r)) *
        (R_X + 2) <
      (2 * (C_B * (2 + (C_B * (2 * m_r + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2)⁻¹ := by
  have hgap : 0 < 2 - lam := by linarith
  set P : ℝ := A_maj + C_tr0 + 2 * C_adj + 3 * C_B
  have hlim : Tendsto (fun m : ℝ => (2 + m) ^ P / Real.exp ((2 - lam) * m)) atTop (𝓝 0) := by
    have h1 := (isLittleO_rpow_exp_atTop (s := P)).tendsto_div_nhds_zero.comp
      (Tendsto.const_mul_atTop hgap (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id))
    have h2 : Tendsto (fun m : ℝ => (2 - lam)⁻¹ ^ P * Real.exp (2 * (2 - lam)) *
        (((2 - lam) * (2 + m)) ^ P / Real.exp ((2 - lam) * (2 + m)))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using h1.const_mul ((2 - lam)⁻¹ ^ P * Real.exp (2 * (2 - lam)))
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [mul_div_assoc', mul_comm ((2 - lam)⁻¹ ^ P) _, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      show (2 - lam)⁻¹ * ((2 - lam) * (2 + m)) = 2 + m by field_simp [hgap.ne'],
      show Real.exp ((2 - lam) * (2 + m)) = Real.exp (2 * (2 - lam)) * Real.exp ((2 - lam) * m) by rw [← Real.exp_add]; congr 1; ring]
    field_simp [(Real.exp_pos _).ne']
  set K_const : ℝ := 4 * A_maj * C_tr0 * Real.exp (4 + C_B) * (R_X + 2) * C_B ^ 2 * (10 * C_B ^ (5 / 4 : ℝ)) ^ (2 * C_B)
  have hK_pos : 0 < K_const := by positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (inv_pos.mpr hK_pos)))
  refine ⟨max 4 (max M₀ (2 * C_B)), le_max_left _ _, fun m_r hm => ?_⟩
  have hm4 : 4 ≤ m_r := le_trans (le_max_left _ _) hm
  have hmM0 : M₀ ≤ m_r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hmCB : 2 * C_B ≤ m_r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm_pos : 0 < 2 + m_r := by linarith
  have hbase : 2 + (C_B * (2 * m_r + 2 * C_B)) ^ (5 / 4 : ℝ) ≤ (10 * C_B ^ (5 / 4 : ℝ)) * (2 + m_r) ^ (5 / 4 : ℝ) := by
    have h2 : (C_B * (2 * m_r + 2 * C_B)) ^ (5 / 4 : ℝ) ≤ C_B ^ (5 / 4 : ℝ) * (3 : ℝ) ^ (5 / 4 : ℝ) * (2 + m_r) ^ (5 / 4 : ℝ) := by
      calc _ ≤ (C_B * (3 * (2 + m_r))) ^ (5 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by norm_num)
        _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    have h3_le : (3 : ℝ) ^ (5 / 4 : ℝ) ≤ 9 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (5 / 4 : ℝ) ≤ 2); norm_num at this; exact this
    have hpow_ge : (2 : ℝ) ≤ (2 + m_r) ^ (5 / 4 : ℝ) := by
      simpa using (Real.rpow_le_rpow (by norm_num) (by linarith : (2 : ℝ) ≤ 2 + m_r) (by norm_num : (0 : ℝ) ≤ 1)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 : ℝ) ≤ 5 / 4))
    have h4 : C_B ^ (5 / 4 : ℝ) * (3 : ℝ) ^ (5 / 4 : ℝ) * (2 + m_r) ^ (5 / 4 : ℝ) ≤ 9 * C_B ^ (5 / 4 : ℝ) * (2 + m_r) ^ (5 / 4 : ℝ) := by
      calc _ = (3 : ℝ) ^ (5 / 4 : ℝ) * (C_B ^ (5 / 4 : ℝ) * (2 + m_r) ^ (5 / 4 : ℝ)) := by ring
        _ ≤ 9 * (C_B ^ (5 / 4 : ℝ) * (2 + m_r) ^ (5 / 4 : ℝ)) := mul_le_mul_of_nonneg_right h3_le (by positivity)
        _ = _ := by ring
    have h5 : (2 : ℝ) ≤ C_B ^ (5 / 4 : ℝ) * (2 + m_r) ^ (5 / 4 : ℝ) := by nlinarith only [Real.one_le_rpow hCB1 (by norm_num : (0 : ℝ) ≤ 5 / 4), hpow_ge]
    linarith only [h2, h4, h5]
  have hsb_sq : (C_B * (2 + (C_B * (2 * m_r + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 ≤
      C_B ^ 2 * (10 * C_B ^ (5 / 4 : ℝ)) ^ (2 * C_B) * (2 + m_r) ^ (3 * C_B) := by
    have hpowC : (2 + (C_B * (2 * m_r + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B ≤
        (10 * C_B ^ (5 / 4 : ℝ)) ^ C_B * (2 + m_r) ^ ((5 / 4 : ℝ) * C_B) := by
      calc _ ≤ ((10 * C_B ^ (5 / 4 : ℝ)) * (2 + m_r) ^ (5 / 4 : ℝ)) ^ C_B := Real.rpow_le_rpow (by positivity) hbase (by linarith)
        _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm_pos.le]
    have hsq1 : ((2 + (C_B * (2 * m_r + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 ≤
        (10 * C_B ^ (5 / 4 : ℝ)) ^ (2 * C_B) * (2 + m_r) ^ ((5 / 2 : ℝ) * C_B) := by
      calc _ ≤ ((10 * C_B ^ (5 / 4 : ℝ)) ^ C_B * (2 + m_r) ^ ((5 / 4 : ℝ) * C_B)) ^ 2 := pow_le_pow_left₀ (by positivity) hpowC 2
        _ = ((10 * C_B ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 * ((2 + m_r) ^ ((5 / 4 : ℝ) * C_B)) ^ 2 := mul_pow _ _ 2
        _ = _ := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]; congr 2 <;> push_cast <;> ring
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsq1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity))) (by positivity)
  rw [show Real.exp (4 + C_B + (2 * C_adj) * Real.log (2 + m_r) - (2 - lam) * m_r) =
      Real.exp (4 + C_B) * (2 + m_r) ^ (2 * C_adj) / Real.exp ((2 - lam) * m_r) by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, ← div_eq_mul_inv,
      mul_comm (2 * C_adj) (Real.log (2 + m_r)), ← Real.rpow_def_of_pos hm_pos]]
  rw [← one_div, lt_div_iff₀ (by positivity)]
  have hrpow_sum : (2 + m_r) ^ A_maj * (2 + m_r) ^ C_tr0 * (2 + m_r) ^ (2 * C_adj) * (2 + m_r) ^ (3 * C_B) = (2 + m_r) ^ P := by
    dsimp only [P]; rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
  calc _ ≤ (2 * A_maj * (2 + m_r) ^ A_maj *
        (C_tr0 * (2 + m_r) ^ C_tr0 * (Real.exp (4 + C_B) * (2 + m_r) ^ (2 * C_adj) / Real.exp ((2 - lam) * m_r))) * (R_X + 2)) *
        (2 * (C_B ^ 2 * (10 * C_B ^ (5 / 4 : ℝ)) ^ (2 * C_B) * (2 + m_r) ^ (3 * C_B))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsb_sq zero_le_two) (by positivity)
    _ = K_const * ((2 + m_r) ^ P / Real.exp ((2 - lam) * m_r)) := by dsimp only [K_const]; rw [← hrpow_sum]; ring
    _ < K_const * K_const⁻¹ := mul_lt_mul_of_pos_left (hM₀ m_r hmM0) hK_pos
    _ = 1 := mul_inv_cancel₀ hK_pos.ne'

private lemma build_X_arm_pointwise {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {lam : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (deg : R22Degrees lam)
    {k : ℝ} {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    {aP aQ J a : ℤ} {v : ℝ × ℝ} {d x : ℝ} {goNeg_out isP : Bool} {M_idx : ℕ}
    {R_X C_B C_tr_X C_adj_X M_arm_X C_tr0 M_half M_sm M_X R_in : ℝ} {K_max : ℕ}
    (hRX : 1 ≤ R_X) (hCB1 : 1 ≤ C_B) (hCtr_X1 : 1 ≤ C_tr_X) (hCtr01 : 1 ≤ C_tr0)
    (hMX4 : 4 ≤ M_X) (hMX_arm : M_arm_X ≤ M_X) (hMX_half : M_half ≤ M_X)
    (hMX_sm : M_sm ≤ M_X) (hMX_CB : 2 * C_B + 4 ≤ M_X)
    (hMX_RX : Real.log (R_X + 3) / (2 * deg.κ) + 1 ≤ M_X / 2)
    (hKmax_eq : K_max = Nat.ceil ((C_B * (M_X + C_B)) ^ (5 / 4 : ℝ)) + 1)
    (hRin_eq : R_in = 2 * (max (4 * Real.sqrt 2 * C_tr_X) C_tr_X + 1) * (2 + M_X) ^ (max (4 * Real.sqrt 2 * C_tr_X) C_tr_X + 1) * (R_X + 2) + 2)
    (ha_eq : a = if isP then aP else aQ)
    (hcons : IsConsistentSectionOrbit F k orb h e)
    (hord_X : (if goNeg_out then a < J else J < a) ∧
      min aP aQ ≤ min J a ∧ max J a ≤ max aP aQ)
    (hother_far : ∀ t ∈ Set.Icc (min J a) (max J a), K_max < (t - (if isP then aQ else aP)).natAbs)
    (hv1 : norm2 v = 1) (hd_lb : 1 / Real.sqrt 2 ≤ d) (hhJ_nn : 0 ≤ h J)
    (hha_bd : |h a + (99 / 100 : ℝ) * x| ≤ C_B)
    (hmin_a : ∀ t : ℤ, min J a ≤ t → t ≤ max J a → h a ≤ h t)
    (hsb_X : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤ C_B * (2 + min ((t - aP).natAbs : ℝ) ((t - aQ).natAbs : ℝ)) ^ C_B)
    (hend_X_raw : ∀ t : ℤ, min aP aQ ≤ t → t ≤ max aP aQ →
      ((min (t - aP).natAbs (t - aQ).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ (99 / 100 : ℝ) * x + h t)
    (hsh_X_raw : ∀ t : ℤ, min J a ≤ t → t ≤ max J a →
      ∀ s : ℤ, min J t ≤ s → s ≤ max J t → (99 / 100 : ℝ) * x + h t ≤ lam * ((99 / 100 : ℝ) * x + h s) + C_B)
    (hdP_X : HasScaleTransferDisks F k orb aP ((M_idx + 1 : ℕ) : ℝ) C_B)
    (hdQ_X : HasScaleTransferDisks F k orb aQ ((M_idx + 1 : ℕ) : ℝ) C_B)
    (hx_big : 2 * M_X + 2 < x)
    (hdeep_arm : ∀ (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus) (h : ℤ → ℝ) (e : ℤ → ℝ × ℝ)
      (o_L o_R J : ℤ) (goNeg : Bool) (n_end n_split : ℕ) (v : ℝ × ℝ) (d M_cut : ℝ),
      n_split ≤ n_end → M_arm_X ≤ M_cut → norm2 v = 1 → 1 / Real.sqrt 2 ≤ d →
      (∀ t, ((F.sec k).returnDeriv (orb t)).det = 1) →
      (∀ t ∈ Set.Icc (min J (if goNeg then J - (n_end : ℤ) else J + (n_end : ℤ)))
          (max J (if goNeg then J - (n_end : ℤ) else J + (n_end : ℤ))),
        norm2 (e t) = 1 ∧ matApp ((F.sec k).returnDeriv (orb t)) (e t) = Real.exp (h (t + 1) - h t) • e (t + 1)) →
      (∀ t ∈ Set.Icc (min J (if goNeg then J - (n_end : ℤ) else J + (n_end : ℤ)))
          (max J (if goNeg then J - (n_end : ℤ) else J + (n_end : ℤ))),
        eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ (2 * C_B) * (2 + (min (t - o_L).natAbs (t - o_R).natAbs : ℝ)) ^ (2 * C_B)) →
      (∀ t ∈ Set.Icc (min J (if goNeg then J - (n_end : ℤ) else J + (n_end : ℤ)))
          (max J (if goNeg then J - (n_end : ℤ) else J + (n_end : ℤ))),
        ((min (t - o_L).natAbs (t - o_R).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ 1 * h t) →
      (∀ j ≤ n_end, ∀ l ≤ j, h (if goNeg then J - (j : ℤ) else J + (j : ℤ)) ≤
        (2 - (2 - lam) / 24) * h (if goNeg then J - (l : ℤ) else J + (l : ℤ)) + 2 * C_B) →
      (∀ j ≤ n_split, h (if goNeg then J - (n_split : ℤ) else J + (n_split : ℤ)) ≤ h (if goNeg then J - (j : ℤ) else J + (j : ℤ))) →
      (∀ j ≤ n_end, h (if goNeg then J - (n_end : ℤ) else J + (n_end : ℤ)) ≤ h (if goNeg then J - (j : ℤ) else J + (j : ℤ))) →
      M_cut ≤ h J → HasScaleTransferDisks F k orb o_L ((M_idx + 1 : ℕ) : ℝ) C_B →
      HasScaleTransferDisks F k orb o_R ((M_idx + 1 : ℕ) : ℝ) C_B →
      Nonempty (DeepArmMotionOutput F k orb h J goNeg n_end n_split v d ((2 - lam) / 1000) C_tr_X C_adj_X M_cut))
    (hT_unif : ∀ (DR : Torus → Matrix (Fin 2) (Fin 2) ℝ) (orb : ℤ → Torus) (h : ℤ → ℝ) (e : ℤ → ℝ × ℝ)
      (o_L o_R a b : ℤ) (m : ℝ), a ≤ b →
      (∀ t ∈ Set.Icc a b, (DR (orb t)).det = 1 ∧ norm2 (e t) = 1 ∧ matApp (DR (orb t)) (e t) = Real.exp (h (t + 1) - h t) • e (t + 1)) →
      (∀ t ∈ Set.Icc a b, eucOpNorm (DR (orb t)) ≤ (2 * C_B) * (2 + (min (t - o_L).natAbs (t - o_R).natAbs : ℝ)) ^ (2 * C_B)) →
      (∀ t ∈ Set.Icc a b, ((min (t - o_L).natAbs (t - o_R).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ 1 * h t) →
      (∀ t ∈ Set.Icc a b, m ≤ h t) →
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        eucOpNorm (transferMat DR orb s t) ≤ C_tr0 * (2 + |m|) ^ C_tr0 * Real.exp (h s + h t - 2 * m))
    (hhalf : ∀ m : ℝ, M_half ≤ m → m / 2 ≤ m - 2 - C_adj_X * Real.log (2 + m))
    (hsm_bd : ∀ m_r : ℝ, M_sm ≤ m_r →
      2 * (max (4 * Real.sqrt 2 * C_tr_X) C_tr_X + 1) * (2 + m_r) ^ (max (4 * Real.sqrt 2 * C_tr_X) C_tr_X + 1) *
        (C_tr0 * (2 + m_r) ^ C_tr0 * Real.exp (4 + C_B + (2 * C_adj_X) * Real.log (2 + m_r) - (2 - lam) * m_r)) *
        (R_X + 2) <
      (2 * (C_B * (2 + (C_B * (2 * m_r + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2)⁻¹) :
    let X_off := (99 / 100 : ℝ) * x
    ∃ out_X : DeepArmMotionOutput F k orb (fun t => h t + X_off) J goNeg_out
        (J - a).natAbs 0 v d ((2 - lam) / 1000) C_tr_X C_adj_X M_X,
      let s_last := Fin.last out_X.numBlocks
      let u_last := if goNeg_out then J - (out_X.idx s_last : ℤ) else J + (out_X.idx s_last : ℤ)
      1 ≤ (J - a).natAbs - out_X.idx s_last ∧
      (J - a).natAbs - out_X.idx s_last ≤ K_max ∧
      M_X / 2 ≤ h u_last + X_off ∧ h u_last + X_off ≤ M_X ∧
      (∀ w ∈ closedBall (0 : ℂ) (R_X + 1), norm2C (out_X.u_arm u_last w) < R_in / 2) ∧
      (∀ r' : Fin out_X.numBlocks,
        let u_r := if goNeg_out then J - (out_X.idx r'.castSucc : ℤ) else J + (out_X.idx r'.castSucc : ℤ)
        let u_next := if goNeg_out then J - (out_X.idx r'.succ : ℤ) else J + (out_X.idx r'.succ : ℤ)
        ∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next),
        ∀ j ∈ Finset.Icc (min u_r u_next) (max u_r u_next),
        ∀ w ∈ ball (0 : ℂ) (R_X + 2),
          norm2C (out_X.u_arm j w) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹) := by
  intro X_off
  set A_maj_X : ℝ := max (4 * Real.sqrt 2 * C_tr_X) C_tr_X + 1
  have hAmaj_X1 : 1 ≤ A_maj_X := by dsimp [A_maj_X]; linarith [le_max_right (4 * Real.sqrt 2 * C_tr_X) C_tr_X]
  have ha_end : (if goNeg_out then J - ((J - a).natAbs : ℤ) else J + ((J - a).natAbs : ℤ)) = a := by
    rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_X ⊢ <;> omega
  have hstep_mem : ∀ j ≤ (J - a).natAbs, min J a ≤ (if goNeg_out then J - (j : ℤ) else J + (j : ℤ)) ∧
      (if goNeg_out then J - (j : ℤ) else J + (j : ℤ)) ≤ max J a := fun j hj => by
    rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_X ⊢ <;> omega
  have hret_X : ∀ t : ℤ, eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤
      (2 * C_B) * (2 + (min (t - aP).natAbs (t - aQ).natAbs : ℝ)) ^ (2 * C_B) := fun t => by
    refine (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons t).trans ?_
    have hs := hsb_X t
    have hmn : (0 : ℝ) ≤ min ((t - aP).natAbs : ℝ) ((t - aQ).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith only [hmn] : (1 : ℝ) ≤ 2 + min _ _) (by linarith only [hCB1] : C_B ≤ 2 * C_B)
    calc 2 * (F.sec k).stepBound (orb t) ≤ (2 * C_B) * (2 + min ((t - aP).natAbs : ℝ) ((t - aQ).natAbs : ℝ)) ^ C_B := by nlinarith only [hs]
      _ ≤ (2 * C_B) * (2 + min ((t - aP).natAbs : ℝ) ((t - aQ).natAbs : ℝ)) ^ (2 * C_B) := mul_le_mul_of_nonneg_left hpow (by linarith only [hCB1])
  have hend_X : ∀ t ∈ Set.Icc (min J a) (max J a),
      ((min (t - aP).natAbs (t - aQ).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ 1 * (h t + X_off) := fun t ht => by
    simp only [Set.mem_Icc] at ht
    have h1 := hend_X_raw t (by omega) (by omega)
    dsimp only [X_off]; linarith only [h1]
  have hsh_X : ∀ j ≤ (J - a).natAbs, ∀ l ≤ j,
      h (if goNeg_out then J - (j : ℤ) else J + (j : ℤ)) + X_off ≤
        (2 - (2 - lam) / 24) * (h (if goNeg_out then J - (l : ℤ) else J + (l : ℤ)) + X_off) + 2 * C_B := fun j hj l hl => by
    set dj := if goNeg_out then J - (j : ℤ) else J + (j : ℤ)
    set dl := if goNeg_out then J - (l : ℤ) else J + (l : ℤ)
    have hdj := hstep_mem j hj; have hdl_a := hstep_mem l (le_trans hl hj)
    have hdl : min J dj ≤ dl ∧ dl ≤ max J dj := by
      dsimp only [dj, dl]; rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] <;> omega
    have h1 := hsh_X_raw dj hdj.1 hdj.2 dl hdl.1 hdl.2
    have hlb : -C_B ≤ h dl + X_off := by linarith only [hmin_a dl hdl_a.1 hdl_a.2, neg_abs_le (h a + X_off), hha_bd]
    dsimp only [X_off] at hlb ⊢; nlinarith only [h1, hlb, hlam1, hlam2, hCB1]
  have hcons_H : ∀ t ∈ Set.Icc (min J a) (max J a),
      norm2 (e t) = 1 ∧ matApp ((F.sec k).returnDeriv (orb t)) (e t) = Real.exp ((h (t + 1) + X_off) - (h t + X_off)) • e (t + 1) :=
    fun t _ => ⟨(hcons.2 t).2.2.2.2.1, by rw [add_sub_add_right_eq_sub]; exact (hcons.2 t).2.2.2.2.2.1⟩
  obtain ⟨out_X⟩ := hdeep_arm F k orb (fun t => h t + X_off) e aP aQ J goNeg_out (J - a).natAbs 0 v d M_X
    (Nat.zero_le _) hMX_arm hv1 hd_lb (fun t => (hcons.2 t).2.2.2.1)
    (fun t ht => hcons_H t (by rwa [ha_end] at ht)) (fun t _ => hret_X t)
    (fun t ht => hend_X t (by rwa [ha_end] at ht)) hsh_X
    (fun j hj => by rw [Nat.eq_zero_of_le_zero hj])
    (fun j hj => by rw [ha_end]; linarith only [hmin_a _ (hstep_mem j hj).1 (hstep_mem j hj).2])
    (by dsimp only [X_off]; linarith only [hhJ_nn, hx_big, hMX4]) hdP_X hdQ_X
  set s_last := Fin.last out_X.numBlocks
  set u_last := if goNeg_out then J - (out_X.idx s_last : ℤ) else J + (out_X.idx s_last : ℤ)
  have hnb_pos : 0 < out_X.numBlocks := by
    by_contra h0; push Not at h0
    have hnb0 : out_X.numBlocks = 0 := Nat.eq_zero_of_le_zero h0
    have hidx0 : out_X.idx s_last = 0 := by rw [show s_last = 0 from Fin.ext (by simp [s_last, hnb0]), out_X.idx_zero]
    rcases out_X.last_stop with hstop | hstop
    · rw [hidx0] at hstop; rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;>
        simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_X <;> omega
    · rw [hidx0] at hstop; simp only [Nat.cast_zero, sub_zero, add_zero, ite_self] at hstop
      dsimp only [X_off] at hstop; linarith only [hstop, hhJ_nn, hx_big, hMX4]
  have hHlast_lb : M_X / 2 ≤ h u_last + X_off := by
    let r_prev : Fin out_X.numBlocks := ⟨out_X.numBlocks - 1, Nat.sub_lt hnb_pos zero_lt_one⟩
    have hdeep := out_X.boundary_deep r_prev
    have hdrop := (out_X.boundary_drop r_prev).1
    rw [show r_prev.succ = s_last from Fin.ext (by simp [r_prev, s_last]; omega)] at hdrop
    dsimp only [u_last] at hdrop ⊢; linarith only [hdeep, hdrop, hhalf _ (le_trans hMX_half hdeep.le)]
  have hidx_lt : out_X.idx s_last < (J - a).natAbs := by
    refine lt_of_le_of_ne (out_X.idx_le s_last) fun heq => ?_
    have hu_eq : u_last = a := by dsimp only [u_last]; rw [heq, ha_end]
    rw [hu_eq] at hHlast_lb; linarith only [hHlast_lb, le_abs_self (h a + X_off), hha_bd, hMX_CB]
  have hHlast_ub : h u_last + X_off ≤ M_X := out_X.last_stop.resolve_left hidx_lt.ne
  have hK_le : (J - a).natAbs - out_X.idx s_last ≤ K_max := by
    have hul_mem := hstep_mem (out_X.idx s_last) (out_X.idx_le s_last)
    have hend_ul := hend_X u_last hul_mem
    have hmin_nn : 0 ≤ min ((u_last - aP).natAbs : ℝ) ((u_last - aQ).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmin_rpow : min ((u_last - aP).natAbs : ℝ) ((u_last - aQ).natAbs : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (M_X + C_B) :=
      ((div_le_iff₀ (by linarith only [hCB1])).mp (by linarith only [hend_ul, hHlast_ub])).trans_eq (mul_comm _ _)
    have hmin_le : min ((u_last - aP).natAbs : ℝ) ((u_last - aQ).natAbs : ℝ) ≤ (C_B * (M_X + C_B)) ^ (5 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hmin_nn _) hmin_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
      rwa [← Real.rpow_mul hmin_nn, show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hmin_nat : min (u_last - aP).natAbs (u_last - aQ).natAbs ≤ K_max := by
      have h1 : min ((u_last - aP).natAbs : ℝ) ((u_last - aQ).natAbs : ℝ) ≤ (K_max : ℝ) := by
        rw [hKmax_eq]; exact hmin_le.trans (by push_cast; linarith [Nat.le_ceil ((C_B * (M_X + C_B)) ^ (5 / 4 : ℝ))])
      rw [← Nat.cast_min] at h1; exact_mod_cast h1
    have hother_gt : K_max < (u_last - (if isP then aQ else aP)).natAbs := hother_far u_last hul_mem
    have hdist_a : (u_last - a).natAbs = (J - a).natAbs - out_X.idx s_last := by
      have hle := out_X.idx_le s_last
      dsimp only [u_last]; rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;>
        simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_X ⊢ <;> omega
    rw [← hdist_a, ha_eq]; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at hother_gt ⊢ <;> omega
  have hball_ul : ∀ w ∈ closedBall (0 : ℂ) (R_X + 1), norm2C (out_X.u_arm u_last w) < R_in / 2 := fun w hw => by
    have hw_in : w ∈ ball (0 : ℂ) (Real.exp (8 * ((2 - lam) / 1000) * (h u_last + X_off))) := by
      rw [mem_ball, dist_zero_right]; rw [mem_closedBall, dist_zero_right] at hw
      have h1 : Real.log (R_X + 3) < 8 * deg.κ * (h u_last + X_off) := by
        have := (div_le_iff₀ (by have := deg.hκ_pos; positivity : 0 < 2 * deg.κ)).mp (by linarith only [hMX_RX] : Real.log (R_X + 3) / (2 * deg.κ) ≤ M_X / 2 - 1)
        nlinarith only [this, hHlast_lb, deg.hκ_pos, hMX4]
      have h2 : R_X + 3 < Real.exp (8 * deg.κ * (h u_last + X_off)) := by
        rw [← Real.exp_log (by linarith only [hRX] : 0 < R_X + 3)]; exact Real.exp_lt_exp.mpr h1
      rw [← deg.hκ_eq]; linarith only [hw, h2]
    have hbd := ((out_X.boundary_bounds s_last).2.2.2.1 w hw_in).2
    have hpow : (2 + (h u_last + X_off)) ^ A_maj_X ≤ (2 + M_X) ^ A_maj_X :=
      Real.rpow_le_rpow (by linarith only [hHlast_lb, hMX4]) (by linarith only [hHlast_ub]) (by linarith only [hAmaj_X1])
    have hexp1 : Real.exp (-(h u_last + X_off)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hHlast_lb, hMX4])
    have hw_le : ‖w‖ ≤ R_X + 1 := by simpa [mem_closedBall, dist_zero_right] using hw
    have h1 : A_maj_X * (2 + (h u_last + X_off)) ^ A_maj_X * Real.exp (-(h u_last + X_off)) * ‖w‖ ≤
        A_maj_X * (2 + M_X) ^ A_maj_X * (R_X + 2) := by
      calc _ ≤ A_maj_X * (2 + M_X) ^ A_maj_X * 1 * (R_X + 2) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by linarith only [hAmaj_X1])) hexp1 (Real.exp_pos _).le (by positivity))
              (by linarith only [hw_le]) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    rw [hRin_eq]; linarith only [hbd, h1]
  have hdeep_sm : ∀ r' : Fin out_X.numBlocks,
      let u_r := if goNeg_out then J - (out_X.idx r'.castSucc : ℤ) else J + (out_X.idx r'.castSucc : ℤ)
      let u_next := if goNeg_out then J - (out_X.idx r'.succ : ℤ) else J + (out_X.idx r'.succ : ℤ)
      ∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), ∀ j ∈ Finset.Icc (min u_r u_next) (max u_r u_next),
      ∀ w ∈ ball (0 : ℂ) (R_X + 2), norm2C (out_X.u_arm j w) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := fun r' => by
    intro u_r u_next i hi j hj w hw
    have hm_r_gt : M_X < h u_r + X_off := out_X.boundary_deep r'
    have hdrop_r := out_X.boundary_drop r'
    have hnext_lb : (h u_r + X_off) / 2 ≤ h u_next + X_off := le_trans (hhalf _ (le_trans hMX_half hm_r_gt.le)) hdrop_r.1
    have hle1 := out_X.idx_le r'.castSucc; have hle2 := out_X.idx_le r'.succ
    have hlt12 : out_X.idx r'.castSucc < out_X.idx r'.succ := out_X.idx_strictMono Fin.castSucc_lt_succ
    have hseg_sub : ∀ t ∈ Set.Icc (min u_r u_next) (max u_r u_next), t ∈ Set.Icc (min J a) (max J a) := fun t ht => by
      simp only [Set.mem_Icc, u_r, u_next] at ht ⊢
      rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_X ht ⊢ <;> omega
    have hseg_min : ∀ t ∈ Set.Icc (min u_r u_next) (max u_r u_next), h u_next + X_off ≤ h t + X_off := fun t ht => by
      have hidx_t : ∃ kt ≤ out_X.idx r'.succ, (if goNeg_out then J - (kt : ℤ) else J + (kt : ℤ)) = t := by
        simp only [Set.mem_Icc, u_r, u_next] at ht
        rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at ht ⊢
        · exact ⟨(J - t).toNat, by omega, by omega⟩
        · exact ⟨(t - J).toNat, by omega, by omega⟩
      obtain ⟨kt, hkt, hkt_eq⟩ := hidx_t; have := out_X.boundary_running_min r'.succ kt hkt; rwa [hkt_eq] at this
    have hseg_max : ∀ t ∈ Set.Icc (min u_r u_next) (max u_r u_next), h t + X_off ≤ lam * (h u_r + X_off) + C_B := fun t ht => by
      have h1 := hseg_sub t ht; simp only [Set.mem_Icc] at h1
      have hur_bt : min J t ≤ u_r ∧ u_r ≤ max J t := by
        simp only [Set.mem_Icc, u_r, u_next] at ht ⊢
        rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_X ht ⊢ <;> omega
      dsimp only [X_off]; linarith only [hsh_X_raw t h1.1 h1.2 u_r hur_bt.1 hur_bt.2]
    have hur_pos : 0 < h u_r + X_off := by linarith only [hm_r_gt, hMX4]
    have hT_rj : eucOpNorm (transferMat (F.sec k).returnDeriv orb u_r j) ≤
        C_tr0 * (2 + (h u_r + X_off)) ^ C_tr0 *
          Real.exp ((h u_r + X_off) + (lam * (h u_r + X_off) + C_B) - 2 * (h u_r + X_off - 2 - C_adj_X * Real.log (2 + (h u_r + X_off)))) := by
      have hT := hT_unif (F.sec k).returnDeriv orb (fun t => h t + X_off) e aP aQ
        (min u_r u_next) (max u_r u_next) (h u_next + X_off) min_le_max
        (fun t ht => ⟨(hcons.2 t).2.2.2.1, hcons_H t (hseg_sub t ht)⟩)
        (fun t _ => hret_X t) (fun t ht => hend_X t (hseg_sub t ht)) hseg_min
        u_r ⟨min_le_left _ _, le_max_left _ _⟩ j (Finset.mem_Icc.mp hj)
      have habs_m : |h u_next + X_off| ≤ h u_r + X_off := by rw [abs_of_nonneg (by linarith only [hnext_lb, hm_r_gt, hMX4])]; exact hdrop_r.2
      have hpow_m := Real.rpow_le_rpow (by positivity) (by linarith only [habs_m] : 2 + |h u_next + X_off| ≤ 2 + (h u_r + X_off)) (by linarith only [hCtr01])
      have hexp_le := Real.exp_le_exp.mpr (by linarith only [hseg_max j (Finset.mem_Icc.mp hj), hdrop_r.1] :
        (h u_r + X_off) + (h j + X_off) - 2 * (h u_next + X_off) ≤
        (h u_r + X_off) + (lam * (h u_r + X_off) + C_B) - 2 * (h u_r + X_off - 2 - C_adj_X * Real.log (2 + (h u_r + X_off))))
      exact hT.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow_m (by linarith only [hCtr01])) hexp_le (Real.exp_pos _).le (by positivity))
    have hw_in : w ∈ ball (0 : ℂ) (Real.exp (8 * ((2 - lam) / 1000) * (h u_r + X_off))) := by
      rw [mem_ball, dist_zero_right] at hw ⊢
      have h1 : Real.log (R_X + 3) < 8 * deg.κ * (h u_r + X_off) := by
        have := (div_le_iff₀ (by have := deg.hκ_pos; positivity : 0 < 2 * deg.κ)).mp (by linarith only [hMX_RX] : Real.log (R_X + 3) / (2 * deg.κ) ≤ M_X / 2 - 1)
        nlinarith only [this, hm_r_gt, deg.hκ_pos, hMX4]
      have h2 : R_X + 3 < Real.exp (8 * deg.κ * (h u_r + X_off)) := by
        rw [← Real.exp_log (by linarith only [hRX] : 0 < R_X + 3)]; exact Real.exp_lt_exp.mpr h1
      rw [← deg.hκ_eq]; linarith only [hw, h2]
    have hsb_i : (F.sec k).stepBound (orb i) ≤ C_B * (2 + (C_B * (2 * (h u_r + X_off) + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B := by
      have h1 := hsb_X i
      have hmin_nn : 0 ≤ min ((i - aP).natAbs : ℝ) ((i - aQ).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hmin_rpow : min ((i - aP).natAbs : ℝ) ((i - aQ).natAbs : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (2 * (h u_r + X_off) + 2 * C_B) :=
        ((div_le_iff₀ (by linarith only [hCB1])).mp (by
          nlinarith only [hend_X i (hseg_sub i (Finset.mem_Icc.mp hi)), hseg_max i (Finset.mem_Icc.mp hi), hlam2, hm_r_gt, hMX4])).trans_eq (mul_comm _ _)
      have hmin_le : min ((i - aP).natAbs : ℝ) ((i - aQ).natAbs : ℝ) ≤ (C_B * (2 * (h u_r + X_off) + 2 * C_B)) ^ (5 / 4 : ℝ) := by
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hmin_nn _) hmin_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
        rwa [← Real.rpow_mul hmin_nn, show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hmin_nn]) (by linarith only [hmin_le]) (by linarith only [hCB1])) (by linarith only [hCB1]))
    have hsb_pos : 0 < (F.sec k).stepBound (orb i) := by
      have h2 := eucOpNorm_returnDeriv_le_two_mul_stepBound hcons i
      have h3 := norm2_matApp_le_eucOpNorm ((F.sec k).returnDeriv (orb i)) (e i)
      rw [(hcons.2 i).2.2.2.2.2.1, (hcons.2 i).2.2.2.2.1, mul_one, norm2_exp_smul_unit (hcons.2 (i + 1)).2.2.2.2.1] at h3
      linarith only [h2, h3, Real.exp_pos (h (i + 1) - h i)]
    have hw_lt : ‖w‖ ≤ R_X + 2 := (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < R_X + 2).le
    calc norm2C (out_X.u_arm j w)
        ≤ 2 * A_maj_X * (2 + (h u_r + X_off)) ^ A_maj_X * eucOpNorm (transferMat (F.sec k).returnDeriv orb u_r j) *
            Real.exp (-(h u_r + X_off)) * ‖w‖ := (((out_X.block_bounds r').1 j hj).2.2.2.1 w hw_in).2
      _ ≤ 2 * A_maj_X * (2 + (h u_r + X_off)) ^ A_maj_X *
            (C_tr0 * (2 + (h u_r + X_off)) ^ C_tr0 *
              Real.exp ((h u_r + X_off) + (lam * (h u_r + X_off) + C_B) -
                2 * (h u_r + X_off - 2 - C_adj_X * Real.log (2 + (h u_r + X_off))))) *
            Real.exp (-(h u_r + X_off)) * (R_X + 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_rj (by positivity)) (Real.exp_pos _).le) hw_lt (norm_nonneg w) (by positivity)
      _ = 2 * A_maj_X * (2 + (h u_r + X_off)) ^ A_maj_X *
            (C_tr0 * (2 + (h u_r + X_off)) ^ C_tr0 *
              Real.exp (4 + C_B + (2 * C_adj_X) * Real.log (2 + (h u_r + X_off)) - (2 - lam) * (h u_r + X_off))) *
            (R_X + 2) := by
          have hexp_comb : Real.exp ((h u_r + X_off) + (lam * (h u_r + X_off) + C_B) -
              2 * (h u_r + X_off - 2 - C_adj_X * Real.log (2 + (h u_r + X_off)))) * Real.exp (-(h u_r + X_off)) =
              Real.exp (4 + C_B + (2 * C_adj_X) * Real.log (2 + (h u_r + X_off)) - (2 - lam) * (h u_r + X_off)) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination (2 * A_maj_X * (2 + (h u_r + X_off)) ^ A_maj_X * C_tr0 * (2 + (h u_r + X_off)) ^ C_tr0 * (R_X + 2)) * hexp_comb
      _ < (2 * (C_B * (2 + (C_B * (2 * (h u_r + X_off) + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2)⁻¹ := hsm_bd _ (le_trans hMX_sm hm_r_gt.le)
      _ ≤ (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsb_pos.le hsb_i 2) zero_le_two)
  exact ⟨out_X, Nat.sub_pos_of_lt hidx_lt, hK_le, hHlast_lb, hHlast_ub, hball_ul, hdeep_sm⟩

/-- Pointwise `X`-outer arm output predicate at index `n` with fixed terminal depth `K_fix`. -/
def XArmOutAt {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (r c : ℕ) (isP : Bool) (R_X C_tr_X C_adj_X M_X R_in : ℝ) (K_fix n : ℕ) : Prop :=
  let J := if isP then T.dateP n r c ω else T.dateQ n r c ω
  let a := if isP then T.extP_X n r c ω else T.extQ_X n r c ω
  let v := if isP then T.axisP n ω else T.axisQ n ω
  let d := det2 (T.mainVec n r c ω J) v
  let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
  let k := ks (T.sub n); let x := T.x_off n ω; let X_off := (99 / 100 : ℝ) * x
  let orb := T.mainOrb n r c ω; let h := T.mainH n r c ω
  ∃ out_X : DeepArmMotionOutput F k orb (fun t => h t + X_off) J goNeg_out
      (J - a).natAbs 0 v d ((2 - T.lam) / 1000) C_tr_X C_adj_X M_X,
    let s_last := Fin.last out_X.numBlocks
    let u_last := if goNeg_out then J - (out_X.idx s_last : ℤ) else J + (out_X.idx s_last : ℤ)
    (J - a).natAbs - out_X.idx s_last = K_fix ∧ u_last = inwardDate a goNeg_out K_fix ∧
    M_X / 2 ≤ h u_last + X_off ∧ h u_last + X_off ≤ M_X ∧
    (∀ w ∈ closedBall (0 : ℂ) (R_X + 1), norm2C (out_X.u_arm u_last w) < R_in / 2) ∧
    (∀ r' : Fin out_X.numBlocks,
      let u_r := if goNeg_out then J - (out_X.idx r'.castSucc : ℤ) else J + (out_X.idx r'.castSucc : ℤ)
      let u_next := if goNeg_out then J - (out_X.idx r'.succ : ℤ) else J + (out_X.idx r'.succ : ℤ)
      ∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), ∀ j ∈ Finset.Icc (min u_r u_next) (max u_r u_next),
      ∀ w ∈ ball (0 : ℂ) (R_X + 2), norm2C (out_X.u_arm j w) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹)

/-- Build the `X`-outer arm `out_X` (`H_X = h + 99 x / 100`) at fixed cutoff `M_X`, extract a
sub-subsequence `σ = ψ ∘ φ` with converging anchor `S_a` and constant terminal depth `K_fix ≥ 1`,
construct terminal outward maps `Ψ` on `ball 0 R_in`, and establish the uniform deep-step
`< (2 B_z²)⁻¹` bound on `ball 0 (R_X + 2)`. -/
theorem build_X_arm_subseq {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) (isP : Bool)
    {R_X : ℝ} (hRX : 1 ≤ R_X) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    let a_n : ℕ → ℤ := fun n => if isP then T.extP_X n r c ω else T.extQ_X n r c ω
    let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (S_a : ConvergingExteriorSeq F)
        (C_tr_X C_adj_X M_X C_B R_in : ℝ) (K_fix : ℕ)
        (Ψ : ℕ → ℕ → ℂ × ℂ → ℂ × ℂ) (R_out : ℕ → ℝ),
        S_a.D_plus = D_plus ∧ S_a.D_minus = D_minus ∧
        S_a.ks = (fun m => ks (T.sub (ψ (φ m)))) ∧
        S_a.orb = (fun m => T.mainOrb (ψ (φ m)) r c ω) ∧
        S_a.o_ext = (fun m => a_n (ψ (φ m))) ∧
        S_a.inwardFwd = goNeg_out ∧
        1 ≤ C_tr_X ∧ 1 ≤ C_adj_X ∧ 4 ≤ M_X ∧ 1 ≤ C_B ∧ 0 < R_in ∧ 1 ≤ K_fix ∧
        Real.log 8 / (15 * deg.κ) + 1 ≤ M_X / 2 ∧
        Real.log (R_X + 3) / (2 * deg.κ) + 1 ≤ M_X / 2 ∧
        (∀ j ≤ K_fix, 0 < R_out j) ∧ (∀ m, Ψ m K_fix = id) ∧
        (∀ j ≤ K_fix, ∀ᶠ m in atTop, DifferentiableOn ℂ (Ψ m j) (ball ((0 : ℂ), (0 : ℂ)) R_in)) ∧
        (∀ j ≤ K_fix, TendstoUniformlyOn (fun m => Ψ m j)
          (outLimComp S_a.D_plus S_a.D_minus S_a.s₀ S_a.inwardFwd S_a.i₀ S_a.q₀ S_a.p₀ K_fix j)
          atTop (closedBall ((0 : ℂ), (0 : ℂ)) R_in)) ∧
        (∀ j ≤ K_fix, ∀ᶠ m in atTop, Ψ m j (0, 0) = (0, 0)) ∧
        (∀ j ≤ K_fix, ∀ᶠ m in atTop, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ m j ζ‖ < R_out j) ∧
        (∀ j ≤ K_fix, ∀ᶠ m in atTop, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in →
          (Ψ m j (u, v)).1.im = 0 ∧ (Ψ m j (u, v)).2.im = 0) ∧
        (∀ j ≤ K_fix, ∀ᶠ m in atTop, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in, cJacDet (Ψ m j) ζ = 1) ∧
        (∀ j < K_fix, ∀ᶠ m in atTop, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in,
          if goNeg_out then
            centeredSectionLiftStep F (S_a.ks m) (S_a.orb m (inwardDate (S_a.o_ext m) true j)) (Ψ m j ζ) = Ψ m (j + 1) ζ
          else
            Ψ m j ζ = centeredSectionLiftStep F (S_a.ks m) (S_a.orb m (inwardDate (S_a.o_ext m) false (j + 1))) (Ψ m (j + 1) ζ)) ∧
        ∀ᶠ m in atTop, XArmOutAt T ω r c isP R_X C_tr_X C_adj_X M_X R_in K_fix (ψ (φ m)) := by
  intro a_n goNeg_out
  let J_n : ℕ → ℤ := fun n => if isP then T.dateP n r c ω else T.dateQ n r c ω
  let v_n : ℕ → ℝ × ℝ := fun n => if isP then T.axisP n ω else T.axisQ n ω
  let d_n : ℕ → ℝ := fun n => det2 (T.mainVec n r c ω (J_n n)) (v_n n)
  obtain ⟨φ₁, hφ₁, S_a1, hSa1_Dp, hSa1_Dm, hSa1_ks, hSa1_orb, hSa1_o, hSa1_fwd⟩ :=
    exists_converging_subseq_at_a hSplit hC T hks_pos hks_lim hDp hDm hω hr hc isP hψ
  let σ₁ : ℕ → ℕ := fun m => ψ (φ₁ m)
  have hσ₁ : StrictMono σ₁ := hψ.comp hφ₁
  obtain ⟨C_B, _, n₀, hCB1, _, hlaw⟩ := hω.array_laws
  have hW1 : (1 : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M_idx
  obtain ⟨C_tr_X, C_adj_X, M_arm_X, hCtr_X1, hCadj_X1, _, hdeep_arm⟩ :=
    deep_arm_motion (C_s := 2 * C_B) (C_e := C_B) (K_end := 1) (C_sh := 2 * C_B)
      (lam := T.lam) (W_const := ((M_idx + 1 : ℕ) : ℝ)) (m_disk_cut := C_B)
      (by linarith) hCB1 le_rfl (by linarith) T.lam_ge_one T.lam_lt_two hW1
  obtain ⟨C_tr0, hCtr01, hT_unif⟩ := transferMat_height_bound (C_s := 2 * C_B) (C_e := C_B) (K_end := 1) (by linarith) hCB1 le_rfl
  obtain ⟨M_half, hMhalf4, hhalf⟩ := exists_log_half_threshold hCadj_X1
  let A_maj_X : ℝ := max (4 * Real.sqrt 2 * C_tr_X) C_tr_X + 1
  have hAmaj_X1 : 1 ≤ A_maj_X := by dsimp [A_maj_X]; linarith [le_max_right (4 * Real.sqrt 2 * C_tr_X) C_tr_X]
  obtain ⟨M_sm, _, hsm_bd⟩ := exists_deep_small_cutoff hCB1 hCtr01 hAmaj_X1 T.lam_lt_two hRX
  let M_X : ℝ := max M_arm_X (max M_half (max M_sm (max (2 * C_B + 4)
    (max (2 * (Real.log 8 / (15 * deg.κ) + 1)) (2 * (Real.log (R_X + 3) / (2 * deg.κ) + 1))))))
  have hMX4 : 4 ≤ M_X := le_trans hMhalf4 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMX_arm : M_arm_X ≤ M_X := le_max_left _ _; have hMX_half : M_half ≤ M_X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMX_sm : M_sm ≤ M_X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMX_CB : 2 * C_B + 4 ≤ M_X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hMX_8 : Real.log 8 / (15 * deg.κ) + 1 ≤ M_X / 2 := by
    have : 2 * (Real.log 8 / (15 * deg.κ) + 1) ≤ M_X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))); linarith only [this]
  have hMX_RX : Real.log (R_X + 3) / (2 * deg.κ) + 1 ≤ M_X / 2 := by
    have : 2 * (Real.log (R_X + 3) / (2 * deg.κ) + 1) ≤ M_X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))); linarith only [this]
  let K_max : ℕ := Nat.ceil ((C_B * (M_X + C_B)) ^ (5 / 4 : ℝ)) + 1
  let R_in : ℝ := 2 * A_maj_X * (2 + M_X) ^ A_maj_X * (R_X + 2) + 2; have hRin_pos : 0 < R_in := by dsimp [R_in]; positivity
  have hdist_both := dist_peak_ext_X_tendsto_atTop T hω hr hc
  have hdist_other : Tendsto (fun m =>
      ((if isP then T.dateQ (σ₁ m) r c ω else T.dateP (σ₁ m) r c ω) -
        (if isP then T.extQ_X (σ₁ m) r c ω else T.extP_X (σ₁ m) r c ω)).natAbs) atTop atTop := by
    cases isP; exact hdist_both.1.comp hσ₁.tendsto_atTop; exact hdist_both.2.comp hσ₁.tendsto_atTop
  have hout_ev : ∀ᶠ m in atTop,
      let n := σ₁ m; let k := ks (T.sub n); let x := T.x_off n ω; let X_off := (99 / 100 : ℝ) * x
      let orb := T.mainOrb n r c ω; let h := T.mainH n r c ω
      ∃ out_X : DeepArmMotionOutput F k orb (fun t => h t + X_off) (J_n n) goNeg_out
          (J_n n - a_n n).natAbs 0 (v_n n) (d_n n) ((2 - T.lam) / 1000) C_tr_X C_adj_X M_X,
        let s_last := Fin.last out_X.numBlocks
        let u_last := if goNeg_out then J_n n - (out_X.idx s_last : ℤ) else J_n n + (out_X.idx s_last : ℤ)
        1 ≤ (J_n n - a_n n).natAbs - out_X.idx s_last ∧ (J_n n - a_n n).natAbs - out_X.idx s_last ≤ K_max ∧
        M_X / 2 ≤ h u_last + X_off ∧ h u_last + X_off ≤ M_X ∧
        (∀ w ∈ closedBall (0 : ℂ) (R_X + 1), norm2C (out_X.u_arm u_last w) < R_in / 2) ∧
        (∀ r' : Fin out_X.numBlocks,
          let u_r := if goNeg_out then J_n n - (out_X.idx r'.castSucc : ℤ) else J_n n + (out_X.idx r'.castSucc : ℤ)
          let u_next := if goNeg_out then J_n n - (out_X.idx r'.succ : ℤ) else J_n n + (out_X.idx r'.succ : ℤ)
          ∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), ∀ j ∈ Finset.Icc (min u_r u_next) (max u_r u_next),
          ∀ w ∈ ball (0 : ℂ) (R_X + 2), norm2C (out_X.u_arm j w) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹) := by
    filter_upwards [hσ₁.tendsto_atTop.eventually (eventually_ge_atTop n₀),
      ((goodOmega_x_off_top hω).1.comp hσ₁.tendsto_atTop).eventually (eventually_gt_atTop (2 * M_X + 2)),
      hdist_other.eventually (eventually_gt_atTop K_max)] with m hn hx_big hdist_gt
    have hL := hlaw (σ₁ m) hn; have hrc := hL.2.2.2.2.2.2.2.2.2 r hr c hc; have hord := hrc.2.2.1
    refine build_X_arm_pointwise (M_idx := M_idx) T.lam_ge_one T.lam_lt_two deg hRX hCB1 hCtr_X1 hCtr01 hMX4
      hMX_arm hMX_half hMX_sm hMX_CB hMX_RX rfl rfl rfl hrc.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun t => (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t).2)
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hx_big hdeep_arm hT_unif hhalf hsm_bd
    · dsimp only [J_n, a_n, goNeg_out]; rcases Bool.eq_false_or_eq_true isP with hi | hi <;>
        rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;> simp only [hi, hpl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
    · intro t ht; simp only [Set.mem_Icc, J_n, a_n] at ht; rcases Bool.eq_false_or_eq_true isP with hi | hi <;>
        rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;> simp only [hi, hpl, Bool.false_eq_true, ↓reduceIte] at hord ht hdist_gt ⊢ <;> omega
    · dsimp [v_n]; cases isP; exact hL.2.2.2.2.2.2.1; exact hL.2.2.2.2.2.1
    · dsimp [d_n, J_n, v_n]; cases isP; exact hrc.2.2.2.2.2.2.1; exact hrc.2.2.2.2.2.1
    · dsimp only [J_n]; cases isP
      · exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (T.dateQ (σ₁ m) r c ω) (by omega) (by omega)).1
      · exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (T.dateP (σ₁ m) r c ω) (by omega) (by omega)).1
    · dsimp only [a_n]; cases isP; exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · intro t ht1 ht2; dsimp only [J_n, a_n] at ht1 ht2 ⊢; cases isP
      · exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht1 ht2
      · exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht1 ht2
    · intro t ht1 ht2 s hs1 hs2; dsimp only [J_n, a_n] at ht1 ht2 hs1 hs2 ⊢; cases isP <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at ht1 ht2 hs1 hs2 ⊢
      · exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)).2 s hs1 hs2
      · exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)).2 s hs1 hs2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hout_ev
  let f_K : ℕ → Fin (K_max + 1) := fun m =>
    let hm := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
    ⟨(J_n (σ₁ (m + N₀)) - a_n (σ₁ (m + N₀))).natAbs - hm.choose.idx (Fin.last hm.choose.numBlocks),
      Nat.lt_succ_of_le hm.choose_spec.2.1⟩
  obtain ⟨K_fin, hK_inf⟩ := Finite.exists_infinite_fiber f_K
  have hK_inf' : Set.Infinite {j : ℕ | f_K j = K_fin} := Set.infinite_coe_iff.mp hK_inf
  let φ₂ : ℕ → ℕ := fun m => Nat.nth (fun j => f_K j = K_fin) m + N₀
  have hφ₂ : StrictMono φ₂ := fun i j hij => Nat.add_lt_add_right (Nat.nth_strictMono hK_inf' hij) N₀
  have hφ₂_eq : ∀ m, f_K (Nat.nth (fun j => f_K j = K_fin) m) = K_fin := fun m => Nat.nth_mem_of_infinite hK_inf' m
  have hK_ge1 : 1 ≤ K_fin.val := by
    have hval := congrArg Fin.val (hφ₂_eq 0)
    dsimp only [f_K] at hval; rw [← hval]
    exact (hN₀ (Nat.nth (fun j => f_K j = K_fin) 0 + N₀) (Nat.le_add_left _ _)).choose_spec.1
  let S_a : ConvergingExteriorSeq F := ConvergingExteriorSeq.subseq S_a1 hφ₂
  obtain ⟨Ψ, R_out, hRout_pos, hΨ_id, hΨ_diff, hΨ_unif, hΨ_0, hΨ_bd, hΨ_real, hΨ_det, hΨ_step, _⟩ :=
    exists_terminal_outward_maps hC S_a K_fin.val R_in hRin_pos
  have hSa_ks : S_a.ks = (fun m => ks (T.sub (ψ ((φ₁ ∘ φ₂) m)))) := by funext m; exact congrFun hSa1_ks (φ₂ m)
  have hSa_orb : S_a.orb = (fun m => T.mainOrb (ψ ((φ₁ ∘ φ₂) m)) r c ω) := by funext m; exact congrFun hSa1_orb (φ₂ m)
  have hSa_o : S_a.o_ext = (fun m => a_n (ψ ((φ₁ ∘ φ₂) m))) := by funext m; exact congrFun hSa1_o (φ₂ m)
  have hΨ_step' : ∀ j < K_fin.val, ∀ᶠ m in atTop, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in,
      if goNeg_out then centeredSectionLiftStep F (S_a.ks m) (S_a.orb m (inwardDate (S_a.o_ext m) true j)) (Ψ m j ζ) = Ψ m (j + 1) ζ
      else Ψ m j ζ = centeredSectionLiftStep F (S_a.ks m) (S_a.orb m (inwardDate (S_a.o_ext m) false (j + 1))) (Ψ m (j + 1) ζ) :=
    fun j hj => by simpa only [S_a, ConvergingExteriorSeq.subseq, hSa1_fwd] using hΨ_step j hj
  have hord_ev2 : ∀ᶠ m in atTop, if goNeg_out then a_n (σ₁ (φ₂ m)) < J_n (σ₁ (φ₂ m)) else J_n (σ₁ (φ₂ m)) < a_n (σ₁ (φ₂ m)) :=
    ((hσ₁.comp hφ₂).tendsto_atTop.eventually (eventually_ge_atTop n₀)).mono fun m hm => by
      have hord := ((hlaw _ hm).2.2.2.2.2.2.2.2.2 r hr c hc).2.2.1
      dsimp only [Function.comp_def] at hord
      dsimp only [J_n, a_n, goNeg_out]; rcases Bool.eq_false_or_eq_true isP with hi | hi <;>
        rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;> simp only [hi, hpl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have hout_final : ∀ᶠ m in atTop, XArmOutAt T ω r c isP R_X C_tr_X C_adj_X M_X R_in K_fin.val (ψ ((φ₁ ∘ φ₂) m)) :=
    hord_ev2.mono fun m hord_m => by
      have hm := hN₀ (φ₂ m) (Nat.le_add_left _ _)
      have hval : (J_n (σ₁ (φ₂ m)) - a_n (σ₁ (φ₂ m))).natAbs - hm.choose.idx (Fin.last hm.choose.numBlocks) = K_fin.val :=
        congrArg Fin.val (hφ₂_eq m)
      have hu_eq : (if goNeg_out then J_n (σ₁ (φ₂ m)) - (hm.choose.idx (Fin.last hm.choose.numBlocks) : ℤ)
          else J_n (σ₁ (φ₂ m)) + (hm.choose.idx (Fin.last hm.choose.numBlocks) : ℤ)) =
          inwardDate (a_n (σ₁ (φ₂ m))) goNeg_out K_fin.val := by
        have hle := hm.choose.idx_le (Fin.last hm.choose.numBlocks)
        rw [← hval]; unfold inwardDate
        rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;>
          simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_m ⊢ <;> omega
      exact ⟨hm.choose, hval, hu_eq, hm.choose_spec.2.2.1, hm.choose_spec.2.2.2.1, hm.choose_spec.2.2.2.2.1, hm.choose_spec.2.2.2.2.2⟩
  exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, S_a, C_tr_X, C_adj_X, M_X, C_B, R_in, K_fin.val, Ψ, R_out,
    by simpa [S_a, ConvergingExteriorSeq.subseq] using hSa1_Dp,
    by simpa [S_a, ConvergingExteriorSeq.subseq] using hSa1_Dm, hSa_ks, hSa_orb, hSa_o,
    by simpa [S_a, ConvergingExteriorSeq.subseq] using hSa1_fwd, hCtr_X1, hCadj_X1, hMX4, hCB1, hRin_pos,
    hK_ge1, hMX_8, hMX_RX, hRout_pos, hΨ_id, hΨ_diff, hΨ_unif, hΨ_0, hΨ_bd, hΨ_real, hΨ_det, hΨ_step', hout_final⟩

end

end SmallParameterStandardMap.R22.Step6
