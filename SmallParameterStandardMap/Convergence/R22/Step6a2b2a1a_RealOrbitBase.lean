module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b1b2a_OuterShearHelpers

@[expose] public section

/-!
# R22 Step 6a2b2a1a: Small-`k` Scales, Forward Real-Orbit Propagation & Chain Derivatives

Core real-orbit propagation primitives used by `Step6a2b2a1b` (backward step propagation)
and `Step6a2b2a2` (`λ_X` / `R21` eq. (12)):
1. `aScale_pos_of_pos`, `aScale_tendsto_zero`, `h_mult_tendsto_zero`.
2. `sectionLiftStep_add_nat`, `sectionLiftStep_add_int_of_ne_zero`.
3. `sheet_and_action_returnMap_of_action_ge`: uniform sheet-flip law and `O(ε)` action continuity
   for `|action z| ≥ ε` via `F.centered_germ_limit`.
4. `real_orbit_step_forward`.
5. `fderiv_centeredSectionLiftStep_of_real_orbit`, `blockCompCLM_eq_transferMat_of_real_orbit`,
   and `forwardChainCLM_eq_transferMat_of_real_orbit`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Small-`k` Scales & `ℤ`-Periodicity of `sectionLiftStep` -/

lemma aScale_pos_of_pos {k : ℝ} (hk : 0 < k) : 0 < aScale k := by
  unfold aScale
  apply Real.rpow_pos_of_pos
  have h1 : 0 < 2 * Real.pi * k := by positivity
  positivity

lemma aScale_tendsto_zero : Tendsto aScale (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  unfold aScale
  have hbase : Tendsto (fun k : ℝ => (2 * Real.pi * k) ^ 3 / 8) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun k : ℝ => (2 * Real.pi * k) ^ 3 / 8) (𝓝 (0 : ℝ))
        (𝓝 ((2 * Real.pi * 0) ^ 3 / 8)) :=
      ((continuous_const.mul continuous_id).pow 3 |>.div_const 8).continuousAt
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hrpow : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 2)) 0 :=
    Real.continuousAt_rpow_const 0 ((1 : ℝ) / 2) (Or.inr (by norm_num))
  have hcomp := hrpow.tendsto.comp hbase
  have h0 : (0 : ℝ) ^ ((1 : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
  rw [h0] at hcomp
  exact hcomp

lemma h_mult_tendsto_zero {d_plus d_minus h_mult b : ℝ → ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) :
    Tendsto h_mult (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmul : Tendsto (fun k => (h_mult k / (3 * aScale k)) * (3 * aScale k))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 * (3 * 0))) :=
    hSplit.h_asymp.mul (aScale_tendsto_zero.const_mul 3)
  simp only [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have ha : 3 * aScale k ≠ 0 := by linarith [aScale_pos_of_pos hk]
  exact div_mul_cancel₀ _ ha

lemma sectionLiftStep_add_nat {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ} {i : Bool} {x w : ℝ}
    (hper : ∀ x' : ℝ,
      (F.sectionLiftStep k i ((x' : ℂ), (w : ℂ))).2.re ≠ 0 →
      F.sectionLiftStep k i (((x' + 1 : ℝ) : ℂ), (w : ℂ)) =
        ((F.sectionLiftStep k i ((x' : ℂ), (w : ℂ))).1 + 1,
         (F.sectionLiftStep k i ((x' : ℂ), (w : ℂ))).2))
    (hne : (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0) (n : ℕ) :
    F.sectionLiftStep k i (((x + (n : ℝ) : ℝ) : ℂ), (w : ℂ)) =
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + (n : ℂ),
       (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne_n : (F.sectionLiftStep k i (((x + (n : ℝ) : ℝ) : ℂ), (w : ℂ))).2.re ≠ 0 := by
      rw [ih]; exact hne
    have hstep := hper (x + (n : ℝ)) hne_n
    rw [show x + ((n + 1 : ℕ) : ℝ) = (x + (n : ℝ)) + 1 by push_cast; ring, hstep, ih]
    ext <;> simp [add_assoc]

lemma sectionLiftStep_add_int_of_ne_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ} {i : Bool} {x w : ℝ}
    (hper : ∀ x' : ℝ,
      (F.sectionLiftStep k i ((x' : ℂ), (w : ℂ))).2.re ≠ 0 →
      F.sectionLiftStep k i (((x' + 1 : ℝ) : ℂ), (w : ℂ)) =
        ((F.sectionLiftStep k i ((x' : ℂ), (w : ℂ))).1 + 1,
         (F.sectionLiftStep k i ((x' : ℂ), (w : ℂ))).2))
    (m : ℤ)
    (hne₁ : (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0)
    (hne₂ : (F.sectionLiftStep k i (((x + (m : ℝ) : ℝ) : ℂ), (w : ℂ))).2.re ≠ 0) :
    F.sectionLiftStep k i (((x + (m : ℝ) : ℝ) : ℂ), (w : ℂ)) =
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + (m : ℂ),
       (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2) := by
  by_cases hm : 0 ≤ m
  · have hnat := sectionLiftStep_add_nat F hper hne₁ m.toNat
    have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm
    have hcastC : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hm
    simpa [hcast, hcastC] using hnat
  · have hm' : 0 ≤ -m := by omega
    have hnat := sectionLiftStep_add_nat F hper hne₂ (-m).toNat
    have hcast : (((-m).toNat : ℕ) : ℝ) = (-m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm'
    have hcastC : (((-m).toNat : ℕ) : ℂ) = (-m : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hm'
    rw [hcast, hcastC] at hnat
    have hx : x + (m : ℝ) + (-m : ℝ) = x := by ring
    rw [hx] at hnat
    have h1 := congrArg Prod.fst hnat
    have h2 := congrArg Prod.snd hnat
    dsimp only at h1 h2
    ext
    · linear_combination -h1
    · exact h2.symm

/-! ## 2. Uniform Sheet-Flip & Action Continuity Away from Zero Action -/

/-- Along `ks n → 0⁺`, for any `ε > 0`, eventually every `z ∈ goodCarrier (ks n)` with
`|action z| ≥ ε` satisfies the exact sheet-flip law and `O(ε)` forward/inverse action continuity. -/
lemma sheet_and_action_returnMap_of_action_ge {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b)
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {ks : ℕ → ℝ}
    (hks_pos : ∀ n, 0 < ks n) (hks_zero : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ F.goodCarrier (ks n),
      ε ≤ |(F.sec (ks n)).action (h_mult (ks n)) z| →
        (F.sec (ks n)).sheet ((F.sec (ks n)).returnMap z) =
          (if 0 < (F.sec (ks n)).energy ((F.sec (ks n)).returnMap z)
            then (F.sec (ks n)).sheet z else !((F.sec (ks n)).sheet z)) ∧
        |(F.sec (ks n)).action (h_mult (ks n)) ((F.sec (ks n)).returnMap z) -
          (F.sec (ks n)).action (h_mult (ks n)) z| < ε / 2 ∧
        |(F.sec (ks n)).action (h_mult (ks n)) (F.returnInv (ks n) z) -
          (F.sec (ks n)).action (h_mult (ks n)) z| < ε / 2 := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hks_nhds : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_zero
      (Filter.Eventually.of_forall hks_pos)
  obtain ⟨M₀, hM₀_nn, hfc_ev⟩ := F.flat_chart
  have hgood_ev : ∀ᶠ n in atTop,
      0 < h_mult (ks n) ∧ M₀ * h_mult (ks n) < 1 ∧
      (∀ z ∈ F.goodCarrier (ks n), |(F.sec (ks n)).energy z| < C / h_mult (ks n) + M₀) := by
    have hh_pos := hks_nhds.eventually hSplit.pos_h
    have hh_zero := (h_mult_tendsto_zero hSplit).comp hks_nhds
    have hh_M : ∀ᶠ n in atTop, M₀ * h_mult (ks n) < 1 := by
      have h1 : Tendsto (fun n => M₀ * h_mult (ks n)) atTop (𝓝 (M₀ * 0)) := hh_zero.const_mul M₀
      rw [mul_zero] at h1
      exact h1.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hh_pos, hh_M, hks_nhds.eventually hfc_ev] with n hhp hhM hfc
    obtain ⟨_, emb, _, _, _, hgc, _, _, _⟩ := hfc
    exact ⟨hhp, hhM, fun z hz => (hgc z hz).1⟩
  have hfreq : ∃ᶠ n in atTop,
      (0 < h_mult (ks n) ∧ M₀ * h_mult (ks n) < 1 ∧
        ∀ z ∈ F.goodCarrier (ks n), |(F.sec (ks n)).energy z| < C / h_mult (ks n) + M₀) ∧
      ∃ z ∈ F.goodCarrier (ks n),
        ε ≤ |(F.sec (ks n)).action (h_mult (ks n)) z| ∧
        ¬ ((F.sec (ks n)).sheet ((F.sec (ks n)).returnMap z) =
            (if 0 < (F.sec (ks n)).energy ((F.sec (ks n)).returnMap z)
              then (F.sec (ks n)).sheet z else !((F.sec (ks n)).sheet z)) ∧
          |(F.sec (ks n)).action (h_mult (ks n)) ((F.sec (ks n)).returnMap z) -
            (F.sec (ks n)).action (h_mult (ks n)) z| < ε / 2 ∧
          |(F.sec (ks n)).action (h_mult (ks n)) (F.returnInv (ks n) z) -
            (F.sec (ks n)).action (h_mult (ks n)) z| < ε / 2) := by
    refine (hnot.and_eventually hgood_ev).mono fun n ⟨hn, hg⟩ => ?_
    push Not at hn
    obtain ⟨z, hz, hεz, hbad⟩ := hn
    refine ⟨hg, z, hz, hεz, fun h => ?_⟩
    rcases h with ⟨h1, h2, h3⟩
    exact absurd h3 (not_lt.mpr (hbad h1 h2))
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose zs hzs_gc hzs_eps hzs_bad using fun m => (hφ_prop m).2
  let Kset : Set (Bool × ℝ × RadianCircle × RadianCircle) :=
    Set.univ ×ˢ (Set.Icc (-(C + 1)) (C + 1) ×ˢ (Set.univ ×ˢ Set.univ))
  have hK_comp : IsCompact Kset :=
    isCompact_univ.prod (isCompact_Icc.prod (isCompact_univ.prod isCompact_univ))
  let seq : ℕ → Bool × ℝ × RadianCircle × RadianCircle := fun m =>
    let k := ks (φ m)
    let z := zs m
    let s := (F.sec k).action (h_mult k) z
    let qr := 2 * Real.pi * (F.phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0)
    let pr := qr - 2 * Real.pi * F.delay k ((F.sec k).sheet z) ((F.sec k).energy z)
    ((F.sec k).sheet z, s, (qr : RadianCircle), (pr : RadianCircle))
  have hseq_mem : ∀ m, seq m ∈ Kset := fun m => by
    refine ⟨trivial, ?_, trivial, trivial⟩
    have hhm := (hφ_prop m).1.1
    have hM := (hφ_prop m).1.2.1
    have hen := (hφ_prop m).1.2.2 (zs m) (hzs_gc m)
    have hs_abs : |(F.sec (ks (φ m))).action (h_mult (ks (φ m))) (zs m)| ≤ C + 1 := by
      unfold ReturnSection.action
      rw [abs_mul, abs_of_pos hhm]
      have h1 : h_mult (ks (φ m)) * |(F.sec (ks (φ m))).energy (zs m)| <
          h_mult (ks (φ m)) * (C / h_mult (ks (φ m)) + M₀) := mul_lt_mul_of_pos_left hen hhm
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hhm)] at h1
      linarith
    exact abs_le.mp hs_abs
  obtain ⟨⟨i₀, s₀, q_lim, p_lim⟩, _, ψ, hψ_mono, hψ_tend⟩ := hK_comp.tendsto_subseq hseq_mem
  have hsh_tend : Tendsto (fun m => (seq (ψ m)).1) atTop (𝓝 i₀) :=
    (continuous_fst.tendsto _).comp hψ_tend
  have hs_tend : Tendsto (fun m => (seq (ψ m)).2.1) atTop (𝓝 s₀) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hψ_tend
  have hq_tend : Tendsto (fun m => (seq (ψ m)).2.2.1) atTop (𝓝 q_lim) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hψ_tend
  have hp_tend : Tendsto (fun m => (seq (ψ m)).2.2.2) atTop (𝓝 p_lim) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hψ_tend
  have hsh_ev : ∀ᶠ m in atTop, (F.sec (ks (φ (ψ m)))).sheet (zs (ψ m)) = i₀ :=
    hsh_tend.eventually (isOpen_discrete {i₀} |>.mem_nhds rfl)
  rw [Filter.eventually_atTop] at hsh_ev
  obtain ⟨N₀, hN₀⟩ := hsh_ev
  obtain ⟨q₀, hq₀⟩ := QuotientAddGroup.mk_surjective q_lim
  obtain ⟨p₀, hp₀⟩ := QuotientAddGroup.mk_surjective p_lim
  let idx : ℕ → ℕ := fun m => φ (ψ (m + N₀))
  have hidx_mono : StrictMono idx := hφ_mono.comp (hψ_mono.comp (strictMono_id.add_const N₀))
  have hs_abs_le : |s₀| ≤ C := by
    have hup : Tendsto (fun m => C + M₀ * h_mult (ks (idx m))) atTop (𝓝 (C + M₀ * 0)) :=
      tendsto_const_nhds.add
        (((h_mult_tendsto_zero hSplit).comp (hks_nhds.comp hidx_mono.tendsto_atTop)).const_mul M₀)
    rw [mul_zero, add_zero] at hup
    have hs_abs_t : Tendsto (fun m => |(F.sec (ks (idx m))).action (h_mult (ks (idx m))) (zs (ψ (m + N₀)))|)
        atTop (𝓝 |s₀|) :=
      (continuous_abs.tendsto _).comp (hs_tend.comp (tendsto_add_atTop_nat N₀))
    refine le_of_tendsto_of_tendsto hs_abs_t hup (Filter.Eventually.of_forall fun m => ?_)
    dsimp only
    have hhm := (hφ_prop (ψ (m + N₀))).1.1
    have hen := (hφ_prop (ψ (m + N₀))).1.2.2 (zs (ψ (m + N₀))) (hzs_gc _)
    unfold ReturnSection.action
    rw [abs_mul, abs_of_pos hhm]
    have h1 : h_mult (ks (idx m)) * |(F.sec (ks (idx m))).energy (zs (ψ (m + N₀)))| <
        h_mult (ks (idx m)) * (C / h_mult (ks (idx m)) + M₀) := mul_lt_mul_of_pos_left hen hhm
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hhm)] at h1
    linarith
  have hs_abs_ge : ε ≤ |s₀| := by
    have hs_abs_t : Tendsto (fun m => |(F.sec (ks (idx m))).action (h_mult (ks (idx m))) (zs (ψ (m + N₀)))|)
        atTop (𝓝 |s₀|) :=
      (continuous_abs.tendsto _).comp (hs_tend.comp (tendsto_add_atTop_nat N₀))
    exact ge_of_tendsto hs_abs_t (Filter.Eventually.of_forall fun m => hzs_eps (ψ (m + N₀)))
  have hs₀_ne : s₀ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hs_abs_ge; linarith
  have hsh_all : ∀ m, (F.sec (ks (idx m))).sheet (zs (ψ (m + N₀))) = i₀ :=
    fun m => hN₀ (m + N₀) (Nat.le_add_left _ _)
  have hlim := (F.centered_germ_limit (fun m => ks (idx m)) D_plus D_minus
    (fun m => hks_pos (idx m)) (hks_zero.comp hidx_mono.tendsto_atTop)
    (hDp.comp hidx_mono.tendsto_atTop) (hDm.comp hidx_mono.tendsto_atTop)
    (fun m => zs (ψ (m + N₀))) s₀ q₀ p₀ i₀ hs₀_ne hs_abs_le hsh_all
    (hs_tend.comp (tendsto_add_atTop_nat N₀))
    (by simpa [hq₀, Function.comp_def, seq, idx] using hq_tend.comp (tendsto_add_atTop_nat N₀))
    (by
      have h1 := hp_tend.comp (tendsto_add_atTop_nat N₀)
      rw [← hp₀] at h1
      refine h1.congr fun m => ?_
      dsimp only [Function.comp_def, seq, idx]
      rw [hsh_all m])).2 (fun m => hzs_gc (ψ (m + N₀)))
  obtain ⟨hsh_fwd, hs_fwd, _, _, _, hs_inv, _, _⟩ := hlim
  have hs_diff_fwd : Tendsto (fun m =>
      |(F.sec (ks (idx m))).action (h_mult (ks (idx m)))
          ((F.sec (ks (idx m))).returnMap (zs (ψ (m + N₀)))) -
        (F.sec (ks (idx m))).action (h_mult (ks (idx m))) (zs (ψ (m + N₀)))|)
      atTop (𝓝 |s₀ - s₀|) :=
    (continuous_abs.tendsto _).comp (hs_fwd.sub (hs_tend.comp (tendsto_add_atTop_nat N₀)))
  rw [sub_self, abs_zero] at hs_diff_fwd
  have hs_diff_inv : Tendsto (fun m =>
      |(F.sec (ks (idx m))).action (h_mult (ks (idx m)))
          (F.returnInv (ks (idx m)) (zs (ψ (m + N₀)))) -
        (F.sec (ks (idx m))).action (h_mult (ks (idx m))) (zs (ψ (m + N₀)))|)
      atTop (𝓝 |s₀ - s₀|) :=
    (continuous_abs.tendsto _).comp (hs_inv.sub (hs_tend.comp (tendsto_add_atTop_nat N₀)))
  rw [sub_self, abs_zero] at hs_diff_inv
  have hsgn_fwd : ∀ᶠ m in atTop,
      (0 < (F.sec (ks (idx m))).energy ((F.sec (ks (idx m))).returnMap (zs (ψ (m + N₀))))) ↔ 0 < s₀ := by
    have hact_sgn : ∀ᶠ m in atTop,
        (0 < (F.sec (ks (idx m))).action (h_mult (ks (idx m)))
          ((F.sec (ks (idx m))).returnMap (zs (ψ (m + N₀))))) ↔ 0 < s₀ := by
      rcases lt_or_gt_of_ne hs₀_ne with hs_neg | hs_pos
      · filter_upwards [hs_fwd.eventually (gt_mem_nhds hs_neg)] with m hm
        exact ⟨fun h => absurd h (not_lt.mpr (le_of_lt hm)),
          fun h => absurd h (not_lt.mpr (le_of_lt hs_neg))⟩
      · filter_upwards [hs_fwd.eventually (lt_mem_nhds hs_pos)] with m hm
        exact ⟨fun _ => hs_pos, fun _ => hm⟩
    filter_upwards [hact_sgn] with m hm
    have hhm := (hφ_prop (ψ (m + N₀))).1.1
    unfold ReturnSection.action at hm
    rwa [mul_pos_iff_of_pos_left hhm] at hm
  have hcomb : ∀ᶠ m in atTop,
      (F.sec (ks (idx m))).sheet ((F.sec (ks (idx m))).returnMap (zs (ψ (m + N₀)))) =
        (if 0 < (F.sec (ks (idx m))).energy ((F.sec (ks (idx m))).returnMap (zs (ψ (m + N₀))))
          then (F.sec (ks (idx m))).sheet (zs (ψ (m + N₀)))
          else !((F.sec (ks (idx m))).sheet (zs (ψ (m + N₀))))) ∧
      |(F.sec (ks (idx m))).action (h_mult (ks (idx m)))
          ((F.sec (ks (idx m))).returnMap (zs (ψ (m + N₀)))) -
        (F.sec (ks (idx m))).action (h_mult (ks (idx m))) (zs (ψ (m + N₀)))| < ε / 2 ∧
      |(F.sec (ks (idx m))).action (h_mult (ks (idx m)))
          (F.returnInv (ks (idx m)) (zs (ψ (m + N₀)))) -
        (F.sec (ks (idx m))).action (h_mult (ks (idx m))) (zs (ψ (m + N₀)))| < ε / 2 := by
    filter_upwards [hsh_fwd, hsgn_fwd, hs_diff_fwd.eventually (gt_mem_nhds (half_pos hε)),
      hs_diff_inv.eventually (gt_mem_nhds (half_pos hε))] with m hsf hsgn hd1 hd2
    refine ⟨?_, hd1, hd2⟩
    rw [hsh_all m, hsf]
    by_cases hs0 : 0 < s₀
    · simp only [hs0, ↓reduceIte, hsgn.mpr hs0]
    · simp only [hs0, ↓reduceIte, mt hsgn.mp hs0]
  obtain ⟨m, hm⟩ := hcomb.exists
  exact hzs_bad (ψ (m + N₀)) hm

/-! ## 3. Forward Real-Orbit Step Propagation & Chain Derivatives -/

/-- Forward real-orbit propagation across a single step inside `U_r(z₀)`. -/
lemma real_orbit_step_forward {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ} {z₀ z₀' : Torus}
    (hz₀' : z₀' ∈ F.goodCarrier k)
    (hsh : (F.sec k).sheet z₀' = (F.sec k).sheet z₀)
    (hpos : 0 < (F.sec k).energy ((F.sec k).returnMap z₀') * (F.sec k).energy ((F.sec k).returnMap z₀))
    {m₀ : ℤ} {du dv : ℝ}
    (hx : F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + du)
    (hw : (F.sec k).energy z₀' = (F.sec k).energy z₀ + dv)
    (hU : du ^ 2 + dv ^ 2 < ((F.sec k).stepBound z₀)⁻¹ ^ 2)
    (hbase : ∃ m_step : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet z₀) ((F.phaseLift k z₀ : ℂ), ((F.sec k).energy z₀ : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z₀) + (m_step : ℝ) : ℝ) : ℂ),
         (((F.sec k).energy ((F.sec k).returnMap z₀) : ℝ) : ℂ)))
    (hnear : ∀ z' ∈ F.goodCarrier k,
      (F.sec k).sheet z' = (F.sec k).sheet z₀ →
      0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z₀) →
      ∀ m : ℤ,
        let du' : ℝ := F.phaseLift k z' + (m : ℝ) - F.phaseLift k z₀
        let dv' : ℝ := (F.sec k).energy z' - (F.sec k).energy z₀
        du' ^ 2 + dv' ^ 2 < ((F.sec k).stepBound z₀)⁻¹ ^ 2 →
        (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z₀) ∧
        ∃ m₁ : ℤ,
          F.sectionLiftStep k ((F.sec k).sheet z₀)
              (((F.phaseLift k z₀ + du' : ℝ) : ℂ), (((F.sec k).energy z₀ + dv' : ℝ) : ℂ)) =
            (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ),
             (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) :
    let ζ' := centeredSectionLiftStep F k z₀ ((du : ℂ), (dv : ℂ))
    (F.sec k).sheet ((F.sec k).returnMap z₀') = (F.sec k).sheet ((F.sec k).returnMap z₀) ∧
    ζ'.1.im = 0 ∧ ζ'.2.im = 0 ∧
    (F.sec k).energy ((F.sec k).returnMap z₀') = (F.sec k).energy ((F.sec k).returnMap z₀) + ζ'.2.re ∧
    ∃ m₁ : ℤ,
      F.phaseLift k ((F.sec k).returnMap z₀') + (m₁ : ℝ) =
        F.phaseLift k ((F.sec k).returnMap z₀) + ζ'.1.re := by
  have hdu : F.phaseLift k z₀' + (m₀ : ℝ) - F.phaseLift k z₀ = du := by linarith
  have hdv : (F.sec k).energy z₀' - (F.sec k).energy z₀ = dv := by linarith
  obtain ⟨hsh1, m₁, hstep1⟩ := hnear z₀' hz₀' hsh hpos m₀ (by simpa [hdu, hdv] using hU)
  obtain ⟨m_step, hbase_eq⟩ := hbase
  rw [hdu, hdv] at hstep1
  dsimp only [centeredSectionLiftStep]
  rw [show (F.phaseLift k z₀ : ℂ) + (du : ℂ) = ((F.phaseLift k z₀ + du : ℝ) : ℂ) by push_cast; rfl,
      show ((F.sec k).energy z₀ : ℂ) + (dv : ℂ) = (((F.sec k).energy z₀ + dv : ℝ) : ℂ) by push_cast; rfl,
      hstep1, hbase_eq]
  refine ⟨hsh1, ?_, ?_, ?_, m₁ - m_step, ?_⟩
  · simp
  · simp
  · simp
  · simp; ring

/-- At a real displacement `(du, dv) ∈ U_r(z₀)` matching a good point `z₀'` on the same sheet,
`fderiv ℂ (centeredSectionLiftStep F k z₀) (du, dv)` equals `matAppComplex ((F.sec k).returnDeriv z₀')`. -/
lemma fderiv_centeredSectionLiftStep_of_real_orbit {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hper_cyl : ∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2)))
    {z₀ z₀' : Torus}
    (hw₀'_cyl : |h_mult k * (F.sec k).energy z₀'| < (3 / 2 : ℝ) * C)
    (hsh : (F.sec k).sheet z₀' = (F.sec k).sheet z₀)
    {m₀ : ℤ} {du dv : ℝ}
    (hx : F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + du)
    (hw : (F.sec k).energy z₀' = (F.sec k).energy z₀ + dv)
    (hU : du ^ 2 + dv ^ 2 < ((F.sec k).stepBound z₀)⁻¹ ^ 2)
    (hg₀_diff : DifferentiableOn ℂ (centeredSectionLiftStep F k z₀)
      { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z₀)⁻¹ ^ 2 })
    (hg₀'_diff : DifferentiableOn ℂ (centeredSectionLiftStep F k z₀')
      { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z₀')⁻¹ ^ 2 })
    (hBz'_pos : 0 < (F.sec k).stepBound z₀')
    (hw₁'_ne : (F.sec k).energy ((F.sec k).returnMap z₀') ≠ 0)
    (hbase₀' : ∃ m_step' : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet z₀') ((F.phaseLift k z₀' : ℂ), ((F.sec k).energy z₀' : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z₀') + (m_step' : ℝ) : ℝ) : ℂ),
         (((F.sec k).energy ((F.sec k).returnMap z₀') : ℝ) : ℂ)))
    (hne_du : (F.sectionLiftStep k ((F.sec k).sheet z₀)
      (((F.phaseLift k z₀ + du : ℝ) : ℂ), (((F.sec k).energy z₀ + dv : ℝ) : ℂ))).2.re ≠ 0)
    (hfd₀' : ∀ u v : ℝ,
      let w := matApp ((F.sec k).returnDeriv z₀') (u, v)
      fderiv ℂ (centeredSectionLiftStep F k z₀') (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) :
    ∀ w : ℂ × ℂ,
      fderiv ℂ (centeredSectionLiftStep F k z₀) ((du : ℂ), (dv : ℂ)) w =
        matAppComplex ((F.sec k).returnDeriv z₀') w := by
  set g₀ := centeredSectionLiftStep F k z₀
  set g₀' := centeredSectionLiftStep F k z₀'
  set r := ((F.sec k).stepBound z₀)⁻¹
  set r' := ((F.sec k).stepBound z₀')⁻¹
  have hU_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 } :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2))
      continuous_const
  have hU'_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r' ^ 2 } :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2))
      continuous_const
  have hmem0 : ((du : ℂ), (dv : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 } := by
    simpa [Complex.norm_real] using hU
  have hmem0' : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r' ^ 2 } := by
    change ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 < r' ^ 2
    have hr'_pos : 0 < r' := inv_pos.mpr hBz'_pos
    simp [sq_pos_of_pos hr'_pos]
  have hdg₀ : DifferentiableAt ℂ g₀ ((du : ℂ), (dv : ℂ)) :=
    hg₀_diff.differentiableAt (hU_open.mem_nhds hmem0)
  have hdg₀' : DifferentiableAt ℂ g₀' ((0 : ℂ), (0 : ℂ)) :=
    hg₀'_diff.differentiableAt (hU'_open.mem_nhds hmem0')
  obtain ⟨m_step', hbase'_eq⟩ := hbase₀'
  have hbase'_re : (F.sectionLiftStep k ((F.sec k).sheet z₀')
      ((F.phaseLift k z₀' : ℂ), ((F.sec k).energy z₀' : ℂ))).2.re =
      (F.sec k).energy ((F.sec k).returnMap z₀') := by rw [hbase'_eq]; simp
  have hshift_eq : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      g₀ ((du : ℂ) + (p.1 : ℂ), (dv : ℂ) + (p.2 : ℂ)) - g₀ ((du : ℂ), (dv : ℂ)) =
        g₀' ((p.1 : ℂ), (p.2 : ℂ)) := by
    have hcont_w : ContinuousAt (fun p : ℝ × ℝ => |h_mult k * ((F.sec k).energy z₀' + p.2)|) (0, 0) :=
      (continuous_abs.comp (continuous_const.mul (continuous_const.add continuous_snd))).continuousAt
    have hcyl_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        |h_mult k * ((F.sec k).energy z₀' + p.2)| < (3 / 2 : ℝ) * C :=
      hcont_w.eventually (gt_mem_nhds (by simpa using hw₀'_cyl))
    have hlin' : ContinuousAt (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) (0, 0) :=
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd)).continuousAt
    have hlin0 : ContinuousAt (fun p : ℝ × ℝ => ((du : ℂ) + (p.1 : ℂ), (dv : ℂ) + (p.2 : ℂ))) (0, 0) :=
      ((continuous_const.add (Complex.continuous_ofReal.comp continuous_fst)).prodMk
        (continuous_const.add (Complex.continuous_ofReal.comp continuous_snd))).continuousAt
    have hg'_re_cont : ContinuousAt (fun p : ℝ × ℝ =>
        (F.sectionLiftStep k ((F.sec k).sheet z₀')
          (((F.phaseLift k z₀' + p.1 : ℝ) : ℂ), (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ))).2.re) (0, 0) := by
      have hg'_comp : ContinuousAt (fun p : ℝ × ℝ => g₀' ((p.1 : ℂ), (p.2 : ℂ))) (0, 0) := by
        have h1 : ContinuousAt g₀' (((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ)) := by simpa using hdg₀'.continuousAt
        exact h1.comp (f := fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) hlin'
      have hc : ContinuousAt (fun p : ℝ × ℝ => (g₀' ((p.1 : ℂ), (p.2 : ℂ))).2.re +
          (F.sectionLiftStep k ((F.sec k).sheet z₀')
            ((F.phaseLift k z₀' : ℂ), ((F.sec k).energy z₀' : ℂ))).2.re) (0, 0) :=
        (Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp hg'_comp)).add
          continuousAt_const
      refine hc.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [g₀', centeredSectionLiftStep]
      rw [show (F.phaseLift k z₀' : ℂ) + (p.1 : ℂ) = ((F.phaseLift k z₀' + p.1 : ℝ) : ℂ) by push_cast; rfl,
          show ((F.sec k).energy z₀' : ℂ) + (p.2 : ℂ) = (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ) by push_cast; rfl]
      simp
    have hg0_re_cont : ContinuousAt (fun p : ℝ × ℝ =>
        (F.sectionLiftStep k ((F.sec k).sheet z₀)
          (((F.phaseLift k z₀ + du + p.1 : ℝ) : ℂ), (((F.sec k).energy z₀ + dv + p.2 : ℝ) : ℂ))).2.re) (0, 0) := by
      have hg0_comp : ContinuousAt (fun p : ℝ × ℝ => g₀ ((du : ℂ) + (p.1 : ℂ), (dv : ℂ) + (p.2 : ℂ))) (0, 0) := by
        have h1 : ContinuousAt g₀ ((du : ℂ) + ((0 : ℝ) : ℂ), (dv : ℂ) + ((0 : ℝ) : ℂ)) := by
          simpa using hdg₀.continuousAt
        exact h1.comp (f := fun p : ℝ × ℝ => ((du : ℂ) + (p.1 : ℂ), (dv : ℂ) + (p.2 : ℂ))) hlin0
      have hc : ContinuousAt (fun p : ℝ × ℝ => (g₀ ((du : ℂ) + (p.1 : ℂ), (dv : ℂ) + (p.2 : ℂ))).2.re +
          (F.sectionLiftStep k ((F.sec k).sheet z₀)
            ((F.phaseLift k z₀ : ℂ), ((F.sec k).energy z₀ : ℂ))).2.re) (0, 0) :=
        (Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp hg0_comp)).add
          continuousAt_const
      refine hc.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [g₀, centeredSectionLiftStep]
      rw [show (F.phaseLift k z₀ : ℂ) + ((du : ℂ) + (p.1 : ℂ)) = ((F.phaseLift k z₀ + du + p.1 : ℝ) : ℂ) by
            push_cast; ring,
          show ((F.sec k).energy z₀ : ℂ) + ((dv : ℂ) + (p.2 : ℂ)) = (((F.sec k).energy z₀ + dv + p.2 : ℝ) : ℂ) by
            push_cast; ring]
      simp
    have hne1_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        (F.sectionLiftStep k ((F.sec k).sheet z₀')
          (((F.phaseLift k z₀' + p.1 : ℝ) : ℂ), (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ))).2.re ≠ 0 :=
      hg'_re_cont.eventually (IsOpen.mem_nhds isOpen_ne (by simpa [hbase'_re] using hw₁'_ne))
    have hne2_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        (F.sectionLiftStep k ((F.sec k).sheet z₀)
          (((F.phaseLift k z₀ + du + p.1 : ℝ) : ℂ), (((F.sec k).energy z₀ + dv + p.2 : ℝ) : ℂ))).2.re ≠ 0 :=
      hg0_re_cont.eventually (IsOpen.mem_nhds isOpen_ne (by simpa using hne_du))
    have hper0 : ∀ x' : ℝ,
        (F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), ((F.sec k).energy z₀' : ℂ))).2.re ≠ 0 →
        F.sectionLiftStep k ((F.sec k).sheet z₀) (((x' + 1 : ℝ) : ℂ), ((F.sec k).energy z₀' : ℂ)) =
          ((F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), ((F.sec k).energy z₀' : ℂ))).1 + 1,
           (F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), ((F.sec k).energy z₀' : ℂ))).2) :=
      fun x' hne => (hper_cyl _ x' _ hw₀'_cyl).2 hne |>.2
    have hstep0 := sectionLiftStep_add_int_of_ne_zero F hper0 m₀
      (by rw [← hsh, hbase'_re]; exact hw₁'_ne)
      (by rwa [hx, hw])
    rw [hx, hw] at hstep0
    filter_upwards [hcyl_ev, hne1_ev, hne2_ev] with p hcyl hne1 hne2
    have hperp : ∀ x' : ℝ,
        (F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ))).2.re ≠ 0 →
        F.sectionLiftStep k ((F.sec k).sheet z₀) (((x' + 1 : ℝ) : ℂ), (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ)) =
          ((F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ))).1 + 1,
           (F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ))).2) :=
      fun x' hne => (hper_cyl _ x' _ hcyl).2 hne |>.2
    have hstep_p := sectionLiftStep_add_int_of_ne_zero F hperp m₀
      (by rwa [← hsh])
      (by
        rw [show F.phaseLift k z₀' + p.1 + (m₀ : ℝ) = F.phaseLift k z₀ + du + p.1 by linarith,
            show (F.sec k).energy z₀' + p.2 = (F.sec k).energy z₀ + dv + p.2 by linarith]
        exact hne2)
    rw [show F.phaseLift k z₀' + p.1 + (m₀ : ℝ) = F.phaseLift k z₀ + du + p.1 by linarith,
        show (F.sec k).energy z₀' + p.2 = (F.sec k).energy z₀ + dv + p.2 by linarith] at hstep_p
    dsimp only [g₀, g₀', centeredSectionLiftStep]
    rw [show (F.phaseLift k z₀ : ℂ) + ((du : ℂ) + (p.1 : ℂ)) = ((F.phaseLift k z₀ + du + p.1 : ℝ) : ℂ) by
          push_cast; ring,
        show ((F.sec k).energy z₀ : ℂ) + ((dv : ℂ) + (p.2 : ℂ)) = (((F.sec k).energy z₀ + dv + p.2 : ℝ) : ℂ) by
          push_cast; ring,
        show (F.phaseLift k z₀ : ℂ) + (du : ℂ) = ((F.phaseLift k z₀ + du : ℝ) : ℂ) by push_cast; rfl,
        show ((F.sec k).energy z₀ : ℂ) + (dv : ℂ) = (((F.sec k).energy z₀ + dv : ℝ) : ℂ) by push_cast; rfl,
        show (F.phaseLift k z₀' : ℂ) + (p.1 : ℂ) = ((F.phaseLift k z₀' + p.1 : ℝ) : ℂ) by push_cast; rfl,
        show ((F.sec k).energy z₀' : ℂ) + (p.2 : ℂ) = (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ) by push_cast; rfl,
        hstep_p, hstep0, ← hsh]
    have hw_eq1 : (((F.sec k).energy z₀ + dv + p.2 : ℝ) : ℂ) = (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ) := by
      congr 1; linarith
    have hw_eq2 : (((F.sec k).energy z₀ + dv : ℝ) : ℂ) = ((F.sec k).energy z₀' : ℂ) := by
      congr 1; linarith
    rw [hw_eq1, hw_eq2]
    ext <;> simp
  have hdir : ∀ (a b_dir : ℝ),
      fderiv ℂ g₀ ((du : ℂ), (dv : ℂ)) ((a : ℂ), (b_dir : ℂ)) =
        fderiv ℂ g₀' ((0 : ℂ), (0 : ℂ)) ((a : ℂ), (b_dir : ℂ)) := by
    intro a b_dir
    have hline_eq : (fun t : ℝ => g₀ ((du : ℂ) + ((t * a : ℝ) : ℂ), (dv : ℂ) + ((t * b_dir : ℝ) : ℂ)) -
        g₀ ((du : ℂ), (dv : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => g₀' (((t * a : ℝ) : ℂ), ((t * b_dir : ℝ) : ℂ))) := by
      have hc : ContinuousAt (fun t : ℝ => (t * a, t * b_dir)) (0 : ℝ) :=
        ((continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const)).continuousAt
      exact hc.eventually (by simpa using hshift_eq)
    have hL : HasDerivAt (fun t : ℝ => g₀ ((du : ℂ) + ((t * a : ℝ) : ℂ), (dv : ℂ) + ((t * b_dir : ℝ) : ℂ)) -
        g₀ ((du : ℂ), (dv : ℂ))) (fderiv ℂ g₀ ((du : ℂ), (dv : ℂ)) ((a : ℂ), (b_dir : ℂ))) (0 : ℝ) := by
      have harg : HasDerivAt (fun t : ℝ => ((du : ℂ) + ((t * a : ℝ) : ℂ), (dv : ℂ) + ((t * b_dir : ℝ) : ℂ)))
          ((a : ℂ), (b_dir : ℂ)) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ => (du : ℂ) + (t : ℂ) * (a : ℂ)) ((1 : ℂ) * (a : ℂ)) (0 : ℝ) :=
          ((Complex.ofRealCLM.hasDerivAt.mul_const (a : ℂ)).const_add (du : ℂ))
        have h2 : HasDerivAt (fun t : ℝ => (dv : ℂ) + (t : ℂ) * (b_dir : ℂ)) ((1 : ℂ) * (b_dir : ℂ)) (0 : ℝ) :=
          ((Complex.ofRealCLM.hasDerivAt.mul_const (b_dir : ℂ)).const_add (dv : ℂ))
        simpa [Complex.ofReal_mul] using h1.prodMk h2
      have hdg₀_pt : HasFDerivAt g₀ (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ g₀ ((du : ℂ), (dv : ℂ))))
          ((du : ℂ) + ((0 * a : ℝ) : ℂ), (dv : ℂ) + ((0 * b_dir : ℝ) : ℂ)) := by
        simpa using hdg₀.hasFDerivAt.restrictScalars ℝ
      have hcomp := hdg₀_pt.comp_hasDerivAt (0 : ℝ) harg
      simpa using hcomp.sub_const (g₀ ((du : ℂ), (dv : ℂ)))
    have hR : HasDerivAt (fun t : ℝ => g₀' (((t * a : ℝ) : ℂ), ((t * b_dir : ℝ) : ℂ)))
        (fderiv ℂ g₀' ((0 : ℂ), (0 : ℂ)) ((a : ℂ), (b_dir : ℂ))) (0 : ℝ) := by
      have harg : HasDerivAt (fun t : ℝ => (((t * a : ℝ) : ℂ), ((t * b_dir : ℝ) : ℂ)))
          ((a : ℂ), (b_dir : ℂ)) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * (a : ℂ)) ((1 : ℂ) * (a : ℂ)) (0 : ℝ) :=
          Complex.ofRealCLM.hasDerivAt.mul_const (a : ℂ)
        have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * (b_dir : ℂ)) ((1 : ℂ) * (b_dir : ℂ)) (0 : ℝ) :=
          Complex.ofRealCLM.hasDerivAt.mul_const (b_dir : ℂ)
        simpa [Complex.ofReal_mul] using h1.prodMk h2
      have hdg₀'_pt : HasFDerivAt g₀' (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ g₀' ((0 : ℂ), (0 : ℂ))))
          (((0 * a : ℝ) : ℂ), ((0 * b_dir : ℝ) : ℂ)) := by
        simpa using hdg₀'.hasFDerivAt.restrictScalars ℝ
      simpa [Function.comp_def] using hdg₀'_pt.comp_hasDerivAt (0 : ℝ) harg
    exact (hL.congr_of_eventuallyEq hline_eq.symm).unique hR
  have h10 : fderiv ℂ g₀ ((du : ℂ), (dv : ℂ)) (1, 0) = matAppComplex ((F.sec k).returnDeriv z₀') (1, 0) := by
    have h := hdir 1 0
    have hf := hfd₀' 1 0
    simp only [Complex.ofReal_one, Complex.ofReal_zero] at h hf
    rw [h, hf]
    ext <;> simp [matAppComplex, matApp]
  have h01 : fderiv ℂ g₀ ((du : ℂ), (dv : ℂ)) (0, 1) = matAppComplex ((F.sec k).returnDeriv z₀') (0, 1) := by
    have h := hdir 0 1
    have hf := hfd₀' 0 1
    simp only [Complex.ofReal_one, Complex.ofReal_zero] at h hf
    rw [h, hf]
    ext <;> simp [matAppComplex, matApp]
  intro w
  have hw_dec : w = w.1 • ((1 : ℂ), (0 : ℂ)) + w.2 • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  conv_lhs => rw [hw_dec]
  rw [map_add, map_smul, map_smul, h10, h01]
  ext <;> simp [matAppComplex] <;> ring

private lemma blockCompCLM_congr {L₁ L₂ : ℕ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {n : ℕ}
    (h : ∀ s < n, L₁ s = L₂ s) : blockCompCLM L₁ n = blockCompCLM L₂ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [blockCompCLM, blockCompCLM, h m (Nat.lt_succ_self m), ih (fun s hs => h s (Nat.lt_succ_of_lt hs))]

/-- Along a real displaced orbit `orb'` matching `u` on `[t₁, t₂]`, `blockCompCLM` equals
`matAppComplex (transferMat (F.sec k).returnDeriv orb' t₁ t₂)`. -/
lemma blockCompCLM_eq_transferMat_of_real_orbit {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    {orb orb' : ℤ → Torus} {u : ℤ → ℂ × ℂ} {t₁ t₂ : ℤ} (ht : t₁ ≤ t₂)
    (hstep : ∀ t : ℤ, t₁ ≤ t → t < t₂ → ∀ w : ℂ × ℂ,
      fderiv ℂ (centeredSectionLiftStep F k (orb t)) (u t) w =
        matAppComplex ((F.sec k).returnDeriv (orb' t)) w) :
    ∀ w : ℂ × ℂ,
      blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (t₁ + (s : ℤ))))
        (u (t₁ + (s : ℤ)))) (t₂ - t₁).toNat w =
        matAppComplex (transferMat (F.sec k).returnDeriv orb' t₁ t₂) w := by
  generalize hN : (t₂ - t₁).toNat = N
  have ht2 : t₂ = t₁ + (N : ℤ) := by omega
  subst ht2
  clear ht hN
  induction N with
  | zero =>
    intro w
    simp [blockCompCLM, transferMat_self, matAppComplex_one]
  | succ m ih =>
    intro w
    have hstep_m : ∀ t : ℤ, t₁ ≤ t → t < t₁ + (m : ℤ) → ∀ v : ℂ × ℂ,
        fderiv ℂ (centeredSectionLiftStep F k (orb t)) (u t) v =
          matAppComplex ((F.sec k).returnDeriv (orb' t)) v :=
      fun t h1 h2 => hstep t h1 (by omega)
    rw [blockCompCLM, ContinuousLinearMap.comp_apply, ih hstep_m w,
      hstep (t₁ + (m : ℤ)) (by omega) (by omega), ← matAppComplex_mul]
    congr 1
    have hle1 : t₁ ≤ t₁ + (m : ℤ) := by omega
    have hle2 : t₁ ≤ t₁ + ((m + 1 : ℕ) : ℤ) := by omega
    simp only [transferMat, hle1, hle2, ↓reduceIte]
    have h1 : (t₁ + (m : ℤ) - t₁).toNat = m := by omega
    have h2 : (t₁ + ((m + 1 : ℕ) : ℤ) - t₁).toNat = m + 1 := by omega
    rw [h1, h2, forwardTransfer]

/-- Specialization of `blockCompCLM_eq_transferMat_of_real_orbit` to `forwardChainCLM`. -/
lemma forwardChainCLM_eq_transferMat_of_real_orbit {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    {orb orb' : ℤ → Torus} {o_ext : ℤ} {inwardFwd : Bool}
    {u_ext : ℕ → ℂ → ℂ × ℂ} {k_dst k_src : ℕ} (hk : k_dst ≤ k_src) {w₀ : ℂ}
    (hstep : ∀ j : ℕ, k_dst ≤ j → j < k_src →
      if inwardFwd then
        ∀ v : ℂ × ℂ,
          fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext true j))) (u_ext j w₀) v =
            matAppComplex ((F.sec k).returnDeriv (orb' (inwardDate o_ext true j))) v
      else
        ∀ v : ℂ × ℂ,
          fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext false (j + 1)))) (u_ext (j + 1) w₀) v =
            matAppComplex ((F.sec k).returnDeriv (orb' (inwardDate o_ext false (j + 1)))) v) :
    ∀ v : ℂ × ℂ,
      forwardChainCLM F k orb o_ext inwardFwd u_ext k_dst k_src w₀ v =
        if inwardFwd then
          matAppComplex (transferMat (F.sec k).returnDeriv orb'
            (inwardDate o_ext true k_dst) (inwardDate o_ext true k_src)) v
        else
          matAppComplex (transferMat (F.sec k).returnDeriv orb'
            (inwardDate o_ext false k_src) (inwardDate o_ext false k_dst)) v := by
  cases inwardFwd
  · intro v
    simp only [Bool.false_eq_true, ↓reduceIte, forwardChainCLM]
    let u : ℤ → ℂ × ℂ := fun t => u_ext (o_ext - t).toNat w₀
    have hle : inwardDate o_ext false k_src ≤ inwardDate o_ext false k_dst := by
      simp only [inwardDate, Bool.false_eq_true, ↓reduceIte]; omega
    have hlen : (inwardDate o_ext false k_dst - inwardDate o_ext false k_src).toNat = k_src - k_dst := by
      simp only [inwardDate, Bool.false_eq_true, ↓reduceIte]; omega
    have hcongr :
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext false (k_src - s))))
          (u_ext (k_src - s) w₀)) (k_src - k_dst) =
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext false k_src + (s : ℤ))))
          (u (inwardDate o_ext false k_src + (s : ℤ)))) (k_src - k_dst) := by
      refine blockCompCLM_congr fun s hs => ?_
      have h1 : inwardDate o_ext false (k_src - s) = inwardDate o_ext false k_src + (s : ℤ) := by
        simp only [inwardDate, Bool.false_eq_true, ↓reduceIte]; omega
      have h2 : (o_ext - (inwardDate o_ext false k_src + (s : ℤ))).toNat = k_src - s := by
        simp only [inwardDate, Bool.false_eq_true, ↓reduceIte]; omega
      simp only [u, h1, h2]
    rw [hcongr, ← hlen]
    refine blockCompCLM_eq_transferMat_of_real_orbit F hle (fun t h1 h2 => ?_) v
    have h1' : o_ext - (k_src : ℤ) ≤ t := by simpa [inwardDate] using h1
    have h2' : t < o_ext - (k_dst : ℤ) := by simpa [inwardDate] using h2
    set j := (o_ext - t).toNat - 1
    have hj_ge : k_dst ≤ j := by omega
    have hj_lt : j < k_src := by omega
    have ht_eq : inwardDate o_ext false (j + 1) = t := by
      simp only [inwardDate, Bool.false_eq_true, ↓reduceIte]; omega
    have hidx : (o_ext - t).toNat = j + 1 := by omega
    have hs := hstep j hj_ge hj_lt
    simp only [Bool.false_eq_true, ↓reduceIte, ht_eq] at hs
    simpa [u, hidx] using hs
  · intro v
    simp only [↓reduceIte, forwardChainCLM]
    let u : ℤ → ℂ × ℂ := fun t => u_ext (t - o_ext).toNat w₀
    have hle : inwardDate o_ext true k_dst ≤ inwardDate o_ext true k_src := by
      simp only [inwardDate, ↓reduceIte]; omega
    have hlen : (inwardDate o_ext true k_src - inwardDate o_ext true k_dst).toNat = k_src - k_dst := by
      simp only [inwardDate, ↓reduceIte]; omega
    have hcongr :
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext true (k_dst + s))))
          (u_ext (k_dst + s) w₀)) (k_src - k_dst) =
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext true k_dst + (s : ℤ))))
          (u (inwardDate o_ext true k_dst + (s : ℤ)))) (k_src - k_dst) := by
      refine blockCompCLM_congr fun s _ => ?_
      have h1 : inwardDate o_ext true (k_dst + s) = inwardDate o_ext true k_dst + (s : ℤ) := by
        simp only [inwardDate, ↓reduceIte]; push_cast; ring
      have h2 : (inwardDate o_ext true k_dst + (s : ℤ) - o_ext).toNat = k_dst + s := by
        simp only [inwardDate, ↓reduceIte]; omega
      simp only [u, h1, h2]
    rw [hcongr, ← hlen]
    refine blockCompCLM_eq_transferMat_of_real_orbit F hle (fun t h1 h2 => ?_) v
    have h1' : o_ext + (k_dst : ℤ) ≤ t := by simpa [inwardDate] using h1
    have h2' : t < o_ext + (k_src : ℤ) := by simpa [inwardDate] using h2
    have hj_ge : k_dst ≤ (t - o_ext).toNat := by omega
    have hj_lt : (t - o_ext).toNat < k_src := by omega
    have ht_eq : inwardDate o_ext true (t - o_ext).toNat = t := by
      simp only [inwardDate, ↓reduceIte]; omega
    have hs := hstep (t - o_ext).toNat hj_ge hj_lt
    simp only [↓reduceIte, ht_eq] at hs
    exact hs

end

end SmallParameterStandardMap.R22.Step6
