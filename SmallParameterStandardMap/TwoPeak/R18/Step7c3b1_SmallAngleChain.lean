module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c3a3_ExceptionalBlock

@[expose] public section

/-!
# `R18` Step 7c3b1: Small-Angle Arm Block Chain Construction (`R12` L143–159)

Proves `hasArmBlockChain_of_small_angle`: on a `BaseGoodPairSet` saturated lower pair
`p = lowerPairMap SL q` with `|σ| ≤ exp(-η b₀)` (`0 < η < 1/20`), `(1 - η/4) b₀ < q.2 < (1 - η/8) b₀`,
`HasSideShape7a`, `N_{1, D}(p) = N_{a, D}(p) = 1`, `N_{a, (d, D]}(p) = 0`, and `b₀` above the
angle/cutoff threshold, BOTH arms admit a `HasArmBlockChain` at rate `κ`:
- The non-`z` arm lies entirely in the `P`-piece and uses greedy ordinary blocks.
- The `z`-arm stitches a greedy prefix `iP → z_pre` (`|h_{z_pre} - b₀/4| ≤ η b₀ / 20`), ONE
  exceptional block `z_pre → r1` via `exceptional_block_norm_of_small_angle`, and a greedy suffix
  `r1 → b_end` in the `Q`-piece.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Helper 1: `b₀ ≤ SL.H q.1 (valleyPDate)` whenever both side drops are `≥ 2`. -/
private lemma b0_le_H_valleyPDate {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {x : LiftState Torus}
    (hrinj : Function.Injective x.2.2)
    (hdP2 : 2 ≤ firstLowerDist (SL.H x) x.2.2 (valleyPDir (SL.H x) x.2.2)) :
    (valleySmallerRise (SL.H x) x.2.2).toReal ≤ SL.H x (valleyPDate (SL.H x) x.2.2) := by
  have hdirP : valleyPDir (SL.H x) x.2.2 = -1 ∨ valleyPDir (SL.H x) x.2.2 = 1 :=
    valleyPDir_eq_neg_one_or_one _ _
  have hpkP := sidePeakDate_spec hdirP hrinj (SL.H_zero x) hdP2
  have hle : valleySmallerRise (SL.H x) x.2.2 ≤ ENNReal.ofReal (SL.H x (valleyPDate (SL.H x) x.2.2)) := by
    rw [show valleyPDate (SL.H x) x.2.2 = sidePeakDate (SL.H x) x.2.2 (valleyPDir (SL.H x) x.2.2) from rfl, hpkP.2.1]
    unfold valleySmallerRise
    rcases hdirP with hP | hP <;> rw [hP]
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hne : valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  exact h1.trans_eq (ENNReal.toReal_ofReal hpkP.2.2.1)

/-- Helper 2: locate the first date `r0_f ∈ inSeg iP l` (from `iP` toward `l`) with `h ≤ b₀ / 4`,
and prove `b₀ / 4 - (η / 25) * b₀ < h_{r0_f} ≤ b₀ / 4` via `hdepth` at `r0_f` + `SL.H_step_le`. -/
private lemma exists_r0_first_on_P_side {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {C_B D η : ℝ}
    (hCB : 6 ≤ C_B) (hD : 0 ≤ D) (hη_pos : 0 < η) (_hη_hi : η < 1 / 20)
    {q : LiftState Torus × ℝ} (hq : q ∈ valleyDom SL D) (hrinj : Function.Injective q.1.2.2)
    (hfin : lowerPairFinite SL q) (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2)
    (hN1 : valleyCount SL 1 D (lowerPairMap SL q) = 1)
    {B_torus GoodDisk : Set Torus}
    (hgood : lowerPairMap SL q ∈ BaseGoodPairSet SD SL B_torus GoodDisk C_B)
    (hx_hi : q.2 < (1 - η / 8) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal)
    (hb_ge : angleBlockCutoff C_B (unifTriConst F M₀ M_area C₁ C₂ C_B) η ≤
      (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) :
    let p := lowerPairMap SL q
    let l := firstDropSide (SL.H q.1) (-1) q.2
    let iP := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
    let b₀ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
    ∃ r0_f : ℕ, inSeg iP l r0_f ∧
      b₀ / 4 - (η / 25) * b₀ < SL.H q.1 ((r0_f : ℤ) - (l : ℤ)) ∧
      SL.H q.1 ((r0_f : ℤ) - (l : ℤ)) ≤ b₀ / 4 ∧
      (∀ t : ℕ, inSeg iP r0_f t → SL.H q.1 ((r0_f : ℤ) - (l : ℤ)) ≤ SL.H q.1 ((t : ℤ) - (l : ℤ))) := by
  classical
  intro p l iP b₀
  have hpk := lowerPair_peaks_and_piece_shape SL hD hq hrinj hfin hno hN1; dsimp only at hpk
  have hsp := lowerPairMap_spec SL hD hq hfin hno; dsimp only at hsp
  have hH_rel : ∀ t : ℕ, SL.H p.1 (t : ℤ) - p.2 = SL.H q.1 ((t : ℤ) - (l : ℤ)) + q.2 := fun t => by
    simp only [p, lowerPairMap, reroot, H_shiftZ, sub_eq_add_neg]; ring
  have hb20 : 20 ≤ b₀ := by unfold angleBlockCutoff at hb_ge; exact (le_max_left _ _).trans ((le_max_left _ _).trans hb_ge)
  have hb100 : 100 / η ≤ b₀ := by unfold angleBlockCutoff at hb_ge; exact (le_max_right _ _).trans ((le_max_left _ _).trans hb_ge)
  have hηb_pos : 0 < η * b₀ := mul_pos hη_pos (by linarith only [hb20])
  have hq2_lt_b : q.2 < b₀ := by linarith only [hx_hi, hηb_pos]
  have hdP2 : 2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 (valleyPDir (SL.H q.1) q.1.2.2) := by
    rcases valleyPDir_eq_neg_one_or_one (SL.H q.1) q.1.2.2 with hP | hP <;> [simpa [hP] using hpk.1.1; simpa [hP] using hpk.2.1.1]
  have hiP_rel : (iP : ℤ) - (l : ℤ) = valleyPDate (SL.H q.1) q.1.2.2 := by
    unfold valleyPDate; rw [show iP = if valleyPDir (SL.H q.1) q.1.2.2 = -1 then _ else _ from hpk.2.2.2.2.1]
    rcases valleyPDir_eq_neg_one_or_one (SL.H q.1) q.1.2.2 with hP | hP
    · rw [hP]; simpa only [↓reduceIte] using hpk.2.2.1.2.2.1
    · rw [hP]; simpa only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] using hpk.2.2.2.1.2.2.1
  have hHiP_ge : b₀ ≤ SL.H q.1 ((iP : ℤ) - (l : ℤ)) := by rw [hiP_rel]; exact b0_le_H_valleyPDate SL hrinj hdP2
  have hiP_le_lag : iP ≤ pairLag (SL.H p.1) p.2 := by
    rw [show iP = if valleyPDir (SL.H q.1) q.1.2.2 = -1 then _ else _ from hpk.2.2.2.2.1, hsp.2.2.1]
    split_ifs
    · have := hpk.2.2.1.2.1; omega
    · have := hpk.2.2.2.1.2.1; rw [hsp.2.2.1] at this; omega
  have hl_le_lag : l ≤ pairLag (SL.H p.1) p.2 := by rw [hsp.2.2.1]; omega
  let S : Finset ℕ := (Finset.Icc (min iP l) (max iP l)).filter (fun t => SL.H q.1 ((t : ℤ) - (l : ℤ)) ≤ b₀ / 4)
  have hSne : S.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩, by
    rw [sub_self, SL.H_zero]; linarith only [hb20]⟩⟩
  let r0_f : ℕ := if iP < l then S.min' hSne else S.max' hSne
  have hr0_mem : r0_f ∈ S := by dsimp only [r0_f]; split_ifs <;> [exact Finset.min'_mem S hSne; exact Finset.max'_mem S hSne]
  have hr0_seg : inSeg iP l r0_f := Finset.mem_Icc.mp (Finset.mem_filter.mp hr0_mem).1
  have hr0_le : SL.H q.1 ((r0_f : ℤ) - (l : ℤ)) ≤ b₀ / 4 := (Finset.mem_filter.mp hr0_mem).2
  have hr0_ne_iP : r0_f ≠ iP := fun h => by rw [h] at hr0_le; linarith only [hHiP_ge, hr0_le, hb20]
  have hr0_strict : ∀ t : ℕ, inSeg iP r0_f t → t ≠ r0_f → b₀ / 4 < SL.H q.1 ((t : ℤ) - (l : ℤ)) := fun t ht htn => by
    by_contra hle; push Not at hle
    have ht_S : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by dsimp only [inSeg] at hr0_seg ht ⊢; omega), hle⟩
    dsimp only [inSeg] at hr0_seg ht
    by_cases hdir : iP < l
    · have hle' : r0_f ≤ t := by simp only [r0_f, hdir, ↓reduceIte]; exact Finset.min'_le S t ht_S
      omega
    · have hge' : t ≤ r0_f := by simp only [r0_f, hdir, ↓reduceIte]; exact Finset.le_max' S t ht_S
      omega
  have hr0_min : ∀ t : ℕ, inSeg iP r0_f t → SL.H q.1 ((r0_f : ℤ) - (l : ℤ)) ≤ SL.H q.1 ((t : ℤ) - (l : ℤ)) := fun t ht => by
    by_cases htn : t = r0_f
    · rw [htn]
    · exact hr0_le.trans (hr0_strict t ht htn).le
  -- Single adjacent step `r0_prev → r0_f`, bounded via `hdepth` at `r0_f`!
  let r0_prev : ℕ := if iP < l then r0_f - 1 else r0_f + 1
  have hprev_in : inSeg iP r0_f r0_prev ∧ r0_prev ≠ r0_f := by
    dsimp only [inSeg, r0_prev] at hr0_seg ⊢; split_ifs <;> omega
  have hprev_gt : b₀ / 4 < SL.H q.1 ((r0_prev : ℤ) - (l : ℤ)) := hr0_strict r0_prev hprev_in.1 hprev_in.2
  have hr0_j : r0_f ≤ pairLag (SL.H p.1) p.2 := hr0_seg.2.trans (max_le hiP_le_lag hl_le_lag)
  let t_st : ℕ := min r0_f r0_prev
  let d_r0 : ℕ := min r0_f (pairLag (SL.H p.1) p.2 - r0_f)
  have hdiff_r0 : r0_f = r0_prev + 1 ∨ r0_prev = r0_f + 1 := by
    dsimp only [inSeg] at hr0_seg; dsimp only [r0_prev]; split_ifs <;> omega
  have hdt_le : min ((t_st : ℤ).natAbs : ℕ) (((t_st : ℤ) - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℕ) ≤ d_r0 + 1 := by
    dsimp only [t_st, d_r0]; rcases hdiff_r0 with h | h <;> omega
  have hΔr0_le : SL.H p.1 (r0_f : ℤ) - p.2 ≤ 2 * b₀ := by rw [hH_rel r0_f]; linarith only [hr0_le, hq2_lt_b, hb20]
  have hd_rpow : (d_r0 : ℝ) ^ (4 / 5 : ℝ) ≤ C_B ^ 2 * (2 + b₀) := by
    have hd1 := hgood.2.2.2.2.2.2.2.2.2 r0_f hr0_j
    have hcast : min (r0_f : ℝ) ((pairLag (SL.H p.1) p.2 : ℝ) - (r0_f : ℝ)) = (d_r0 : ℝ) := by
      dsimp only [d_r0]; rw [Nat.cast_min, Nat.cast_sub hr0_j]
    rw [hcast] at hd1
    have hdiv : (d_r0 : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ 2 * b₀ + C_B := by linarith only [hd1, hΔr0_le]
    have h1 : (d_r0 : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (2 * b₀ + C_B) :=
      ((div_le_iff₀ (by linarith only [hCB] : 0 < C_B)).mp hdiv).trans_eq (by ring)
    have h2 : 2 * b₀ + C_B ≤ C_B * (2 + b₀) := by nlinarith only [hCB, hb20]
    exact h1.trans (by calc C_B * (2 * b₀ + C_B) ≤ C_B * (C_B * (2 + b₀)) := mul_le_mul_of_nonneg_left h2 (by linarith only [hCB])
      _ = C_B ^ 2 * (2 + b₀) := by ring)
  have hbase_le : 2 + ((d_r0 + 1 : ℕ) : ℝ) ≤ (6 * C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) := by
    have hd_le : (d_r0 : ℝ) ≤ (C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg d_r0) _) hd_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
      rw [← Real.rpow_mul (Nat.cast_nonneg d_r0), show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
      exact hpow
    have h6_ge : (6 : ℝ) ≤ (6 : ℝ) ^ (5 / 4 : ℝ) := by
      calc (6 : ℝ) = (6 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 6).symm
        _ ≤ (6 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hpow_ge1 : (1 : ℝ) ≤ (C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) :=
      Real.one_le_rpow (by nlinarith only [hCB, hb20]) (by norm_num)
    have hsplit : (6 * C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) = (6 : ℝ) ^ (5 / 4 : ℝ) * (C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) := by
      rw [show 6 * C_B ^ 2 * (2 + b₀) = 6 * (C_B ^ 2 * (2 + b₀)) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    push_cast
    have hmul6 : 6 * (C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) ≤ (6 : ℝ) ^ (5 / 4 : ℝ) * (C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right h6_ge (by positivity)
    linarith only [hd_le, hpow_ge1, hsplit, hmul6]
  let P_step : ℝ := (5 / 4 : ℝ) * C_B
  let A_step : ℝ := 2 * C_B * (6 * C_B ^ 2) ^ P_step
  have hsb_le : 2 * (F.sec k_s).stepBound (p.1.1 (t_st : ℤ)) ≤ A_step * (2 + b₀) ^ P_step := by
    have hst := hgood.2.2.2.2.2.2.2.2.1 (t_st : ℤ)
    have hmin_cast : min (((t_st : ℤ).natAbs : ℕ) : ℝ) ((((t_st : ℤ) - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℕ) : ℝ) ≤
        ((d_r0 + 1 : ℕ) : ℝ) := by rw [← Nat.cast_min]; exact_mod_cast hdt_le
    calc 2 * (F.sec k_s).stepBound (p.1.1 (t_st : ℤ))
        ≤ 2 * (C_B * (2 + ((d_r0 + 1 : ℕ) : ℝ)) ^ C_B) :=
          mul_le_mul_of_nonneg_left (hst.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith only [hmin_cast]) (by linarith only [hCB])) (by linarith only [hCB]))) zero_le_two
      _ ≤ 2 * (C_B * ((6 * C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ)) ^ C_B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hbase_le (by linarith only [hCB])) (by linarith only [hCB])) zero_le_two
      _ = 2 * C_B * (6 * C_B ^ 2 * (2 + b₀)) ^ P_step := by rw [← Real.rpow_mul (by positivity), ← mul_assoc]
      _ = A_step * (2 + b₀) ^ P_step := by rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
  have hexp_st : max 2 (2 * (F.sec k_s).stepBound (p.1.1 (t_st : ℤ))) ≤ Real.exp ((η / 25) * b₀) := by
    have hpoly : A_step * (2 + b₀) ^ P_step ≤ Real.exp ((η / 25) * b₀) := by
      have hb_p : polyExpThresh A_step P_step (η / 25) ≤ b₀ := by
        unfold angleBlockCutoff at hb_ge; exact (le_max_left _ _).trans ((le_max_right _ _).trans hb_ge)
      exact poly_le_exp_of_ge (by dsimp only [A_step, P_step]; positivity) (by dsimp only [P_step]; positivity) (by positivity) hb_p
    have hη25 : 4 ≤ (η / 25) * b₀ := by
      have := (div_le_iff₀ hη_pos).mp hb100; linarith only [this]
    refine max_le ?_ (hsb_le.trans hpoly)
    linarith only [hη25, Real.add_one_le_exp ((η / 25) * b₀)]
  have hstep_H : |SL.H q.1 ((r0_prev : ℤ) - (l : ℤ)) - SL.H q.1 ((r0_f : ℤ) - (l : ℤ))| ≤ (η / 25) * b₀ := by
    have h1 := SL.H_step_le p.1 (t_st : ℤ)
    have hlog : Real.log (max 2 (2 * (F.sec k_s).stepBound (p.1.1 (t_st : ℤ)))) ≤ (η / 25) * b₀ := by
      calc Real.log (max 2 (2 * (F.sec k_s).stepBound (p.1.1 (t_st : ℤ))))
          ≤ Real.log (Real.exp ((η / 25) * b₀)) := Real.log_le_log (by positivity) hexp_st
        _ = (η / 25) * b₀ := Real.log_exp _
    have heq_abs : |SL.H q.1 ((r0_prev : ℤ) - (l : ℤ)) - SL.H q.1 ((r0_f : ℤ) - (l : ℤ))| =
        |SL.H p.1 ((t_st : ℤ) + 1) - SL.H p.1 (t_st : ℤ)| := by
      have hdiff : SL.H q.1 ((r0_prev : ℤ) - (l : ℤ)) - SL.H q.1 ((r0_f : ℤ) - (l : ℤ)) =
          SL.H p.1 (r0_prev : ℤ) - SL.H p.1 (r0_f : ℤ) := by
        have h1 := hH_rel r0_prev; have h2 := hH_rel r0_f; linarith only [h1, h2]
      rw [hdiff]
      have hcases : ((r0_prev : ℤ) = (t_st : ℤ) + 1 ∧ (r0_f : ℤ) = (t_st : ℤ)) ∨
          ((r0_f : ℤ) = (t_st : ℤ) + 1 ∧ (r0_prev : ℤ) = (t_st : ℤ)) := by
        dsimp only [t_st]; rcases hdiff_r0 with h | h <;> omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, abs_sub_comm]
    rw [heq_abs]; exact h1.trans hlog
  have hlo : b₀ / 4 - (η / 25) * b₀ < SL.H q.1 ((r0_f : ℤ) - (l : ℤ)) := by
    have := (abs_le.mp hstep_H).2; linarith only [hprev_gt, this]
  exact ⟨r0_f, hr0_seg, hlo, hr0_le, hr0_min⟩

/-- **Small-angle arm block chain (`R12` L143–159)**: under `|σ| ≤ exp(-η b₀)`, `(1 - η/4) b₀ < q.2 < (1 - η/8) b₀`,
`HasSideShape7a`, `N_{1, D}(p) = N_{a, D}(p) = 1`, `N_{a, (d, D]}(p) = 0`, and `b₀` above threshold,
BOTH arms of `p = lowerPairMap SL q` admit a `HasArmBlockChain` at rate `ctx.κ`. -/
theorem hasArmBlockChain_of_small_angle {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {C_B D η a d : ℝ}
    (hCB : 6 ≤ C_B) (hD : 0 ≤ D) (hd_nn : 0 ≤ d) (hdD : d ≤ D)
    (ha : 1 < a) (hη_pos : 0 < η) (hη_hi : η < 1 / 20)
    {q : LiftState Torus × ℝ} (hq : q ∈ valleyDom SL D) (hrinj : Function.Injective q.1.2.2)
    (hfin : lowerPairFinite SL q) (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2)
    (hN1 : valleyCount SL 1 D (lowerPairMap SL q) = 1)
    (hNa1 : valleyCount SL a D (lowerPairMap SL q) = 1)
    (hBand0 : valleyCountBand SL a d D (lowerPairMap SL q) = 0)
    {B_torus GoodDisk : Set Torus}
    (hgood : lowerPairMap SL q ∈ BaseGoodPairSet SD SL B_torus GoodDisk C_B)
    (h7a : HasSideShape7a SL q.1)
    (hσ : |valleyTransverseDet SL q.1| ≤ Real.exp (-η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal))
    (hx_lo : (1 - η / 4) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < q.2)
    (hx_hi : q.2 < (1 - η / 8) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal)
    {ctx : ArmBlockCtx SD}
    (hctx_orb : ctx.orb = (lowerPairMap SL q).1.1)
    (hctx_H : ctx.H = SL.H (lowerPairMap SL q).1)
    (hctx_j : ctx.j = pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2)
    (hctx_p : ctx.p = pairPeakIdx (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).1.2.2 (lowerPairMap SL q).2)
    (hctx_u : ctx.u = (lowerPairMap SL q).2)
    (hctx_CB : ctx.C_B = C_B)
    (hκ_le : ctx.κ ≤ min (min (1 / 4 : ℝ) ((a - 1) / (4 * a))) (η / 10))
    (hmcut_ge : shapeBlockCutoff C_B d ctx.κ ≤ ctx.m_cut)
    (hb_ge : max (angleBlockCutoff C_B (unifTriConst F M₀ M_area C₁ C₂ C_B) η) (2 * ctx.M_cut + 20) ≤
      (valleySmallerRise (SL.H q.1) q.1.2.2).toReal)
    (isLeft : Bool) :
    HasArmBlockChain ctx.Δ ctx.T ctx.j ctx.p (if isLeft then 0 else ctx.j) ctx.κ ctx.M_cut := by
  set p := lowerPairMap SL q
  set l := firstDropSide (SL.H q.1) (-1) q.2
  set lag := pairLag (SL.H p.1) p.2
  set iP := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
  set dirQ := valleyQDir (SL.H q.1) q.1.2.2
  set dQ := firstLowerDist (SL.H q.1) q.1.2.2 dirQ
  set b₀ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
  set b_end : ℕ := if isLeft then 0 else ctx.j
  have hbj : b_end ≤ ctx.j := by dsimp only [b_end]; cases isLeft <;> simp
  have hpk := lowerPair_peaks_and_piece_shape SL hD hq hrinj hfin hno hN1; dsimp only at hpk
  have hsp := lowerPairMap_spec SL hD hq hfin hno; dsimp only at hsp
  have hsh := hpk.2.2.2.2.2 ha.le hd_nn hdD hNa1 hBand0
  have hH_rel : ∀ t : ℕ, SL.H p.1 (t : ℤ) - p.2 = SL.H q.1 ((t : ℤ) - (l : ℤ)) + q.2 := fun t => by
    simp only [p, lowerPairMap, reroot, H_shiftZ, sub_eq_add_neg]; ring
  have hΔ_eq : ∀ t : ℕ, ctx.Δ t = SL.H p.1 (t : ℤ) - p.2 := fun t => by
    dsimp only [ArmBlockCtx.Δ]; rw [hctx_H, hctx_u]
  have hT_eq : ∀ u v : ℕ, ctx.T u v = transferMat (F.sec k_s).returnDeriv p.1.1 (u : ℤ) (v : ℤ) := fun u v => by
    dsimp only [ArmBlockCtx.T]; rw [hctx_orb]
  have hstep_ctx : ∀ t : ℤ, (F.sec k_s).stepBound (ctx.orb t) ≤
      ctx.C_B * (2 + (min t.natAbs (t - (ctx.j : ℤ)).natAbs : ℝ)) ^ ctx.C_B := fun t => by
    rw [hctx_orb, hctx_j, hctx_CB]; exact hgood.2.2.2.2.2.2.2.2.1 t
  have hκ_quarter : ctx.κ ≤ 1 / 4 := hκ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_η10 : ctx.κ ≤ η / 10 := hκ_le.trans (min_le_right _ _)
  have hlam_le : 1 + 1 / a ≤ 2 - 4 * ctx.κ := by
    have h1 : ctx.κ ≤ (a - 1) / (4 * a) := hκ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : 4 * ctx.κ ≤ (a - 1) / a := by
      have := (le_div_iff₀ (by linarith only [ha] : (0 : ℝ) < 4 * a)).mp h1
      rw [le_div_iff₀ (by linarith only [ha] : (0 : ℝ) < a)]; linarith only [this]
    have h3 : 1 + 1 / a = 2 - (a - 1) / a := by field_simp [(by linarith only [ha] : a ≠ 0)]; ring
    linarith only [h2, h3]
  have hfp := isFinitePair_pairLag hgood.1
  have hpos_int : ∀ i : ℕ, i ≤ lag → 0 < ctx.Δ i → 1 ≤ i ∧ i < lag := fun i hil hΔ => by
    rw [hΔ_eq] at hΔ
    have h1 : 1 ≤ i := by
      by_contra h0; have hi0 : i = 0 := by omega
      rw [hi0, Nat.cast_zero, SL.H_zero] at hΔ; linarith only [hΔ, hfp.2.1]
    have h2 : i < lag := by
      by_contra hge; have heq : i = lag := by omega
      rw [heq] at hΔ; linarith only [hΔ, hfp.2.2.1]
    exact ⟨h1, h2⟩
  have hdirQ : dirQ = -1 ∨ dirQ = 1 := valleyQDir_eq_neg_one_or_one _ _
  have hdirP : valleyPDir (SL.H q.1) q.1.2.2 = -dirQ := rfl
  have hdQ_bounds : 2 ≤ dQ ∧ dQ ≤ firstDropSide (SL.H q.1) dirQ q.2 := by
    rcases hdirQ with hQ | hQ <;> [simpa only [dQ, hQ] using hpk.1; simpa only [dQ, hQ] using hpk.2.1]
  have hlag_eq : lag = l + firstDropSide (SL.H q.1) 1 q.2 := hsp.2.2.1
  have hiP_def : iP = if valleyPDir (SL.H q.1) q.1.2.2 = -1 then
      l - (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs
    else l + (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs := hpk.2.2.2.2.1
  have hP_pos_shape : ∀ a' c' : ℕ, a' ≤ ctx.j → c' ≤ ctx.j →
      inSeg iP l a' → inSeg iP l c' → (∀ i : ℕ, inSeg a' c' i → i ≠ c' → 1 ≤ i ∧ i < lag) →
      ctx.M_cut ≤ ctx.Δ a' → ctx.Δ c' ≤ ctx.Δ a' - 1 →
      (∀ i : ℕ, inSeg a' c' i → i ≠ c' → ctx.Δ a' - 1 < ctx.Δ i) →
      (∀ i : ℕ, inSeg a' c' i → inSeg iP i a') →
      ∀ i : ℕ, inSeg a' c' i → eucOpNorm (ctx.T a' i) ≤ Real.exp ((1 - ctx.κ) * ctx.Δ a') :=
    fun a' c' haj hcj ha_l hc_l hint hcut hdrop hfirst ha_bet => by
      refine ordinary_block_norm_of_shape SL hctx_orb hctx_H (hctx_CB ▸ hCB) hstep_ctx hd_nn hκ_quarter hlam_le
        (hctx_CB ▸ hmcut_ge) haj hcj hcut hdrop hfirst fun i hi hic => ?_
      rw [hΔ_eq, hΔ_eq]
      have hi_l : inSeg iP l i := by dsimp only [inSeg] at ha_l hc_l hi ⊢; omega
      have hab := ha_bet i hi
      rcases valleyPDir_eq_neg_one_or_one (SL.H q.1) q.1.2.2 with hP | hP
      · have hiP_eq : iP = l - (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs := by
          rw [hiP_def, hP]; simp
        have hlt : iP < l := by rw [hiP_eq]; exact hpk.2.2.1.2.1
        have hi_le : i ≤ l := by dsimp only [inSeg] at hi_l; omega
        rw [← hiP_eq] at hsh
        exact hsh.1 i (hint i hi hic).1 hi_le a' hab.1 hab.2
      · have hiP_eq : iP = l + (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs := by
          rw [hiP_def, hP]; simp [show (1 : ℤ) ≠ -1 by decide]
        have hgt : l < iP := by rw [hiP_eq]; exact hpk.2.2.2.1.1
        have hi_ge : l ≤ i := by dsimp only [inSeg] at hi_l; omega
        rw [← hiP_eq] at hsh
        exact hsh.2 i hi_ge (hint i hi hic).2 a' hab.1 hab.2
  -- Split into the non-`z` arm (pure `P`-piece) and the `z`-arm (`P`-prefix + exceptional + `Q`-suffix)!
  by_cases hnonZ : (isLeft = true ∧ dirQ = 1) ∨ (isLeft = false ∧ dirQ = -1)
  · -- Case 1: Non-`z` arm lies entirely in the `P`-piece!
    refine hasArmBlockChain_of_greedy ctx hbj fun a' c' ha hc _ hcut hdrop hfirst => ?_
    have haj : a' ≤ ctx.j := ha.2.trans (max_le ctx.hpj hbj)
    have hcj : c' ≤ ctx.j := hc.2.trans (max_le haj hbj)
    refine ordinary_block_norm_of_shape SL hctx_orb hctx_H (hctx_CB ▸ hCB) hstep_ctx hd_nn hκ_quarter hlam_le
      (hctx_CB ▸ hmcut_ge) haj hcj hcut hdrop hfirst fun i hi hic => ?_
    have hij : i ≤ lag := hctx_j ▸ (hi.2.trans (max_le haj hcj))
    have hΔi_pos : 0 < ctx.Δ i := by linarith only [ctx.M_cut_ge_two, hcut, hfirst i hi hic]
    have hint := hpos_int i hij hΔi_pos
    have ha_bet : inSeg iP i a' := by rw [← hctx_p]; dsimp only [inSeg] at ha hc hi ⊢; omega
    rw [hΔ_eq, hΔ_eq]
    rcases hnonZ with ⟨hisL, hQ1⟩ | ⟨hisF, hQm1⟩
    · have hPm1 : valleyPDir (SL.H q.1) q.1.2.2 = -1 := by rw [hdirP, hQ1]
      have hiP_eq : iP = l - (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs := by rw [hiP_def, hPm1]; simp
      have hiP_lt : iP < l := by rw [hiP_eq]; exact hpk.2.2.1.2.1
      have hb0 : b_end = 0 := by simp [b_end, hisL]
      have hi_le : i ≤ l := by
        rw [hb0, hctx_p] at ha; rw [hb0] at hc; dsimp only [inSeg] at ha hc hi; omega
      rw [← hiP_eq] at hsh
      exact hsh.1 i hint.1 hi_le a' ha_bet.1 ha_bet.2
    · have hP1 : valleyPDir (SL.H q.1) q.1.2.2 = 1 := by rw [hdirP, hQm1]; norm_num
      have hiP_eq : iP = l + (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs := by
        rw [hiP_def, hP1]; simp [show (1 : ℤ) ≠ -1 by decide]
      have hiP_gt : l < iP := by rw [hiP_eq]; exact hpk.2.2.2.1.1
      have hblag : b_end = lag := by simp [b_end, hisF, hctx_j]
      have hi_ge : l ≤ i := by
        rw [hblag, hctx_p] at ha; rw [hblag] at hc; dsimp only [inSeg] at ha hc hi; omega
      rw [← hiP_eq] at hsh
      exact hsh.2 i hi_ge hint.2 a' ha_bet.1 ha_bet.2
  · -- Case 2: `z`-arm (`(isLeft = true ∧ dirQ = -1) ∨ (isLeft = false ∧ dirQ = 1)`).
    have hzArm : (isLeft = true ∧ dirQ = -1) ∨ (isLeft = false ∧ dirQ = 1) := by
      cases isLeft <;> rcases hdirQ with hQ | hQ <;> simp [hQ] at hnonZ ⊢
    set r1 : ℕ := if dirQ = -1 then l - dQ else l + dQ
    have horder : (dirQ = -1 → b_end = 0 ∧ r1 < l ∧ l < iP ∧ iP ≤ lag) ∧
        (dirQ = 1 → b_end = lag ∧ iP < l ∧ l < r1 ∧ r1 ≤ lag) := by
      constructor
      · intro hQ
        have hisL : isLeft = true := by rcases hzArm with ⟨h, _⟩ | ⟨_, h⟩; exact h; omega
        have hP1 : valleyPDir (SL.H q.1) q.1.2.2 = 1 := by rw [hdirP, hQ]; norm_num
        have hiP_gt : l < iP := by rw [hiP_def, hP1]; simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]; exact hpk.2.2.2.1.1
        have hiP_lag : iP ≤ lag := by rw [hiP_def, hP1]; simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]; exact hpk.2.2.2.1.2.1.le
        have hr1_val : r1 = l - dQ := by dsimp only [r1]; rw [hQ]; simp
        have hdQl : dQ ≤ l := by simpa only [dQ, hQ] using hpk.1.2
        exact ⟨by simp [b_end, hisL], by rw [hr1_val]; omega, hiP_gt, hiP_lag⟩
      · intro hQ
        have hisF : isLeft = false := by rcases hzArm with ⟨_, h⟩ | ⟨h, _⟩; omega; exact h
        have hPm1 : valleyPDir (SL.H q.1) q.1.2.2 = -1 := by rw [hdirP, hQ]
        have hiP_lt : iP < l := by rw [hiP_def, hPm1]; simp only [↓reduceIte]; exact hpk.2.2.1.2.1
        have hr1_val : r1 = l + dQ := by dsimp only [r1]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]
        have hdQr : dQ ≤ firstDropSide (SL.H q.1) 1 q.2 := by simpa only [dQ, hQ] using hpk.2.1.2
        exact ⟨by simp [b_end, hisF, hctx_j], hiP_lt, by rw [hr1_val]; omega, by rw [hr1_val, hlag_eq]; omega⟩
    have hb_ang : angleBlockCutoff C_B (unifTriConst F M₀ M_area C₁ C₂ C_B) η ≤ b₀ := (le_max_left _ _).trans hb_ge
    have hb_cut : 2 * ctx.M_cut + 20 ≤ b₀ := (le_max_right _ _).trans hb_ge
    have hb20 : 20 ≤ b₀ := by unfold angleBlockCutoff at hb_ang; exact (le_max_left _ _).trans ((le_max_left _ _).trans hb_ang)
    have hb100 : 100 / η ≤ b₀ := by unfold angleBlockCutoff at hb_ang; exact (le_max_right _ _).trans ((le_max_left _ _).trans hb_ang)
    have hηb_lt : η * b₀ < b₀ / 20 := by have h := mul_lt_mul_of_pos_right hη_hi (by linarith only [hb20] : 0 < b₀); linarith only [h]
    have h1_le : 1 ≤ η * b₀ / 100 := by have := (div_le_iff₀ hη_pos).mp hb100; linarith only [this]
    -- Step 2a: Locate `r0_f ∈ inSeg iP l` and run greedy prefix `iP → z_pre`!
    obtain ⟨r0_f, hr0f_seg0, hr0f_lo0, hr0f_hi0, hr0f_min0⟩ :=
      exists_r0_first_on_P_side SL hCB hD hη_pos hη_hi hq hrinj hfin hno hN1 hgood hx_hi hb_ang
    have hr0f_seg : inSeg iP l r0_f := hr0f_seg0
    have hr0f_lo : b₀ / 4 - (η / 25) * b₀ < SL.H q.1 ((r0_f : ℤ) - (l : ℤ)) := hr0f_lo0
    have hr0f_hi : SL.H q.1 ((r0_f : ℤ) - (l : ℤ)) ≤ b₀ / 4 := hr0f_hi0
    have hr0f_min : ∀ t : ℕ, inSeg iP r0_f t → SL.H q.1 ((r0_f : ℤ) - (l : ℤ)) ≤ SL.H q.1 ((t : ℤ) - (l : ℤ)) := hr0f_min0
    have hr0f_j : r0_f ≤ ctx.j := by
      rw [hctx_j]; rcases hdirQ with hQ | hQ
      · obtain ⟨_, _, hliP, hiPlag⟩ := horder.1 hQ; dsimp only [inSeg] at hr0f_seg; omega
      · obtain ⟨_, hiPl, hlr1, hr1lag⟩ := horder.2 hQ; dsimp only [inSeg] at hr0f_seg; omega
    obtain ⟨ch_pre, hdec_pre, hinc_pre, hseg_pre, hstop_pre⟩ :=
      exists_greedy_largeBlockChain ctx (b_end := r0_f) hr0f_j le_rfl fun a' c' ha hc _ hcut hdrop hfirst => by
        rw [hctx_p] at ha
        have haj : a' ≤ ctx.j := ha.2.trans (max_le (hctx_p ▸ ctx.hpj) hr0f_j)
        have hcj : c' ≤ ctx.j := hc.2.trans (max_le haj hr0f_j)
        have ha_l : inSeg iP l a' := by dsimp only [inSeg] at hr0f_seg ha ⊢; omega
        have hc_l : inSeg iP l c' := by dsimp only [inSeg] at hr0f_seg ha hc ⊢; omega
        exact hP_pos_shape a' c' haj hcj ha_l hc_l
          (fun i hi hic => hpos_int i (hctx_j ▸ (hi.2.trans (max_le haj hcj))) (by linarith only [ctx.M_cut_ge_two, hcut, hfirst i hi hic]))
          hcut hdrop hfirst (fun i hi => by dsimp only [inSeg] at ha hc hi ⊢; omega)
    set z_pre : ℕ := ch_pre.b (Fin.last ch_pre.K)
    have hzpre_r0f : inSeg iP r0_f z_pre := hctx_p ▸ hseg_pre
    have hzpre_l : inSeg iP l z_pre := by dsimp only [inSeg] at hr0f_seg hzpre_r0f ⊢; omega
    have hHzpre_ge : SL.H q.1 ((r0_f : ℤ) - (l : ℤ)) ≤ SL.H q.1 ((z_pre : ℤ) - (l : ℤ)) := hr0f_min z_pre hzpre_r0f
    have hΔzpre_gt_cut : ctx.M_cut < ctx.Δ z_pre := by
      have hx_lo' : b₀ - (η * b₀) / 4 < q.2 := by linarith only [hx_lo]
      have hlo' : b₀ / 4 - (η * b₀) / 25 < SL.H q.1 ((r0_f : ℤ) - (l : ℤ)) := by linarith only [hr0f_lo]
      rw [hΔ_eq, hH_rel]; linarith only [hx_lo', hlo', hHzpre_ge, hηb_lt, hb_cut, hb20]
    have hHzpre_hi : SL.H q.1 ((z_pre : ℤ) - (l : ℤ)) < b₀ / 4 + 1 := by
      rcases hstop_pre with hle | hno_drop
      · exact absurd hle (not_le.mpr hΔzpre_gt_cut)
      · have h1 := hno_drop r0_f ⟨min_le_right _ _, le_max_right _ _⟩
        rw [hΔ_eq, hΔ_eq, hH_rel, hH_rel] at h1
        linarith only [h1, hr0f_hi]
    have hzpre_h : |SL.H q.1 ((z_pre : ℤ) - (l : ℤ)) - b₀ / 4| ≤ η * b₀ / 20 := by
      rw [abs_le]; constructor <;> linarith only [hr0f_lo, hHzpre_ge, hHzpre_hi, h1_le, hηb_lt, hb20]
    have hzpre_min : ∀ t : ℕ, inSeg iP z_pre t → SL.H p.1 (z_pre : ℤ) ≤ SL.H p.1 (t : ℤ) := fun t ht => by
      have h1 := ch_pre.running_min (Fin.last ch_pre.K) t (hctx_p.symm ▸ ht)
      rw [hΔ_eq, hΔ_eq] at h1; linarith only [h1]
    -- Step 2b: Append ONE exceptional block `z_pre → r1`!
    have hr1_j : r1 ≤ ctx.j := by
      rw [hctx_j]; rcases hdirQ with hQ | hQ
      · obtain ⟨_, hr1l, hliP, hiPlag⟩ := horder.1 hQ; omega
      · exact (horder.2 hQ).2.2.2
    have hmono_mid : ((∀ k : Fin ch_pre.K, ch_pre.b k.castSucc ≤ ch_pre.b k.succ) ∧ z_pre ≤ r1) ∨
        ((∀ k : Fin ch_pre.K, ch_pre.b k.succ ≤ ch_pre.b k.castSucc) ∧ r1 ≤ z_pre) := by
      rcases hdirQ with hQ | hQ
      · obtain ⟨_, hr1l, hliP, _⟩ := horder.1 hQ
        have hr0f_le_iP : r0_f ≤ ctx.p := by rw [hctx_p]; dsimp only [inSeg] at hr0f_seg; omega
        exact Or.inr ⟨hdec_pre hr0f_le_iP, by dsimp only [inSeg] at hzpre_l; omega⟩
      · obtain ⟨_, hiPl, hlr1, _⟩ := horder.2 hQ
        have hiP_le_r0f : ctx.p ≤ r0_f := by rw [hctx_p]; dsimp only [inSeg] at hr0f_seg; omega
        exact Or.inl ⟨hinc_pre hiP_le_r0f, by dsimp only [inSeg] at hzpre_l; omega⟩
    have hr1_H_le0 : SL.H q.1 ((r1 : ℤ) - (l : ℤ)) ≤ 0 := by
      have hfd := firstLowerDist_spec (rfl : firstLowerDist (SL.H q.1) q.1.2.2 dirQ = dQ) (by omega)
      have hr1_rel : (r1 : ℤ) - (l : ℤ) = dirQ * (dQ : ℤ) := by
        rcases hdirQ with hQ | hQ
        · have hdQl : dQ ≤ l := by simpa only [dQ, hQ] using hpk.1.2
          dsimp only [r1]; rw [hQ]; simp; omega
        · dsimp only [r1]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]
      rw [hr1_rel]
      rcases hfd.1 with h | ⟨h, _⟩ <;> linarith only [h, SL.H_zero q.1]
    have hr1_run : ∀ i : ℕ, inSeg ctx.p r1 i → ctx.Δ r1 ≤ ctx.Δ i := fun i hi => by
      rw [hctx_p] at hi; rw [hΔ_eq, hΔ_eq, hH_rel, hH_rel]
      by_cases hir1 : i = r1
      · rw [hir1]
      · have hHi_nn : 0 ≤ SL.H q.1 ((i : ℤ) - (l : ℤ)) := by
          have hl_bet : inSeg iP r1 l := by
            rcases hdirQ with hQ | hQ
            · obtain ⟨_, hr1l, hliP, _⟩ := horder.1 hQ; dsimp only [inSeg]; omega
            · obtain ⟨_, hiPl, hlr1, _⟩ := horder.2 hQ; dsimp only [inSeg]; omega
          have hsplit : inSeg iP l i ∨ (inSeg l r1 i ∧ i ≠ r1) := by
            dsimp only [inSeg] at hi hl_bet ⊢; omega
          rcases hsplit with hiP_side | ⟨hiQ_side, hiQ_ne⟩
          · have hdirP_or : valleyPDir (SL.H q.1) q.1.2.2 = -1 ∨ valleyPDir (SL.H q.1) q.1.2.2 = 1 :=
              valleyPDir_eq_neg_one_or_one _ _
            have hdP2 : 2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 (valleyPDir (SL.H q.1) q.1.2.2) := by
              rcases hdirP_or with hP | hP <;> [simpa [hP] using hpk.1.1; simpa [hP] using hpk.2.1.1]
            have hpkP := sidePeakDate_spec hdirP_or hrinj (SL.H_zero q.1) hdP2
            obtain ⟨sP, _, hsPlt, hsPeq⟩ := hpkP.1
            have hsP_nat : (sidePeakDate (SL.H q.1) q.1.2.2 (valleyPDir (SL.H q.1) q.1.2.2)).natAbs = sP := by
              rw [hsPeq]; rcases hdirP_or with hP | hP <;> rw [hP] <;> simp
            have hi_eq : (i : ℤ) - (l : ℤ) = valleyPDir (SL.H q.1) q.1.2.2 * (((i : ℤ) - (l : ℤ)).natAbs : ℤ) ∧
                ((i : ℤ) - (l : ℤ)).natAbs < firstLowerDist (SL.H q.1) q.1.2.2 (valleyPDir (SL.H q.1) q.1.2.2) := by
              rcases hdirP_or with hP | hP
              · have hiP_v : iP = l - sP := by
                  rw [hiP_def, hP]; simp only [↓reduceIte]
                  rw [show (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs = sP by simpa [hP] using hsP_nat]
                rw [hiP_v] at hiP_side; dsimp only [inSeg] at hiP_side; exact ⟨by rw [hP]; omega, by omega⟩
              · have hiP_v : iP = l + sP := by
                  rw [hiP_def, hP]; simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
                  rw [show (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs = sP by simpa [hP] using hsP_nat]
                rw [hiP_v] at hiP_side; dsimp only [inSeg] at hiP_side; exact ⟨by rw [hP]; omega, by omega⟩
            rw [hi_eq.1]; exact side_height_nonneg SL hdP2 hi_eq.2
          · have hi_eq : (i : ℤ) - (l : ℤ) = dirQ * (((i : ℤ) - (l : ℤ)).natAbs : ℤ) ∧
                ((i : ℤ) - (l : ℤ)).natAbs < dQ := by
              rcases hdirQ with hQ | hQ
              · have hr1_v : r1 = l - dQ := by dsimp only [r1]; rw [hQ]; simp
                rw [hr1_v] at hiQ_side hiQ_ne; dsimp only [inSeg] at hiQ_side; exact ⟨by rw [hQ]; omega, by omega⟩
              · have hr1_v : r1 = l + dQ := by dsimp only [r1]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]
                rw [hr1_v] at hiQ_side hiQ_ne; dsimp only [inSeg] at hiQ_side; exact ⟨by rw [hQ]; omega, by omega⟩
            rw [hi_eq.1]; exact side_height_nonneg SL hdQ_bounds.1 hi_eq.2
        linarith only [hr1_H_le0, hHi_nn]
    have hr1_drop : ctx.Δ r1 ≤ ctx.Δ z_pre - 1 := by
      rw [hΔ_eq, hΔ_eq, hH_rel, hH_rel]; linarith only [hr1_H_le0, hr0f_lo, hHzpre_ge, hηb_lt, hb20]
    have hr1_norm : ∀ i : ℕ, inSeg z_pre r1 i → eucOpNorm (ctx.T z_pre i) ≤ Real.exp ((1 - ctx.κ) * ctx.Δ z_pre) := fun i hi => by
      rw [hT_eq, hΔ_eq]
      have h1 := exceptional_block_norm_of_small_angle SL hCB hD hη_pos hη_hi hq hrinj hfin hno hN1 hgood h7a hσ
        hx_lo hx_hi hb_ang hzpre_l hzpre_min hzpre_h i hi
      have hΔnn : 0 ≤ SL.H p.1 (z_pre : ℤ) - p.2 := by rw [← hΔ_eq]; linarith only [hΔzpre_gt_cut, ctx.M_cut_ge_two]
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hκ_η10]) hΔnn))
    let ch_mid := appendBlock ch_pre r1 hr1_j hmono_mid hr1_run hr1_drop hr1_norm hΔzpre_gt_cut.le
    have hch_mid_last : ch_mid.b (Fin.last ch_mid.K) = r1 := by simp [ch_mid, appendBlock]
    have hdec_mid : b_end ≤ ctx.p → ∀ k : Fin ch_mid.K, ch_mid.b k.succ ≤ ch_mid.b k.castSucc := fun hdir k => by
      rcases hdirQ with hQ | hQ
      · obtain ⟨_, hr1l, hliP, _⟩ := horder.1 hQ
        rcases ch_mid.monotone_arm with hinc' | hdec'
        · exfalso; let kL : Fin ch_mid.K := ⟨ch_pre.K, Nat.lt_succ_self ch_pre.K⟩
          have h1 := hinc' kL
          have h2 : ch_mid.b kL.castSucc = z_pre := by
            change (if hr : ch_pre.K < ch_pre.K + 1 then ch_pre.b ⟨ch_pre.K, hr⟩ else r1) = z_pre; simp [z_pre, Fin.last]
          have h3 : ch_mid.b kL.succ = r1 := by
            change (if hr : ch_pre.K + 1 < ch_pre.K + 1 then ch_pre.b ⟨ch_pre.K + 1, hr⟩ else r1) = r1; simp
          rw [h2, h3] at h1; dsimp only [inSeg] at hzpre_l; omega
        · exact hdec' k
      · exfalso; obtain ⟨hb_lag, hiPl, hlr1, hr1lag⟩ := horder.2 hQ; rw [hctx_p] at hdir; omega
    have hinc_mid : ctx.p ≤ b_end → ∀ k : Fin ch_mid.K, ch_mid.b k.castSucc ≤ ch_mid.b k.succ := fun hdir k => by
      rcases hdirQ with hQ | hQ
      · exfalso; obtain ⟨hb0, hr1l, hliP, _⟩ := horder.1 hQ; rw [hctx_p] at hdir; omega
      · obtain ⟨_, hiPl, hlr1, _⟩ := horder.2 hQ
        rcases ch_mid.monotone_arm with hinc' | hdec'
        · exact hinc' k
        · exfalso; let kL : Fin ch_mid.K := ⟨ch_pre.K, Nat.lt_succ_self ch_pre.K⟩
          have h1 := hdec' kL
          have h2 : ch_mid.b kL.castSucc = z_pre := by
            change (if hr : ch_pre.K < ch_pre.K + 1 then ch_pre.b ⟨ch_pre.K, hr⟩ else r1) = z_pre; simp [z_pre, Fin.last]
          have h3 : ch_mid.b kL.succ = r1 := by
            change (if hr : ch_pre.K + 1 < ch_pre.K + 1 then ch_pre.b ⟨ch_pre.K + 1, hr⟩ else r1) = r1; simp
          rw [h2, h3] at h1; dsimp only [inSeg] at hzpre_l; omega
    have hseg_mid : inSeg ctx.p b_end (ch_mid.b (Fin.last ch_mid.K)) := by
      rw [hch_mid_last, hctx_p]
      rcases hdirQ with hQ | hQ
      · obtain ⟨hb0, hr1l, hliP, _⟩ := horder.1 hQ; dsimp only [inSeg]; omega
      · obtain ⟨hb_lag, hiPl, hlr1, hr1lag⟩ := horder.2 hQ; dsimp only [inSeg]; omega
    -- Step 2c: Greedy suffix `r1 → b_end` in the `Q`-piece!
    obtain ⟨ch_fin, hdec_fin, hinc_fin, hseg_fin, hstop_fin⟩ :=
      exists_greedy_largeBlockChain_from ctx hbj le_rfl ch_mid hdec_mid hinc_mid hseg_mid
        fun a' c' ha hc _ hcut hdrop hfirst => by
          rw [hch_mid_last] at ha
          have haj : a' ≤ ctx.j := ha.2.trans (max_le hr1_j hbj)
          have hcj : c' ≤ ctx.j := hc.2.trans (max_le haj hbj)
          refine ordinary_block_norm_of_shape SL hctx_orb hctx_H (hctx_CB ▸ hCB) hstep_ctx hd_nn hκ_quarter hlam_le
            (hctx_CB ▸ hmcut_ge) haj hcj hcut.le hdrop hfirst fun i hi hic => ?_
          have hij : i ≤ lag := hctx_j ▸ (hi.2.trans (max_le haj hcj))
          have hΔi_pos : 0 < ctx.Δ i := by linarith only [ctx.M_cut_ge_two, hcut, hfirst i hi hic]
          have hint := hpos_int i hij hΔi_pos
          rw [hΔ_eq, hΔ_eq]
          have hpkQ := sidePeakDate_spec hdirQ hrinj (SL.H_zero q.1) hdQ_bounds.1
          obtain ⟨sQ, _, hsQlt, hsQeq⟩ := hpkQ.1
          have hsQ_nat : (sidePeakDate (SL.H q.1) q.1.2.2 dirQ).natAbs = sQ := by
            rw [hsQeq]; rcases hdirQ with hQ | hQ <;> rw [hQ] <;> simp
          rcases hdirQ with hQ | hQ
          · obtain ⟨hb0, hr1l, _, _⟩ := horder.1 hQ
            have hr1_v : r1 = l - dQ := by dsimp only [r1]; rw [hQ]; simp
            have hsQ_L : (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs = sQ := by simpa [hQ] using hsQ_nat
            have hdQl : dQ ≤ l := by simpa only [dQ, hQ] using hpk.1.2
            dsimp only [inSeg] at ha hc hi
            exact hsh.1 i hint.1 (by omega) a' (by rw [hsQ_L]; omega) (by rw [hsQ_L]; omega)
          · obtain ⟨hb_lag, _, hlr1, _⟩ := horder.2 hQ
            have hr1_v : r1 = l + dQ := by dsimp only [r1]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]
            have hsQ_R : (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs = sQ := by simpa [hQ] using hsQ_nat
            dsimp only [inSeg] at ha hc hi
            exact hsh.2 i (by omega) hint.2 a' (by rw [hsQ_R]; omega) (by rw [hsQ_R]; omega)
    exact hasArmBlockChain_of_largeBlockChain ctx ch_fin hdec_fin hinc_fin hseg_fin hstop_fin

end

end SmallParameterStandardMap.TwoPeak.R18
