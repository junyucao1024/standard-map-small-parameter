module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c3a2_ExceptionalCols

@[expose] public section

/-!
# `R18` Step 7c3a3: Exceptional-Block Transfer Bound Under Small Angle (`R12` Eq. (5), L149–159)

Proves `exceptional_block_norm_of_small_angle`: when `|σ| ≤ exp(-η b₀)` (`0 < η < 1/20`),
`(1 - η/4) b₀ < x < (1 - η/8) b₀`, `HasSideShape7a`, `|h_{r₀} - b₀/4| ≤ η b₀/20`, and
`b₀ ≥ angleBlockCutoff C_B C_T η`, transporting the unit-determinant frame
`(e_{r₀}, exp(h_{r₀}) • W_{r₀}^P)` yields `eucOpNorm (T_{r₀, i}) ≤ exp((1 - η/10) Δ_{r₀})`
for every `i ∈ inSeg r₀ r₁`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Bound `‖T_{r0, k}‖` for every `k ∈ inSeg r0 r1` strictly before `r1`. -/
private lemma exceptional_norm_before_r1 {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {C_B D η : ℝ}
    (hCB : 6 ≤ C_B) (hD : 0 ≤ D) (hη_pos : 0 < η) (hη_hi : η < 1 / 20)
    {q : LiftState Torus × ℝ} (hq : q ∈ valleyDom SL D) (hrinj : Function.Injective q.1.2.2)
    (hfin : lowerPairFinite SL q) (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2)
    (hN1 : valleyCount SL 1 D (lowerPairMap SL q) = 1)
    {B_torus GoodDisk : Set Torus}
    (hgood : lowerPairMap SL q ∈ BaseGoodPairSet SD SL B_torus GoodDisk C_B)
    (h7a : HasSideShape7a SL q.1)
    (hσ : |valleyTransverseDet SL q.1| ≤ Real.exp (-η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal))
    (hx_hi : q.2 < (1 - η / 8) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal)
    (hb20 : 20 ≤ (valleySmallerRise (SL.H q.1) q.1.2.2).toReal)
    {r0 : ℕ} (hr0_in : inSeg (pairPeakIdx (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).1.2.2 (lowerPairMap SL q).2)
      (firstDropSide (SL.H q.1) (-1) q.2) r0)
    (hr0_min : ∀ t : ℕ, inSeg (pairPeakIdx (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).1.2.2 (lowerPairMap SL q).2) r0 t →
      SL.H (lowerPairMap SL q).1 (r0 : ℤ) ≤ SL.H (lowerPairMap SL q).1 (t : ℤ))
    (hr0_h : |SL.H q.1 ((r0 : ℤ) - (firstDropSide (SL.H q.1) (-1) q.2 : ℤ)) -
      (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 4| ≤
      η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 20)
    {k : ℕ} (hk_seg : inSeg r0 (if valleyQDir (SL.H q.1) q.1.2.2 = -1 then
      firstDropSide (SL.H q.1) (-1) q.2 - firstLowerDist (SL.H q.1) q.1.2.2 (valleyQDir (SL.H q.1) q.1.2.2)
      else firstDropSide (SL.H q.1) (-1) q.2 + firstLowerDist (SL.H q.1) q.1.2.2 (valleyQDir (SL.H q.1) q.1.2.2)) k)
    (hkr1 : k ≠ (if valleyQDir (SL.H q.1) q.1.2.2 = -1 then
      firstDropSide (SL.H q.1) (-1) q.2 - firstLowerDist (SL.H q.1) q.1.2.2 (valleyQDir (SL.H q.1) q.1.2.2)
      else firstDropSide (SL.H q.1) (-1) q.2 + firstLowerDist (SL.H q.1) q.1.2.2 (valleyQDir (SL.H q.1) q.1.2.2))) :
    let p := lowerPairMap SL q
    let l := firstDropSide (SL.H q.1) (-1) q.2
    let b₀ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
    let C_T := unifTriConst F M₀ M_area C₁ C₂ C_B
    eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 (r0 : ℤ) (k : ℤ)) ≤
      (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ (2 * C_T) *
        (Real.exp (b₀ - SL.H q.1 ((r0 : ℤ) - (l : ℤ))) +
          Real.exp (SL.H q.1 ((r0 : ℤ) - (l : ℤ)) + (1 - η) * b₀)) := by
  intro p l b₀ C_T
  set dirQ := valleyQDir (SL.H q.1) q.1.2.2
  set dQ := firstLowerDist (SL.H q.1) q.1.2.2 dirQ
  set r1 : ℕ := if dirQ = -1 then l - dQ else l + dQ
  have hpk := lowerPair_peaks_and_piece_shape SL hD hq hrinj hfin hno hN1; dsimp only at hpk
  have hsp := lowerPairMap_spec SL hD hq hfin hno; dsimp only at hsp
  have hcons_q : IsConsistentSectionOrbit F k_s q.1.1 (SL.H q.1) q.1.2.1 :=
    isConsistentSectionOrbit_of_lowerPair SL hgood
  have hdet_q : ∀ t : ℤ, ((F.sec k_s).returnDeriv (q.1.1 t)).det = 1 := fun t => (hcons_q.2 t).2.2.2.1
  have hH_rel : ∀ t : ℕ, SL.H p.1 (t : ℤ) - p.2 = SL.H q.1 ((t : ℤ) - (l : ℤ)) + q.2 := fun t => by
    simp only [p, lowerPairMap, reroot, H_shiftZ, sub_eq_add_neg]; ring
  have hdirQ : dirQ = -1 ∨ dirQ = 1 := valleyQDir_eq_neg_one_or_one _ _
  have hdirP : valleyPDir (SL.H q.1) q.1.2.2 = -dirQ := rfl
  have hdQ_bounds : 2 ≤ dQ ∧ dQ ≤ firstDropSide (SL.H q.1) dirQ q.2 := by
    rcases hdirQ with hQ | hQ
    · simpa only [dQ, hQ] using hpk.1
    · simpa only [dQ, hQ] using hpk.2.1
  have hlag_p : pairLag (SL.H p.1) p.2 = l + firstDropSide (SL.H q.1) 1 q.2 := hsp.2.2.1
  have hCT_ge2 : 2 ≤ C_T := unifTriConst_ge_two F M₀ M_area C₁ C₂ C_B
  set iL := l - (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs
  set iR := l + (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs
  set iP := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
  have hiP_eq : iP = if valleyPDir (SL.H q.1) q.1.2.2 = -1 then iL else iR := hpk.2.2.2.2.1
  let iQ : ℕ := if dirQ = -1 then iL else iR
  have hiP_rel : (iP : ℤ) - (l : ℤ) = valleyPDate (SL.H q.1) q.1.2.2 := by
    unfold valleyPDate; rw [hiP_eq]
    rcases valleyPDir_eq_neg_one_or_one (SL.H q.1) q.1.2.2 with hP | hP
    · rw [hP]; simpa only [↓reduceIte] using hpk.2.2.1.2.2.1
    · rw [hP]; simpa only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] using hpk.2.2.2.1.2.2.1
  have hiQ_rel : (iQ : ℤ) - (l : ℤ) = valleyQDate (SL.H q.1) q.1.2.2 := by
    change (iQ : ℤ) - (l : ℤ) = sidePeakDate (SL.H q.1) q.1.2.2 dirQ
    dsimp only [iQ]
    rcases hdirQ with hQ | hQ
    · rw [hQ]; simpa only [↓reduceIte] using hpk.2.2.1.2.2.1
    · rw [hQ]; simpa only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] using hpk.2.2.2.1.2.2.1
  have hiP_le_lag : iP ≤ pairLag (SL.H p.1) p.2 := by
    rw [hiP_eq, hlag_p]; split_ifs
    · have := hpk.2.2.1.2.1; omega
    · have := hpk.2.2.2.1.2.1; rw [hsp.2.2.1] at this; omega
  have hiQ_le_lag : iQ ≤ pairLag (SL.H p.1) p.2 := by
    dsimp only [iQ]; rw [hlag_p]; split_ifs
    · have := hpk.2.2.1.2.1; omega
    · have := hpk.2.2.2.1.2.1; rw [hsp.2.2.1] at this; omega
  have hl_le_lag : l ≤ pairLag (SL.H p.1) p.2 := by rw [hlag_p]; omega
  have hr0_in' : inSeg iP l r0 := hr0_in
  have hr0_le_lag : r0 ≤ pairLag (SL.H p.1) p.2 := hr0_in'.2.trans (max_le hiP_le_lag hl_le_lag)
  have hr1_le_lag : r1 ≤ pairLag (SL.H p.1) p.2 := by
    rw [hlag_p]; rcases hdirQ with hQ | hQ
    · dsimp only [r1]; rw [hQ]; simp; omega
    · dsimp only [r1]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]; have := hdQ_bounds.2; rw [hQ] at this; omega
  have hk_le_lag : k ≤ pairLag (SL.H p.1) p.2 := hk_seg.2.trans (max_le hr0_le_lag hr1_le_lag)
  have hηb_pos : 0 < η * b₀ := mul_pos hη_pos (by linarith only [hb20])
  have hηb_lt : η * b₀ < b₀ / 20 := by have h := mul_lt_mul_of_pos_right hη_hi (by linarith only [hb20] : 0 < b₀); linarith only [h]
  have hq2_pos : 0 < q.2 := hq.2.1
  have hq2_lt_b : q.2 < b₀ := by have h1 : q.2 < (1 - η / 8) * b₀ := hx_hi; linarith only [h1, hηb_pos]
  set z_r0 : ℤ := (r0 : ℤ) - (l : ℤ)
  set z_k : ℤ := (k : ℤ) - (l : ℤ)
  have hr0_h' : |SL.H q.1 z_r0 - b₀ / 4| ≤ η * b₀ / 20 := hr0_h
  have hr0_bounds := abs_le.mp hr0_h'
  have hhr0_pos : 0 < SL.H q.1 z_r0 := by linarith only [hr0_bounds.1, hb20, hηb_lt]
  have hhr0_le : SL.H q.1 z_r0 ≤ b₀ / 2 := by linarith only [hr0_bounds.2, hb20, hηb_lt]
  -- Frame `F0 = [e0 | w0]` and inverse `F0inv`
  set e0 : ℝ × ℝ := q.1.2.1 z_r0
  set w0 : ℝ × ℝ := Real.exp (SL.H q.1 z_r0) • heightFrameVec SL q.1 (valleyPDate (SL.H q.1) q.1.2.2) z_r0
  have he0_sq : normSq2 e0 = 1 := by
    have hn1 := (hcons_q.2 z_r0).2.2.2.2.1
    have hsq := congrArg (· ^ 2) hn1
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
  have hdet_F0 : det2 e0 w0 = 1 := (heightFrameVec_det_and_diff SL hcons_q).1 (valleyPDate (SL.H q.1) q.1.2.2) z_r0
  let F0 : Matrix (Fin 2) (Fin 2) ℝ := !![e0.1, w0.1; e0.2, w0.2]
  let F0inv : Matrix (Fin 2) (Fin 2) ℝ := !![w0.2, -w0.1; -e0.2, e0.1]
  have hF0_mul : F0 * F0inv = 1 := by
    have hd : e0.1 * w0.2 - e0.2 * w0.1 = 1 := hdet_F0
    ext a b'; fin_cases a <;> fin_cases b' <;> simp [F0, F0inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf at hd ⊢ <;> linarith only [hd]
  have hw0_norm : norm2 w0 ≤ Real.sqrt 2 * C_T * 2 ^ C_T * (2 + b₀) ^ C_T := by
    have hmin_r0 : ∀ t : ℕ, min iP r0 ≤ t → t ≤ max iP r0 → SL.H q.1 z_r0 ≤ SL.H q.1 ((t : ℤ) - (l : ℤ)) := fun t hlo hhi => by
      have h1 := hr0_min t ⟨hlo, hhi⟩; have h2 := hH_rel r0; have h3 := hH_rel t; linarith only [h1, h2, h3]
    have hbd := heightFrameVec_norm_le_of_triangle SL hCB hD hq hfin hno hgood hiP_le_lag hr0_le_lag hmin_r0
    dsimp only at hbd; rw [hiP_rel] at hbd
    rw [show norm2 w0 = Real.exp (SL.H q.1 z_r0) * norm2 (heightFrameVec SL q.1 (valleyPDate (SL.H q.1) q.1.2.2) z_r0) by
      rw [show w0 = Real.exp (SL.H q.1 z_r0) • _ from rfl, norm2_smul_eq, abs_of_pos (Real.exp_pos _)]]
    calc Real.exp (SL.H q.1 z_r0) * norm2 (heightFrameVec SL q.1 (valleyPDate (SL.H q.1) q.1.2.2) z_r0)
        ≤ Real.exp (SL.H q.1 z_r0) * (Real.sqrt 2 * C_T * (2 + |SL.H q.1 z_r0 + q.2|) ^ C_T *
            Real.exp (SL.H q.1 z_r0 - 2 * SL.H q.1 z_r0)) := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      _ = Real.sqrt 2 * C_T * (2 + |SL.H q.1 z_r0 + q.2|) ^ C_T *
            (Real.exp (SL.H q.1 z_r0) * Real.exp (SL.H q.1 z_r0 - 2 * SL.H q.1 z_r0)) := by ring
      _ = Real.sqrt 2 * C_T * (2 + |SL.H q.1 z_r0 + q.2|) ^ C_T := by
            rw [← Real.exp_add, show SL.H q.1 z_r0 + (SL.H q.1 z_r0 - 2 * SL.H q.1 z_r0) = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ Real.sqrt 2 * C_T * (2 * (2 + b₀)) ^ C_T := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by linarith only [hCT_ge2])) (by positivity)
            rw [abs_of_pos (by linarith only [hhr0_pos, hq2_pos])]; linarith only [hhr0_le, hq2_lt_b, hb20]
      _ = Real.sqrt 2 * C_T * 2 ^ C_T * (2 + b₀) ^ C_T := by rw [Real.mul_rpow zero_le_two (by linarith only [hb20])]; ring
  set T_k := transferMat (F.sec k_s).returnDeriv p.1.1 (r0 : ℤ) (k : ℤ)
  have hT_shift : T_k = transferMat (F.sec k_s).returnDeriv q.1.1 z_r0 z_k := by
    have hsh := transferMat_shift (F.sec k_s).returnDeriv q.1.1 (-(l : ℤ)) (r0 : ℤ) (k : ℤ)
    have horb_eq : (fun s : ℤ => q.1.1 (-(l : ℤ) + s)) = p.1.1 := funext fun s => by
      change q.1.1 (-(l : ℤ) + s) = q.1.1 (s + -(l : ℤ)); rw [add_comm]
    rw [horb_eq, add_comm (-(l : ℤ)) (r0 : ℤ), add_comm (-(l : ℤ)) (k : ℤ)] at hsh
    dsimp only [T_k, z_r0, z_k]; rw [sub_eq_add_neg, sub_eq_add_neg]; exact hsh
  have hcol0 : matApp (T_k * F0) (1, 0) = Real.exp (SL.H q.1 z_k - SL.H q.1 z_r0) • q.1.2.1 z_k := by
    rw [show matApp (T_k * F0) (1, 0) = matApp T_k (matApp F0 (1, 0)) from sl2MatApp_mul T_k F0 (1, 0)]
    rw [show matApp F0 (1, 0) = e0 by ext <;> simp [matApp, F0], hT_shift]
    exact transferMat_app_e hcons_q z_r0 z_k
  have hcol1 : matApp (T_k * F0) (0, 1) =
      Real.exp (SL.H q.1 z_r0) • heightFrameVec SL q.1 (valleyPDate (SL.H q.1) q.1.2.2) z_k := by
    rw [show matApp (T_k * F0) (0, 1) = matApp T_k (matApp F0 (0, 1)) from sl2MatApp_mul T_k F0 (0, 1)]
    rw [show matApp F0 (0, 1) = w0 by ext <;> simp [matApp, F0], hT_shift]
    dsimp only [w0, heightFrameVec]
    rw [show matApp (transferMat (F.sec k_s).returnDeriv q.1.1 z_r0 z_k) (Real.exp (SL.H q.1 z_r0) • _) =
      Real.exp (SL.H q.1 z_r0) • matApp (transferMat (F.sec k_s).returnDeriv q.1.1 z_r0 z_k) _ from sl2MatApp_smul _ _ _]
    congr 1
    rw [show matApp (transferMat (F.sec k_s).returnDeriv q.1.1 z_r0 z_k)
        (matApp (transferMat (F.sec k_s).returnDeriv q.1.1 (valleyPDate (SL.H q.1) q.1.2.2) z_r0) _) =
      matApp (transferMat (F.sec k_s).returnDeriv q.1.1 z_r0 z_k *
        transferMat (F.sec k_s).returnDeriv q.1.1 (valleyPDate (SL.H q.1) q.1.2.2) z_r0) _ from (sl2MatApp_mul _ _ _).symm,
      transferMat_mul_of_det_one hdet_q _ z_r0 z_k]
  have hek_n : norm2 (q.1.2.1 z_k) = 1 := (hcons_q.2 z_k).2.2.2.2.1
  have hk_split : inSeg r0 l k ∨ (inSeg l r1 k ∧ k ≠ l) := by
    have hl_between : inSeg r0 r1 l := by
      rcases hdirQ with hQ | hQ
      · have hP1 : valleyPDir (SL.H q.1) q.1.2.2 = 1 := by rw [hdirP, hQ]; norm_num
        have hiP_gt : l < iP := by rw [hiP_eq, hP1]; simp [show (1 : ℤ) ≠ -1 by decide]; exact hpk.2.2.2.1.1
        have hr1_lt : r1 < l := by dsimp only [r1]; rw [hQ]; simp; omega
        dsimp only [inSeg] at hr0_in' ⊢; omega
      · have hPm1 : valleyPDir (SL.H q.1) q.1.2.2 = -1 := by rw [hdirP, hQ]
        have hiP_lt : iP < l := by rw [hiP_eq, hPm1]; simp; exact hpk.2.2.1.2.1
        have hr1_gt : l < r1 := by dsimp only [r1]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]; omega
        dsimp only [inSeg] at hr0_in' ⊢; omega
    dsimp only [inSeg] at hk_seg hl_between ⊢; omega
  have hcols_bd : norm2 (matApp (T_k * F0) (1, 0)) ≤ Real.exp (b₀ - SL.H q.1 z_r0) ∧
      norm2 (matApp (T_k * F0) (0, 1)) ≤
        (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T * Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀) := by
    rcases hk_split with hk_P | ⟨hk_Q, _⟩
    · have hdP2 : 2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 (valleyPDir (SL.H q.1) q.1.2.2) := by
        rcases valleyPDir_eq_neg_one_or_one (SL.H q.1) q.1.2.2 with hP | hP <;> [simpa [hP] using hpk.1.1; simpa [hP] using hpk.2.1.1]
      have hiP_val : (valleyPDir (SL.H q.1) q.1.2.2 = -1 → iP = l - (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs) ∧
          (valleyPDir (SL.H q.1) q.1.2.2 = 1 → iP = l + (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs) :=
        ⟨fun hP => by rw [hiP_eq, hP]; simp [iL], fun hP => by rw [hiP_eq, hP]; simp [iR, show (1 : ℤ) ≠ -1 by decide]⟩
      exact exceptional_cols_P_side SL hrinj h7a hCT_ge2 hb20 hηb_lt hq2_pos hq2_lt_b hdP2 hiP_val hr0_in' hk_P hr0_h'
        hcol0 hcol1 hek_n (fun m_h hm => by
          have h := heightFrameVec_norm_le_of_triangle SL hCB hD hq hfin hno hgood hiP_le_lag hk_le_lag hm
          dsimp only at h; rwa [hiP_rel] at h)
    · have hiQ_val : (dirQ = -1 → iQ = l - (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs ∧ r1 = l - firstLowerDist (SL.H q.1) q.1.2.2 (-1)) ∧
          (dirQ = 1 → iQ = l + (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs ∧ r1 = l + firstLowerDist (SL.H q.1) q.1.2.2 1) :=
        ⟨fun hQ => ⟨by dsimp only [iQ]; rw [hQ]; simp [iL], by dsimp only [r1, dQ]; rw [hQ]; simp⟩,
         fun hQ => ⟨by dsimp only [iQ]; rw [hQ]; simp [iR, show (1 : ℤ) ≠ -1 by decide],
           by dsimp only [r1, dQ]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]⟩⟩
      exact exceptional_cols_Q_side SL hrinj hcons_q h7a hσ hCT_ge2 hb20 hηb_lt hq2_pos hq2_lt_b hdQ_bounds.1
        (fun _ => hpk.1.2) hiQ_val hk_Q hkr1 hcol0 hcol1 hek_n (fun m_h hm => by
          have h := heightFrameVec_norm_le_of_triangle SL hCB hD hq hfin hno hgood hiQ_le_lag hk_le_lag hm
          dsimp only at h; rwa [hiQ_rel] at h)
  have hge1_b : (1 : ℝ) ≤ (2 + b₀) ^ C_T := Real.one_le_rpow (by linarith only [hb20]) (by linarith only [hCT_ge2])
  have hF0inv_le : eucOpNorm F0inv ≤ (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T := by
    calc eucOpNorm F0inv ≤ 1 + norm2 w0 := eucOpNorm_frameInv_le he0_sq
      _ ≤ 1 * (2 + b₀) ^ C_T + Real.sqrt 2 * C_T * 2 ^ C_T * (2 + b₀) ^ C_T := add_le_add (by linarith only [hge1_b]) hw0_norm
      _ = (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T := by ring
  have hTF0_le : eucOpNorm (T_k * F0) ≤
      (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T *
        (Real.exp (b₀ - SL.H q.1 z_r0) + Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀)) := by
    refine (eucOpNorm_le_add_cols (T_k * F0)).trans ?_
    have hbig : (1 : ℝ) ≤ (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T :=
      one_le_mul_of_one_le_of_one_le (by linarith only [show (0 : ℝ) ≤ Real.sqrt 2 * C_T * 2 ^ C_T by positivity]) hge1_b
    have h1 := (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hbig (Real.exp_pos (b₀ - SL.H q.1 z_r0)).le)
    have h2 : (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T * Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀) ≤
        (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T * Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only) (by positivity)) (Real.exp_pos _).le
    linarith only [hcols_bd.1, hcols_bd.2, h1, h2]
  have hTk_eq : T_k = (T_k * F0) * F0inv := by rw [Matrix.mul_assoc, hF0_mul, Matrix.mul_one]
  calc eucOpNorm T_k = eucOpNorm ((T_k * F0) * F0inv) := by rw [← hTk_eq]
    _ ≤ eucOpNorm (T_k * F0) * eucOpNorm F0inv := eucOpNorm_mul_le' _ _
    _ ≤ ((2 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T *
          (Real.exp (b₀ - SL.H q.1 z_r0) + Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀))) *
          ((1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T) :=
        mul_le_mul hTF0_le hF0inv_le (norm_nonneg _) (by positivity)
    _ = (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) *
          ((2 + b₀) ^ C_T * (2 + b₀) ^ C_T) *
          (Real.exp (b₀ - SL.H q.1 z_r0) + Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀)) := by ring
    _ = (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) *
          (2 + b₀) ^ (2 * C_T) *
          (Real.exp (b₀ - SL.H q.1 z_r0) + Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀)) := by
        rw [← Real.rpow_add (by linarith only [hb20]), two_mul]

/-- **Exceptional block norm (`R12` L149–159)**: under `|σ| ≤ exp(-η b₀)` (`0 < η < 1/20`),
`(1 - η/4) b₀ < x < (1 - η/8) b₀`, `HasSideShape7a`, `|h_{r_0} - b₀/4| ≤ η b₀ / 20`,
`r_1` at the first lower rank on the `Q`-side, and `b₀ ≥ angleBlockCutoff C_B C_T η`, every
`i ∈ inSeg r_0 r_1` satisfies `eucOpNorm (T_{r_0, i}) ≤ exp((1 - η / 10) Δ_{r_0})`. -/
theorem exceptional_block_norm_of_small_angle {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {C_B D η : ℝ}
    (hCB : 6 ≤ C_B) (hD : 0 ≤ D) (hη_pos : 0 < η) (hη_hi : η < 1 / 20)
    {q : LiftState Torus × ℝ} (hq : q ∈ valleyDom SL D) (hrinj : Function.Injective q.1.2.2)
    (hfin : lowerPairFinite SL q) (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2)
    (hN1 : valleyCount SL 1 D (lowerPairMap SL q) = 1)
    {B_torus GoodDisk : Set Torus}
    (hgood : lowerPairMap SL q ∈ BaseGoodPairSet SD SL B_torus GoodDisk C_B)
    (h7a : HasSideShape7a SL q.1)
    (hσ : |valleyTransverseDet SL q.1| ≤ Real.exp (-η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal))
    (hx_lo : (1 - η / 4) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < q.2)
    (hx_hi : q.2 < (1 - η / 8) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal)
    (hb_ge : angleBlockCutoff C_B (unifTriConst F M₀ M_area C₁ C₂ C_B) η ≤
      (valleySmallerRise (SL.H q.1) q.1.2.2).toReal)
    {r0 : ℕ} (hr0_in : inSeg (pairPeakIdx (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).1.2.2 (lowerPairMap SL q).2)
      (firstDropSide (SL.H q.1) (-1) q.2) r0)
    (hr0_min : ∀ t : ℕ, inSeg (pairPeakIdx (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).1.2.2 (lowerPairMap SL q).2) r0 t →
      SL.H (lowerPairMap SL q).1 (r0 : ℤ) ≤ SL.H (lowerPairMap SL q).1 (t : ℤ))
    (hr0_h : |SL.H q.1 ((r0 : ℤ) - (firstDropSide (SL.H q.1) (-1) q.2 : ℤ)) -
      (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 4| ≤
      η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 20) :
    let p := lowerPairMap SL q
    let l := firstDropSide (SL.H q.1) (-1) q.2
    let dirQ := valleyQDir (SL.H q.1) q.1.2.2
    let dQ := firstLowerDist (SL.H q.1) q.1.2.2 dirQ
    let r1 : ℕ := if dirQ = -1 then l - dQ else l + dQ
    ∀ i : ℕ, inSeg r0 r1 i →
      eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 (r0 : ℤ) (i : ℤ)) ≤
        Real.exp ((1 - η / 10) * (SL.H p.1 (r0 : ℤ) - p.2)) := by
  intro p l dirQ dQ r1 i hi_seg
  set b₀ : ℝ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
  set C_T : ℝ := unifTriConst F M₀ M_area C₁ C₂ C_B
  set z_r0 : ℤ := (r0 : ℤ) - (l : ℤ)
  have hCT_ge2 : 2 ≤ C_T := unifTriConst_ge_two F M₀ M_area C₁ C₂ C_B
  have hb20 : 20 ≤ b₀ := by unfold angleBlockCutoff at hb_ge; exact (le_max_left _ _).trans ((le_max_left _ _).trans hb_ge)
  have hηb_pos : 0 < η * b₀ := mul_pos hη_pos (by linarith)
  have hηb_lt : η * b₀ < b₀ / 20 := by have := mul_lt_mul_of_pos_right hη_hi (by linarith : 0 < b₀); linarith
  have hq2_lt_b : q.2 < b₀ := by linarith
  have hpk := lowerPair_peaks_and_piece_shape SL hD hq hrinj hfin hno hN1; dsimp only at hpk
  have hcons_p : IsConsistentSectionOrbit F k_s p.1.1 (SL.H p.1) p.1.2.1 := BaseGoodPairSet.hcons hgood
  have hdet_p : ∀ t : ℤ, ((F.sec k_s).returnDeriv (p.1.1 t)).det = 1 := fun t => (hcons_p.2 t).2.2.2.1
  let P_step : ℝ := (5 / 4 : ℝ) * C_B
  let A_step : ℝ := 2 * C_B * (6 * C_B ^ 2) ^ P_step
  have hA_step_ge1 : 1 ≤ A_step := by
    have h1 : (1 : ℝ) ≤ (6 * C_B ^ 2) ^ P_step := Real.one_le_rpow (by nlinarith [hCB]) (by dsimp only [P_step]; positivity)
    dsimp only [A_step]; exact one_le_mul_of_one_le_of_one_le (by linarith) h1
  have hpoly_Ti : eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 (r0 : ℤ) (i : ℤ)) ≤
      (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * A_step *
        (2 + b₀) ^ (2 * C_T + P_step) *
        (Real.exp (b₀ - SL.H q.1 z_r0) + Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀)) := by
    by_cases hir1 : i = r1
    · subst hir1
      let k_prev : ℕ := if dirQ = -1 then r1 + 1 else r1 - 1
      have hdirQ : dirQ = -1 ∨ dirQ = 1 := valleyQDir_eq_neg_one_or_one _ _
      have hdQ2 : 2 ≤ dQ := by rcases hdirQ with hQ | hQ <;> [simpa [dQ, hQ] using hpk.1.1; simpa [dQ, hQ] using hpk.2.1.1]
      have hdQl : dirQ = -1 → dQ ≤ l := fun hQ => by simpa [dQ, hQ] using hpk.1.2
      have hk_prev_seg : inSeg r0 r1 k_prev ∧ k_prev ≠ r1 := by
        have hdirP : valleyPDir (SL.H q.1) q.1.2.2 = -dirQ := rfl
        have hr0_in' : inSeg (pairPeakIdx (SL.H p.1) p.1.2.2 p.2) l r0 := hr0_in
        rcases hdirQ with hQ | hQ
        · have hP1 : valleyPDir (SL.H q.1) q.1.2.2 = 1 := by rw [hdirP, hQ]; norm_num
          have hiP_gt : l < pairPeakIdx (SL.H p.1) p.1.2.2 p.2 := by
            rw [hpk.2.2.2.2.1, hP1]; simp [show (1 : ℤ) ≠ -1 by decide]; exact hpk.2.2.2.1.1
          have hr1_val : r1 = l - dQ := by dsimp only [r1]; rw [hQ]; simp
          have := hdQl hQ
          dsimp only [inSeg, k_prev] at hr0_in' ⊢; rw [hQ]; simp only [↓reduceIte]; rw [hr1_val]; omega
        · have hPm1 : valleyPDir (SL.H q.1) q.1.2.2 = -1 := by rw [hdirP, hQ]
          have hiP_lt : pairPeakIdx (SL.H p.1) p.1.2.2 p.2 < l := by
            rw [hpk.2.2.2.2.1, hPm1]; simp; exact hpk.2.2.1.2.1
          have hr1_val : r1 = l + dQ := by dsimp only [r1]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]
          dsimp only [inSeg, k_prev] at hr0_in' ⊢; rw [hQ]; simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
          rw [hr1_val]; omega
      have hprev_bd := exceptional_norm_before_r1 SL hCB hD hη_pos hη_hi hq hrinj hfin hno hN1 hgood
        h7a hσ hx_hi hb20 hr0_in hr0_min hr0_h hk_prev_seg.1 hk_prev_seg.2
      have hstep_bd := step_norm_at_r1 SL hCB hD hq hrinj hfin hno hN1 hgood hq2_lt_b hb20
      dsimp only at hprev_bd hstep_bd
      rw [(transferMat_mul_of_det_one hdet_p (r0 : ℤ) (k_prev : ℤ) (r1 : ℤ)).symm]
      calc eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 (k_prev : ℤ) (r1 : ℤ) *
              transferMat (F.sec k_s).returnDeriv p.1.1 (r0 : ℤ) (k_prev : ℤ))
          ≤ eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 (k_prev : ℤ) (r1 : ℤ)) *
              eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 (r0 : ℤ) (k_prev : ℤ)) := eucOpNorm_mul_le' _ _
        _ ≤ (A_step * (2 + b₀) ^ P_step) *
              ((1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ (2 * C_T) *
                (Real.exp (b₀ - SL.H q.1 z_r0) + Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀))) :=
            mul_le_mul hstep_bd hprev_bd (norm_nonneg _) (by positivity)
        _ = (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * A_step *
              ((2 + b₀) ^ (2 * C_T) * (2 + b₀) ^ P_step) *
              (Real.exp (b₀ - SL.H q.1 z_r0) + Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀)) := by ring
        _ = (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * A_step *
              (2 + b₀) ^ (2 * C_T + P_step) *
              (Real.exp (b₀ - SL.H q.1 z_r0) + Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀)) := by rw [← Real.rpow_add (by linarith)]
    · have hprev := exceptional_norm_before_r1 SL hCB hD hη_pos hη_hi hq hrinj hfin hno hN1 hgood
        h7a hσ hx_hi hb20 hr0_in hr0_min hr0_h hi_seg hir1
      dsimp only at hprev
      have hge1_p : (1 : ℝ) ≤ A_step * (2 + b₀) ^ P_step :=
        one_le_mul_of_one_le_of_one_le hA_step_ge1 (Real.one_le_rpow (by linarith) (by dsimp only [P_step]; positivity))
      refine hprev.trans ?_
      rw [Real.rpow_add (by linarith)]
      have hfac : (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ (2 * C_T) ≤
          (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * A_step *
            ((2 + b₀) ^ (2 * C_T) * (2 + b₀) ^ P_step) := by
        have hpos : 0 ≤ (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ (2 * C_T) := by positivity
        calc (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ (2 * C_T)
            = ((1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ (2 * C_T)) * 1 := (mul_one _).symm
          _ ≤ ((1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ (2 * C_T)) *
                (A_step * (2 + b₀) ^ P_step) := mul_le_mul_of_nonneg_left hge1_p hpos
          _ = (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * A_step *
                ((2 + b₀) ^ (2 * C_T) * (2 + b₀) ^ P_step) := by ring
      exact mul_le_mul_of_nonneg_right hfac (by positivity)
  have hexp_bd := exceptional_block_exponent_bound hη_pos hη_hi hb20 hx_lo hx_hi hr0_h
    (show |q.2 - q.2| ≤ η * b₀ / 20 by rw [sub_self, abs_zero]; positivity)
  have hmax_exp : Real.exp (b₀ - SL.H q.1 z_r0) + Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀) ≤
      2 * Real.exp ((1 - 2 * (η / 10)) * (q.2 + SL.H q.1 z_r0)) := by
    have h1 : b₀ - SL.H q.1 z_r0 ≤ (1 - 2 * (η / 10)) * (q.2 + SL.H q.1 z_r0) :=
      (le_max_left _ _).trans (hexp_bd.2.2.2.2.1.trans hexp_bd.2.2.2.2.2)
    have h2 : SL.H q.1 z_r0 + (1 - η) * b₀ ≤ (1 - 2 * (η / 10)) * (q.2 + SL.H q.1 z_r0) :=
      (le_max_right _ _).trans (hexp_bd.2.2.2.2.1.trans hexp_bd.2.2.2.2.2)
    linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
  have hpoly_exp : 2 * (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * A_step *
      (2 + b₀) ^ (2 * C_T + P_step) ≤ Real.exp ((η / 10) * b₀) := by
    have hb_poly : polyExpThresh
        (2 * (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * A_step)
        (2 * C_T + P_step) (η / 10) ≤ b₀ := by
      unfold angleBlockCutoff at hb_ge
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hb_ge)
    exact poly_le_exp_of_ge (by positivity) (by dsimp only [P_step]; positivity) (by positivity) hb_poly
  have hr0_bounds := abs_le.mp hr0_h
  have hb_le_Δ : b₀ ≤ q.2 + SL.H q.1 z_r0 := by linarith [hx_lo, hr0_bounds.1, hηb_lt, hb20]
  have hΔ_eq : SL.H p.1 (r0 : ℤ) - p.2 = q.2 + SL.H q.1 z_r0 := by
    simp only [p, lowerPairMap, reroot, H_shiftZ, sub_eq_add_neg]; dsimp only [z_r0, l]; rw [sub_eq_add_neg]; ring
  rw [hΔ_eq]
  calc eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 (r0 : ℤ) (i : ℤ))
      ≤ (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * A_step *
          (2 + b₀) ^ (2 * C_T + P_step) *
          (2 * Real.exp ((1 - 2 * (η / 10)) * (q.2 + SL.H q.1 z_r0))) :=
        hpoly_Ti.trans (mul_le_mul_of_nonneg_left hmax_exp (by positivity))
    _ = (2 * (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * A_step *
          (2 + b₀) ^ (2 * C_T + P_step)) * Real.exp ((1 - 2 * (η / 10)) * (q.2 + SL.H q.1 z_r0)) := by ring
    _ ≤ Real.exp ((η / 10) * b₀) * Real.exp ((1 - 2 * (η / 10)) * (q.2 + SL.H q.1 z_r0)) :=
        mul_le_mul_of_nonneg_right hpoly_exp (Real.exp_pos _).le
    _ ≤ Real.exp ((η / 10) * (q.2 + SL.H q.1 z_r0)) * Real.exp ((1 - 2 * (η / 10)) * (q.2 + SL.H q.1 z_r0)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb_le_Δ (by positivity))) (Real.exp_pos _).le
    _ = Real.exp ((1 - η / 10) * (q.2 + SL.H q.1 z_r0)) := by rw [← Real.exp_add]; congr 1; ring

end

end SmallParameterStandardMap.TwoPeak.R18
