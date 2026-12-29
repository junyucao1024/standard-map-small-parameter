module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c3a1_HeightFrameDefs

@[expose] public section

/-!
# `R18` Step 7c3a2: Exceptional-Block Cutoffs, Step Bound & Column Bounds (`R12` L149–159)

1. `angleBlockCutoff`: explicit threshold `B_ang(C_B, C_T, η)`.
2. `side_height_nonneg`, `qSide_height_le_b0`, `eucOpNorm_frameInv_le`, `step_norm_at_r1`:
   one-step and frame-inverse norm bounds on saturated lower pairs.
3. `exceptional_cols_P_side`, `exceptional_cols_Q_side`: column bounds for `T_{r_0, k} * F_0`
   on the `P`-side (`k ∈ inSeg r_0 l`) and `Q`-side (`k ∈ inSeg l r_1 \ {r_1}`).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Explicit threshold `B_ang(C_B, C_T, η)` above which `|σ| ≤ exp(-η b₀)` yields the
exceptional-block norm bound `‖T_{r_0, i}‖ ≤ exp((1 - η / 10) Δ_{r_0})` (`R12` L155–159). -/
def angleBlockCutoff (C_B C_T η : ℝ) : ℝ :=
  let P_step := (5 / 4 : ℝ) * C_B
  let A_step := 2 * C_B * (6 * C_B ^ 2) ^ P_step
  let C_poly := 2 * (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + Real.sqrt 2 * C_T * 2 ^ C_T) * A_step
  let P_poly := 2 * C_T + P_step
  max (max 20 (100 / η)) (max (polyExpThresh A_step P_step (η / 25)) (polyExpThresh C_poly P_poly (η / 10)))

namespace inSeg

variable {a b c d i : ℕ}

lemma asc (h : inSeg a b i) (hab : a ≤ b) : a ≤ i ∧ i ≤ b := by
  simpa only [inSeg, min_eq_left hab, max_eq_right hab] using h

lemma desc (h : inSeg a b i) (hba : b ≤ a) : b ≤ i ∧ i ≤ a := by
  simpa only [inSeg, min_eq_right hba, max_eq_left hba] using h

lemma of_asc (h : a ≤ i) (h' : i ≤ b) : inSeg a b i :=
  ⟨(min_le_left ..).trans h, h'.trans (le_max_right ..)⟩

lemma of_desc (h : b ≤ i) (h' : i ≤ a) : inSeg a b i :=
  ⟨(min_le_right ..).trans h, h'.trans (le_max_left ..)⟩

lemma sub (hc : inSeg a b c) (hd : inSeg a b d) (hi : inSeg c d i) : inSeg a b i :=
  ⟨(le_min hc.1 hd.1).trans hi.1, hi.2.trans (max_le hc.2 hd.2)⟩

lemma between (hc : inSeg a b c) (hd : inSeg c b d) : inSeg a d c := by
  rcases le_total a b with h | h
  · exact of_asc (hc.asc h).1 (hd.asc (hc.asc h).2).1
  · exact of_desc (hd.desc (hc.desc h).1).2 (hc.desc h).2

lemma split_at (hi : inSeg a b i) (c : ℕ) : inSeg a c i ∨ inSeg c b i := by
  rcases le_total a b with h | h
  · rcases le_total i c with l | r
    · exact .inl (of_asc (hi.asc h).1 l)
    · exact .inr (of_asc r (hi.asc h).2)
  · rcases le_total c i with r | l
    · exact .inl (of_desc r (hi.desc h).2)
    · exact .inr (of_desc (hi.desc h).1 l)

end inSeg

lemma inSeg_trans_right {a b c d : ℕ} (h1 : inSeg a b c) (h2 : inSeg c b d) : inSeg a b d :=
  h1.sub ⟨min_le_right .., le_max_right ..⟩ h2

lemma inSeg_sub_of_mem_Icc {a b c d : ℕ} (h1 : inSeg a b c) (h2 : min a c ≤ d ∧ d ≤ max a c) :
    inSeg a b d :=
  inSeg.sub ⟨min_le_left .., le_max_left ..⟩ h1 h2

/-- Helper 1: `0 ≤ SL.H q.1 (dir * m)` for every `m < firstLowerDist ... dir`. -/
lemma side_height_nonneg {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {x : LiftState Torus} {dir : ℤ}
    (hd : 2 ≤ firstLowerDist (SL.H x) x.2.2 dir) {m : ℕ} (hm : m < firstLowerDist (SL.H x) x.2.2 dir) :
    0 ≤ SL.H x (dir * (m : ℤ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Nat.cast_zero, mul_zero, SL.H_zero]
  · have hfd := firstLowerDist_spec (rfl : firstLowerDist (SL.H x) x.2.2 dir = _) (by omega)
    by_contra hneg; push Not at hneg
    exact hfd.2 m hm_pos hm (Or.inl (by rwa [SL.H_zero]))

/-- Helper 2: `SL.H q.1 (dirQ * m) ≤ b₀` for every `m < firstLowerDist ... dirQ`. -/
lemma qSide_height_le_b0 {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {x : LiftState Torus}
    (hrinj : Function.Injective x.2.2)
    (hdQ : 2 ≤ firstLowerDist (SL.H x) x.2.2 (valleyQDir (SL.H x) x.2.2))
    {m : ℕ} (hm : m < firstLowerDist (SL.H x) x.2.2 (valleyQDir (SL.H x) x.2.2)) :
    SL.H x (valleyQDir (SL.H x) x.2.2 * (m : ℤ)) ≤ (valleySmallerRise (SL.H x) x.2.2).toReal := by
  set dirQ := valleyQDir (SL.H x) x.2.2
  have hdirQ : dirQ = -1 ∨ dirQ = 1 := valleyQDir_eq_neg_one_or_one _ _
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Nat.cast_zero, mul_zero, SL.H_zero]; exact ENNReal.toReal_nonneg
  · have hpkQ := sidePeakDate_spec hdirQ hrinj (SL.H_zero x) hdQ
    have hsrQ : sideRise (SL.H x) x.2.2 dirQ = valleySmallerRise (SL.H x) x.2.2 := by
      unfold dirQ valleyQDir valleySmallerRise; split_ifs with h1 h2
      · exact (min_eq_left h1.le).symm
      · exact (min_eq_right h2.le).symm
      · have heq := le_antisymm (not_lt.mp h2) (not_lt.mp h1); simp [heq]
      · have heq := le_antisymm (not_lt.mp h2) (not_lt.mp h1); simp [heq]
    have hHQ_eq : SL.H x (valleyQDate (SL.H x) x.2.2) = (valleySmallerRise (SL.H x) x.2.2).toReal := by
      have h1 : ENNReal.ofReal (SL.H x (valleyQDate (SL.H x) x.2.2)) = valleySmallerRise (SL.H x) x.2.2 := by
        rw [← hsrQ]; exact hpkQ.2.1
      rw [← h1, ENNReal.toReal_ofReal (show 0 ≤ SL.H x (valleyQDate (SL.H x) x.2.2) from hpkQ.2.2.1)]
    by_cases hmeq : dirQ * (m : ℤ) = valleyQDate (SL.H x) x.2.2
    · rw [hmeq, hHQ_eq]
    · have hHQ_eq' : SL.H x (sidePeakDate (SL.H x) x.2.2 dirQ) = (valleySmallerRise (SL.H x) x.2.2).toReal := hHQ_eq
      rcases hpkQ.2.2.2 m hm_pos hm hmeq with h | ⟨h, _⟩ <;> linarith [hHQ_eq']

/-- Helper 3: `eucOpNorm F0inv ≤ 1 + norm2 w0` for `F0inv = !![w0.2, -w0.1; -e0.2, e0.1]` when
`normSq2 e0 = 1`. -/
lemma eucOpNorm_frameInv_le {e0 w0 : ℝ × ℝ} (he0_sq : normSq2 e0 = 1) :
    eucOpNorm !![w0.2, -w0.1; -e0.2, e0.1] ≤ 1 + norm2 w0 := by
  let F0inv : Matrix (Fin 2) (Fin 2) ℝ := !![w0.2, -w0.1; -e0.2, e0.1]
  have hw0_nn : 0 ≤ norm2 w0 := Real.sqrt_nonneg _
  have hnn : 0 ≤ 1 + norm2 w0 := by linarith
  refine eucOpNorm_le_of_bound F0inv hnn fun v => ?_
  have he0_n : norm2 e0 = 1 := by unfold norm2; rw [he0_sq, Real.sqrt_one]
  have h1 : |w0.2 * v.1 + -w0.1 * v.2| ≤ norm2 w0 * norm2 v := by
    have hdet := abs_det2_le_norm2_mul w0 v
    simpa only [det2, show w0.2 * v.1 + -w0.1 * v.2 = -(w0.1 * v.2 - w0.2 * v.1) by ring, abs_neg] using hdet
  have h2 : |-e0.2 * v.1 + e0.1 * v.2| ≤ norm2 v := by
    have hdet := abs_det2_le_norm2_mul e0 v
    rw [he0_n, one_mul] at hdet
    simpa only [det2, show -e0.2 * v.1 + e0.1 * v.2 = e0.1 * v.2 - e0.2 * v.1 by ring] using hdet
  have hsq : normSq2 (matApp F0inv v) ≤ ((1 + norm2 w0) * norm2 v) ^ 2 := by
    unfold normSq2 matApp F0inv
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq1 : (w0.2 * v.1 + -w0.1 * v.2) ^ 2 ≤ (norm2 w0 * norm2 v) ^ 2 := by
      rw [← sq_abs (w0.2 * v.1 + -w0.1 * v.2)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 : (-e0.2 * v.1 + e0.1 * v.2) ^ 2 ≤ norm2 v ^ 2 := by
      rw [← sq_abs (-e0.2 * v.1 + e0.1 * v.2)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hw0v : 0 ≤ norm2 w0 * norm2 v ^ 2 := mul_nonneg hw0_nn (sq_nonneg _)
    have hid : ((1 + norm2 w0) * norm2 v) ^ 2 - ((norm2 w0 * norm2 v) ^ 2 + norm2 v ^ 2) =
        2 * (norm2 w0 * norm2 v ^ 2) := by ring
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hnn (Real.sqrt_nonneg _)))

/-- Helper 4: one-step polynomial norm bound at `k_prev → r1` (adjacent to `r1` on the `Q`-side). -/
lemma step_norm_at_r1 {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {C_B D : ℝ}
    (hCB : 6 ≤ C_B) (hD : 0 ≤ D) {q : LiftState Torus × ℝ}
    (hq : q ∈ valleyDom SL D) (hrinj : Function.Injective q.1.2.2)
    (hfin : lowerPairFinite SL q) (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2)
    (hN1 : valleyCount SL 1 D (lowerPairMap SL q) = 1)
    {B_torus GoodDisk : Set Torus}
    (hgood : lowerPairMap SL q ∈ BaseGoodPairSet SD SL B_torus GoodDisk C_B)
    (hq2_lt_b : q.2 < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal)
    (hb20 : 20 ≤ (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) :
    let p := lowerPairMap SL q
    let l := firstDropSide (SL.H q.1) (-1) q.2
    let dirQ := valleyQDir (SL.H q.1) q.1.2.2
    let dQ := firstLowerDist (SL.H q.1) q.1.2.2 dirQ
    let r1 : ℕ := if dirQ = -1 then l - dQ else l + dQ
    let k_prev : ℕ := if dirQ = -1 then r1 + 1 else r1 - 1
    let b₀ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
    let P_step := (5 / 4 : ℝ) * C_B
    let A_step := 2 * C_B * (6 * C_B ^ 2) ^ P_step
    eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 (k_prev : ℤ) (r1 : ℤ)) ≤
      A_step * (2 + b₀) ^ P_step := by
  intro p l dirQ dQ r1 k_prev b₀ P_step A_step
  have hpk := lowerPair_peaks_and_piece_shape SL hD hq hrinj hfin hno hN1; dsimp only at hpk
  have hsp := lowerPairMap_spec SL hD hq hfin hno; dsimp only at hsp
  have hcons_p : IsConsistentSectionOrbit F k_s p.1.1 (SL.H p.1) p.1.2.1 := BaseGoodPairSet.hcons hgood
  have hdet_p : ∀ t : ℤ, ((F.sec k_s).returnDeriv (p.1.1 t)).det = 1 := fun t => (hcons_p.2 t).2.2.2.1
  have hH_rel : ∀ t : ℕ, SL.H p.1 (t : ℤ) - p.2 = SL.H q.1 ((t : ℤ) - (l : ℤ)) + q.2 := fun t => by
    simp only [p, lowerPairMap, reroot, H_shiftZ, sub_eq_add_neg]; ring
  have hdirQ : dirQ = -1 ∨ dirQ = 1 := valleyQDir_eq_neg_one_or_one _ _
  have hdQ_bounds : 2 ≤ dQ ∧ dQ ≤ firstDropSide (SL.H q.1) dirQ q.2 := by
    rcases hdirQ with hQ | hQ
    · simpa only [dQ, hQ] using hpk.1
    · simpa only [dQ, hQ] using hpk.2.1
  have hlag_p : pairLag (SL.H p.1) p.2 = l + firstDropSide (SL.H q.1) 1 q.2 := hsp.2.2.1
  have hk_prev_j : k_prev ≤ pairLag (SL.H p.1) p.2 := by
    rw [hlag_p]; rcases hdirQ with hQ | hQ
    · dsimp only [k_prev, r1]; rw [hQ]; simp; omega
    · dsimp only [k_prev, r1]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]
      have := hdQ_bounds.2; rw [hQ] at this; omega
  set t_st : ℕ := min k_prev r1
  have ht_step_norm : eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 (k_prev : ℤ) (r1 : ℤ)) ≤
      2 * (F.sec k_s).stepBound (p.1.1 (t_st : ℤ)) := by
    have hstep1 : ∀ a : ℤ, transferMat (F.sec k_s).returnDeriv p.1.1 a (a + 1) = (F.sec k_s).returnDeriv (p.1.1 a) := fun a => by
      unfold transferMat; simp only [show a ≤ a + 1 by omega, ↓reduceIte, show (a + 1 - a).toNat = 1 by omega]
      simp [forwardTransfer]
    rcases hdirQ with hQ | hQ
    · have hk_eq : (k_prev : ℤ) = (r1 : ℤ) + 1 := by dsimp only [k_prev]; rw [hQ]; simp
      have ht_eq : t_st = r1 := by dsimp only [t_st, k_prev]; rw [hQ]; simp
      rw [eucOpNorm_transferMat_symm hdet_p, hk_eq, hstep1, ht_eq]
      exact returnDeriv_opNorm_le_two_stepBound SD (hcons_p.2 (r1 : ℤ)).1
    · have hr1_eq : (r1 : ℤ) = (k_prev : ℤ) + 1 := by
        dsimp only [k_prev, r1]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]; omega
      have ht_eq : t_st = k_prev := by dsimp only [t_st, k_prev, r1]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]
      rw [hr1_eq, hstep1, ht_eq]
      exact returnDeriv_opNorm_le_two_stepBound SD (hcons_p.2 (k_prev : ℤ)).1
  have hΔprev_le : SL.H p.1 (k_prev : ℤ) - p.2 ≤ 2 * b₀ := by
    rw [hH_rel k_prev]
    have hQ_m : (k_prev : ℤ) - (l : ℤ) = dirQ * (Int.natAbs ((k_prev : ℤ) - (l : ℤ)) : ℤ) ∧
        Int.natAbs ((k_prev : ℤ) - (l : ℤ)) < dQ := by
      rcases hdirQ with hQ | hQ
      · have hr1_val : r1 = l - dQ := by dsimp only [r1]; rw [hQ]; simp
        have hk_val : k_prev = l - dQ + 1 := by dsimp only [k_prev]; rw [hQ, hr1_val]; simp
        have hdQl : dQ ≤ l := by simpa only [hQ] using hdQ_bounds.2
        rw [hk_val, hQ]; omega
      · have hr1_val : r1 = l + dQ := by dsimp only [r1]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]
        have hk_val : k_prev = l + dQ - 1 := by dsimp only [k_prev]; rw [hQ, hr1_val]; simp [show (1 : ℤ) ≠ -1 by decide]
        rw [hk_val, hQ]; omega
    have hle := qSide_height_le_b0 SL hrinj hdQ_bounds.1 hQ_m.2
    rw [← hQ_m.1] at hle; linarith
  let d_prev : ℕ := min k_prev (pairLag (SL.H p.1) p.2 - k_prev)
  have hdt_le : min ((t_st : ℤ).natAbs : ℕ) (((t_st : ℤ) - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℕ) ≤ d_prev + 1 := by
    have hdiff : t_st = k_prev ∨ t_st + 1 = k_prev := by
      rcases hdirQ with hQ | hQ
      · right; dsimp only [t_st, k_prev]; rw [hQ]; simp
      · left; dsimp only [t_st, k_prev, r1]; rw [hQ]; simp [show (1 : ℤ) ≠ -1 by decide]
    dsimp only [d_prev]; rcases hdiff with h | h <;> omega
  have hd_rpow : (d_prev : ℝ) ^ (4 / 5 : ℝ) ≤ C_B ^ 2 * (2 + b₀) := by
    have hd1 := hgood.2.2.2.2.2.2.2.2.2 k_prev hk_prev_j
    have hcast : min (k_prev : ℝ) ((pairLag (SL.H p.1) p.2 : ℝ) - (k_prev : ℝ)) = (d_prev : ℝ) := by
      dsimp only [d_prev]; rw [Nat.cast_min, Nat.cast_sub hk_prev_j]
    rw [hcast] at hd1
    have hdiv : (d_prev : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ 2 * b₀ + C_B := by linarith
    have h1 : (d_prev : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (2 * b₀ + C_B) :=
      ((div_le_iff₀ (by linarith : 0 < C_B)).mp hdiv).trans_eq (by ring)
    have h2 : 2 * b₀ + C_B ≤ C_B * (2 + b₀) := by nlinarith [hCB, hb20]
    exact h1.trans (by calc C_B * (2 * b₀ + C_B) ≤ C_B * (C_B * (2 + b₀)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = C_B ^ 2 * (2 + b₀) := by ring)
  have hbase_le : 2 + ((d_prev + 1 : ℕ) : ℝ) ≤ (6 * C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) := by
    have hd_le : (d_prev : ℝ) ≤ (C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg d_prev) _) hd_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
      rw [← Real.rpow_mul (Nat.cast_nonneg d_prev), show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
      exact hpow
    have h6_ge : (6 : ℝ) ≤ (6 : ℝ) ^ (5 / 4 : ℝ) := by
      calc (6 : ℝ) = (6 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 6).symm
        _ ≤ (6 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hpow_ge1 : (1 : ℝ) ≤ (C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) :=
      Real.one_le_rpow (by nlinarith [hCB, hb20]) (by norm_num)
    have hsplit : (6 * C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) = (6 : ℝ) ^ (5 / 4 : ℝ) * (C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) := by
      rw [show 6 * C_B ^ 2 * (2 + b₀) = 6 * (C_B ^ 2 * (2 + b₀)) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    push_cast
    have hmul6 : 6 * (C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) ≤ (6 : ℝ) ^ (5 / 4 : ℝ) * (C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right h6_ge (by positivity)
    linarith
  have hst := hgood.2.2.2.2.2.2.2.2.1 (t_st : ℤ)
  have hmin_cast : min (((t_st : ℤ).natAbs : ℕ) : ℝ) ((((t_st : ℤ) - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℕ) : ℝ) ≤
      ((d_prev + 1 : ℕ) : ℝ) := by rw [← Nat.cast_min]; exact_mod_cast hdt_le
  refine ht_step_norm.trans ?_
  calc 2 * (F.sec k_s).stepBound (p.1.1 (t_st : ℤ))
      ≤ 2 * (C_B * (2 + ((d_prev + 1 : ℕ) : ℝ)) ^ C_B) :=
        mul_le_mul_of_nonneg_left (hst.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by linarith))) zero_le_two
    _ ≤ 2 * (C_B * ((6 * C_B ^ 2 * (2 + b₀)) ^ (5 / 4 : ℝ)) ^ C_B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hbase_le (by linarith)) (by linarith)) zero_le_two
    _ = 2 * C_B * (6 * C_B ^ 2 * (2 + b₀)) ^ P_step := by rw [← Real.rpow_mul (by positivity), ← mul_assoc]
    _ = A_step * (2 + b₀) ^ P_step := by rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]

-- On either side of the valley, absolute displacement is monotone
-- along the segment. This also covers the truncation of l - s at zero.
private lemma left_dist {k l : ℕ} (h : k ≤ l) :
    ((k : ℤ) - l).natAbs = l - k := by
  rw [← Int.natAbs_neg, neg_sub, ← Int.natCast_sub h, Int.natAbs_natCast]

private lemma right_dist {k l : ℕ} (h : l ≤ k) :
    ((k : ℤ) - l).natAbs = k - l := by
  rw [← Int.natCast_sub h, Int.natAbs_natCast]

lemma left_offset {l s i : ℕ} (hi : inSeg (l - s) l i) :
    (i : ℤ) - l = (-1 : ℤ) * (((i : ℤ) - l).natAbs : ℤ) ∧ ((i : ℤ) - l).natAbs ≤ s := by
  obtain ⟨h₁,h₂⟩ := hi.asc (Nat.sub_le ..)
  constructor
  · rw [Int.natCast_natAbs, abs_of_nonpos (sub_nonpos.mpr (Int.ofNat_le.mpr h₂)), neg_one_mul, neg_neg]
  · rw [left_dist h₂]; omega

lemma right_offset {l s i : ℕ} (hi : inSeg (l + s) l i) :
    (i : ℤ) - l = (1 : ℤ) * (((i : ℤ) - l).natAbs : ℤ) ∧ ((i : ℤ) - l).natAbs ≤ s := by
  obtain ⟨h₁,h₂⟩ := hi.desc (Nat.le_add_right ..)
  constructor
  · rw [Int.natCast_natAbs, abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr h₁)), one_mul]
  · rw [right_dist h₁]; omega

private lemma natAbs_sub_Icc_left {l s k t : ℕ} (hk : inSeg (l - s) l k)
    (ht : min (l - s) k ≤ t ∧ t ≤ max (l - s) k) :
    min s ((k : ℤ) - (l : ℤ)).natAbs ≤ ((t : ℤ) - (l : ℤ)).natAbs ∧
    ((t : ℤ) - (l : ℤ)).natAbs ≤ max s ((k : ℤ) - (l : ℤ)).natAbs := by
  obtain ⟨hk₁,hk₂⟩ := hk.asc (Nat.sub_le ..)
  obtain ⟨ht₁,ht₂⟩ := inSeg.asc ht hk₁
  exact inSeg.of_desc (by
    rw [left_dist hk₂, left_dist (ht₂.trans hk₂)]; exact Nat.sub_le_sub_left ht₂ _)
    (left_offset (inSeg_sub_of_mem_Icc hk ht)).2

private lemma natAbs_sub_Icc_right {l s k t : ℕ} (hk : inSeg (l + s) l k)
    (ht : min (l + s) k ≤ t ∧ t ≤ max (l + s) k) :
    min s ((k : ℤ) - (l : ℤ)).natAbs ≤ ((t : ℤ) - (l : ℤ)).natAbs ∧
    ((t : ℤ) - (l : ℤ)).natAbs ≤ max s ((k : ℤ) - (l : ℤ)).natAbs := by
  obtain ⟨hk₁,hk₂⟩ := hk.desc (Nat.le_add_right ..)
  obtain ⟨ht₁,ht₂⟩ := inSeg.desc ht hk₂
  exact inSeg.of_desc (by
    rw [right_dist hk₁, right_dist (hk₁.trans ht₁)]; exact Nat.sub_le_sub_right ht₁ _)
    (right_offset (inSeg_sub_of_mem_Icc hk ht)).2

private lemma natAbs_sub_between_left {l s r k : ℕ} (hr : inSeg (l - s) l r) (hk : inSeg r l k) :
    min s ((k : ℤ) - (l : ℤ)).natAbs ≤ ((r : ℤ) - (l : ℤ)).natAbs ∧
    ((r : ℤ) - (l : ℤ)).natAbs ≤ max s ((k : ℤ) - (l : ℤ)).natAbs :=
  natAbs_sub_Icc_left (inSeg_trans_right hr hk) (hr.between hk)

private lemma natAbs_sub_between_right {l s r k : ℕ} (hr : inSeg (l + s) l r) (hk : inSeg r l k) :
    min s ((k : ℤ) - (l : ℤ)).natAbs ≤ ((r : ℤ) - (l : ℤ)).natAbs ∧
    ((r : ℤ) - (l : ℤ)).natAbs ≤ max s ((k : ℤ) - (l : ℤ)).natAbs :=
  natAbs_sub_Icc_right (inSeg_trans_right hr hk) (hr.between hk)

private lemma natAbs_sub_Q_Icc_left {l s d k t : ℕ} (hsd : s < d) (hdl : d ≤ l)
    (hk : inSeg l (l - d) k) (hkn : k ≠ l - d)
    (ht : min (l - s) k ≤ t ∧ t ≤ max (l - s) k) :
    (inSeg l (l - d) t ∧ t ≠ l - d) ∧
    min s ((k : ℤ) - (l : ℤ)).natAbs ≤ ((t : ℤ) - (l : ℤ)).natAbs ∧
    ((t : ℤ) - (l : ℤ)).natAbs ≤ max s ((k : ℤ) - (l : ℤ)).natAbs := by
  obtain ⟨hk₁,hk₂⟩ := hk.desc (Nat.sub_le ..)
  have hs : l - d < l - s := by omega
  have ht₁ := (lt_min hs (lt_of_le_of_ne hk₁ (Ne.symm hkn))).trans_le ht.1
  have ht₂ := ht.2.trans (max_le (Nat.sub_le ..) hk₂)
  refine ⟨⟨inSeg.of_desc ht₁.le ht₂, ht₁.ne'⟩, ?_⟩
  rw [left_dist hk₂, left_dist ht₂]
  have hseg : inSeg (l - s) k t := ht
  rcases le_total (l - s) k with h | h
  · obtain ⟨h₁,h₂⟩ := hseg.asc h
    exact inSeg.of_desc (Nat.sub_le_sub_left h₂ _) (by omega)
  · obtain ⟨h₁,h₂⟩ := hseg.desc h
    exact inSeg.of_asc (by omega) (Nat.sub_le_sub_left h₁ _)

private lemma natAbs_sub_Q_Icc_right {l s d k t : ℕ} (hsd : s < d)
    (hk : inSeg l (l + d) k) (hkn : k ≠ l + d)
    (ht : min (l + s) k ≤ t ∧ t ≤ max (l + s) k) :
    (inSeg l (l + d) t ∧ t ≠ l + d) ∧
    min s ((k : ℤ) - (l : ℤ)).natAbs ≤ ((t : ℤ) - (l : ℤ)).natAbs ∧
    ((t : ℤ) - (l : ℤ)).natAbs ≤ max s ((k : ℤ) - (l : ℤ)).natAbs := by
  obtain ⟨hk₁,hk₂⟩ := hk.asc (Nat.le_add_right ..)
  have ht₁ := (le_min (Nat.le_add_right ..) hk₁).trans ht.1
  have ht₂ := ht.2.trans_lt (max_lt (Nat.add_lt_add_left hsd _) (lt_of_le_of_ne hk₂ hkn))
  refine ⟨⟨inSeg.of_asc ht₁ ht₂.le, ht₂.ne⟩, ?_⟩
  rw [right_dist hk₁, right_dist ht₁]
  have hseg : inSeg (l + s) k t := ht
  rcases le_total (l + s) k with h | h
  · obtain ⟨h₁,h₂⟩ := hseg.asc h
    exact inSeg.of_asc (by omega) (Nat.sub_le_sub_right h₂ _)
  · obtain ⟨h₁,h₂⟩ := hseg.desc h
    exact inSeg.of_desc (Nat.sub_le_sub_right h₁ _) (by omega)

lemma natAbs_sub_Q_left {l d t : ℕ} (ht : inSeg l (l - d) t) (htn : t ≠ l - d) :
    (t : ℤ) - (l : ℤ) = (-1 : ℤ) * (((t : ℤ) - (l : ℤ)).natAbs : ℤ) ∧
    ((t : ℤ) - (l : ℤ)).natAbs < d := by
  obtain ⟨h₁,h₂⟩ := ht.desc (Nat.sub_le ..)
  refine ⟨(left_offset (inSeg.of_asc h₁ h₂)).1, ?_⟩
  rw [left_dist h₂]; omega

lemma natAbs_sub_Q_right {l d t : ℕ} (ht : inSeg l (l + d) t) (htn : t ≠ l + d) :
    (t : ℤ) - (l : ℤ) = (1 : ℤ) * (((t : ℤ) - (l : ℤ)).natAbs : ℤ) ∧
    ((t : ℤ) - (l : ℤ)).natAbs < d := by
  obtain ⟨h₁,h₂⟩ := ht.asc (Nat.le_add_right ..)
  refine ⟨(right_offset (inSeg.of_desc h₁ h₂)).1, ?_⟩
  rw [right_dist h₁]; omega

/-- Helper 5a: column norm bounds for Case A (`k ∈ inSeg r0 l`, `P`-side). -/
lemma exceptional_cols_P_side {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {C_T η : ℝ}
    {q : LiftState Torus × ℝ} (hrinj : Function.Injective q.1.2.2)
    (h7a : HasSideShape7a SL q.1) (hCT_ge2 : 2 ≤ C_T)
    (hb20 : 20 ≤ (valleySmallerRise (SL.H q.1) q.1.2.2).toReal)
    (hηb_lt : η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal <
      (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 20)
    (hq2_pos : 0 < q.2) (hq2_lt_b : q.2 < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal)
    {l iP r0 k : ℕ} (hdP2 : 2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 (valleyPDir (SL.H q.1) q.1.2.2))
    (hiP_val : (valleyPDir (SL.H q.1) q.1.2.2 = -1 → iP = l - (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs) ∧
      (valleyPDir (SL.H q.1) q.1.2.2 = 1 → iP = l + (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs))
    (hr0_in' : inSeg iP l r0) (hk_P : inSeg r0 l k)
    (hr0_h' : |SL.H q.1 ((r0 : ℤ) - (l : ℤ)) - (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 4| ≤
      η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 20)
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hcol0 : matApp M (1, 0) =
      Real.exp (SL.H q.1 ((k : ℤ) - (l : ℤ)) - SL.H q.1 ((r0 : ℤ) - (l : ℤ))) • q.1.2.1 ((k : ℤ) - (l : ℤ)))
    (hcol1 : matApp M (0, 1) =
      Real.exp (SL.H q.1 ((r0 : ℤ) - (l : ℤ))) •
        heightFrameVec SL q.1 (valleyPDate (SL.H q.1) q.1.2.2) ((k : ℤ) - (l : ℤ)))
    (hek_n : norm2 (q.1.2.1 ((k : ℤ) - (l : ℤ))) = 1)
    (hW_tri : ∀ m_h : ℝ,
      (∀ t : ℕ, min iP k ≤ t → t ≤ max iP k → m_h ≤ SL.H q.1 ((t : ℤ) - (l : ℤ))) →
      norm2 (heightFrameVec SL q.1 (valleyPDate (SL.H q.1) q.1.2.2) ((k : ℤ) - (l : ℤ))) ≤
        Real.sqrt 2 * C_T * (2 + |m_h + q.2|) ^ C_T *
          Real.exp (SL.H q.1 ((k : ℤ) - (l : ℤ)) - 2 * m_h)) :
    let b₀ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
    norm2 (matApp M (1, 0)) ≤ Real.exp (b₀ - SL.H q.1 ((r0 : ℤ) - (l : ℤ))) ∧
    norm2 (matApp M (0, 1)) ≤
      (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T *
        Real.exp (SL.H q.1 ((r0 : ℤ) - (l : ℤ)) + (1 - η) * b₀) := by
  intro b₀
  set z_r0 : ℤ := (r0 : ℤ) - (l : ℤ)
  set z_k : ℤ := (k : ℤ) - (l : ℤ)
  set dirP := valleyPDir (SL.H q.1) q.1.2.2
  have hr0_bounds := abs_le.mp hr0_h'
  have hhr0_le : SL.H q.1 z_r0 ≤ b₀ / 2 := by linarith only [hr0_bounds.2, hb20, hηb_lt]
  have hdirP_or : dirP = -1 ∨ dirP = 1 := valleyPDir_eq_neg_one_or_one _ _
  have hpkP := sidePeakDate_spec hdirP_or hrinj (SL.H_zero q.1) hdP2
  obtain ⟨sP, _, hsPlt, hsPeq⟩ := hpkP.1
  have hsP_nat : (sidePeakDate (SL.H q.1) q.1.2.2 dirP).natAbs = sP := by
    rw [hsPeq]; rcases hdirP_or with hP | hP <;> rw [hP] <;> simp
  have hiP_s : (dirP = -1 → iP = l - sP) ∧ (dirP = 1 → iP = l + sP) :=
    ⟨fun hP => by rw [hiP_val.1 hP, show (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs = sP by simpa [hP] using hsP_nat],
     fun hP => by rw [hiP_val.2 hP, show (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs = sP by simpa [hP] using hsP_nat]⟩
  have h_in_P : ∀ t : ℕ, inSeg iP l t →
      (t : ℤ) - (l : ℤ) = dirP * (Int.natAbs ((t : ℤ) - (l : ℤ)) : ℤ) ∧
      Int.natAbs ((t : ℤ) - (l : ℤ)) ≤ sP ∧
      Int.natAbs ((t : ℤ) - (l : ℤ)) < firstLowerDist (SL.H q.1) q.1.2.2 dirP := fun t ht => by
    rcases hdirP_or with hP | hP
    · rw [hiP_s.1 hP] at ht; dsimp only [inSeg] at ht; exact ⟨by rw [hP]; omega, by omega, by omega⟩
    · rw [hiP_s.2 hP] at ht; dsimp only [inSeg] at ht; exact ⟨by rw [hP]; omega, by omega, by omega⟩
  have hk_in_Pl : inSeg iP l k := inSeg_trans_right hr0_in' hk_P
  have hk_Pinfo := h_in_P k hk_in_Pl
  have hr0_Pinfo := h_in_P r0 hr0_in'
  have hhk_le : SL.H q.1 z_k ≤ 2 * SL.H q.1 z_r0 + b₀ / 20 := by
    have hr0_bet : min (sidePeakDate (SL.H q.1) q.1.2.2 dirP).natAbs z_k.natAbs ≤ z_r0.natAbs ∧
        z_r0.natAbs ≤ max (sidePeakDate (SL.H q.1) q.1.2.2 dirP).natAbs z_k.natAbs := by
      rw [hsP_nat]
      rcases hdirP_or with hP | hP
      · exact natAbs_sub_between_left (hiP_s.1 hP ▸ hr0_in') hk_P
      · exact natAbs_sub_between_right (hiP_s.2 hP ▸ hr0_in') hk_P
    have h1 := h7a dirP hdirP_or z_k.natAbs hk_Pinfo.2.2 z_r0.natAbs hr0_bet.1 hr0_bet.2
    rw [← hk_Pinfo.1, ← hr0_Pinfo.1] at h1; exact h1
  have hc0 : norm2 (matApp M (1, 0)) ≤ Real.exp (b₀ - SL.H q.1 z_r0) := by
    rw [hcol0, norm2_smul_eq, hek_n, mul_one, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith only [hhk_le, hr0_bounds.2, hηb_lt, hb20])
  have hne_Pk : (Finset.Icc (min iP k) (max iP k)).Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩⟩
  obtain ⟨s_min, hs_mem, hs_le⟩ := Finset.exists_min_image _ (fun t : ℕ => SL.H q.1 ((t : ℤ) - (l : ℤ))) hne_Pk
  have hs_in_Pl : inSeg iP l s_min := inSeg_sub_of_mem_Icc hk_in_Pl (Finset.mem_Icc.mp hs_mem)
  have hs_Pinfo := h_in_P s_min hs_in_Pl
  have hs_bet : min (sidePeakDate (SL.H q.1) q.1.2.2 dirP).natAbs z_k.natAbs ≤ ((s_min : ℤ) - (l : ℤ)).natAbs ∧
      ((s_min : ℤ) - (l : ℤ)).natAbs ≤ max (sidePeakDate (SL.H q.1) q.1.2.2 dirP).natAbs z_k.natAbs := by
    rw [hsP_nat]; have hsm := Finset.mem_Icc.mp hs_mem
    rcases hdirP_or with hP | hP
    · exact natAbs_sub_Icc_left (hiP_s.1 hP ▸ hk_in_Pl) (hiP_s.1 hP ▸ hsm)
    · exact natAbs_sub_Icc_right (hiP_s.2 hP ▸ hk_in_Pl) (hiP_s.2 hP ▸ hsm)
  have h7a_k := h7a dirP hdirP_or z_k.natAbs hk_Pinfo.2.2 ((s_min : ℤ) - (l : ℤ)).natAbs hs_bet.1 hs_bet.2
  rw [← hk_Pinfo.1, ← hs_Pinfo.1] at h7a_k
  have hm_nn : 0 ≤ SL.H q.1 ((s_min : ℤ) - (l : ℤ)) := by rw [hs_Pinfo.1]; exact side_height_nonneg SL hdP2 hs_Pinfo.2.2
  have hm_le_r0 : SL.H q.1 ((s_min : ℤ) - (l : ℤ)) ≤ SL.H q.1 z_r0 :=
    hs_le r0 (Finset.mem_Icc.mpr (inSeg.between hr0_in' hk_P))
  have hW_bd := hW_tri (SL.H q.1 ((s_min : ℤ) - (l : ℤ))) (fun t hlo hhi => hs_le t (Finset.mem_Icc.mpr ⟨hlo, hhi⟩))
  have hc1 : norm2 (matApp M (0, 1)) ≤
      (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T * Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀) := by
    rw [hcol1, norm2_smul_eq, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left hW_bd (Real.exp_pos _).le).trans ?_
    have hrpow : (2 + |SL.H q.1 ((s_min : ℤ) - (l : ℤ)) + q.2|) ^ C_T ≤ 2 ^ C_T * (2 + b₀) ^ C_T := by
      rw [← Real.mul_rpow zero_le_two (by linarith only [hb20])]
      exact Real.rpow_le_rpow (by positivity)
        (by rw [abs_of_pos (by linarith only [hm_nn, hq2_pos])]; linarith only [hm_le_r0, hhr0_le, hq2_lt_b, hb20])
        (by linarith only [hCT_ge2])
    have hexp : Real.exp (SL.H q.1 z_r0) * Real.exp (SL.H q.1 z_k - 2 * SL.H q.1 ((s_min : ℤ) - (l : ℤ))) ≤
        Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [h7a_k, hηb_lt, hb20])
    calc Real.exp (SL.H q.1 z_r0) * (Real.sqrt 2 * C_T * (2 + |SL.H q.1 ((s_min : ℤ) - (l : ℤ)) + q.2|) ^ C_T *
            Real.exp (SL.H q.1 z_k - 2 * SL.H q.1 ((s_min : ℤ) - (l : ℤ))))
        = Real.sqrt 2 * C_T * (2 + |SL.H q.1 ((s_min : ℤ) - (l : ℤ)) + q.2|) ^ C_T *
            (Real.exp (SL.H q.1 z_r0) * Real.exp (SL.H q.1 z_k - 2 * SL.H q.1 ((s_min : ℤ) - (l : ℤ)))) := by ring
      _ ≤ Real.sqrt 2 * C_T * (2 ^ C_T * (2 + b₀) ^ C_T) * Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow (by positivity)) hexp (by positivity) (by positivity)
      _ = (Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T * Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀) := by ring
      _ ≤ (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T * Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)) (Real.exp_pos _).le
  exact ⟨hc0, hc1⟩

/-- Helper 5b: column norm bounds for Case B (`k ∈ inSeg l r1 \ {r1}`, `Q`-side). -/
lemma exceptional_cols_Q_side {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {C_T η : ℝ}
    {q : LiftState Torus × ℝ} (hrinj : Function.Injective q.1.2.2)
    (hcons_q : IsConsistentSectionOrbit F k_s q.1.1 (SL.H q.1) q.1.2.1)
    (h7a : HasSideShape7a SL q.1)
    (hσ : |valleyTransverseDet SL q.1| ≤ Real.exp (-η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal))
    (hCT_ge2 : 2 ≤ C_T) (hb20 : 20 ≤ (valleySmallerRise (SL.H q.1) q.1.2.2).toReal)
    (hηb_lt : η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal <
      (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 20)
    (hq2_pos : 0 < q.2) (hq2_lt_b : q.2 < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal)
    {l iQ r0 k r1 : ℕ} (hdQ2 : 2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 (valleyQDir (SL.H q.1) q.1.2.2))
    (hdQl : valleyQDir (SL.H q.1) q.1.2.2 = -1 → firstLowerDist (SL.H q.1) q.1.2.2 (-1) ≤ l)
    (hiQ_val : (valleyQDir (SL.H q.1) q.1.2.2 = -1 →
        iQ = l - (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs ∧ r1 = l - firstLowerDist (SL.H q.1) q.1.2.2 (-1)) ∧
      (valleyQDir (SL.H q.1) q.1.2.2 = 1 →
        iQ = l + (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs ∧ r1 = l + firstLowerDist (SL.H q.1) q.1.2.2 1))
    (hk_Q : inSeg l r1 k) (hkr1 : k ≠ r1)
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hcol0 : matApp M (1, 0) =
      Real.exp (SL.H q.1 ((k : ℤ) - (l : ℤ)) - SL.H q.1 ((r0 : ℤ) - (l : ℤ))) • q.1.2.1 ((k : ℤ) - (l : ℤ)))
    (hcol1 : matApp M (0, 1) =
      Real.exp (SL.H q.1 ((r0 : ℤ) - (l : ℤ))) •
        heightFrameVec SL q.1 (valleyPDate (SL.H q.1) q.1.2.2) ((k : ℤ) - (l : ℤ)))
    (hek_n : norm2 (q.1.2.1 ((k : ℤ) - (l : ℤ))) = 1)
    (hWQ_tri : ∀ m_h : ℝ,
      (∀ t : ℕ, min iQ k ≤ t → t ≤ max iQ k → m_h ≤ SL.H q.1 ((t : ℤ) - (l : ℤ))) →
      norm2 (heightFrameVec SL q.1 (valleyQDate (SL.H q.1) q.1.2.2) ((k : ℤ) - (l : ℤ))) ≤
        Real.sqrt 2 * C_T * (2 + |m_h + q.2|) ^ C_T *
          Real.exp (SL.H q.1 ((k : ℤ) - (l : ℤ)) - 2 * m_h)) :
    let b₀ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
    norm2 (matApp M (1, 0)) ≤ Real.exp (b₀ - SL.H q.1 ((r0 : ℤ) - (l : ℤ))) ∧
    norm2 (matApp M (0, 1)) ≤
      (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T *
        Real.exp (SL.H q.1 ((r0 : ℤ) - (l : ℤ)) + (1 - η) * b₀) := by
  intro b₀
  set z_r0 : ℤ := (r0 : ℤ) - (l : ℤ)
  set z_k : ℤ := (k : ℤ) - (l : ℤ)
  set dirQ := valleyQDir (SL.H q.1) q.1.2.2
  set dQ := firstLowerDist (SL.H q.1) q.1.2.2 dirQ
  have hdirQ : dirQ = -1 ∨ dirQ = 1 := valleyQDir_eq_neg_one_or_one _ _
  have h_in_Q : ∀ t : ℕ, inSeg l r1 t → t ≠ r1 →
      (t : ℤ) - (l : ℤ) = dirQ * (Int.natAbs ((t : ℤ) - (l : ℤ)) : ℤ) ∧
      Int.natAbs ((t : ℤ) - (l : ℤ)) < dQ := fun t ht htr1 => by
    rcases hdirQ with hQ | hQ
    · have hr1' := (hiQ_val.1 hQ).2
      have h := natAbs_sub_Q_left (hr1' ▸ ht) (hr1' ▸ htr1)
      simpa only [dQ, hQ] using h
    · have hr1' := (hiQ_val.2 hQ).2
      have h := natAbs_sub_Q_right (hr1' ▸ ht) (hr1' ▸ htr1)
      simpa only [dQ, hQ] using h
  have hk_Qinfo := h_in_Q k hk_Q hkr1
  have hzk_eq : z_k = dirQ * (z_k.natAbs : ℤ) := hk_Qinfo.1
  have hhk_le_b : SL.H q.1 z_k ≤ b₀ := by rw [hzk_eq]; exact qSide_height_le_b0 SL hrinj hdQ2 hk_Qinfo.2
  have hc0 : norm2 (matApp M (1, 0)) ≤ Real.exp (b₀ - SL.H q.1 z_r0) := by
    rw [hcol0, norm2_smul_eq, hek_n, mul_one, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith only [hhk_le_b])
  have hne_Qk : (Finset.Icc (min iQ k) (max iQ k)).Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩⟩
  obtain ⟨s_min, hs_mem, hs_le⟩ := Finset.exists_min_image _ (fun t : ℕ => SL.H q.1 ((t : ℤ) - (l : ℤ))) hne_Qk
  have hpkQ := sidePeakDate_spec hdirQ hrinj (SL.H_zero q.1) hdQ2
  obtain ⟨sQ, _, hsQlt, hsQeq⟩ := hpkQ.1
  have hsQ_nat : (sidePeakDate (SL.H q.1) q.1.2.2 dirQ).natAbs = sQ := by
    rw [hsQeq]; rcases hdirQ with hQ | hQ <;> rw [hQ] <;> simp
  have hs_Qcomb : (inSeg l r1 s_min ∧ s_min ≠ r1) ∧
      min (sidePeakDate (SL.H q.1) q.1.2.2 dirQ).natAbs z_k.natAbs ≤ ((s_min : ℤ) - (l : ℤ)).natAbs ∧
      ((s_min : ℤ) - (l : ℤ)).natAbs ≤ max (sidePeakDate (SL.H q.1) q.1.2.2 dirQ).natAbs z_k.natAbs := by
    rw [hsQ_nat]; have hsm := Finset.mem_Icc.mp hs_mem
    rcases hdirQ with hQ | hQ
    · obtain ⟨hiQ', hr1'⟩ := hiQ_val.1 hQ
      rw [show (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs = sQ by simpa [hQ] using hsQ_nat] at hiQ'
      have h := natAbs_sub_Q_Icc_left (show sQ < firstLowerDist (SL.H q.1) q.1.2.2 (-1) by simpa [hQ] using hsQlt)
        (hdQl hQ) (hr1' ▸ hk_Q) (hr1' ▸ hkr1) (hiQ' ▸ hsm)
      exact ⟨⟨hr1'.symm ▸ h.1.1, hr1'.symm ▸ h.1.2⟩, h.2⟩
    · obtain ⟨hiQ', hr1'⟩ := hiQ_val.2 hQ
      rw [show (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs = sQ by simpa [hQ] using hsQ_nat] at hiQ'
      have h := natAbs_sub_Q_Icc_right (show sQ < firstLowerDist (SL.H q.1) q.1.2.2 1 by simpa [hQ] using hsQlt)
        (hr1' ▸ hk_Q) (hr1' ▸ hkr1) (hiQ' ▸ hsm)
      exact ⟨⟨hr1'.symm ▸ h.1.1, hr1'.symm ▸ h.1.2⟩, h.2⟩
  have hs_Qinfo := h_in_Q s_min hs_Qcomb.1.1 hs_Qcomb.1.2
  have h7a_k := h7a dirQ hdirQ z_k.natAbs hk_Qinfo.2 ((s_min : ℤ) - (l : ℤ)).natAbs hs_Qcomb.2.1 hs_Qcomb.2.2
  rw [← hk_Qinfo.1, ← hs_Qinfo.1] at h7a_k
  have hm_nn : 0 ≤ SL.H q.1 ((s_min : ℤ) - (l : ℤ)) := by rw [hs_Qinfo.1]; exact side_height_nonneg SL hdQ2 hs_Qinfo.2
  have hm_le_b : SL.H q.1 ((s_min : ℤ) - (l : ℤ)) ≤ b₀ := by rw [hs_Qinfo.1]; exact qSide_height_le_b0 SL hrinj hdQ2 hs_Qinfo.2
  have hWQ_bd := hWQ_tri (SL.H q.1 ((s_min : ℤ) - (l : ℤ))) (fun t hlo hhi => hs_le t (Finset.mem_Icc.mpr ⟨hlo, hhi⟩))
  have hWP_norm : norm2 (heightFrameVec SL q.1 (valleyPDate (SL.H q.1) q.1.2.2) z_k) ≤
      (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T * Real.exp ((1 - η) * b₀) := by
    rw [(heightFrameVec_det_and_diff SL hcons_q).2 z_k]
    refine (norm2_add_le _ _).trans ?_
    rw [norm2_smul_eq, hek_n, mul_one, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hterm1 : norm2 (heightFrameVec SL q.1 (valleyQDate (SL.H q.1) q.1.2.2) z_k) ≤
        Real.sqrt 2 * C_T * 2 ^ C_T * (2 + b₀) ^ C_T * Real.exp ((1 - η) * b₀) := by
      refine hWQ_bd.trans ?_
      have hrpow : (2 + |SL.H q.1 ((s_min : ℤ) - (l : ℤ)) + q.2|) ^ C_T ≤ 2 ^ C_T * (2 + b₀) ^ C_T := by
        rw [← Real.mul_rpow zero_le_two (by linarith only [hb20])]
        exact Real.rpow_le_rpow (by positivity)
          (by rw [abs_of_pos (by linarith only [hm_nn, hq2_pos])]; linarith only [hm_le_b, hq2_lt_b, hb20])
          (by linarith only [hCT_ge2])
      have hexp : Real.exp (SL.H q.1 z_k - 2 * SL.H q.1 ((s_min : ℤ) - (l : ℤ))) ≤ Real.exp ((1 - η) * b₀) :=
        Real.exp_le_exp.mpr (by linarith only [h7a_k, hηb_lt, hb20])
      calc Real.sqrt 2 * C_T * (2 + |SL.H q.1 ((s_min : ℤ) - (l : ℤ)) + q.2|) ^ C_T *
              Real.exp (SL.H q.1 z_k - 2 * SL.H q.1 ((s_min : ℤ) - (l : ℤ)))
          ≤ Real.sqrt 2 * C_T * (2 ^ C_T * (2 + b₀) ^ C_T) * Real.exp ((1 - η) * b₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow (by positivity)) hexp (Real.exp_pos _).le (by positivity)
        _ = Real.sqrt 2 * C_T * 2 ^ C_T * (2 + b₀) ^ C_T * Real.exp ((1 - η) * b₀) := by ring
    have hterm2 : |valleyTransverseDet SL q.1| * Real.exp (SL.H q.1 z_k) ≤
        (2 + b₀) ^ C_T * Real.exp ((1 - η) * b₀) := by
      have h1 : |valleyTransverseDet SL q.1| * Real.exp (SL.H q.1 z_k) ≤ Real.exp ((1 - η) * b₀) := by
        calc |valleyTransverseDet SL q.1| * Real.exp (SL.H q.1 z_k)
            ≤ Real.exp (-η * b₀) * Real.exp b₀ := mul_le_mul hσ (Real.exp_le_exp.mpr hhk_le_b) (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp ((1 - η) * b₀) := by rw [← Real.exp_add]; congr 1; ring
      exact (h1.trans_eq (one_mul _).symm).trans (mul_le_mul_of_nonneg_right
        (Real.one_le_rpow (by linarith only [hb20]) (by linarith only [hCT_ge2])) (Real.exp_pos _).le)
    linarith only [hterm1, hterm2]
  have hc1 : norm2 (matApp M (0, 1)) ≤
      (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T * Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀) := by
    rw [hcol1, norm2_smul_eq, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (SL.H q.1 z_r0) * norm2 (heightFrameVec SL q.1 (valleyPDate (SL.H q.1) q.1.2.2) z_k)
        ≤ Real.exp (SL.H q.1 z_r0) * ((1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T * Real.exp ((1 - η) * b₀)) :=
          mul_le_mul_of_nonneg_left hWP_norm (Real.exp_pos _).le
      _ = (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T * (Real.exp (SL.H q.1 z_r0) * Real.exp ((1 - η) * b₀)) := by ring
      _ = (1 + Real.sqrt 2 * C_T * 2 ^ C_T) * (2 + b₀) ^ C_T * Real.exp (SL.H q.1 z_r0 + (1 - η) * b₀) := by rw [← Real.exp_add]
  exact ⟨hc0, hc1⟩

end

end SmallParameterStandardMap.TwoPeak.R18
