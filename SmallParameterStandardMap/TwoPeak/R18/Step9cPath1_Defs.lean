module

public import SmallParameterStandardMap.TwoPeak.R18.Step9a3a1_R15TagsAndFrame

@[expose] public section

/-!
# R18 Step 9c. Path estimates at a trimmed offset

`PathOffset` carries the lower-pair estimates for a single offset in the coordinates used
by `ArmBlockCtx`. Its lemmas also give the bounds in the original valley coordinates.
`PathFacts` combines two such estimates at `x` and `X = 0.99 x` with the same constants.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal Topology

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}

/-- Single-offset data on the lower pair. The exterior endpoint is included in the shape bound. -/
structure PathOffset (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (q : LiftState Torus × ℝ)
    (lam C_B C_T d_shape W_const L_cut : ℝ) : Prop where
  hCB6 : 6 ≤ C_B
  hCT2 : 2 ≤ C_T
  hL2 : 2 ≤ L_cut
  hW1 : 1 ≤ W_const
  hlam1 : 1 ≤ lam
  hlam2 : lam < 2
  hd_nn : 0 ≤ d_shape
  hbase : ∃ GoodDisk : Set Torus,
    (∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const L_cut) ∧
    lowerPairMap SL q ∈ BaseGoodPairSet SD SL ∅ GoodDisk C_B
  hlag :
    let p := lowerPairMap SL q
    pairLag (SL.H p.1) p.2 =
      firstDropSide (SL.H q.1) (-1) q.2 + firstDropSide (SL.H q.1) 1 q.2
  htri :
    let p := lowerPairMap SL q
    let j := pairLag (SL.H p.1) p.2
    ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
      (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ SL.H p.1 (i : ℤ) - p.2) →
      eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 (a : ℤ) (b' : ℤ)) ≤
        C_T * (2 + |m|) ^ C_T *
          Real.exp ((SL.H p.1 (a : ℤ) - p.2) + (SL.H p.1 (b' : ℤ) - p.2) - 2 * m)
  hpk : ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
    let p := lowerPairMap SL q
    let j := pairLag (SL.H p.1) p.2
    let l := firstDropSide (SL.H q.1) (-1) q.2
    let J := sidePeakDate (SL.H q.1) q.1.2.2 dir
    let p_pk := (J + (l : ℤ)).toNat
    (p_pk : ℤ) = J + (l : ℤ) ∧ 1 ≤ p_pk ∧ p_pk < j ∧
    (if dir = -1 then p_pk < l else l < p_pk) ∧
    ∀ i : ℕ, inSeg p_pk (if dir = -1 then 0 else j) i →
      ∀ s : ℕ, inSeg p_pk i s →
        SL.H p.1 (i : ℤ) - p.2 ≤ lam * (SL.H p.1 (s : ℤ) - p.2) + d_shape
  hshape : ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
    let J := sidePeakDate (SL.H q.1) q.1.2.2 dir
    let o := lowerEndDate SL (decide (dir = -1)) q
    ∀ t : ℤ, min (min 0 J) o ≤ t → t ≤ max (max 0 J) o →
      SL.H q.1 t ≤ SL.H q.1 J ∧
      ∀ s : ℤ, min J t ≤ s → s ≤ max J t →
        q.2 + SL.H q.1 t ≤ lam * (q.2 + SL.H q.1 s) + d_shape

/-- Arm in the original valley coordinates, including velocity for all transverse unit axes. -/
structure PathArm (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    (q : LiftState Torus × ℝ) (J : ℤ) (goNeg : Bool) (lam W_const c_vel B : ℝ) : Prop where
  hheight : |SL.H q.1 (lowerEndDate SL goNeg q) + q.2| ≤ B
  hmin :
    let o := lowerEndDate SL goNeg q
    ∀ s : ℤ, min J o ≤ s → s ≤ max J o → SL.H q.1 o ≤ SL.H q.1 s
  hshape :
    let o := lowerEndDate SL goNeg q
    ∀ t : ℤ, min (min 0 J) o ≤ t → t ≤ max (max 0 J) o →
      SL.H q.1 t ≤ SL.H q.1 J + B ∧
      ∀ s : ℤ, min J t ≤ s → s ≤ max J t →
        q.2 + SL.H q.1 t ≤ lam * (q.2 + SL.H q.1 s) + B
  hdisk : HasScaleTransferDisks F k_s q.1.1 (lowerEndDate SL goNeg q) W_const B
  hvel : ∀ v : ℝ × ℝ, norm2 v ≤ 1 → 1 / 2 ≤ det2 (q.1.2.1 J) v →
    let o := lowerEndDate SL goNeg q
    ∀ t : ℤ, min J o ≤ t → t ≤ max J o →
      norm2 (matApp (transferMat (F.sec k_s).returnDeriv q.1.1 J t)
        ((Real.exp (-SL.H q.1 J - q.2) / det2 (q.1.2.1 J) v) • v)) ≤
        B * Real.exp (-c_vel * (q.2 + SL.H q.1 t))

/-- The inner segment estimate from the reference offset, valid up to the valley itself. -/
def PathInner (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    (q : LiftState Torus × ℝ) (J : ℤ) (B : ℝ) : Prop :=
  ∀ t : ℤ, min 0 J ≤ t → t ≤ max 0 J →
    0 ≤ SL.H q.1 t ∧ ∀ s : ℤ, min J t ≤ s → s ≤ max J t →
      SL.H q.1 t ≤ 2 * SL.H q.1 s + q.2 / 12 + B

/-- Deterministic properties of an entry in the common high-probability event. -/
structure PathFacts (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (q : LiftState Torus × ℝ)
    (pOnLeft : Bool) (lam C_B C_T d_shape W_const L_cut c_vel B : ℝ)
    (outwardThreshold outwardBound : ℕ → ℝ) : Prop where
  hCB : C_B ≤ B
  hd : d_shape ≤ B
  hL : L_cut ≤ B
  hvel_pos : 0 < c_vel
  htrim : q ∈ TrimmedOffsetDom SL
  hleft : decide (valleyPDir (SL.H q.1) q.1.2.2 = -1) = pOnLeft
  hcons : IsConsistentSectionOrbit F k_s q.1.1 (SL.H q.1) q.1.2.1
  hHQeq : SL.H q.1 (valleyQDate (SL.H q.1) q.1.2.2) =
    (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
  hHQP : SL.H q.1 (valleyQDate (SL.H q.1) q.1.2.2) ≤
    SL.H q.1 (valleyPDate (SL.H q.1) q.1.2.2)
  hx : PathOffset SD SL q lam C_B C_T d_shape W_const L_cut
  hX : PathOffset SD SL (q.1, (99 / 100 : ℝ) * q.2) lam C_B C_T d_shape W_const L_cut
  horder :
    let tP := valleyPDate (SL.H q.1) q.1.2.2
    let tQ := valleyQDate (SL.H q.1) q.1.2.2
    let oP := lowerEndDate SL pOnLeft q
    let oQ := lowerEndDate SL (!pOnLeft) q
    let aP := lowerEndDate SL pOnLeft (q.1, (99 / 100 : ℝ) * q.2)
    let aQ := lowerEndDate SL (!pOnLeft) (q.1, (99 / 100 : ℝ) * q.2)
    if pOnLeft then oP < aP ∧ aP < tP ∧ tP < 0 ∧ 0 < tQ ∧ tQ < aQ ∧ aQ < oQ
    else oQ < aQ ∧ aQ < tQ ∧ tQ < 0 ∧ 0 < tP ∧ tP < aP ∧ aP < oP
  hP : PathArm SL q (valleyPDate (SL.H q.1) q.1.2.2) pOnLeft lam W_const c_vel B
  hQ : PathArm SL q (valleyQDate (SL.H q.1) q.1.2.2) (!pOnLeft) lam W_const c_vel B
  hPX : PathArm SL (q.1, (99 / 100 : ℝ) * q.2)
    (valleyPDate (SL.H q.1) q.1.2.2) pOnLeft lam W_const c_vel B
  hQX : PathArm SL (q.1, (99 / 100 : ℝ) * q.2)
    (valleyQDate (SL.H q.1) q.1.2.2) (!pOnLeft) lam W_const c_vel B
  hinnerP : PathInner SL q (valleyPDate (SL.H q.1) q.1.2.2) B
  hinnerQ : PathInner SL q (valleyQDate (SL.H q.1) q.1.2.2) B
  hout : ∀ (K : ℕ), outwardThreshold K ≤ dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal →
    ∀ (goNeg : Bool) (o : ℤ), (o - lowerEndDate SL goNeg q).natAbs ≤ K →
      ∀ {C_out : ℝ}, outwardBound K ≤ C_out →
        IsOutwardRecordAt F k_s q.1.1 (q.1.2.1 o) o goNeg
          (lowerBinEdge (valleySmallerRise (SL.H q.1) q.1.2.2).toReal - q.2) C_out

variable {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s} {q : LiftState Torus × ℝ}
    {lam C_B C_T d_shape W_const L_cut : ℝ}

namespace PathOffset

variable (p : PathOffset SD SL q lam C_B C_T d_shape W_const L_cut)

include p

lemma hcons : IsConsistentSectionOrbit F k_s q.1.1 (SL.H q.1) q.1.2.1 := by
  obtain ⟨_, _, h⟩ := p.hbase
  exact isConsistentSectionOrbit_of_lowerPair SL h

/-- Relative heights are strictly positive in the open pair. -/
lemma hpos (t : ℤ) (hl : lowerEndDate SL true q < t) (hr : t < lowerEndDate SL false q) :
    0 < q.2 + SL.H q.1 t := by
  let l := firstDropSide (SL.H q.1) (-1) q.2
  let r := firstDropSide (SL.H q.1) 1 q.2
  change -(l : ℤ) < t at hl
  change t < (r : ℤ) at hr
  let i := (t + (l : ℤ)).toNat
  obtain ⟨_, _, h⟩ := p.hbase
  have hlag : pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 = l + r := p.hlag
  have h1 := (isFinitePair_pairLag h.1).2.2.2 i (by dsimp [i]; omega) (by dsimp [i]; omega)
  have h2 := lowerPairMap_H_sub SL q (i : ℤ)
  rw [show (i : ℤ) - (l : ℤ) = t by dsimp [i]; omega] at h2
  linarith

lemma hheight (goNeg : Bool) :
    -q.2 - SL.H q.1 (lowerEndDate SL goNeg q) ∈ Icc 0 C_B := by
  obtain ⟨_, _, h⟩ := p.hbase
  let y := lowerPairMap SL q
  let j := pairLag (SL.H y.1) y.2
  have hlag : j = firstDropSide (SL.H q.1) (-1) q.2 + firstDropSide (SL.H q.1) 1 q.2 := p.hlag
  have hfp := isFinitePair_pairLag h.1
  cases goNeg
  · have hh := lowerPairMap_H_sub SL q (j : ℤ)
    rw [show (j : ℤ) - (firstDropSide (SL.H q.1) (-1) q.2 : ℤ) =
        (firstDropSide (SL.H q.1) 1 q.2 : ℤ) by omega] at hh
    have ht : y.2 - SL.H y.1 (j : ℤ) ≤ C_B := (abs_le.mp h.2.2.2.2.2.2.2.1).2
    change SL.H y.1 (j : ℤ) - y.2 = SL.H q.1 (lowerEndDate SL false q) + q.2 at hh
    have hj : SL.H y.1 (j : ℤ) < y.2 := hfp.2.2.1
    exact ⟨by linarith, by linarith⟩
  · have hh := lowerPairMap_H_sub SL q 0
    rw [SL.H_zero, zero_sub, zero_sub] at hh
    change -y.2 = SL.H q.1 (lowerEndDate SL true q) + q.2 at hh
    have ht : y.2 ≤ C_B := (abs_le.mp h.2.2.2.2.2.2.1).2
    have ht0 : 0 < y.2 := hfp.2.1
    exact ⟨by linarith, by linarith⟩

lemma hdisk (goNeg : Bool) :
    HasScaleTransferDisks F k_s q.1.1 (lowerEndDate SL goNeg q) W_const L_cut := by
  obtain ⟨G, hG, h⟩ := p.hbase
  apply hasScaleTransferDisks_of_mem_goodDisk SD p.hcons hG
  have hlag := p.hlag
  cases goNeg
  · have hmem := h.2.2.2.2.2.1
    rw [hlag] at hmem
    simp only [lowerPairMap, reroot, liftShiftZ, Nat.cast_add] at hmem
    rwa [add_right_comm, add_neg_cancel, zero_add] at hmem
  · simpa only [lowerPairMap, reroot, liftShiftZ, lowerEndDate, zero_add, ↓reduceIte] using h.2.2.2.2.1

/-- Step bound relative to the nearer end, in either temporal orientation. -/
lemma hstep (goNeg : Bool) (t : ℤ) :
    (F.sec k_s).stepBound (q.1.1 t) ≤ C_B *
      (2 + (min (t - lowerEndDate SL goNeg q).natAbs
        (t - lowerEndDate SL (!goNeg) q).natAbs : ℝ)) ^ C_B := by
  obtain ⟨_, _, h⟩ := p.hbase
  let l := firstDropSide (SL.H q.1) (-1) q.2
  let r := firstDropSide (SL.H q.1) 1 q.2
  have ht := h.2.2.2.2.2.2.2.2.1 (t + (l : ℤ))
  rw [p.hlag, Nat.cast_add,
    show (lowerPairMap SL q).1.1 (t + (l : ℤ)) = q.1.1 t from
      congrArg q.1.1 (show t + (l : ℤ) + -(l : ℤ) = t by omega),
    show t + (l : ℤ) - ((l : ℤ) + (r : ℤ)) = t - (r : ℤ) by omega] at ht
  cases goNeg
  · rw [min_comm]
    simpa only [lowerEndDate, Bool.not_false, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] using ht
  · simpa only [lowerEndDate, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] using ht

lemma hstep_single (goNeg : Bool) (t : ℤ) :
    (F.sec k_s).stepBound (q.1.1 t) ≤ C_B *
      (2 + ((t - lowerEndDate SL goNeg q).natAbs : ℝ)) ^ C_B := by
  have hnn : 0 ≤ C_B := by linarith [p.hCB6]
  exact (p.hstep goNeg t).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (add_le_add_right (min_le_left _ _) _) hnn) hnn)

/-- Two-ended depth bound on the full closed interval in valley coordinates. -/
lemma hend (goNeg : Bool) (t : ℤ)
    (hl : min (lowerEndDate SL goNeg q) (lowerEndDate SL (!goNeg) q) ≤ t)
    (hr : t ≤ max (lowerEndDate SL goNeg q) (lowerEndDate SL (!goNeg) q)) :
    ((min (t - lowerEndDate SL goNeg q).natAbs
      (t - lowerEndDate SL (!goNeg) q).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
        q.2 + SL.H q.1 t := by
  obtain ⟨_, _, h⟩ := p.hbase
  let l := firstDropSide (SL.H q.1) (-1) q.2
  let r := firstDropSide (SL.H q.1) 1 q.2
  let i := (t + (l : ℤ)).toNat
  have hlag : pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 = l + r := p.hlag
  have hdates : -(l : ℤ) ≤ t ∧ t ≤ (r : ℤ) := by
    cases goNeg <;> simp [lowerEndDate, l, r] at hl hr ⊢ <;> omega
  have hi : (i : ℤ) - (l : ℤ) = t := by dsimp [i]; omega
  have ht := h.2.2.2.2.2.2.2.2.2 i (by omega)
  rw [hlag, lowerPairMap_H_sub, hi, add_comm (SL.H q.1 t)] at ht
  have heq : min (t - lowerEndDate SL goNeg q).natAbs
      (t - lowerEndDate SL (!goNeg) q).natAbs = min i (l + r - i) := by
    cases goNeg <;> simp [lowerEndDate, l, r] at hi hdates ⊢ <;> omega
  rw [← Nat.cast_min, heq, Nat.cast_min, Nat.cast_sub (by omega : i ≤ l + r)]
  exact ht

/-- Triangle estimate with both dates in the original valley coordinates. -/
lemma triangle {a b' : ℤ} {m : ℝ}
    (ha : lowerEndDate SL true q ≤ a) (ha' : a ≤ lowerEndDate SL false q)
    (hb : lowerEndDate SL true q ≤ b') (hb' : b' ≤ lowerEndDate SL false q)
    (hm : ∀ i : ℤ, min a b' ≤ i → i ≤ max a b' → m ≤ q.2 + SL.H q.1 i) :
    eucOpNorm (transferMat (F.sec k_s).returnDeriv q.1.1 a b') ≤
      C_T * (2 + |m|) ^ C_T *
        Real.exp ((q.2 + SL.H q.1 a) + (q.2 + SL.H q.1 b') - 2 * m) := by
  let l := firstDropSide (SL.H q.1) (-1) q.2
  let r := firstDropSide (SL.H q.1) 1 q.2
  let ia := (a + (l : ℤ)).toNat
  let ib := (b' + (l : ℤ)).toNat
  change -(l : ℤ) ≤ a at ha
  change -(l : ℤ) ≤ b' at hb
  change a ≤ (r : ℤ) at ha'
  change b' ≤ (r : ℤ) at hb'
  have hia : (ia : ℤ) - (l : ℤ) = a := by dsimp [ia]; omega
  have hib : (ib : ℤ) - (l : ℤ) = b' := by dsimp [ib]; omega
  have hlag : pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 = l + r := p.hlag
  have ht := p.htri (a := ia) (b' := ib) (m := m) (by omega) (by omega) (fun i hi hj => by
    rw [lowerPairMap_H_sub, add_comm]
    exact hm _ (by omega) (by omega))
  have hs := transferMat_shift (F.sec k_s).returnDeriv q.1.1 (-(l : ℤ)) (ia : ℤ) (ib : ℤ)
  have horb : (fun s => q.1.1 (-(l : ℤ) + s)) = (lowerPairMap SL q).1.1 :=
    funext fun s => congrArg q.1.1 (add_comm _ s)
  rw [horb, show -(l : ℤ) + ia = a by omega, show -(l : ℤ) + ib = b' by omega] at hs
  rwa [hs, lowerPairMap_H_sub, lowerPairMap_H_sub, hia, hib,
    add_comm (SL.H q.1 a), add_comm (SL.H q.1 b')] at ht

end PathOffset

end

end SmallParameterStandardMap.TwoPeak.R18
