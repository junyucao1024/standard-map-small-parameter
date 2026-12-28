module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2c2a2_SelectionCrossings
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

/-!
# `R18` Step 6e2c2b1: Height-Shift Helpers & Positive-Shift Coordinate Bound (`R04` L114–116)

Helper lemmas for `Step6e2c2b2_HeightInvariance`:
1. `codeHeightShift` and date-invariant preimages;
2. `firstBelowNeg` / `firstBelowPos` and their measurability;
3. `stage_H_tendsto_limH`: stage height convergence along coupled endpoints;
4. `peakLevelShift_pos_coords_eq` and `highPairMeas_peakLevelShift_pos_bad_le`: deterministic
   left/right first-below re-rooting formulas for `peakLevelShift SL r` (`r > 0`) outside an
   error set of `highPairMeas`-mass `≤ r * (pairMeas SL univ).toReal / J`;
5. `integral_normSel_shift_diff_le`: bounded-observable integral stability under `peakLevelShift`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. `CrossingCode` Height Shift & First-Below Indices -/

/-- Height shift action on `CrossingCode`. -/
noncomputable def codeHeightShift (a : ℝ) (c : CrossingCode) : CrossingCode :=
  (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, Real.exp (-a) • c.2.2.2.2.2.1, Real.exp a • c.2.2.2.2.2.2)

lemma codeHeightShift_encode {γ : ℝ} (a : ℝ) (X : LabeledCrossing γ) :
    (X.heightShift a).encode = codeHeightShift a X.encode := rfl

lemma codeHeightShift_inv (a : ℝ) (c : CrossingCode) :
    codeHeightShift (-a) (codeHeightShift a c) = c := by
  rcases c with ⟨b, sc, mu, i, pt, E, Y⟩
  simp only [codeHeightShift, neg_neg, smul_smul, ← Real.exp_add, add_neg_cancel, neg_add_cancel,
    Real.exp_zero, one_smul]

lemma measurable_codeHeightShift (a : ℝ) : Measurable (codeHeightShift a) := by
  have hm_smul : ∀ c : ℝ, Measurable fun v : ℝ × ℝ => c • v := fun c =>
    (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)
  exact measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
          ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
            (((hm_smul _).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).prodMk
              ((hm_smul _).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
                (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))))))

lemma heightShift_shiftDate_encode {γ : ℝ} (a : ℝ) (k : ℤ) (X : LabeledCrossing γ) :
    ((X.shiftDate k).heightShift a).encode = ((X.heightShift a).shiftDate k).encode := by
  rw [codeHeightShift_encode, shiftDate_encode k X, shiftDate_encode k (X.heightShift a)]
  dsimp only [codeHeightShift, LabeledCrossing.heightShift]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))))
  · exact (sl2MatApp_smul _ _ _).symm
  · exact (sl2MatApp_smul _ _ _).symm

lemma isDateInvariantPairSet_preimage_codeHeightShift {γ : ℝ} (a : ℝ)
    {S : Set (CrossingCode × CrossingCode)} (hS : IsDateInvariantPairSet γ S) :
    IsDateInvariantPairSet γ ((Prod.map (codeHeightShift a) (codeHeightShift a)) ⁻¹' S) := by
  intro X₁ X₂ n₁ n₂
  simp only [mem_preimage, Prod.map_apply, ← codeHeightShift_encode, heightShift_shiftDate_encode]
  exact hS (X₁.heightShift a) (X₂.heightShift a) n₁ n₂

/-- First nonnegative integer `n` with `H (-n) < level`. -/
noncomputable def firstBelowNeg (H : ℤ → ℝ) (level : ℝ) : ℕ :=
  sInf { n : ℕ | H (-(n : ℤ)) < level }

/-- First nonnegative integer `n` with `H n < level`. -/
noncomputable def firstBelowPos (H : ℤ → ℝ) (level : ℝ) : ℕ :=
  sInf { n : ℕ | H (n : ℤ) < level }

lemma measurable_firstBelow_gen {α : Type*} [MeasurableSpace α]
    {H : ℕ → α → ℝ} (hHm : ∀ n, Measurable (H n)) {lvl : α → ℝ} (hlvl : Measurable lvl) :
    Measurable fun a => sInf { n : ℕ | H n a < lvl a } := by
  refine measurable_to_countable' fun k => ?_
  have hpre : (fun a => sInf { n : ℕ | H n a < lvl a }) ⁻¹' {k} =
      if k = 0 then { a | H 0 a < lvl a } ∪ ⋂ n : ℕ, { a | ¬ H n a < lvl a }
      else { a | H k a < lvl a } ∩ ⋂ j ∈ Finset.range k, { a | ¬ H j a < lvl a } := by
    ext a; simp only [mem_preimage, mem_singleton_iff]
    split_ifs with hk
    · subst hk; simp only [mem_union, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h
        by_cases hne : { n : ℕ | H n a < lvl a }.Nonempty
        · left; have hmem := Nat.sInf_mem hne; rwa [h] at hmem
        · right; intro n hn; exact hne ⟨n, hn⟩
      · rintro (h0 | hall)
        · exact le_antisymm (Nat.sInf_le h0) (Nat.zero_le _)
        · have hemp : { n : ℕ | H n a < lvl a } = ∅ := by ext n; simp [hall n]
          rw [hemp, Nat.sInf_empty]
    · simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range]
      constructor
      · intro h
        have hne : { n : ℕ | H n a < lvl a }.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Nat.sInf_empty] at h; exact hk h.symm
        refine ⟨h ▸ Nat.sInf_mem hne, fun j hj hlt => ?_⟩
        have hle := Nat.sInf_le (show j ∈ { n : ℕ | H n a < lvl a } from hlt); omega
      · rintro ⟨hk_lt, hprev⟩
        refine le_antisymm (Nat.sInf_le hk_lt) ?_
        have hne : { n : ℕ | H n a < lvl a }.Nonempty := ⟨k, hk_lt⟩
        by_contra hlt; push Not at hlt
        exact hprev _ hlt (Nat.sInf_mem hne)
  rw [hpre]; split_ifs
  · exact (measurableSet_lt (hHm 0) hlvl).union
      (MeasurableSet.iInter fun n => (measurableSet_lt (hHm n) hlvl).compl)
  · exact (measurableSet_lt (hHm k) hlvl).inter
      (Finset.measurableSet_biInter _ fun j _ => (measurableSet_lt (hHm j) hlvl).compl)

/-! ## 2. Stage Height Convergence & Positive-Shift Coordinate Identification -/

lemma stage_H_tendsto_limH {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {z : ℕ → LiftState Torus} {H_stg : ℕ → ℤ → ℝ}
    (hcons : ∀ n, IsConsistentSectionOrbit F (ks n) (z n).1 (H_stg n) (z n).2.1)
    {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC)
    (hcanon : ∀ t : ℤ, (w t).1.1 = sqFast (limX w t))
    (htend : Tendsto (fun n => liftToKLim h_mult F (ks n) (z n)) atTop (𝓝 w)) :
    ∀ t : ℤ, Tendsto (fun n => H_stg n t) atTop (𝓝 (limH D_plus D_minus C₁ w t)) := by
  have hG0 := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  have hfast : ∀ t : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ks n) ((z n).1 t)) atTop (𝓝 (limX w t)) := fun t => by
    have h1 := ((continuous_fst.comp continuous_fst).comp (continuous_apply t)).continuousAt.tendsto.comp htend
    have h2 : ContinuousAt unsqFast (w t).1.1 := by rw [hcanon t]; exact continuousAt_unsqFast_sqFast (limX w t)
    exact (h2.tendsto.comp h1).congr fun n => unsqFast_sqFast _
  have he_t : ∀ t : ℤ, Tendsto (fun n => (z n).2.1 t) atTop (𝓝 (limE w t)) := fun t => by
    have h1 := ((continuous_snd.comp continuous_fst).comp (continuous_apply t)).continuousAt.tendsto.comp htend
    refine (continuous_unboxVec.continuousAt.tendsto.comp h1).congr fun n => ?_
    have hunit : sl2NormSq2 ((z n).2.1 t) = 1 := by
      have hn := ((hcons n).2 t).2.2.2.2.1
      have hsq := congrArg (· ^ 2) hn; dsimp only [norm2] at hsq
      rwa [Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
    dsimp only [sl2NormSq2] at hunit
    have h1x : |((z n).2.1 t).1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg ((z n).2.1 t).1, sq_nonneg ((z n).2.1 t).2],
      by nlinarith [sq_nonneg ((z n).2.1 t).1, sq_nonneg ((z n).2.1 t).2]⟩
    have h2x : |((z n).2.1 t).2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg ((z n).2.1 t).1, sq_nonneg ((z n).2.1 t).2],
      by nlinarith [sq_nonneg ((z n).2.1 t).1, sq_nonneg ((z n).2.1 t).2]⟩
    exact Prod.ext
      (show max (-1 : ℝ) (min 1 ((z n).2.1 t).1) = ((z n).2.1 t).1 by
        rw [min_eq_right (abs_le.mp h1x).2, max_eq_right (abs_le.mp h1x).1])
      (show max (-1 : ℝ) (min 1 ((z n).2.1 t).2) = ((z n).2.1 t).2 by
        rw [min_eq_right (abs_le.mp h2x).2, max_eq_right (abs_le.mp h2x).1])
  obtain ⟨hH0, _, hstep_lim, hconv⟩ := consistent_orbit_twoSided_tendsto hC hks_pos hks_lim hDp hDm SD
    hcons hG0.1 hG0.2.le (hfast 0) (he_t 0)
  have he_eq : ∀ t : ℤ, limPhysVec D_plus D_minus (limX w 0) (limE w 0) t = limE w t := fun t =>
    tendsto_nhds_unique (hconv t).2.2.2.1 (he_t t)
  have hstep_eq : ∀ t : ℤ,
      limPhysH D_plus D_minus (limX w 0) (limE w 0) (t + 1) - limPhysH D_plus D_minus (limX w 0) (limE w 0) t =
      limH D_plus D_minus C₁ w (t + 1) - limH D_plus D_minus C₁ w t := fun t => by
    have h1 := hstep_lim t; rw [he_eq t, he_eq (t + 1), ← hw.2.1 t] at h1
    have h2 := hw.2.2.2 t
    have hn1 := congrArg sl2Norm2 (h1.symm.trans h2)
    rw [sl2Norm2_smul, sl2Norm2_smul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at hn1
    have hne1 : sl2Norm2 (limE w (t + 1)) = 1 := by simp [sl2Norm2, hw.2.2.1 (t + 1)]
    rw [hne1, mul_one, mul_one] at hn1
    exact Real.exp_injective hn1
  have hH_eq : ∀ t : ℤ, limPhysH D_plus D_minus (limX w 0) (limE w 0) t = limH D_plus D_minus C₁ w t := fun t => by
    induction t using Int.induction_on with
    | zero => rw [hH0, limH_zero]
    | succ k ih => linarith [hstep_eq (k : ℤ)]
    | pred k ih =>
      have hs := hstep_eq (-(k : ℤ) - 1); rw [sub_add_cancel] at hs; linarith
  intro t; rw [← hH_eq t]; exact (hconv t).2.2.2.2

lemma peakLevelShift_pos_coords_eq {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {J r : ℝ} (hJ : 0 < J) (hr : 0 < r)
    {p : LiftState Torus × ℝ}
    (hlag : 2 ≤ pairLag (SL.H p.1) p.2)
    (hinj : Function.Injective p.1.2.2)
    (hsh_ht : J ≤ (toPeakEnd SL p).2 + r)
    (hsh_lt : ENNReal.ofReal ((toPeakEnd SL p).2 + r) < peakPersist (SL.H (toPeakEnd SL p).1) (toPeakEnd SL p).1.2.2)
    (hnotie : ∀ t : ℤ, SL.H (toPeakEnd SL p).1 t ≠ -((toPeakEnd SL p).2 + r)) :
    let nL := firstBelowNeg (SL.H p.1) (p.2 - r)
    let nR := firstBelowPos (SL.H (toRightEnd SL p).1) ((toRightEnd SL p).2 - r)
    peakLevelShift SL r p = (liftShiftZ (-(nL : ℤ)) p.1, p.2 - r - SL.H p.1 (-(nL : ℤ))) ∧
    toRightEnd SL (peakLevelShift SL r p) =
      (liftShiftZ (nR : ℤ) (toRightEnd SL p).1, (toRightEnd SL p).2 - r - SL.H (toRightEnd SL p).1 (nR : ℤ)) := by
  have hspec := toPeakEnd_spec SL hinj hlag
  have hrq_inj : Function.Injective (toPeakEnd SL p).1.2.2 := fun t₁ t₂ heq => by
    have := @hinj (t₁ + _) (t₂ + _) heq; omega
  have hspec_sh := fromPeakEnd_spec SL (q := ((toPeakEnd SL p).1, (toPeakEnd SL p).2 + r))
    hrq_inj hnotie (lt_of_lt_of_le hJ hsh_ht) hsh_lt
  set pk := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
  set j := pairLag (SL.H p.1) p.2
  set l_new := firstDropSide (SL.H (toPeakEnd SL p).1) (-1) ((toPeakEnd SL p).2 + r)
  set r_new := firstDropSide (SL.H (toPeakEnd SL p).1) 1 ((toPeakEnd SL p).2 + r)
  have hsh_eq : peakLevelShift SL r p =
      (liftShiftZ ((pk : ℤ) - (l_new : ℤ)) p.1, p.2 - r - SL.H p.1 ((pk : ℤ) - (l_new : ℤ))) := by
    change (liftShiftZ (-(l_new : ℤ)) (liftShiftZ (pk : ℤ) p.1),
      -((SL.H p.1 (pk : ℤ) - p.2) + r) - SL.H (liftShiftZ (pk : ℤ) p.1) (-(l_new : ℤ))) = _
    refine Prod.ext (by dsimp only; rw [liftShiftZ_add]; congr 1; ring) (by
      dsimp only; rw [H_shiftZ, show -(l_new : ℤ) + (pk : ℤ) = (pk : ℤ) - (l_new : ℤ) by ring]; ring)
  have hlag_sh : pairLag (SL.H (peakLevelShift SL r p).1) (peakLevelShift SL r p).2 = l_new + r_new :=
    (pairLag_eq_iff hspec_sh.2.2.1.1).mpr hspec_sh.2.2.1
  have hR_eq : toRightEnd SL (peakLevelShift SL r p) =
      (liftShiftZ ((pk : ℤ) + (r_new : ℤ) - (j : ℤ)) (toRightEnd SL p).1,
        (toRightEnd SL p).2 - r - SL.H (toRightEnd SL p).1 ((pk : ℤ) + (r_new : ℤ) - (j : ℤ))) := by
    dsimp only [toRightEnd]; rw [hlag_sh, hsh_eq]
    change (liftShiftZ ((l_new + r_new : ℕ) : ℤ) (liftShiftZ ((pk : ℤ) - (l_new : ℤ)) p.1),
      (p.2 - r - SL.H p.1 ((pk : ℤ) - (l_new : ℤ))) -
        SL.H (liftShiftZ ((pk : ℤ) - (l_new : ℤ)) p.1) ((l_new + r_new : ℕ) : ℤ)) =
      (liftShiftZ ((pk : ℤ) + (r_new : ℤ) - (j : ℤ)) (liftShiftZ (j : ℤ) p.1),
        (p.2 - SL.H p.1 (j : ℤ)) - r - SL.H (liftShiftZ (j : ℤ) p.1) ((pk : ℤ) + (r_new : ℤ) - (j : ℤ)))
    refine Prod.ext (by dsimp only; rw [liftShiftZ_add, liftShiftZ_add]; congr 1; push_cast; ring) (by
      dsimp only; rw [H_shiftZ, H_shiftZ,
        show ((l_new + r_new : ℕ) : ℤ) + ((pk : ℤ) - (l_new : ℤ)) = (pk : ℤ) + (r_new : ℤ) by push_cast; ring,
        show ((pk : ℤ) + (r_new : ℤ) - (j : ℤ)) + (j : ℤ) = (pk : ℤ) + (r_new : ℤ) by ring]; ring)
  have hfp := isFinitePair_pairLag hlag
  have hpk_lt : pk < j := by
    dsimp only [pk, pairPeakIdx]; rw [ite_eq_left_iff.mpr fun h => absurd hlag h]
    have := lexMaxIdx_le (SL.H p.1) p.1.2.2 1 (pairLag (SL.H p.1) p.2 - 2)
    change 1 + _ < pairLag (SL.H p.1) p.2; omega
  have hl_ge : pk ≤ l_new := by
    by_contra hlt; push Not at hlt
    have hpos_k : 0 < pk - l_new := by omega
    have hlt_j : pk - l_new < j := by omega
    have hgt_u := hfp.2.2.2 (pk - l_new) hpos_k hlt_j
    have hsh_pos : 0 < (peakLevelShift SL r p).2 := hspec_sh.2.2.1.2.1
    rw [hsh_eq] at hsh_pos
    have heq_z : (pk : ℤ) - (l_new : ℤ) = ((pk - l_new : ℕ) : ℤ) := by omega
    rw [heq_z] at hsh_pos; linarith
  have hnL_eq : firstBelowNeg (SL.H p.1) (p.2 - r) = l_new - pk := by
    have hmem : l_new - pk ∈ { n : ℕ | SL.H p.1 (-(n : ℤ)) < p.2 - r } := by
      have hsh_pos : 0 < (peakLevelShift SL r p).2 := hspec_sh.2.2.1.2.1
      rw [hsh_eq] at hsh_pos
      have heq_z : -((l_new - pk : ℕ) : ℤ) = (pk : ℤ) - (l_new : ℤ) := by omega
      rw [mem_ofPred_eq, heq_z]; linarith
    refine le_antisymm (Nat.sInf_le hmem) ?_
    refine le_csInf ⟨l_new - pk, hmem⟩ fun m hm => ?_
    by_contra hmlt; push Not at hmlt
    have hi_pos : 0 < l_new - pk - m := by omega
    have hi_lt : l_new - pk - m < l_new + r_new := by omega
    have hmid : (peakLevelShift SL r p).2 < SL.H (peakLevelShift SL r p).1 ((l_new - pk - m : ℕ) : ℤ) :=
      hspec_sh.2.2.1.2.2.2 (l_new - pk - m) hi_pos hi_lt
    rw [hsh_eq] at hmid; dsimp only at hmid
    rw [H_shiftZ] at hmid
    have heq_z : ((l_new - pk - m : ℕ) : ℤ) + ((pk : ℤ) - (l_new : ℤ)) = -(m : ℤ) := by omega
    rw [heq_z] at hmid; rw [mem_ofPred_eq] at hm; linarith
  have hr_ge : j - pk ≤ r_new := by
    by_contra hlt; push Not at hlt
    have hrev := (isFinitePair_iff_rev_reroot SL j p.1 p.2).mp hfp
    have hpos_k : 0 < j - pk - r_new := by omega
    have hlt_j : j - pk - r_new < j := by omega
    have hgt_u := hrev.2.2.2 (j - pk - r_new) hpos_k hlt_j
    have hrev_sh := (isFinitePair_iff_rev_reroot SL (l_new + r_new) (peakLevelShift SL r p).1
      (peakLevelShift SL r p).2).mp hspec_sh.2.2.1
    have hsh_pos : 0 < (toRightEnd SL (peakLevelShift SL r p)).2 := by
      dsimp only [toRightEnd]; rw [hlag_sh]; exact hrev_sh.2.1
    rw [hR_eq] at hsh_pos
    have heq_z : (pk : ℤ) + (r_new : ℤ) - (j : ℤ) = -((j - pk - r_new : ℕ) : ℤ) := by omega
    rw [heq_z] at hsh_pos; dsimp only [toRightEnd, reroot] at hsh_pos
    linarith
  have hnR_eq : firstBelowPos (SL.H (toRightEnd SL p).1) ((toRightEnd SL p).2 - r) = r_new - (j - pk) := by
    have hrev_sh := (isFinitePair_iff_rev_reroot SL (l_new + r_new) (peakLevelShift SL r p).1
      (peakLevelShift SL r p).2).mp hspec_sh.2.2.1
    have hsh_pos : 0 < (toRightEnd SL (peakLevelShift SL r p)).2 := by
      dsimp only [toRightEnd]; rw [hlag_sh]; exact hrev_sh.2.1
    have hmem : r_new - (j - pk) ∈ { n : ℕ | SL.H (toRightEnd SL p).1 (n : ℤ) < (toRightEnd SL p).2 - r } := by
      rw [hR_eq] at hsh_pos
      have heq_z : ((r_new - (j - pk) : ℕ) : ℤ) = (pk : ℤ) + (r_new : ℤ) - (j : ℤ) := by omega
      rw [mem_ofPred_eq, heq_z]; linarith
    refine le_antisymm (Nat.sInf_le hmem) ?_
    refine le_csInf ⟨r_new - (j - pk), hmem⟩ fun m hm => ?_
    by_contra hmlt; push Not at hmlt
    have hi_pos : 0 < r_new - (j - pk) - m := by omega
    have hi_lt : r_new - (j - pk) - m < l_new + r_new := by omega
    have hmid : (toRightEnd SL (peakLevelShift SL r p)).2 <
        SL.H (toRightEnd SL (peakLevelShift SL r p)).1 (-((r_new - (j - pk) - m : ℕ) : ℤ)) := by
      dsimp only [toRightEnd, reroot]; rw [hlag_sh]; exact hrev_sh.2.2.2 (r_new - (j - pk) - m) hi_pos hi_lt
    rw [hR_eq] at hmid; dsimp only at hmid
    rw [H_shiftZ] at hmid
    have heq_z : -((r_new - (j - pk) - m : ℕ) : ℤ) + ((pk : ℤ) + (r_new : ℤ) - (j : ℤ)) = (m : ℤ) := by omega
    rw [heq_z] at hmid; rw [mem_ofPred_eq] at hm; linarith
  have h1z : (pk : ℤ) - (l_new : ℤ) = -((l_new - pk : ℕ) : ℤ) := by omega
  have h2z : (pk : ℤ) + (r_new : ℤ) - (j : ℤ) = ((r_new - (j - pk) : ℕ) : ℤ) := by omega
  dsimp only; rw [hnL_eq, hnR_eq, ← h1z, ← h2z]; exact ⟨hsh_eq, hR_eq⟩

/-- For `r > 0`, the failure set of the deterministic `firstBelowNeg`/`firstBelowPos` formulas for
`peakLevelShift SL r` has `highPairMeas SL J`-mass at most `r * (pairMeas SL univ).toReal / J`. -/
lemma highPairMeas_peakLevelShift_pos_bad_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {J r : ℝ} (hJ : 0 < J) (hr : 0 < r) :
    highPairMeas SL J { p | ¬ (
      let nL := firstBelowNeg (SL.H p.1) (p.2 - r)
      let nR := firstBelowPos (SL.H (toRightEnd SL p).1) ((toRightEnd SL p).2 - r)
      peakLevelShift SL r p = (liftShiftZ (-(nL : ℤ)) p.1, p.2 - r - SL.H p.1 (-(nL : ℤ))) ∧
      toRightEnd SL (peakLevelShift SL r p) =
        (liftShiftZ (nR : ℤ) (toRightEnd SL p).1, (toRightEnd SL p).2 - r - SL.H (toRightEnd SL p).1 (nR : ℤ))) } ≤
      ENNReal.ofReal (r * (pairMeas SL univ).toReal / J) := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  obtain ⟨_, hmap_high, hlint_eq⟩ := map_toPeakEnd_pairMeas_and_highPairMeas SL
  obtain ⟨hm_inj, hnull_inj, hm_tie, hnull_tie⟩ := prod_null_tie_and_inj SL
  have hpair_lt_top := pairMeas_univ_lt_top SL
  let S_J : Set (LiftState Torus × ℝ) := { q | J ≤ q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 }
  let sh (q : LiftState Torus × ℝ) : LiftState Torus × ℝ := (q.1, q.2 + r)
  have hsh_mp : MeasurePreserving sh μP μP :=
    (MeasurePreserving.id SL.ν).prod ⟨measurable_add_const r, map_add_right_eq_self volume r⟩
  let Bad_q : Set (LiftState Torus × ℝ) := S_J \ (sh ⁻¹' S_J)
  have hS_J_m : MeasurableSet S_J :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        ((measurable_peakPersist SL).comp measurable_fst))
  have hBad_m : MeasurableSet Bad_q := hS_J_m.diff (hS_J_m.preimage hsh_mp.measurable)
  let N_q : Set (LiftState Torus × ℝ) :=
    { q | ¬ Function.Injective q.1.2.2 } ∪ (sh ⁻¹' { q | ∃ t : ℤ, SL.H q.1 t = -q.2 })
  have hNq_m : MeasurableSet N_q := (hm_inj.compl.preimage measurable_fst).union (hm_tie.preimage hsh_mp.measurable)
  have hNq_zero : μP N_q = 0 := by
    have h1 : μP (sh ⁻¹' { q : LiftState Torus × ℝ | ∃ t : ℤ, SL.H q.1 t = -q.2 }) = 0 := by
      rw [hsh_mp.measure_preimage hm_tie.nullMeasurableSet]; exact hnull_tie
    exact measure_union_null hnull_inj h1
  let E_J : Set (LiftState Torus) := { x | ENNReal.ofReal J ≤ peakPersist (SL.H x) x.2.2 }
  have hEJ_m : MeasurableSet E_J := measurableSet_le measurable_const (measurable_peakPersist SL)
  have hmarkov : SL.ν E_J ≤ ENNReal.ofReal ((pairMeas SL univ).toReal / J) := by
    have hmul := mul_meas_ge_le_lintegral₀ (μ := SL.ν) (measurable_peakPersist SL).aemeasurable (ENNReal.ofReal J)
    rw [hlint_eq, mul_comm] at hmul
    have hdiv : SL.ν E_J ≤ pairMeas SL univ / ENNReal.ofReal J :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hJ).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr hmul
    refine hdiv.trans_eq ?_
    conv_lhs => rw [← ENNReal.ofReal_toReal hpair_lt_top.ne]
    rw [← ENNReal.ofReal_div_of_pos hJ]
  have hBad_le : μP Bad_q ≤ ENNReal.ofReal (r * (pairMeas SL univ).toReal / J) := by
    rw [Measure.prod_apply hBad_m]
    have hslice : ∀ x : LiftState Torus,
        (volume : Measure ℝ) (Prod.mk x ⁻¹' Bad_q) ≤ E_J.indicator (fun _ => ENNReal.ofReal r) x := fun x => by
      cases hPx : peakPersist (SL.H x) x.2.2 with
      | top =>
        have hemp : Prod.mk x ⁻¹' Bad_q = ∅ := by
          ext u; simp only [Bad_q, S_J, sh, mem_preimage, Set.mem_sdiff, mem_empty_iff_false, iff_false]
          intro ⟨⟨huJ, _⟩, hnot⟩; exact hnot ⟨by linarith, by rw [hPx]; exact ENNReal.ofReal_lt_top⟩
        rw [hemp, measure_empty]; exact zero_le
      | coe a =>
        by_cases hge : x ∈ E_J
        · rw [Set.indicator_of_mem hge]
          have hsub : Prod.mk x ⁻¹' Bad_q ⊆ Ico ((a : ℝ) - r) (a : ℝ) := fun u ⟨⟨huJ, huP⟩, hnot⟩ => by
            have h1 : u < (a : ℝ) := by
              rw [hPx, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)] at huP
              exact huP
            have h2 : (a : ℝ) ≤ u + r := by
              have hgeP : peakPersist (SL.H x) x.2.2 ≤ ENNReal.ofReal (u + r) :=
                not_lt.mp fun hlt => hnot ⟨by linarith, hlt⟩
              rw [hPx, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hgeP
              exact hgeP
            exact ⟨by linarith, h1⟩
          refine (measure_mono hsub).trans ?_; rw [Real.volume_Ico, sub_sub_cancel]
        · rw [Set.indicator_of_notMem hge]
          have hemp : Prod.mk x ⁻¹' Bad_q = ∅ := by
            ext u; simp only [Bad_q, S_J, mem_preimage, Set.mem_sdiff, mem_empty_iff_false, iff_false]
            intro ⟨⟨huJ, huP⟩, _⟩
            exact hge ((ENNReal.ofReal_le_ofReal huJ).trans huP.le)
          rw [hemp, measure_empty]
    calc ∫⁻ x, (volume : Measure ℝ) (Prod.mk x ⁻¹' Bad_q) ∂SL.ν
        ≤ ∫⁻ x, E_J.indicator (fun _ => ENNReal.ofReal r) x ∂SL.ν := lintegral_mono hslice
      _ = ENNReal.ofReal r * SL.ν E_J := by rw [lintegral_indicator_const hEJ_m]
      _ ≤ ENNReal.ofReal r * ENNReal.ofReal ((pairMeas SL univ).toReal / J) := mul_le_mul_of_nonneg_left hmarkov zero_le
      _ = ENNReal.ofReal (r * (pairMeas SL univ).toReal / J) := by
          rw [← ENNReal.ofReal_mul hr.le]; congr 1; ring
  have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧
      J ≤ pairHeight (SL.H p.1) p.2 } :=
    (measurableSet_le measurable_const (measurable_pairLag SL)).inter
      (measurableSet_le measurable_const (measurable_pairHeight SL))
  have hsub : { p : LiftState Torus × ℝ | ¬ (
        let nL := firstBelowNeg (SL.H p.1) (p.2 - r)
        let nR := firstBelowPos (SL.H (toRightEnd SL p).1) ((toRightEnd SL p).2 - r)
        peakLevelShift SL r p = (liftShiftZ (-(nL : ℤ)) p.1, p.2 - r - SL.H p.1 (-(nL : ℤ))) ∧
        toRightEnd SL (peakLevelShift SL r p) =
          (liftShiftZ (nR : ℤ) (toRightEnd SL p).1, (toRightEnd SL p).2 - r - SL.H (toRightEnd SL p).1 (nR : ℤ))) } ∩
      { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } ⊆
      toPeakEnd SL ⁻¹' (Bad_q ∪ N_q) ∩ { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } := by
    intro p ⟨hfail, hlag, hht⟩
    refine ⟨?_, hlag, hht⟩
    by_contra hnot
    simp only [mem_preimage, mem_union, not_or] at hnot
    have hnotN := hnot.2
    simp only [N_q, mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not] at hnotN
    have hrq_inj : Function.Injective (toPeakEnd SL p).1.2.2 := hnotN.1
    have hrp : Function.Injective p.1.2.2 := fun t₁ t₂ heq => by
      have h' := @hrq_inj (t₁ - (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ))
        (t₂ - (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ)) (by
          dsimp only [toPeakEnd, liftShiftZ]; simpa only [sub_add_cancel] using heq)
      omega
    have hspec := toPeakEnd_spec SL hrp hlag
    have hq_S : toPeakEnd SL p ∈ S_J := ⟨hspec.2.1.symm ▸ hht, hspec.2.2.1⟩
    have hshq_S : sh (toPeakEnd SL p) ∈ S_J := by
      by_contra hno; exact hnot.1 ⟨hq_S, hno⟩
    have hnotie_sh : ∀ t : ℤ, SL.H (toPeakEnd SL p).1 t ≠ -((toPeakEnd SL p).2 + r) := fun t h =>
      hnotN.2 ⟨t, h⟩
    exact hfail (peakLevelShift_pos_coords_eq SL hJ hr hlag hrp hshq_S.1 hshq_S.2 hnotie_sh)
  calc highPairMeas SL J { p | ¬ (
        let nL := firstBelowNeg (SL.H p.1) (p.2 - r)
        let nR := firstBelowPos (SL.H (toRightEnd SL p).1) ((toRightEnd SL p).2 - r)
        peakLevelShift SL r p = (liftShiftZ (-(nL : ℤ)) p.1, p.2 - r - SL.H p.1 (-(nL : ℤ))) ∧
        toRightEnd SL (peakLevelShift SL r p) =
          (liftShiftZ (nR : ℤ) (toRightEnd SL p).1, (toRightEnd SL p).2 - r - SL.H (toRightEnd SL p).1 (nR : ℤ))) }
      ≤ highPairMeas SL J (toPeakEnd SL ⁻¹' (Bad_q ∪ N_q)) := by
        rw [highPairMeas, Measure.restrict_apply' hdom_m, Measure.restrict_apply' hdom_m]
        exact measure_mono hsub
    _ = μP ((Bad_q ∪ N_q) ∩ S_J) := by
        rw [← Measure.map_apply (measurable_toPeakEnd SL) (hBad_m.union hNq_m),
          hmap_high J hJ, Measure.restrict_apply (hBad_m.union hNq_m)]
    _ ≤ μP (Bad_q ∪ N_q) := measure_mono inter_subset_left
    _ ≤ μP Bad_q + μP N_q := measure_union_le _ _
    _ = μP Bad_q := by rw [hNq_zero, add_zero]
    _ ≤ ENNReal.ofReal (r * (pairMeas SL univ).toReal / J) := hBad_le

/-! ## 3. Bounded-Observable Integral Stability under `peakLevelShift` -/

lemma integral_normSel_shift_diff_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {J r δ₀ M : ℝ} (hJ : 0 < J) (hδ₀ : 0 < δ₀) (hM : 0 ≤ M)
    {Sel : Set (LiftState Torus × ℝ)} (hSel_m : MeasurableSet Sel)
    (hSel_mass : ENNReal.ofReal δ₀ ≤ highPairMeas SL J Sel)
    {g : LiftState Torus × ℝ → ℝ} (hgm : Measurable g) (hg_bnd : ∀ p, |g p| ≤ M) :
    |(∫ p, g (peakLevelShift SL r p) ∂(normSelMeas SL J Sel)) - ∫ p, g p ∂(normSelMeas SL J Sel)| ≤
      2 * M * (4 * |r| * (pairMeas SL univ).toReal / J +
        (highPairMeas SL J (symmDiff Sel (peakLevelShift SL r ⁻¹' Sel))).toReal) / δ₀ := by
  let μ := highPairMeas SL J
  let Φ := peakLevelShift SL r
  have hΦm : Measurable Φ := measurable_peakLevelShift SL r
  have hfin_u : μ univ < ⊤ := lt_of_le_of_lt (highPairMeas_le_pairMeas SL J univ) (pairMeas_univ_lt_top SL)
  have : IsFiniteMeasure μ := ⟨hfin_u⟩
  have htv := (highPairMeas_peakLevelShift_tv_and_coords SL (r := r) hJ).1
  let f (p : LiftState Torus × ℝ) : ℝ := g p + M
  have hfm : Measurable f := hgm.add measurable_const
  have hf_nn : ∀ p, 0 ≤ f p := fun p => by dsimp [f]; linarith [(abs_le.mp (hg_bnd p)).1]
  have hf_le : ∀ p, f p ≤ 2 * M := fun p => by dsimp [f]; linarith [(abs_le.mp (hg_bnd p)).2]
  have hSel_ne : μ Sel ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hfin_u).ne
  have hSel_pos : 0 < μ Sel := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ₀) hSel_mass
  have hnorm_prob : IsProbabilityMeasure (normSelMeas SL J Sel) := ⟨by
    rw [normSelMeas, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hSel_pos.ne' hSel_ne]⟩
  have hsub_M : (∫ p, g (Φ p) ∂(normSelMeas SL J Sel)) - ∫ p, g p ∂(normSelMeas SL J Sel) =
      (∫ p, f (Φ p) ∂(normSelMeas SL J Sel)) - ∫ p, f p ∂(normSelMeas SL J Sel) := by
    have h1 : (∫ p, f p ∂(normSelMeas SL J Sel)) = (∫ p, g p ∂(normSelMeas SL J Sel)) + M := by
      rw [integral_add ((integrable_const M).mono' hgm.aestronglyMeasurable
        (Eventually.of_forall fun p => by simpa using hg_bnd p))
        (integrable_const M), integral_const, probReal_univ, one_smul]
    have h2 : (∫ p, f (Φ p) ∂(normSelMeas SL J Sel)) = (∫ p, g (Φ p) ∂(normSelMeas SL J Sel)) + M := by
      have hgΦ : Integrable (fun p => g (Φ p)) (normSelMeas SL J Sel) :=
        (integrable_const M).mono' (hgm.comp hΦm).aestronglyMeasurable
          (Eventually.of_forall fun p => by simpa using hg_bnd (Φ p))
      dsimp only [f]; rw [integral_add hgΦ (integrable_const M), integral_const, probReal_univ, one_smul]
    linarith
  rw [hsub_M, normSelMeas, integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hinv_le : ((μ Sel)⁻¹).toReal ≤ δ₀⁻¹ := by
    rw [ENNReal.toReal_inv]; exact inv_anti₀ hδ₀ ((ENNReal.ofReal_le_iff_le_toReal hSel_ne).mp hSel_mass)
  have hlayer : ∀ (ν : Measure (LiftState Torus × ℝ)) [IsFiniteMeasure ν] {h : LiftState Torus × ℝ → ℝ},
      Measurable h → (∀ p, 0 ≤ h p) → (∀ p, h p ≤ 2 * M) →
      (∫ p, h p ∂ν) = ∫ t in Ioc 0 (2 * M), (ν { p | t < h p }).toReal := fun ν _ h hm hnn hle => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm.aestronglyMeasurable,
      lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall hnn) hm.aemeasurable]
    have hzero_gt : ∀ t : ℝ, 2 * M < t → ν { p | t < h p } = 0 := fun t ht => by
      have hemp : { p | t < h p } = ∅ := by ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; linarith [hle p]
      rw [hemp, measure_empty]
    have hsplit : (∫⁻ t in Ioi (0 : ℝ), ν { p | t < h p }) = ∫⁻ t in Ioc (0 : ℝ) (2 * M), ν { p | t < h p } := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t => ?_
      by_cases ht1 : 0 < t
      · by_cases ht2 : t ≤ 2 * M
        · rw [Set.indicator_of_mem (mem_Ioi.mpr ht1), Set.indicator_of_mem (mem_Ioc.mpr ⟨ht1, ht2⟩)]
        · push Not at ht2
          rw [Set.indicator_of_mem (mem_Ioi.mpr ht1), Set.indicator_of_notMem (fun (h : t ∈ Ioc (0 : ℝ) (2 * M)) => not_le_of_gt ht2 h.2), hzero_gt t ht2]
      · rw [Set.indicator_of_notMem (mt mem_Ioi.mp ht1), Set.indicator_of_notMem (fun (h : t ∈ Ioc (0 : ℝ) (2 * M)) => ht1 h.1)]
    rw [hsplit]
    have hanti : Antitone fun t : ℝ => ν { p | t < h p } := fun t₁ t₂ ht => measure_mono fun p hp => lt_of_le_of_lt ht hp
    have hmeas_t : Measurable fun t : ℝ => (ν { p | t < h p }).toReal :=
      ENNReal.measurable_toReal.comp hanti.measurable
    have hfin_Ioc : (volume : Measure ℝ) (Ioc 0 (2 * M)) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hint_t : IntegrableOn (fun t : ℝ => (ν { p | t < h p }).toReal) (Ioc 0 (2 * M)) volume :=
      (integrableOn_const (C := (ν univ).toReal) hfin_Ioc.ne).mono' hmeas_t.aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ _)))
    have hcongr : (∫⁻ t in Ioc (0 : ℝ) (2 * M), ν { p | t < h p }) =
        ∫⁻ t in Ioc (0 : ℝ) (2 * M), ENNReal.ofReal (ν { p | t < h p }).toReal :=
      lintegral_congr fun t => (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ => ENNReal.toReal_nonneg)]
  have h1 := hlayer (μ.restrict Sel) (h := fun p => f (Φ p)) (hfm.comp hΦm) (fun p => hf_nn (Φ p)) (fun p => hf_le (Φ p))
  have h2 := hlayer (μ.restrict Sel) hfm hf_nn hf_le
  have hdiff_le : |(∫ p, f (Φ p) ∂(μ.restrict Sel)) - ∫ p, f p ∂(μ.restrict Sel)| ≤
      2 * M * (4 * |r| * (pairMeas SL univ).toReal / J + (μ (symmDiff Sel (Φ ⁻¹' Sel))).toReal) := by
    rw [h1, h2]
    have hfin_Ioc : (volume : Measure ℝ) (Ioc 0 (2 * M)) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hanti1 : Antitone fun t : ℝ => μ.restrict Sel { p | t < f (Φ p) } :=
      fun t₁ t₂ ht => measure_mono fun p hp => lt_of_le_of_lt ht hp
    have hanti2 : Antitone fun t : ℝ => μ.restrict Sel { p | t < f p } :=
      fun t₁ t₂ ht => measure_mono fun p hp => lt_of_le_of_lt ht hp
    have hint1 : IntegrableOn (fun t : ℝ => (μ.restrict Sel { p | t < f (Φ p) }).toReal) (Ioc 0 (2 * M)) volume :=
      (integrableOn_const (C := (μ univ).toReal) hfin_Ioc.ne).mono'
        (ENNReal.measurable_toReal.comp hanti1.measurable).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_mono hfin_u.ne ((Measure.restrict_apply_le _ _).trans (measure_mono (subset_univ _))))
    have hint2 : IntegrableOn (fun t : ℝ => (μ.restrict Sel { p | t < f p }).toReal) (Ioc 0 (2 * M)) volume :=
      (integrableOn_const (C := (μ univ).toReal) hfin_Ioc.ne).mono'
        (ENNReal.measurable_toReal.comp hanti2.measurable).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_mono hfin_u.ne ((Measure.restrict_apply_le _ _).trans (measure_mono (subset_univ _))))
    rw [← integral_sub hint1 hint2]
    refine abs_integral_le_integral_abs.trans ?_
    have hpt : ∀ t : ℝ, |(μ.restrict Sel { p | t < f (Φ p) }).toReal - (μ.restrict Sel { p | t < f p }).toReal| ≤
        4 * |r| * (pairMeas SL univ).toReal / J + (μ (symmDiff Sel (Φ ⁻¹' Sel))).toReal := fun t => by
      let A : Set (LiftState Torus × ℝ) := { p | t < f p }
      have hAm : MeasurableSet A := measurableSet_lt measurable_const hfm
      have hpre_eq : { p | t < f (Φ p) } = Φ ⁻¹' A := rfl
      rw [hpre_eq, Measure.restrict_apply (hAm.preimage hΦm), Measure.restrict_apply hAm]
      have htvA := htv (A ∩ Sel) (hAm.inter hSel_m)
      have hsd : |(μ (Φ ⁻¹' A ∩ Sel)).toReal - (μ (Φ ⁻¹' (A ∩ Sel))).toReal| ≤ (μ (symmDiff Sel (Φ ⁻¹' Sel))).toReal := by
        have hsub1 : Φ ⁻¹' A ∩ Sel ⊆ Φ ⁻¹' (A ∩ Sel) ∪ symmDiff Sel (Φ ⁻¹' Sel) := fun p ⟨hpA, hpS⟩ => by
          by_cases h : p ∈ Φ ⁻¹' Sel
          · exact Or.inl ⟨hpA, h⟩
          · exact Or.inr (Or.inl ⟨hpS, h⟩)
        have hsub2 : Φ ⁻¹' (A ∩ Sel) ⊆ Φ ⁻¹' A ∩ Sel ∪ symmDiff Sel (Φ ⁻¹' Sel) := fun p ⟨hpA, hpS⟩ => by
          by_cases h : p ∈ Sel
          · exact Or.inl ⟨hpA, h⟩
          · exact Or.inr (Or.inr ⟨hpS, h⟩)
        have hle1 : (μ (Φ ⁻¹' A ∩ Sel)).toReal ≤ (μ (Φ ⁻¹' (A ∩ Sel))).toReal + (μ (symmDiff Sel (Φ ⁻¹' Sel))).toReal := by
          have := (measure_mono (μ := μ) hsub1).trans (measure_union_le _ _)
          have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) this
          rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
        have hle2 : (μ (Φ ⁻¹' (A ∩ Sel))).toReal ≤ (μ (Φ ⁻¹' A ∩ Sel)).toReal + (μ (symmDiff Sel (Φ ⁻¹' Sel))).toReal := by
          have := (measure_mono (μ := μ) hsub2).trans (measure_union_le _ _)
          have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) this
          rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
        rw [abs_le]; constructor <;> linarith
      have htri := abs_sub_le (μ (Φ ⁻¹' A ∩ Sel)).toReal (μ (Φ ⁻¹' (A ∩ Sel))).toReal (μ (A ∩ Sel)).toReal
      rw [abs_sub_comm (μ (Φ ⁻¹' (A ∩ Sel))).toReal (μ (A ∩ Sel)).toReal] at htri
      linarith
    have hconst_int := setIntegral_mono_on (hint1.sub hint2).abs (integrableOn_const hfin_Ioc.ne) measurableSet_Ioc
      fun t _ => hpt t
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by linarith)] at hconst_int
    exact hconst_int
  calc ((μ Sel)⁻¹).toReal * |(∫ p, f (Φ p) ∂(μ.restrict Sel)) - ∫ p, f p ∂(μ.restrict Sel)|
      ≤ δ₀⁻¹ * (2 * M * (4 * |r| * (pairMeas SL univ).toReal / J + (μ (symmDiff Sel (Φ ⁻¹' Sel))).toReal)) :=
        mul_le_mul hinv_le hdiff_le (abs_nonneg _) (inv_nonneg.mpr hδ₀.le)
    _ = 2 * M * (4 * |r| * (pairMeas SL univ).toReal / J + (μ (symmDiff Sel (Φ ⁻¹' Sel))).toReal) / δ₀ := by ring

end SmallParameterStandardMap.TwoPeak.R18
