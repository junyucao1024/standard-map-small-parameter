module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e1a_PairDef

@[expose] public section

/-!
# `R18` Step 6e1b: Pair Bijection, Occupation Bound & `(4/5)` Depth Block Bound (`R04`, `R12`)

Proves `highPairMeas_left_le_and_right_eq`, `pairMeas_occupation_le`, and
`pairMeas_depth_block_bad_le`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

theorem highPairMeas_left_le_and_right_eq {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k) {J : ℝ} (_hJ : 0 < J) :
    highPairMeas SL J ≤
      (SL.ν.prod (volume : Measure ℝ)).restrict { p | 0 < p.2 ∧ p.2 < pairWidthFwd (SL.H p.1) J } ∧
    Measure.map (toRightEnd SL) (highPairMeas SL J) =
      (SL.ν.prod (volume : Measure ℝ)).restrict { p | 0 < p.2 ∧ p.2 < pairWidthBwd (SL.H p.1) J } ∧
    highPairMeas SL J univ = ENNReal.ofReal (∫ x, pairWidthBwd (SL.H x) J ∂SL.ν) := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  have hnull_eq : ∀ f : LiftState Torus → ℝ, Measurable f →
      μP { p : LiftState Torus × ℝ | p.2 = f p.1 } = 0 := fun f hf => by
    have hm : MeasurableSet { p : LiftState Torus × ℝ | p.2 = f p.1 } :=
      measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
    rw [Measure.prod_apply hm]
    have hs : ∀ x : LiftState Torus, (volume : Measure ℝ) (Prod.mk x ⁻¹' { p | p.2 = f p.1 }) = 0 :=
      fun x => by
        have : Prod.mk x ⁻¹' { p : LiftState Torus × ℝ | p.2 = f p.1 } = {f x} := by ext u; simp
        rw [this, Real.volume_singleton]
    simp_rw [hs]; simp
  have hleft : highPairMeas SL J ≤
      μP.restrict { p | 0 < p.2 ∧ p.2 < pairWidthFwd (SL.H p.1) J } := by
    refine Measure.le_iff'.mpr fun S => ?_
    rw [highPairMeas, Measure.restrict_apply', Measure.restrict_apply']
    · have hsub : S ∩ { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } ⊆
          (S ∩ { p | 0 < p.2 ∧ p.2 < pairWidthFwd (SL.H p.1) J }) ∪
            { p | p.2 = pairWidthFwd (SL.H p.1) J } := by
        intro p ⟨hpS, hlag, hht⟩
        have hp := isFinitePair_pairLag hlag
        dsimp only [pairHeight] at hht; simp only [hlag, ↓reduceDIte] at hht
        obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup' (s := Finset.Ioo 0 (pairLag (SL.H p.1) p.2))
          ⟨1, Finset.mem_Ioo.mpr ⟨Nat.zero_lt_one, hlag⟩⟩ (fun i => SL.H p.1 (i : ℤ) - p.2)
        rw [Finset.mem_Ioo] at hi_mem
        have hle_w : p.2 ≤ pairWidthFwd (SL.H p.1) J := by
          have hbdd : BddAbove (range fun n : ℕ =>
              min ((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
                (fun r => SL.H p.1 ((r + 1 : ℕ) : ℤ))) (SL.H p.1 ((n + 1 : ℕ) : ℤ) - J)) :=
            ⟨SL.H p.1 1, by
              rintro _ ⟨n, rfl⟩
              exact (min_le_left _ _).trans
                (Finset.inf'_le (fun r => SL.H p.1 ((r + 1 : ℕ) : ℤ)) (Finset.mem_range.mpr (Nat.succ_pos n)))⟩
          refine le_trans ?_ ((le_ciSup hbdd (i - 1)).trans (le_max_right 0 _))
          refine le_min (Finset.le_inf' _ _ fun r hr => ?_) ?_
          · rw [Finset.mem_range] at hr
            exact (hp.2.2.2 (r + 1) (by omega) (by omega)).le
          · rw [show (i - 1 + 1 : ℕ) = i by omega]; linarith
        rcases lt_or_eq_of_le hle_w with hlt | heq
        · exact Or.inl ⟨hpS, hp.2.1, hlt⟩
        · exact Or.inr heq
      calc μP (S ∩ { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 })
          ≤ μP ((S ∩ { p | 0 < p.2 ∧ p.2 < pairWidthFwd (SL.H p.1) J }) ∪
              { p | p.2 = pairWidthFwd (SL.H p.1) J }) := measure_mono hsub
        _ ≤ μP (S ∩ { p | 0 < p.2 ∧ p.2 < pairWidthFwd (SL.H p.1) J }) +
              μP { p | p.2 = pairWidthFwd (SL.H p.1) J } := measure_union_le _ _
        _ = μP (S ∩ { p | 0 < p.2 ∧ p.2 < pairWidthFwd (SL.H p.1) J }) := by
            rw [hnull_eq (fun x => pairWidthFwd (SL.H x) J) (measurable_pairWidthFwd SL J), add_zero]
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd ((measurable_pairWidthFwd SL J).comp measurable_fst))
    · exact (measurableSet_le measurable_const (measurable_pairLag SL)).inter
        (measurableSet_le measurable_const (measurable_pairHeight SL))
  have hS_meas : ∀ j : ℕ, MeasurableSet
      ({ p : LiftState Torus × ℝ | IsFinitePair (SL.H p.1) j p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 }) :=
    fun j => (measurableSet_isFinitePair SL j).inter
      (measurableSet_le measurable_const (measurable_pairHeight SL))
  have hrev_meas : ∀ j : ℕ, MeasurableSet
      { q : LiftState Torus × ℝ | IsFinitePairRev (SL.H q.1) j q.2 ∧
        ∃ i : ℕ, 0 < i ∧ i < j ∧ q.2 + J ≤ SL.H q.1 (-(i : ℤ)) } := fun j => by
    have h1 : MeasurableSet { q : LiftState Torus × ℝ | IsFinitePairRev (SL.H q.1) j q.2 } := by
      have heq : { q : LiftState Torus × ℝ | IsFinitePairRev (SL.H q.1) j q.2 } =
          { _q | 2 ≤ j } ∩ ({ q | 0 < q.2 } ∩ ({ q | SL.H q.1 (-(j : ℤ)) < q.2 } ∩
            ⋂ i ∈ Finset.Ioo 0 j, { q | q.2 < SL.H q.1 (-(i : ℤ)) })) := by
        ext q; simp [IsFinitePairRev, Finset.mem_Ioo]
      rw [heq]
      exact (MeasurableSet.const _).inter ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_lt ((SL.measurable_H (-(j : ℤ))).comp measurable_fst) measurable_snd).inter
          (Finset.measurableSet_biInter _ fun i _ =>
            measurableSet_lt measurable_snd ((SL.measurable_H (-(i : ℤ))).comp measurable_fst))))
    have h2 : MeasurableSet { q : LiftState Torus × ℝ |
        ∃ i : ℕ, 0 < i ∧ i < j ∧ q.2 + J ≤ SL.H q.1 (-(i : ℤ)) } := by
      have heq : { q : LiftState Torus × ℝ | ∃ i : ℕ, 0 < i ∧ i < j ∧ q.2 + J ≤ SL.H q.1 (-(i : ℤ)) } =
          ⋃ i ∈ Finset.Ioo 0 j, { q | q.2 + J ≤ SL.H q.1 (-(i : ℤ)) } := by
        ext q; simp [Finset.mem_Ioo, and_assoc]
      rw [heq]; exact Finset.measurableSet_biUnion _ fun i _ =>
        measurableSet_le (measurable_snd.add measurable_const)
          ((SL.measurable_H (-(i : ℤ))).comp measurable_fst)
    exact h1.inter h2
  have hright : Measure.map (toRightEnd SL) (highPairMeas SL J) =
      μP.restrict { p | 0 < p.2 ∧ p.2 < pairWidthBwd (SL.H p.1) J } := by
    ext A hA
    rw [Measure.map_apply (measurable_toRightEnd SL) hA, highPairMeas,
      Measure.restrict_apply (hA.preimage (measurable_toRightEnd SL))]
    let E (j : ℕ) : Set (LiftState Torus × ℝ) :=
      { p | IsFinitePair (SL.H p.1) j p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 }
    let R (j : ℕ) : Set (LiftState Torus × ℝ) :=
      { q | IsFinitePairRev (SL.H q.1) j q.2 ∧ ∃ i : ℕ, 0 < i ∧ i < j ∧ q.2 + J ≤ SL.H q.1 (-(i : ℤ)) }
    have hpre_eq : toRightEnd SL ⁻¹' A ∩ { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } =
        ⋃ j : ℕ, reroot SL (j : ℤ) ⁻¹' (A ∩ R j) := by
      ext p; simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_ofPred_eq, R]
      constructor
      · rintro ⟨hpA, hlag, hht⟩
        refine ⟨pairLag (SL.H p.1) p.2, hpA, (isFinitePair_iff_rev_reroot SL _ p.1 p.2).mp
          (isFinitePair_pairLag hlag), ?_⟩
        dsimp only [pairHeight] at hht; simp only [hlag, ↓reduceDIte] at hht
        obtain ⟨i, hi_m, hi_e⟩ := Finset.exists_mem_eq_sup' (s := Finset.Ioo 0 (pairLag (SL.H p.1) p.2))
          ⟨1, Finset.mem_Ioo.mpr ⟨Nat.zero_lt_one, hlag⟩⟩ (fun i => SL.H p.1 (i : ℤ) - p.2)
        rw [Finset.mem_Ioo] at hi_m
        refine ⟨pairLag (SL.H p.1) p.2 - i, by omega, by omega, ?_⟩
        dsimp only [reroot]; rw [H_shiftZ, show -((pairLag (SL.H p.1) p.2 - i : ℕ) : ℤ) +
          (pairLag (SL.H p.1) p.2 : ℤ) = (i : ℤ) by omega]; linarith
      · rintro ⟨j, hpA, hrev, i, hi0, hij, hiJ⟩
        have hfp : IsFinitePair (SL.H p.1) j p.2 := (isFinitePair_iff_rev_reroot SL j p.1 p.2).mpr hrev
        have hlag : pairLag (SL.H p.1) p.2 = j := (pairLag_eq_iff hfp.1).mpr hfp
        refine ⟨by simpa only [toRightEnd, hlag] using hpA, hlag ▸ hfp.1, ?_⟩
        dsimp only [pairHeight]; simp only [hlag ▸ hfp.1, ↓reduceDIte]
        dsimp only [reroot] at hiJ
        rw [H_shiftZ, show -(i : ℤ) + (j : ℤ) = ((j - i : ℕ) : ℤ) by omega] at hiJ
        refine le_trans (by linarith : J ≤ SL.H p.1 ((j - i : ℕ) : ℤ) - p.2) ?_
        have hmem : j - i ∈ Finset.Ioo 0 (pairLag (SL.H p.1) p.2) := by
          rw [hlag, Finset.mem_Ioo]; omega
        exact Finset.le_sup' (f := fun m : ℕ => SL.H p.1 (m : ℤ) - p.2) hmem
    have hdisj_R : Pairwise fun j₁ j₂ : ℕ => Disjoint (A ∩ R j₁) (A ∩ R j₂) := fun j₁ j₂ hne =>
      Set.disjoint_left.mpr fun q h1 h2 => hne (h1.2.1.unique h2.2.1)
    have hdisj_pre : Pairwise fun j₁ j₂ : ℕ =>
        Disjoint (reroot SL (j₁ : ℤ) ⁻¹' (A ∩ R j₁)) (reroot SL (j₂ : ℤ) ⁻¹' (A ∩ R j₂)) :=
      fun j₁ j₂ hne => Set.disjoint_left.mpr fun p h1 h2 =>
        hne (((isFinitePair_iff_rev_reroot SL j₁ p.1 p.2).mpr h1.2.1).unique
          ((isFinitePair_iff_rev_reroot SL j₂ p.1 p.2).mpr h2.2.1))
    rw [hpre_eq, measure_iUnion hdisj_pre (fun j => (hA.inter (hrev_meas j)).preimage (measurable_reroot SL (j : ℤ))),
      tsum_congr fun j : ℕ => (reroot_mp SL (j : ℤ)).measure_preimage (hA.inter (hrev_meas j)).nullMeasurableSet,
      ← measure_iUnion hdisj_R (fun j => hA.inter (hrev_meas j)), ← inter_iUnion]
    rw [Measure.restrict_apply hA]
    have hnull_tie : μP (⋃ i : ℕ, { q : LiftState Torus × ℝ | q.2 = SL.H q.1 (-((i + 1 : ℕ) : ℤ)) }) = 0 :=
      measure_iUnion_null fun i => hnull_eq (fun x => SL.H x (-((i + 1 : ℕ) : ℤ)))
        (SL.measurable_H _)
    have hnull_wm : μP ({ q : LiftState Torus × ℝ |
        max 0 (⨅ i : ℕ, SL.H q.1 (-((i : ℤ) + 1))) ≠ 0 }) = 0 := by
      rw [show { q : LiftState Torus × ℝ | max 0 (⨅ i : ℕ, SL.H q.1 (-((i : ℤ) + 1))) ≠ 0 } =
          { x : LiftState Torus | max 0 (⨅ i : ℕ, SL.H x (-((i : ℤ) + 1))) ≠ 0 } ×ˢ univ from by
          ext q; simp,
        Measure.prod_prod, ae_iff.mp (ae_secWm_eq_zero SD SL), zero_mul]
    have hsymm : μP (symmDiff (⋃ j : ℕ, R j) { q | 0 < q.2 ∧ q.2 < pairWidthBwd (SL.H q.1) J }) = 0 := by
      refine measure_mono_null ?_ (measure_union_null (measure_union_null hnull_tie hnull_wm)
        (hnull_eq (fun x => pairWidthBwd (SL.H x) J) (measurable_pairWidthBwd SL J)))
      intro q hq
      by_cases htie : ∃ i : ℕ, q.2 = SL.H q.1 (-((i + 1 : ℕ) : ℤ))
      · exact Or.inl (Or.inl (mem_iUnion.mpr htie))
      · by_cases hwm : max 0 (⨅ i : ℕ, SL.H q.1 (-(i + 1 : ℤ))) ≠ 0
        · exact Or.inl (Or.inr hwm)
        · push Not at htie hwm
          right
          rcases hq with ⟨hmem, hnot⟩ | ⟨hmem, hnot⟩
          · obtain ⟨j, hj, i, hi0, hij, hiJ⟩ := mem_iUnion.mp hmem
            have hle : q.2 ≤ pairWidthBwd (SL.H q.1) J := by
              have hbdd : BddAbove (range fun n : ℕ =>
                  min ((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
                    (fun r => SL.H q.1 (-((r + 1 : ℕ) : ℤ))))
                    (SL.H q.1 (-((n + 1 : ℕ) : ℤ)) - J)) :=
                ⟨SL.H q.1 (-1), by
                  rintro _ ⟨n, rfl⟩
                  exact (min_le_left _ _).trans
                    (Finset.inf'_le (fun r => SL.H q.1 (-((r + 1 : ℕ) : ℤ)))
                      (Finset.mem_range.mpr (Nat.succ_pos n)))⟩
              refine le_trans ?_ ((le_ciSup hbdd (i - 1)).trans (le_max_right 0 _))
              refine le_min (Finset.le_inf' _ _ fun r hr => ?_) ?_
              · rw [Finset.mem_range] at hr; exact (hj.2.2.2 (r + 1) (by omega) (by omega)).le
              · rw [show (i - 1 + 1 : ℕ) = i by omega]; linarith
            exact le_antisymm hle (not_lt.mp fun hlt => hnot ⟨hj.2.1, hlt⟩)
          · exfalso; apply hnot
            obtain ⟨hu0, hult⟩ := hmem
            have hinf_le0 : (⨅ i : ℕ, SL.H q.1 (-(i + 1 : ℤ))) ≤ 0 := max_eq_left_iff.mp hwm
            have hex_neg : ∃ m : ℕ, SL.H q.1 (-((m + 1 : ℕ) : ℤ)) < q.2 := by
              by_contra hall; push Not at hall
              have hall' : ∀ i : ℕ, q.2 ≤ SL.H q.1 (-((i : ℤ) + 1)) := fun i => by
                simpa [Nat.cast_add, Nat.cast_one] using hall i
              linarith [le_ciInf hall']
            have hex_i : ∃ i : ℕ, q.2 < min ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
                (fun r => SL.H q.1 (-((r + 1 : ℕ) : ℤ)))) (SL.H q.1 (-((i + 1 : ℕ) : ℤ)) - J) := by
              have hsup : q.2 < ⨆ i : ℕ, min ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
                  (fun r => SL.H q.1 (-((r + 1 : ℕ) : ℤ)))) (SL.H q.1 (-((i + 1 : ℕ) : ℤ)) - J) := by
                rcases lt_max_iff.mp hult with h0 | hs
                · linarith
                · exact hs
              by_contra hall; push Not at hall
              have hbdd : BddAbove (range fun i : ℕ =>
                  min ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
                    (fun r => SL.H q.1 (-((r + 1 : ℕ) : ℤ)))) (SL.H q.1 (-((i + 1 : ℕ) : ℤ)) - J)) :=
                ⟨q.2, by rintro _ ⟨i, rfl⟩; exact hall i⟩
              exact not_lt_of_ge (ciSup_le hall) hsup
            obtain ⟨i, hi⟩ := hex_i
            classical
            let j₀ : ℕ := Nat.find hex_neg + 1
            have hj₀_lt : SL.H q.1 (-(j₀ : ℤ)) < q.2 := by
              simpa [j₀] using Nat.find_spec hex_neg
            have hj₀_min : ∀ r : ℕ, 0 < r → r < j₀ → q.2 < SL.H q.1 (-(r : ℤ)) := fun r hr0 hrj => by
              have hge : q.2 ≤ SL.H q.1 (-(((r - 1) + 1 : ℕ) : ℤ)) :=
                not_lt.mp (Nat.find_min hex_neg (by omega))
              rw [show r - 1 + 1 = r by omega] at hge
              exact lt_of_le_of_ne hge (by simpa [show r - 1 + 1 = r by omega] using htie (r - 1))
            have hij : i + 1 < j₀ := by
              by_contra hge; push Not at hge
              have hle_j : (Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
                    (fun r : ℕ => SL.H q.1 (-((r + 1 : ℕ) : ℤ))) ≤ SL.H q.1 (-(j₀ : ℤ)) := by
                have hle := Finset.inf'_le (f := fun r : ℕ => SL.H q.1 (-((r + 1 : ℕ) : ℤ)))
                  (Finset.mem_range.mpr (by omega : j₀ - 1 < i + 1))
                rwa [show j₀ - 1 + 1 = j₀ by omega] at hle
              linarith [lt_min_iff.mp hi]
            exact mem_iUnion.mpr ⟨j₀, ⟨by omega, hu0, hj₀_lt, hj₀_min⟩,
              i + 1, by omega, hij, by linarith [(lt_min_iff.mp hi).2]⟩
    exact measure_congr (ae_eq_set.mpr
      ⟨measure_mono_null (fun q ⟨⟨h1, h2⟩, h3⟩ => Or.inl ⟨h2, fun h => h3 ⟨h1, h⟩⟩) hsymm,
       measure_mono_null (fun q ⟨⟨h1, h2⟩, h3⟩ => Or.inr ⟨h2, fun h => h3 ⟨h1, h⟩⟩) hsymm⟩)
  refine ⟨hleft, hright, ?_⟩
  have hmap_univ : highPairMeas SL J univ = Measure.map (toRightEnd SL) (highPairMeas SL J) univ := by
    rw [Measure.map_apply (measurable_toRightEnd SL) MeasurableSet.univ, preimage_univ]
  rw [hmap_univ, hright, Measure.restrict_apply_univ]
  have hm_set : MeasurableSet { p : LiftState Torus × ℝ | 0 < p.2 ∧ p.2 < pairWidthBwd (SL.H p.1) J } :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_pairWidthBwd SL J).comp measurable_fst))
  rw [Measure.prod_apply hm_set]
  have hfib : ∀ x : LiftState Torus,
      (volume : Measure ℝ) (Prod.mk x ⁻¹' { p | 0 < p.2 ∧ p.2 < pairWidthBwd (SL.H p.1) J }) =
        ENNReal.ofReal (pairWidthBwd (SL.H x) J) := fun x => by
    have : Prod.mk x ⁻¹' { p : LiftState Torus × ℝ | 0 < p.2 ∧ p.2 < pairWidthBwd (SL.H p.1) J } =
        Ioo 0 (pairWidthBwd (SL.H x) J) := rfl
    rw [this, Real.volume_Ioo, sub_zero]
  rw [lintegral_congr hfib]
  have hH1_int : Integrable (fun x => SL.H x 1) SL.ν :=
    ((integrable_const (1 : ℝ)).add SL.integrable_H1_sq).mono' (SL.measurable_H 1).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|SL.H x 1| - 1), sq_abs (SL.H x 1)])
  have hHm1_int : Integrable (fun x => SL.H x (-1)) SL.ν := by
    have heq : (fun x => SL.H x (-1)) = fun x => -SL.H (liftShiftZ (-1) x) 1 := funext fun x => by
      rw [H_shiftZ SL (-1) 1 x, show (1 : ℤ) + -1 = 0 by omega, SL.H_zero, zero_sub, neg_neg]
    rw [heq]; exact ((liftShiftZ_mp SL (-1)).integrable_comp_of_integrable hH1_int).neg
  have hwb_int : Integrable (fun x => pairWidthBwd (SL.H x) J) SL.ν :=
    ((integrable_const 0).sup hHm1_int).mono' (measurable_pairWidthBwd SL J).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        exact pairWidthBwd_le_max_Hm1 (SL.H x) J)
  exact (ofReal_integral_eq_lintegral_ofReal hwb_int
    (Eventually.of_forall fun _ => le_max_left 0 _)).symm

/-! ## 3. Occupation Bound & Dyadic `(4/5)` Depth Lower Bound (`R04` Item 2) -/

/-- Uniform occupation bound (`R04` item 2): `∫ #{0 < i < j : H i - u ≤ R} dℳ ≤ R`. -/
theorem pairMeas_occupation_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {R : ℝ} (_hR : 0 ≤ R) :
    ∫⁻ p, ENNReal.ofReal
      (((Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter
        (fun i : ℕ => SL.H p.1 (i : ℤ) - p.2 ≤ R)).card : ℝ) ∂(pairMeas SL) ≤ ENNReal.ofReal R := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  let A (m : ℕ) : Set (LiftState Torus × ℝ) :=
    { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ 0 < m ∧ m < pairLag (SL.H p.1) p.2 ∧
      SL.H p.1 (m : ℤ) - p.2 ≤ R }
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m =>
    (measurableSet_le measurable_const (measurable_pairLag SL)).inter
      ((MeasurableSet.const (0 < m)).inter
        ((measurableSet_lt measurable_const (measurable_pairLag SL)).inter
          (measurableSet_le (((SL.measurable_H (m : ℤ)).comp measurable_fst).sub measurable_snd)
            measurable_const)))
  have hcard : ∀ p : LiftState Torus × ℝ, 2 ≤ pairLag (SL.H p.1) p.2 →
      ENNReal.ofReal (((Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter
        (fun i : ℕ => SL.H p.1 (i : ℤ) - p.2 ≤ R)).card : ℝ) =
        ∑' m : ℕ, (A m).indicator (fun _ => (1 : ℝ≥0∞)) p := fun p hlag => by
    rw [tsum_eq_sum (s := Finset.Ioo 0 (pairLag (SL.H p.1) p.2)) fun m hm => by
      apply Set.indicator_of_notMem; rintro ⟨_, h0, hlt, _⟩; exact hm (Finset.mem_Ioo.mpr ⟨h0, hlt⟩)]
    have hfilt := Finset.sum_filter_of_ne (s := Finset.Ioo 0 (pairLag (SL.H p.1) p.2))
      (p := fun m : ℕ => SL.H p.1 (m : ℤ) - p.2 ≤ R)
      (f := fun m => (A m).indicator (fun _ => (1 : ℝ≥0∞)) p) fun m _ hne => by
        by_contra hnot; exact hne (Set.indicator_of_notMem (fun (h : p ∈ A m) => hnot h.2.2.2) _)
    have hsum1 : ∑ m ∈ (Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter
        (fun i : ℕ => SL.H p.1 (i : ℤ) - p.2 ≤ R), (A m).indicator (fun _ => (1 : ℝ≥0∞)) p =
        ∑ _m ∈ (Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter
          (fun i : ℕ => SL.H p.1 (i : ℤ) - p.2 ≤ R), (1 : ℝ≥0∞) :=
      Finset.sum_congr rfl fun m hm => by
        rw [Finset.mem_filter, Finset.mem_Ioo] at hm
        exact Set.indicator_of_mem (s := A m) ⟨hlag, hm.1.1, hm.1.2, hm.2⟩ (fun _ => (1 : ℝ≥0∞))
    rw [← hfilt, hsum1, Finset.sum_const, nsmul_eq_mul, mul_one, ENNReal.ofReal_natCast]
  have hpair_meas : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 } :=
    measurableSet_le measurable_const (measurable_pairLag SL)
  rw [pairMeas, lintegral_congr_ae ((ae_restrict_mem hpair_meas).mono hcard),
    lintegral_tsum fun m => (measurable_const.indicator (hA_meas m)).aemeasurable]
  have hterm_eq : ∀ m : ℕ, ∫⁻ p, (A m).indicator (fun _ => (1 : ℝ≥0∞)) p ∂(μP.restrict { p | 2 ≤ pairLag (SL.H p.1) p.2 }) =
      μP (A m) := fun m => by
    rw [lintegral_indicator (hA_meas m), lintegral_one, Measure.restrict_apply_univ,
      Measure.restrict_apply (hA_meas m), inter_eq_left.mpr fun p (h : p ∈ A m) => h.1]
  rw [tsum_congr hterm_eq]
  let B (m : ℕ) : Set (LiftState Torus × ℝ) :=
    reroot SL (-(m : ℤ)) ⁻¹' (A m)
  have hB_meas : ∀ m : ℕ, MeasurableSet (B m) := fun m =>
    (hA_meas m).preimage (measurable_reroot SL (-(m : ℤ)))
  have hB_eq : ∀ m : ℕ, μP (A m) = μP (B m) := fun m =>
    ((reroot_mp SL (-(m : ℤ))).measure_preimage (hA_meas m).nullMeasurableSet).symm
  rw [tsum_congr hB_eq]
  have hB_disj : Pairwise fun m₁ m₂ => Disjoint (B m₁) (B m₂) := fun m₁ m₂ hne => Set.disjoint_left.mpr fun q h1 h2 => by
    have hp1 := isFinitePair_pairLag h1.1
    have hp2 := isFinitePair_pairLag h2.1
    have hlt1 : SL.H q.1 (-(m₁ : ℤ)) < q.2 := by
      have := hp1.2.1; dsimp only [reroot] at this; linarith
    have hlt2 : SL.H q.1 (-(m₂ : ℤ)) < q.2 := by
      have := hp2.2.1; dsimp only [reroot] at this; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hp2.2.2.2 (m₂ - m₁) (by omega) (by have := h2.2.2.1; omega)
      dsimp only [reroot] at this
      rw [H_shiftZ, show ((m₂ - m₁ : ℕ) : ℤ) + -(m₂ : ℤ) = -(m₁ : ℤ) by omega] at this
      linarith
    · have := hp1.2.2.2 (m₁ - m₂) (by omega) (by have := h1.2.2.1; omega)
      dsimp only [reroot] at this
      rw [H_shiftZ, show ((m₁ - m₂ : ℕ) : ℤ) + -(m₁ : ℤ) = -(m₂ : ℤ) by omega] at this
      linarith
  rw [← measure_iUnion hB_disj hB_meas]
  refine (measure_mono (t := (univ : Set (LiftState Torus)) ×ˢ Ico (-R) 0)
      (iUnion_subset fun m q hq => ?_)).trans ?_
  · refine ⟨trivial, ?_, ?_⟩
    · have h := hq.2.2.2; dsimp only [reroot] at h
      rw [H_shiftZ, add_neg_cancel, SL.H_zero] at h; linarith
    · have h := (isFinitePair_pairLag hq.1).2.2.2 m hq.2.1 hq.2.2.1
      dsimp only [reroot] at h
      rw [H_shiftZ, add_neg_cancel, SL.H_zero] at h; linarith
  · rw [Measure.prod_prod, measure_univ, one_mul, Real.volume_Ico, sub_neg_eq_add, zero_add]

/-- Dyadic block-rerooting `(4/5)` depth bound (`R04` L110, `R12` L68): for every `q ≥ 1`,
`ℳ(∃ i, q ≤ i ∧ i + q ≤ j ∧ Δ_i ≤ q^{4/5}) ≤ q^{-1/5}`. -/
theorem pairMeas_depth_block_bad_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {q : ℕ} (hq : 1 ≤ q) :
    pairMeas SL { p | ∃ i : ℕ, q ≤ i ∧ i + q ≤ pairLag (SL.H p.1) p.2 ∧
      SL.H p.1 (i : ℤ) - p.2 ≤ (q : ℝ) ^ (4 / 5 : ℝ) } ≤
        ENNReal.ofReal ((q : ℝ) ^ (-(1 / 5 : ℝ))) := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  let Rq : ℝ := (q : ℝ) ^ (4 / 5 : ℝ)
  have hRq_nn : 0 ≤ Rq := Real.rpow_nonneg (Nat.cast_nonneg q) _
  let Bad : Set (LiftState Torus × ℝ) :=
    { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ ∃ i : ℕ, q ≤ i ∧ i + q ≤ pairLag (SL.H p.1) p.2 ∧
      SL.H p.1 (i : ℤ) - p.2 ≤ Rq }
  let firstBad (p : LiftState Torus × ℝ) : ℕ := by
    classical
    exact if h : ∃ i : ℕ, q ≤ i ∧ i + q ≤ pairLag (SL.H p.1) p.2 ∧
        SL.H p.1 (i : ℤ) - p.2 ≤ Rq then Nat.find h else 0
  have hBad_meas : MeasurableSet Bad := by
    have h1 : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 } :=
      measurableSet_le measurable_const (measurable_pairLag SL)
    have h2 : MeasurableSet { p : LiftState Torus × ℝ |
        ∃ i : ℕ, q ≤ i ∧ i + q ≤ pairLag (SL.H p.1) p.2 ∧ SL.H p.1 (i : ℤ) - p.2 ≤ Rq } := by
      have heq : { p : LiftState Torus × ℝ | ∃ i : ℕ, q ≤ i ∧ i + q ≤ pairLag (SL.H p.1) p.2 ∧
          SL.H p.1 (i : ℤ) - p.2 ≤ Rq } =
          ⋃ i : ℕ, { _p | q ≤ i } ∩ ({ p | i + q ≤ pairLag (SL.H p.1) p.2 } ∩
            { p | SL.H p.1 (i : ℤ) - p.2 ≤ Rq }) := by ext p; simp
      rw [heq]
      exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter
        ((measurableSet_le measurable_const (measurable_pairLag SL)).inter
          (measurableSet_le (((SL.measurable_H (i : ℤ)).comp measurable_fst).sub measurable_snd)
            measurable_const))
    exact h1.inter h2
  let Piece (r m : ℕ) : Set (LiftState Torus × ℝ) :=
    Bad ∩ { p | firstBad p = m + r }
  have hPiece_meas : ∀ r m : ℕ, MeasurableSet (Piece r m) := fun r m => by
    let Q (i : ℕ) : Set (LiftState Torus × ℝ) :=
      { p | q ≤ i ∧ i + q ≤ pairLag (SL.H p.1) p.2 ∧ SL.H p.1 (i : ℤ) - p.2 ≤ Rq }
    have hQ_meas : ∀ i : ℕ, MeasurableSet (Q i) := fun i =>
      (MeasurableSet.const _).inter ((measurableSet_le measurable_const (measurable_pairLag SL)).inter
        (measurableSet_le (((SL.measurable_H (i : ℤ)).comp measurable_fst).sub measurable_snd)
          measurable_const))
    have heq : Piece r m = Bad ∩ Q (m + r) ∩ (⋂ i ∈ Finset.range (m + r), (Q i)ᶜ) := by
      ext p; simp only [Piece, mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_compl_iff]
      constructor
      · rintro ⟨hp, hfb⟩
        classical unfold firstBad at hfb; simp only [hp.2, ↓reduceDIte] at hfb
        refine ⟨⟨hp, hfb ▸ Nat.find_spec hp.2⟩, fun i hi => ?_⟩
        exact Nat.find_min hp.2 (hfb.symm ▸ hi)
      · rintro ⟨⟨hp, hmr⟩, hmin⟩
        classical refine ⟨hp, ?_⟩; unfold firstBad; simp only [hp.2, ↓reduceDIte]
        exact le_antisymm (Nat.find_min' hp.2 hmr) (not_lt.mp fun hlt => hmin _ hlt (Nat.find_spec hp.2))
    rw [heq]
    exact (hBad_meas.inter (hQ_meas (m + r))).inter
      (Finset.measurableSet_biInter _ fun i _ => (hQ_meas i).compl)
  let Img (r m : ℕ) : Set (LiftState Torus × ℝ) := reroot SL (-(m : ℤ)) ⁻¹' Piece r m
  have hImg_meas : ∀ r m : ℕ, MeasurableSet (Img r m) := fun r m =>
    (hPiece_meas r m).preimage (measurable_reroot SL (-(m : ℤ)))
  have hfirstBad_spec : ∀ p : LiftState Torus × ℝ,
      (∃ i : ℕ, q ≤ i ∧ i + q ≤ pairLag (SL.H p.1) p.2 ∧ SL.H p.1 (i : ℤ) - p.2 ≤ Rq) →
      (q ≤ firstBad p ∧ firstBad p + q ≤ pairLag (SL.H p.1) p.2 ∧
        SL.H p.1 (firstBad p : ℤ) - p.2 ≤ Rq) ∧
      ∀ i < firstBad p, ¬ (q ≤ i ∧ i + q ≤ pairLag (SL.H p.1) p.2 ∧ SL.H p.1 (i : ℤ) - p.2 ≤ Rq) := by
    intro p hp; classical
    dsimp only [firstBad]; simp only [hp, ↓reduceDIte]
    exact ⟨Nat.find_spec hp, fun i hi => Nat.find_min hp hi⟩
  have hImg_disj : Pairwise fun rm₁ rm₂ : Fin q × ℕ => Disjoint (Img rm₁.1.val rm₁.2) (Img rm₂.1.val rm₂.2) := by
    rintro ⟨⟨r₁, hr₁⟩, m₁⟩ ⟨⟨r₂, hr₂⟩, m₂⟩ hne
    refine Set.disjoint_left.mpr fun y h1 h2 => hne ?_
    dsimp only [Img, Piece, mem_preimage, mem_inter_iff, mem_ofPred_eq] at h1 h2
    have hs1 := (hfirstBad_spec _ h1.1.2).1
    have hs2 := (hfirstBad_spec _ h2.1.2).1
    have hfb1 : firstBad (reroot SL (-(m₁ : ℤ)) y) = m₁ + r₁ := h1.2
    have hfb2 : firstBad (reroot SL (-(m₂ : ℤ)) y) = m₂ + r₂ := h2.2
    have hm1_pos : 1 ≤ m₁ := by omega
    have hm2_pos : 1 ≤ m₂ := by omega
    have hm_eq : m₁ = m₂ := by
      have hp1 := isFinitePair_pairLag h1.1.1
      have hp2 := isFinitePair_pairLag h2.1.1
      have hlt1 : SL.H y.1 (-(m₁ : ℤ)) < y.2 := by
        have := hp1.2.1; dsimp only [reroot] at this; linarith
      have hlt2 : SL.H y.1 (-(m₂ : ℤ)) < y.2 := by
        have := hp2.2.1; dsimp only [reroot] at this; linarith
      have h1_lt : m₁ < pairLag (SL.H (reroot SL (-(m₁ : ℤ)) y).1) (reroot SL (-(m₁ : ℤ)) y).2 := by omega
      have h2_lt : m₂ < pairLag (SL.H (reroot SL (-(m₂ : ℤ)) y).1) (reroot SL (-(m₂ : ℤ)) y).2 := by omega
      by_contra hne_m
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · have := hp2.2.2.2 (m₂ - m₁) (by omega) (by omega)
        dsimp only [reroot] at this
        rw [H_shiftZ, show ((m₂ - m₁ : ℕ) : ℤ) + -(m₂ : ℤ) = -(m₁ : ℤ) by omega] at this
        linarith
      · have := hp1.2.2.2 (m₁ - m₂) (by omega) (by omega)
        dsimp only [reroot] at this
        rw [H_shiftZ, show ((m₁ - m₂ : ℕ) : ℤ) + -(m₁ : ℤ) = -(m₂ : ℤ) by omega] at this
        linarith
    subst hm_eq
    have hr_eq : r₁ = r₂ := by omega
    exact Prod.ext (Fin.ext hr_eq) rfl
  let Mq (x : LiftState Torus) : ℝ :=
    (Finset.range q).inf' (Finset.nonempty_range_iff.mpr (by omega)) (fun s => SL.H x (s : ℤ))
  have hImg_sub : (⋃ rm : Fin q × ℕ, Img rm.1.val rm.2) ⊆
      { y : LiftState Torus × ℝ | Mq y.1 - Rq ≤ y.2 ∧ y.2 < Mq y.1 } := by
    refine iUnion_subset fun rm => ?_
    rcases rm with ⟨⟨r, hr⟩, m⟩
    intro y hy
    dsimp only [Img, Piece, mem_preimage, mem_inter_iff, mem_ofPred_eq] at hy
    have hspec := (hfirstBad_spec _ hy.1.2).1
    have hfb : firstBad (reroot SL (-(m : ℤ)) y) = m + r := hy.2
    rw [hfb] at hspec
    have hp := isFinitePair_pairLag hy.1.1
    refine ⟨?_, ?_⟩
    · have hle_r : Mq y.1 ≤ SL.H y.1 (r : ℤ) :=
        Finset.inf'_le (f := fun s : ℕ => SL.H y.1 (s : ℤ)) (Finset.mem_range.mpr hr)
      have hdiff := hspec.2.2; dsimp only [reroot] at hdiff
      rw [H_shiftZ, show ((m + r : ℕ) : ℤ) + -(m : ℤ) = (r : ℤ) by omega] at hdiff
      linarith
    · rw [show Mq y.1 = (Finset.range q).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun s => SL.H y.1 (s : ℤ)) from rfl]
      rw [Finset.lt_inf'_iff]
      intro s hs; rw [Finset.mem_range] at hs
      have hms := hp.2.2.2 (m + s) (by omega) (by omega)
      dsimp only [reroot] at hms
      rw [H_shiftZ, show ((m + s : ℕ) : ℤ) + -(m : ℤ) = (s : ℤ) by omega] at hms
      linarith
  have hsum_eq : ∀ r : Fin q, μP Bad = ∑' m : ℕ, μP (Img r.val m) := fun r => by
    have hcov : Bad = ⋃ m : ℕ, Piece r.val m := by
      ext p; simp only [Piece, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun hp => ?_, fun ⟨_, hp, _⟩ => hp⟩
      have hspec := (hfirstBad_spec p hp.2).1
      refine ⟨firstBad p - r.val, hp, by omega⟩
    have hdisj_m : Pairwise fun m₁ m₂ : ℕ => Disjoint (Piece r.val m₁) (Piece r.val m₂) := fun m₁ m₂ hne =>
      Set.disjoint_left.mpr fun p h1 h2 => by
        have h1' : firstBad p = m₁ + r.val := h1.2
        have h2' : firstBad p = m₂ + r.val := h2.2
        omega
    rw [hcov, measure_iUnion hdisj_m (fun m => hPiece_meas r.val m)]
    refine tsum_congr fun m =>
      ((reroot_mp SL (-(m : ℤ))).measure_preimage (hPiece_meas r.val m).nullMeasurableSet).symm
  have htot : (q : ℝ≥0∞) * μP Bad ≤ ENNReal.ofReal Rq := by
    have hLHS : (q : ℝ≥0∞) * μP Bad = ∑' rm : Fin q × ℕ, μP (Img rm.1.val rm.2) := by
      rw [ENNReal.tsum_prod', tsum_fintype (L := SummationFilter.unconditional _)]
      simp_rw [← hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hLHS, ← measure_iUnion hImg_disj (fun rm => hImg_meas rm.1.val rm.2)]
    have hm_t : MeasurableSet { y : LiftState Torus × ℝ | Mq y.1 - Rq ≤ y.2 ∧ y.2 < Mq y.1 } :=
      (measurableSet_le ((measurable_finset_inf' (Finset.nonempty_range_iff.mpr (by omega)) fun s _ =>
        (SL.measurable_H (s : ℤ)).comp measurable_fst).sub measurable_const) measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_finset_inf' (Finset.nonempty_range_iff.mpr (by omega)) fun s _ =>
          (SL.measurable_H (s : ℤ)).comp measurable_fst))
    refine (measure_mono hImg_sub).trans ?_
    rw [Measure.prod_apply hm_t]
    have hfib : ∀ x : LiftState Torus,
        (volume : Measure ℝ) (Prod.mk x ⁻¹' { y | Mq y.1 - Rq ≤ y.2 ∧ y.2 < Mq y.1 }) =
          ENNReal.ofReal Rq := fun x => by
      have : Prod.mk x ⁻¹' { y : LiftState Torus × ℝ | Mq y.1 - Rq ≤ y.2 ∧ y.2 < Mq y.1 } =
          Ico (Mq x - Rq) (Mq x) := rfl
      rw [this, Real.volume_Ico, sub_sub_cancel]
    simp_rw [hfib]; rw [lintegral_const, measure_univ, mul_one]
  have hpair_eq : pairMeas SL { p | ∃ i : ℕ, q ≤ i ∧ i + q ≤ pairLag (SL.H p.1) p.2 ∧
      SL.H p.1 (i : ℤ) - p.2 ≤ Rq } = μP Bad := by
    rw [pairMeas, Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag SL))]
    congr 1; ext p; simp [Bad, and_comm]
  rw [hpair_eq]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : μP Bad ≤ ENNReal.ofReal Rq / (q : ℝ≥0∞) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      (Or.inl (ENNReal.natCast_ne_top q))).mpr (by rwa [mul_comm])
  refine hdiv.trans_eq ?_
  rw [show (q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) from (ENNReal.ofReal_natCast q).symm,
    ← ENNReal.ofReal_div_of_pos hq_pos]
  congr 1
  dsimp only [Rq]
  rw [div_eq_mul_inv, ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hq_pos]
  norm_num

/-! ## 4. Cauchy–Schwarz End Domination & Uniform Stage-Independent Tightness -/


end SmallParameterStandardMap.TwoPeak.R18
