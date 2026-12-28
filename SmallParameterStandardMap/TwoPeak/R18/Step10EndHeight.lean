module

public import SmallParameterStandardMap.TwoPeak.R18.Step10EndAC

@[expose] public section

/-!
# R18 Step 10. Real height invariance in the trimmed valley coupling

Translating the offset by a fixed nonnegative real number costs at most one boundary
strip per valley. Along each side the new endpoint is obtained by the first additional
drop below the translated level. This stopping date stabilizes in the coupling, since
the limiting path escapes in the outward direction and has no tie at that level.
The two endpoint records therefore retain their joint law after recentering.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal Topology

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
  {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
  {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
  {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
  {Ω : Type} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]

private def addOffset (r : ℝ) (p : LiftState Torus × ℝ) : LiftState Torus × ℝ :=
  (p.1, p.2 + r)

private lemma measurable_addOffset (r : ℝ) : Measurable (addOffset r) :=
  measurable_fst.prodMk (measurable_snd.add measurable_const)

private lemma AsymptoticMainArraySeq.domAct_meas (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) :
    MeasurableSet (A.domAct n) := by
  let SL := L.SL (S.sub' (A.sub₀ n))
  let SD := SD_all (S.sub' (A.sub₀ n))
  let β := A.β_seq (A.sub₀ n)
  have hSel : MeasurableSet (A.valSel n) :=
    measurableSet_r15ValleySelection SD SL (A.hBm n) (A.hGDm n) _ _ _ _ _ _ _ _
  exact MeasurableSet.iUnion fun idx => MeasurableSet.iUnion fun _ =>
    ((measurableSet_r15TagSlice SL β hSel _ (A.J n) idx.2.1).inter
      ((measurable_r15TileIdx F _ β (1 / 128) _ idx.2.1) (measurableSet_singleton idx.2.2))).prod
      (measurableSet_r15TagTrimIoo _ _)

/-- An active interval is the entire trimmed interval of that valley. -/
private lemma AsymptoticMainArraySeq.domAct_fiber (A : AsymptoticMainArraySeq L SD_all S)
    (n : ℕ) {p : LiftState Torus × ℝ} (hp : p ∈ A.domAct n) :
    let SL := L.SL (S.sub' (A.sub₀ n))
    p.1 ∈ A.valSel n ∧ p ∈ TrimmedOffsetDom SL ∧
      ∀ t : ℝ, (p.1, t) ∈ TrimmedOffsetDom SL → (p.1, t) ∈ A.domAct n := by
  intro SL
  obtain ⟨idx, hp⟩ := mem_iUnion.mp hp
  obtain ⟨hi, hx, ht⟩ := mem_iUnion.mp hp
  have hiff := r15TagTrimIoo_iff_trimmedOffsetDom SL hx.1.1.2.1 hx.1.2
  exact ⟨hx.1.1.1, (hiff _).mpr ht, fun t ht' =>
    mem_iUnion.mpr ⟨idx, mem_iUnion.mpr ⟨hi, hx, (hiff t).mp ht'⟩⟩⟩

/-- The mass lost at the upper endpoints of the offset intervals is at most the
strip width times the mass of valleys of rise at least the cutoff. -/
private lemma AsymptoticMainArraySeq.trimLaw_addOffset_le (A : AsymptoticMainArraySeq L SD_all S)
    (n : ℕ) [IsProbabilityMeasure (A.trimLaw n)] {r δ : ℝ} (hr : 0 ≤ r)
    (hδ : 0 < δ) (hZ : δ ≤ (A.Zact n).toReal)
    {B : Set (LiftState Torus × ℝ)} (hB : MeasurableSet B) :
    (A.trimLaw n (addOffset r ⁻¹' B)).toReal ≤ (A.trimLaw n B).toReal +
      δ⁻¹ * (r * ((5 + 24 * L.C₂) / S.D_seq (A.sub₀ n))) := by
  let SL := L.SL (S.sub' (A.sub₀ n))
  let D := S.D_seq (A.sub₀ n)
  let μ := SL.ν.prod (volume : Measure ℝ)
  let U := A.domAct n
  have _ := SL.isProb
  have hD : 0 < D := zero_lt_one.trans_le (A.hD1 n)
  have hU : MeasurableSet U := A.domAct_meas n
  have hsh : MeasurePreserving (addOffset r) μ μ :=
    (MeasurePreserving.id SL.ν).prod ⟨measurable_add_const r, map_add_right_eq_self volume r⟩
  let T := U \ (addOffset r ⁻¹' U)
  let V := { x | ENNReal.ofReal D ≤ valleySmallerRise (SL.H x) x.2.2 }
  have hV : MeasurableSet V := measurableSet_le measurable_const (measurable_valleySmallerRise SL)
  have hT : μ T ≤ ENNReal.ofReal r * ENNReal.ofReal ((5 + 24 * L.C₂) / D) := by
    rw [show μ = SL.ν.prod volume from rfl, Measure.prod_apply (hU.diff (hU.preimage hsh.measurable))]
    have hs : ∀ x, volume (Prod.mk x ⁻¹' T) ≤ V.indicator (fun _ => ENNReal.ofReal r) x := by
      intro x
      by_cases hx : x ∈ V
      · rw [indicator_of_mem hx]
        let b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
        let b' := lowerBinEdge b₀ - (1 / 32 : ℝ) * dyadicBand b₀
        have hsub : Prod.mk x ⁻¹' T ⊆ Ico (b' - r) b' := by
          rintro t ⟨ht, hnot⟩
          obtain ⟨_, ⟨hl, hu⟩, hall⟩ := A.domAct_fiber n ht
          refine ⟨?_, hu⟩
          by_contra! hlt
          exact hnot (hall (t + r) ⟨hl.trans_le (le_add_of_nonneg_right hr), by
            change t + r < b'; linarith⟩)
        exact (measure_mono hsub).trans_eq (by rw [Real.volume_Ico, sub_sub_cancel])
      · rw [indicator_of_notMem hx]
        have h0 : Prod.mk x ⁻¹' T = ∅ :=
          eq_empty_of_forall_notMem fun _ h => hx (A.hDom_sub n h.1).1.le
        rw [h0, measure_empty]
    refine (lintegral_mono hs).trans ?_
    rw [lintegral_indicator hV, lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_mul_right (nu_valleyRise_gt_le SL L.hC₂_pos hD) _
  have h1 : μ ((addOffset r ⁻¹' B) ∩ U) ≤
      μ (B ∩ U) + ENNReal.ofReal r * ENNReal.ofReal ((5 + 24 * L.C₂) / D) := by
    have hsub : (addOffset r ⁻¹' B) ∩ U ⊆ (addOffset r ⁻¹' (B ∩ U)) ∪ T := by
      rintro p ⟨hp, hu⟩
      by_cases h : addOffset r p ∈ U
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hu, h⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hsh.measure_preimage (hB.inter hU).nullMeasurableSet]
    exact add_le_add le_rfl hT
  have hZ0 : A.Zact n ≠ 0 := ENNReal.toReal_pos_iff.mp (hδ.trans_le hZ) |>.1.ne'
  have h2 : A.trimLaw n (addOffset r ⁻¹' B) ≤ A.trimLaw n B +
      (A.Zact n)⁻¹ * (ENNReal.ofReal r * ENNReal.ofReal ((5 + 24 * L.C₂) / D)) := by
    unfold AsymptoticMainArraySeq.trimLaw
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.restrict_apply (hB.preimage hsh.measurable), Measure.restrict_apply hB, ← mul_add]
    exact mul_le_mul_right h1 _
  have hfin := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hZ0)
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := r)) (ENNReal.ofReal_ne_top (r := (5 + 24 * L.C₂) / D)))
  have hpos : 0 ≤ (5 + 24 * L.C₂) / D := div_nonneg (by linarith [L.hC₂_pos]) hD.le
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hfin⟩) h2
  rw [ENNReal.toReal_add (measure_ne_top _ _) hfin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hpos] at h3
  exact h3.trans (add_le_add_right (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hZ) (mul_nonneg hr hpos)) _)

/-- Record a side directly from its drop date in the original valley. This also
makes sense when the translated offset lies outside the trimmed interval. -/
private def valleySideRec {k C₂ : ℝ} (SL : SectionStationaryLift h_mult b C F C₂ k)
    (d : ℤ) (p : LiftState Torus × ℝ) : KLimPath × I1 :=
  let j := d * (firstDropSide (SL.H p.1) d p.2 : ℤ)
  (liftToKLim h_mult F k (liftShiftZ j p.1), squashToI1 (-p.2 - SL.H p.1 j))

private lemma measurable_valleySideRec {k C₂ : ℝ} (SL : SectionStationaryLift h_mult b C F C₂ k)
    (d : ℤ) : Measurable (valleySideRec SL d) :=
  measurable_of_nat_partition (measurable_firstDropSide SL d)
    (fun m p => (liftToKLim h_mult F k (liftShiftZ (d * m) p.1),
      squashToI1 (-p.2 - SL.H p.1 (d * m)))) fun _ =>
    ((measurable_liftToKLim h_mult F k).comp ((measurable_liftShiftZ _).comp measurable_fst)).prodMk
      (continuous_squashToI1.measurable.comp
        (measurable_snd.neg.sub ((SL.measurable_H _).comp measurable_fst)))

private lemma firstDrop_positive_of_le {H : ℤ → ℝ} {d : ℤ} {x y : ℝ} (hxy : x ≤ y)
    (hy : 1 ≤ firstDropSide H d y) : 1 ≤ firstDropSide H d x := by
  unfold firstDropSide at hy ⊢
  split at hy
  · rename_i h
    obtain ⟨i, hi⟩ := h
    have hex : ∃ i : ℕ, H (d * ((i + 1 : ℕ) : ℤ)) < -x := ⟨i, hi.trans_le (neg_le_neg hxy)⟩
    rw [dite_eq_left hex]
    omega
  · omega

/-- The auxiliary offset above the trimmed interval certifies finiteness of both
drops. Consequently the two separate side records agree with the pair record. -/
private lemma AsymptoticMainArraySeq.ae_valleySideRec (A : AsymptoticMainArraySeq L SD_all S)
    (n : ℕ) :
    let SL := L.SL (S.sub' (A.sub₀ n))
    let k := ks (L.sub (S.sub' (A.sub₀ n)))
    ∀ᵐ p ∂A.trimLaw n, lowerPairFinite SL p ∧
      (∀ j : ℤ, IsConsistentSectionOrbit F k (liftShiftZ j p.1).1
        (SL.H (liftShiftZ j p.1)) (liftShiftZ j p.1).2.1) ∧
      stageEndRec L (S.sub' ∘ A.sub₀) n (lowerPairMap SL p) =
        (valleySideRec SL (-1) p, valleySideRec SL 1 p) := by
  intro SL k
  have hAC : A.trimLaw n ≪ SL.ν.prod (volume : Measure ℝ) :=
    Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have hcons : ∀ᵐ p ∂A.trimLaw n, ∀ j : ℤ, IsConsistentSectionOrbit F k (liftShiftZ j p.1).1
      (SL.H (liftShiftZ j p.1)) (liftShiftZ j p.1).2.1 := by
    have hbase : ∀ᵐ x ∂SL.ν, IsConsistentSectionOrbit F k x.1 (SL.H x) x.2.1 :=
      SL.ae_consistent.mono fun _ h => h.2.1
    exact ae_all_iff.mpr fun j => hAC.ae_le
      ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae
        ((liftShiftZ_mp SL j).quasiMeasurePreserving.ae hbase))
  have hno : ∀ᵐ p ∂A.trimLaw n, ∀ t : ℤ, SL.H p.1 t ≠ -p.2 := by
    refine hAC.ae_le (show ∀ᵐ p ∂SL.ν.prod (volume : Measure ℝ),
      ∀ t : ℤ, SL.H p.1 t ≠ -p.2 from ?_)
    rw [ae_iff]
    simpa only [not_forall, not_not] using (prod_null_tie_and_inj SL).2.2.2
  have hdom : ∀ᵐ p ∂A.trimLaw n, p ∈ A.domAct n :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (A.domAct_meas n))
  filter_upwards [hcons, hno, hdom] with p hc hn hp
  obtain ⟨hx, htrim, _⟩ := A.domAct_fiber n hp
  obtain ⟨_, hrise, htop, _, _, _, _, haux, _⟩ := hx.1
  obtain ⟨t, ht, _, hgood⟩ := nonempty_of_measure_ne_zero haux.ne'
  let b₀ := (valleySmallerRise (SL.H p.1) p.1.2.2).toReal
  have hb : 1 ≤ b₀ := by
    have h := ENNReal.toReal_strict_mono htop.ne hrise
    rw [ENNReal.toReal_ofReal ((show (0 : ℝ) ≤ 100 by norm_num).trans (le_max_right _ _))] at h
    exact (A.hD1 n).trans ((le_max_left _ _).trans h.le)
  have hpt : p.2 ≤ t := by
    change (1 - 3 / 25600 : ℝ) * b₀ < t at ht
    have hu : p.2 < lowerBinEdge b₀ - (1 / 32 : ℝ) * dyadicBand b₀ := htrim.2
    linarith only [ht, hu, hb, (dyadicBand_spec hb).2.2.1, (lowerBinEdge_spec hb).2]
  have hf : lowerPairFinite SL p :=
    ⟨firstDrop_positive_of_le hpt hgood.1.1, firstDrop_positive_of_le hpt hgood.1.2⟩
  refine ⟨hf, hc, ?_⟩
  have hlag := (lowerPairMap_spec SL (zero_le_one.trans (A.hD1 n)) (A.hDom_sub n hp) hf hn).2.2.1
  have heq : toRightEnd SL (lowerPairMap SL p) =
      reroot SL (firstDropSide (SL.H p.1) 1 p.2 : ℤ) (p.1, -p.2) := by
    rw [toRightEnd, hlag, lowerPairMap]
    rw [reroot_add, Nat.cast_add, add_right_comm, add_neg_cancel, zero_add]
  change ((_, _), liftToKLim h_mult F k (toRightEnd SL (lowerPairMap SL p)).1,
    squashToI1 (toRightEnd SL (lowerPairMap SL p)).2) = _
  rw [heq]
  simp only [valleySideRec, one_mul, neg_one_mul, lowerPairMap, reroot, Function.comp_apply, k]

/-- After the first drop at offset `x`, continue in the same direction until the
first additional drop below `-(x+r)`. The additional distance can be zero. -/
private lemma firstDrop_add {H : ℤ → ℝ} {d : ℤ} {x r : ℝ} {k : ℕ}
    (hr : 0 ≤ r) (hfin : 1 ≤ firstDropSide H d x)
    (hk : H (d * (k : ℤ) + d * (firstDropSide H d x : ℤ)) < -(x + r))
    (hmin : ∀ i : ℕ, i < k → -(x + r) ≤ H (d * (i : ℤ) + d * (firstDropSide H d x : ℤ))) :
    firstDropSide H d (x + r) = k + firstDropSide H d x := by
  classical
  let l := firstDropSide H d x
  have hl : 1 ≤ l := hfin
  have hprev : ∀ i : ℕ, i + 1 < l → ¬ H (d * ((i + 1 : ℕ) : ℤ)) < -x := by
    intro i hi
    unfold l firstDropSide at hi
    split at hi
    · rename_i h
      exact Nat.find_min h (by omega)
    · omega
  have he : H (d * ((k + l - 1 + 1 : ℕ) : ℤ)) < -(x + r) := by
    rw [show k + l - 1 + 1 = k + l by omega, Nat.cast_add, mul_add]
    exact hk
  have hex : ∃ i : ℕ, H (d * ((i + 1 : ℕ) : ℤ)) < -(x + r) := ⟨_, he⟩
  have heq : Nat.find hex = k + l - 1 := by
    refine (Nat.find_eq_iff hex).mpr ⟨he, fun i hi => ?_⟩
    by_cases hi' : i + 1 < l
    · exact fun h => hprev i hi' (h.trans_le (neg_le_neg (le_add_of_nonneg_right hr)))
    · have hm := hmin (i + 1 - l) (by omega)
      have heq : d * ((i + 1 : ℕ) : ℤ) = d * ((i + 1 - l : ℕ) : ℤ) + d * (l : ℤ) := by
        rw [← mul_add]; congr 1; omega
      rw [heq]
      exact not_lt.mpr hm
  change firstDropSide H d (x + r) = k + l
  rw [firstDropSide, dite_eq_left hex, heq]
  omega

/-- Both paths tend to minus infinity in their outward time directions. -/
private lemma outward_tendsto_atBot {C₁ : ℝ} {e : EndRecSpace}
    (he : e ∈ GoodEndRecSet D_plus D_minus C₁ hC) :
    Tendsto (fun n : ℕ => limH D_plus D_minus C₁ e.1.1 (-(n : ℤ))) atTop atBot ∧
    Tendsto (fun n : ℕ => limH D_plus D_minus C₁ e.2.1 (n : ℤ)) atTop atBot := by
  obtain ⟨_, _, hL, hχL, hEL, _, hR, _, hχR, hYR, _⟩ := he
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  constructor
  · have hc : e.1.1 ∉ BadMix D_plus D_minus C₁ hC := by
      intro h
      apply h.2.2.2
      rcases hEL with h' | h' <;> rw [h'] <;> simp only [sl2Det2, Prod.fst_neg, Prod.snd_neg] <;> ring
    have hs : 0 < limSignedSpeed D_plus D_minus hC e.1.1 := by
      dsimp only [limSignedSpeed]
      rw [ite_eq_right _]
      · exact hχL
      · have hd := ((limSys D_plus D_minus hC).pos_chi_splitting hL.1 hχL).1
        rcases hEL with h' | h'
        · rwa [h']
        · rw [h']; simp only [sl2Det2, Prod.fst_neg, Prod.snd_neg] at hd ⊢
          intro h; apply hd; linarith
    refine (((goodLim_rates hC hL).1 hc).2.pos_mul_atBot hs
      (tendsto_neg_atTop_atBot.comp ht)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne'))
  · have hc : e.2.1 ∉ BadMix D_plus D_minus C₁ hC := by
      intro h
      apply h.2.2.1
      rcases hYR with h' | h' <;> rw [h'] <;> simp only [sl2Det2, Prod.fst_neg, Prod.snd_neg] <;> ring
    have hs : limSignedSpeed D_plus D_minus hC e.2.1 < 0 := by
      dsimp only [limSignedSpeed]
      rw [ite_eq_left _]
      · exact neg_lt_zero.mpr hχR
      · rcases hYR with h' | h' <;> rw [h'] <;> simp only [sl2Det2, Prod.fst_neg, Prod.snd_neg] <;> ring
    refine (((goodLim_rates hC hR).1 hc).1.neg_mul_atTop hs ht).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')

private def shiftValleySide (D_plus D_minus C₁ r : ℝ) (d : ℤ) (e : KLimPath × I1) :
    KLimPath × I1 :=
  let u := unsquashReal e.2
  let k := sInf { i : ℕ | limH D_plus D_minus C₁ e.1 (d * (i : ℤ)) < u - r }
  let j := d * (k : ℤ)
  (shiftKLimZ j e.1, squashToI1 (u - r - limH D_plus D_minus C₁ e.1 j))

private lemma measurable_shiftValleySide (D_plus D_minus C₁ r : ℝ) (d : ℤ) :
    Measurable (shiftValleySide D_plus D_minus C₁ r d) := by
  have hu : Measurable fun e : KLimPath × I1 => unsquashReal e.2 - r :=
    (measurable_unsquashReal.comp (measurable_subtypeVal.comp measurable_snd)).sub measurable_const
  have hk := measurable_firstBelow_gen
    (fun n => (measurable_limH D_plus D_minus C₁ (d * (n : ℤ))).comp measurable_fst) hu
  exact measurable_of_nat_partition hk (fun n e => (shiftKLimZ (d * (n : ℤ)) e.1,
    squashToI1 (unsquashReal e.2 - r - limH D_plus D_minus C₁ e.1 (d * (n : ℤ))))) fun _ =>
    ((measurable_shiftKLimZ _).comp measurable_fst).prodMk
      (continuous_squashToI1.measurable.comp
        (hu.sub ((measurable_limH D_plus D_minus C₁ _).comp measurable_fst)))

private def shiftValleyEnds (D_plus D_minus C₁ r : ℝ) (e : EndRecSpace) : EndRecSpace :=
  (shiftValleySide D_plus D_minus C₁ r (-1) e.1, shiftValleySide D_plus D_minus C₁ r 1 e.2)

private lemma measurable_shiftValleyEnds (D_plus D_minus C₁ r : ℝ) :
    Measurable (shiftValleyEnds D_plus D_minus C₁ r) :=
  (measurable_shiftValleySide _ _ _ _ _).prodMap (measurable_shiftValleySide _ _ _ _ _)

/-- On a convergent side record the additional drop distance eventually equals
the first below-threshold date computed on the limiting path. -/
private lemma valleySideRec_addOffset_tendsto
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {idx : ℕ → ℕ} (hidx : StrictMono idx)
    {p : ℕ → LiftState Torus × ℝ}
    (hcons : ∀ n, ∀ j : ℤ, IsConsistentSectionOrbit F (ks (L.sub (idx n)))
      (liftShiftZ j (p n).1).1 ((L.SL (idx n)).H (liftShiftZ j (p n).1)) (liftShiftZ j (p n).1).2.1)
    {r : ℝ} (hr : 0 ≤ r) (d : ℤ)
    (hf : ∀ n, 1 ≤ firstDropSide ((L.SL (idx n)).H (p n).1) d (p n).2)
    {e : KLimPath × I1} (hu : |(e.2 : ℝ)| < 1) (hg : e.1 ∈ GoodLim D_plus D_minus L.C₁ hC)
    (hcan : ∀ t : ℤ, (e.1 t).1.1 = sqFast (limX e.1 t))
    (hesc : Tendsto (fun i : ℕ => limH D_plus D_minus L.C₁ e.1 (d * (i : ℤ))) atTop atBot)
    (hnt : ∀ t : ℤ, limH D_plus D_minus L.C₁ e.1 t ≠ unsquashReal e.2 - r)
    (ht : Tendsto (fun n => valleySideRec (L.SL (idx n)) d (p n)) atTop (𝓝 e)) :
    Tendsto (fun n => valleySideRec (L.SL (idx n)) d (addOffset r (p n))) atTop
      (𝓝 (shiftValleySide D_plus D_minus L.C₁ r d e)) := by
  let SL n := L.SL (idx n)
  let j (n : ℕ) := d * (firstDropSide ((SL n).H (p n).1) d (p n).2 : ℤ)
  let x n := liftShiftZ (j n) (p n).1
  let u n := -(p n).2 - (SL n).H (p n).1 (j n)
  let U := unsquashReal e.2
  let H := limH D_plus D_minus L.C₁ e.1
  have hw : Tendsto (fun n => liftToKLim h_mult F (ks (L.sub (idx n))) (x n)) atTop (𝓝 e.1) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have hu' : Tendsto u atTop (𝓝 U) :=
    ((continuousAt_unsquashReal hu).tendsto.comp
      ((continuous_subtypeVal.comp continuous_snd).continuousAt.tendsto.comp ht)).congr
      fun n => unsquashReal_squashToI1 _
  have hm := (L.sub_mono.comp hidx).tendsto_atTop
  have hH : ∀ t : ℤ, Tendsto (fun n => (SL n).H (x n) t) atTop (𝓝 (H t)) :=
    stage_H_tendsto_limH hC (fun n => hks_pos _) (hks_lim.comp hm) (hDp_lim.comp hm)
      (hDm_lim.comp hm) (fun n => L.SD (idx n)) (fun n => hcons n (j n)) hg hcan hw
  have hrel (t : ℤ) : Tendsto (fun n => (SL n).H (p n).1 (t + j n) + ((p n).2 + r))
      atTop (𝓝 (H t - (U - r))) := by
    refine ((hH t).sub (hu'.sub_const r)).congr fun n => ?_
    dsimp only [u, x]
    rw [H_shiftZ]
    ring
  let T := { i : ℕ | H (d * (i : ℤ)) < U - r }
  let k := sInf T
  let a := d * (k : ℤ)
  have hT : T.Nonempty := (hesc.eventually_lt_atBot (U - r)).exists
  have hk : H a < U - r := Nat.sInf_mem hT
  have hevK : ∀ᶠ n in atTop, (SL n).H (p n).1 (a + j n) < -((p n).2 + r) :=
    ((hrel a).eventually (gt_mem_nhds (sub_neg.mpr hk))).mono fun _ h => lt_neg_iff_add_neg.mpr h
  have hevI : ∀ᶠ n in atTop, ∀ i ∈ Finset.range k,
      -((p n).2 + r) ≤ (SL n).H (p n).1 (d * (i : ℤ) + j n) := by
    refine (eventually_all_finset (Finset.range k)).mpr fun i hi => ?_
    have hle : U - r ≤ H (d * (i : ℤ)) :=
      not_lt.mp fun hi' => (Finset.mem_range.mp hi).not_ge (Nat.sInf_le (show i ∈ T from hi'))
    have hlt := lt_of_le_of_ne hle (hnt _).symm
    exact ((hrel _).eventually (lt_mem_nhds (sub_pos.mpr hlt))).mono fun _ h =>
      neg_le_iff_add_nonneg.mpr h.le
  have hfixed := ((continuous_shiftKLimZ a).continuousAt.tendsto.comp hw).prodMk_nhds
    (continuous_squashToI1.continuousAt.tendsto.comp ((hu'.sub_const r).sub (hH a)))
  refine hfixed.congr' ?_
  filter_upwards [hevK, hevI] with n hn hi
  have hd := firstDrop_add hr (hf n) hn (fun i his => hi i (Finset.mem_range.mpr his))
  change (shiftKLimZ a (liftToKLim h_mult F _ (x n)), squashToI1 (u n - r - (SL n).H (x n) a)) =
    valleySideRec (L.SL (idx n)) d (addOffset r (p n))
  simp only [valleySideRec, addOffset, hd, Nat.cast_add, mul_add]
  rw [← shiftKLimZ_liftToKLim]
  dsimp only [x, u]
  rw [liftShiftZ_add, H_shiftZ]
  refine Prod.ext rfl (congrArg squashToI1 ?_)
  dsimp only [a, j, SL]
  ring

/-- Translating the offset at the stages and then taking the limit preserves
the joint limiting endpoint law for each fixed nonnegative translation. -/
private theorem AsymptoticMainArraySeq.trimLaw_shifted_ends
    (A : AsymptoticMainArraySeq L SD_all S)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    {v : ℕ → Ω → LiftState Torus × ℝ} (hv : ∀ m, MeasurePreserving (v m) π (A.trimLaw (sub m)))
    {E : Ω → EndRecSpace} (hE : Measurable E)
    (ht : ∀ᵐ ω ∂π, Tendsto (fun m => stageEndRec L (S.sub' ∘ A.sub₀) (sub m)
      (lowerPairMap (L.SL (S.sub' (A.sub₀ (sub m)))) (v m ω))) atTop (𝓝 (E ω)))
    (hgood : ∀ᵐ ω ∂π, E ω ∈ GoodEndRecSet D_plus D_minus L.C₁ hC)
    {r : ℝ} (hr : 0 ≤ r)
    (hnt : ∀ᵐ ω ∂π,
      (∀ t : ℤ, limH D_plus D_minus L.C₁ (E ω).1.1 t ≠ unsquashReal (E ω).1.2 - r) ∧
      (∀ t : ℤ, limH D_plus D_minus L.C₁ (E ω).2.1 t ≠ unsquashReal (E ω).2.2 - r)) :
    π.map (shiftValleyEnds D_plus D_minus L.C₁ r ∘ E) = π.map E := by
  let idx := S.sub' ∘ A.sub₀ ∘ sub
  have hidx : StrictMono idx := S.strictMono_sub'.comp (A.hsub₀_mono.comp hsub)
  let SL n := L.SL (idx n)
  let R (n : ℕ) (p : LiftState Torus × ℝ) := (valleySideRec (SL n) (-1) p, valleySideRec (SL n) 1 p)
  let f (n : ℕ) := R n ∘ addOffset r ∘ v n
  let g (n : ℕ) := R n ∘ v n
  have hR : ∀ n, Measurable (R n) := fun n =>
    (measurable_valleySideRec (SL n) _).prodMk (measurable_valleySideRec (SL n) _)
  have hf : ∀ n, Measurable (f n) := fun n =>
    (hR n).comp ((measurable_addOffset r).comp (hv n).measurable)
  have hg : ∀ n, Measurable (g n) := fun n => (hR n).comp (hv n).measurable
  have hae : ∀ᵐ ω ∂π, ∀ n, lowerPairFinite (SL n) (v n ω) ∧
      (∀ j : ℤ, IsConsistentSectionOrbit F (ks (L.sub (idx n))) (liftShiftZ j (v n ω).1).1
        ((SL n).H (liftShiftZ j (v n ω).1)) (liftShiftZ j (v n ω).1).2.1) ∧
      stageEndRec L (S.sub' ∘ A.sub₀) (sub n) (lowerPairMap (SL n) (v n ω)) = g n ω :=
    ae_all_iff.mpr fun n => (hv n).quasiMeasurePreserving.ae (A.ae_valleySideRec (sub n))
  have htg : ∀ᵐ ω ∂π, Tendsto (fun n => g n ω) atTop (𝓝 (E ω)) := by
    filter_upwards [ht, hae] with ω h ha
    exact h.congr fun n => (ha n).2.2
  have htf : ∀ᵐ ω ∂π, Tendsto (fun n => f n ω) atTop
      (𝓝 (shiftValleyEnds D_plus D_minus L.C₁ r (E ω))) := by
    filter_upwards [htg, hgood, hnt, hae] with ω h hG hn ha
    have hesc := outward_tendsto_atBot hG
    obtain ⟨huL, huR, hgL, _, _, hcL, hgR, _, _, _, hcR⟩ := hG
    have hs := valleySideRec_addOffset_tendsto (L := L) hks_pos hks_lim hDp_lim hDm_lim
      hidx (p := fun n => v n ω) (fun n => (ha n).2.1) hr
    exact (hs (-1) (fun n => (ha n).1.1) huL hgL hcL (by simpa only [neg_one_mul] using hesc.1)
      hn.1 (continuous_fst.continuousAt.tendsto.comp h)).prodMk_nhds
        (hs 1 (fun n => (ha n).1.2) huR hgR hcR (by simpa only [one_mul] using hesc.2)
          hn.2 (continuous_snd.continuousAt.tendsto.comp h))
  let δ := (25 / 64 : ℝ) * (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2)
  have hδ : 0 < δ := trim_mass_lower_pos hC hℓ_nn hℓ_lt
  have h0 : Tendsto (fun n => (5 + 24 * L.C₂) / S.D_seq (A.sub₀ (sub n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (S.tendsto_D.comp (A.hsub₀_mono.comp hsub).tendsto_atTop)
  have hε := (h0.const_mul r).const_mul δ⁻¹
  rw [mul_zero, mul_zero] at hε
  have _ : BorelSpace KLimStep := inferInstance
  have _ : BorelSpace KLimPath := Pi.borelSpace
  apply Measure.eq_of_le_of_isProbabilityMeasure
  have hbound := map_le_smul_of_ae_tendsto_error hf hg
    ((measurable_shiftValleyEnds _ _ _ r).comp hE) hE htf htg zero_le_one hε
  rw [ENNReal.ofReal_one, one_smul] at hbound
  refine hbound (Eventually.of_forall fun n B hB => ?_)
  have _ := A.isProb_trimLaw hℓ_nn hℓ_lt (sub n)
  have hT := hB.preimage (hR n)
  rw [show f n ⁻¹' B = v n ⁻¹' (addOffset r ⁻¹' (R n ⁻¹' B)) from rfl,
    show g n ⁻¹' B = v n ⁻¹' (R n ⁻¹' B) from rfl,
    (hv _).measure_preimage (hT.preimage (measurable_addOffset r)).nullMeasurableSet,
    (hv _).measure_preimage hT.nullMeasurableSet, one_mul]
  exact A.trimLaw_addOffset_le (sub n) hr hδ (A.hZ_ge _) hT

/-- The two main crossings are simultaneously invariant under every real height
shift when tested on measurable events invariant under separate date changes. -/
theorem AsymptoticMainArraySeq.trimLaw_end_height_inv
    (A : AsymptoticMainArraySeq L SD_all S)
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (hRP : RegularProfilesProp) (hVLR : VariableLabelRigidityProp)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    {v : ℕ → Ω → LiftState Torus × ℝ} (hv : ∀ m, MeasurePreserving (v m) π (A.trimLaw (sub m)))
    {E : Ω → EndRecSpace} (hE : Measurable E)
    (ht : ∀ᵐ ω ∂π, Tendsto (fun m => stageEndRec L (S.sub' ∘ A.sub₀) (sub m)
      (lowerPairMap (L.SL (S.sub' (A.sub₀ (sub m)))) (v m ω))) atTop (𝓝 (E ω))) :
    let X := fun ω => endCrossing hDp hDm hC true (E ω)
    let Z := fun ω => endCrossing hDp hDm hC false (E ω)
    ∀ (r : ℝ) (B : Set (CrossingCode × CrossingCode)),
      MeasurableSet B → IsDateInvariantPairSet (D_minus / D_plus) B →
      π { ω | (((X ω).heightShift r).encode, ((Z ω).heightShift r).encode) ∈ B } =
        π { ω | ((X ω).encode, (Z ω).encode) ∈ B } := by
  intro X Z
  obtain ⟨hnt, hgood, _⟩ := A.trimLaw_end_ac_notie hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    hℓ_nn hℓ_lt hRP hVLR hsub hv (Or.inl rfl) hE (by simpa only [one_mul] using ht)
  let code (e : EndRecSpace) :=
    ((endCrossing hDp hDm hC true e).encode, (endCrossing hDp hDm hC false e).encode)
  have hcode : Measurable code := Measurable.prodMk
    (measurableCrossingRV_endCrossing hDp hDm hC true)
    (measurableCrossingRV_endCrossing hDp hDm hC false)
  have hneg : ∀ r : ℝ, 0 ≤ r → ∀ B : Set (CrossingCode × CrossingCode),
      MeasurableSet B → IsDateInvariantPairSet (D_minus / D_plus) B →
      π { ω | (((X ω).heightShift (-r)).encode, ((Z ω).heightShift (-r)).encode) ∈ B } =
        π { ω | ((X ω).encode, (Z ω).encode) ∈ B } := by
    intro r hr B hB hinv
    have hlaw := A.trimLaw_shifted_ends hks_pos hks_lim hDp_lim hDm_lim
      hℓ_nn hℓ_lt hsub hv hE ht hgood hr (hnt r)
    have heq := congrArg (fun μ : Measure EndRecSpace => μ (code ⁻¹' B)) hlaw
    rw [Measure.map_apply ((measurable_shiftValleyEnds _ _ _ _).comp hE) (hB.preimage hcode),
      Measure.map_apply hE (hB.preimage hcode)] at heq
    refine Eq.trans (measure_congr ?_) heq
    filter_upwards [hgood] with ω hG
    obtain ⟨_, _, hgL, hχL, hEL, _, hgR, hrev, hχR, hYR, _⟩ := hG
    symm
    change (code (shiftValleyEnds D_plus D_minus L.C₁ r (E ω)) ∈ B) ↔
      ((((X ω).heightShift (-r)).encode, ((Z ω).heightShift (-r)).encode) ∈ B)
    simp only [code, shiftValleyEnds, shiftValleySide, endCrossing, Bool.false_eq_true,
      ↓reduceIte, neg_one_mul, one_mul, unsquashReal_squashToI1]
    rw [limInwardCrossing_shift_left_neg hDp hDm hC hgL hχL hEL _ r _,
      limInwardCrossing_shift_right_pos hDp hDm hC hgR hrev hχR hYR _ r _]
    exact hinv _ _ _ _
  intro r B hB hinv
  rcases le_total r 0 with hr | hr
  · simpa only [neg_neg] using hneg (-r) (neg_nonneg.mpr hr) B hB hinv
  · have h := hneg r hr _
      (hB.preimage ((measurable_codeHeightShift r).prodMap (measurable_codeHeightShift r)))
      (isDateInvariantPairSet_preimage_codeHeightShift r hinv)
    have hinverse (c : CrossingCode) : codeHeightShift r (codeHeightShift (-r) c) = c := by
      simpa only [neg_neg] using codeHeightShift_inv (-r) c
    simpa only [mem_preimage, Prod.map_apply, codeHeightShift_encode, hinverse] using h.symm

end

end SmallParameterStandardMap.TwoPeak.R18
