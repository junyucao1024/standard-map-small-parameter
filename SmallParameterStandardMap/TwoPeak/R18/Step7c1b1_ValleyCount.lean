module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2b2b_SlowCutoffs
public import SmallParameterStandardMap.TwoPeak.R18.Step7c1a_UnifTriangleAndBase

@[expose] public section

/-!
# `R18` Step 7c1b1: Valley Counts, Integrated Band Bounds & Thin-Band Estimates (`R12` L88)

1. `valleyRiseAt`, `valleyCountPred`, `valleyCount` (`N_{a, D}`), `valleyCountBand` (`N_{a, (d, D]}`),
   and their measurability.
2. `tsum_pairMeas_reroot_le`: exact re-rooting-disjointness bound for interior dates of finite pairs.
3. `lintegral_valleyCount_diff_le` & `lintegral_valleyCountPred_le`: integrated valley-count bounds
   `∫⁻ (N_{P, a₂} - N_{P, a₁}) d(pairMeas) ≤ (a₂ - a₁) ∫⁻_P b_0 dν` (`R12` L88, L90, L98, L141).
4. `pairMeas_exists_thin_valley_le` & `nu_valleyRise_gt_le`: thin-band valley probability bound and
   Markov tail `SL.ν { b_0 ≥ D } ≤ (5 + 24 C₂) / D`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Valley smaller rise at integer date `z` along `x`. -/
def valleyRiseAt {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (x : LiftState Torus) (z : ℤ) : ℝ≥0∞ :=
  valleySmallerRise (SL.H (liftShiftZ z x)) (liftShiftZ z x).2.2

lemma measurable_valleyRiseAt {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (z : ℤ) :
    Measurable fun x : LiftState Torus => valleyRiseAt SL x z :=
  (measurable_valleySmallerRise SL).comp (measurable_liftShiftZ z)

/-- Number of interior dates `0 < z < pairLag` satisfying a level-independent path predicate
`P_val` at `liftShiftZ z x` and `Δ_z ≤ a * b_z`. -/
def valleyCountPred {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    (P_val : LiftState Torus → Prop) (a : ℝ) (p : LiftState Torus × ℝ) : ℕ :=
  by classical
    exact ((Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter fun z : ℕ =>
      P_val (liftShiftZ (z : ℤ) p.1) ∧
      ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ)).card

/-- Standard `R12` valley count `N_{a, D}`: interior `z` with `b_z > D` and `Δ_z ≤ a * b_z`. -/
def valleyCount {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (a D : ℝ) (p : LiftState Torus × ℝ) : ℕ :=
  valleyCountPred SL (fun x => ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2) a p

/-- Band-restricted valley count `N_{a, (d, D]}`: interior `z` with `d < b_z ≤ D` and `Δ_z ≤ a b_z`. -/
def valleyCountBand {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (a d D : ℝ) (p : LiftState Torus × ℝ) : ℕ :=
  valleyCountPred SL (fun x => ENNReal.ofReal d < valleySmallerRise (SL.H x) x.2.2 ∧
    valleySmallerRise (SL.H x) x.2.2 ≤ ENNReal.ofReal D) a p

lemma measurable_valleyCountPred {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {P_val : LiftState Torus → Prop} (hPm : MeasurableSet { x | P_val x }) (a : ℝ) :
    Measurable (valleyCountPred SL P_val a) := by
  classical
  refine measurable_of_nat_partition (measurable_pairLag SL)
    (fun j (p : LiftState Torus × ℝ) => ((Finset.Ioo 0 j).filter fun z : ℕ =>
      P_val (liftShiftZ (z : ℤ) p.1) ∧
      ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ)).card)
    (fun j => ?_)
  have hsum : ∀ p : LiftState Torus × ℝ,
      ((Finset.Ioo 0 j).filter fun z : ℕ =>
        P_val (liftShiftZ (z : ℤ) p.1) ∧
        ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ)).card =
      ∑ z ∈ Finset.Ioo 0 j, if (P_val (liftShiftZ (z : ℤ) p.1) ∧
        ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ)) then 1 else 0 :=
    fun p => Finset.card_filter _ _
  simp_rw [hsum]
  refine Finset.measurable_sum _ fun z _ => Measurable.ite ?_ measurable_const measurable_const
  exact (hPm.preimage ((measurable_liftShiftZ (z : ℤ)).comp measurable_fst)).inter
    (measurableSet_le (ENNReal.measurable_ofReal.comp (((SL.measurable_H (z : ℤ)).comp measurable_fst).sub measurable_snd))
      (measurable_const.mul ((measurable_valleyRiseAt SL (z : ℤ)).comp measurable_fst)))

lemma measurable_valleyCount {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (a D : ℝ) :
    Measurable (valleyCount SL a D) :=
  measurable_valleyCountPred SL (measurableSet_lt measurable_const (measurable_valleySmallerRise SL)) a

lemma measurable_valleyCountBand {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (a d D : ℝ) :
    Measurable (valleyCountBand SL a d D) :=
  measurable_valleyCountPred SL
    ((measurableSet_lt measurable_const (measurable_valleySmallerRise SL)).inter
      (measurableSet_le (measurable_valleySmallerRise SL) measurable_const)) a

/-- Core re-rooting uniqueness for interior dates of finite pairs (`R12` L88):
for any measurable set `B ⊆ LiftState Torus × ℝ`, the sum over `m ≥ 1` of
`pairMeas { p | m < pairLag p ∧ reroot m p ∈ B }` is bounded by `(SL.ν.prod volume) B`. -/
theorem tsum_pairMeas_reroot_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {B : Set (LiftState Torus × ℝ)} (hBm : MeasurableSet B) :
    (∑' m : ℕ, pairMeas SL { p | 1 ≤ m ∧ m < pairLag (SL.H p.1) p.2 ∧ reroot SL (m : ℤ) p ∈ B }) ≤
      (SL.ν.prod (volume : Measure ℝ)) B := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  let A (m : ℕ) : Set (LiftState Torus × ℝ) :=
    { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ 1 ≤ m ∧ m < pairLag (SL.H p.1) p.2 ∧ reroot SL (m : ℤ) p ∈ B }
  let Im (m : ℕ) : Set (LiftState Torus × ℝ) := reroot SL (-(m : ℤ)) ⁻¹' A m
  have hAm : ∀ m : ℕ, MeasurableSet (A m) := fun m => by
    simp only [A, Set.ofPred_and]
    exact
      (measurableSet_le measurable_const (measurable_pairLag SL)).inter
        ((measurableSet_le measurable_const measurable_const).inter
          ((measurableSet_lt measurable_const (measurable_pairLag SL)).inter
            (hBm.preimage (measurable_reroot SL (m : ℤ)))))
  have hIm_m : ∀ m : ℕ, MeasurableSet (Im m) := fun m => (hAm m).preimage (measurable_reroot SL (-(m : ℤ)))
  have hinv_reroot : ∀ (s : ℤ) (q : LiftState Torus × ℝ), reroot SL s (reroot SL (-s) q) = q := fun s q => by
    refine Prod.ext ?_ ?_
    · change liftShiftZ s (liftShiftZ (-s) q.1) = q.1
      rw [liftShiftZ_add, add_neg_cancel, liftShiftZ_zero]
    · simp only [reroot, H_shiftZ, add_neg_cancel, SL.H_zero]; ring
  have hIm_sub : ∀ m : ℕ, Im m ⊆ B := fun m q hq => by
    have h := hq.2.2.2
    rwa [hinv_reroot (m : ℤ) q] at h
  have hIm_disj : Pairwise fun m₁ m₂ => Disjoint (Im m₁) (Im m₂) := by
    intro m₁ m₂ hne
    rw [disjoint_left]
    intro q h1 h2
    have hchar : ∀ {m : ℕ}, q ∈ Im m →
        SL.H q.1 (-(m : ℤ)) ≤ q.2 ∧ ∀ t : ℤ, -(m : ℤ) < t → t ≤ 0 → q.2 < SL.H q.1 t := fun {m} hm => by
      have hfp := isFinitePair_pairLag hm.1
      have hH_rel : ∀ s : ℤ, SL.H (reroot SL (-(m : ℤ)) q).1 s - (reroot SL (-(m : ℤ)) q).2 =
          SL.H q.1 (s - (m : ℤ)) - q.2 := fun s => by
        simp only [reroot, H_shiftZ, sub_eq_add_neg]; ring
      constructor
      · have h0 := hfp.2.1
        have hrel := hH_rel 0; rw [SL.H_zero, zero_sub, zero_sub] at hrel; linarith
      · intro t ht1 ht2
        let s : ℕ := (t + (m : ℤ)).toNat
        have hs_pos : 0 < s := by omega
        have hs_lt : s < pairLag (SL.H (reroot SL (-(m : ℤ)) q).1) (reroot SL (-(m : ℤ)) q).2 := by
          have := hm.2.2.1; omega
        have hgt := hfp.2.2.2 s hs_pos hs_lt
        have hrel := hH_rel (s : ℤ)
        have hcast : (s : ℤ) - (m : ℤ) = t := by omega
        rw [hcast] at hrel; linarith
    have hc1 := hchar h1; have hc2 := hchar h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hc2.2 (-(m₁ : ℤ)) (by omega) (by omega); linarith [hc1.1]
    · have := hc1.2 (-(m₂ : ℤ)) (by omega) (by omega); linarith [hc2.1]
  have hterm_eq : ∀ m : ℕ,
      pairMeas SL { p | 1 ≤ m ∧ m < pairLag (SL.H p.1) p.2 ∧ reroot SL (m : ℤ) p ∈ B } = μP (Im m) := fun m => by
    rw [pairMeas, Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag SL))]
    have hset : { p : LiftState Torus × ℝ | 1 ≤ m ∧ m < pairLag (SL.H p.1) p.2 ∧ reroot SL (m : ℤ) p ∈ B } ∩
        { p | 2 ≤ pairLag (SL.H p.1) p.2 } = A m := by ext p; simp only [A, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [hset]
    exact ((reroot_mp SL (-(m : ℤ))).measure_preimage (hAm m).nullMeasurableSet).symm
  simp_rw [hterm_eq]
  rw [← measure_iUnion hIm_disj hIm_m]
  exact measure_mono (iUnion_subset hIm_sub)

/-- Integrated count bound for interior valleys in a proportional band `a₁ * b_z < Δ_z ≤ a₂ * b_z`
(`R12` L88, L90, L98, L141). -/
theorem lintegral_valleyCount_diff_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {P_val : LiftState Torus → Prop} (hPm : MeasurableSet { x | P_val x })
    {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (h12 : a₁ ≤ a₂) :
    (∫⁻ p, ((valleyCountPred SL P_val a₂ p - valleyCountPred SL P_val a₁ p : ℕ) : ℝ≥0∞) ∂(pairMeas SL)) ≤
      ENNReal.ofReal (a₂ - a₁) * ∫⁻ x in { x | P_val x }, valleySmallerRise (SL.H x) x.2.2 ∂SL.ν := by
  classical
  have := SL.isProb
  let B : Set (LiftState Torus × ℝ) :=
    { q | P_val q.1 ∧ q.2 < 0 ∧
      ENNReal.ofReal a₁ * valleySmallerRise (SL.H q.1) q.1.2.2 < ENNReal.ofReal (-q.2) ∧
      ENNReal.ofReal (-q.2) ≤ ENNReal.ofReal a₂ * valleySmallerRise (SL.H q.1) q.1.2.2 }
  have hBm : MeasurableSet B :=
    (hPm.preimage measurable_fst).inter ((measurableSet_lt measurable_snd measurable_const).inter
      ((measurableSet_lt (measurable_const.mul ((measurable_valleySmallerRise SL).comp measurable_fst))
        (ENNReal.measurable_ofReal.comp measurable_snd.neg)).inter
      (measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd.neg)
        (measurable_const.mul ((measurable_valleySmallerRise SL).comp measurable_fst)))))
  let E_m (m : ℕ) : Set (LiftState Torus × ℝ) :=
    { p | 1 ≤ m ∧ m < pairLag (SL.H p.1) p.2 ∧ reroot SL (m : ℤ) p ∈ B }
  have hEm : ∀ m : ℕ, MeasurableSet (E_m m) := fun m => by
    simp only [E_m, Set.ofPred_and]
    exact (measurableSet_le measurable_const measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_pairLag SL)).inter (hBm.preimage (measurable_reroot SL (m : ℤ))))
  have hdiff_le : ∀ p : LiftState Torus × ℝ, 2 ≤ pairLag (SL.H p.1) p.2 →
      ((valleyCountPred SL P_val a₂ p - valleyCountPred SL P_val a₁ p : ℕ) : ℝ≥0∞) ≤
        ∑' m : ℕ, Set.indicator (E_m m) (fun _ => (1 : ℝ≥0∞)) p := by
    intro p hlag
    let S₁ := (Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter fun z : ℕ =>
      P_val (liftShiftZ (z : ℤ) p.1) ∧
      ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a₁ * valleyRiseAt SL p.1 (z : ℤ)
    let S₂ := (Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter fun z : ℕ =>
      P_val (liftShiftZ (z : ℤ) p.1) ∧
      ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a₂ * valleyRiseAt SL p.1 (z : ℤ)
    have hsub : S₁ ⊆ S₂ := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.1, hz.2.2.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h12) bot_le)⟩
    have hcard_eq : (S₂ \ S₁).card = S₂.card - S₁.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    change ((S₂.card - S₁.card : ℕ) : ℝ≥0∞) ≤ _
    rw [← hcard_eq, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    have hsum_le : (∑ m ∈ S₂ \ S₁, (1 : ℝ≥0∞)) ≤
        ∑ m ∈ S₂ \ S₁, Set.indicator (E_m m) (fun _ => (1 : ℝ≥0∞)) p := by
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioo, S₁, S₂] at hm
      have hfp := isFinitePair_pairLag hlag
      have hΔpos : 0 < SL.H p.1 (m : ℤ) - p.2 := sub_pos.mpr (hfp.2.2.2 m hm.1.1.1 hm.1.1.2)
      have hmem : p ∈ E_m m := by
        refine ⟨hm.1.1.1, hm.1.1.2, hm.1.2.1, ?_, ?_, ?_⟩
        · change p.2 - SL.H p.1 (m : ℤ) < 0; linarith
        · change ENNReal.ofReal a₁ * valleyRiseAt SL p.1 (m : ℤ) < ENNReal.ofReal (-(p.2 - SL.H p.1 (m : ℤ)))
          rw [neg_sub]; by_contra hle; push Not at hle; exact hm.2 ⟨hm.1.1, hm.1.2.1, hle⟩
        · change ENNReal.ofReal (-(p.2 - SL.H p.1 (m : ℤ))) ≤ ENNReal.ofReal a₂ * valleyRiseAt SL p.1 (m : ℤ)
          rw [neg_sub]; exact hm.1.2.2
      rw [Set.indicator_of_mem hmem]
    exact hsum_le.trans (ENNReal.sum_le_tsum (S₂ \ S₁))
  have hae_le : ∀ᵐ p ∂(pairMeas SL),
      ((valleyCountPred SL P_val a₂ p - valleyCountPred SL P_val a₁ p : ℕ) : ℝ≥0∞) ≤
        ∑' m : ℕ, Set.indicator (E_m m) (fun _ => (1 : ℝ≥0∞)) p := by
    rw [pairMeas, ae_restrict_iff' (measurableSet_le measurable_const (measurable_pairLag SL))]
    exact Eventually.of_forall fun p hp => hdiff_le p hp
  have h1 := lintegral_mono_ae hae_le
  rw [lintegral_tsum (fun m => (measurable_const.indicator (hEm m)).aemeasurable)] at h1
  have h2 : ∀ m : ℕ, ∫⁻ p, Set.indicator (E_m m) (fun _ => (1 : ℝ≥0∞)) p ∂(pairMeas SL) =
      pairMeas SL (E_m m) := fun m => by
    rw [lintegral_indicator (hEm m), lintegral_const, one_mul, Measure.restrict_apply_univ]
  simp_rw [h2] at h1
  refine h1.trans ((tsum_pairMeas_reroot_le SL hBm).trans ?_)
  have hae_fin : ∀ᵐ x ∂SL.ν, valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := (ae_firstLowerDist_left_pos SL).2
  rw [Measure.prod_apply hBm, ← lintegral_indicator hPm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hae_fin.mono fun x hx_fin => ?_)
  by_cases hxP : P_val x
  · rw [Set.indicator_of_mem (show x ∈ { x | P_val x } from hxP)]
    set b₀ : ℝ := (valleySmallerRise (SL.H x) x.2.2).toReal
    have hb_eq : valleySmallerRise (SL.H x) x.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hx_fin).symm
    have hb_nn : 0 ≤ b₀ := ENNReal.toReal_nonneg
    have hslice_sub : Prod.mk x ⁻¹' B ⊆ Icc (-(a₂ * b₀)) (-(a₁ * b₀)) := fun v hv => by
      have hv_pos : 0 < -v := neg_pos.mpr hv.2.1
      have hhi := hv.2.2.2
      rw [hb_eq, ← ENNReal.ofReal_mul (by linarith : 0 ≤ a₂)] at hhi
      have hv_le : -v ≤ a₂ * b₀ := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) hb_nn)).mp hhi
      have hlo := hv.2.2.1
      rw [hb_eq, ← ENNReal.ofReal_mul ha₁] at hlo
      have hv_ge : a₁ * b₀ < -v := (ENNReal.ofReal_lt_ofReal_iff hv_pos).mp hlo
      exact ⟨by linarith, by linarith⟩
    refine (measure_mono hslice_sub).trans ?_
    rw [Real.volume_Icc, hb_eq, ← ENNReal.ofReal_mul (sub_nonneg.mpr h12)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · rw [Set.indicator_of_notMem (show x ∉ { x | P_val x } from hxP), mul_zero]
    have hempty : Prod.mk x ⁻¹' B = ∅ := by ext v; simp [B, hxP]
    rw [hempty, measure_empty]

/-- Special case `a₁ = 0`: integrated count bound `∫⁻ N_{P_val, a} d(pairMeas) ≤ a * ∫⁻_{P_val} b_0 dν`. -/
theorem lintegral_valleyCountPred_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {P_val : LiftState Torus → Prop} (hPm : MeasurableSet { x | P_val x })
    {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ p, (valleyCountPred SL P_val a p : ℝ≥0∞) ∂(pairMeas SL)) ≤
      ENNReal.ofReal a * ∫⁻ x in { x | P_val x }, valleySmallerRise (SL.H x) x.2.2 ∂SL.ν := by
  have h0 : ∀ p, 2 ≤ pairLag (SL.H p.1) p.2 → valleyCountPred SL P_val 0 p = 0 := fun p hlag => by
    classical
    unfold valleyCountPred
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz ⟨_, hle⟩
    obtain ⟨hz1, hz2⟩ := Finset.mem_Ioo.mp hz
    have hΔpos : 0 < SL.H p.1 (z : ℤ) - p.2 := sub_pos.mpr ((isFinitePair_pairLag hlag).2.2.2 z hz1 hz2)
    rw [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  have hae : ∀ᵐ p ∂(pairMeas SL),
      (valleyCountPred SL P_val a p : ℝ≥0∞) =
        ((valleyCountPred SL P_val a p - valleyCountPred SL P_val 0 p : ℕ) : ℝ≥0∞) := by
    rw [pairMeas, ae_restrict_iff' (measurableSet_le measurable_const (measurable_pairLag SL))]
    exact Eventually.of_forall fun p hp => by rw [h0 p hp, Nat.sub_zero]
  rw [lintegral_congr_ae hae]
  simpa only [sub_zero] using lintegral_valleyCount_diff_le SL hPm le_rfl ha

/-- Thin-band valley mass bound: the `pairMeas`-mass of pairs having ANY interior date `z`
satisfying `P_val` and `g(z) - r < Δ_z ≤ g(z)` (for any measurable threshold `g : LiftState Torus → ℝ`)
is at most `ENNReal.ofReal r * SL.ν { x | P_val x }`. -/
theorem pairMeas_exists_thin_valley_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {P_val : LiftState Torus → Prop} (hPm : MeasurableSet { x | P_val x })
    {g : LiftState Torus → ℝ} (hgm : Measurable g) {r : ℝ} (_hr : 0 ≤ r) :
    pairMeas SL { p | ∃ z : ℕ, 1 ≤ z ∧ z < pairLag (SL.H p.1) p.2 ∧
      P_val (liftShiftZ (z : ℤ) p.1) ∧
      g (liftShiftZ (z : ℤ) p.1) - r < SL.H p.1 (z : ℤ) - p.2 ∧
      SL.H p.1 (z : ℤ) - p.2 ≤ g (liftShiftZ (z : ℤ) p.1) } ≤
      ENNReal.ofReal r * SL.ν { x | P_val x } := by
  have := SL.isProb
  let B : Set (LiftState Torus × ℝ) := { q | P_val q.1 ∧ -g q.1 ≤ q.2 ∧ q.2 < -g q.1 + r }
  have hBm : MeasurableSet B := (hPm.preimage measurable_fst).inter
    ((measurableSet_le (hgm.comp measurable_fst).neg measurable_snd).inter
      (measurableSet_lt measurable_snd ((hgm.comp measurable_fst).neg.add measurable_const)))
  have hsub : { p : LiftState Torus × ℝ | ∃ z : ℕ, 1 ≤ z ∧ z < pairLag (SL.H p.1) p.2 ∧
      P_val (liftShiftZ (z : ℤ) p.1) ∧
      g (liftShiftZ (z : ℤ) p.1) - r < SL.H p.1 (z : ℤ) - p.2 ∧
      SL.H p.1 (z : ℤ) - p.2 ≤ g (liftShiftZ (z : ℤ) p.1) } ⊆
      ⋃ m : ℕ, { p | 1 ≤ m ∧ m < pairLag (SL.H p.1) p.2 ∧ reroot SL (m : ℤ) p ∈ B } := by
    rintro p ⟨z, hz1, hzlt, hPz, hlo, hhi⟩
    refine mem_iUnion.mpr ⟨z, hz1, hzlt, hPz, ?_, ?_⟩
    · change -g (liftShiftZ (z : ℤ) p.1) ≤ p.2 - SL.H p.1 (z : ℤ); linarith
    · change p.2 - SL.H p.1 (z : ℤ) < -g (liftShiftZ (z : ℤ) p.1) + r; linarith
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ((tsum_pairMeas_reroot_le SL hBm).trans ?_))
  rw [Measure.prod_apply hBm]
  have hslice : ∀ x : LiftState Torus,
      (volume : Measure ℝ) (Prod.mk x ⁻¹' B) = Set.indicator { x | P_val x } (fun _ => ENNReal.ofReal r) x := by
    intro x; by_cases hx : P_val x
    · rw [Set.indicator_of_mem (show x ∈ { x | P_val x } from hx),
        show Prod.mk x ⁻¹' B = Ico (-g x) (-g x + r) by ext v; simp [B, hx],
        Real.volume_Ico, add_sub_cancel_left]
    · rw [Set.indicator_of_notMem (show x ∉ { x | P_val x } from hx),
        show Prod.mk x ⁻¹' B = ∅ by ext v; simp [B, hx], measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator hPm, lintegral_const, Measure.restrict_apply_univ]

/-- Clean Markov bound `SL.ν { x | ENNReal.ofReal D ≤ valleySmallerRise x } ≤ ofReal ((5 + 24 C₂) / D)`. -/
lemma nu_valleyRise_gt_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (_hC₂ : 0 < C₂) {D : ℝ} (hD : 0 < D) :
    SL.ν { x | ENNReal.ofReal D ≤ valleySmallerRise (SL.H x) x.2.2 } ≤
      ENNReal.ofReal ((5 + 24 * C₂) / D) := by
  have hmul := mul_meas_ge_le_lintegral₀ (μ := SL.ν) (measurable_valleySmallerRise SL).aemeasurable (ENNReal.ofReal D)
  have hint := (map_upperPeakMap_le_and_lintegral_valleySmallerRise_le SL).2.trans (pairMeas_univ_le_five_add SL)
  have hle : ENNReal.ofReal D * SL.ν { x | ENNReal.ofReal D ≤ valleySmallerRise (SL.H x) x.2.2 } ≤
      ENNReal.ofReal (5 + 24 * C₂) := hmul.trans hint
  have hDpos : ENNReal.ofReal D ≠ 0 := (ENNReal.ofReal_pos.mpr hD).ne'
  rw [ENNReal.ofReal_div_of_pos hD]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hDpos) (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])

end

end SmallParameterStandardMap.TwoPeak.R18
