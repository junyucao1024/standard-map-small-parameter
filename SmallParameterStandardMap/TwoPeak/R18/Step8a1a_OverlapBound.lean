module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c3b2_AngleSelection

@[expose] public section

/-!
# `R18` Step 8a1a: Overlapping Lower Offsets `(8)` (`R12` L105–113)

1. 1D greedy interval covering (`volume_iUnion_int_enlarged_le`): for any countable family of
   intervals `(l w, r w)` and dilation factor `K ≥ 1`, enlarging each interval about its center to
   half-width `K * (r w - l w)` increases Lebesgue measure by at most `2 * (K + 1)`.
2. Overlapping-valley bound (`R12` eq. (8), L105–113): `IsOverlapWitness`, `HasOverlapViolation`,
   measurability, `valleyPDate_mem_lowerPair`, `smallOverlap_mass_le`, and `bigOverlap_mass_le`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. 1D Greedy Interval Covering (`R12` L111–113) -/

private lemma exists_greedy_disjoint_cover {α : Type*} [DecidableEq α]
    (F : Finset α) (l r : α → ℝ) (hlr : ∀ i ∈ F, l i < r i) {K : ℝ} (hK : 1 ≤ K) :
    ∃ S : Finset α, S ⊆ F ∧
      (S : Set α).PairwiseDisjoint (fun i => Ioo (l i) (r i)) ∧
      (⋃ i ∈ F, Icc ((l i + r i) / 2 - K * (r i - l i)) ((l i + r i) / 2 + K * (r i - l i))) ⊆
        ⋃ i ∈ S, Icc ((l i + r i) / 2 - (K + 1) * (r i - l i)) ((l i + r i) / 2 + (K + 1) * (r i - l i)) := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    by_cases hemp : F = ∅
    · subst hemp; exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨i₀, hi₀F, hi₀_max⟩ := Finset.exists_max_image F (fun i => r i - l i) hne
      let F' : Finset α := F.filter fun i => Disjoint (Ioo (l i) (r i)) (Ioo (l i₀) (r i₀))
      have hi₀_not : i₀ ∉ F' := by
        intro hm
        have hdisj := (Finset.mem_filter.mp hm).2
        have hmid : (l i₀ + r i₀) / 2 ∈ Ioo (l i₀) (r i₀) := by
          have := hlr i₀ hi₀F; constructor <;> linarith
        exact Set.disjoint_left.mp hdisj hmid hmid
      have hF'_sub : F' ⊆ F := Finset.filter_subset _ _
      have hF'_card : F'.card < n := by
        rw [← hn]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hF'_sub, fun h => hi₀_not (h ▸ hi₀F)⟩)
      obtain ⟨S', hS'F', hS'disj, hS'cov⟩ := ih F'.card hF'_card F' (fun i hi => hlr i (hF'_sub hi)) rfl
      refine ⟨insert i₀ S', Finset.insert_subset_iff.mpr ⟨hi₀F, hS'F'.trans hF'_sub⟩, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, mem_insert_iff] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · exact (hab rfl).elim
        · exact (Finset.mem_filter.mp (hS'F' hb')).2.symm
        · exact (Finset.mem_filter.mp (hS'F' ha')).2
        · exact hS'disj ha' hb' hab
      · intro x hx
        simp only [mem_iUnion, exists_prop] at hx ⊢
        obtain ⟨i, hiF, hxi⟩ := hx
        by_cases hdisj : Disjoint (Ioo (l i) (r i)) (Ioo (l i₀) (r i₀))
        · have hiF' : i ∈ F' := Finset.mem_filter.mpr ⟨hiF, hdisj⟩
          have hx' := hS'cov (mem_biUnion hiF' hxi)
          simp only [mem_iUnion, exists_prop] at hx'
          obtain ⟨j, hjS', hxj⟩ := hx'
          exact ⟨j, Finset.mem_insert_of_mem hjS', hxj⟩
        · rw [Set.not_disjoint_iff] at hdisj
          obtain ⟨y, ⟨hli, hyri⟩, ⟨hli₀, hyri₀⟩⟩ := hdisj
          have hL_le : r i - l i ≤ r i₀ - l i₀ := hi₀_max i hiF
          have hL_pos : 0 < r i - l i := sub_pos.mpr (hlr i hiF)
          have hmid_dist : |(l i + r i) / 2 - (l i₀ + r i₀) / 2| ≤ r i₀ - l i₀ := by
            rw [abs_le]; constructor <;> linarith
          refine ⟨i₀, Finset.mem_insert_self i₀ S', ?_⟩
          have h1 := hxi.1; have h2 := hxi.2
          have hm1 := (abs_le.mp hmid_dist).1; have hm2 := (abs_le.mp hmid_dist).2
          constructor <;> nlinarith

lemma volume_biUnion_enlarged_le {α : Type*} [DecidableEq α]
    (F : Finset α) (l r : α → ℝ) (hlr : ∀ i ∈ F, l i < r i) {K : ℝ} (hK : 1 ≤ K) :
    (volume : Measure ℝ)
      (⋃ i ∈ F, Icc ((l i + r i) / 2 - K * (r i - l i)) ((l i + r i) / 2 + K * (r i - l i))) ≤
      ENNReal.ofReal (2 * (K + 1)) * (volume : Measure ℝ) (⋃ i ∈ F, Ioo (l i) (r i)) := by
  obtain ⟨S, hSF, hSdisj, hScov⟩ := exists_greedy_disjoint_cover F l r hlr hK
  have h1 : (volume : Measure ℝ)
      (⋃ i ∈ F, Icc ((l i + r i) / 2 - K * (r i - l i)) ((l i + r i) / 2 + K * (r i - l i))) ≤
      ∑ i ∈ S, (volume : Measure ℝ)
        (Icc ((l i + r i) / 2 - (K + 1) * (r i - l i)) ((l i + r i) / 2 + (K + 1) * (r i - l i))) :=
    (measure_mono hScov).trans (measure_biUnion_finset_le S _)
  have h2 : ∑ i ∈ S, (volume : Measure ℝ)
        (Icc ((l i + r i) / 2 - (K + 1) * (r i - l i)) ((l i + r i) / 2 + (K + 1) * (r i - l i))) =
      ENNReal.ofReal (2 * (K + 1)) * ∑ i ∈ S, (volume : Measure ℝ) (Ioo (l i) (r i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.volume_Icc, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * (K + 1))]
    congr 1; ring
  have h3 : ∑ i ∈ S, (volume : Measure ℝ) (Ioo (l i) (r i)) =
      (volume : Measure ℝ) (⋃ i ∈ S, Ioo (l i) (r i)) :=
    (measure_biUnion_finset hSdisj (fun _ _ => measurableSet_Ioo)).symm
  have h4 : (volume : Measure ℝ) (⋃ i ∈ S, Ioo (l i) (r i)) ≤
      (volume : Measure ℝ) (⋃ i ∈ F, Ioo (l i) (r i)) :=
    measure_mono (biUnion_subset_biUnion_left hSF)
  exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left (h3.trans_le h4) bot_le))

lemma volume_iUnion_int_enlarged_le (P : ℤ → Prop) (l r : ℤ → ℝ)
    (hlr : ∀ w : ℤ, P w → l w < r w) {K : ℝ} (hK : 1 ≤ K) :
    (volume : Measure ℝ)
      (⋃ w : ℤ, ⋃ (_ : P w), Icc ((l w + r w) / 2 - K * (r w - l w)) ((l w + r w) / 2 + K * (r w - l w))) ≤
      ENNReal.ofReal (2 * (K + 1)) * (volume : Measure ℝ) (⋃ w : ℤ, ⋃ (_ : P w), Ioo (l w) (r w)) := by
  classical
  let F : ℕ → Finset ℤ := fun N => (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter P
  let A : ℕ → Set ℝ := fun N =>
    ⋃ w ∈ F N, Icc ((l w + r w) / 2 - K * (r w - l w)) ((l w + r w) / 2 + K * (r w - l w))
  have hmono : Monotone A := fun N₁ N₂ hN =>
    biUnion_subset_biUnion_left fun w hw => by
      obtain ⟨hI, hP⟩ := Finset.mem_filter.mp hw
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hP⟩
  have hunion : (⋃ N : ℕ, A N) =
      ⋃ w : ℤ, ⋃ (_ : P w), Icc ((l w + r w) / 2 - K * (r w - l w)) ((l w + r w) / 2 + K * (r w - l w)) := by
    ext x; simp only [mem_iUnion, exists_prop, A, F, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨_, w, ⟨_, hPw⟩, hxw⟩; exact ⟨w, hPw, hxw⟩
    · rintro ⟨w, hPw, hxw⟩; exact ⟨w.natAbs, w, ⟨⟨by omega, by omega⟩, hPw⟩, hxw⟩
  have hlim : Tendsto (fun N => (volume : Measure ℝ) (A N)) atTop
      (𝓝 ((volume : Measure ℝ) (⋃ N : ℕ, A N))) :=
    MeasureTheory.tendsto_measure_iUnion_atTop hmono
  rw [← hunion]
  refine le_of_tendsto' hlim fun N => ?_
  refine (volume_biUnion_enlarged_le (F N) l r (fun w hw => hlr w (Finset.mem_filter.mp hw).2) hK).trans ?_
  refine mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le
  intro x hx; simp only [mem_iUnion, exists_prop] at hx ⊢
  obtain ⟨w, hwF, hxw⟩ := hx
  exact ⟨w, (Finset.mem_filter.mp hwF).2, hxw⟩

/-! ## 2. Overlapping Lower Offsets `(8)` (`R12` L105–113) -/

/-- Overlapping-valley witness `w : ℤ` (`R12` eq. (8), L107): `w` has the same higher peak `P` as
`z = 0`, height in `[-(1 - θ/2) b₀, -(θ/2) b₀]`, and rise `b_w ≥ β * |H_w - u|` where `u = -q.2`. -/
def IsOverlapWitness {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (θ β : ℝ) (q : LiftState Torus × ℝ) (w : ℤ) : Prop :=
  let b₀ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
  w + valleyPDate (SL.H (liftShiftZ w q.1)) (liftShiftZ w q.1).2.2 = valleyPDate (SL.H q.1) q.1.2.2 ∧
  -(1 - θ / 2) * b₀ ≤ SL.H q.1 w ∧
  SL.H q.1 w ≤ -(θ / 2) * b₀ ∧
  ENNReal.ofReal (β * |SL.H q.1 w + q.2|) ≤ valleyRiseAt SL q.1 w

/-- Violation of `R12` eq. (8) at threshold `d`: there is an overlapping valley `w` with `b_w > d`. -/
def HasOverlapViolation {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (θ β d : ℝ) (q : LiftState Torus × ℝ) : Prop :=
  ∃ w : ℤ, IsOverlapWitness SL θ β q w ∧ ENNReal.ofReal d < valleyRiseAt SL q.1 w

lemma measurableSet_isOverlapWitness {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (θ β : ℝ) (w : ℤ) :
    MeasurableSet { q : LiftState Torus × ℝ | IsOverlapWitness SL θ β q w } := by
  have hm_b0 : Measurable fun q : LiftState Torus × ℝ => (valleySmallerRise (SL.H q.1) q.1.2.2).toReal :=
    ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst)
  have hm_P0 : Measurable fun q : LiftState Torus × ℝ => valleyPDate (SL.H q.1) q.1.2.2 :=
    (measurable_valleyPDate SL).comp measurable_fst
  have hm_Pw : Measurable fun q : LiftState Torus × ℝ =>
      w + valleyPDate (SL.H (liftShiftZ w q.1)) (liftShiftZ w q.1).2.2 :=
    measurable_const.add ((measurable_valleyPDate SL).comp ((measurable_liftShiftZ w).comp measurable_fst))
  have hm_Hw : Measurable fun q : LiftState Torus × ℝ => SL.H q.1 w :=
    (SL.measurable_H w).comp measurable_fst
  have hm_bw : Measurable fun q : LiftState Torus × ℝ => valleyRiseAt SL q.1 w :=
    (measurable_valleySmallerRise SL).comp ((measurable_liftShiftZ w).comp measurable_fst)
  have h1 : MeasurableSet { q : LiftState Torus × ℝ |
      w + valleyPDate (SL.H (liftShiftZ w q.1)) (liftShiftZ w q.1).2.2 = valleyPDate (SL.H q.1) q.1.2.2 } :=
    measurableSet_eq_fun hm_Pw hm_P0
  have h2 : MeasurableSet { q : LiftState Torus × ℝ | -(1 - θ / 2) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ≤ SL.H q.1 w } :=
    measurableSet_le (measurable_const.mul hm_b0) hm_Hw
  have h3 : MeasurableSet { q : LiftState Torus × ℝ | SL.H q.1 w ≤ -(θ / 2) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal } :=
    measurableSet_le hm_Hw (measurable_const.mul hm_b0)
  have h4 : MeasurableSet { q : LiftState Torus × ℝ | ENNReal.ofReal (β * |SL.H q.1 w + q.2|) ≤ valleyRiseAt SL q.1 w } :=
    measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_const.mul (hm_Hw.add measurable_snd).abs)) hm_bw
  exact h1.inter (h2.inter (h3.inter h4))

lemma measurableSet_hasOverlapViolation {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (θ β d : ℝ) :
    MeasurableSet { q : LiftState Torus × ℝ | HasOverlapViolation SL θ β d q } := by
  have heq : { q : LiftState Torus × ℝ | HasOverlapViolation SL θ β d q } =
      ⋃ w : ℤ, { q | IsOverlapWitness SL θ β q w } ∩ { q | ENNReal.ofReal d < valleyRiseAt SL q.1 w } := by
    ext q; simp [HasOverlapViolation]
  rw [heq]
  exact MeasurableSet.iUnion fun w => (measurableSet_isOverlapWitness SL θ β w).inter
    (measurableSet_lt measurable_const ((measurable_valleySmallerRise SL).comp ((measurable_liftShiftZ w).comp measurable_fst)))

lemma lowerPairMap_H_sub {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (q : LiftState Torus × ℝ) (i : ℤ) :
    SL.H (lowerPairMap SL q).1 i - (lowerPairMap SL q).2 =
      SL.H q.1 (i - (firstDropSide (SL.H q.1) (-1) q.2 : ℤ)) + q.2 := by
  simp only [lowerPairMap, reroot, H_shiftZ, sub_eq_add_neg]; ring

lemma valleyPDate_mem_lowerPair {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {D : ℝ} (hD : 0 ≤ D)
    {q : LiftState Torus × ℝ} (hq : q ∈ valleyDom SL D) (hrinj : Function.Injective q.1.2.2)
    (hfin : lowerPairFinite SL q) (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2) :
    -(firstDropSide (SL.H q.1) (-1) q.2 : ℤ) < valleyPDate (SL.H q.1) q.1.2.2 ∧
      valleyPDate (SL.H q.1) q.1.2.2 < (firstDropSide (SL.H q.1) 1 q.2 : ℤ) := by
  have hsp := lowerPairMap_spec SL hD hq hfin hno; dsimp only at hsp
  have hfp := isFinitePair_pairLag (by have := hsp.1; have := hsp.2.1; have := hsp.2.2.1; omega :
    2 ≤ pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2)
  have hd_le : ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
      2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 dir ∧
      firstLowerDist (SL.H q.1) q.1.2.2 dir ≤ firstDropSide (SL.H q.1) dir q.2 := fun dir hdir => by
    have hdrop_pos : 1 ≤ firstDropSide (SL.H q.1) dir q.2 := by rcases hdir with rfl | rfl; exact hsp.1; exact hsp.2.1
    have hdrop_lt : SL.H q.1 (dir * (firstDropSide (SL.H q.1) dir q.2 : ℤ)) < -q.2 := by
      rcases hdir with rfl | rfl
      · have h0 := lowerPairMap_H_sub SL q 0
        rw [SL.H_zero, zero_sub, zero_sub] at h0
        have : (-1 : ℤ) * (firstDropSide (SL.H q.1) (-1) q.2 : ℤ) = -(firstDropSide (SL.H q.1) (-1) q.2 : ℤ) := by ring
        rw [this]; linarith [hfp.2.1]
      · have h0 := lowerPairMap_H_sub SL q (pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 : ℤ)
        have hsub : (pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 : ℤ) -
            (firstDropSide (SL.H q.1) (-1) q.2 : ℤ) = (firstDropSide (SL.H q.1) 1 q.2 : ℤ) := by
          have := hsp.2.2.1; omega
        rw [hsub] at h0; rw [one_mul]; linarith [hfp.2.2.1]
    have hlt_end : lexLt (SL.H q.1) q.1.2.2 (dir * ((firstDropSide (SL.H q.1) dir q.2 - 1 + 1 : ℕ) : ℤ)) 0 := by
      left; rw [SL.H_zero, Nat.sub_add_cancel hdrop_pos]; linarith [hq.2.1]
    have hex : ∃ n : ℕ, lexLt (SL.H q.1) q.1.2.2 (dir * ((n + 1 : ℕ) : ℤ)) 0 :=
      ⟨firstDropSide (SL.H q.1) dir q.2 - 1, hlt_end⟩
    have hle : firstLowerDist (SL.H q.1) q.1.2.2 dir ≤ firstDropSide (SL.H q.1) dir q.2 := by
      classical
      unfold firstLowerDist; simp only [hex, ↓reduceDIte]
      have := Nat.find_min' hex hlt_end; omega
    have hge2 : 2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 dir := by
      by_contra hlt; push Not at hlt
      have hd_pos : 1 ≤ firstLowerDist (SL.H q.1) q.1.2.2 dir := by
        classical
        unfold firstLowerDist; simp only [hex, ↓reduceDIte]; omega
      have hd1 : firstLowerDist (SL.H q.1) q.1.2.2 dir = 1 := by omega
      have hsr0 : sideRise (SL.H q.1) q.1.2.2 dir = 0 := by unfold sideRise; simp [hd1]
      have hb0 : valleySmallerRise (SL.H q.1) q.1.2.2 = 0 := by
        unfold valleySmallerRise
        rcases hdir with rfl | rfl
        · rw [hsr0]; exact min_eq_left bot_le
        · rw [hsr0]; exact min_eq_right bot_le
      exact not_lt_of_ge bot_le (hb0 ▸ (ENNReal.ofReal_pos.mpr hq.2.1).trans hq.2.2)
    exact ⟨hge2, hle⟩
  have hPdir : valleyPDir (SL.H q.1) q.1.2.2 = -1 ∨ valleyPDir (SL.H q.1) q.1.2.2 = 1 := by
    unfold valleyPDir valleyQDir; split_ifs <;> simp
  have hdP := hd_le _ hPdir
  obtain ⟨m, hm1, hmlt, hmeq⟩ := (sidePeakDate_spec hPdir hrinj (SL.H_zero q.1) hdP.1).1
  have hP_eq : valleyPDate (SL.H q.1) q.1.2.2 = sidePeakDate (SL.H q.1) q.1.2.2 (valleyPDir (SL.H q.1) q.1.2.2) := rfl
  rw [hP_eq, hmeq]
  rcases hPdir with hdir | hdir <;> rw [hdir] at hmlt hdP ⊢ <;> constructor <;> have := hsp.1 <;> have := hsp.2.1 <;> omega

/-- Case 1 of `R12` eq. (8) (`d < b_w ≤ D`): re-rooting at `w` gives pairwise-disjoint images
of total measure at most `(2 / β) * ∫_{d < b ≤ D} b dν` (`R12` L109–110). -/
lemma smallOverlap_mass_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D θ β d : ℝ} (hD : 0 < D) (hβ : 0 < β) :
    let GoodFin : Set (LiftState Torus × ℝ) :=
      { q | lowerPairFinite SL q ∧ valleyCount SL 1 D (lowerPairMap SL q) = 1 ∧
        (∀ t : ℤ, SL.H q.1 t ≠ -q.2) ∧ Function.Injective q.1.2.2 }
    let SmallOv : Set (LiftState Torus × ℝ) :=
      { q | ∃ w : ℤ, IsOverlapWitness SL θ β q w ∧
        ENNReal.ofReal d < valleyRiseAt SL q.1 w ∧ valleyRiseAt SL q.1 w ≤ ENNReal.ofReal D }
    valleyMeas SL D (GoodFin ∩ SmallOv) ≤
      ENNReal.ofReal (2 / β) *
        ∫⁻ y in { y : LiftState Torus | ENNReal.ofReal d < valleySmallerRise (SL.H y) y.2.2 ∧
          valleySmallerRise (SL.H y) y.2.2 ≤ ENNReal.ofReal D },
          valleySmallerRise (SL.H y) y.2.2 ∂SL.ν := by
  intro GoodFin SmallOv
  let A : ℤ → Set (LiftState Torus × ℝ) := fun w =>
    valleyDom SL D ∩ GoodFin ∩ { q | IsOverlapWitness SL θ β q w ∧
      ENNReal.ofReal d < valleyRiseAt SL q.1 w ∧ valleyRiseAt SL q.1 w ≤ ENNReal.ofReal D }
  have hsub_A : (GoodFin ∩ SmallOv) ∩ valleyDom SL D ⊆ ⋃ w : ℤ, A w := by
    rintro q ⟨⟨hg, w, hw⟩, hdom⟩; exact mem_iUnion.mpr ⟨w, ⟨hdom, hg⟩, hw⟩
  -- Measure-preserving shift equivalence `T w (x, r) = (liftShiftZ w x, SL.H x w + r)`.
  let T : ℤ → (LiftState Torus × ℝ) ≃ᵐ (LiftState Torus × ℝ) := fun w =>
    { toFun := fun q => (liftShiftZ w q.1, SL.H q.1 w + q.2)
      invFun := fun p => (liftShiftZ (-w) p.1, SL.H p.1 (-w) + p.2)
      left_inv := fun ⟨x, r⟩ => Prod.ext (by dsimp only; rw [liftShiftZ_add, neg_add_cancel, liftShiftZ_zero])
        (by dsimp only; rw [H_shiftZ, neg_add_cancel, SL.H_zero]; ring)
      right_inv := fun ⟨y, v⟩ => Prod.ext (by dsimp only; rw [liftShiftZ_add, add_neg_cancel, liftShiftZ_zero])
        (by dsimp only; rw [H_shiftZ, add_neg_cancel, SL.H_zero]; ring)
      measurable_toFun := ((measurable_liftShiftZ w).comp measurable_fst).prodMk
        (((SL.measurable_H w).comp measurable_fst).add measurable_snd)
      measurable_invFun := ((measurable_liftShiftZ (-w)).comp measurable_fst).prodMk
        (((SL.measurable_H (-w)).comp measurable_fst).add measurable_snd) }
  have hmp_T : ∀ w : ℤ, MeasurePreserving (T w) (SL.ν.prod (volume : Measure ℝ)) (SL.ν.prod (volume : Measure ℝ)) := fun w => by
    have : IsProbabilityMeasure SL.ν := SL.isProb
    let f1 : LiftState Torus × ℝ → LiftState Torus × ℝ := fun p => (p.1, SL.H p.1 w + p.2)
    have hf1 : Measurable f1 := measurable_fst.prodMk (((SL.measurable_H w).comp measurable_fst).add measurable_snd)
    have h1 : MeasurePreserving f1 (SL.ν.prod (volume : Measure ℝ)) (SL.ν.prod (volume : Measure ℝ)) := by
      refine ⟨hf1, ?_⟩
      ext S hS
      rw [Measure.map_apply hf1 hS, Measure.prod_apply (hf1 hS), Measure.prod_apply hS]
      refine lintegral_congr fun x => ?_
      have heq : Prod.mk x ⁻¹' (f1 ⁻¹' S) = (fun r : ℝ => SL.H x w + r) ⁻¹' (Prod.mk x ⁻¹' S) := rfl
      rw [heq]
      exact (MeasureTheory.measurePreserving_add_left volume (SL.H x w)).measure_preimage
        (hS.preimage measurable_prodMk_left).nullMeasurableSet
    have h2 : MeasurePreserving (fun p : LiftState Torus × ℝ => (liftShiftZ w p.1, p.2))
        (SL.ν.prod (volume : Measure ℝ)) (SL.ν.prod (volume : Measure ℝ)) :=
      (liftShiftZ_mp SL w).prod (MeasurePreserving.id _)
    exact h2.comp h1
  let B : ℤ → Set (LiftState Torus × ℝ) := fun w => (T w).symm ⁻¹' A w
  have hAm_all : ∀ w : ℤ, MeasurableSet (A w) := fun w => by
    have hGF : MeasurableSet GoodFin := by
      obtain ⟨hm_inj, _, hm_tie, _⟩ := prod_null_tie_and_inj SL
      have hm_no : MeasurableSet { q : LiftState Torus × ℝ | ∀ t : ℤ, SL.H q.1 t ≠ -q.2 } := by
        have heq : { q : LiftState Torus × ℝ | ∀ t : ℤ, SL.H q.1 t ≠ -q.2 } = { q | ∃ t : ℤ, SL.H q.1 t = -q.2 }ᶜ := by
          ext q; simp
        rw [heq]; exact hm_tie.compl
      exact (measurableSet_lowerPairFinite SL).inter
        ((((measurableSet_singleton 1).preimage (measurable_valleyCount SL 1 D)).preimage (measurable_lowerPairMap SL)).inter
          (hm_no.inter (hm_inj.preimage measurable_fst)))
    exact ((measurableSet_valleyDom SL D).inter hGF).inter
      ((measurableSet_isOverlapWitness SL θ β w).inter
        ((measurableSet_lt measurable_const ((measurable_valleySmallerRise SL).comp ((measurable_liftShiftZ w).comp measurable_fst))).inter
          (measurableSet_le ((measurable_valleySmallerRise SL).comp ((measurable_liftShiftZ w).comp measurable_fst)) measurable_const)))
  have hA_eq_B : ∀ w : ℤ, (SL.ν.prod (volume : Measure ℝ)) (A w) = (SL.ν.prod (volume : Measure ℝ)) (B w) := fun w => by
    have hinv : MeasurePreserving (T w).symm (SL.ν.prod (volume : Measure ℝ)) (SL.ν.prod (volume : Measure ℝ)) :=
      (hmp_T w).symm (T w)
    exact (hinv.measure_preimage (hAm_all w).nullMeasurableSet).symm
  -- Pairwise disjointness of `B w` (`w : ℤ`)!
  have hB_disj : Pairwise fun w₁ w₂ : ℤ => Disjoint (B w₁) (B w₂) := by
    intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro yv hy1 hy2
    let q₁ := (T w₁).symm yv; let q₂ := (T w₂).symm yv
    have hq1 : q₁ ∈ A w₁ := hy1; have hq2 : q₂ ∈ A w₂ := hy2
    have hy1_eq : liftShiftZ w₁ q₁.1 = yv.1 := congrArg Prod.fst ((T w₁).apply_symm_apply yv)
    have hy2_eq : liftShiftZ w₂ q₂.1 = yv.1 := congrArg Prod.fst ((T w₂).apply_symm_apply yv)
    have hv1_eq : SL.H q₁.1 w₁ + q₁.2 = yv.2 := congrArg Prod.snd ((T w₁).apply_symm_apply yv)
    have hv2_eq : SL.H q₂.1 w₂ + q₂.2 = yv.2 := congrArg Prod.snd ((T w₂).apply_symm_apply yv)
    have hH1 : ∀ t : ℤ, SL.H q₁.1 (t + w₁) + q₁.2 = SL.H yv.1 t + yv.2 := fun t => by
      rw [← hy1_eq, H_shiftZ]; linarith [hv1_eq]
    have hH2 : ∀ t : ℤ, SL.H q₂.1 (t + w₂) + q₂.2 = SL.H yv.1 t + yv.2 := fun t => by
      rw [← hy2_eq, H_shiftZ]; linarith [hv2_eq]
    let l₁ := firstDropSide (SL.H q₁.1) (-1) q₁.2; let r₁ := firstDropSide (SL.H q₁.1) 1 q₁.2
    let l₂ := firstDropSide (SL.H q₂.1) (-1) q₂.2; let r₂ := firstDropSide (SL.H q₂.1) 1 q₂.2
    have hsp1 := lowerPairMap_spec SL hD.le hq1.1.1 hq1.1.2.1 hq1.1.2.2.2.1; dsimp only at hsp1
    have hsp2 := lowerPairMap_spec SL hD.le hq2.1.1 hq2.1.2.1 hq2.1.2.2.2.1; dsimp only at hsp2
    have hP1 := valleyPDate_mem_lowerPair SL hD.le hq1.1.1 hq1.1.2.2.2.2 hq1.1.2.1 hq1.1.2.2.2.1
    have hP2 := valleyPDate_mem_lowerPair SL hD.le hq2.1.1 hq2.1.2.2.2.2 hq2.1.2.1 hq2.1.2.2.2.1
    let a₁ : ℤ := -(l₁ : ℤ) - w₁; let b₁ : ℤ := (r₁ : ℤ) - w₁
    let a₂ : ℤ := -(l₂ : ℤ) - w₂; let b₂ : ℤ := (r₂ : ℤ) - w₂
    let Py : ℤ := valleyPDate (SL.H yv.1) yv.1.2.2
    have hPy1 : a₁ < Py ∧ Py < b₁ := by
      have hwP := hq1.2.1.1; rw [hy1_eq] at hwP; dsimp only [a₁, b₁, l₁, r₁, Py]; omega
    have hPy2 : a₂ < Py ∧ Py < b₂ := by
      have hwP := hq2.2.1.1; rw [hy2_eq] at hwP; dsimp only [a₂, b₂, l₂, r₂, Py]; omega
    have hfp1 := isFinitePair_pairLag (by have := hsp1.1; have := hsp1.2.1; have := hsp1.2.2.1; omega :
      2 ≤ pairLag (SL.H (lowerPairMap SL q₁).1) (lowerPairMap SL q₁).2)
    have hfp2 := isFinitePair_pairLag (by have := hsp2.1; have := hsp2.2.1; have := hsp2.2.2.1; omega :
      2 ≤ pairLag (SL.H (lowerPairMap SL q₂).1) (lowerPairMap SL q₂).2)
    have ha1_lt : SL.H yv.1 a₁ + yv.2 < 0 := by
      have h1 := hH1 a₁; rw [show a₁ + w₁ = -(l₁ : ℤ) by dsimp only [a₁]; ring] at h1
      have h2 := lowerPairMap_H_sub SL q₁ 0; rw [SL.H_zero, zero_sub, zero_sub] at h2; linarith [hfp1.2.1]
    have ha2_lt : SL.H yv.1 a₂ + yv.2 < 0 := by
      have h1 := hH2 a₂; rw [show a₂ + w₂ = -(l₂ : ℤ) by dsimp only [a₂]; ring] at h1
      have h2 := lowerPairMap_H_sub SL q₂ 0; rw [SL.H_zero, zero_sub, zero_sub] at h2; linarith [hfp2.2.1]
    have hint1 : ∀ t : ℤ, a₁ < t → t < b₁ → 0 < SL.H yv.1 t + yv.2 := fun t ht1 ht2 => by
      have h1 := hH1 t
      let idx : ℕ := (t - a₁).toNat
      have hpos := hfp1.2.2.2 idx (by dsimp only [idx]; omega) (by have := hsp1.2.2.1; dsimp only [idx, a₁, b₁, l₁, r₁]; omega)
      have h2 := lowerPairMap_H_sub SL q₁ (idx : ℤ)
      have hsub : (idx : ℤ) - (l₁ : ℤ) = t + w₁ := by dsimp only [idx, a₁]; omega
      rw [hsub] at h2; linarith
    have hint2 : ∀ t : ℤ, a₂ < t → t < b₂ → 0 < SL.H yv.1 t + yv.2 := fun t ht1 ht2 => by
      have h1 := hH2 t
      let idx : ℕ := (t - a₂).toNat
      have hpos := hfp2.2.2.2 idx (by dsimp only [idx]; omega) (by have := hsp2.2.2.1; dsimp only [idx, a₂, b₂, l₂, r₂]; omega)
      have h2 := lowerPairMap_H_sub SL q₂ (idx : ℤ)
      have hsub : (idx : ℤ) - (l₂ : ℤ) = t + w₂ := by dsimp only [idx, a₂]; omega
      rw [hsub] at h2; linarith
    have ha_eq : a₁ = a₂ := by
      by_contra hnea
      rcases lt_or_gt_of_ne hnea with hlt | hgt
      · linarith [ha2_lt, hint1 a₂ hlt (lt_trans hPy2.1 hPy1.2)]
      · linarith [ha1_lt, hint2 a₁ hgt (lt_trans hPy1.1 hPy2.2)]
    have hp_eq : lowerPairMap SL q₁ = lowerPairMap SL q₂ := by
      apply Prod.ext
      · change liftShiftZ (-(l₁ : ℤ)) q₁.1 = liftShiftZ (-(l₂ : ℤ)) q₂.1
        have h1 : liftShiftZ (-(l₁ : ℤ)) q₁.1 = liftShiftZ a₁ yv.1 := by
          rw [← hy1_eq, liftShiftZ_add]; congr 1; dsimp only [a₁]; ring
        have h2 : liftShiftZ (-(l₂ : ℤ)) q₂.1 = liftShiftZ a₂ yv.1 := by
          rw [← hy2_eq, liftShiftZ_add]; congr 1; dsimp only [a₂]; ring
        rw [h1, h2, ha_eq]
      · change -q₁.2 - SL.H q₁.1 (-(l₁ : ℤ)) = -q₂.2 - SL.H q₂.1 (-(l₂ : ℤ))
        have h1 := hH1 a₁; rw [show a₁ + w₁ = -(l₁ : ℤ) by dsimp only [a₁]; ring] at h1
        have h2 := hH2 a₂; rw [show a₂ + w₂ = -(l₂ : ℤ) by dsimp only [a₂]; ring] at h2
        rw [ha_eq] at h1; linarith
    have hl_ne : l₂ ≠ l₁ := by dsimp only [a₁, a₂] at ha_eq; omega
    have hl2_lt : l₂ < pairLag (SL.H (lowerPairMap SL q₁).1) (lowerPairMap SL q₁).2 := by
      rw [hp_eq]; have := hsp2.2.1; have := hsp2.2.2.1; dsimp only [l₂, r₂]; omega
    exact not_valleyCount_at_other_of_lowerPair SL hD.le le_rfl hq1.1.1 hq1.1.2.1 hq1.1.2.2.2.1 hq1.1.2.2.1
      l₂ hsp2.1 hl2_lt hl_ne (hp_eq ▸ ⟨hsp2.2.2.2.2.2.2.2.2.1, hsp2.2.2.2.2.2.2.2.2.2⟩)
  let Target : Set (LiftState Torus × ℝ) :=
    { yv | ENNReal.ofReal d < valleySmallerRise (SL.H yv.1) yv.1.2.2 ∧
      valleySmallerRise (SL.H yv.1) yv.1.2.2 ≤ ENNReal.ofReal D ∧
      |yv.2| ≤ (valleySmallerRise (SL.H yv.1) yv.1.2.2).toReal / β }
  have hB_sub : ∀ w : ℤ, B w ⊆ Target := fun w yv hy => by
    have hy_shift : liftShiftZ w ((T w).symm yv).1 = yv.1 := congrArg Prod.fst ((T w).apply_symm_apply yv)
    have hv_eq : SL.H ((T w).symm yv).1 w + ((T w).symm yv).2 = yv.2 := congrArg Prod.snd ((T w).apply_symm_apply yv)
    have hbw_eq : valleyRiseAt SL ((T w).symm yv).1 w = valleySmallerRise (SL.H yv.1) yv.1.2.2 := by
      unfold valleyRiseAt; rw [hy_shift]
    have h1 := hy.2.2.1; rw [hbw_eq] at h1
    have h2 := hy.2.2.2; rw [hbw_eq] at h2
    have h3 := hy.2.1.2.2.2; rw [hv_eq, hbw_eq] at h3
    have hfin : valleySmallerRise (SL.H yv.1) yv.1.2.2 ≠ ⊤ := (lt_of_le_of_lt h2 ENNReal.ofReal_lt_top).ne
    have h3' : β * |yv.2| ≤ (valleySmallerRise (SL.H yv.1) yv.1.2.2).toReal := by
      have := ENNReal.toReal_mono hfin h3
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    exact ⟨h1, h2, (le_div_iff₀' hβ).mpr h3'⟩
  have hBm : ∀ w : ℤ, MeasurableSet (B w) := fun w => (T w).symm.measurable (hAm_all w)
  have hTarget_m : MeasurableSet Target :=
    (measurableSet_lt measurable_const ((measurable_valleySmallerRise SL).comp measurable_fst)).inter
      ((measurableSet_le ((measurable_valleySmallerRise SL).comp measurable_fst) measurable_const).inter
        (measurableSet_le measurable_snd.abs
          ((ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst)).div_const β)))
  calc valleyMeas SL D (GoodFin ∩ SmallOv)
      = (SL.ν.prod (volume : Measure ℝ)) ((GoodFin ∩ SmallOv) ∩ valleyDom SL D) := by
          rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
    _ ≤ ∑' w : ℤ, (SL.ν.prod (volume : Measure ℝ)) (A w) := (measure_mono hsub_A).trans (measure_iUnion_le A)
    _ = ∑' w : ℤ, (SL.ν.prod (volume : Measure ℝ)) (B w) := tsum_congr hA_eq_B
    _ = (SL.ν.prod (volume : Measure ℝ)) (⋃ w : ℤ, B w) := (measure_iUnion hB_disj hBm).symm
    _ ≤ (SL.ν.prod (volume : Measure ℝ)) Target := measure_mono (iUnion_subset hB_sub)
    _ = ENNReal.ofReal (2 / β) *
          ∫⁻ y in { y : LiftState Torus | ENNReal.ofReal d < valleySmallerRise (SL.H y) y.2.2 ∧
            valleySmallerRise (SL.H y) y.2.2 ≤ ENNReal.ofReal D },
            valleySmallerRise (SL.H y) y.2.2 ∂SL.ν := by
        have : IsProbabilityMeasure SL.ν := SL.isProb
        have hP_m : MeasurableSet { y : LiftState Torus | ENNReal.ofReal d < valleySmallerRise (SL.H y) y.2.2 ∧
            valleySmallerRise (SL.H y) y.2.2 ≤ ENNReal.ofReal D } :=
          (measurableSet_lt measurable_const (measurable_valleySmallerRise SL)).inter
            (measurableSet_le (measurable_valleySmallerRise SL) measurable_const)
        rw [Measure.prod_apply hTarget_m, ← lintegral_indicator hP_m, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        by_cases hy : ENNReal.ofReal d < valleySmallerRise (SL.H y) y.2.2 ∧
            valleySmallerRise (SL.H y) y.2.2 ≤ ENNReal.ofReal D
        · rw [Set.indicator_of_mem (show y ∈ { y : LiftState Torus | ENNReal.ofReal d < valleySmallerRise (SL.H y) y.2.2 ∧
            valleySmallerRise (SL.H y) y.2.2 ≤ ENNReal.ofReal D } from hy)]
          have hfin : valleySmallerRise (SL.H y) y.2.2 ≠ ⊤ := (lt_of_le_of_lt hy.2 ENNReal.ofReal_lt_top).ne
          set r₀ : ℝ := (valleySmallerRise (SL.H y) y.2.2).toReal
          have hS : Prod.mk y ⁻¹' Target = Icc (-(r₀ / β)) (r₀ / β) := by
            ext v; simp only [mem_preimage, Target, mem_ofPred_eq, mem_Icc, hy, true_and, abs_le, r₀]
          rw [hS, Real.volume_Icc, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        · rw [Set.indicator_of_notMem (show y ∉ { y : LiftState Torus | ENNReal.ofReal d < valleySmallerRise (SL.H y) y.2.2 ∧
            valleySmallerRise (SL.H y) y.2.2 ≤ ENNReal.ofReal D } from hy), mul_zero]
          have hS : Prod.mk y ⁻¹' Target = ∅ := by
            ext v; simp only [mem_preimage, Target, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨h1, h2, _⟩; exact hy ⟨h1, h2⟩
          rw [hS, measure_empty]

/-- Case 2 of `R12` eq. (8) (`D < b_w`): greedy interval covering on each `x`-fiber yields
`ω(BigOv) ≤ 2 * (max (1 / β) (2 / θ) + 2) * ω(BadV)` (`R12` L110–113). -/
lemma bigOverlap_mass_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D θ β : ℝ} (hD : 0 < D) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 8) (hβ : 0 < β) :
    let K : ℝ := max (1 / β) (2 / θ) + 1
    let BigOv : Set (LiftState Torus × ℝ) :=
      { q | ∃ w : ℤ, IsOverlapWitness SL θ β q w ∧ ENNReal.ofReal D < valleyRiseAt SL q.1 w }
    let BadV : Set (LiftState Torus × ℝ) :=
      { q | ¬ lowerPairFinite SL q ∨ valleyCount SL 1 D (lowerPairMap SL q) ≠ 1 }
    valleyMeas SL D BigOv ≤ ENNReal.ofReal (2 * (K + 1)) * valleyMeas SL D BadV := by
  intro K BigOv BadV
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    have : (0 : ℝ) ≤ 2 / θ := by positivity
    linarith [le_max_right (1 / β) (2 / θ)]
  have hBig_m : MeasurableSet BigOv := measurableSet_hasOverlapViolation SL θ β D
  have hBad_m : MeasurableSet BadV :=
    (measurableSet_lowerPairFinite SL).compl.union
      (((measurableSet_singleton 1).preimage (measurable_valleyCount SL 1 D)).preimage (measurable_lowerPairMap SL)).compl
  have hae_fin_all : ∀ᵐ x ∂SL.ν, ∀ w : ℤ, valleyRiseAt SL x w ≠ ⊤ := by
    rw [ae_all_iff]; intro w
    have h0 : SL.ν { y | valleySmallerRise (SL.H y) y.2.2 = ⊤ } = 0 := by
      simpa only [ae_iff, not_ne_iff] using (ae_firstLowerDist_left_pos SL).2
    have hm_top : MeasurableSet { y : LiftState Torus | valleySmallerRise (SL.H y) y.2.2 = ⊤ } :=
      (measurableSet_singleton ⊤).preimage (measurable_valleySmallerRise SL)
    have hpre : SL.ν ((liftShiftZ w) ⁻¹' { y | valleySmallerRise (SL.H y) y.2.2 = ⊤ }) = 0 := by
      rw [(liftShiftZ_mp SL w).measure_preimage hm_top.nullMeasurableSet]
      exact h0
    rw [ae_iff]; convert hpre using 2; ext a; simp [valleyRiseAt]
  have hae_inj : ∀ᵐ x ∂SL.ν, Function.Injective x.2.2 := by
    obtain ⟨_, hnull_inj, _, _⟩ := prod_null_tie_and_inj SL
    have h0 : SL.ν { x | ¬ Function.Injective x.2.2 } = 0 := by
      have : IsProbabilityMeasure SL.ν := SL.isProb
      have h1 : (SL.ν.prod (volume : Measure ℝ)) ({ x | ¬ Function.Injective x.2.2 } ×ˢ Ioo (0 : ℝ) 1) = 0 :=
        measure_mono_null (fun q hq => hq.1) hnull_inj
      rw [Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one] at h1
      exact h1
    simpa only [ae_iff, not_not] using h0
  rw [valleyMeas, Measure.restrict_apply hBig_m, Measure.restrict_apply hBad_m,
    Measure.prod_apply (hBig_m.inter (measurableSet_valleyDom SL D)),
    Measure.prod_apply (hBad_m.inter (measurableSet_valleyDom SL D)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((hae_fin_all.and hae_inj).mono fun x ⟨hfin_all, hrinj⟩ => ?_)
  by_cases hxD : ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2
  · set b₀ : ℝ := (valleySmallerRise (SL.H x) x.2.2).toReal
    have hb0_fin : valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := by simpa [valleyRiseAt, liftShiftZ_zero] using hfin_all 0
    have hb0_eq : valleySmallerRise (SL.H x) x.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hb0_fin).symm
    have hDb0 : D < b₀ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD.le).mp (hb0_eq ▸ hxD)
    let P_x : ℤ → Prop := fun w =>
      w + valleyPDate (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2 = valleyPDate (SL.H x) x.2.2 ∧
      -(1 - θ / 2) * b₀ ≤ SL.H x w ∧ SL.H x w ≤ -(θ / 2) * b₀ ∧
      ENNReal.ofReal D < valleyRiseAt SL x w
    let l : ℤ → ℝ := fun w => -SL.H x w
    let r : ℤ → ℝ := fun w => min b₀ (-SL.H x w + (valleyRiseAt SL x w).toReal)
    have hlr : ∀ w : ℤ, P_x w → l w < r w := fun w hw => by
      have hbw_pos : 0 < (valleyRiseAt SL x w).toReal :=
        lt_trans hD ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD.le).mp ((ENNReal.ofReal_toReal (hfin_all w)).symm ▸ hw.2.2.2))
      dsimp only [l, r]; exact lt_min (by nlinarith [hw.2.1, hDb0]) (by linarith)
    have hsub_K : Prod.mk x ⁻¹' (BigOv ∩ valleyDom SL D) ⊆
        ⋃ w : ℤ, ⋃ (_ : P_x w), Icc ((l w + r w) / 2 - K * (r w - l w)) ((l w + r w) / 2 + K * (r w - l w)) := by
      intro u ⟨⟨w, hw, hwD⟩, hdom⟩
      have hPw : P_x w := ⟨hw.1, hw.2.1, hw.2.2.1, hwD⟩
      have hu0 : 0 < u := hdom.2.1
      have hub : u < b₀ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0.le).mp (hb0_eq ▸ hdom.2.2)
      have hbw_ge : β * |SL.H x w + u| ≤ (valleyRiseAt SL x w).toReal := by
        have := ENNReal.toReal_mono (hfin_all w) hw.2.2.2
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hdist_u : |u - l w| ≤ min b₀ ((valleyRiseAt SL x w).toReal / β) := by
        dsimp only [l]; rw [sub_neg_eq_add, add_comm]
        exact le_min (by rw [abs_le]; constructor <;> nlinarith [hw.2.1, hw.2.2.1, hDb0]) ((le_div_iff₀' hβ).mpr hbw_ge)
      have hL_ge : min (θ / 2 * b₀) (valleyRiseAt SL x w).toReal ≤ r w - l w := by
        dsimp only [l, r]; rw [← min_sub_sub_right]
        exact min_le_min (by nlinarith [hw.2.1]) (by linarith)
      have hdist_K : |u - l w| ≤ (K - 1 / 2) * (r w - l w) := by
        by_cases hcmp : (valleyRiseAt SL x w).toReal ≤ θ / 2 * b₀
        · have hL' : (valleyRiseAt SL x w).toReal ≤ r w - l w := (min_eq_right hcmp) ▸ hL_ge
          have hK_ge : 1 / β ≤ K - 1 / 2 := by dsimp only [K]; linarith [le_max_left (1 / β) (2 / θ)]
          calc |u - l w| ≤ (valleyRiseAt SL x w).toReal / β := hdist_u.trans (min_le_right _ _)
            _ = (1 / β) * (valleyRiseAt SL x w).toReal := by ring
            _ ≤ (K - 1 / 2) * (r w - l w) := mul_le_mul hK_ge hL' ENNReal.toReal_nonneg (by linarith)
        · push Not at hcmp
          have hL' : θ / 2 * b₀ ≤ r w - l w := (min_eq_left hcmp.le) ▸ hL_ge
          have hK_ge : 2 / θ ≤ K - 1 / 2 := by dsimp only [K]; linarith [le_max_right (1 / β) (2 / θ)]
          have hb_eq : b₀ = (2 / θ) * (θ / 2 * b₀) := by field_simp [hθ0.ne']
          calc |u - l w| ≤ b₀ := hdist_u.trans (min_le_left _ _)
            _ = (2 / θ) * (θ / 2 * b₀) := hb_eq
            _ ≤ (K - 1 / 2) * (r w - l w) := mul_le_mul hK_ge hL' (by positivity) (by linarith)
      refine mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hPw, ?_⟩⟩
      have hL_pos : 0 < r w - l w := sub_pos.mpr (hlr w hPw)
      have h1 := (abs_le.mp hdist_K).1; have h2 := (abs_le.mp hdist_K).2
      constructor <;> linarith
    let Tie_x : Set ℝ := { u | ∃ t : ℤ, SL.H x t = -u }
    have hTie0 : (volume : Measure ℝ) Tie_x = 0 := by
      have heq : Tie_x = ⋃ t : ℤ, {-SL.H x t} := by
        ext u; simp only [Tie_x, mem_ofPred_eq, mem_iUnion, mem_singleton_iff]
        constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by linarith⟩
      rw [heq]; exact measure_iUnion_null fun t => Real.volume_singleton
    have hsub_Bad : (⋃ w : ℤ, ⋃ (_ : P_x w), Ioo (l w) (r w)) ⊆
        (Prod.mk x ⁻¹' (BadV ∩ valleyDom SL D)) ∪ Tie_x := by
      intro u hu
      simp only [mem_iUnion, exists_prop] at hu
      obtain ⟨w, hPw, hlu, hur⟩ := hu
      by_cases htie : u ∈ Tie_x
      · exact Or.inr htie
      · left
        have hno : ∀ t : ℤ, SL.H x t ≠ -u := fun t ht => htie ⟨t, ht⟩
        have hu_pos : 0 < u := lt_of_le_of_lt (by dsimp only [l]; nlinarith [hPw.2.2.1, hDb0]) hlu
        have hu_lt_b : u < b₀ := lt_of_lt_of_le hur (min_le_left _ _)
        have hdom_u : (x, u) ∈ valleyDom SL D :=
          ⟨hxD, hu_pos, hb0_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hu_lt_b⟩
        refine ⟨?_, hdom_u⟩
        by_contra hgood
        simp only [BadV, mem_ofPred_eq, not_or, not_not] at hgood
        obtain ⟨hfin_u, hN1_u⟩ := hgood
        have hsp := lowerPairMap_spec SL hD.le hdom_u hfin_u hno; dsimp only at hsp
        let l_u := firstDropSide (SL.H x) (-1) u; let r_u := firstDropSide (SL.H x) 1 u
        have hP_in := valleyPDate_mem_lowerPair SL hD.le hdom_u hrinj hfin_u hno
        have hw_ne0 : w ≠ 0 := by intro h0; subst h0; dsimp only [P_x] at hPw; rw [SL.H_zero] at hPw; nlinarith [hPw.2.2.1, hDb0]
        have hH_w_gt : -u < SL.H x w := by dsimp only [l] at hlu; linarith
        have hfp := isFinitePair_pairLag (by have := hsp.1; have := hsp.2.1; have := hsp.2.2.1; omega :
          2 ≤ pairLag (SL.H (lowerPairMap SL (x, u)).1) (lowerPairMap SL (x, u)).2)
        have hH_endL : SL.H x (-(l_u : ℤ)) < -u := by
          have h0 := lowerPairMap_H_sub SL (x, u) 0; rw [SL.H_zero, zero_sub, zero_sub] at h0; linarith [hfp.2.1]
        have hH_endR : SL.H x (r_u : ℤ) < -u := by
          have h0 := lowerPairMap_H_sub SL (x, u) (pairLag (SL.H (lowerPairMap SL (x, u)).1) (lowerPairMap SL (x, u)).2 : ℤ)
          have hsub : (pairLag (SL.H (lowerPairMap SL (x, u)).1) (lowerPairMap SL (x, u)).2 : ℤ) - (l_u : ℤ) = (r_u : ℤ) := by
            have := hsp.2.2.1; dsimp only [l_u, r_u]; omega
          rw [hsub] at h0; linarith [hfp.2.2.1]
        have hrinj_w : Function.Injective (liftShiftZ w x).2.2 := fun s t hst => by
          have := hrinj (show x.2.2 (s + w) = x.2.2 (t + w) from hst); omega
        have hPw_dir : valleyPDir (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2 = -1 ∨
            valleyPDir (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2 = 1 := by unfold valleyPDir valleyQDir; split_ifs <;> simp
        have hfd_w_ge2 : 2 ≤ firstLowerDist (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2
            (valleyPDir (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2) := by
          by_contra hlt; push Not at hlt
          have hd01 : firstLowerDist (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2
              (valleyPDir (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2) = 0 ∨
              firstLowerDist (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2
              (valleyPDir (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2) = 1 := by omega
          rcases hd01 with hd0 | hd1
          · have hP0 : valleyPDate (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2 = 0 := by
              unfold valleyPDate sidePeakDate; simp [hd0]
            have hwxP : w = valleyPDate (SL.H x) x.2.2 := by linarith [hPw.1, hP0]
            have hHP_pos : 0 < SL.H x (valleyPDate (SL.H x) x.2.2) := by
              have hPdir0 : valleyPDir (SL.H x) x.2.2 = -1 ∨ valleyPDir (SL.H x) x.2.2 = 1 := by unfold valleyPDir valleyQDir; split_ifs <;> simp
              have hpk_u := lowerPair_peaks_and_piece_shape SL hD.le hdom_u hrinj hfin_u hno hN1_u
              have hd0_ge2 : 2 ≤ firstLowerDist (SL.H x) x.2.2 (valleyPDir (SL.H x) x.2.2) := by
                rcases hPdir0 with hdir | hdir <;> rw [hdir]; exact hpk_u.1.1; exact hpk_u.2.1.1
              have hsp0 := sidePeakDate_spec hPdir0 hrinj (SL.H_zero x) hd0_ge2
              have h2 : ENNReal.ofReal D < sideRise (SL.H x) x.2.2 (valleyPDir (SL.H x) x.2.2) := by
                rcases hPdir0 with hdir | hdir <;> rw [hdir]
                · exact lt_of_lt_of_le hxD (min_le_left _ _)
                · exact lt_of_lt_of_le hxD (min_le_right _ _)
              exact lt_trans hD ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD.le).mp (hsp0.2.1.symm ▸ h2))
            rw [← hwxP] at hHP_pos; nlinarith [hPw.2.2.1, hDb0]
          · have hsr0 : sideRise (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2
                (valleyPDir (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2) = 0 := by
              unfold sideRise; simp [hd1]
            have hbw0 : valleyRiseAt SL x w = 0 := by
              unfold valleyRiseAt valleySmallerRise
              rcases hPw_dir with hdir | hdir <;> rw [hdir] at hsr0
              · rw [hsr0]; exact min_eq_left bot_le
              · rw [hsr0]; exact min_eq_right bot_le
            exact not_lt_of_ge bot_le (hbw0 ▸ (ENNReal.ofReal_pos.mpr hD).trans hPw.2.2.2)
        have hconn : ∀ t : ℤ, min w (valleyPDate (SL.H x) x.2.2) ≤ t → t ≤ max w (valleyPDate (SL.H x) x.2.2) →
            -u < SL.H x t := fun t ht1 ht2 => by
          by_cases htw : t = w
          · exact htw ▸ hH_w_gt
          · obtain ⟨mP, hmP1, hmPlt, hmPeq⟩ := (sidePeakDate_spec hPw_dir hrinj_w (SL.H_zero _) hfd_w_ge2).1
            have hPeq : valleyPDate (SL.H x) x.2.2 - w = valleyPDir (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2 * (mP : ℤ) := by
              have := hPw.1; change w + sidePeakDate _ _ _ = _ at this; rw [hmPeq] at this; omega
            have hdist_lt : (t - w).natAbs < firstLowerDist (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2
                (valleyPDir (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2) := by
              rcases hPw_dir with hdir | hdir <;> rw [hdir] at hPeq hmPlt ⊢ <;> omega
            have hdir_eq : valleyPDir (SL.H (liftShiftZ w x)) (liftShiftZ w x).2.2 * ((t - w).natAbs : ℤ) = t - w := by
              rcases hPw_dir with hdir | hdir <;> rw [hdir] at hPeq ⊢ <;> omega
            have hnot_lt := (firstLowerDist_spec (rfl : firstLowerDist _ _ _ = _) (by omega)).2 (t - w).natAbs (by omega) hdist_lt
            rw [hdir_eq, lexLt_shiftZ, sub_add_cancel, zero_add] at hnot_lt
            have hge : SL.H x w ≤ SL.H x t := by
              by_contra hlt; push Not at hlt; exact hnot_lt (Or.inl hlt)
            linarith
        have hw_in : -(l_u : ℤ) < w ∧ w < (r_u : ℤ) := by
          constructor
          · by_contra hle; push Not at hle
            linarith [hH_endL, hconn (-(l_u : ℤ)) (min_le_of_left_le hle) (le_max_of_le_right hP_in.1.le)]
          · by_contra hle; push Not at hle
            linarith [hH_endR, hconn (r_u : ℤ) (min_le_of_right_le hP_in.2.le) (le_max_of_le_left hle)]
        let w_idx : ℕ := (w + (l_u : ℤ)).toNat
        have hw_idx_1 : 1 ≤ w_idx := by dsimp only [w_idx]; omega
        have hw_idx_lt : w_idx < pairLag (SL.H (lowerPairMap SL (x, u)).1) (lowerPairMap SL (x, u)).2 := by
          have := hsp.2.2.1; dsimp only [w_idx, l_u, r_u]; omega
        have hw_idx_ne : w_idx ≠ l_u := by dsimp only [w_idx]; omega
        have hshift_w : liftShiftZ (w_idx : ℤ) (lowerPairMap SL (x, u)).1 = liftShiftZ w x := by
          change liftShiftZ (w_idx : ℤ) (liftShiftZ (-(l_u : ℤ)) x) = liftShiftZ w x
          rw [liftShiftZ_add]; congr 1; dsimp only [w_idx]; omega
        have hrise_w : valleyRiseAt SL (lowerPairMap SL (x, u)).1 (w_idx : ℤ) = valleyRiseAt SL x w := by
          unfold valleyRiseAt; rw [hshift_w]
        have hΔ_w : SL.H (lowerPairMap SL (x, u)).1 (w_idx : ℤ) - (lowerPairMap SL (x, u)).2 = SL.H x w + u := by
          have h0 := lowerPairMap_H_sub SL (x, u) (w_idx : ℤ)
          have hsub : (w_idx : ℤ) - (l_u : ℤ) = w := by dsimp only [w_idx]; omega
          rwa [hsub] at h0
        have hΔ_le : ENNReal.ofReal (SL.H (lowerPairMap SL (x, u)).1 (w_idx : ℤ) - (lowerPairMap SL (x, u)).2) ≤
            ENNReal.ofReal 1 * valleyRiseAt SL (lowerPairMap SL (x, u)).1 (w_idx : ℤ) := by
          rw [hΔ_w, hrise_w, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_toReal (hfin_all w)]
          have h1 : u < -SL.H x w + (valleyRiseAt SL x w).toReal := lt_of_lt_of_le hur (min_le_right _ _)
          exact ENNReal.ofReal_le_ofReal (by linarith)
        exact not_valleyCount_at_other_of_lowerPair SL hD.le le_rfl hdom_u hfin_u hno hN1_u
          w_idx hw_idx_1 hw_idx_lt hw_idx_ne ⟨hrise_w.symm ▸ hPw.2.2.2, hΔ_le⟩
    calc (volume : Measure ℝ) (Prod.mk x ⁻¹' (BigOv ∩ valleyDom SL D))
        ≤ (volume : Measure ℝ) (⋃ w : ℤ, ⋃ (_ : P_x w),
            Icc ((l w + r w) / 2 - K * (r w - l w)) ((l w + r w) / 2 + K * (r w - l w))) := measure_mono hsub_K
      _ ≤ ENNReal.ofReal (2 * (K + 1)) * (volume : Measure ℝ) (⋃ w : ℤ, ⋃ (_ : P_x w), Ioo (l w) (r w)) :=
            volume_iUnion_int_enlarged_le P_x l r hlr hK1
      _ ≤ ENNReal.ofReal (2 * (K + 1)) * (volume : Measure ℝ) (Prod.mk x ⁻¹' (BadV ∩ valleyDom SL D)) := by
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            calc (volume : Measure ℝ) (⋃ w : ℤ, ⋃ (_ : P_x w), Ioo (l w) (r w))
                ≤ (volume : Measure ℝ) ((Prod.mk x ⁻¹' (BadV ∩ valleyDom SL D)) ∪ Tie_x) := measure_mono hsub_Bad
              _ ≤ (volume : Measure ℝ) (Prod.mk x ⁻¹' (BadV ∩ valleyDom SL D)) + (volume : Measure ℝ) Tie_x := measure_union_le _ _
              _ = (volume : Measure ℝ) (Prod.mk x ⁻¹' (BadV ∩ valleyDom SL D)) := by rw [hTie0, add_zero]
  · have hE : Prod.mk x ⁻¹' (BigOv ∩ valleyDom SL D) = ∅ := by
      ext u; simp only [mem_preimage, mem_inter_iff, valleyDom, mem_empty_iff_false, iff_false]
      rintro ⟨_, h1, _⟩; exact hxD h1
    rw [hE, measure_empty]; exact bot_le

end

end SmallParameterStandardMap.TwoPeak.R18
