module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c2a1_ShapeBlockNorm

@[expose] public section

/-!
# `R18` Step 7c2b1: Whole Valley Law `dω`, Upper/Lower Pair Maps & Density Identities (`R12` L30–37, L86–98)

1. `valleyPDir`, `valleyPDate`, `valleyDom SL D`, `valleyMeas SL D` (`dω = 1_{b > D} dν dx`,
   `0 < x < b`), `lowerPairFinite SL`, `lowerPairMap SL`, and `upperPairMap SL`.
2. `lowerPairMap_spec` and `map_lowerPairMap_eq_withDensity`: proves
   `Measure.map (lowerPairMap SL) ((valleyMeas SL D).restrict { q | lowerPairFinite SL q }) =
    (highPairMeas SL J).withDensity (fun p => (valleyCount SL 1 D p : ℝ≥0∞))` for `0 < J ≤ D`.
3. `map_upperPairMap_le_and_total_mass_le`: proves
   `Measure.map (upperPairMap SL) ((valleyMeas SL D).restrict { q | J ≤ b - x }) ≤ highPairMeas SL J`
   and `valleyMeas SL D univ ≤ highPairMeas SL J univ + ENNReal.ofReal (J * (5 + 24 C₂) / D)`.
4. `lowerPair_peaks_and_piece_shape` (`R12` L98): when `N_{1, D}(p) = 1`, both side peaks `P, Q`
   are finite and maximal on their respective pieces cut at `z`, `P` is the global pair peak,
   and `N_{a, (d, D]}(p) = 0` yields `Δ_i ≤ (1 + 1 / a) m_i + d` on each piece.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Valley Law `dω`, Higher Peak `P`, and Lower/Upper Pair Maps -/

/-- Direction `∈ {-1, 1}` of the larger-rise side `P` (opposite `valleyQDir`). -/
def valleyPDir (H r : ℤ → ℝ) : ℤ := -valleyQDir H r

/-- Date `P = sidePeakDate H r (valleyPDir H r)` of the larger-rise side peak. -/
def valleyPDate (H r : ℤ → ℝ) : ℤ := sidePeakDate H r (valleyPDir H r)

lemma valleyQDir_eq_neg_one_or_one (H r : ℤ → ℝ) : valleyQDir H r = -1 ∨ valleyQDir H r = 1 := by
  unfold valleyQDir; split_ifs <;> simp

lemma valleyPDir_eq_neg_one_or_one (H r : ℤ → ℝ) : valleyPDir H r = -1 ∨ valleyPDir H r = 1 := by
  unfold valleyPDir; rcases valleyQDir_eq_neg_one_or_one H r with h | h <;> rw [h] <;> simp

lemma measurable_valleyPDir {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable fun x : LiftState Torus => valleyPDir (SL.H x) x.2.2 :=
  (measurable_of_countable Neg.neg).comp (measurable_valleyQDir SL)

lemma measurable_valleyPDate {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable fun x : LiftState Torus => valleyPDate (SL.H x) x.2.2 := by
  have heq : (fun x : LiftState Torus => valleyPDate (SL.H x) x.2.2) =
      fun x => if valleyPDir (SL.H x) x.2.2 = -1 then sidePeakDate (SL.H x) x.2.2 (-1)
        else sidePeakDate (SL.H x) x.2.2 1 := funext fun x => by
    unfold valleyPDate
    rcases valleyPDir_eq_neg_one_or_one (SL.H x) x.2.2 with h | h <;> simp [h]
  rw [heq]
  exact Measurable.ite (measurable_valleyPDir SL (measurableSet_singleton (-1)))
    (measurable_sidePeakDate SL (-1)) (measurable_sidePeakDate SL 1)

/-- Domain `{ (x, x_off) | b_0(x) > D ∧ 0 < x_off < b_0(x) }` of the whole valley law `dω`. -/
def valleyDom {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (D : ℝ) : Set (LiftState Torus × ℝ) :=
  { q | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧
    0 < q.2 ∧ ENNReal.ofReal q.2 < valleySmallerRise (SL.H q.1) q.1.2.2 }

lemma measurableSet_valleyDom {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (D : ℝ) :
    MeasurableSet (valleyDom SL D) :=
  (measurableSet_lt measurable_const ((measurable_valleySmallerRise SL).comp measurable_fst)).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        ((measurable_valleySmallerRise SL).comp measurable_fst)))

/-- Whole valley law `dω = 1_{b > D} 1_{0 < x < b} dν dx` (`R12` L30). -/
def valleyMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (D : ℝ) : Measure (LiftState Torus × ℝ) :=
  (SL.ν.prod (volume : Measure ℝ)).restrict (valleyDom SL D)

/-- Finiteness of the lower excursion pair through `z = 0` at level `-x_off`. -/
def lowerPairFinite {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (q : LiftState Torus × ℝ) : Prop :=
  1 ≤ firstDropSide (SL.H q.1) (-1) q.2 ∧ 1 ≤ firstDropSide (SL.H q.1) 1 q.2

lemma measurableSet_lowerPairFinite {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    MeasurableSet { q | lowerPairFinite SL q } :=
  (measurableSet_le measurable_const (measurable_firstDropSide SL (-1))).inter
    (measurableSet_le measurable_const (measurable_firstDropSide SL 1))

/-- Left-rooted lower excursion pair through valley `z = 0` at level `-q.2`:
`reroot (-l) (q.1, -q.2)` where `l = firstDropSide (SL.H q.1) (-1) q.2`. -/
def lowerPairMap {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (q : LiftState Torus × ℝ) :
    LiftState Torus × ℝ :=
  let l := firstDropSide (SL.H q.1) (-1) q.2
  reroot SL (-(l : ℤ)) (q.1, -q.2)

lemma measurable_lowerPairMap {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable (lowerPairMap SL) :=
  measurable_of_nat_partition (measurable_firstDropSide SL (-1))
    (fun l (q : LiftState Torus × ℝ) => reroot SL (-(l : ℤ)) (q.1, -q.2))
    (fun l => (measurable_reroot SL (-(l : ℤ))).comp (measurable_fst.prodMk measurable_snd.neg))

/-- Left-rooted upper excursion pair through `Q` at height `b - q.2` (`R12` L30). -/
def upperPairMap {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (q : LiftState Torus × ℝ) :
    LiftState Torus × ℝ :=
  fromPeakEnd SL (upperPeakMap SL q)

lemma measurable_upperPairMap {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable (upperPairMap SL) :=
  (measurable_fromPeakEnd SL).comp (measurable_upperPeakMap SL)

/-! ## 2. Exact Lower-Pair Characterization & `withDensity` Identity (`R12` L88) -/

/-- Exact specification of `lowerPairMap SL q` on `valleyDom SL D` (`∀ t, H t ≠ -q.2`):
`p = lowerPairMap SL q` is a finite pair of lag `l + r ≥ 2`, has `z = l` as a counted valley
in `N_{1, D}(p)` with `Δ_l = q.2`, and has `pairHeight ≥ b + q.2 > D`. -/
lemma lowerPairMap_spec {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D : ℝ} (hD_nn : 0 ≤ D) {q : LiftState Torus × ℝ}
    (hq_dom : q ∈ valleyDom SL D) (hq_fin : lowerPairFinite SL q)
    (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2) :
    let l := firstDropSide (SL.H q.1) (-1) q.2
    let r := firstDropSide (SL.H q.1) 1 q.2
    let p := lowerPairMap SL q
    1 ≤ l ∧ 1 ≤ r ∧
    pairLag (SL.H p.1) p.2 = l + r ∧
    SL.H p.1 (l : ℤ) - p.2 = q.2 ∧
    reroot SL (l : ℤ) p = (q.1, -q.2) ∧
    (∀ s : ℕ, 1 ≤ s → s < firstLowerDist (SL.H q.1) q.1.2.2 (-1) → s < l) ∧
    (∀ s : ℕ, 1 ≤ s → s < firstLowerDist (SL.H q.1) q.1.2.2 1 → s < r) ∧
    D < pairHeight (SL.H p.1) p.2 ∧
    ENNReal.ofReal D < valleyRiseAt SL p.1 (l : ℤ) ∧
    ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) ≤ ENNReal.ofReal 1 * valleyRiseAt SL p.1 (l : ℤ) := by
  classical
  intro l r p
  have hl1 : 1 ≤ l := hq_fin.1
  have hr1 : 1 ≤ r := hq_fin.2
  have hf_spec : ∀ (dir : ℤ) (d : ℕ), firstDropSide (SL.H q.1) dir q.2 = d → 1 ≤ d →
      SL.H q.1 (dir * (d : ℤ)) < -q.2 ∧ ∀ s : ℕ, 1 ≤ s → s < d → -q.2 < SL.H q.1 (dir * (s : ℤ)) := by
    intro dir d hd hd1
    unfold firstDropSide at hd
    by_cases hex : ∃ n : ℕ, SL.H q.1 (dir * ((n + 1 : ℕ) : ℤ)) < -q.2
    · rw [dite_eq_left_of_eq_true (eq_true hex)] at hd
      have hfk : Nat.find hex = d - 1 := by omega
      refine ⟨?_, fun s hs1 hslt => ?_⟩
      · have h := Nat.find_spec hex; rwa [hfk, show (d - 1 + 1 : ℕ) = d by omega] at h
      · have hmin := Nat.find_min hex (by omega : s - 1 < Nat.find hex)
        rw [show (s - 1 + 1 : ℕ) = s by omega, not_lt] at hmin
        exact lt_of_le_of_ne hmin (hno _).symm
    · rw [dite_eq_right_of_eq_false (eq_false hex)] at hd; omega
  have hfl := hf_spec (-1) l rfl hl1
  have hfr := hf_spec 1 r rfl hr1
  have hreroot_inv : reroot SL (l : ℤ) p = (q.1, -q.2) := by
    refine Prod.ext ?_ ?_
    · change liftShiftZ (l : ℤ) (liftShiftZ (-(l : ℤ)) q.1) = q.1
      rw [liftShiftZ_add, add_neg_cancel, liftShiftZ_zero]
    · simp only [p, lowerPairMap, reroot, H_shiftZ]
      change -q.2 - SL.H q.1 (-(l : ℤ)) - (SL.H q.1 ((l : ℤ) + -(l : ℤ)) - SL.H q.1 (-(l : ℤ))) = -q.2
      rw [add_neg_cancel, SL.H_zero]; ring
  have hH_rel : ∀ i : ℤ, SL.H p.1 i - p.2 = SL.H q.1 (i - (l : ℤ)) + q.2 := fun i => by
    simp only [p, lowerPairMap, reroot, H_shiftZ, sub_eq_add_neg]; ring
  have hfp : IsFinitePair (SL.H p.1) (l + r) p.2 := by
    refine ⟨by omega, ?_, ?_, fun i hi1 hi2 => ?_⟩
    · have h1 := hH_rel 0; rw [SL.H_zero, zero_sub, zero_sub] at h1
      have h2 := hfl.1; rw [show (-1 : ℤ) * (l : ℤ) = -(l : ℤ) by ring] at h2; linarith
    · have h1 := hH_rel ((l + r : ℕ) : ℤ)
      have hcast : ((l + r : ℕ) : ℤ) - (l : ℤ) = (r : ℤ) := by omega
      rw [hcast] at h1; have h2 := hfr.1; rw [one_mul] at h2; linarith
    · have h1 := hH_rel (i : ℤ)
      rcases lt_trichotomy i l with hilt | rfl | hlt
      · have h2 := hfl.2 (l - i) (by omega) (by omega)
        rw [show (-1 : ℤ) * ((l - i : ℕ) : ℤ) = (i : ℤ) - (l : ℤ) by omega] at h2; linarith
      · rw [sub_self, SL.H_zero] at h1; linarith [hq_dom.2.1]
      · have h2 := hfr.2 (i - l) (by omega) (by omega)
        rw [one_mul, show ((i - l : ℕ) : ℤ) = (i : ℤ) - (l : ℤ) by omega] at h2; linarith
  have hlag_eq : pairLag (SL.H p.1) p.2 = l + r := (pairLag_eq_iff (by omega)).mpr hfp
  have hΔl : SL.H p.1 (l : ℤ) - p.2 = q.2 := by have := hH_rel (l : ℤ); rw [sub_self, SL.H_zero, zero_add] at this; exact this
  -- Every date strictly inside either side of `0` has `H ≥ 0 > -q.2`, so lies strictly before `l` / `r`!
  have hside_in : ∀ (dir : ℤ) (d_drop : ℕ), (dir = -1 ∨ dir = 1) →
      firstDropSide (SL.H q.1) dir q.2 = d_drop → 1 ≤ d_drop →
      ∀ s : ℕ, 1 ≤ s → s < firstLowerDist (SL.H q.1) q.1.2.2 dir → s < d_drop := by
    intro dir d_drop _ hdd hd1 s hs1 hs_lt
    by_contra hge; push Not at hge
    have hfirst := firstLowerDist_spec (rfl : firstLowerDist (SL.H q.1) q.1.2.2 dir = _) (by omega)
    have hnot := hfirst.2 d_drop hd1 (lt_of_le_of_lt hge hs_lt)
    have hdrop_lt := (hf_spec dir d_drop hdd hd1).1
    have hlt0 : lexLt (SL.H q.1) q.1.2.2 (dir * (d_drop : ℤ)) 0 := Or.inl (by rw [SL.H_zero]; linarith [hq_dom.2.1])
    exact hnot hlt0
  have hL_in := hside_in (-1) l (Or.inl rfl) rfl hl1
  have hR_in := hside_in 1 r (Or.inr rfl) rfl hr1
  -- Show `D < pairHeight (SL.H p.1) p.2` using the `Q`-side (whose rise is `> D` and finite or `⊤`!).
  have hD_lt_H : D < pairHeight (SL.H p.1) p.2 := by
    have hsr1 : ENNReal.ofReal D < sideRise (SL.H q.1) q.1.2.2 1 := lt_of_lt_of_le hq_dom.1 (min_le_right _ _)
    unfold sideRise at hsr1
    set d₁ := firstLowerDist (SL.H q.1) q.1.2.2 1
    by_cases hd₁0 : d₁ = 0
    · -- No lower rank on right: `H q.1 (r) < -q.2 < 0 = H q.1 0` IS a lower rank! Contradiction!
      exfalso
      have hhex : ∃ n : ℕ, lexLt (SL.H q.1) q.1.2.2 (1 * ((n + 1 : ℕ) : ℤ)) 0 := ⟨r - 1, Or.inl (by
        rw [SL.H_zero, show (r - 1 + 1 : ℕ) = r by omega]; linarith [hfr.1, hq_dom.2.1])⟩
      unfold d₁ firstLowerDist at hd₁0
      rw [dite_eq_left_of_eq_true (eq_true hhex)] at hd₁0; omega
    · simp only [hd₁0, ↓reduceIte] at hsr1
      rw [lt_iSup_iff] at hsr1
      obtain ⟨s, hs_gt⟩ := hsr1
      rw [lt_iSup_iff] at hs_gt
      obtain ⟨hs_ioo, hs_gt⟩ := hs_gt
      obtain ⟨hs1, hs_lt⟩ := Finset.mem_Ioo.mp hs_ioo
      have hs_lt_r : s < r := hR_in s hs1 hs_lt
      have hD_lt_Hs : D < SL.H q.1 (1 * (s : ℤ)) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD_nn).mp hs_gt
      have hle_sup : SL.H p.1 ((l + s : ℕ) : ℤ) - p.2 ≤ pairHeight (SL.H p.1) p.2 := by
        unfold pairHeight
        have hlag2 : 2 ≤ pairLag (SL.H p.1) p.2 := by omega
        simp only [hlag2]
        exact Finset.le_sup' (f := fun i : ℕ => SL.H p.1 (i : ℤ) - p.2)
          (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
      have heq_s : SL.H p.1 ((l + s : ℕ) : ℤ) - p.2 = SL.H q.1 (1 * (s : ℤ)) + q.2 := by
        have := hH_rel ((l + s : ℕ) : ℤ)
        rw [show ((l + s : ℕ) : ℤ) - (l : ℤ) = 1 * (s : ℤ) by omega] at this; exact this
      linarith [hq_dom.2.1]
  have hrise_l : valleyRiseAt SL p.1 (l : ℤ) = valleySmallerRise (SL.H q.1) q.1.2.2 := by
    unfold valleyRiseAt
    have : liftShiftZ (l : ℤ) p.1 = q.1 := congrArg Prod.fst hreroot_inv
    rw [this]
  refine ⟨hl1, hr1, hlag_eq, hΔl, hreroot_inv, hL_in, hR_in, hD_lt_H, hrise_l.symm ▸ hq_dom.1, ?_⟩
  rw [hΔl, hrise_l, ENNReal.ofReal_one, one_mul]; exact hq_dom.2.2.le

/-- Exact lower-pair pushforward identity (`R12` L88): for `0 < J ≤ D`,
`Measure.map (lowerPairMap SL) ((valleyMeas SL D).restrict { q | lowerPairFinite SL q }) =
 (highPairMeas SL J).withDensity (fun p => (valleyCount SL 1 D p : ℝ≥0∞))`. -/
theorem map_lowerPairMap_eq_withDensity {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {J D : ℝ} (hJ : 0 < J) (hJD : J ≤ D) :
    Measure.map (lowerPairMap SL) ((valleyMeas SL D).restrict { q | lowerPairFinite SL q }) =
      (highPairMeas SL J).withDensity (fun p => (valleyCount SL 1 D p : ℝ≥0∞)) := by
  classical
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  have hD_nn : 0 ≤ D := by linarith
  obtain ⟨_, _, hm_tie, hnull_tie⟩ := prod_null_tie_and_inj SL
  let NoTie : Set (LiftState Torus × ℝ) := { q | ∀ t : ℤ, SL.H q.1 t ≠ -q.2 }
  have hNoTie_m : MeasurableSet NoTie := by
    have : NoTie = { q | ∃ t : ℤ, SL.H q.1 t = -q.2 }ᶜ := by ext q; simp [NoTie]
    rw [this]; exact hm_tie.compl
  have hTie_null : μP NoTieᶜ = 0 := by
    have : NoTieᶜ = { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } := by ext q; simp [NoTie]
    rw [this]; exact hnull_tie
  ext A hA
  rw [Measure.map_apply (measurable_lowerPairMap SL) hA,
    Measure.restrict_apply (hA.preimage (measurable_lowerPairMap SL)),
    valleyMeas, Measure.restrict_apply ((hA.preimage (measurable_lowerPairMap SL)).inter (measurableSet_lowerPairFinite SL)),
    withDensity_apply _ hA]
  -- Partition LHS by `l := firstDropSide (SL.H q.1) (-1) q.2` (`l ≥ 1`) and drop `NoTieᶜ` (null).
  let DomL (l : ℕ) : Set (LiftState Torus × ℝ) :=
    { q | q ∈ NoTie ∧ q ∈ valleyDom SL D ∧ lowerPairFinite SL q ∧
      firstDropSide (SL.H q.1) (-1) q.2 = l ∧ lowerPairMap SL q ∈ A }
  have hDomL_m : ∀ l : ℕ, MeasurableSet (DomL l) := fun l =>
    hNoTie_m.inter ((measurableSet_valleyDom SL D).inter ((measurableSet_lowerPairFinite SL).inter
      (((measurableSet_singleton l).preimage (measurable_firstDropSide SL (-1))).inter
        (hA.preimage (measurable_lowerPairMap SL)))))
  have hLHS_eq : μP ((lowerPairMap SL ⁻¹' A ∩ { q | lowerPairFinite SL q }) ∩ valleyDom SL D) =
      ∑' l : ℕ, μP (DomL l) := by
    have hcov : ((lowerPairMap SL ⁻¹' A ∩ { q | lowerPairFinite SL q }) ∩ valleyDom SL D) ∩ NoTie =
        ⋃ l : ℕ, DomL l := by
      ext q; simp only [mem_inter_iff, mem_preimage, mem_iUnion, DomL, mem_ofPred_eq]
      exact ⟨fun ⟨⟨⟨hA', hfin⟩, hdom⟩, hnt⟩ => ⟨_, hnt, hdom, hfin, rfl, hA'⟩,
        fun ⟨_, hnt, hdom, hfin, _, hA'⟩ => ⟨⟨⟨hA', hfin⟩, hdom⟩, hnt⟩⟩
    have hnull_add : μP ((lowerPairMap SL ⁻¹' A ∩ { q | lowerPairFinite SL q }) ∩ valleyDom SL D) =
        μP (((lowerPairMap SL ⁻¹' A ∩ { q | lowerPairFinite SL q }) ∩ valleyDom SL D) ∩ NoTie) := by
      apply le_antisymm
      · calc _ ≤ μP (((lowerPairMap SL ⁻¹' A ∩ { q | lowerPairFinite SL q }) ∩ valleyDom SL D) ∩ NoTie) +
                μP NoTieᶜ := (measure_mono fun q hq => by
                  by_cases ht : q ∈ NoTie; exact Or.inl ⟨hq, ht⟩; exact Or.inr ht).trans (measure_union_le _ _)
          _ = _ := by rw [hTie_null, add_zero]
      · exact measure_mono inter_subset_left
    rw [hnull_add, hcov, measure_iUnion (f := DomL) (fun _ _ hne => disjoint_left.mpr fun _ h1 h2 => hne (h1.2.2.2.1.symm.trans h2.2.2.2.1)) hDomL_m]
  -- On each `l`, re-rooting by `-l` maps `DomL l` bijectively to `ImP l ⊆ highPairMeas SL J`'s domain ∩ `A`!
  let ImP (l : ℕ) : Set (LiftState Torus × ℝ) :=
    { p | p ∈ A ∧ 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 ∧
      (∀ t : ℤ, SL.H p.1 t ≠ p.2) ∧
      1 ≤ l ∧ l < pairLag (SL.H p.1) p.2 ∧
      ENNReal.ofReal D < valleyRiseAt SL p.1 (l : ℤ) ∧
      ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) < valleyRiseAt SL p.1 (l : ℤ) }
  have hImP_m : ∀ l : ℕ, MeasurableSet (ImP l) := fun l => by
    have hnoP : MeasurableSet { p : LiftState Torus × ℝ | ∀ t : ℤ, SL.H p.1 t ≠ p.2 } := by
      have : { p : LiftState Torus × ℝ | ∀ t : ℤ, SL.H p.1 t ≠ p.2 } =
          ⋂ t : ℤ, { p : LiftState Torus × ℝ | SL.H p.1 t = p.2 }ᶜ := by ext p; simp
      rw [this]
      exact MeasurableSet.iInter fun t =>
        (measurableSet_eq_fun ((SL.measurable_H t).comp measurable_fst) measurable_snd).compl
    simp only [ImP, Set.ofPred_and]
    exact hA.inter ((measurableSet_le measurable_const (measurable_pairLag SL)).inter
      ((measurableSet_le measurable_const (measurable_pairHeight SL)).inter (hnoP.inter
        ((measurableSet_le measurable_const measurable_const).inter
          ((measurableSet_lt measurable_const (measurable_pairLag SL)).inter
            ((measurableSet_lt measurable_const ((measurable_valleyRiseAt SL (l : ℤ)).comp measurable_fst)).inter
              (measurableSet_lt (ENNReal.measurable_ofReal.comp (((SL.measurable_H (l : ℤ)).comp measurable_fst).sub measurable_snd))
                ((measurable_valleyRiseAt SL (l : ℤ)).comp measurable_fst))))))))
  -- Show `μP (DomL l) = μP (ImP l)` via the measure-preserving map `q ↦ reroot (-l) (q.1, -q.2)`!
  have hpiece_eq : ∀ l : ℕ, μP (DomL l) = μP (ImP l) := fun l => by
    let φ : LiftState Torus × ℝ → LiftState Torus × ℝ := fun q => reroot SL (-(l : ℤ)) (q.1, -q.2)
    have hφ_mp : MeasurePreserving φ μP μP :=
      (reroot_mp SL (-(l : ℤ))).comp ((MeasurePreserving.id SL.ν).prod
        ⟨measurable_neg, Measure.map_neg_eq_self volume⟩)
    have hpre : φ ⁻¹' ImP l = DomL l := by
      ext q; simp only [mem_preimage, ImP, DomL, φ, mem_ofPred_eq]
      constructor
      · rintro ⟨hA', hlag2, _, hnoP, hl1, hl_lt, hgtD, hlt_b⟩
        have hreroot : reroot SL (l : ℤ) (reroot SL (-(l : ℤ)) (q.1, -q.2)) = (q.1, -q.2) := by
          refine Prod.ext (by change liftShiftZ (l : ℤ) (liftShiftZ (-(l : ℤ)) q.1) = q.1; rw [liftShiftZ_add, add_neg_cancel, liftShiftZ_zero])
            (by simp only [reroot, H_shiftZ, add_neg_cancel, SL.H_zero]; ring)
        have hH_rel : ∀ s : ℤ, SL.H (reroot SL (-(l : ℤ)) (q.1, -q.2)).1 s - (reroot SL (-(l : ℤ)) (q.1, -q.2)).2 =
            SL.H q.1 (s - (l : ℤ)) + q.2 := fun s => by simp only [reroot, H_shiftZ, sub_eq_add_neg]; ring
        have hfp := isFinitePair_pairLag hlag2
        have hq2_pos : 0 < q.2 := by
          have h1 := hfp.2.2.2 l hl1 hl_lt; have h2 := hH_rel (l : ℤ); rw [sub_self, SL.H_zero, zero_add] at h2; linarith
        have hno_q : ∀ t : ℤ, SL.H q.1 t ≠ -q.2 := fun t heq => by
          have h2 := hH_rel (t + (l : ℤ)); rw [add_sub_cancel_right] at h2
          exact hnoP (t + (l : ℤ)) (by linarith)
        have hl_eq : firstDropSide (SL.H q.1) (-1) q.2 = l := by
          have hdrop_l : SL.H q.1 ((-1 : ℤ) * (l : ℤ)) < -q.2 := by
            have h0 := hfp.2.1; have h2 := hH_rel 0; rw [SL.H_zero, zero_sub, zero_sub] at h2
            rw [show (-1 : ℤ) * (l : ℤ) = -(l : ℤ) by ring]; linarith
          have hhex : ∃ n : ℕ, SL.H q.1 ((-1 : ℤ) * ((n + 1 : ℕ) : ℤ)) < -q.2 :=
            ⟨l - 1, by rwa [show (l - 1 + 1 : ℕ) = l by omega]⟩
          unfold firstDropSide; rw [dite_eq_left_of_eq_true (eq_true hhex)]
          have hle : Nat.find hhex ≤ l - 1 := Nat.find_min' hhex (by rwa [show (l - 1 + 1 : ℕ) = l by omega])
          have hge : l - 1 ≤ Nat.find hhex := by
            by_contra hlt'; push Not at hlt'
            have hsp := Nat.find_spec hhex
            let s : ℕ := l - (Nat.find hhex + 1)
            have h1 := hfp.2.2.2 s (by omega) (by omega)
            have h2 := hH_rel (s : ℤ)
            have hcast : (s : ℤ) - (l : ℤ) = (-1 : ℤ) * ((Nat.find hhex + 1 : ℕ) : ℤ) := by omega
            rw [hcast] at h2; linarith
          omega
        have hr_ge1 : 1 ≤ firstDropSide (SL.H q.1) 1 q.2 := by
          let j0 : ℕ := pairLag (SL.H (reroot SL (-(l : ℤ)) (q.1, -q.2)).1) (reroot SL (-(l : ℤ)) (q.1, -q.2)).2
          let r_len : ℕ := j0 - l
          have hdrop_r : SL.H q.1 (1 * (r_len : ℤ)) < -q.2 := by
            have h1 := hfp.2.2.1; have h2 := hH_rel (j0 : ℤ)
            have hcast : (j0 : ℤ) - (l : ℤ) = 1 * (r_len : ℤ) := by dsimp only [r_len, j0]; omega
            rw [hcast] at h2
            exact lt_of_le_of_ne (by linarith) (hno_q (1 * (r_len : ℤ)))
          have hhex : ∃ n : ℕ, SL.H q.1 (1 * ((n + 1 : ℕ) : ℤ)) < -q.2 :=
            ⟨r_len - 1, by rwa [show (r_len - 1 + 1 : ℕ) = r_len by omega]⟩
          unfold firstDropSide; rw [dite_eq_left_of_eq_true (eq_true hhex)]; omega
        have hrise_eq : valleyRiseAt SL (reroot SL (-(l : ℤ)) (q.1, -q.2)).1 (l : ℤ) =
            valleySmallerRise (SL.H q.1) q.1.2.2 := by
          unfold valleyRiseAt; rw [show liftShiftZ (l : ℤ) (reroot SL (-(l : ℤ)) (q.1, -q.2)).1 = q.1 from congrArg Prod.fst hreroot]
        have hΔl_eq : SL.H (reroot SL (-(l : ℤ)) (q.1, -q.2)).1 (l : ℤ) - (reroot SL (-(l : ℤ)) (q.1, -q.2)).2 = q.2 := by
          have := hH_rel (l : ℤ); rw [sub_self, SL.H_zero, zero_add] at this; exact this
        rw [hrise_eq] at hgtD hlt_b; rw [hΔl_eq] at hlt_b
        exact ⟨hno_q, ⟨hgtD, hq2_pos, hlt_b⟩, ⟨hl_eq ▸ hl1, hr_ge1⟩, hl_eq, by unfold lowerPairMap; rw [hl_eq]; exact hA'⟩
      · rintro ⟨hno_q, hdom, hfin, hl_eq, hA'⟩
        have hsp := lowerPairMap_spec SL hD_nn hdom hfin hno_q
        dsimp only at hsp
        have hmap_eq : lowerPairMap SL q = reroot SL (-(l : ℤ)) (q.1, -q.2) := by unfold lowerPairMap; rw [hl_eq]
        rw [hmap_eq] at hsp hA'
        have hnoP : ∀ t : ℤ, SL.H (reroot SL (-(l : ℤ)) (q.1, -q.2)).1 t ≠ (reroot SL (-(l : ℤ)) (q.1, -q.2)).2 := fun t heq => by
          have h1 : SL.H (reroot SL (-(l : ℤ)) (q.1, -q.2)).1 t - (reroot SL (-(l : ℤ)) (q.1, -q.2)).2 =
              SL.H q.1 (t - (l : ℤ)) + q.2 := by simp only [reroot, H_shiftZ, sub_eq_add_neg]; ring
          exact hno_q (t - (l : ℤ)) (by linarith)
        have hrise_eq : valleyRiseAt SL (reroot SL (-(l : ℤ)) (q.1, -q.2)).1 (l : ℤ) =
            valleySmallerRise (SL.H q.1) q.1.2.2 := by
          unfold valleyRiseAt; rw [show liftShiftZ (l : ℤ) (reroot SL (-(l : ℤ)) (q.1, -q.2)).1 = q.1 from by
            change liftShiftZ (l : ℤ) (liftShiftZ (-(l : ℤ)) q.1) = q.1; rw [liftShiftZ_add, add_neg_cancel, liftShiftZ_zero]]
        refine ⟨hA', by have := hsp.1; have := hsp.2.1; omega, hJD.trans hsp.2.2.2.2.2.2.2.1.le, hnoP,
          hl_eq ▸ hsp.1, by have := hsp.2.1; omega, hrise_eq.symm ▸ hdom.1, ?_⟩
        have hΔl_eq' : SL.H (reroot SL (-(l : ℤ)) (q.1, -q.2)).1 (l : ℤ) - (reroot SL (-(l : ℤ)) (q.1, -q.2)).2 = q.2 := by
          have := hsp.2.2.2.1; rwa [hl_eq] at this
        rw [hrise_eq, hΔl_eq']; exact hdom.2.2
    rw [← hpre, hφ_mp.measure_preimage (hImP_m l).nullMeasurableSet]
  rw [hLHS_eq]; simp_rw [hpiece_eq]
  -- Evaluate the RHS `∫⁻ p in A, valleyCount SL 1 D p ∂(highPairMeas SL J)` as `∑' l, μP (ImP l)`!
  have hNull_eq_pair : highPairMeas SL J { p | ∃ t : ℤ, SL.H p.1 t = p.2 } = 0 := by
    have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } :=
      (measurableSet_le measurable_const (measurable_pairLag SL)).inter
        (measurableSet_le measurable_const (measurable_pairHeight SL))
    rw [highPairMeas, Measure.restrict_apply' hdom_m]
    refine measure_mono_null inter_subset_left ?_
    have hpre : { p : LiftState Torus × ℝ | ∃ t : ℤ, SL.H p.1 t = p.2 } =
        (fun p : LiftState Torus × ℝ => (p.1, -p.2)) ⁻¹' { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } := by
      ext p; simp
    have hmp_neg : MeasurePreserving (fun p : LiftState Torus × ℝ => (p.1, -p.2)) μP μP :=
      (MeasurePreserving.id SL.ν).prod ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
    rw [hpre, hmp_neg.measure_preimage hm_tie.nullMeasurableSet]; exact hnull_tie
  have hNull_bnd : highPairMeas SL J { p | ∃ l : ℕ, 1 ≤ l ∧ l < pairLag (SL.H p.1) p.2 ∧
      ENNReal.ofReal D < valleyRiseAt SL p.1 (l : ℤ) ∧
      ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) = valleyRiseAt SL p.1 (l : ℤ) } = 0 := by
    have hsub : { p : LiftState Torus × ℝ | ∃ l : ℕ, 1 ≤ l ∧ l < pairLag (SL.H p.1) p.2 ∧
        ENNReal.ofReal D < valleyRiseAt SL p.1 (l : ℤ) ∧
        ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) = valleyRiseAt SL p.1 (l : ℤ) } ⊆
        ⋃ l : ℕ, { p | ENNReal.ofReal D < valleyRiseAt SL p.1 (l : ℤ) ∧
          ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) = valleyRiseAt SL p.1 (l : ℤ) } :=
      fun p ⟨l, _, _, h3, h4⟩ => mem_iUnion.mpr ⟨l, h3, h4⟩
    have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } :=
      (measurableSet_le measurable_const (measurable_pairLag SL)).inter
        (measurableSet_le measurable_const (measurable_pairHeight SL))
    refine measure_mono_null hsub (measure_iUnion_null fun l => ?_)
    rw [highPairMeas, Measure.restrict_apply' hdom_m]
    refine measure_mono_null inter_subset_left ?_
    have hset_m : MeasurableSet { p : LiftState Torus × ℝ |
        ENNReal.ofReal D < valleyRiseAt SL p.1 (l : ℤ) ∧
        ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) = valleyRiseAt SL p.1 (l : ℤ) } :=
      (measurableSet_lt measurable_const ((measurable_valleyRiseAt SL (l : ℤ)).comp measurable_fst)).inter
        (measurableSet_eq_fun (ENNReal.measurable_ofReal.comp (((SL.measurable_H (l : ℤ)).comp measurable_fst).sub measurable_snd))
          ((measurable_valleyRiseAt SL (l : ℤ)).comp measurable_fst))
    rw [Measure.prod_apply hset_m]
    have hzero : ∀ x : LiftState Torus,
        (volume : Measure ℝ) (Prod.mk x ⁻¹' { p | ENNReal.ofReal D < valleyRiseAt SL p.1 (l : ℤ) ∧
          ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) = valleyRiseAt SL p.1 (l : ℤ) }) = 0 := fun x => by
      cases hb : valleyRiseAt SL x (l : ℤ) with
      | top =>
        have hempty : Prod.mk x ⁻¹' { p | ENNReal.ofReal D < valleyRiseAt SL p.1 (l : ℤ) ∧
            ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) = valleyRiseAt SL p.1 (l : ℤ) } = ∅ := by
          ext u; simp [hb, ENNReal.ofReal_ne_top]
        rw [hempty, measure_empty]
      | coe a =>
        have hsub_pt : Prod.mk x ⁻¹' { p | ENNReal.ofReal D < valleyRiseAt SL p.1 (l : ℤ) ∧
            ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) = valleyRiseAt SL p.1 (l : ℤ) } ⊆
            { SL.H x (l : ℤ) - (a : ℝ) } := fun u ⟨hgtD, heq⟩ => by
          simp only [hb, ← ENNReal.ofReal_coe_nnreal] at hgtD heq
          have ha_pos : 0 < (a : ℝ) := lt_of_le_of_lt hD_nn ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD_nn).mp hgtD)
          have hpos : 0 < SL.H x (l : ℤ) - u := by
            by_contra hle; push Not at hle
            rw [ENNReal.ofReal_of_nonpos hle] at heq
            exact (ENNReal.ofReal_pos.mpr ha_pos).ne heq
          have := (ENNReal.ofReal_eq_ofReal_iff hpos.le a.coe_nonneg).mp heq
          simp only [mem_singleton_iff]; linarith
        exact measure_mono_null hsub_pt Real.volume_singleton
    simp_rw [hzero]; exact lintegral_zero
  have hae_sum : ∀ᵐ p ∂(highPairMeas SL J).restrict A,
      (valleyCount SL 1 D p : ℝ≥0∞) = ∑' l : ℕ, Set.indicator (ImP l) (fun _ => (1 : ℝ≥0∞)) p := by
    have hnull_tot : ((highPairMeas SL J).restrict A)
        ({ p | ∃ t : ℤ, SL.H p.1 t = p.2 } ∪
         { p | ∃ l : ℕ, 1 ≤ l ∧ l < pairLag (SL.H p.1) p.2 ∧
           ENNReal.ofReal D < valleyRiseAt SL p.1 (l : ℤ) ∧
           ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) = valleyRiseAt SL p.1 (l : ℤ) }) = 0 := by
      rw [Measure.restrict_apply' hA]
      exact measure_mono_null inter_subset_left (measure_union_null hNull_eq_pair hNull_bnd)
    have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } :=
      (measurableSet_le measurable_const (measurable_pairLag SL)).inter
        (measurableSet_le measurable_const (measurable_pairHeight SL))
    have hae_domA : ∀ᵐ p ∂(highPairMeas SL J).restrict A,
        p ∈ A ∧ 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 := by
      rw [ae_restrict_iff' hA, highPairMeas, ae_restrict_iff' hdom_m]
      exact Eventually.of_forall fun p hp hA' => ⟨hA', hp.1, hp.2⟩
    have hae_not_bad : ∀ᵐ p ∂(highPairMeas SL J).restrict A,
        p ∉ ({ p | ∃ t : ℤ, SL.H p.1 t = p.2 } ∪
          { p | ∃ l : ℕ, 1 ≤ l ∧ l < pairLag (SL.H p.1) p.2 ∧
            ENNReal.ofReal D < valleyRiseAt SL p.1 (l : ℤ) ∧
            ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) = valleyRiseAt SL p.1 (l : ℤ) }) := by
      rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hnull_tot
    filter_upwards [hae_domA, hae_not_bad] with p ⟨hpA, hlag2, hH_ge⟩ hnot_bad
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists] at hnot_bad
    obtain ⟨hnoP, hno_bnd⟩ := hnot_bad
    let S := (Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter fun z : ℕ =>
      ENNReal.ofReal D < valleySmallerRise (SL.H (liftShiftZ (z : ℤ) p.1)) (liftShiftZ (z : ℤ) p.1).2.2 ∧
      ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal 1 * valleyRiseAt SL p.1 (z : ℤ)
    have hmem_iff : ∀ l : ℕ, p ∈ ImP l ↔ l ∈ S := fun l => by
      simp only [ImP, S, Finset.mem_filter, Finset.mem_Ioo, mem_ofPred_eq, ENNReal.ofReal_one, one_mul]
      constructor
      · rintro ⟨_, _, _, _, hl1, hl2, hgtD, hlt_b⟩; exact ⟨⟨hl1, hl2⟩, hgtD, hlt_b.le⟩
      · rintro ⟨⟨hl1, hl2⟩, hgtD, hle_b⟩
        have hlt_b : ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) < valleyRiseAt SL p.1 (l : ℤ) :=
          lt_of_le_of_ne hle_b fun heq => hno_bnd l ⟨hl1, hl2, hgtD, heq⟩
        exact ⟨hpA, hlag2, hH_ge, hnoP, hl1, hl2, hgtD, hlt_b⟩
    have htsum_eq : (∑' l : ℕ, Set.indicator (ImP l) (fun _ => (1 : ℝ≥0∞)) p) =
        ∑ l ∈ S, Set.indicator (ImP l) (fun _ => (1 : ℝ≥0∞)) p :=
      tsum_eq_sum fun l hl => Set.indicator_of_notMem ((hmem_iff l).not.mpr hl) _
    rw [htsum_eq]
    have hsum1 : ∑ l ∈ S, Set.indicator (ImP l) (fun _ => (1 : ℝ≥0∞)) p = (S.card : ℝ≥0∞) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp only [Nat.cast_one]
      exact Finset.sum_congr rfl fun l hl => Set.indicator_of_mem ((hmem_iff l).mpr hl) _
    rw [hsum1]; unfold valleyCount valleyCountPred
    congr 1; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  rw [lintegral_congr_ae hae_sum, lintegral_tsum (fun l => (measurable_const.indicator (hImP_m l)).aemeasurable)]
  refine tsum_congr fun l => ?_
  rw [lintegral_indicator (hImP_m l), lintegral_const, one_mul, Measure.restrict_apply_univ,
    Measure.restrict_apply (hImP_m l), highPairMeas]
  have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } :=
    (measurableSet_le measurable_const (measurable_pairLag SL)).inter
      (measurableSet_le measurable_const (measurable_pairHeight SL))
  rw [Measure.restrict_apply ((hImP_m l).inter hA)]
  congr 1; ext p; simp only [ImP, mem_inter_iff, mem_ofPred_eq]; tauto

/-! ## 3. Upper-Pair Pushforward & Total Mass Bound (`R12` L86, L90–92) -/

/-- Upper-pair pushforward bound and total valley mass bound (`R12` L90–92):
1. `valleyMeas SL D { q | b_0 - x < J } ≤ ofReal (J * (5 + 24 C₂) / D)` for `J, D > 0`.
2. `Measure.map (upperPairMap SL) ((valleyMeas SL D).restrict { q | J ≤ b_0 - x }) ≤ highPairMeas SL J`.
3. `valleyMeas SL D univ ≤ highPairMeas SL J univ + ofReal (J * (5 + 24 C₂) / D)`. -/
theorem map_upperPairMap_le_and_total_mass_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (hC₂ : 0 < C₂) {J D : ℝ} (hJ : 0 < J) (hD : 0 < D) :
    let LowU : Set (LiftState Torus × ℝ) := { q | (valleySmallerRise (SL.H q.1) q.1.2.2).toReal - q.2 < J }
    valleyMeas SL D LowU ≤ ENNReal.ofReal (J * (5 + 24 * C₂) / D) ∧
    Measure.map (upperPairMap SL) ((valleyMeas SL D).restrict LowUᶜ) ≤ highPairMeas SL J ∧
    valleyMeas SL D univ ≤ highPairMeas SL J univ + ENNReal.ofReal (J * (5 + 24 * C₂) / D) := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  let LowU : Set (LiftState Torus × ℝ) := { q | (valleySmallerRise (SL.H q.1) q.1.2.2).toReal - q.2 < J }
  have hLowU_m : MeasurableSet LowU :=
    measurableSet_lt ((ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst)).sub measurable_snd)
      measurable_const
  -- 1. Low-upper-height mass bound: on each `x` with `b_0(x) > D` (finite a.s.), `b_0 - J < q.2 < b_0` has width `≤ J`!
  have hLow_le : valleyMeas SL D LowU ≤ ENNReal.ofReal (J * (5 + 24 * C₂) / D) := by
    rw [valleyMeas, Measure.restrict_apply hLowU_m, Measure.prod_apply (hLowU_m.inter (measurableSet_valleyDom SL D))]
    have hae_fin : ∀ᵐ x ∂SL.ν, valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := (ae_firstLowerDist_left_pos SL).2
    have hslice : ∀ᵐ x ∂SL.ν,
        (volume : Measure ℝ) (Prod.mk x ⁻¹' (LowU ∩ valleyDom SL D)) ≤
          Set.indicator { x | ENNReal.ofReal D ≤ valleySmallerRise (SL.H x) x.2.2 } (fun _ => ENNReal.ofReal J) x := by
      filter_upwards [hae_fin] with x hxfin
      by_cases hxD : ENNReal.ofReal D ≤ valleySmallerRise (SL.H x) x.2.2
      · rw [Set.indicator_of_mem (show x ∈ { x | ENNReal.ofReal D ≤ valleySmallerRise (SL.H x) x.2.2 } from hxD)]
        set b₀ : ℝ := (valleySmallerRise (SL.H x) x.2.2).toReal
        have hb_eq : valleySmallerRise (SL.H x) x.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hxfin).symm
        have hsub : Prod.mk x ⁻¹' (LowU ∩ valleyDom SL D) ⊆ Ioo (b₀ - J) b₀ := fun u ⟨hlow, _, hu0, hub⟩ => by
          rw [hb_eq] at hub
          have hub' : u < b₀ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0.le).mp hub
          exact ⟨by linarith [show b₀ - u < J from hlow], hub'⟩
        exact (measure_mono hsub).trans (by rw [Real.volume_Ioo, sub_sub_cancel])
      · rw [Set.indicator_of_notMem (show x ∉ { x | ENNReal.ofReal D ≤ valleySmallerRise (SL.H x) x.2.2 } from hxD)]
        have hempty : Prod.mk x ⁻¹' (LowU ∩ valleyDom SL D) = ∅ := by
          ext u; simp only [mem_preimage, mem_inter_iff, valleyDom, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨_, hgtD, _⟩; exact hxD hgtD.le
        rw [hempty, measure_empty]
    refine (lintegral_mono_ae hslice).trans ?_
    rw [lintegral_indicator (measurableSet_le measurable_const (measurable_valleySmallerRise SL)),
      lintegral_const, Measure.restrict_apply_univ]
    refine (mul_le_mul_of_nonneg_left (nu_valleyRise_gt_le SL hC₂ hD) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul hJ.le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- 2. Upper-pair pushforward `≤ highPairMeas SL J` via `map_upperPeakMap_le_and_lintegral_valleySmallerRise_le`!
  have hMap_le : Measure.map (upperPairMap SL) ((valleyMeas SL D).restrict LowUᶜ) ≤ highPairMeas SL J := by
    have hup := (map_upperPeakMap_le_and_lintegral_valleySmallerRise_le SL).1
    obtain ⟨hmap_pair, hmap_high, _⟩ := map_toPeakEnd_pairMeas_and_highPairMeas SL
    obtain ⟨_, hnull_inj, hm_tie, hnull_tie⟩ := prod_null_tie_and_inj SL
    have hae_fin : ∀ᵐ x ∂SL.ν, valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := (ae_firstLowerDist_left_pos SL).2
    -- First push `valleyMeas|_{LowUᶜ}` via `upperPeakMap SL` into `μP.restrict { q | J ≤ q.2 ∧ ofReal q.2 < peakPersist }`!
    have hpeak_le : Measure.map (upperPeakMap SL) ((valleyMeas SL D).restrict LowUᶜ) ≤
        Measure.map (toPeakEnd SL) (highPairMeas SL J) := by
      rw [hmap_high J hJ]
      refine Measure.le_iff.mpr fun A hA => ?_
      rw [Measure.map_apply (measurable_upperPeakMap SL) hA,
        Measure.restrict_apply (hA.preimage (measurable_upperPeakMap SL)),
        valleyMeas, Measure.restrict_apply ((hA.preimage (measurable_upperPeakMap SL)).inter hLowU_m.compl),
        Measure.restrict_apply hA]
      -- On `q ∈ LowUᶜ ∩ valleyDom SL D` with injective tie marks and finite `b_0`, `(upperPeakMap SL q).2 = b_0 - q.2 ≥ J`!
      let Good : Set (LiftState Torus × ℝ) :=
        { q | Function.Injective q.1.2.2 ∧ valleySmallerRise (SL.H q.1) q.1.2.2 ≠ ⊤ }
      have hGood_null : μP Goodᶜ = 0 := by
        have htop0 : μP { q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } = 0 := by
          have h0 : SL.ν { x : LiftState Torus | valleySmallerRise (SL.H x) x.2.2 = ⊤ } = 0 := by
            simpa only [not_ne_iff] using ae_iff.mp hae_fin
          rw [show { q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } =
            { x | valleySmallerRise (SL.H x) x.2.2 = ⊤ } ×ˢ univ by ext q; simp, Measure.prod_prod, h0, zero_mul]
        exact measure_mono_null (fun q hq => by
          simp only [Good, mem_compl_iff, mem_ofPred_eq, not_and, not_ne_iff] at hq
          by_cases hi : Function.Injective q.1.2.2; exact Or.inr (hq hi); exact Or.inl hi) (measure_union_null hnull_inj htop0)
      have hsub_A : ((upperPeakMap SL ⁻¹' A ∩ LowUᶜ) ∩ valleyDom SL D) ∩ Good ⊆
          upperPeakMap SL ⁻¹' (A ∩ { q | J ≤ q.2 }) ∩ { p | 0 < p.2 ∧ ENNReal.ofReal p.2 < valleySmallerRise (SL.H p.1) p.1.2.2 } := by
        rintro q ⟨⟨⟨hAq, hnotLow⟩, hgtD, hq0, hqb⟩, hrinj, hfin⟩
        refine ⟨⟨hAq, ?_⟩, hq0, hqb⟩
        -- Show `SL.H q.1 (valleyQDate ...) = (valleySmallerRise ...).toReal`!
        let dir := valleyQDir (SL.H q.1) q.1.2.2
        have hdir : dir = -1 ∨ dir = 1 := valleyQDir_eq_neg_one_or_one _ _
        have hsr_eq : sideRise (SL.H q.1) q.1.2.2 dir = valleySmallerRise (SL.H q.1) q.1.2.2 := by
          unfold dir valleyQDir valleySmallerRise; split_ifs with h1 h2
          · exact (min_eq_left h1.le).symm
          · exact (min_eq_right h2.le).symm
          · have heq := le_antisymm (not_lt.mp h2) (not_lt.mp h1); simp [heq]
          · have heq := le_antisymm (not_lt.mp h2) (not_lt.mp h1); simp [heq]
        have hd2 : 2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 dir := by
          by_contra hlt; push Not at hlt
          rcases (by omega : firstLowerDist (SL.H q.1) q.1.2.2 dir = 0 ∨ firstLowerDist (SL.H q.1) q.1.2.2 dir = 1) with h0 | h1
          · have : sideRise (SL.H q.1) q.1.2.2 dir = ⊤ := by unfold sideRise; simp [h0]
            rw [hsr_eq] at this; exact hfin this
          · have : sideRise (SL.H q.1) q.1.2.2 dir = 0 := by unfold sideRise; simp [h1]
            rw [hsr_eq] at this; exact not_lt_of_ge bot_le (this ▸ (ENNReal.ofReal_pos.mpr hq0).trans hqb)
        have hpk := sidePeakDate_spec hdir hrinj (SL.H_zero q.1) hd2
        have hHQ_eq : SL.H q.1 (valleyQDate (SL.H q.1) q.1.2.2) = (valleySmallerRise (SL.H q.1) q.1.2.2).toReal := by
          have h1 : ENNReal.ofReal (SL.H q.1 (valleyQDate (SL.H q.1) q.1.2.2)) = valleySmallerRise (SL.H q.1) q.1.2.2 := by
            rw [← hsr_eq]; exact hpk.2.1
          rw [← h1, ENNReal.toReal_ofReal (show 0 ≤ SL.H q.1 (valleyQDate (SL.H q.1) q.1.2.2) from hpk.2.2.1)]
        change J ≤ SL.H q.1 (valleyQDate (SL.H q.1) q.1.2.2) - q.2
        rw [hHQ_eq]; exact not_lt.mp hnotLow
      have h1 : μP ((upperPeakMap SL ⁻¹' A ∩ LowUᶜ) ∩ valleyDom SL D) ≤
          μP (upperPeakMap SL ⁻¹' (A ∩ { q | J ≤ q.2 }) ∩ { p | 0 < p.2 ∧ ENNReal.ofReal p.2 < valleySmallerRise (SL.H p.1) p.1.2.2 }) := by
        calc _ ≤ μP (((upperPeakMap SL ⁻¹' A ∩ LowUᶜ) ∩ valleyDom SL D) ∩ Good) + μP Goodᶜ :=
              (measure_mono fun q hq => by by_cases hg : q ∈ Good; exact Or.inl ⟨hq, hg⟩; exact Or.inr hg).trans
                (measure_union_le _ _)
          _ = μP (((upperPeakMap SL ⁻¹' A ∩ LowUᶜ) ∩ valleyDom SL D) ∩ Good) := by rw [hGood_null, add_zero]
          _ ≤ _ := measure_mono hsub_A
      have hup_app := Measure.le_iff'.mp hup (A ∩ { q | J ≤ q.2 })
      rw [Measure.map_apply (measurable_upperPeakMap SL) (hA.inter (measurableSet_le measurable_const measurable_snd)),
        Measure.restrict_apply ((hA.inter (measurableSet_le measurable_const measurable_snd)).preimage (measurable_upperPeakMap SL)),
        hmap_pair, Measure.restrict_apply (hA.inter (measurableSet_le measurable_const measurable_snd))] at hup_app
      refine h1.trans (hup_app.trans (measure_mono fun q ⟨⟨hAq, hqJ⟩, _, hqper⟩ => ⟨hAq, hqJ, hqper⟩))
    -- Now push `hpeak_le` forward by `fromPeakEnd SL`, which inverts `toPeakEnd SL` a.e. on `highPairMeas SL J`!
    have hcomp : Measure.map (upperPairMap SL) ((valleyMeas SL D).restrict LowUᶜ) =
        Measure.map (fromPeakEnd SL) (Measure.map (upperPeakMap SL) ((valleyMeas SL D).restrict LowUᶜ)) := by
      rw [Measure.map_map (measurable_fromPeakEnd SL) (measurable_upperPeakMap SL)]; rfl
    rw [hcomp]
    have hpush : Measure.map (fromPeakEnd SL) (Measure.map (upperPeakMap SL) ((valleyMeas SL D).restrict LowUᶜ)) ≤
        Measure.map (fromPeakEnd SL) (Measure.map (toPeakEnd SL) (highPairMeas SL J)) :=
      Measure.le_iff.mpr fun A hA => by
        rw [Measure.map_apply (measurable_fromPeakEnd SL) hA, Measure.map_apply (measurable_fromPeakEnd SL) hA]
        exact Measure.le_iff'.mp hpeak_le _
    refine hpush.trans ?_
    rw [Measure.map_map (measurable_fromPeakEnd SL) (measurable_toPeakEnd SL)]
    refine le_of_eq ?_
    have hae_inv : ∀ᵐ p ∂highPairMeas SL J, fromPeakEnd SL (toPeakEnd SL p) = p := by
      have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } :=
        (measurableSet_le measurable_const (measurable_pairLag SL)).inter
          (measurableSet_le measurable_const (measurable_pairHeight SL))
      rw [highPairMeas, ae_restrict_iff' hdom_m]
      exact (ae_iff.mpr hnull_inj).mono fun p hr hp => (toPeakEnd_spec SL hr hp.1).2.2.2.2.2
    exact Measure.map_congr hae_inv |>.trans Measure.map_id
  -- 3. Combine (1) and (2) for `valleyMeas SL D univ ≤ highPairMeas SL J univ + err`!
  refine ⟨hLow_le, hMap_le, ?_⟩
  have hsplit : valleyMeas SL D univ ≤ valleyMeas SL D LowUᶜ + valleyMeas SL D LowU :=
    (measure_mono fun q _ => by by_cases h : q ∈ LowU; exact Or.inr h; exact Or.inl h).trans (measure_union_le _ _)
  have hcompl_le : valleyMeas SL D LowUᶜ ≤ highPairMeas SL J univ := by
    have h1 := Measure.le_iff'.mp hMap_le univ
    rw [Measure.map_apply (measurable_upperPairMap SL) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at h1
    exact h1
  exact hsplit.trans (add_le_add hcompl_le hLow_le)

end

end SmallParameterStandardMap.TwoPeak.R18
