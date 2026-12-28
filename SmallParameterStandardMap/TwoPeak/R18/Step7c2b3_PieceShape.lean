module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c2b2_Saturation

@[expose] public section

/-!
# `R18` Step 7c2b3: Piece Peaks & Shape Bounds on Saturated Lower Pairs (`R12` L98 & Eq. (3))

Proves `lowerPair_peaks_and_piece_shape`: on any finite lower pair `p = lowerPairMap SL q` with
`q ∈ valleyDom SL D` and `N_{1, D}(p) = 1`:
1. Both side drops `firstLowerDist ... (-1)` and `firstLowerDist ... 1` lie in `[2, firstDropSide]`.
2. Both side peaks `iL` and `iR` lie strictly inside their pieces `(0, l)` and `(l, lag)` and are
   lex-maximal on those pieces.
3. The higher side peak `iP` is the exact global `pairPeakIdx (SL.H p.1) p.1.2.2 p.2`.
4. Whenever `a ≥ 1`, `0 ≤ d ≤ D`, `N_{a, D}(p) = 1`, and `N_{a, (d, D]}(p) = 0`, every `i` on
   either piece (including `i = l`) satisfies `Δ_i ≤ (1 + 1 / a) * Δ_s + d` for every `s` between
   the piece peak and `i`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Helper: on any finite lower pair `p = lowerPairMap SL q` with `q ∈ valleyDom SL D`, `l` is
counted in `valleyCount SL a D p` for every `a ≥ 1`, so when `valleyCount SL a D p = 1`, no other
`w ∈ (0, lag)` with `w ≠ l` can satisfy the `valleyCount` condition. -/
lemma not_valleyCount_at_other_of_lowerPair {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {D a : ℝ} (hD : 0 ≤ D) (ha : 1 ≤ a)
    {q : LiftState Torus × ℝ} (hq : q ∈ valleyDom SL D) (hfin : lowerPairFinite SL q)
    (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2)
    (hNa : valleyCount SL a D (lowerPairMap SL q) = 1) :
    let p := lowerPairMap SL q
    let l := firstDropSide (SL.H q.1) (-1) q.2
    ∀ w : ℕ, 1 ≤ w → w < pairLag (SL.H p.1) p.2 → w ≠ l →
      ¬ (ENNReal.ofReal D < valleyRiseAt SL p.1 (w : ℤ) ∧
        ENNReal.ofReal (SL.H p.1 (w : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (w : ℤ)) := by
  classical
  intro p l w hw1 hwlag hwl ⟨hwD, hw_le⟩
  have hsp := lowerPairMap_spec SL hD hq hfin hno; dsimp only at hsp
  have hl_cond : ENNReal.ofReal D < valleyRiseAt SL p.1 (l : ℤ) ∧
      ENNReal.ofReal (SL.H p.1 (l : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (l : ℤ) := by
    have h1 := hsp.2.2.2.2.2.2.2.2.1
    have h2 := hsp.2.2.2.2.2.2.2.2.2
    have ha1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal a := ENNReal.ofReal_le_ofReal ha
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ha1 bot_le)⟩
  have hcard_ge2 : 2 ≤ valleyCount SL a D p := by
    let Fset := (Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter fun z : ℕ =>
      ENNReal.ofReal D < valleySmallerRise (SL.H (liftShiftZ (z : ℤ) p.1)) (liftShiftZ (z : ℤ) p.1).2.2 ∧
      ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ)
    have hl_lt_lag : l < pairLag (SL.H p.1) p.2 := by
      have := hsp.2.2.1; have := hsp.2.1; dsimp only [p, l]; omega
    have hl_mem : l ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hsp.1, hl_lt_lag⟩, hl_cond⟩
    have hw_mem : w ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hw1, hwlag⟩, ⟨hwD, hw_le⟩⟩
    have hpair_sub : ({l, w} : Finset ℕ) ⊆ Fset := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hl_mem; exact hw_mem
    have h2 : 2 ≤ Fset.card := by
      calc 2 = ({l, w} : Finset ℕ).card := (Finset.card_pair hwl.symm).symm
        _ ≤ Fset.card := Finset.card_le_card hpair_sub
    have hcard_eq : Fset.card = valleyCount SL a D (lowerPairMap SL q) := by
      unfold valleyCount valleyCountPred
      rw [Finset.card_filter, Finset.card_filter]
      exact Finset.sum_congr rfl fun z _ => by
        by_cases hc : ENNReal.ofReal D < valleySmallerRise (SL.H (liftShiftZ (z : ℤ) p.1)) (liftShiftZ (z : ℤ) p.1).2.2 ∧
            ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ)
        · simp [hc, p]
        · simp [hc, p]
    change 2 ≤ valleyCount SL a D (lowerPairMap SL q)
    omega
  change 2 ≤ valleyCount SL a D (lowerPairMap SL q) at hcard_ge2
  omega

private lemma lexLt_asymm {H r : ℤ → ℝ} {a b : ℤ} (h1 : lexLt H r a b) (h2 : lexLt H r b a) : False := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ <;> linarith

/-- Helper: rise lower bound at a lex-minimum `w` strictly interior to `[u, v]`. -/
lemma valleyRiseAt_ge_of_lexMin {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (x : LiftState Torus)
    {u v w : ℕ} (huw : u < w) (hwv : w < v)
    (hmin : ∀ t : ℕ, u ≤ t → t ≤ v → t ≠ w → lexLt (SL.H x) x.2.2 (w : ℤ) (t : ℤ)) :
    ENNReal.ofReal (min (SL.H x (u : ℤ)) (SL.H x (v : ℤ)) - SL.H x (w : ℤ)) ≤
      valleyRiseAt SL x (w : ℤ) := by
  have hside : ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
      ENNReal.ofReal (min (SL.H x (u : ℤ)) (SL.H x (v : ℤ)) - SL.H x (w : ℤ)) ≤
        sideRise (SL.H (liftShiftZ (w : ℤ) x)) (liftShiftZ (w : ℤ) x).2.2 dir := by
    intro dir hdir
    let endPt : ℕ := if dir = -1 then u else v
    let dist : ℕ := if dir = -1 then w - u else v - w
    have hdist_pos : 1 ≤ dist := by dsimp only [dist]; rcases hdir with rfl | rfl <;> simp <;> omega
    have hdir_end : dir * (dist : ℤ) + (w : ℤ) = (endPt : ℤ) := by
      dsimp only [dist, endPt]; rcases hdir with rfl | rfl <;> simp <;> omega
    have hH_end : min (SL.H x (u : ℤ)) (SL.H x (v : ℤ)) ≤ SL.H x (endPt : ℤ) := by
      dsimp only [endPt]; split_ifs; exact min_le_left _ _; exact min_le_right _ _
    by_cases hd0 : firstLowerDist (SL.H (liftShiftZ (w : ℤ) x)) (liftShiftZ (w : ℤ) x).2.2 dir = 0
    · unfold sideRise; simp [hd0]
    · have hd_lt : dist < firstLowerDist (SL.H (liftShiftZ (w : ℤ) x)) (liftShiftZ (w : ℤ) x).2.2 dir := by
        by_contra hle; push Not at hle
        have hfd := firstLowerDist_spec (rfl : firstLowerDist (SL.H (liftShiftZ (w : ℤ) x)) (liftShiftZ (w : ℤ) x).2.2 dir = _)
          (Nat.pos_of_ne_zero hd0)
        have h1 := hfd.1; rw [lexLt_shiftZ, zero_add] at h1
        set d0 := firstLowerDist (SL.H (liftShiftZ (w : ℤ) x)) (liftShiftZ (w : ℤ) x).2.2 dir
        have hd0_pos : 1 ≤ d0 := Nat.pos_of_ne_zero hd0
        have ht_in : ∃ t : ℕ, u ≤ t ∧ t ≤ v ∧ t ≠ w ∧ (t : ℤ) = dir * (d0 : ℤ) + (w : ℤ) := by
          rcases hdir with rfl | rfl
          · have hle' : d0 ≤ w - u := by simpa only [dist, ↓reduceIte] using hle
            exact ⟨w - d0, by omega, by omega, by omega, by omega⟩
          · have hle' : d0 ≤ v - w := by simpa only [dist, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] using hle
            exact ⟨w + d0, by omega, by omega, by omega, by omega⟩
        obtain ⟨t, htu, htv, htw, hteq⟩ := ht_in
        rw [← hteq] at h1
        exact lexLt_asymm h1 (hmin t htu htv htw)
      unfold sideRise; simp only [hd0, ↓reduceIte]
      have hmem : dist ∈ Finset.Ioo 0 (firstLowerDist (SL.H (liftShiftZ (w : ℤ) x)) (liftShiftZ (w : ℤ) x).2.2 dir) :=
        Finset.mem_Ioo.mpr ⟨hdist_pos, hd_lt⟩
      refine le_trans ?_ (le_iSup₂ (f := fun m (_ : m ∈ Finset.Ioo 0 (firstLowerDist (SL.H (liftShiftZ (w : ℤ) x)) (liftShiftZ (w : ℤ) x).2.2 dir)) =>
        ENNReal.ofReal (SL.H (liftShiftZ (w : ℤ) x) (dir * (m : ℤ)))) dist hmem)
      rw [H_shiftZ, hdir_end]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  exact le_min (hside (-1) (Or.inl rfl)) (hside 1 (Or.inr rfl))

/-- **`R12` L98 & Eq. (3)**: On a finite lower pair `p = lowerPairMap SL q` with `N_{1, D}(p) = 1`,
both side peaks `iL, iR` are finite and lex-maximal on their respective pieces `(0, l)` and
`(l, lag)`, the higher side peak `iP` is the exact global `pairPeakIdx`, and whenever `a ≥ 1`,
`0 ≤ d ≤ D`, `N_{a, D}(p) = 1`, and `N_{a, (d, D]}(p) = 0`, every `i` on either piece (including
`i = l`) satisfies `Δ_i ≤ (1 + 1 / a) * Δ_s + d` for every `s` between the piece peak and `i`. -/
theorem lowerPair_peaks_and_piece_shape {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {D : ℝ} (hD : 0 ≤ D)
    {q : LiftState Torus × ℝ} (hq : q ∈ valleyDom SL D) (hrinj : Function.Injective q.1.2.2)
    (hfin : lowerPairFinite SL q) (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2)
    (hN1 : valleyCount SL 1 D (lowerPairMap SL q) = 1) :
    let p := lowerPairMap SL q
    let l := firstDropSide (SL.H q.1) (-1) q.2
    let r := firstDropSide (SL.H q.1) 1 q.2
    let lag := pairLag (SL.H p.1) p.2
    let iL := l - (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs
    let iR := l + (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs
    (2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 (-1) ∧ firstLowerDist (SL.H q.1) q.1.2.2 (-1) ≤ l) ∧
    (2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 1 ∧ firstLowerDist (SL.H q.1) q.1.2.2 1 ≤ r) ∧
    (1 ≤ iL ∧ iL < l ∧ (iL : ℤ) - (l : ℤ) = sidePeakDate (SL.H q.1) q.1.2.2 (-1) ∧
      ∀ k : ℕ, 1 ≤ k → k < l → k ≠ iL → lexLt (SL.H p.1) p.1.2.2 (k : ℤ) (iL : ℤ)) ∧
    (l < iR ∧ iR < lag ∧ (iR : ℤ) - (l : ℤ) = sidePeakDate (SL.H q.1) q.1.2.2 1 ∧
      ∀ k : ℕ, l < k → k < lag → k ≠ iR → lexLt (SL.H p.1) p.1.2.2 (k : ℤ) (iR : ℤ)) ∧
    pairPeakIdx (SL.H p.1) p.1.2.2 p.2 = (if valleyPDir (SL.H q.1) q.1.2.2 = -1 then iL else iR) ∧
    (∀ {a d : ℝ}, 1 ≤ a → 0 ≤ d → d ≤ D →
      valleyCount SL a D p = 1 → valleyCountBand SL a d D p = 0 →
      (∀ i : ℕ, 1 ≤ i → i ≤ l → ∀ s : ℕ, min iL i ≤ s → s ≤ max iL i →
        SL.H p.1 (i : ℤ) - p.2 ≤ (1 + 1 / a) * (SL.H p.1 (s : ℤ) - p.2) + d) ∧
      (∀ i : ℕ, l ≤ i → i < lag → ∀ s : ℕ, min iR i ≤ s → s ≤ max iR i →
        SL.H p.1 (i : ℤ) - p.2 ≤ (1 + 1 / a) * (SL.H p.1 (s : ℤ) - p.2) + d)) := by
  intro p l r lag iL iR
  have hsp := lowerPairMap_spec SL hD hq hfin hno; dsimp only at hsp
  have hlag_eq : lag = l + r := hsp.2.2.1
  have hl_pos : 1 ≤ l := hsp.1
  have hr_pos : 1 ≤ r := hsp.2.1
  have hrinj_p : Function.Injective p.1.2.2 := fun t₁ t₂ h => by have := hrinj h; omega
  have hH_rel : ∀ i : ℕ, SL.H p.1 (i : ℤ) - p.2 = SL.H q.1 ((i : ℤ) - (l : ℤ)) + q.2 := fun i => by
    simp only [p, lowerPairMap, reroot, H_shiftZ, sub_eq_add_neg]; ring
  have hlex_rel : ∀ i j : ℕ, lexLt (SL.H p.1) p.1.2.2 (i : ℤ) (j : ℤ) ↔
      lexLt (SL.H q.1) q.1.2.2 ((i : ℤ) - (l : ℤ)) ((j : ℤ) - (l : ℤ)) := fun i j => by
    change lexLt (SL.H (liftShiftZ (-(l : ℤ)) q.1)) (liftShiftZ (-(l : ℤ)) q.1).2.2 (i : ℤ) (j : ℤ) ↔ _
    rw [lexLt_shiftZ, sub_eq_add_neg, sub_eq_add_neg]
  -- Step 1: Both `firstLowerDist` are in `[2, firstDropSide]`!
  have hd_bounds : ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
      2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 dir ∧
      firstLowerDist (SL.H q.1) q.1.2.2 dir ≤ firstDropSide (SL.H q.1) dir q.2 := by
    intro dir hdir
    have hfp := isFinitePair_pairLag (by omega : 2 ≤ lag)
    have hdrop_pos : 1 ≤ firstDropSide (SL.H q.1) dir q.2 := by rcases hdir with rfl | rfl; exact hl_pos; exact hr_pos
    have hdrop_le : SL.H q.1 (dir * (firstDropSide (SL.H q.1) dir q.2 : ℤ)) ≤ -q.2 := by
      rcases hdir with rfl | rfl
      · have h0 := hH_rel 0
        have hpos : 0 < p.2 := hfp.2.1
        rw [Nat.cast_zero, zero_sub, SL.H_zero] at h0
        have : (-1 : ℤ) * (firstDropSide (SL.H q.1) (-1) q.2 : ℤ) = -(l : ℤ) := by dsimp only [l]; ring
        rw [this]; linarith
      · have h0 := hH_rel lag
        have hlt : SL.H p.1 (lag : ℤ) < p.2 := hfp.2.2.1
        have : (1 : ℤ) * (firstDropSide (SL.H q.1) 1 q.2 : ℤ) = (lag : ℤ) - (l : ℤ) := by
          change (1 : ℤ) * (r : ℤ) = (lag : ℤ) - (l : ℤ); omega
        rw [this]; linarith
    have hdrop_lt0 : lexLt (SL.H q.1) q.1.2.2 (dir * (firstDropSide (SL.H q.1) dir q.2 : ℤ)) 0 :=
      Or.inl (by rw [SL.H_zero]; linarith [hdrop_le, hq.2.1])
    have hex_d : ∃ n : ℕ, lexLt (SL.H q.1) q.1.2.2 (dir * ((n + 1 : ℕ) : ℤ)) 0 :=
      ⟨firstDropSide (SL.H q.1) dir q.2 - 1, by convert hdrop_lt0 using 2; omega⟩
    have hd_pos : 1 ≤ firstLowerDist (SL.H q.1) q.1.2.2 dir := by
      classical
      unfold firstLowerDist; simp only [hex_d, ↓reduceDIte]; omega
    have hd_le : firstLowerDist (SL.H q.1) q.1.2.2 dir ≤ firstDropSide (SL.H q.1) dir q.2 := by
      classical
      unfold firstLowerDist; simp only [hex_d, ↓reduceDIte]
      have hmin : Nat.find hex_d ≤ firstDropSide (SL.H q.1) dir q.2 - 1 :=
        Nat.find_min' hex_d (by convert hdrop_lt0 using 2; omega)
      omega
    have hd_ge2 : 2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 dir := by
      by_contra hlt; push Not at hlt
      have hd1 : firstLowerDist (SL.H q.1) q.1.2.2 dir = 1 := by omega
      have hsr0 : sideRise (SL.H q.1) q.1.2.2 dir = 0 := by
        unfold sideRise; simp [hd1]
      have hb0 : valleySmallerRise (SL.H q.1) q.1.2.2 = 0 := by
        unfold valleySmallerRise
        rcases hdir with rfl | rfl
        · rw [hsr0]; exact min_eq_left bot_le
        · rw [hsr0]; exact min_eq_right bot_le
      exact not_lt_of_ge bot_le (hb0 ▸ (ENNReal.ofReal_pos.mpr hq.2.1).trans hq.2.2)
    exact ⟨hd_ge2, hd_le⟩
  have hdL := hd_bounds (-1) (Or.inl rfl)
  have hdR := hd_bounds 1 (Or.inr rfl)
  have hpkL := sidePeakDate_spec (Or.inl rfl) hrinj (SL.H_zero q.1) hdL.1
  have hpkR := sidePeakDate_spec (Or.inr rfl) hrinj (SL.H_zero q.1) hdR.1
  obtain ⟨sL, hsL1, hsLlt, hsLeq⟩ := hpkL.1
  obtain ⟨sR, hsR1, hsRlt, hsReq⟩ := hpkR.1
  have hiL_nat : (sidePeakDate (SL.H q.1) q.1.2.2 (-1)).natAbs = sL := by rw [hsLeq]; simp
  have hiR_nat : (sidePeakDate (SL.H q.1) q.1.2.2 1).natAbs = sR := by rw [hsReq]; simp
  have hiL_1 : 1 ≤ iL := by dsimp only [iL]; rw [hiL_nat]; omega
  have hiL_lt : iL < l := by dsimp only [iL]; rw [hiL_nat]; omega
  have hiL_rel : (iL : ℤ) - (l : ℤ) = sidePeakDate (SL.H q.1) q.1.2.2 (-1) := by
    dsimp only [iL]; rw [hiL_nat, hsLeq]; omega
  have hiR_gt : l < iR := by dsimp only [iR]; rw [hiR_nat]; omega
  have hiR_lt : iR < lag := by dsimp only [iR]; rw [hiR_nat]; omega
  have hiR_rel : (iR : ℤ) - (l : ℤ) = sidePeakDate (SL.H q.1) q.1.2.2 1 := by
    dsimp only [iR]; rw [hiR_nat, hsReq]; omega
  have hl_lt_L : lexLt (SL.H p.1) p.1.2.2 (l : ℤ) (iL : ℤ) := by
    rw [hlex_rel, sub_self, hiL_rel]
    have hHb : D < SL.H q.1 (sidePeakDate (SL.H q.1) q.1.2.2 (-1)) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD).mp (hpkL.2.1.symm ▸ lt_of_lt_of_le hq.1 (min_le_left _ _))
    exact Or.inl (by rw [SL.H_zero]; linarith)
  have hl_lt_R : lexLt (SL.H p.1) p.1.2.2 (l : ℤ) (iR : ℤ) := by
    rw [hlex_rel, sub_self, hiR_rel]
    have hHb : D < SL.H q.1 (sidePeakDate (SL.H q.1) q.1.2.2 1) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD).mp (hpkR.2.1.symm ▸ lt_of_lt_of_le hq.1 (min_le_right _ _))
    exact Or.inl (by rw [SL.H_zero]; linarith)
  -- Step 2: Piece maximality of `iL` on `(0, l)` and `iR` on `(l, lag)`!
  have hmax_side : ∀ (pk k m0 : ℕ), 1 ≤ pk → pk < lag → 1 ≤ k → k < lag → k ≠ pk →
      lexLt (SL.H p.1) p.1.2.2 (l : ℤ) (pk : ℤ) →
      lexLt (SL.H p.1) p.1.2.2 (m0 : ℤ) (l : ℤ) →
      min k pk ≤ m0 → m0 ≤ max k pk →
      (∀ t : ℕ, min k pk < t → t < max k pk → t ≠ l) →
      ENNReal.ofReal (SL.H p.1 (pk : ℤ) - SL.H p.1 (l : ℤ)) ≥ valleySmallerRise (SL.H q.1) q.1.2.2 →
      ¬ lexLt (SL.H p.1) p.1.2.2 (pk : ℤ) (k : ℤ) := by
    intro pk k m0 hpk1 hpklag hk1 hklag hne hl_pk hm0_l hm0_lo hm0_hi hno_l hrise_pk hgt
    have hne_Icc : (Finset.Icc (min k pk) (max k pk)).Nonempty := ⟨m0, Finset.mem_Icc.mpr ⟨hm0_lo, hm0_hi⟩⟩
    obtain ⟨w, hw_mem, hw_min⟩ := exists_lexMin_finset hrinj_p hne_Icc
    have hw_lo : min k pk ≤ w := (Finset.mem_Icc.mp hw_mem).1
    have hw_hi : w ≤ max k pk := (Finset.mem_Icc.mp hw_mem).2
    have hw_lt_l : lexLt (SL.H p.1) p.1.2.2 (w : ℤ) (l : ℤ) := by
      by_cases hwm : w = m0
      · exact hwm ▸ hm0_l
      · exact lexLt_trans (hw_min m0 (Finset.mem_Icc.mpr ⟨hm0_lo, hm0_hi⟩) (Ne.symm hwm)) hm0_l
    have hw_ne_pk : w ≠ pk := fun h => lexLt_asymm hl_pk (h ▸ hw_lt_l)
    have hw_ne_k : w ≠ k := fun h => lexLt_asymm (lexLt_trans hl_pk hgt) (h ▸ hw_lt_l)
    have hlo_lt_w : min k pk < w := by
      have : w ≠ min k pk := fun h => by rcases min_cases k pk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      omega
    have hw_lt_hi : w < max k pk := by
      have : w ≠ max k pk := fun h => by rcases max_cases k pk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      omega
    have hw_ne_l : w ≠ l := hno_l w hlo_lt_w hw_lt_hi
    have hHw_le_Hl : SL.H p.1 (w : ℤ) ≤ SL.H p.1 (l : ℤ) := by rcases hw_lt_l with h | ⟨h, _⟩ <;> linarith
    have hHpk_le_Hk : SL.H p.1 (pk : ℤ) ≤ SL.H p.1 (k : ℤ) := by rcases hgt with h | ⟨h, _⟩ <;> linarith
    have hmin_rise : valleySmallerRise (SL.H q.1) q.1.2.2 ≤ valleyRiseAt SL p.1 (w : ℤ) := by
      have h1 := valleyRiseAt_ge_of_lexMin SL p.1 hlo_lt_w hw_lt_hi
        (fun t htu htv htw => hw_min t (Finset.mem_Icc.mpr ⟨htu, htv⟩) htw)
      have h2 : SL.H p.1 (pk : ℤ) ≤ min (SL.H p.1 ((min k pk : ℕ) : ℤ)) (SL.H p.1 ((max k pk : ℕ) : ℤ)) := by
        rcases le_total k pk with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]; exact le_min hHpk_le_Hk le_rfl
        · rw [min_eq_right hle, max_eq_left hle]; exact le_min le_rfl hHpk_le_Hk
      exact hrise_pk.trans ((ENNReal.ofReal_le_ofReal (by linarith)).trans h1)
    have hΔw_le_q2 : SL.H p.1 (w : ℤ) - p.2 ≤ q.2 := by
      have := hH_rel l; rw [sub_self, SL.H_zero] at this; linarith
    refine not_valleyCount_at_other_of_lowerPair SL hD le_rfl hq hfin hno hN1 w (by omega) (by omega) hw_ne_l
      ⟨lt_of_lt_of_le hq.1 hmin_rise, ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    exact (ENNReal.ofReal_le_ofReal hΔw_le_q2).trans (hq.2.2.le.trans hmin_rise)
  have hmaxL : ∀ k : ℕ, 1 ≤ k → k < l → k ≠ iL → lexLt (SL.H p.1) p.1.2.2 (k : ℤ) (iL : ℤ) := by
    intro k hk1 hkl hki
    rcases lexLt_trichotomous hrinj_p (show (k : ℤ) ≠ (iL : ℤ) by omega) with h | hgt
    · exact h
    · exfalso
      have hk_beyond : firstLowerDist (SL.H q.1) q.1.2.2 (-1) ≤ l - k := by
        by_contra hlt; push Not at hlt
        have h1 := hpkL.2.2.2 (l - k) (by omega) hlt (by rw [← hiL_rel]; omega)
        have h2 : lexLt (SL.H p.1) p.1.2.2 (k : ℤ) (iL : ℤ) := by
          rw [hlex_rel, hiL_rel]; convert h1 using 1; omega
        exact lexLt_asymm hgt h2
      have hfdL := firstLowerDist_spec (rfl : firstLowerDist (SL.H q.1) q.1.2.2 (-1) = _) (by omega)
      let m0 : ℕ := l - firstLowerDist (SL.H q.1) q.1.2.2 (-1)
      have hm0_l : lexLt (SL.H p.1) p.1.2.2 (m0 : ℤ) (l : ℤ) := by
        rw [hlex_rel, sub_self]; convert hfdL.1 using 1; dsimp only [m0]; omega
      have hriseL : valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (SL.H p.1 (iL : ℤ) - SL.H p.1 (l : ℤ)) := by
        have h3 : SL.H p.1 (iL : ℤ) - SL.H p.1 (l : ℤ) = SL.H q.1 (sidePeakDate (SL.H q.1) q.1.2.2 (-1)) := by
          have := hH_rel iL; have := hH_rel l; rw [hiL_rel, sub_self, SL.H_zero] at *; linarith
        rw [h3, hpkL.2.1]; exact min_le_left _ _
      exact hmax_side iL k m0 hiL_1 (by omega) hk1 (by omega) hki hl_lt_L hm0_l
        (by dsimp only [m0]; omega) (by dsimp only [m0, iL]; rw [hiL_nat]; omega)
        (fun t _ hhi => by omega) hriseL hgt
  have hmaxR : ∀ k : ℕ, l < k → k < lag → k ≠ iR → lexLt (SL.H p.1) p.1.2.2 (k : ℤ) (iR : ℤ) := by
    intro k hlk hklag hki
    rcases lexLt_trichotomous hrinj_p (show (k : ℤ) ≠ (iR : ℤ) by omega) with h | hgt
    · exact h
    · exfalso
      have hk_beyond : firstLowerDist (SL.H q.1) q.1.2.2 1 ≤ k - l := by
        by_contra hlt; push Not at hlt
        have h1 := hpkR.2.2.2 (k - l) (by omega) hlt (by rw [← hiR_rel]; omega)
        have h2 : lexLt (SL.H p.1) p.1.2.2 (k : ℤ) (iR : ℤ) := by
          rw [hlex_rel, hiR_rel]; convert h1 using 1; omega
        exact lexLt_asymm hgt h2
      have hfdR := firstLowerDist_spec (rfl : firstLowerDist (SL.H q.1) q.1.2.2 1 = _) (by omega)
      let m0 : ℕ := l + firstLowerDist (SL.H q.1) q.1.2.2 1
      have hm0_l : lexLt (SL.H p.1) p.1.2.2 (m0 : ℤ) (l : ℤ) := by
        rw [hlex_rel, sub_self]; convert hfdR.1 using 1; dsimp only [m0]; omega
      have hriseR : valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (SL.H p.1 (iR : ℤ) - SL.H p.1 (l : ℤ)) := by
        have h3 : SL.H p.1 (iR : ℤ) - SL.H p.1 (l : ℤ) = SL.H q.1 (sidePeakDate (SL.H q.1) q.1.2.2 1) := by
          have := hH_rel iR; have := hH_rel l; rw [hiR_rel, sub_self, SL.H_zero] at *; linarith
        rw [h3, hpkR.2.1]; exact min_le_right _ _
      exact hmax_side iR k m0 (by omega) hiR_lt (by omega) hklag hki hl_lt_R hm0_l
        (by dsimp only [m0, iR]; rw [hiR_nat]; omega) (by dsimp only [m0]; omega)
        (fun t hlo _ => by omega) hriseR hgt
  -- Step 3: Global `pairPeakIdx = iP`!
  have hpk_eq : pairPeakIdx (SL.H p.1) p.1.2.2 p.2 = (if valleyPDir (SL.H q.1) q.1.2.2 = -1 then iL else iR) := by
    let iP := if valleyPDir (SL.H q.1) q.1.2.2 = -1 then iL else iR
    have hlag2 : 2 ≤ lag := by omega
    have hiP_mem : 1 ≤ iP ∧ iP < lag := by dsimp only [iP]; split_ifs <;> omega
    have hP_beats_Q : ∀ k : ℕ, 1 ≤ k → k < lag → k ≠ iP → lexLt (SL.H p.1) p.1.2.2 (k : ℤ) (iP : ℤ) := by
      have hne_LR : sidePeakDate (SL.H q.1) q.1.2.2 1 ≠ sidePeakDate (SL.H q.1) q.1.2.2 (-1) := by
        rw [hsReq, hsLeq]; omega
      have hiLR : valleyPDir (SL.H q.1) q.1.2.2 = -1 → lexLt (SL.H p.1) p.1.2.2 (iR : ℤ) (iL : ℤ) := by
        intro hPneg
        have hQpos : valleyQDir (SL.H q.1) q.1.2.2 = 1 := by unfold valleyPDir at hPneg; omega
        rw [hlex_rel, hiR_rel, hiL_rel]
        unfold valleyQDir at hQpos
        split_ifs at hQpos with h1 h2 h3
        · exact Or.inl ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpkR.2.2.1).mp (by rwa [hpkR.2.1, hpkL.2.1]))
        · exact (lexLt_trichotomous hrinj hne_LR).resolve_right h3
      have hiRL : valleyPDir (SL.H q.1) q.1.2.2 ≠ -1 → lexLt (SL.H p.1) p.1.2.2 (iL : ℤ) (iR : ℤ) := by
        intro hPpos
        have hQneg : valleyQDir (SL.H q.1) q.1.2.2 = -1 := by
          rcases valleyQDir_eq_neg_one_or_one (SL.H q.1) q.1.2.2 with h | h
          · exact h
          · exfalso; apply hPpos; unfold valleyPDir; omega
        rw [hlex_rel, hiL_rel, hiR_rel]
        unfold valleyQDir at hQneg
        split_ifs at hQneg with h1 h2 h3
        · exact Or.inl ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpkL.2.2.1).mp (by rwa [hpkL.2.1, hpkR.2.1]))
        · exact h3
      intro k hk1 hklag hkne
      dsimp only [iP] at hkne ⊢
      split_ifs with hPneg
      · simp only [hPneg, ↓reduceIte] at hkne
        by_cases hkl : k < l
        · exact hmaxL k hk1 hkl hkne
        · by_cases hkeq : k = l
          · exact hkeq ▸ hl_lt_L
          · by_cases hkiR : k = iR
            · exact hkiR ▸ hiLR hPneg
            · exact lexLt_trans (hmaxR k (by omega) hklag hkiR) (hiLR hPneg)
      · simp only [hPneg, ↓reduceIte] at hkne
        by_cases hkl : l < k
        · exact hmaxR k hkl hklag hkne
        · by_cases hkeq : k = l
          · exact hkeq ▸ hl_lt_R
          · by_cases hkiL : k = iL
            · exact hkiL ▸ hiRL hPneg
            · exact lexLt_trans (hmaxL k hk1 (by omega) hkiL) (hiRL hPneg)
    have hspec := pairPeakIdx_spec hrinj_p hlag2
    by_contra hne
    have hlt1 := hP_beats_Q (pairPeakIdx (SL.H p.1) p.1.2.2 p.2) hspec.1 hspec.2.1 hne
    have hlt2 := hspec.2.2.2 iP (by omega) hiP_mem.2 (Ne.symm hne)
    exact lexLt_asymm hlt1 hlt2
  -- Step 4: Piece shape bound `Δ_i ≤ (1 + 1 / a) * Δ_s + d` on BOTH pieces!
  have hshape : ∀ {a d : ℝ}, 1 ≤ a → 0 ≤ d → d ≤ D →
      valleyCount SL a D p = 1 → valleyCountBand SL a d D p = 0 →
      (∀ i : ℕ, 1 ≤ i → i ≤ l → ∀ s : ℕ, min iL i ≤ s → s ≤ max iL i →
        SL.H p.1 (i : ℤ) - p.2 ≤ (1 + 1 / a) * (SL.H p.1 (s : ℤ) - p.2) + d) ∧
      (∀ i : ℕ, l ≤ i → i < lag → ∀ s : ℕ, min iR i ≤ s → s ≤ max iR i →
        SL.H p.1 (i : ℤ) - p.2 ≤ (1 + 1 / a) * (SL.H p.1 (s : ℤ) - p.2) + d) := by
    intro a d ha hd hdD hNa hBand0
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hpiece : ∀ (pk i s : ℕ), 1 ≤ pk → pk < lag → 1 ≤ i → i < lag →
        (∀ t : ℕ, min pk i ≤ t → t ≤ max pk i → t ≠ pk → t ≠ l → lexLt (SL.H p.1) p.1.2.2 (t : ℤ) (pk : ℤ)) →
        (∀ t : ℕ, min pk i < t → t < max pk i → t ≠ l) →
        (i = l → lexLt (SL.H p.1) p.1.2.2 (i : ℤ) (pk : ℤ)) →
        min pk i ≤ s → s ≤ max pk i →
        SL.H p.1 (i : ℤ) - p.2 ≤ (1 + 1 / a) * (SL.H p.1 (s : ℤ) - p.2) + d := by
      intro pk i s hpk1 hpklag hi1 hilag hpk_max hno_l hl_lt hmin_s hs_max
      have hfp := isFinitePair_pairLag (by omega : 2 ≤ lag)
      have hΔs_nn : 0 ≤ SL.H p.1 (s : ℤ) - p.2 := (sub_pos.mpr (hfp.2.2.2 s (by omega) (by omega))).le
      by_cases hHs : SL.H p.1 (i : ℤ) ≤ SL.H p.1 (s : ℤ)
      · have h1 : 0 ≤ (1 / a) * (SL.H p.1 (s : ℤ) - p.2) := by positivity
        linarith
      · push Not at hHs
        have hne : (Finset.Icc (min pk i) (max pk i)).Nonempty := ⟨s, Finset.mem_Icc.mpr ⟨hmin_s, hs_max⟩⟩
        obtain ⟨w, hw_mem, hw_min⟩ := exists_lexMin_finset hrinj_p hne
        have hw_lo : min pk i ≤ w := (Finset.mem_Icc.mp hw_mem).1
        have hw_hi : w ≤ max pk i := (Finset.mem_Icc.mp hw_mem).2
        have hHw_le_Hs : SL.H p.1 (w : ℤ) ≤ SL.H p.1 (s : ℤ) := by
          by_cases hws : w = s
          · rw [hws]
          · rcases hw_min s (Finset.mem_Icc.mpr ⟨hmin_s, hs_max⟩) (Ne.symm hws) with h | ⟨h, _⟩ <;> linarith
        have hHi_le_Hpk : SL.H p.1 (i : ℤ) ≤ SL.H p.1 (pk : ℤ) := by
          by_cases hipk : i = pk
          · rw [hipk]
          · by_cases hil : i = l
            · rcases hl_lt hil with h | ⟨h, _⟩ <;> linarith
            · rcases hpk_max i (min_le_right _ _) (le_max_right _ _) hipk hil with h | ⟨h, _⟩ <;> linarith
        have hw_ne_i : w ≠ i := fun h => by rw [h] at hHw_le_Hs; linarith
        have hw_ne_pk : w ≠ pk := fun h => by rw [h] at hHw_le_Hs; linarith
        have hw_strict_lo : min pk i < w := by
          have : w ≠ min pk i := fun h => by rcases min_cases pk i with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          omega
        have hw_strict_hi : w < max pk i := by
          have : w ≠ max pk i := fun h => by rcases max_cases pk i with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          omega
        have hw_ne_l : w ≠ l := hno_l w hw_strict_lo hw_strict_hi
        have hrise_w : ENNReal.ofReal (SL.H p.1 (i : ℤ) - SL.H p.1 (w : ℤ)) ≤ valleyRiseAt SL p.1 (w : ℤ) := by
          have h1 := valleyRiseAt_ge_of_lexMin SL p.1 hw_strict_lo hw_strict_hi
            (fun t htu htv htw => hw_min t (Finset.mem_Icc.mpr ⟨htu, htv⟩) htw)
          have h2 : SL.H p.1 (i : ℤ) ≤ min (SL.H p.1 ((min pk i : ℕ) : ℤ)) (SL.H p.1 ((max pk i : ℕ) : ℤ)) := by
            rcases le_total pk i with hle | hle
            · rw [min_eq_left hle, max_eq_right hle]; exact le_min hHi_le_Hpk le_rfl
            · rw [min_eq_right hle, max_eq_left hle]; exact le_min le_rfl hHi_le_Hpk
          exact (ENNReal.ofReal_le_ofReal (by linarith)).trans h1
        set bw := valleyRiseAt SL p.1 (w : ℤ)
        have hΔw_pos : 0 < SL.H p.1 (w : ℤ) - p.2 := sub_pos.mpr (hfp.2.2.2 w (by omega) (by omega))
        by_cases hbw_d : bw ≤ ENNReal.ofReal d
        · have hle_d : SL.H p.1 (i : ℤ) - SL.H p.1 (w : ℤ) ≤ d :=
            (ENNReal.ofReal_le_ofReal_iff hd).mp (hrise_w.trans hbw_d)
          have h1 : 0 ≤ (1 / a) * (SL.H p.1 (s : ℤ) - p.2) := by positivity
          linarith
        · push Not at hbw_d
          have hnot_le : ¬ ENNReal.ofReal (SL.H p.1 (w : ℤ) - p.2) ≤ ENNReal.ofReal a * bw := by
            intro hle_ab
            by_cases hbw_D : bw ≤ ENNReal.ofReal D
            · have h0 := (valleyCountPred_eq_zero_iff SL (fun x => ENNReal.ofReal d < valleySmallerRise (SL.H x) x.2.2 ∧
                  valleySmallerRise (SL.H x) x.2.2 ≤ ENNReal.ofReal D) a p).mp hBand0 w (by omega) (by omega)
              exact h0 ⟨⟨hbw_d, hbw_D⟩, hle_ab⟩
            · push Not at hbw_D
              exact not_valleyCount_at_other_of_lowerPair SL hD ha hq hfin hno hNa w (by omega) (by omega) hw_ne_l
                ⟨hbw_D, hle_ab⟩
          have habw_le : ENNReal.ofReal (a * (SL.H p.1 (i : ℤ) - SL.H p.1 (w : ℤ))) ≤
              ENNReal.ofReal (SL.H p.1 (w : ℤ) - p.2) := by
            rw [ENNReal.ofReal_mul ha_pos.le]
            exact (mul_le_mul_of_nonneg_left hrise_w bot_le).trans (not_le.mp hnot_le).le
          have hreal_le : a * (SL.H p.1 (i : ℤ) - SL.H p.1 (w : ℤ)) ≤ SL.H p.1 (w : ℤ) - p.2 :=
            (ENNReal.ofReal_le_ofReal_iff hΔw_pos.le).mp habw_le
          have hdiv_le : SL.H p.1 (i : ℤ) - SL.H p.1 (w : ℤ) ≤ (1 / a) * (SL.H p.1 (w : ℤ) - p.2) := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀' ha_pos]; exact hreal_le
          have h1 : (1 + 1 / a) * (SL.H p.1 (w : ℤ) - p.2) ≤ (1 + 1 / a) * (SL.H p.1 (s : ℤ) - p.2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
    refine ⟨fun i hi1 hil s hmin_s hs_max => hpiece iL i s hiL_1 (by omega) hi1 (by omega)
      (fun t hlo hhi htpk htl => hmaxL t (by omega) (by omega) htpk)
      (fun t _ hhi => by omega) (fun h => h ▸ hl_lt_L) hmin_s hs_max,
      fun i hil hilag s hmin_s hs_max => hpiece iR i s (by omega) hiR_lt (by omega) hilag
      (fun t hlo hhi htpk htl => hmaxR t (by omega) (by omega) htpk)
      (fun t hlo _ => by omega) (fun h => h ▸ hl_lt_R) hmin_s hs_max⟩
  exact ⟨hdL, hdR, ⟨hiL_1, hiL_lt, hiL_rel, hmaxL⟩, ⟨hiR_gt, hiR_lt, hiR_rel, hmaxR⟩, hpk_eq, hshape⟩

end

end SmallParameterStandardMap.TwoPeak.R18
