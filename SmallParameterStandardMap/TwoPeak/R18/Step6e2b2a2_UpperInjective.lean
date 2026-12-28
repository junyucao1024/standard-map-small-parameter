module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2b2a1_ValleyFinite

@[expose] public section

/-! # `R18` Step 6e2b2a2: Upper-Pair Injectivity & Uniform `L¹` Bound on `valleySmallerRise` (`R12` L86) -/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 3. Upper-Pair Injectivity & Uniform `L¹` Bound on `valleySmallerRise` (`R12` L86) -/

/-- Upper-pair map into peak coordinates: `(x, u) ↦ (liftShiftZ Q x, H Q - u)`. -/
noncomputable def upperPeakMap {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (p : LiftState Torus × ℝ) :
    LiftState Torus × ℝ :=
  let q := valleyQDate (SL.H p.1) p.1.2.2
  (liftShiftZ q p.1, SL.H p.1 q - p.2)

lemma measurable_upperPeakMap {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable (upperPeakMap SL) := fun s hs => by
  have heq : upperPeakMap SL ⁻¹' s =
      ⋃ q : ℤ, { p : LiftState Torus × ℝ | valleyQDate (SL.H p.1) p.1.2.2 = q } ∩
        (fun p : LiftState Torus × ℝ => (liftShiftZ q p.1, SL.H p.1 q - p.2)) ⁻¹' s := by
    ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, upperPeakMap]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨q, hq, h⟩ => hq ▸ h⟩
  rw [heq]; refine MeasurableSet.iUnion fun q => ?_
  exact ((measurable_valleyQDate SL (measurableSet_singleton q)).preimage measurable_fst).inter
    (hs.preimage (((measurable_liftShiftZ q).comp measurable_fst).prodMk
      (((SL.measurable_H q).comp measurable_fst).sub measurable_snd)))

/-- `R12` L86: On a path with injective tie marks, at most one valley `z = -m` claims `0` as its
smaller-rise side peak `Q` (with positive finite `valleySmallerRise`). -/
private lemma upperPeak_unique_valley {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {x : LiftState Torus}
    (hr : Function.Injective x.2.2) {m₁ m₂ : ℤ} (hne : m₁ ≠ m₂)
    (h1 : 0 < valleySmallerRise (SL.H (liftShiftZ (-m₁) x)) (liftShiftZ (-m₁) x).2.2 ∧
      valleySmallerRise (SL.H (liftShiftZ (-m₁) x)) (liftShiftZ (-m₁) x).2.2 < ⊤ ∧
      valleyQDate (SL.H (liftShiftZ (-m₁) x)) (liftShiftZ (-m₁) x).2.2 = m₁)
    (h2 : 0 < valleySmallerRise (SL.H (liftShiftZ (-m₂) x)) (liftShiftZ (-m₂) x).2.2 ∧
      valleySmallerRise (SL.H (liftShiftZ (-m₂) x)) (liftShiftZ (-m₂) x).2.2 < ⊤ ∧
      valleyQDate (SL.H (liftShiftZ (-m₂) x)) (liftShiftZ (-m₂) x).2.2 = m₂) : False := by
  classical
  suffices hsym : ∀ {a b : ℤ}, lexLt (SL.H x) x.2.2 (-a) (-b) →
      (0 < valleySmallerRise (SL.H (liftShiftZ (-a) x)) (liftShiftZ (-a) x).2.2 ∧
        valleySmallerRise (SL.H (liftShiftZ (-a) x)) (liftShiftZ (-a) x).2.2 < ⊤ ∧
        valleyQDate (SL.H (liftShiftZ (-a) x)) (liftShiftZ (-a) x).2.2 = a) →
      (0 < valleySmallerRise (SL.H (liftShiftZ (-b) x)) (liftShiftZ (-b) x).2.2 ∧
        valleySmallerRise (SL.H (liftShiftZ (-b) x)) (liftShiftZ (-b) x).2.2 < ⊤ ∧
        valleyQDate (SL.H (liftShiftZ (-b) x)) (liftShiftZ (-b) x).2.2 = b) → False by
    rcases lexLt_trichotomous hr (by omega : -m₁ ≠ -m₂) with hlt | hlt
    · exact hsym hlt h1 h2
    · exact hsym hlt h2 h1
  intro a b hab ⟨ha_pos, ha_fin, ha_Q⟩ ⟨hb_pos, hb_fin, hb_Q⟩
  let x1 := liftShiftZ (-a) x
  let x2 := liftShiftZ (-b) x
  have hr1 : Function.Injective x1.2.2 := fun t₁ t₂ h => by have := hr h; omega
  have hr2 : Function.Injective x2.2.2 := fun t₁ t₂ h => by have := hr h; omega
  let d1_dir := valleyQDir (SL.H x1) x1.2.2
  have hd1_dir : d1_dir = -1 ∨ d1_dir = 1 := by unfold d1_dir valleyQDir; split_ifs <;> simp
  have hsr1_eq : sideRise (SL.H x1) x1.2.2 d1_dir = valleySmallerRise (SL.H x1) x1.2.2 := by
    unfold d1_dir valleyQDir valleySmallerRise; split_ifs with hlt1 hlt2
    · exact (min_eq_left hlt1.le).symm
    · exact (min_eq_right hlt2.le).symm
    · have heq := le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1); simp [heq]
    · have heq := le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1); simp [heq]
  have hd1_ge2 : 2 ≤ firstLowerDist (SL.H x1) x1.2.2 d1_dir := by
    by_contra hlt; push Not at hlt
    rcases (by omega : firstLowerDist (SL.H x1) x1.2.2 d1_dir = 0 ∨ firstLowerDist (SL.H x1) x1.2.2 d1_dir = 1) with h0 | h1'
    · have : sideRise (SL.H x1) x1.2.2 d1_dir = ⊤ := by unfold sideRise; exact ite_eq_left_of_eq_true _ _ (eq_true h0)
      rw [hsr1_eq] at this; exact ha_fin.ne this
    · have : sideRise (SL.H x1) x1.2.2 d1_dir = 0 := by
        unfold sideRise; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), h1']; simp
      rw [hsr1_eq] at this; exact ha_pos.ne' this
  have hpk1 := sidePeakDate_spec hd1_dir hr1 (SL.H_zero x1) hd1_ge2
  have hfirst1 := firstLowerDist_spec (rfl : firstLowerDist (SL.H x1) x1.2.2 d1_dir = _) (by omega)
  let d1 := firstLowerDist (SL.H x1) x1.2.2 d1_dir
  let b1 : ℤ := -a + d1_dir * (d1 : ℤ)
  have hb1_lt_z1 : lexLt (SL.H x) x.2.2 b1 (-a) := by
    have h := (lexLt_shiftZ SL (-a) (d1_dir * (d1 : ℤ)) 0 x).mp hfirst1.1
    rwa [zero_add, add_comm] at h
  have hb1_lt_z2 : lexLt (SL.H x) x.2.2 b1 (-b) := lexLt_trans hb1_lt_z1 hab
  -- Similarly for `x2`
  let d2_dir := valleyQDir (SL.H x2) x2.2.2
  have hd2_dir : d2_dir = -1 ∨ d2_dir = 1 := by unfold d2_dir valleyQDir; split_ifs <;> simp
  have hsr2_eq : sideRise (SL.H x2) x2.2.2 d2_dir = valleySmallerRise (SL.H x2) x2.2.2 := by
    unfold d2_dir valleyQDir valleySmallerRise; split_ifs with hlt1 hlt2
    · exact (min_eq_left hlt1.le).symm
    · exact (min_eq_right hlt2.le).symm
    · have heq := le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1); simp [heq]
    · have heq := le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1); simp [heq]
  have hd2_ge2 : 2 ≤ firstLowerDist (SL.H x2) x2.2.2 d2_dir := by
    by_contra hlt; push Not at hlt
    rcases (by omega : firstLowerDist (SL.H x2) x2.2.2 d2_dir = 0 ∨ firstLowerDist (SL.H x2) x2.2.2 d2_dir = 1) with h0 | h1'
    · have : sideRise (SL.H x2) x2.2.2 d2_dir = ⊤ := by unfold sideRise; exact ite_eq_left_of_eq_true _ _ (eq_true h0)
      rw [hsr2_eq] at this; exact hb_fin.ne this
    · have : sideRise (SL.H x2) x2.2.2 d2_dir = 0 := by
        unfold sideRise; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), h1']; simp
      rw [hsr2_eq] at this; exact hb_pos.ne' this
  have hpk2 := sidePeakDate_spec hd2_dir hr2 (SL.H_zero x2) hd2_ge2
  have hfirst2 := firstLowerDist_spec (rfl : firstLowerDist (SL.H x2) x2.2.2 d2_dir = _) (by omega)
  obtain ⟨s1, hs1_1, hs1_lt, hs1_eq⟩ := hpk1.1
  obtain ⟨s2, hs2_1, hs2_lt, hs2_eq⟩ := hpk2.1
  have ha_eq : a = d1_dir * (s1 : ℤ) := ha_Q.symm.trans hs1_eq
  have hb_eq : b = d2_dir * (s2 : ℤ) := hb_Q.symm.trans hs2_eq
  -- Show `-b` lies strictly inside `(-a, b1)` (in order `min (-a) b1 < -b < max (-a) b1`)
  have hbetween : ∀ t : ℤ, (∃ s : ℕ, 1 ≤ s ∧ s < s2 ∧ t = -b + d2_dir * (s : ℤ)) →
      lexLt (SL.H x) x.2.2 (-b) t := fun t ⟨s, hs1, hslt, ht⟩ => by
    have hnot := hfirst2.2 s hs1 (lt_trans hslt hs2_lt)
    have hne_s : d2_dir * (s : ℤ) ≠ 0 := by rcases hd2_dir with h | h <;> rw [h] <;> omega
    have hlt2 := (lexLt_trichotomous hr2 hne_s).resolve_left hnot
    have hshift := (lexLt_shiftZ SL (-b) 0 (d2_dir * (s : ℤ)) x).mp hlt2
    rwa [zero_add, add_comm, ← ht] at hshift
  have hzb_in : min (-a) b1 < -b ∧ -b < max (-a) b1 := by
    have hne_za : -b ≠ -a := fun h => lexLt_irrefl _ _ (-a) (h ▸ hab)
    have hne_b1 : -b ≠ b1 := fun h => lexLt_irrefl _ _ b1 (h ▸ hb1_lt_z2)
    by_contra hnot
    have hout : -b < min (-a) b1 ∨ max (-a) b1 < -b := by omega
    have h0_in : min (-a) b1 < 0 ∧ 0 < max (-a) b1 := by
      dsimp only [b1]; rcases hd1_dir with h | h <;> rw [h] at ha_eq ⊢ <;> omega
    -- Either `-a` or `b1` lies strictly between `-b` and `0`!
    rcases hd2_dir with h2d | h2d
    · rw [h2d] at hb_eq
      -- `-b > 0`, `d2_dir = -1`, moving from `-b` toward `0` subtracts `1`..`s2-1`
      have hgt : max (-a) b1 < -b := by omega
      have hmax_pos : 0 < max (-a) b1 := h0_in.2
      have hmax_lt : lexLt (SL.H x) x.2.2 (-b) (max (-a) b1) :=
        hbetween (max (-a) b1) ⟨(-b - max (-a) b1).toNat, by omega, by omega, by rw [h2d]; omega⟩
      rcases max_choice (-a) b1 with hm | hm <;> rw [hm] at hmax_lt
      · exact lexLt_irrefl _ _ (-a) (lexLt_trans hab hmax_lt)
      · exact lexLt_irrefl _ _ b1 (lexLt_trans hb1_lt_z2 hmax_lt)
    · rw [h2d] at hb_eq
      -- `-b < 0`, `d2_dir = 1`, moving from `-b` toward `0` adds `1`..`s2-1`
      have hlt : -b < min (-a) b1 := by omega
      have hmin_lt : lexLt (SL.H x) x.2.2 (-b) (min (-a) b1) :=
        hbetween (min (-a) b1) ⟨(min (-a) b1 - (-b)).toNat, by omega, by omega, by rw [h2d]; omega⟩
      rcases min_choice (-a) b1 with hm | hm <;> rw [hm] at hmin_lt
      · exact lexLt_irrefl _ _ (-a) (lexLt_trans hab hmin_lt)
      · exact lexLt_irrefl _ _ b1 (lexLt_trans hb1_lt_z2 hmin_lt)
  -- Now look at `x2`'s OTHER side `d2_opp = -d2_dir`!
  let d2_opp : ℤ := -d2_dir
  have hd2_opp : d2_opp = -1 ∨ d2_opp = 1 := by
    dsimp only [d2_opp]; rcases hd2_dir with h | h <;> rw [h] <;> simp
  -- Whichever of `-a, b1` lies on the `d2_opp` side of `-b` gives a strictly lower rank on `d2_opp`!
  have hex_opp : ∃ n : ℕ, lexLt (SL.H x2) x2.2.2 (d2_opp * ((n + 1 : ℕ) : ℤ)) 0 ∧
      min (-a) b1 ≤ -b + d2_opp * ((n + 1 : ℕ) : ℤ) ∧ -b + d2_opp * ((n + 1 : ℕ) : ℤ) ≤ max (-a) b1 := by
    rcases hd2_opp with ho | ho
    · -- `d2_opp = -1`: take `target = min (-a) b1 < -b`
      refine ⟨(-b - min (-a) b1 - 1).toNat, ?_, by rw [ho]; omega, by rw [ho]; omega⟩
      rw [lexLt_shiftZ, zero_add, ho, show -1 * (((-b - min (-a) b1 - 1).toNat + 1 : ℕ) : ℤ) + -b =
        min (-a) b1 by omega]
      rcases min_choice (-a) b1 with hm | hm <;> rw [hm]
      · exact hab
      · exact hb1_lt_z2
    · -- `d2_opp = 1`: take `target = max (-a) b1 > -b`
      refine ⟨(max (-a) b1 - (-b) - 1).toNat, ?_, by rw [ho]; omega, by rw [ho]; omega⟩
      rw [lexLt_shiftZ, zero_add, ho, show 1 * (((max (-a) b1 - (-b) - 1).toNat + 1 : ℕ) : ℤ) + -b =
        max (-a) b1 by omega]
      rcases max_choice (-a) b1 with hm | hm <;> rw [hm]
      · exact hab
      · exact hb1_lt_z2
  obtain ⟨n_opp, hn_opp_lt, hn_opp_lo, hn_opp_hi⟩ := hex_opp
  have hd2_opp_pos : 1 ≤ firstLowerDist (SL.H x2) x2.2.2 d2_opp := by
    unfold firstLowerDist; rw [dite_eq_left_of_eq_true (eq_true ⟨n_opp, hn_opp_lt⟩)]; omega
  have hd2_opp_le : firstLowerDist (SL.H x2) x2.2.2 d2_opp ≤ n_opp + 1 := by
    unfold firstLowerDist; rw [dite_eq_left_of_eq_true (eq_true ⟨n_opp, hn_opp_lt⟩)]
    exact Nat.add_le_add_right (Nat.find_min' _ hn_opp_lt) 1
  have hsr_opp_ge : valleySmallerRise (SL.H x2) x2.2.2 ≤ sideRise (SL.H x2) x2.2.2 d2_opp := by
    unfold valleySmallerRise; rcases hd2_opp with ho | ho <;> rw [ho]
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hd2_opp_ge2 : 2 ≤ firstLowerDist (SL.H x2) x2.2.2 d2_opp := by
    by_contra hlt; push Not at hlt
    have h1' : firstLowerDist (SL.H x2) x2.2.2 d2_opp = 1 := by omega
    have h0 : sideRise (SL.H x2) x2.2.2 d2_opp = 0 := by
      unfold sideRise; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), h1']; simp
    rw [h0] at hsr_opp_ge; exact not_lt_of_ge hsr_opp_ge hb_pos
  have hpk_opp := sidePeakDate_spec hd2_opp hr2 (SL.H_zero x2) hd2_opp_ge2
  obtain ⟨s_opp, hs_opp1, hs_opp_lt, hs_opp_eq⟩ := hpk_opp.1
  let P2 : ℤ := -b + sidePeakDate (SL.H x2) x2.2.2 d2_opp
  -- `P2` lies strictly inside `(min (-a) b1, max (-a) b1)` and `P2 ≠ 0`
  have hP2_in : min (-a) b1 < P2 ∧ P2 < max (-a) b1 := by
    dsimp only [P2]; rw [hs_opp_eq]
    rcases hd2_opp with ho | ho <;> rw [ho] at hn_opp_lo hn_opp_hi ⊢ <;> omega
  have hP2_ne0 : P2 ≠ 0 := by
    dsimp only [P2]; rw [hs_opp_eq]
    dsimp only [d2_opp] at hs_opp_eq ⊢
    rcases hd2_dir with h2d | h2d <;> rw [h2d] at hb_eq ⊢ <;> omega
  -- By `valleyQDir` definition, `lexLt 0 P2`!
  have h0_lt_P2 : lexLt (SL.H x) x.2.2 0 P2 := by
    have hlt_x2 : lexLt (SL.H x2) x2.2.2 (sidePeakDate (SL.H x2) x2.2.2 d2_dir)
        (sidePeakDate (SL.H x2) x2.2.2 d2_opp) := by
      have hsr_lt_or_eq : sideRise (SL.H x2) x2.2.2 d2_dir < sideRise (SL.H x2) x2.2.2 d2_opp ∨
          sideRise (SL.H x2) x2.2.2 d2_dir = sideRise (SL.H x2) x2.2.2 d2_opp :=
        lt_or_eq_of_le (hsr2_eq.symm ▸ hsr_opp_ge)
      rcases hsr_lt_or_eq with hlt_sr | heq_sr
      · rw [← hpk2.2.1, ← hpk_opp.2.1] at hlt_sr
        exact Or.inl ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpk2.2.2.1).mp hlt_sr)
      · -- Tie: `valleyQDir` chose `d2_dir` so `lexLt (sidePeak d2_dir) (sidePeak d2_opp)`!
        have hsr_eq1 : sideRise (SL.H x2) x2.2.2 (-1) = sideRise (SL.H x2) x2.2.2 1 := by
          dsimp only [d2_opp] at heq_sr; rcases hd2_dir with h2d | h2d <;> rw [h2d] at heq_sr
          · simpa using heq_sr
          · simpa using heq_sr.symm
        have hqdir : d2_dir = if lexLt (SL.H x2) x2.2.2 (sidePeakDate (SL.H x2) x2.2.2 (-1))
            (sidePeakDate (SL.H x2) x2.2.2 1) then -1 else 1 := by
          unfold d2_dir valleyQDir
          rw [hsr_eq1, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _)),
            ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _))]
        by_cases htie : lexLt (SL.H x2) x2.2.2 (sidePeakDate (SL.H x2) x2.2.2 (-1))
            (sidePeakDate (SL.H x2) x2.2.2 1)
        · have h1' : d2_dir = -1 := by rw [hqdir, ite_eq_left_of_eq_true _ _ (eq_true htie)]
          have h2' : d2_opp = 1 := by dsimp only [d2_opp]; rw [h1']; norm_num
          rwa [h1', h2']
        · have h1' : d2_dir = 1 := by rw [hqdir, ite_eq_right_of_eq_false _ _ (eq_false htie)]
          have h2' : d2_opp = -1 := by dsimp only [d2_opp]; rw [h1']
          rw [h1', h2']
          have hne_pk : sidePeakDate (SL.H x2) x2.2.2 (-1) ≠ sidePeakDate (SL.H x2) x2.2.2 1 := by
            intro heq; rw [h1'] at hs2_eq; rw [h2'] at hs_opp_eq; omega
          exact (lexLt_trichotomous hr2 hne_pk).resolve_left htie
    have hshift := (lexLt_shiftZ SL (-b) (sidePeakDate (SL.H x2) x2.2.2 d2_dir)
      (sidePeakDate (SL.H x2) x2.2.2 d2_opp) x).mp hlt_x2
    have hleft_0 : sidePeakDate (SL.H x2) x2.2.2 d2_dir + -b = 0 := by
      change valleyQDate (SL.H x2) x2.2.2 + -b = 0; rw [hb_Q]; omega
    rw [hleft_0, add_comm] at hshift; exact hshift
  -- Yet `P2` lies strictly inside `x1`'s `Q`-side, contradicting maximality of `0` (`sidePeakDate x1 d1_dir`)!
  have hP2_lt_0 : lexLt (SL.H x) x.2.2 P2 0 := by
    have hsP : ∃ s : ℕ, 1 ≤ s ∧ s < d1 ∧ P2 = -a + d1_dir * (s : ℤ) := by
      dsimp only [b1] at hP2_in
      rcases hd1_dir with h1d | h1d <;> rw [h1d] at hP2_in ⊢
      · refine ⟨(-a - P2).toNat, by omega, by omega, by omega⟩
      · refine ⟨(P2 - (-a)).toNat, by omega, by omega, by omega⟩
    obtain ⟨sP, hsP1, hsPlt, hsPeq⟩ := hsP
    have hlt1 := hpk1.2.2.2 sP hsP1 hsPlt (by
      intro heq; apply hP2_ne0; rw [hsPeq, heq]
      change -a + valleyQDate (SL.H x1) x1.2.2 = 0; rw [ha_Q]; omega)
    have hshift := (lexLt_shiftZ SL (-a) (d1_dir * (sP : ℤ)) (sidePeakDate (SL.H x1) x1.2.2 d1_dir) x).mp hlt1
    have hR0 : sidePeakDate (SL.H x1) x1.2.2 d1_dir + -a = 0 := by
      change valleyQDate (SL.H x1) x1.2.2 + -a = 0; rw [ha_Q]; omega
    rw [add_comm (d1_dir * (sP : ℤ)), ← hsPeq, hR0] at hshift; exact hshift
  exact lexLt_irrefl _ _ 0 (lexLt_trans h0_lt_P2 hP2_lt_0)

/-- `R12` L86: `upperPeakMap SL` pushes `(SL.ν.prod vol)|_{0 < u < b_0}` into `map (toPeakEnd SL) (pairMeas SL)`,
and hence `∫⁻ x, valleySmallerRise (SL.H x) x.2.2 ∂SL.ν ≤ pairMeas SL univ`. -/
theorem map_upperPeakMap_le_and_lintegral_valleySmallerRise_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measure.map (upperPeakMap SL)
      ((SL.ν.prod (volume : Measure ℝ)).restrict
        { p | 0 < p.2 ∧ ENNReal.ofReal p.2 < valleySmallerRise (SL.H p.1) p.1.2.2 }) ≤
      Measure.map (toPeakEnd SL) (pairMeas SL) ∧
    (∫⁻ x, valleySmallerRise (SL.H x) x.2.2 ∂SL.ν) ≤ pairMeas SL univ := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  obtain ⟨hmap_pair, _, _⟩ := map_toPeakEnd_pairMeas_and_highPairMeas SL
  obtain ⟨hm_inj, hnull_inj, _, _⟩ := prod_null_tie_and_inj SL
  have hae_fin : ∀ᵐ x ∂SL.ν, valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := (ae_firstLowerDist_left_pos SL).2
  have hnull_top : μP { p : LiftState Torus × ℝ | valleySmallerRise (SL.H p.1) p.1.2.2 = ⊤ } = 0 := by
    have h0 : SL.ν { x : LiftState Torus | valleySmallerRise (SL.H x) x.2.2 = ⊤ } = 0 := by
      simpa only [not_ne_iff] using ae_iff.mp hae_fin
    rw [show { p : LiftState Torus × ℝ | valleySmallerRise (SL.H p.1) p.1.2.2 = ⊤ } =
        { x | valleySmallerRise (SL.H x) x.2.2 = ⊤ } ×ˢ univ by ext p; simp,
      Measure.prod_prod, h0, zero_mul]
  let Dom : Set (LiftState Torus × ℝ) :=
    { p | 0 < p.2 ∧ ENNReal.ofReal p.2 < valleySmallerRise (SL.H p.1) p.1.2.2 }
  have hDom_m : MeasurableSet Dom := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      ((measurable_valleySmallerRise SL).comp measurable_fst))
  let Cod : Set (LiftState Torus × ℝ) :=
    { q | 0 < q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 }
  have hCod_m : MeasurableSet Cod := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      ((measurable_peakPersist SL).comp measurable_fst))
  let f (m : ℤ) (p : LiftState Torus × ℝ) : LiftState Torus × ℝ := (liftShiftZ m p.1, SL.H p.1 m - p.2)
  let fInv (m : ℤ) (q : LiftState Torus × ℝ) : LiftState Torus × ℝ := (liftShiftZ (-m) q.1, -q.2 - SL.H q.1 (-m))
  have hf_mp : ∀ m : ℤ, MeasurePreserving (f m) μP μP := fun m => by
    have hneg_mp : MeasurePreserving (Prod.map id (Neg.neg : ℝ → ℝ)) μP μP :=
      (MeasurePreserving.id SL.ν).prod ⟨measurable_neg, Measure.map_neg_eq_self (volume : Measure ℝ)⟩
    have heq : f m = (Prod.map id Neg.neg) ∘ reroot SL m := funext fun p => by simp [f, reroot]
    rw [heq]; exact hneg_mp.comp (reroot_mp SL m)
  have hfInv_mp : ∀ m : ℤ, MeasurePreserving (fInv m) μP μP := fun m => by
    have hneg_mp : MeasurePreserving (Prod.map id (Neg.neg : ℝ → ℝ)) μP μP :=
      (MeasurePreserving.id SL.ν).prod ⟨measurable_neg, Measure.map_neg_eq_self (volume : Measure ℝ)⟩
    have heq : fInv m = reroot SL (-m) ∘ (Prod.map id Neg.neg) := funext fun q => by simp [fInv, reroot]
    rw [heq]; exact (reroot_mp SL (-m)).comp hneg_mp
  have hle_map : Measure.map (upperPeakMap SL) (μP.restrict Dom) ≤ μP.restrict Cod := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.map_apply (measurable_upperPeakMap SL) hA,
      Measure.restrict_apply (hA.preimage (measurable_upperPeakMap SL)), Measure.restrict_apply hA]
    let GoodDom : Set (LiftState Torus × ℝ) :=
      Dom ∩ { p | Function.Injective p.1.2.2 ∧ valleySmallerRise (SL.H p.1) p.1.2.2 < ⊤ }
    have hGD_m : MeasurableSet GoodDom := hDom_m.inter ((hm_inj.preimage measurable_fst).inter
      (measurableSet_lt ((measurable_valleySmallerRise SL).comp measurable_fst) measurable_const))
    have hnull_diff : μP ((upperPeakMap SL ⁻¹' A ∩ Dom) \ (upperPeakMap SL ⁻¹' A ∩ GoodDom)) = 0 :=
      measure_mono_null (fun p ⟨⟨hpA, hpD⟩, hnot⟩ => by
        by_contra h; simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
        exact hnot ⟨hpA, hpD, h.1, lt_top_iff_ne_top.mpr h.2⟩)
        (measure_union_null hnull_inj hnull_top)
    have hpiece_eq : ∀ m : ℤ,
        μP (upperPeakMap SL ⁻¹' A ∩ GoodDom ∩ { p | valleyQDate (SL.H p.1) p.1.2.2 = m }) =
        μP (fInv m ⁻¹' (f m ⁻¹' A ∩ GoodDom ∩ { p | valleyQDate (SL.H p.1) p.1.2.2 = m })) := fun m => by
      have hm_set : MeasurableSet (f m ⁻¹' A ∩ GoodDom ∩ { p | valleyQDate (SL.H p.1) p.1.2.2 = m }) :=
        ((hA.preimage (hf_mp m).measurable).inter hGD_m).inter
          ((measurable_valleyQDate SL (measurableSet_singleton m)).preimage measurable_fst)
      rw [(hfInv_mp m).measure_preimage hm_set.nullMeasurableSet]
      congr 1; ext p; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, upperPeakMap, f]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by rwa [h3] at h1, h2⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by rwa [h3], h2⟩, h3⟩⟩
    let Im (m : ℤ) : Set (LiftState Torus × ℝ) :=
      fInv m ⁻¹' (f m ⁻¹' A ∩ GoodDom ∩ { p | valleyQDate (SL.H p.1) p.1.2.2 = m })
    have hIm_m : ∀ m : ℤ, MeasurableSet (Im m) := fun m =>
      (((hA.preimage (hf_mp m).measurable).inter hGD_m).inter
        ((measurable_valleyQDate SL (measurableSet_singleton m)).preimage measurable_fst)).preimage
        (hfInv_mp m).measurable
    have hIm_disj : Pairwise fun m₁ m₂ : ℤ => Disjoint (Im m₁) (Im m₂) := by
      intro m₁ m₂ hne; rw [disjoint_left]; intro q h1 h2
      have h1inj : Function.Injective (fInv m₁ q).1.2.2 := h1.1.2.2.1
      have hrq : Function.Injective q.1.2.2 := fun t₁ t₂ h => by
        have := @h1inj (t₁ + m₁) (t₂ + m₁) (by
          dsimp only [fInv, liftShiftZ]; simpa only [add_neg_cancel_right] using h)
        omega
      refine upperPeak_unique_valley SL hrq hne ?_ ?_
      · exact ⟨lt_of_le_of_lt zero_le h1.1.2.1.2, h1.1.2.2.2, h1.2⟩
      · exact ⟨lt_of_le_of_lt zero_le h2.1.2.1.2, h2.1.2.2.2, h2.2⟩
    have hIm_sub : ∀ m : ℤ, Im m ⊆ A ∩ Cod := fun m q hq => by
      have hff : f m (fInv m q) = q := by
        dsimp only [f, fInv]; refine Prod.ext (by dsimp only; rw [liftShiftZ_add, add_neg_cancel, liftShiftZ_zero]) (by
          dsimp only; rw [H_shiftZ, add_neg_cancel, SL.H_zero]; ring)
      refine ⟨by simpa [hff] using hq.1.1, ?_⟩
      -- Show `q ∈ Cod`: `0 < q.2` and `ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2`
      let p := fInv m q
      have hp_GD : p ∈ GoodDom := hq.1.2
      have hp_Q : valleyQDate (SL.H p.1) p.1.2.2 = m := hq.2
      have hq_eq : q = f m p := hff.symm
      let dir := valleyQDir (SL.H p.1) p.1.2.2
      have hdir : dir = -1 ∨ dir = 1 := by unfold dir valleyQDir; split_ifs <;> simp
      have hsr_eq : sideRise (SL.H p.1) p.1.2.2 dir = valleySmallerRise (SL.H p.1) p.1.2.2 := by
        unfold dir valleyQDir valleySmallerRise; split_ifs with hlt1 hlt2
        · exact (min_eq_left hlt1.le).symm
        · exact (min_eq_right hlt2.le).symm
        · have heq := le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1); simp [heq]
        · have heq := le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1); simp [heq]
      have hd_ge2 : 2 ≤ firstLowerDist (SL.H p.1) p.1.2.2 dir := by
        by_contra hlt; push Not at hlt
        rcases (by omega : firstLowerDist (SL.H p.1) p.1.2.2 dir = 0 ∨ firstLowerDist (SL.H p.1) p.1.2.2 dir = 1) with h0 | h1'
        · have : sideRise (SL.H p.1) p.1.2.2 dir = ⊤ := by unfold sideRise; exact ite_eq_left_of_eq_true _ _ (eq_true h0)
          rw [hsr_eq] at this; exact hp_GD.2.2.ne this
        · have : sideRise (SL.H p.1) p.1.2.2 dir = 0 := by
            unfold sideRise; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), h1']; simp
          rw [hsr_eq] at this; exact not_lt_of_ge zero_le (this ▸ hp_GD.1.2)
      have hpk := sidePeakDate_spec hdir hp_GD.2.1 (SL.H_zero p.1) hd_ge2
      have hfirst := firstLowerDist_spec (rfl : firstLowerDist (SL.H p.1) p.1.2.2 dir = _) (by omega)
      obtain ⟨s, hs1, hs_lt, hs_eq⟩ := hpk.1
      have hm_eq : m = dir * (s : ℤ) := hp_Q.symm.trans hs_eq
      have hu_lt_Hm : p.2 < SL.H p.1 m := by
        have hlt_sr : ENNReal.ofReal p.2 < ENNReal.ofReal (SL.H p.1 m) := by
          rw [← hp_Q]; exact hpk.2.1.symm ▸ hsr_eq.symm ▸ hp_GD.1.2
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp_GD.1.1.le).mp hlt_sr
      have hq2_eq : q.2 = SL.H p.1 m - p.2 := by rw [hq_eq]
      have hq1_eq : q.1 = liftShiftZ m p.1 := by rw [hq_eq]
      refine ⟨by linarith, lt_min ?_ ?_⟩
      · -- `peakPersistSide (-1)` witness: either `0` or `dir * d`, whichever is `< m`
        unfold peakPersistSide
        rcases hdir with hdir' | hdir'
        · -- `dir = -1`, so `m = -s`, boundary `b_p = -d < m` is at distance `d - s` to the left!
          let d := firstLowerDist (SL.H p.1) p.1.2.2 dir
          refine lt_iSup_iff.mpr ⟨d - s - 1, ?_⟩
          have hcond : ∀ r ∈ Finset.range (d - s - 1 + 1),
              lexLt (SL.H q.1) q.1.2.2 (-1 * ((r + 1 : ℕ) : ℤ)) 0 := fun r hr' => by
            rw [Finset.mem_range] at hr'; rw [hq1_eq, lexLt_shiftZ, zero_add]
            by_cases hlt : s + (r + 1) < d
            · rw [show -1 * ((r + 1 : ℕ) : ℤ) + m = dir * ((s + (r + 1) : ℕ) : ℤ) by rw [hm_eq, hdir']; omega]
              exact hp_Q ▸ hpk.2.2.2 (s + (r + 1)) (by omega) hlt (by rw [hs_eq, hdir']; omega)
            · rw [show -1 * ((r + 1 : ℕ) : ℤ) + m = dir * (d : ℤ) by rw [hm_eq, hdir']; omega]
              have h0_lt : lexLt (SL.H p.1) p.1.2.2 0 m := Or.inl (by rw [SL.H_zero]; linarith [hp_GD.1.1])
              exact lexLt_trans hfirst.1 h0_lt
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hq1_eq, H_shiftZ, hq2_eq,
            show -1 * ((d - s - 1 + 1 : ℕ) : ℤ) + m = dir * (d : ℤ) by rw [hm_eq, hdir']; omega]
          have hHd_le : SL.H p.1 (dir * (d : ℤ)) ≤ 0 := by
            rcases hfirst.1 with h | ⟨h, _⟩ <;> [rw [SL.H_zero] at h; rw [SL.H_zero] at h] <;> linarith
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hp_GD.1.1, hu_lt_Hm, hHd_le])).mpr (by linarith [hp_GD.1.1, hHd_le])
        · -- `dir = 1`, so `m = s > 0`, origin `0` is at distance `s` to the left!
          refine lt_iSup_iff.mpr ⟨s - 1, ?_⟩
          have hcond : ∀ r ∈ Finset.range (s - 1 + 1),
              lexLt (SL.H q.1) q.1.2.2 (-1 * ((r + 1 : ℕ) : ℤ)) 0 := fun r hr' => by
            rw [Finset.mem_range] at hr'; rw [hq1_eq, lexLt_shiftZ, zero_add]
            by_cases hlt : r + 1 < s
            · rw [show -1 * ((r + 1 : ℕ) : ℤ) + m = dir * ((s - (r + 1) : ℕ) : ℤ) by rw [hm_eq, hdir']; omega]
              exact hp_Q ▸ hpk.2.2.2 (s - (r + 1)) (by omega) (by omega) (by rw [hs_eq, hdir']; omega)
            · rw [show -1 * ((r + 1 : ℕ) : ℤ) + m = 0 by rw [hm_eq, hdir']; omega]
              exact Or.inl (by rw [SL.H_zero]; linarith [hp_GD.1.1])
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hq1_eq, H_shiftZ, hq2_eq,
            show -1 * ((s - 1 + 1 : ℕ) : ℤ) + m = 0 by rw [hm_eq, hdir']; omega, SL.H_zero]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hp_GD.1.1])).mpr (by linarith [hp_GD.1.1])
      · -- `peakPersistSide 1` witness: symmetric!
        unfold peakPersistSide
        rcases hdir with hdir' | hdir'
        · -- `dir = -1`, origin `0` is at distance `s` to the right!
          refine lt_iSup_iff.mpr ⟨s - 1, ?_⟩
          have hcond : ∀ r ∈ Finset.range (s - 1 + 1),
              lexLt (SL.H q.1) q.1.2.2 (1 * ((r + 1 : ℕ) : ℤ)) 0 := fun r hr' => by
            rw [Finset.mem_range] at hr'; rw [hq1_eq, lexLt_shiftZ, zero_add]
            by_cases hlt : r + 1 < s
            · rw [show 1 * ((r + 1 : ℕ) : ℤ) + m = dir * ((s - (r + 1) : ℕ) : ℤ) by rw [hm_eq, hdir']; omega]
              exact hp_Q ▸ hpk.2.2.2 (s - (r + 1)) (by omega) (by omega) (by rw [hs_eq, hdir']; omega)
            · rw [show 1 * ((r + 1 : ℕ) : ℤ) + m = 0 by rw [hm_eq, hdir']; omega]
              exact Or.inl (by rw [SL.H_zero]; linarith [hp_GD.1.1])
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hq1_eq, H_shiftZ, hq2_eq,
            show 1 * ((s - 1 + 1 : ℕ) : ℤ) + m = 0 by rw [hm_eq, hdir']; omega, SL.H_zero]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hp_GD.1.1])).mpr (by linarith [hp_GD.1.1])
        · -- `dir = 1`, boundary `d > s` is at distance `d - s` to the right!
          let d := firstLowerDist (SL.H p.1) p.1.2.2 dir
          refine lt_iSup_iff.mpr ⟨d - s - 1, ?_⟩
          have hcond : ∀ r ∈ Finset.range (d - s - 1 + 1),
              lexLt (SL.H q.1) q.1.2.2 (1 * ((r + 1 : ℕ) : ℤ)) 0 := fun r hr' => by
            rw [Finset.mem_range] at hr'; rw [hq1_eq, lexLt_shiftZ, zero_add]
            by_cases hlt : s + (r + 1) < d
            · rw [show 1 * ((r + 1 : ℕ) : ℤ) + m = dir * ((s + (r + 1) : ℕ) : ℤ) by rw [hm_eq, hdir']; omega]
              exact hp_Q ▸ hpk.2.2.2 (s + (r + 1)) (by omega) hlt (by rw [hs_eq, hdir']; omega)
            · rw [show 1 * ((r + 1 : ℕ) : ℤ) + m = dir * (d : ℤ) by rw [hm_eq, hdir']; omega]
              have h0_lt : lexLt (SL.H p.1) p.1.2.2 0 m := Or.inl (by rw [SL.H_zero]; linarith [hp_GD.1.1])
              exact lexLt_trans hfirst.1 h0_lt
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hq1_eq, H_shiftZ, hq2_eq,
            show 1 * ((d - s - 1 + 1 : ℕ) : ℤ) + m = dir * (d : ℤ) by rw [hm_eq, hdir']; omega]
          have hHd_le : SL.H p.1 (dir * (d : ℤ)) ≤ 0 := by
            rcases hfirst.1 with h | ⟨h, _⟩ <;> [rw [SL.H_zero] at h; rw [SL.H_zero] at h] <;> linarith
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hp_GD.1.1, hu_lt_Hm, hHd_le])).mpr (by linarith [hp_GD.1.1, hHd_le])
    calc μP (upperPeakMap SL ⁻¹' A ∩ Dom)
        ≤ μP (upperPeakMap SL ⁻¹' A ∩ GoodDom) +
          μP ((upperPeakMap SL ⁻¹' A ∩ Dom) \ (upperPeakMap SL ⁻¹' A ∩ GoodDom)) :=
          (measure_mono fun p hp => by
            by_cases h : p ∈ upperPeakMap SL ⁻¹' A ∩ GoodDom; exact Or.inl h; exact Or.inr ⟨hp, h⟩).trans
            (measure_union_le _ _)
      _ = μP (upperPeakMap SL ⁻¹' A ∩ GoodDom) := by rw [hnull_diff, add_zero]
      _ = ∑' m : ℤ, μP (upperPeakMap SL ⁻¹' A ∩ GoodDom ∩ { p | valleyQDate (SL.H p.1) p.1.2.2 = m }) := by
          conv_lhs => rw [show upperPeakMap SL ⁻¹' A ∩ GoodDom =
              ⋃ m : ℤ, (upperPeakMap SL ⁻¹' A ∩ GoodDom ∩ { p | valleyQDate (SL.H p.1) p.1.2.2 = m }) by
            ext p; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
            exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩]
          exact measure_iUnion (fun _ _ hne => disjoint_left.mpr fun _ h1 h2 => hne (h1.2.symm.trans h2.2))
            fun m => ((hA.preimage (measurable_upperPeakMap SL)).inter hGD_m).inter
              ((measurable_valleyQDate SL (measurableSet_singleton m)).preimage measurable_fst)
      _ = ∑' m : ℤ, μP (Im m) := tsum_congr hpiece_eq
      _ = μP (⋃ m : ℤ, Im m) := (measure_iUnion hIm_disj hIm_m).symm
      _ ≤ μP (A ∩ Cod) := measure_mono (iUnion_subset hIm_sub)
  refine ⟨hmap_pair.symm ▸ hle_map, ?_⟩
  have huniv := Measure.le_iff'.mp (hmap_pair.symm ▸ hle_map) univ
  rw [Measure.map_apply (measurable_upperPeakMap SL) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.map_apply (measurable_toPeakEnd SL) MeasurableSet.univ,
    preimage_univ] at huniv
  refine le_trans ?_ huniv
  rw [Measure.prod_apply hDom_m]
  refine le_of_eq (lintegral_congr fun x => ?_)
  cases hB : valleySmallerRise (SL.H x) x.2.2 with
  | top =>
    rw [show Prod.mk x ⁻¹' Dom = Ioi (0 : ℝ) by ext u; simp [Dom, hB, ENNReal.ofReal_lt_top], Real.volume_Ioi]
  | coe a =>
    rw [show Prod.mk x ⁻¹' Dom = Ioo (0 : ℝ) (a : ℝ) by
      ext u; simp only [Dom, mem_preimage, mem_ofPred_eq, mem_Ioo, hB]
      exact ⟨fun ⟨hu, hlt⟩ => ⟨hu, by rwa [← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le] at hlt⟩,
        fun ⟨hu, hlt⟩ => ⟨hu, by rwa [← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le]⟩⟩,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal]

end SmallParameterStandardMap.TwoPeak.R18
