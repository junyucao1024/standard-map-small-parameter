module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c1b1_ValleyCount
public import SmallParameterStandardMap.TwoPeak.R18.Step7a2b1c_PeakDensities

@[expose] public section

/-!
# `R18` Step 7c1b2: Peak-Shift Variation & Level-Shift Symmetric Difference (`R05` L55–61)

Proves `peakShiftVar_le_of_valley_crossings`: for any measurable selection `Sel` whose membership
changes under `(x, H) ↦ (x, H + r)` (`r ≥ 0`) only when an interior valley `z` with `b_z > D`
either enters the excursion or crosses one of finitely many thresholds `c_i * b_z`, BOTH
`peakShiftVar SL J Sel r` and `(highPairMeas SL J (symmDiff Sel (peakLevelShift SL r ⁻¹' Sel))).toReal`
are bounded by `(4 / J + 1 / min J D + K_thr / D) * (r * (5 + 24 * C₂))`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Entry-valley witness lemma: if `z` is an interior date of `p' = fromPeakEnd (x, H + r)`
(`r ≥ 0`, `J ≤ H < H + r < peakPersist x`) with `b_z > D` that is NOT an interior date of
`p = fromPeakEnd (x, H)` (under the same peak-relative coordinate), then the least-ranked date
`w` between the peak of `p'` and `z` is an interior date of `p'` with `0 < Δ_w(p') ≤ r` and
`ENNReal.ofReal (min J D) ≤ valleyRiseAt SL p'.1 w`. -/
private lemma exists_entry_valley_witness {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {x : LiftState Torus} (hr : Function.Injective x.2.2)
    {J D H r : ℝ} (hJ : 0 < J) (_hD : 0 < D) (hr_nn : 0 ≤ r)
    (hJH : J ≤ H) (hHr : ENNReal.ofReal (H + r) < peakPersist (SL.H x) x.2.2)
    (hnoH : ∀ t : ℤ, SL.H x t ≠ -H) (hnoHr : ∀ t : ℤ, SL.H x t ≠ -(H + r))
    {z : ℕ} (hz1 : 1 ≤ z) (hz_lt : z < pairLag (SL.H (fromPeakEnd SL (x, H + r)).1) (fromPeakEnd SL (x, H + r)).2)
    (hbz : ENNReal.ofReal D < valleyRiseAt SL (fromPeakEnd SL (x, H + r)).1 (z : ℤ))
    (hnot_in_p : ¬ ∃ t : ℕ, 1 ≤ t ∧ t < pairLag (SL.H (fromPeakEnd SL (x, H)).1) (fromPeakEnd SL (x, H)).2 ∧
      (t : ℤ) - (pairPeakIdx (SL.H (fromPeakEnd SL (x, H)).1) (fromPeakEnd SL (x, H)).1.2.2 (fromPeakEnd SL (x, H)).2 : ℤ) =
      (z : ℤ) - (pairPeakIdx (SL.H (fromPeakEnd SL (x, H + r)).1) (fromPeakEnd SL (x, H + r)).1.2.2 (fromPeakEnd SL (x, H + r)).2 : ℤ)) :
    let p' := fromPeakEnd SL (x, H + r)
    ∃ w : ℕ, 1 ≤ w ∧ w < pairLag (SL.H p'.1) p'.2 ∧
      ENNReal.ofReal (min J D) ≤ valleyRiseAt SL p'.1 (w : ℤ) ∧
      0 < SL.H p'.1 (w : ℤ) - p'.2 ∧ SL.H p'.1 (w : ℤ) - p'.2 ≤ r := by
  classical
  intro p'
  have hH_pos : 0 < H := lt_of_lt_of_le hJ hJH
  have hHr_pos : 0 < H + r := by linarith
  have hH_lt_per : ENNReal.ofReal H < peakPersist (SL.H x) x.2.2 :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hHr
  have hsp' := fromPeakEnd_spec SL (q := (x, H + r)) hr hnoHr hHr_pos hHr
  have hsp := fromPeakEnd_spec SL (q := (x, H)) hr hnoH hH_pos hH_lt_per
  dsimp only at hsp' hsp
  have hlag'_eq : pairLag (SL.H p'.1) p'.2 = firstDropSide (SL.H x) (-1) (H + r) + firstDropSide (SL.H x) 1 (H + r) :=
    (pairLag_eq_iff (by have := hsp'.1; have := hsp'.2.1; omega)).mpr hsp'.2.2.1
  have hlag'_ge2 : 2 ≤ pairLag (SL.H p'.1) p'.2 := by have := hsp'.1; have := hsp'.2.1; omega
  set p := fromPeakEnd SL (x, H)
  have hlag_eq : pairLag (SL.H p.1) p.2 = firstDropSide (SL.H x) (-1) H + firstDropSide (SL.H x) 1 H :=
    (pairLag_eq_iff (by have := hsp.1; have := hsp.2.1; omega)).mpr hsp.2.2.1
  have hlag_ge2 : 2 ≤ pairLag (SL.H p.1) p.2 := by have := hsp.1; have := hsp.2.1; omega
  set pk' : ℕ := pairPeakIdx (SL.H p'.1) p'.1.2.2 p'.2
  set pk : ℕ := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
  have hpk'_eq : pk' = firstDropSide (SL.H x) (-1) (H + r) := hsp'.2.2.2.1
  have hpk_eq : pk = firstDropSide (SL.H x) (-1) H := hsp.2.2.2.1
  have hpk'_pos : 1 ≤ pk' := hpk'_eq ▸ hsp'.1
  have hpk'_lt : pk' < pairLag (SL.H p'.1) p'.2 := by have := hsp'.2.1; omega
  have hpk_pos : 1 ≤ pk := hpk_eq ▸ hsp.1
  have hpk_lt : pk < pairLag (SL.H p.1) p.2 := by have := hsp.2.1; omega
  have hpeq' : toPeakEnd SL p' = (x, H + r) := hsp'.2.2.2.2.2
  have hpeq : toPeakEnd SL p = (x, H) := hsp.2.2.2.2.2
  have hx_eq' : liftShiftZ (pk' : ℤ) p'.1 = x := by
    have := congrArg Prod.fst hpeq'; simpa [toPeakEnd, pk'] using this
  have hx_eq : liftShiftZ (pk : ℤ) p.1 = x := by
    have := congrArg Prod.fst hpeq; simpa [toPeakEnd, pk] using this
  have hΔpk' : SL.H p'.1 (pk' : ℤ) - p'.2 = H + r := by
    have := congrArg Prod.snd hpeq'; simpa [toPeakEnd, pk'] using this
  have hΔpk : SL.H p.1 (pk : ℤ) - p.2 = H := by
    have := congrArg Prod.snd hpeq; simpa [toPeakEnd, pk] using this
  have hfp' := isFinitePair_pairLag hlag'_ge2
  have hfp := isFinitePair_pairLag hlag_ge2
  -- Find `s ∈ [min pk' z, max pk' z]` with `SL.H p'.1 s - p'.2 ≤ r`.
  have hex_drop : ∃ s : ℕ, min pk' z ≤ s ∧ s ≤ max pk' z ∧ SL.H p'.1 (s : ℤ) - p'.2 ≤ r := by
    by_contra hgt; push Not at hgt
    have hshift_H : ∀ s : ℤ, SL.H p'.1 (s + (pk' : ℤ)) - p'.2 - r = SL.H p.1 (s + (pk : ℤ)) - p.2 := fun s => by
      have h2 : SL.H (liftShiftZ (pk' : ℤ) p'.1) s = SL.H (liftShiftZ (pk : ℤ) p.1) s := by rw [hx_eq', hx_eq]
      rw [H_shiftZ, H_shiftZ] at h2; linarith
    let t_z : ℤ := (z : ℤ) - (pk' : ℤ) + (pk : ℤ)
    have htz_ge1 : 1 ≤ t_z := by
      by_contra hle; push Not at hle
      let s₀ : ℕ := pk' - pk
      have hs0_gt := hgt s₀ (by omega) (by omega)
      have hsh := hshift_H (-(pk : ℤ))
      rw [show -(pk : ℤ) + (pk' : ℤ) = (s₀ : ℤ) by omega, neg_add_cancel, SL.H_zero] at hsh
      linarith [hfp.2.1]
    have htz_lt : t_z < (pairLag (SL.H p.1) p.2 : ℤ) := by
      by_contra hge; push Not at hge
      let j_p : ℕ := pairLag (SL.H p.1) p.2
      let s₁ : ℕ := pk' + (j_p - pk)
      have hs1_gt := hgt s₁ (by omega) (by omega)
      have hsh := hshift_H ((j_p : ℤ) - (pk : ℤ))
      rw [show (j_p : ℤ) - (pk : ℤ) + (pk' : ℤ) = (s₁ : ℤ) by omega, sub_add_cancel] at hsh
      linarith [hfp.2.2.1]
    exact hnot_in_p ⟨t_z.toNat, by omega, by omega, by omega⟩
  -- Pick the lex-minimum `w` in `I := Finset.Icc (min pk' z) (max pk' z)`.
  let I : Finset ℕ := Finset.Icc (min pk' z) (max pk' z)
  have hIne : I.Nonempty := ⟨pk', Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩⟩
  have hhr' : Function.Injective p'.1.2.2 := fun t₁ t₂ h => by
    have h1 : x.2.2 (t₁ - (pk' : ℤ)) = x.2.2 (t₂ - (pk' : ℤ)) := by
      rw [← hx_eq']; simpa [liftShiftZ] using h
    have := hr h1; omega
  have hex_min : ∃ w ∈ I, ∀ s ∈ I, s ≠ w → lexLt (SL.H p'.1) p'.1.2.2 (w : ℤ) (s : ℤ) := by
    have hfin : ∀ (S : Finset ℕ), S.Nonempty →
        ∃ w ∈ S, ∀ s ∈ S, s ≠ w → lexLt (SL.H p'.1) p'.1.2.2 (w : ℤ) (s : ℤ) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | @insert a S ha ih =>
        intro _
        by_cases hSne : S.Nonempty
        · obtain ⟨w₀, hw0S, hw0min⟩ := ih hSne
          have hne_aw : (a : ℤ) ≠ (w₀ : ℤ) := by intro h; exact ha ((show a = w₀ by omega) ▸ hw0S)
          rcases lexLt_trichotomous hhr' hne_aw with hlt | hlt
          · refine ⟨a, Finset.mem_insert_self _ _, fun s hs hne => ?_⟩
            rcases Finset.mem_insert.mp hs with rfl | hsS
            · exact absurd rfl hne
            · by_cases hsw : s = w₀
              · exact hsw ▸ hlt
              · exact lexLt_trans hlt (hw0min s hsS hsw)
          · refine ⟨w₀, Finset.mem_insert_of_mem hw0S, fun s hs hne => ?_⟩
            rcases Finset.mem_insert.mp hs with rfl | hsS
            · exact hlt
            · exact hw0min s hsS hne
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
          exact ⟨a, Finset.mem_singleton_self a, fun s hs hne => absurd (Finset.mem_singleton.mp hs) hne⟩
    exact hfin I hIne
  obtain ⟨w, hwI, hw_min⟩ := hex_min
  have hwI' := Finset.mem_Icc.mp hwI
  have hw1 : 1 ≤ w := le_trans (le_min hpk'_pos hz1) hwI'.1
  have hw_lt : w < pairLag (SL.H p'.1) p'.2 := lt_of_le_of_lt hwI'.2 (max_lt hpk'_lt hz_lt)
  have hΔw_pos : 0 < SL.H p'.1 (w : ℤ) - p'.2 := sub_pos.mpr (hfp'.2.2.2 w hw1 hw_lt)
  have hΔw_le : SL.H p'.1 (w : ℤ) - p'.2 ≤ r := by
    obtain ⟨s, hs1, hs2, hsle⟩ := hex_drop
    by_cases hsw : s = w
    · rwa [hsw] at hsle
    · have hlt := hw_min s (Finset.mem_Icc.mpr ⟨hs1, hs2⟩) hsw
      have hHw_le : SL.H p'.1 (w : ℤ) ≤ SL.H p'.1 (s : ℤ) := by rcases hlt with h | ⟨h, _⟩ <;> linarith
      linarith
  refine ⟨w, hw1, hw_lt, ?_, hΔw_pos, hΔw_le⟩
  by_cases hwz : w = z
  · rw [hwz]; exact (ENNReal.ofReal_le_ofReal (min_le_right J D)).trans hbz.le
  · have hwpk' : w ≠ pk' := fun heq => by rw [heq] at hΔw_le; linarith
    have hside_pk : ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
        (∃ s_pk : ℕ, 1 ≤ s_pk ∧ (w : ℤ) + dir * (s_pk : ℤ) = (pk' : ℤ)) →
        ENNReal.ofReal J ≤ sideRise (SL.H (liftShiftZ (w : ℤ) p'.1)) (liftShiftZ (w : ℤ) p'.1).2.2 dir := by
      intro dir hdir ⟨s_pk, hspk1, hspk_eq⟩
      unfold sideRise
      set d_w := firstLowerDist (SL.H (liftShiftZ (w : ℤ) p'.1)) (liftShiftZ (w : ℤ) p'.1).2.2 dir
      by_cases hd0 : d_w = 0
      · simp only [hd0, ↓reduceIte]; exact le_top
      · simp only [hd0, ↓reduceIte]
        have hd_gt : s_pk < d_w := by
          by_contra hle; push Not at hle
          have hfirst := firstLowerDist_spec (rfl : firstLowerDist _ _ _ = d_w) (by omega)
          have hsh := (lexLt_shiftZ SL (w : ℤ) (dir * (d_w : ℤ)) 0 p'.1).mp hfirst.1
          rw [zero_add] at hsh
          let t_d : ℕ := (dir * (d_w : ℤ) + (w : ℤ)).toNat
          have htd_cast : (t_d : ℤ) = dir * (d_w : ℤ) + (w : ℤ) := by rcases hdir with rfl | rfl <;> omega
          have htd_I : t_d ∈ I := Finset.mem_Icc.mpr (by rcases hdir with rfl | rfl <;> omega)
          have htd_ne : t_d ≠ w := by rcases hdir with rfl | rfl <;> omega
          have hmin := hw_min t_d htd_I htd_ne
          rw [htd_cast] at hmin
          exact lexLt_irrefl _ _ (w : ℤ) (lexLt_trans hmin hsh)
        refine le_iSup₂_of_le s_pk (Finset.mem_Ioo.mpr ⟨by omega, hd_gt⟩) ?_
        rw [H_shiftZ, add_comm, hspk_eq]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hside_z : ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
        (∃ s_z : ℕ, 1 ≤ s_z ∧ (w : ℤ) + dir * (s_z : ℤ) = (z : ℤ)) →
        ENNReal.ofReal D ≤ sideRise (SL.H (liftShiftZ (w : ℤ) p'.1)) (liftShiftZ (w : ℤ) p'.1).2.2 dir := by
      intro dir hdir ⟨s_z, hsz1, hsz_eq⟩
      have hsr_z : ENNReal.ofReal D < sideRise (SL.H (liftShiftZ (z : ℤ) p'.1)) (liftShiftZ (z : ℤ) p'.1).2.2 dir := by
        have hle : valleyRiseAt SL p'.1 (z : ℤ) ≤
            sideRise (SL.H (liftShiftZ (z : ℤ) p'.1)) (liftShiftZ (z : ℤ) p'.1).2.2 dir := by
          rcases hdir with rfl | rfl
          · exact min_le_left _ _
          · exact min_le_right _ _
        exact lt_of_lt_of_le hbz hle
      have hw_lt_z : lexLt (SL.H p'.1) p'.1.2.2 (w : ℤ) (z : ℤ) :=
        hw_min z (Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩) (Ne.symm hwz)
      have hHw_le_Hz : SL.H p'.1 (w : ℤ) ≤ SL.H p'.1 (z : ℤ) := by rcases hw_lt_z with h | ⟨h, _⟩ <;> linarith
      unfold sideRise at hsr_z ⊢
      set d_w := firstLowerDist (SL.H (liftShiftZ (w : ℤ) p'.1)) (liftShiftZ (w : ℤ) p'.1).2.2 dir
      set d_z := firstLowerDist (SL.H (liftShiftZ (z : ℤ) p'.1)) (liftShiftZ (z : ℤ) p'.1).2.2 dir
      by_cases hdw0 : d_w = 0
      · simp only [hdw0, ↓reduceIte]; exact le_top
      · simp only [hdw0, ↓reduceIte]
        have hfirst_w := firstLowerDist_spec (rfl : firstLowerDist _ _ _ = d_w) (by omega)
        have hsh_w := (lexLt_shiftZ SL (w : ℤ) (dir * (d_w : ℤ)) 0 p'.1).mp hfirst_w.1
        rw [zero_add] at hsh_w
        have hdw_gt_sz : s_z < d_w := by
          by_contra hle; push Not at hle
          let t_d : ℕ := (dir * (d_w : ℤ) + (w : ℤ)).toNat
          have htd_cast : (t_d : ℤ) = dir * (d_w : ℤ) + (w : ℤ) := by rcases hdir with rfl | rfl <;> omega
          have htd_I : t_d ∈ I := Finset.mem_Icc.mpr (by rcases hdir with rfl | rfl <;> omega)
          have htd_ne : t_d ≠ w := by rcases hdir with rfl | rfl <;> omega
          have hmin := hw_min t_d htd_I htd_ne
          rw [htd_cast] at hmin
          exact lexLt_irrefl _ _ (w : ℤ) (lexLt_trans hmin hsh_w)
        have hlt_z : lexLt (SL.H (liftShiftZ (z : ℤ) p'.1)) (liftShiftZ (z : ℤ) p'.1).2.2
            (dir * ((d_w - s_z : ℕ) : ℤ)) 0 := by
          rw [lexLt_shiftZ, zero_add]
          have hpos_eq : dir * ((d_w - s_z : ℕ) : ℤ) + (z : ℤ) = dir * (d_w : ℤ) + (w : ℤ) := by
            rcases hdir with rfl | rfl <;> omega
          rw [hpos_eq]; exact lexLt_trans hsh_w hw_lt_z
        have hdz_pos : d_z ≠ 0 := by
          intro h0
          have : ∃ n : ℕ, lexLt (SL.H (liftShiftZ (z : ℤ) p'.1)) (liftShiftZ (z : ℤ) p'.1).2.2
              (dir * ((n + 1 : ℕ) : ℤ)) 0 := ⟨d_w - s_z - 1, by
            rw [show (d_w - s_z - 1 + 1 : ℕ) = d_w - s_z by omega]; exact hlt_z⟩
          unfold d_z firstLowerDist at h0
          rw [dite_eq_left_of_eq_true (eq_true this)] at h0; omega
        have hdz_le : d_z ≤ d_w - s_z := by
          by_contra hgt; push Not at hgt
          have hfirst_z := firstLowerDist_spec (rfl : firstLowerDist _ _ _ = d_z) (by omega)
          exact hfirst_z.2 (d_w - s_z) (by omega) hgt hlt_z
        simp only [hdz_pos, ↓reduceIte] at hsr_z
        refine hsr_z.le.trans (iSup₂_le fun s hs => ?_)
        rw [Finset.mem_Ioo] at hs
        refine le_iSup₂_of_le (s_z + s) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) ?_
        rw [H_shiftZ, H_shiftZ]
        have hpos_eq : dir * ((s_z + s : ℕ) : ℤ) + (w : ℤ) = dir * (s : ℤ) + (z : ℤ) := by
          rcases hdir with rfl | rfl <;> omega
        rw [hpos_eq]; exact ENNReal.ofReal_le_ofReal (by linarith)
    unfold valleyRiseAt valleySmallerRise
    rcases lt_or_gt_of_ne hwpk' with hw_lt_pk | hpk_lt_w
    · have hz_lt_w : z < w := by omega
      exact le_min
        ((ENNReal.ofReal_le_ofReal (min_le_right J D)).trans (hside_z (-1) (Or.inl rfl) ⟨w - z, by omega, by omega⟩))
        ((ENNReal.ofReal_le_ofReal (min_le_left J D)).trans (hside_pk 1 (Or.inr rfl) ⟨pk' - w, by omega, by omega⟩))
    · have hw_lt_z : w < z := by omega
      exact le_min
        ((ENNReal.ofReal_le_ofReal (min_le_left J D)).trans (hside_pk (-1) (Or.inl rfl) ⟨w - pk', by omega, by omega⟩))
        ((ENNReal.ofReal_le_ofReal (min_le_right J D)).trans (hside_z 1 (Or.inr rfl) ⟨z - w, by omega, by omega⟩))

/-- Unified peak-shift variation and `peakLevelShift` symmetric-difference bound (`R05` L55–61). -/
theorem peakShiftVar_le_of_valley_crossings {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (hC₂ : 0 < C₂)
    {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D)
    {Sel : Set (LiftState Torus × ℝ)} (hSel : MeasurableSet Sel)
    {K_thr : ℕ} (c_thr : Fin K_thr → ℝ)
    (hchange : ∀ (x : LiftState Torus) (H r : ℝ),
      Function.Injective x.2.2 → (∀ t : ℤ, SL.H x t ≠ -H) → (∀ t : ℤ, SL.H x t ≠ -(H + r)) →
      0 ≤ r → J ≤ H → ENNReal.ofReal (H + r) < peakPersist (SL.H x) x.2.2 →
      let p := fromPeakEnd SL (x, H)
      let p' := fromPeakEnd SL (x, H + r)
      ((p ∈ Sel) ↔ ¬ (p' ∈ Sel)) →
      (∃ z : ℕ, 1 ≤ z ∧ z < pairLag (SL.H p'.1) p'.2 ∧
        ENNReal.ofReal D < valleyRiseAt SL p'.1 (z : ℤ) ∧
        ¬ ∃ t : ℕ, 1 ≤ t ∧ t < pairLag (SL.H p.1) p.2 ∧
          (t : ℤ) - (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ) =
          (z : ℤ) - (pairPeakIdx (SL.H p'.1) p'.1.2.2 p'.2 : ℤ)) ∨
      (∃ (i : Fin K_thr) (z : ℕ), 1 ≤ z ∧ z < pairLag (SL.H p.1) p.2 ∧
        ENNReal.ofReal D < valleyRiseAt SL p.1 (z : ℤ) ∧
        c_thr i * (valleyRiseAt SL p.1 (z : ℤ)).toReal - r < SL.H p.1 (z : ℤ) - p.2 ∧
        SL.H p.1 (z : ℤ) - p.2 ≤ c_thr i * (valleyRiseAt SL p.1 (z : ℤ)).toReal))
    {r : ℝ} (hr : 0 ≤ r) :
    let μP := SL.ν.prod (volume : Measure ℝ)
    let sh : LiftState Torus × ℝ → LiftState Torus × ℝ := fun q => (q.1, q.2 + r)
    let bound : ℝ := (4 / J + 1 / min J D + (K_thr : ℝ) / D) * (r * (5 + 24 * C₂))
    (μP (symmDiff (sh ⁻¹' selPeakSet SL J Sel) (selPeakSet SL J Sel))).toReal ≤ bound ∧
    (highPairMeas SL J (symmDiff Sel (peakLevelShift SL r ⁻¹' Sel))).toReal ≤ bound := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  let sh : LiftState Torus × ℝ → LiftState Torus × ℝ := fun q => (q.1, q.2 + r)
  have hsh_mp : MeasurePreserving sh μP μP :=
    (MeasurePreserving.id SL.ν).prod ⟨measurable_add_const r, map_add_right_eq_self volume r⟩
  let S_J : Set (LiftState Torus × ℝ) := { q | J ≤ q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 }
  have hSJ_m : MeasurableSet S_J := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      ((measurable_peakPersist SL).comp measurable_fst))
  obtain ⟨_, hnull_inj, hm_tie, hnull_tie⟩ := prod_null_tie_and_inj SL
  let BadNull : Set (LiftState Torus × ℝ) :=
    { q | ¬ Function.Injective q.1.2.2 } ∪ { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } ∪
      sh ⁻¹' { q | ∃ t : ℤ, SL.H q.1 t = -q.2 }
  have hBadNull_0 : μP BadNull = 0 := by
    have htie_sh : μP (sh ⁻¹' { q | ∃ t : ℤ, SL.H q.1 t = -q.2 }) = 0 := by
      rw [hsh_mp.measure_preimage hm_tie.nullMeasurableSet]; exact hnull_tie
    exact measure_union_null (measure_union_null hnull_inj hnull_tie) htie_sh
  -- 1. Boundary mass `μP (symmDiff (sh ⁻¹' S_J) S_J) ≤ ofReal (4 * r * (5 + 24 C₂) / J)`
  have hBdry_le : μP (symmDiff (sh ⁻¹' S_J) S_J) ≤ ENNReal.ofReal (4 * r * (5 + 24 * C₂) / J) := by
    obtain ⟨_, _, hlint_eq⟩ := map_toPeakEnd_pairMeas_and_highPairMeas SL
    have hmarkov : SL.ν { x | ENNReal.ofReal J ≤ peakPersist (SL.H x) x.2.2 } ≤
        ENNReal.ofReal ((5 + 24 * C₂) / J) := by
      have hmul := mul_meas_ge_le_lintegral₀ (μ := SL.ν) (measurable_peakPersist SL).aemeasurable (ENNReal.ofReal J)
      rw [hlint_eq] at hmul
      have hle := hmul.trans (pairMeas_univ_le_five_add SL)
      rw [ENNReal.ofReal_div_of_pos (by linarith)]
      exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by linarith)).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
    have hm_sd : MeasurableSet (symmDiff (sh ⁻¹' S_J) S_J) :=
      (hSJ_m.preimage hsh_mp.measurable).symmDiff hSJ_m
    rw [Measure.prod_apply hm_sd]
    have hslice : ∀ x : LiftState Torus,
        (volume : Measure ℝ) (Prod.mk x ⁻¹' symmDiff (sh ⁻¹' S_J) S_J) ≤
          Set.indicator { x | ENNReal.ofReal J ≤ peakPersist (SL.H x) x.2.2 } (fun _ => ENNReal.ofReal (4 * r)) x := by
      intro x
      by_cases hx : ENNReal.ofReal J ≤ peakPersist (SL.H x) x.2.2
      · rw [Set.indicator_of_mem (show x ∈ { x | ENNReal.ofReal J ≤ peakPersist (SL.H x) x.2.2 } from hx)]
        cases hp : peakPersist (SL.H x) x.2.2 with
        | top =>
          have hsub : Prod.mk x ⁻¹' symmDiff (sh ⁻¹' S_J) S_J ⊆ Ico (J - r) J := fun v hv => by
            rw [mem_preimage, mem_symmDiff] at hv
            simp only [mem_preimage, S_J, sh, hp, ENNReal.ofReal_lt_top, and_true, mem_ofPred_eq] at hv
            rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨by linarith, by linarith⟩
            · exfalso; exact h2 (by linarith)
          exact (measure_mono hsub).trans (by rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by linarith))
        | coe a =>
          have ha_pos : 0 < (a : ℝ) := by
            by_contra hle; push Not at hle
            have ha0 : (a : ℝ) = 0 := le_antisymm hle a.coe_nonneg
            rw [hp, ← ENNReal.ofReal_coe_nnreal, ha0, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
              ENNReal.ofReal_eq_zero] at hx; linarith
          have hlt_iff : ∀ t : ℝ, ENNReal.ofReal t < (a : ℝ≥0∞) ↔ t < (a : ℝ) := fun t => by
            rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_lt_ofReal_iff ha_pos
          have hsub : Prod.mk x ⁻¹' symmDiff (sh ⁻¹' S_J) S_J ⊆ Ico (J - r) J ∪ Ico ((a : ℝ) - r) (a : ℝ) := by
            intro v hv
            rw [mem_preimage, mem_symmDiff] at hv
            simp only [mem_preimage, S_J, sh, hp, mem_ofPred_eq, not_and, not_lt] at hv
            rcases hv with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
            · left; refine ⟨by linarith, ?_⟩
              by_contra hge; push Not at hge
              exact absurd ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2) (not_lt.mpr (h3 hge))
            · right
              have h2' := (hlt_iff v).mp h2
              have h3'' : (a : ℝ) ≤ v + r := by
                by_contra hlt; push Not at hlt
                exact not_le.mpr ((hlt_iff (v + r)).mpr hlt) (h3 (by linarith))
              exact ⟨by linarith, h2'⟩
          refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
          rw [Real.volume_Ico, Real.volume_Ico, sub_sub_cancel, sub_sub_cancel, ← ENNReal.ofReal_add hr hr]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [Set.indicator_of_notMem (show x ∉ { x | ENNReal.ofReal J ≤ peakPersist (SL.H x) x.2.2 } from hx)]
        have hempty : Prod.mk x ⁻¹' symmDiff (sh ⁻¹' S_J) S_J = ∅ := by
          ext v; rw [mem_preimage, mem_symmDiff]
          simp only [mem_preimage, S_J, sh, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro (⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩)
          · exact hx ((ENNReal.ofReal_le_ofReal h1).trans h2.le)
          · exact hx ((ENNReal.ofReal_le_ofReal h1).trans h2.le)
        rw [hempty, measure_empty]
    refine (lintegral_mono hslice).trans ?_
    rw [lintegral_indicator (measurableSet_le measurable_const (measurable_peakPersist SL)),
      lintegral_const, Measure.restrict_apply_univ]
    refine (mul_le_mul_of_nonneg_left hmarkov bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- 2. Interior change set
  let IntCh : Set (LiftState Torus × ℝ) :=
    { q | q ∈ S_J ∧ sh q ∈ S_J ∧ ((fromPeakEnd SL q ∈ Sel) ↔ ¬ (fromPeakEnd SL (sh q) ∈ Sel)) }
  have hIntCh_le : μP IntCh ≤
      ENNReal.ofReal ((1 / min J D + (K_thr : ℝ) / D) * (r * (5 + 24 * C₂))) := by
    let E_entry : Set (LiftState Torus × ℝ) :=
      { p' | ∃ w : ℕ, 1 ≤ w ∧ w < pairLag (SL.H p'.1) p'.2 ∧
        ENNReal.ofReal (min J D) ≤ valleyRiseAt SL p'.1 (w : ℤ) ∧
        0 < SL.H p'.1 (w : ℤ) - p'.2 ∧ SL.H p'.1 (w : ℤ) - p'.2 ≤ r }
    let E_thr (i : Fin K_thr) : Set (LiftState Torus × ℝ) :=
      { p | ∃ z : ℕ, 1 ≤ z ∧ z < pairLag (SL.H p.1) p.2 ∧
        ENNReal.ofReal D < valleyRiseAt SL p.1 (z : ℤ) ∧
        c_thr i * (valleyRiseAt SL p.1 (z : ℤ)).toReal - r < SL.H p.1 (z : ℤ) - p.2 ∧
        SL.H p.1 (z : ℤ) - p.2 ≤ c_thr i * (valleyRiseAt SL p.1 (z : ℤ)).toReal }
    have hcov : IntCh \ BadNull ⊆
        (sh ⁻¹' (S_J ∩ fromPeakEnd SL ⁻¹' E_entry)) ∪
        ⋃ i : Fin K_thr, (S_J ∩ fromPeakEnd SL ⁻¹' E_thr i) := by
      rintro q ⟨⟨hqS, hq'S, hdiff⟩, hnotBad⟩
      simp only [BadNull, mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not, not_exists, sh] at hnotBad
      rcases hnotBad with ⟨⟨hr_inj, hnoH⟩, hnoHr⟩
      rcases hchange q.1 q.2 r hr_inj hnoH hnoHr hr hqS.1 hq'S.2 hdiff with
        ⟨z, hz1, hzlt, hbz, hno⟩ | ⟨i, z, hz1, hzlt, hbz, hlo, hhi⟩
      · left; refine ⟨hq'S, ?_⟩
        exact exists_entry_valley_witness SL hr_inj (by linarith) (by linarith) hr hqS.1 hq'S.2 hnoH hnoHr hz1 hzlt hbz hno
      · right; exact mem_iUnion.mpr ⟨i, hqS, z, hz1, hzlt, hbz, hlo, hhi⟩
    have hE_entry_le : μP (sh ⁻¹' (S_J ∩ fromPeakEnd SL ⁻¹' E_entry)) ≤
        ENNReal.ofReal (r * ((5 + 24 * C₂) / min J D)) := by
      have hEm : MeasurableSet E_entry := by
        have : E_entry = ⋃ w : ℕ, { p' | 1 ≤ w ∧ w < pairLag (SL.H p'.1) p'.2 ∧
            ENNReal.ofReal (min J D) ≤ valleyRiseAt SL p'.1 (w : ℤ) ∧
            0 < SL.H p'.1 (w : ℤ) - p'.2 ∧ SL.H p'.1 (w : ℤ) - p'.2 ≤ r } := by ext p'; simp [E_entry]
        rw [this]
        simp only [Set.ofPred_and]
        refine MeasurableSet.iUnion fun w =>
          (measurableSet_le measurable_const measurable_const).inter
            ((measurableSet_lt measurable_const (measurable_pairLag SL)).inter
              ((measurableSet_le measurable_const ((measurable_valleyRiseAt SL (w : ℤ)).comp measurable_fst)).inter
                ((measurableSet_lt measurable_const (((SL.measurable_H (w : ℤ)).comp measurable_fst).sub measurable_snd)).inter
                  (measurableSet_le (((SL.measurable_H (w : ℤ)).comp measurable_fst).sub measurable_snd) measurable_const))))
      rw [hsh_mp.measure_preimage (hSJ_m.inter (hEm.preimage (measurable_fromPeakEnd SL))).nullMeasurableSet]
      have hmap_eq : μP (S_J ∩ fromPeakEnd SL ⁻¹' E_entry) = highPairMeas SL J E_entry := by
        have h1 := map_toPeakEnd_highPairMeas_restrict SL (by linarith : 0 < J) hEm
        have h2 := congrArg (fun ν => ν univ) h1
        rw [Measure.map_apply (measurable_toPeakEnd SL) MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h2
        rw [h2]; congr 1; ext q; simp [selPeakSet, S_J, and_assoc]
      rw [hmap_eq]
      have hhigh_le_pair : highPairMeas SL J E_entry ≤ pairMeas SL E_entry := by
        rw [highPairMeas, pairMeas, Measure.restrict_apply hEm, Measure.restrict_apply hEm]
        exact measure_mono fun p ⟨h1, h2⟩ => ⟨h1, h2.1⟩
      refine hhigh_le_pair.trans ?_
      have hthin := pairMeas_exists_thin_valley_le SL (P_val := fun x => ENNReal.ofReal (min J D) ≤ valleySmallerRise (SL.H x) x.2.2)
        (measurableSet_le measurable_const (measurable_valleySmallerRise SL)) (g := fun _ => r) measurable_const hr
      have hsub_thin : E_entry ⊆ { p | ∃ z : ℕ, 1 ≤ z ∧ z < pairLag (SL.H p.1) p.2 ∧
          ENNReal.ofReal (min J D) ≤ valleyRiseAt SL p.1 (z : ℤ) ∧
          r - r < SL.H p.1 (z : ℤ) - p.2 ∧ SL.H p.1 (z : ℤ) - p.2 ≤ r } := fun p ⟨w, hw1, hwlt, hbw, hpos, hle⟩ =>
        ⟨w, hw1, hwlt, hbw, by linarith, hle⟩
      refine (measure_mono hsub_thin).trans (hthin.trans ?_)
      refine (mul_le_mul_of_nonneg_left (nu_valleyRise_gt_le SL hC₂ (lt_min (by linarith) (by linarith))) bot_le).trans ?_
      rw [← ENNReal.ofReal_mul hr]
    have hE_thr_le : ∀ i : Fin K_thr, μP (S_J ∩ fromPeakEnd SL ⁻¹' E_thr i) ≤
        ENNReal.ofReal (r * ((5 + 24 * C₂) / D)) := fun i => by
      have hEm : MeasurableSet (E_thr i) := by
        have : E_thr i = ⋃ z : ℕ, { p | 1 ≤ z ∧ z < pairLag (SL.H p.1) p.2 ∧
            ENNReal.ofReal D < valleyRiseAt SL p.1 (z : ℤ) ∧
            c_thr i * (valleyRiseAt SL p.1 (z : ℤ)).toReal - r < SL.H p.1 (z : ℤ) - p.2 ∧
            SL.H p.1 (z : ℤ) - p.2 ≤ c_thr i * (valleyRiseAt SL p.1 (z : ℤ)).toReal } := by ext p; simp [E_thr]
        rw [this]
        simp only [Set.ofPred_and]
        refine MeasurableSet.iUnion fun z =>
          (measurableSet_le measurable_const measurable_const).inter
            ((measurableSet_lt measurable_const (measurable_pairLag SL)).inter
              ((measurableSet_lt measurable_const ((measurable_valleyRiseAt SL (z : ℤ)).comp measurable_fst)).inter
                ((measurableSet_lt (((measurable_const.mul (ENNReal.measurable_toReal.comp
                  ((measurable_valleyRiseAt SL (z : ℤ)).comp measurable_fst))).sub measurable_const))
                  (((SL.measurable_H (z : ℤ)).comp measurable_fst).sub measurable_snd)).inter
                (measurableSet_le (((SL.measurable_H (z : ℤ)).comp measurable_fst).sub measurable_snd)
                  (measurable_const.mul (ENNReal.measurable_toReal.comp
                    ((measurable_valleyRiseAt SL (z : ℤ)).comp measurable_fst)))))))
      have hmap_eq : μP (S_J ∩ fromPeakEnd SL ⁻¹' E_thr i) = highPairMeas SL J (E_thr i) := by
        have h1 := map_toPeakEnd_highPairMeas_restrict SL (by linarith : 0 < J) hEm
        have h2 := congrArg (fun ν => ν univ) h1
        rw [Measure.map_apply (measurable_toPeakEnd SL) MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h2
        rw [h2]; congr 1; ext q; simp [selPeakSet, S_J, and_assoc]
      rw [hmap_eq]
      have hhigh_le_pair : highPairMeas SL J (E_thr i) ≤ pairMeas SL (E_thr i) := by
        rw [highPairMeas, pairMeas, Measure.restrict_apply hEm, Measure.restrict_apply hEm]
        exact measure_mono fun p ⟨h1, h2⟩ => ⟨h1, h2.1⟩
      refine hhigh_le_pair.trans ?_
      have hthin := pairMeas_exists_thin_valley_le SL (P_val := fun x => ENNReal.ofReal D ≤ valleySmallerRise (SL.H x) x.2.2)
        (measurableSet_le measurable_const (measurable_valleySmallerRise SL))
        (g := fun x => c_thr i * (valleySmallerRise (SL.H x) x.2.2).toReal)
        (measurable_const.mul (ENNReal.measurable_toReal.comp (measurable_valleySmallerRise SL))) hr
      have hsub_thin : E_thr i ⊆ { p | ∃ z : ℕ, 1 ≤ z ∧ z < pairLag (SL.H p.1) p.2 ∧
          ENNReal.ofReal D ≤ valleyRiseAt SL p.1 (z : ℤ) ∧
          c_thr i * (valleyRiseAt SL p.1 (z : ℤ)).toReal - r < SL.H p.1 (z : ℤ) - p.2 ∧
          SL.H p.1 (z : ℤ) - p.2 ≤ c_thr i * (valleyRiseAt SL p.1 (z : ℤ)).toReal } :=
        fun p ⟨z, hz1, hzlt, hbz, hlo, hhi⟩ => ⟨z, hz1, hzlt, hbz.le, hlo, hhi⟩
      refine (measure_mono hsub_thin).trans (hthin.trans ?_)
      refine (mul_le_mul_of_nonneg_left (nu_valleyRise_gt_le SL hC₂ (by linarith)) bot_le).trans ?_
      rw [← ENNReal.ofReal_mul hr]
    have hInt_null : μP IntCh ≤ μP (IntCh \ BadNull) := by
      calc μP IntCh ≤ μP (IntCh \ BadNull) + μP BadNull :=
            (measure_mono fun q hq => by by_cases hb : q ∈ BadNull; exact Or.inr hb; exact Or.inl ⟨hq, hb⟩).trans
              (measure_union_le _ _)
        _ = μP (IntCh \ BadNull) := by rw [hBadNull_0, add_zero]
    refine hInt_null.trans ((measure_mono hcov).trans ((measure_union_le _ _).trans ?_))
    have hsum_thr : μP (⋃ i : Fin K_thr, (S_J ∩ fromPeakEnd SL ⁻¹' E_thr i)) ≤
        ENNReal.ofReal ((K_thr : ℝ) * (r * ((5 + 24 * C₂) / D))) := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      calc ∑ i : Fin K_thr, μP (S_J ∩ fromPeakEnd SL ⁻¹' E_thr i)
          ≤ ∑ _i : Fin K_thr, ENNReal.ofReal (r * ((5 + 24 * C₂) / D)) := Finset.sum_le_sum fun i _ => hE_thr_le i
        _ = (K_thr : ℝ≥0∞) * ENNReal.ofReal (r * ((5 + 24 * C₂) / D)) := by simp
        _ = ENNReal.ofReal ((K_thr : ℝ) * (r * ((5 + 24 * C₂) / D))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine (add_le_add hE_entry_le hsum_thr).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- 3. Combine boundary + interior for both `peakShiftVar` and `highPairMeas (symmDiff Sel (peakLevelShift r ⁻¹' Sel))`.
  have hsd_sub : symmDiff (sh ⁻¹' selPeakSet SL J Sel) (selPeakSet SL J Sel) ⊆
      symmDiff (sh ⁻¹' S_J) S_J ∪ IntCh := by
    intro q hq
    rw [mem_symmDiff] at hq
    by_cases h1 : q ∈ S_J
    · by_cases h2 : sh q ∈ S_J
      · right; refine ⟨h1, h2, ?_⟩
        simp only [mem_preimage, selPeakSet, mem_ofPred_eq] at hq
        rcases hq with ⟨⟨_, _, hS'⟩, hnot⟩ | ⟨⟨_, _, hS⟩, hnot⟩
        · have hnotS : fromPeakEnd SL q ∉ Sel := fun h => hnot ⟨h1.1, h1.2, h⟩
          exact ⟨fun h => absurd h hnotS, fun h => absurd hS' h⟩
        · have hnotS' : fromPeakEnd SL (sh q) ∉ Sel := fun h => hnot ⟨h2.1, h2.2, h⟩
          exact ⟨fun _ => hnotS', fun _ => hS⟩
      · left; exact Or.inr ⟨h1, h2⟩
    · by_cases h2 : sh q ∈ S_J
      · left; exact Or.inl ⟨h2, h1⟩
      · exfalso
        simp only [mem_preimage, selPeakSet, mem_ofPred_eq] at hq
        rcases hq with ⟨⟨h2a, h2b, _⟩, _⟩ | ⟨⟨h1a, h1b, _⟩, _⟩
        · exact h2 ⟨h2a, h2b⟩
        · exact h1 ⟨h1a, h1b⟩
  have htot_le : μP (symmDiff (sh ⁻¹' selPeakSet SL J Sel) (selPeakSet SL J Sel)) ≤
      ENNReal.ofReal ((4 / J + 1 / min J D + (K_thr : ℝ) / D) * (r * (5 + 24 * C₂))) := by
    refine (measure_mono hsd_sub).trans ((measure_union_le _ _).trans ((add_le_add hBdry_le hIntCh_le).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hbound_nn : 0 ≤ (4 / J + 1 / min J D + (K_thr : ℝ) / D) * (r * (5 + 24 * C₂)) := by
    have : 0 < min J D := lt_min (by linarith) (by linarith)
    positivity
  constructor
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_le).trans (by rw [ENNReal.toReal_ofReal hbound_nn])
  · have hA_m : MeasurableSet (symmDiff Sel (peakLevelShift SL r ⁻¹' Sel)) :=
      hSel.symmDiff (hSel.preimage (measurable_peakLevelShift SL r))
    have hmap_eq : highPairMeas SL J (symmDiff Sel (peakLevelShift SL r ⁻¹' Sel)) =
        μP (selPeakSet SL J (symmDiff Sel (peakLevelShift SL r ⁻¹' Sel))) := by
      have h1 := map_toPeakEnd_highPairMeas_restrict SL (by linarith : 0 < J) hA_m
      have h2 := congrArg (fun ν => ν univ) h1
      rw [Measure.map_apply (measurable_toPeakEnd SL) MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h2
      exact h2
    rw [hmap_eq]
    have hsub_pk : selPeakSet SL J (symmDiff Sel (peakLevelShift SL r ⁻¹' Sel)) \ BadNull ⊆
        symmDiff (sh ⁻¹' S_J) S_J ∪ IntCh := by
      rintro q ⟨⟨hq1, hq2, hqSD⟩, hnotBad⟩
      simp only [BadNull, mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not, not_exists, sh] at hnotBad
      have hqS : q ∈ S_J := ⟨hq1, hq2⟩
      by_cases hq'S : sh q ∈ S_J
      · right
        have hsp := fromPeakEnd_spec SL (q := q) hnotBad.1.1 hnotBad.1.2 (by linarith) hq2
        have hpls : peakLevelShift SL r (fromPeakEnd SL q) = fromPeakEnd SL (sh q) := by
          unfold peakLevelShift; rw [hsp.2.2.2.2.2]
        refine ⟨hqS, hq'S, ?_⟩
        rw [mem_symmDiff, mem_preimage, hpls] at hqSD
        rcases hqSD with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · exact ⟨fun h => absurd h h2, fun h => absurd h1 h⟩
      · left; exact Or.inr ⟨hqS, hq'S⟩
    have hle_tot : μP (selPeakSet SL J (symmDiff Sel (peakLevelShift SL r ⁻¹' Sel))) ≤
        ENNReal.ofReal ((4 / J + 1 / min J D + (K_thr : ℝ) / D) * (r * (5 + 24 * C₂))) := by
      have h1 : μP (selPeakSet SL J (symmDiff Sel (peakLevelShift SL r ⁻¹' Sel))) ≤
          μP (selPeakSet SL J (symmDiff Sel (peakLevelShift SL r ⁻¹' Sel)) \ BadNull) := by
        calc _ ≤ μP (selPeakSet SL J (symmDiff Sel (peakLevelShift SL r ⁻¹' Sel)) \ BadNull) + μP BadNull :=
              (measure_mono fun q hq => by by_cases hb : q ∈ BadNull; exact Or.inr hb; exact Or.inl ⟨hq, hb⟩).trans
                (measure_union_le _ _)
          _ = _ := by rw [hBadNull_0, add_zero]
      refine h1.trans ((measure_mono hsub_pk).trans ((measure_union_le _ _).trans ((add_le_add hBdry_le hIntCh_le).trans ?_)))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_tot).trans (by rw [ENNReal.toReal_ofReal hbound_nn])

end

end SmallParameterStandardMap.TwoPeak.R18
