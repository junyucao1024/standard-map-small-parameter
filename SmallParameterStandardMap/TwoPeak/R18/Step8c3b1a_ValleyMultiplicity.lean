module

public import SmallParameterStandardMap.TwoPeak.R18.Step8b2b_ValleySelection

@[expose] public section

/-!
# `R18` Step 8c3b1a: Stationary Valley Multiplicity `≤ 1` & Peak-Persistence Domination (`R14` L48–56)

1. `map_liftShiftZ_le_of_unique`: generic mass-transport shift domination on `SectionStationaryLift`.
2. `sum_peakPersist_tail_le`: `∑_{8 ≤ j < J} SL.ν { peakPersist ≥ j * l } ≤ (pairMeas SL univ) / l`.
3. `valleyQ_unique_of_inj` & `map_shiftQ_le`: multiplicity `≤ 1` at the lower side peak `Q`,
   giving `Measure.map (shiftQ) (SL.ν.restrict S) ≤ SL.ν`.
4. `IsR14BandSelection`, `valleyP_persist_ge`, `valleyP_band_j_unique`, and `map_shiftP_band_j_le`:
   under the `9/10` good lower-offset fraction at dyadic band `D_band` and bin `j ≥ 8`,
   `peakPersist` at `P` is `≥ j * (D_band / 8)`, multiplicity at `(D_band, j, P)` is `≤ 1`,
   and `Measure.map (shiftP) (SL.ν.restrict Sel) ≤ SL.ν.restrict { peakPersist ≥ j * (D_band / 8) }`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Mass-Transport Shift Domination & Peak-Persistence Tail Sum -/

/-- Generic stationary mass-transport shift domination (`R14` L50): if `SL.ν`-a.e. `x` receives
at most one preimage `liftShiftZ (-m) x ∈ S` with `τ (liftShiftZ (-m) x) = m`, and any such
receiver lies in `T`, then shifting `SL.ν.restrict S` by `τ` is dominated by `SL.ν.restrict T`. -/
lemma map_liftShiftZ_le_of_unique {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {τ : LiftState Torus → ℤ} (hτ : Measurable τ)
    {S T : Set (LiftState Torus)} (hS : MeasurableSet S) (_hT : MeasurableSet T)
    (huniq : ∀ᵐ x ∂SL.ν, ∀ m₁ m₂ : ℤ,
      (liftShiftZ (-m₁) x ∈ S ∧ τ (liftShiftZ (-m₁) x) = m₁) →
      (liftShiftZ (-m₂) x ∈ S ∧ τ (liftShiftZ (-m₂) x) = m₂) → m₁ = m₂)
    (hinto : ∀ᵐ x ∂SL.ν, ∀ m : ℤ,
      (liftShiftZ (-m) x ∈ S ∧ τ (liftShiftZ (-m) x) = m) → x ∈ T) :
    Measure.map (fun x => liftShiftZ (τ x) x) (SL.ν.restrict S) ≤ SL.ν.restrict T := by
  have hm_sh : Measurable fun x : LiftState Torus => liftShiftZ (τ x) x := by
    intro A hA
    have heq : (fun x : LiftState Torus => liftShiftZ (τ x) x) ⁻¹' A =
        ⋃ m : ℤ, { x | τ x = m } ∩ (liftShiftZ m) ⁻¹' A := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨τ x, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun m => (hτ (measurableSet_singleton m)).inter (hA.preimage (measurable_liftShiftZ m))
  -- Build a measurable null superset `N` of the failure set of `huniq ∧ hinto`
  have hbad_null : SL.ν { x : LiftState Torus | ¬ ((∀ m₁ m₂ : ℤ,
      (liftShiftZ (-m₁) x ∈ S ∧ τ (liftShiftZ (-m₁) x) = m₁) →
      (liftShiftZ (-m₂) x ∈ S ∧ τ (liftShiftZ (-m₂) x) = m₂) → m₁ = m₂) ∧
      (∀ m : ℤ, (liftShiftZ (-m) x ∈ S ∧ τ (liftShiftZ (-m) x) = m) → x ∈ T)) } = 0 :=
    ae_iff.mp (huniq.and hinto)
  obtain ⟨N, hN_sub, hN_m, hN_null⟩ := exists_measurable_superset_of_null hbad_null
  let G : Set (LiftState Torus) := Nᶜ
  have hG_m : MeasurableSet G := hN_m.compl
  have hG_uniq : ∀ x ∈ G, ∀ m₁ m₂ : ℤ,
      (liftShiftZ (-m₁) x ∈ S ∧ τ (liftShiftZ (-m₁) x) = m₁) →
      (liftShiftZ (-m₂) x ∈ S ∧ τ (liftShiftZ (-m₂) x) = m₂) → m₁ = m₂ := fun x hx => by
    by_contra hnot; exact hx (hN_sub (fun h => hnot h.1))
  have hG_into : ∀ x ∈ G, ∀ m : ℤ,
      (liftShiftZ (-m) x ∈ S ∧ τ (liftShiftZ (-m) x) = m) → x ∈ T := fun x hx => by
    by_contra hnot; exact hx (hN_sub (fun h => hnot h.2))
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.map_apply hm_sh hA, Measure.restrict_apply (hm_sh hA), Measure.restrict_apply hA]
  have hpart : (fun x : LiftState Torus => liftShiftZ (τ x) x) ⁻¹' A ∩ S =
      ⋃ m : ℤ, ((liftShiftZ m) ⁻¹' A ∩ S ∩ τ ⁻¹' {m}) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨τ x, ⟨h1, h2⟩, rfl⟩, fun ⟨m, ⟨h1, h2⟩, hm⟩ => ⟨hm ▸ h1, h2⟩⟩
  rw [hpart, measure_iUnion (f := fun m : ℤ => (liftShiftZ m) ⁻¹' A ∩ S ∩ τ ⁻¹' {m})
    (fun m₁ m₂ hne => disjoint_left.mpr fun _ h1 h2 => hne (h1.2.symm.trans h2.2))
    (fun m => ((hA.preimage (measurable_liftShiftZ m)).inter hS).inter (hτ (measurableSet_singleton m)))]
  let Pre : ℤ → Set (LiftState Torus) := fun m =>
    A ∩ { y | liftShiftZ (-m) y ∈ S ∧ τ (liftShiftZ (-m) y) = m }
  have hPre_m : ∀ m : ℤ, MeasurableSet (Pre m) := fun m =>
    hA.inter ((hS.preimage (measurable_liftShiftZ (-m))).inter
      ((hτ.comp (measurable_liftShiftZ (-m))) (measurableSet_singleton m)))
  let Im : ℤ → Set (LiftState Torus) := fun m => Pre m ∩ G
  have hIm_m : ∀ m : ℤ, MeasurableSet (Im m) := fun m => (hPre_m m).inter hG_m
  have hslice_eq : ∀ m : ℤ,
      SL.ν ((liftShiftZ m) ⁻¹' A ∩ S ∩ τ ⁻¹' {m}) = SL.ν (Im m) := fun m => by
    have hmp := liftShiftZ_mp SL m
    have h1 : SL.ν ((liftShiftZ m) ⁻¹' A ∩ S ∩ τ ⁻¹' {m}) = SL.ν (Pre m) := by
      rw [← hmp.measure_preimage (hPre_m m).nullMeasurableSet]
      congr 1; ext x
      simp only [Pre, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_singleton_iff,
        liftShiftZ_add, neg_add_cancel, liftShiftZ_zero]
      tauto
    rw [h1]
    have hdiff : SL.ν (Pre m \ Im m) = 0 :=
      measure_mono_null (fun y hy => by
        change y ∈ Pre m ∧ ¬ (y ∈ Pre m ∧ y ∈ Nᶜ) at hy
        exact not_not.mp fun h => hy.2 ⟨hy.1, h⟩) hN_null
    have hadd := measure_inter_add_sdiff (Pre m) hG_m (μ := SL.ν)
    change SL.ν (Im m) + SL.ν (Pre m \ G) = SL.ν (Pre m) at hadd
    have hdiff' : SL.ν (Pre m \ G) = 0 :=
      measure_mono_null (fun y hy => not_not.mp hy.2) hN_null
    rw [hdiff', add_zero] at hadd; exact hadd.symm
  simp_rw [hslice_eq]
  rw [← measure_iUnion (f := Im) (fun m₁ m₂ hne => disjoint_left.mpr fun y h1 h2 =>
      hne (hG_uniq y h1.2 m₁ m₂ h1.1.2 h2.1.2)) hIm_m]
  exact measure_mono (iUnion_subset fun m y hy => ⟨hy.1.1, hG_into y hy.2 m hy.1.2⟩)

/-- Tail sum of `peakPersist` over bins `j ∈ [8, J)` (`R14` L77):
`∑_{8 ≤ j < J} SL.ν { peakPersist ≥ j * l } ≤ (pairMeas SL univ) / l`. -/
lemma sum_peakPersist_tail_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {l : ℝ} (hl : 0 < l) (J : ℕ) :
    ∑ j ∈ Finset.Ico 8 J, (SL.ν { x | ENNReal.ofReal ((j : ℝ) * l) ≤ peakPersist (SL.H x) x.2.2 }).toReal ≤
      (pairMeas SL univ).toReal / l := by
  have := SL.isProb
  let E : ℕ → Set (LiftState Torus) := fun j => { x | ENNReal.ofReal ((j : ℝ) * l) ≤ peakPersist (SL.H x) x.2.2 }
  have hE_m : ∀ j, MeasurableSet (E j) := fun j =>
    measurableSet_le measurable_const (measurable_peakPersist SL)
  have hpt : ∀ x : LiftState Torus,
      ∑ j ∈ Finset.Ico 8 J, (E j).indicator (fun _ => ENNReal.ofReal l) x ≤ peakPersist (SL.H x) x.2.2 := fun x => by
    classical
    let Sx : Finset ℕ := (Finset.Ico 8 J).filter fun j => x ∈ E j
    have hsum_eq : ∑ j ∈ Finset.Ico 8 J, (E j).indicator (fun _ => ENNReal.ofReal l) x =
        (Sx.card : ℝ≥0∞) * ENNReal.ofReal l := by
      simp_rw [Set.indicator_apply]
      rw [← Finset.sum_filter (p := fun j => x ∈ E j) (s := Finset.Ico 8 J) (f := fun _ => ENNReal.ofReal l)]
      simp [Sx]
    by_cases hne : Sx.Nonempty
    · let j_max := Sx.max' hne
      have hj_mem : j_max ∈ Sx := Finset.max'_mem Sx hne
      have hj_E : ENNReal.ofReal ((j_max : ℝ) * l) ≤ peakPersist (SL.H x) x.2.2 := (Finset.mem_filter.mp hj_mem).2
      have hcard_le : Sx.card ≤ j_max := by
        have hsub : Sx ⊆ Finset.Icc 1 j_max := fun j hj => by
          have hj1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
          exact Finset.mem_Icc.mpr ⟨by omega, Finset.le_max' Sx j hj⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      rw [hsum_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hl.le)).trans hj_E
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hsum_eq
      rw [hsum_eq, Finset.card_empty, Nat.cast_zero, zero_mul]; exact zero_le
  have hint_le : ENNReal.ofReal l * ∑ j ∈ Finset.Ico 8 J, SL.ν (E j) ≤ pairMeas SL univ := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.Ico 8 J, ENNReal.ofReal l * SL.ν (E j) =
        ∫⁻ x, (E j).indicator (fun _ => ENNReal.ofReal l) x ∂SL.ν := fun j _ => by
      rw [lintegral_indicator_const (hE_m j)]
    rw [Finset.sum_congr rfl hterm, ← lintegral_finsetSum _ fun j _ => measurable_const.indicator (hE_m j)]
    exact (lintegral_mono hpt).trans (le_of_eq (map_toPeakEnd_pairMeas_and_highPairMeas SL).2.2)
  have hfin : pairMeas SL univ ≠ ⊤ := (pairMeas_univ_lt_top SL).ne
  have htoR := ENNReal.toReal_mono hfin hint_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hl.le, ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)] at htoR
  exact (le_div_iff₀' hl).mpr htoR

/-! ## 2. Multiplicity `≤ 1` at the Lower Peak `Q` (`R14` L54) -/

/-- `R14` L54 / `R12` L86: on a path with injective tie marks, at most one valley `z = -m`
claims `0` as its smaller-rise side peak `Q` (with positive finite `valleySmallerRise`). -/
lemma valleyQ_unique_of_inj {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {x : LiftState Torus}
    (hr : Function.Injective x.2.2) {m₁ m₂ : ℤ}
    (h1 : 0 < valleySmallerRise (SL.H (liftShiftZ (-m₁) x)) (liftShiftZ (-m₁) x).2.2 ∧
      valleySmallerRise (SL.H (liftShiftZ (-m₁) x)) (liftShiftZ (-m₁) x).2.2 < ⊤ ∧
      valleyQDate (SL.H (liftShiftZ (-m₁) x)) (liftShiftZ (-m₁) x).2.2 = m₁)
    (h2 : 0 < valleySmallerRise (SL.H (liftShiftZ (-m₂) x)) (liftShiftZ (-m₂) x).2.2 ∧
      valleySmallerRise (SL.H (liftShiftZ (-m₂) x)) (liftShiftZ (-m₂) x).2.2 < ⊤ ∧
      valleyQDate (SL.H (liftShiftZ (-m₂) x)) (liftShiftZ (-m₂) x).2.2 = m₂) : m₁ = m₂ := by
  classical
  by_contra hne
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
  have hd1_dir : d1_dir = -1 ∨ d1_dir = 1 := valleyQDir_eq_neg_one_or_one _ _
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
  let d2_dir := valleyQDir (SL.H x2) x2.2.2
  have hd2_dir : d2_dir = -1 ∨ d2_dir = 1 := valleyQDir_eq_neg_one_or_one _ _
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
    rcases hd2_dir with h2d | h2d
    · rw [h2d] at hb_eq
      have hgt : max (-a) b1 < -b := by omega
      have hmax_pos : 0 < max (-a) b1 := h0_in.2
      have hmax_lt : lexLt (SL.H x) x.2.2 (-b) (max (-a) b1) :=
        hbetween (max (-a) b1) ⟨(-b - max (-a) b1).toNat, by omega, by omega, by rw [h2d]; omega⟩
      rcases max_choice (-a) b1 with hm | hm <;> rw [hm] at hmax_lt
      · exact lexLt_irrefl _ _ (-a) (lexLt_trans hab hmax_lt)
      · exact lexLt_irrefl _ _ b1 (lexLt_trans hb1_lt_z2 hmax_lt)
    · rw [h2d] at hb_eq
      have hlt : -b < min (-a) b1 := by omega
      have hmin_lt : lexLt (SL.H x) x.2.2 (-b) (min (-a) b1) :=
        hbetween (min (-a) b1) ⟨(min (-a) b1 - (-b)).toNat, by omega, by omega, by rw [h2d]; omega⟩
      rcases min_choice (-a) b1 with hm | hm <;> rw [hm] at hmin_lt
      · exact lexLt_irrefl _ _ (-a) (lexLt_trans hab hmin_lt)
      · exact lexLt_irrefl _ _ b1 (lexLt_trans hb1_lt_z2 hmin_lt)
  let d2_opp : ℤ := -d2_dir
  have hd2_opp : d2_opp = -1 ∨ d2_opp = 1 := by dsimp only [d2_opp]; rcases hd2_dir with h | h <;> rw [h] <;> simp
  have hlt_opp_bound : ∃ n : ℕ, lexLt (SL.H x2) x2.2.2 (d2_opp * ((n + 1 : ℕ) : ℤ)) 0 := by
    have hbd_in : (∃ s : ℕ, 1 ≤ s ∧ -a = -b + d2_opp * (s : ℤ)) ∨
        (∃ s : ℕ, 1 ≤ s ∧ b1 = -b + d2_opp * (s : ℤ)) := by
      dsimp only [b1, d2_opp] at hzb_in ⊢
      rcases hd1_dir with h1d | h1d <;> rcases hd2_dir with h2d | h2d <;>
        rw [h1d] at ha_eq hzb_in ⊢ <;> rw [h2d] at hb_eq ⊢
      · exact Or.inl ⟨((-a) - (-b)).toNat, by omega, by omega⟩
      · exact Or.inr ⟨((-b) - (-a - (d1 : ℤ))).toNat, by omega, by omega⟩
      · exact Or.inr ⟨((-a + (d1 : ℤ)) - (-b)).toNat, by omega, by omega⟩
      · exact Or.inl ⟨((-b) - (-a)).toNat, by omega, by omega⟩
    rcases hbd_in with ⟨s, hs1, hseq⟩ | ⟨s, hs1, hseq⟩
    · refine ⟨s - 1, ?_⟩
      rw [show (s - 1 + 1 : ℕ) = s by omega, lexLt_shiftZ, zero_add, add_comm, ← hseq]; exact hab
    · refine ⟨s - 1, ?_⟩
      rw [show (s - 1 + 1 : ℕ) = s by omega, lexLt_shiftZ, zero_add, add_comm, ← hseq]; exact hb1_lt_z2
  have hd2_opp_pos : 1 ≤ firstLowerDist (SL.H x2) x2.2.2 d2_opp := by
    unfold firstLowerDist; rw [dite_eq_left_of_eq_true (eq_true hlt_opp_bound)]; omega
  have hd2_opp_ge2 : 2 ≤ firstLowerDist (SL.H x2) x2.2.2 d2_opp := by
    by_contra hlt; push Not at hlt
    have h1' : firstLowerDist (SL.H x2) x2.2.2 d2_opp = 1 := by omega
    have hsr_opp0 : sideRise (SL.H x2) x2.2.2 d2_opp = 0 := by
      unfold sideRise; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), h1']; simp
    have hle_opp : valleySmallerRise (SL.H x2) x2.2.2 ≤ sideRise (SL.H x2) x2.2.2 d2_opp := by
      unfold valleySmallerRise; rcases hd2_opp with h | h <;> rw [h]
      · exact min_le_left _ _
      · exact min_le_right _ _
    rw [hsr_opp0] at hle_opp; exact not_lt.mpr hle_opp hb_pos
  have hpk_opp := sidePeakDate_spec hd2_opp hr2 (SL.H_zero x2) hd2_opp_ge2
  obtain ⟨s_opp, hs_opp1, hs_opp_lt, hs_opp_eq⟩ := hpk_opp.1
  let P2 : ℤ := -b + sidePeakDate (SL.H x2) x2.2.2 d2_opp
  have hP2_in : min (-a) b1 < P2 ∧ P2 < max (-a) b1 := by
    have hfirst_opp := firstLowerDist_spec (rfl : firstLowerDist (SL.H x2) x2.2.2 d2_opp = _) (by omega)
    have hdist_le : ∀ w : ℤ, lexLt (SL.H x) x.2.2 w (-b) →
        (∃ t : ℕ, 1 ≤ t ∧ w = -b + d2_opp * (t : ℤ)) →
        ∃ t : ℕ, 1 ≤ t ∧ w = -b + d2_opp * (t : ℤ) ∧ firstLowerDist (SL.H x2) x2.2.2 d2_opp ≤ t := by
      rintro w hw ⟨t, ht1, hteq⟩
      refine ⟨t, ht1, hteq, ?_⟩
      by_contra hlt; push Not at hlt
      have hnot := hfirst_opp.2 t ht1 hlt
      apply hnot; rw [lexLt_shiftZ, zero_add, add_comm, ← hteq]; exact hw
    dsimp only [P2]; rw [hs_opp_eq]
    dsimp only [b1, d2_opp] at hzb_in hb1_lt_z2 ⊢
    rcases hd1_dir with h1d | h1d <;> rcases hd2_dir with h2d | h2d <;>
      rw [h1d] at ha_eq hzb_in hb1_lt_z2 ⊢ <;> rw [h2d] at hb_eq ⊢
    · obtain ⟨t, _, hteq, htle⟩ := hdist_le (-a) hab ⟨((-a) - (-b)).toNat, by omega, by dsimp [d2_opp]; rw [h2d]; omega⟩
      dsimp only [d2_opp] at hteq; rw [h2d] at hteq; omega
    · have hb1' : lexLt (SL.H x) x.2.2 (-a - (d1 : ℤ)) (-b) := by
        simpa only [neg_one_mul, ← sub_eq_add_neg] using hb1_lt_z2
      obtain ⟨t, _, hteq, htle⟩ := hdist_le (-a - (d1 : ℤ)) hb1' ⟨((-b) - (-a - (d1 : ℤ))).toNat, by omega, by dsimp [d2_opp]; rw [h2d]; omega⟩
      dsimp only [d2_opp] at hteq; rw [h2d] at hteq; omega
    · have hb1' : lexLt (SL.H x) x.2.2 (-a + (d1 : ℤ)) (-b) := by
        simpa only [one_mul] using hb1_lt_z2
      obtain ⟨t, _, hteq, htle⟩ := hdist_le (-a + (d1 : ℤ)) hb1' ⟨((-a + (d1 : ℤ)) - (-b)).toNat, by omega, by dsimp [d2_opp]; rw [h2d]; omega⟩
      dsimp only [d2_opp] at hteq; rw [h2d] at hteq; omega
    · obtain ⟨t, _, hteq, htle⟩ := hdist_le (-a) hab ⟨((-b) - (-a)).toNat, by omega, by dsimp [d2_opp]; rw [h2d]; omega⟩
      dsimp only [d2_opp] at hteq; rw [h2d] at hteq; omega
  have hP2_ne0 : P2 ≠ 0 := by
    dsimp only [P2]; rw [hs_opp_eq]; dsimp only [d2_opp]
    rcases hd2_dir with h2d | h2d <;> rw [h2d] at hb_eq ⊢ <;> omega
  have h0_lt_P2 : lexLt (SL.H x) x.2.2 0 P2 := by
    have hsr_le : sideRise (SL.H x2) x2.2.2 d2_dir ≤ sideRise (SL.H x2) x2.2.2 d2_opp := by
      rw [hsr2_eq]; unfold valleySmallerRise; rcases hd2_opp with h | h <;> rw [h]
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hlt_x2 : lexLt (SL.H x2) x2.2.2 (sidePeakDate (SL.H x2) x2.2.2 d2_dir)
        (sidePeakDate (SL.H x2) x2.2.2 d2_opp) := by
      rcases lt_or_eq_of_le hsr_le with hlt_sr | heq_sr
      · rw [← hpk2.2.1, ← hpk_opp.2.1] at hlt_sr
        exact Or.inl ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpk2.2.2.1).mp hlt_sr)
      · have hsr_eq1 : sideRise (SL.H x2) x2.2.2 (-1) = sideRise (SL.H x2) x2.2.2 1 := by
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

/-- `R14` L54: shifting any measurable selection `S` of finite positive-rise valleys to their
lower peak `Q` is dominated by `SL.ν`. -/
theorem map_shiftQ_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {S : Set (LiftState Torus)} (hS : MeasurableSet S)
    (hS_sub : ∀ x ∈ S, 0 < valleySmallerRise (SL.H x) x.2.2 ∧ valleySmallerRise (SL.H x) x.2.2 < ⊤) :
    Measure.map (fun x => liftShiftZ (valleyQDate (SL.H x) x.2.2) x) (SL.ν.restrict S) ≤ SL.ν := by
  have hres := map_liftShiftZ_le_of_unique SL (measurable_valleyQDate SL) hS MeasurableSet.univ
    (SL.ae_consistent.mono fun x hx m₁ m₂ ⟨h1S, h1Q⟩ ⟨h2S, h2Q⟩ =>
      valleyQ_unique_of_inj SL hx.1.2 ⟨(hS_sub _ h1S).1, (hS_sub _ h1S).2, h1Q⟩
        ⟨(hS_sub _ h2S).1, (hS_sub _ h2S).2, h2Q⟩)
    (ae_of_all _ fun _ _ _ => mem_univ _)
  rwa [Measure.restrict_univ] at hres

/-! ## 3. Multiplicity `≤ 1` and Peak Persistence at `(D, j, P)` (`R14` L56) -/

/-- `R14` band-and-bin valley selection predicate: dyadic band `[D_band, 2 D_band)`,
higher-peak bin `[j * (D_band / 8), (j + 1) * (D_band / 8))`, and `9/10` good lower-offset fraction. -/
def IsR14BandSelection {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    (D_min D_band : ℝ) (j : ℕ) (Sel : Set (LiftState Torus)) : Prop :=
  MeasurableSet Sel ∧
  ∀ x ∈ Sel,
    Function.Injective x.2.2 ∧
    ENNReal.ofReal D_min < valleySmallerRise (SL.H x) x.2.2 ∧
    ENNReal.ofReal D_band ≤ valleySmallerRise (SL.H x) x.2.2 ∧
    valleySmallerRise (SL.H x) x.2.2 < ENNReal.ofReal (2 * D_band) ∧
    (j : ℝ) * (D_band / 8) ≤ SL.H x (valleyPDate (SL.H x) x.2.2) ∧
    SL.H x (valleyPDate (SL.H x) x.2.2) < ((j + 1 : ℕ) : ℝ) * (D_band / 8) ∧
    ENNReal.ofReal ((9 / 10 : ℝ) * (valleySmallerRise (SL.H x) x.2.2).toReal) ≤
      (volume : Measure ℝ) { t : ℝ |
        0 < t ∧ t < (valleySmallerRise (SL.H x) x.2.2).toReal ∧
        lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D_min (lowerPairMap SL (x, t)) = 1 }

/-- Helper: on an `N = 1` good level `t ∈ (0, b₀)` avoiding height ties, `toPeakEnd` of the
lower pair lands at `(liftShiftZ P x, H_P + t)` with `peakPersist > H_P + t`. -/
private lemma toPeakEnd_lowerPair_eq {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D_min : ℝ} (hD_min : 0 ≤ D_min) {x : LiftState Torus} {t : ℝ}
    (hr : Function.Injective x.2.2) (hDom : (x, t) ∈ valleyDom SL D_min)
    (hfin : lowerPairFinite SL (x, t)) (hno : ∀ s : ℤ, SL.H x s ≠ -t)
    (hN1 : valleyCount SL 1 D_min (lowerPairMap SL (x, t)) = 1) :
    let p := lowerPairMap SL (x, t)
    let l := firstDropSide (SL.H x) (-1) t
    let pk := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
    2 ≤ pairLag (SL.H p.1) p.2 ∧
    (pk : ℤ) - (l : ℤ) = valleyPDate (SL.H x) x.2.2 ∧
    toPeakEnd SL p = (liftShiftZ (valleyPDate (SL.H x) x.2.2) x, SL.H x (valleyPDate (SL.H x) x.2.2) + t) ∧
    ENNReal.ofReal (SL.H x (valleyPDate (SL.H x) x.2.2) + t) <
      peakPersist (SL.H (liftShiftZ (valleyPDate (SL.H x) x.2.2) x)) (liftShiftZ (valleyPDate (SL.H x) x.2.2) x).2.2 ∧
    fromPeakEnd SL (liftShiftZ (valleyPDate (SL.H x) x.2.2) x, SL.H x (valleyPDate (SL.H x) x.2.2) + t) = p := by
  intro p l pk
  have hsp := lowerPairMap_spec SL hD_min hDom hfin hno; dsimp only at hsp
  have hpk := lowerPair_peaks_and_piece_shape SL hD_min hDom hr hfin hno hN1; dsimp only at hpk
  have hlag2 : 2 ≤ pairLag (SL.H p.1) p.2 := by dsimp only [p]; omega
  have hrp : Function.Injective p.1.2.2 := fun t₁ t₂ h => by have := hr h; omega
  have hpk_sub : (pk : ℤ) - (l : ℤ) = valleyPDate (SL.H x) x.2.2 := by
    dsimp only [pk, valleyPDate]; rw [hpk.2.2.2.2.1]
    split_ifs with hdir
    · rw [hdir]; exact hpk.2.2.1.2.2.1
    · have hdir1 : valleyPDir (SL.H x) x.2.2 = 1 :=
        (valleyPDir_eq_neg_one_or_one _ _).resolve_left hdir
      rw [hdir1]; exact hpk.2.2.2.1.2.2.1
  have hto_eq : toPeakEnd SL p =
      (liftShiftZ (valleyPDate (SL.H x) x.2.2) x, SL.H x (valleyPDate (SL.H x) x.2.2) + t) := by
    refine Prod.ext ?_ ?_
    · change liftShiftZ (pk : ℤ) (liftShiftZ (-(l : ℤ)) x) = liftShiftZ (valleyPDate (SL.H x) x.2.2) x
      rw [liftShiftZ_add, ← sub_eq_add_neg, hpk_sub]
    · change SL.H (liftShiftZ (-(l : ℤ)) x) (pk : ℤ) - (-t - SL.H x (-(l : ℤ))) = _
      rw [H_shiftZ, ← sub_eq_add_neg, hpk_sub]; ring
  have hts := toPeakEnd_spec SL hrp hlag2; dsimp only at hts
  refine ⟨hlag2, hpk_sub, hto_eq, ?_, ?_⟩
  · have h3 := hts.2.2.1; rwa [hto_eq] at h3
  · have h6 := hts.2.2.2.2.2; rwa [hto_eq] at h6

/-- `R14` L56: every valley `x ∈ Sel` shifts to a peak `P` with `peakPersist ≥ j * (D_band / 8)`. -/
lemma valleyP_persist_ge {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D_min D_band : ℝ} (hD_min : 0 ≤ D_min) (hD_band : 0 < D_band) {j : ℕ}
    {Sel : Set (LiftState Torus)} (hSel : IsR14BandSelection SL D_min D_band j Sel)
    {x : LiftState Torus} (hx : x ∈ Sel) :
    ENNReal.ofReal ((j : ℝ) * (D_band / 8)) ≤
      peakPersist (SL.H (liftShiftZ (valleyPDate (SL.H x) x.2.2) x))
        (liftShiftZ (valleyPDate (SL.H x) x.2.2) x).2.2 := by
  obtain ⟨hr, hDmin_lt, hDb_le, hDb_lt, hBj_lo, _, h910⟩ := hSel.2 x hx
  set b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
  have hb_fin : valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := ne_top_of_lt (hDb_lt.trans ENNReal.ofReal_lt_top)
  have hb_ge : D_band ≤ b₀ := by
    have := ENNReal.toReal_mono hb_fin hDb_le
    rwa [ENNReal.toReal_ofReal hD_band.le] at this
  have hG_pos : (0 : ℝ≥0∞) < volume { t : ℝ | 0 < t ∧ t < b₀ ∧
      lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D_min (lowerPairMap SL (x, t)) = 1 } :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by linarith)) h910
  let Ties : Set ℝ := Set.range fun s : ℤ => -SL.H x s
  have hTies0 : volume Ties = 0 := (Set.countable_range _).measure_zero volume
  have hne : ({ t : ℝ | 0 < t ∧ t < b₀ ∧
      lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D_min (lowerPairMap SL (x, t)) = 1 } \ Ties).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : { t : ℝ | 0 < t ∧ t < b₀ ∧
        lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D_min (lowerPairMap SL (x, t)) = 1 } ⊆ Ties :=
      Set.sdiff_eq_empty.mp hemp
    exact hG_pos.ne' (le_antisymm ((measure_mono hsub).trans hTies0.le) zero_le)
  obtain ⟨t, ⟨ht0, ht_lt, hfin, hN1⟩, ht_no⟩ := hne
  have hno : ∀ s : ℤ, SL.H x s ≠ -t := fun s hs => ht_no ⟨s, by linarith⟩
  have hDom : (x, t) ∈ valleyDom SL D_min := by
    refine ⟨hDmin_lt, ht0, ?_⟩
    rw [← ENNReal.ofReal_toReal hb_fin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ht_lt
  have htp := toPeakEnd_lowerPair_eq SL hD_min hr hDom hfin hno hN1
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans htp.2.2.2.1.le

/-- `R14` L56: at fixed dyadic band `D_band` and bin `j`, at most one valley `z = -m` in `Sel`
claims `0` as its higher peak `P` (`7D/8 > 4D/10` overlap contradiction). -/
lemma valleyP_band_j_unique {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D_min D_band : ℝ} (hD_min : 0 ≤ D_min) (hD_band : 0 < D_band) {j : ℕ}
    {Sel : Set (LiftState Torus)} (hSel : IsR14BandSelection SL D_min D_band j Sel)
    {x : LiftState Torus} {m₁ m₂ : ℤ}
    (h1 : liftShiftZ (-m₁) x ∈ Sel ∧ valleyPDate (SL.H (liftShiftZ (-m₁) x)) (liftShiftZ (-m₁) x).2.2 = m₁)
    (h2 : liftShiftZ (-m₂) x ∈ Sel ∧ valleyPDate (SL.H (liftShiftZ (-m₂) x)) (liftShiftZ (-m₂) x).2.2 = m₂) :
    m₁ = m₂ := by
  by_contra hne
  let x₁ := liftShiftZ (-m₁) x
  let x₂ := liftShiftZ (-m₂) x
  obtain ⟨hr1, hDmin1, hDb1_lo, hDb1_hi, hB1_lo, hB1_hi, h910_1⟩ := hSel.2 x₁ h1.1
  obtain ⟨hr2, hDmin2, hDb2_lo, hDb2_hi, hB2_lo, hB2_hi, h910_2⟩ := hSel.2 x₂ h2.1
  set B₁ := SL.H x₁ m₁
  set B₂ := SL.H x₂ m₂
  rw [h1.2] at hB1_lo hB1_hi
  rw [h2.2] at hB2_lo hB2_hi
  set b₁ := (valleySmallerRise (SL.H x₁) x₁.2.2).toReal
  set b₂ := (valleySmallerRise (SL.H x₂) x₂.2.2).toReal
  have hb1_fin : valleySmallerRise (SL.H x₁) x₁.2.2 ≠ ⊤ := ne_top_of_lt (hDb1_hi.trans ENNReal.ofReal_lt_top)
  have hb2_fin : valleySmallerRise (SL.H x₂) x₂.2.2 ≠ ⊤ := ne_top_of_lt (hDb2_hi.trans ENNReal.ofReal_lt_top)
  have hb1_lo : D_band ≤ b₁ := by
    have := ENNReal.toReal_mono hb1_fin hDb1_lo; rwa [ENNReal.toReal_ofReal hD_band.le] at this
  have hb1_hi : b₁ ≤ 2 * D_band := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDb1_hi.le; rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hb2_lo : D_band ≤ b₂ := by
    have := ENNReal.toReal_mono hb2_fin hDb2_lo; rwa [ENNReal.toReal_ofReal hD_band.le] at this
  have hb2_hi : b₂ ≤ 2 * D_band := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDb2_hi.le; rwa [ENNReal.toReal_ofReal (by linarith)] at this
  let G₁ : Set ℝ := { t : ℝ | 0 < t ∧ t < b₁ ∧ lowerPairFinite SL (x₁, t) ∧ valleyCount SL 1 D_min (lowerPairMap SL (x₁, t)) = 1 }
  let G₂ : Set ℝ := { t : ℝ | 0 < t ∧ t < b₂ ∧ lowerPairFinite SL (x₂, t) ∧ valleyCount SL 1 D_min (lowerPairMap SL (x₂, t)) = 1 }
  have hG_m : ∀ (y : LiftState Torus) (r : ℝ), MeasurableSet { t : ℝ | 0 < t ∧ t < r ∧
      lowerPairFinite SL (y, t) ∧ valleyCount SL 1 D_min (lowerPairMap SL (y, t)) = 1 } := fun y r => by
    have hm_pair : Measurable fun t : ℝ => (y, t) := measurable_const.prodMk measurable_id
    have hm_vc : Measurable (valleyCount SL 1 D_min) :=
      measurable_valleyCountPred SL (measurableSet_lt measurable_const (measurable_valleySmallerRise SL)) 1
    exact (measurableSet_lt measurable_const measurable_id).inter
      ((measurableSet_lt measurable_id measurable_const).inter
        (((measurableSet_lowerPairFinite SL).preimage hm_pair).inter
          ((hm_vc.comp ((measurable_lowerPairMap SL).comp hm_pair)) (measurableSet_singleton 1))))
  have hG1_m : MeasurableSet G₁ := hG_m x₁ b₁
  have hG2_m : MeasurableSet G₂ := hG_m x₂ b₂
  let Bad₁ : Set ℝ := (fun s => s - B₁) ⁻¹' (Ioo 0 b₁ \ G₁)
  let Bad₂ : Set ℝ := (fun s => s - B₂) ⁻¹' (Ioo 0 b₂ \ G₂)
  let Ties : Set ℝ := Set.range fun k : ℤ => -SL.H x k
  let Iov : Set ℝ := Ioo (max B₁ B₂) (min (B₁ + b₁) (B₂ + b₂))
  have hbad_vol : ∀ (B b : ℝ) (G : Set ℝ), 0 < b → b ≤ 2 * D_band → MeasurableSet G → G ⊆ Ioo 0 b →
      ENNReal.ofReal ((9 / 10 : ℝ) * b) ≤ volume G →
      volume ((fun s => s - B) ⁻¹' (Ioo 0 b \ G)) ≤ ENNReal.ofReal ((2 / 10 : ℝ) * D_band) := by
    intro B b G hb0 hb2 hGm hGsub hG9
    have htr : volume ((fun s => s - B) ⁻¹' (Ioo 0 b \ G)) = volume (Ioo 0 b \ G) := by
      have heq : (fun s : ℝ => s - B) ⁻¹' (Ioo 0 b \ G) = (fun s : ℝ => -B + s) ⁻¹' (Ioo 0 b \ G) := by
        ext s; simp [sub_eq_add_neg, add_comm]
      rw [heq]; exact measure_preimage_add volume (-B) (Ioo 0 b \ G)
    rw [htr, measure_sdiff hGsub hGm.nullMeasurableSet (ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hGsub)),
      Real.volume_Ioo, sub_zero]
    calc ENNReal.ofReal b - volume G
        ≤ ENNReal.ofReal b - ENNReal.ofReal ((9 / 10 : ℝ) * b) := tsub_le_tsub_left hG9 _
      _ = ENNReal.ofReal ((1 / 10 : ℝ) * b) := by
          rw [← ENNReal.ofReal_sub _ (by linarith)]; congr 1; ring
      _ ≤ ENNReal.ofReal ((2 / 10 : ℝ) * D_band) := ENNReal.ofReal_le_ofReal (by linarith)
  have hBad1_le : volume Bad₁ ≤ ENNReal.ofReal ((2 / 10 : ℝ) * D_band) :=
    hbad_vol B₁ b₁ G₁ (by linarith) hb1_hi hG1_m (fun t ht => ⟨ht.1, ht.2.1⟩) h910_1
  have hBad2_le : volume Bad₂ ≤ ENNReal.ofReal ((2 / 10 : ℝ) * D_band) :=
    hbad_vol B₂ b₂ G₂ (by linarith) hb2_hi hG2_m (fun t ht => ⟨ht.1, ht.2.1⟩) h910_2
  have hTies0 : volume Ties = 0 := (Set.countable_range _).measure_zero volume
  have hIov_ge : ENNReal.ofReal ((7 / 8 : ℝ) * D_band) ≤ volume Iov := by
    rw [Real.volume_Ioo]; refine ENNReal.ofReal_le_ofReal ?_
    have hmax : max B₁ B₂ ≤ ((j + 1 : ℕ) : ℝ) * (D_band / 8) := max_le hB1_hi.le hB2_hi.le
    have hmin : (j : ℝ) * (D_band / 8) + D_band ≤ min (B₁ + b₁) (B₂ + b₂) :=
      le_min (by linarith) (by linarith)
    push_cast at hmax; linarith
  let Good := Iov \ (Bad₁ ∪ Bad₂ ∪ Ties)
  have hGood_ne : Good.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Iov ⊆ Bad₁ ∪ Bad₂ ∪ Ties := Set.sdiff_eq_empty.mp hemp
    have hle : volume Iov ≤ ENNReal.ofReal ((4 / 10 : ℝ) * D_band) := by
      calc volume Iov ≤ volume (Bad₁ ∪ Bad₂ ∪ Ties) := measure_mono hsub
        _ ≤ volume Bad₁ + volume Bad₂ + volume Ties := (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
        _ ≤ ENNReal.ofReal ((2 / 10 : ℝ) * D_band) + ENNReal.ofReal ((2 / 10 : ℝ) * D_band) + 0 := by
            rw [hTies0]; exact add_le_add_left (add_le_add hBad1_le hBad2_le) 0
        _ = ENNReal.ofReal ((4 / 10 : ℝ) * D_band) := by
            rw [add_zero, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    have hbad := hIov_ge.trans hle
    have hlt : (4 / 10 : ℝ) * D_band < (7 / 8 : ℝ) * D_band := by linarith
    exact not_lt.mpr ((ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hbad) hlt
  obtain ⟨s, hs_ov, hs_not⟩ := hGood_ne
  have hs_nB1 : s ∉ Bad₁ := fun h => hs_not (Or.inl (Or.inl h))
  have hs_nB2 : s ∉ Bad₂ := fun h => hs_not (Or.inl (Or.inr h))
  have hs_nT : s ∉ Ties := fun h => hs_not (Or.inr h)
  let t₁ := s - B₁
  let t₂ := s - B₂
  have ht1_Ioo : t₁ ∈ Ioo 0 b₁ := by
    rcases hs_ov with ⟨h1', h2'⟩
    exact ⟨by linarith [le_max_left B₁ B₂], by linarith [min_le_left (B₁ + b₁) (B₂ + b₂)]⟩
  have ht2_Ioo : t₂ ∈ Ioo 0 b₂ := by
    rcases hs_ov with ⟨h1', h2'⟩
    exact ⟨by linarith [le_max_right B₁ B₂], by linarith [min_le_right (B₁ + b₁) (B₂ + b₂)]⟩
  have ht1_G : t₁ ∈ G₁ := by by_contra hnot; exact hs_nB1 ⟨ht1_Ioo, hnot⟩
  have ht2_G : t₂ ∈ G₂ := by by_contra hnot; exact hs_nB2 ⟨ht2_Ioo, hnot⟩
  have hB1_eq : B₁ = -SL.H x (-m₁) := by
    dsimp only [B₁, x₁]; rw [H_shiftZ, add_neg_cancel, SL.H_zero, zero_sub]
  have hB2_eq : B₂ = -SL.H x (-m₂) := by
    dsimp only [B₂, x₂]; rw [H_shiftZ, add_neg_cancel, SL.H_zero, zero_sub]
  have hno1 : ∀ k : ℤ, SL.H x₁ k ≠ -t₁ := fun k hk => hs_nT ⟨k + -m₁, by
    dsimp only [x₁] at hk; rw [H_shiftZ] at hk; linarith⟩
  have hno2 : ∀ k : ℤ, SL.H x₂ k ≠ -t₂ := fun k hk => hs_nT ⟨k + -m₂, by
    dsimp only [x₂] at hk; rw [H_shiftZ] at hk; linarith⟩
  have hDom1 : (x₁, t₁) ∈ valleyDom SL D_min := ⟨hDmin1, ht1_Ioo.1, by
    rw [← ENNReal.ofReal_toReal hb1_fin]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ht1_Ioo.1])).mpr ht1_Ioo.2⟩
  have hDom2 : (x₂, t₂) ∈ valleyDom SL D_min := ⟨hDmin2, ht2_Ioo.1, by
    rw [← ENNReal.ofReal_toReal hb2_fin]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ht2_Ioo.1])).mpr ht2_Ioo.2⟩
  have htp1 := toPeakEnd_lowerPair_eq SL hD_min hr1 hDom1 ht1_G.2.2.1 hno1 ht1_G.2.2.2
  have htp2 := toPeakEnd_lowerPair_eq SL hD_min hr2 hDom2 ht2_G.2.2.1 hno2 ht2_G.2.2.2
  dsimp only at htp1 htp2
  have hsh1 : liftShiftZ (valleyPDate (SL.H x₁) x₁.2.2) x₁ = x := by
    rw [h1.2]; dsimp only [x₁]; rw [liftShiftZ_add, add_neg_cancel, liftShiftZ_zero]
  have hsh2 : liftShiftZ (valleyPDate (SL.H x₂) x₂.2.2) x₂ = x := by
    rw [h2.2]; dsimp only [x₂]; rw [liftShiftZ_add, add_neg_cancel, liftShiftZ_zero]
  have hht1 : SL.H x₁ (valleyPDate (SL.H x₁) x₁.2.2) + t₁ = s := by rw [h1.2]; dsimp only [t₁, B₁]; ring
  have hht2 : SL.H x₂ (valleyPDate (SL.H x₂) x₂.2.2) + t₂ = s := by rw [h2.2]; dsimp only [t₂, B₂]; ring
  have hp_eq : lowerPairMap SL (x₁, t₁) = lowerPairMap SL (x₂, t₂) := by
    have h1' := htp1.2.2.2.2; rw [hsh1, hht1] at h1'
    have h2' := htp2.2.2.2.2; rw [hsh2, hht2] at h2'
    exact h1'.symm.trans h2'
  set p := lowerPairMap SL (x₁, t₁)
  set l₁ := firstDropSide (SL.H x₁) (-1) t₁
  set l₂ := firstDropSide (SL.H x₂) (-1) t₂
  have hl_ne : l₁ ≠ l₂ := by
    intro heq
    have hsub1 := htp1.2.1; rw [h1.2] at hsub1
    have hsub2 := htp2.2.1; rw [h2.2, ← hp_eq] at hsub2
    apply hne; omega
  have hsp1 := lowerPairMap_spec SL hD_min hDom1 ht1_G.2.2.1 hno1; dsimp only at hsp1
  have hsp2 := lowerPairMap_spec SL hD_min hDom2 ht2_G.2.2.1 hno2; dsimp only at hsp2
  rw [← hp_eq] at hsp2
  have hmem_vc : ∀ z : ℕ, 0 < z → z < pairLag (SL.H p.1) p.2 →
      ENNReal.ofReal D_min < valleyRiseAt SL p.1 (z : ℤ) →
      ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal 1 * valleyRiseAt SL p.1 (z : ℤ) →
      z ∈ (Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter (fun w : ℕ =>
        ENNReal.ofReal D_min < valleySmallerRise (SL.H (liftShiftZ (w : ℤ) p.1)) (liftShiftZ (w : ℤ) p.1).2.2 ∧
        ENNReal.ofReal (SL.H p.1 (w : ℤ) - p.2) ≤ ENNReal.ofReal 1 * valleyRiseAt SL p.1 (w : ℤ)) :=
    fun z hz0 hzlt hD_lt hΔ_le => Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hz0, hzlt⟩, hD_lt, hΔ_le⟩
  have h1_mem := hmem_vc l₁ (by dsimp only [l₁]; omega) (by rw [hsp1.2.2.1]; dsimp only [l₁]; omega) hsp1.2.2.2.2.2.2.2.2.1 hsp1.2.2.2.2.2.2.2.2.2
  have h2_mem := hmem_vc l₂ (by dsimp only [l₂]; omega) (by rw [hsp2.2.2.1]; dsimp only [l₂]; omega) hsp2.2.2.2.2.2.2.2.2.1 hsp2.2.2.2.2.2.2.2.2.2
  have hcard2 : 2 ≤ valleyCount SL 1 D_min p := by
    classical
    unfold valleyCount valleyCountPred
    refine (Finset.card_pair hl_ne).symm.trans_le (Finset.card_le_card fun w hw => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simp only [Finset.mem_filter]; exact Finset.mem_filter.mp h1_mem
    · simp only [Finset.mem_filter]; exact Finset.mem_filter.mp h2_mem
  have hN1 : valleyCount SL 1 D_min p = 1 := ht1_G.2.2.2
  omega

/-- `R14` L56: shifting a band-and-bin valley selection `Sel` to its higher peak `P` is
dominated by `SL.ν` restricted to `{ peakPersist ≥ j * (D_band / 8) }`. -/
theorem map_shiftP_band_j_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D_min D_band : ℝ} (hD_min : 0 ≤ D_min) (hD_band : 0 < D_band) {j : ℕ}
    {Sel : Set (LiftState Torus)} (hSel : IsR14BandSelection SL D_min D_band j Sel) :
    Measure.map (fun x => liftShiftZ (valleyPDate (SL.H x) x.2.2) x) (SL.ν.restrict Sel) ≤
      SL.ν.restrict { y | ENNReal.ofReal ((j : ℝ) * (D_band / 8)) ≤ peakPersist (SL.H y) y.2.2 } := by
  refine map_liftShiftZ_le_of_unique SL (measurable_valleyPDate SL) hSel.1
    (measurableSet_le measurable_const (measurable_peakPersist SL))
    (ae_of_all _ fun x m₁ m₂ h1 h2 => valleyP_band_j_unique SL hD_min hD_band hSel h1 h2)
    (ae_of_all _ fun x m ⟨hmS, hmP⟩ => ?_)
  have hpers := valleyP_persist_ge SL hD_min hD_band hSel hmS
  have hsh : liftShiftZ (valleyPDate (SL.H (liftShiftZ (-m) x)) (liftShiftZ (-m) x).2.2) (liftShiftZ (-m) x) = x := by
    rw [hmP, liftShiftZ_add, add_neg_cancel, liftShiftZ_zero]
  rwa [hsh] at hpers

end

end SmallParameterStandardMap.TwoPeak.R18
