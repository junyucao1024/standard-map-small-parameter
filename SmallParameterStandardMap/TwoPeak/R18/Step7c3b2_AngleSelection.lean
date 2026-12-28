module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c3b1_SmallAngleChain

@[expose] public section

/-!
# `R18` Step 7c3b2: Small-Angle Pair Selection, Mass Lower Bound, Shift Variation & Upper Tail

1. `lowerPairMap_of_interior_witness`: inverts `lowerPairMap` from an interior valley witness.
2. `smallAngleSel`, `measurableSet_smallAngleSel`: measurable pair selection for `R12` Exclusion 2
   using the half-open window `((1 - η / 4) * b_z, (1 - η / 6) * b_z]`.
3. `smallAngleSel_mass_ge`: stage-level lower bound on `highPairMeas SL J (smallAngleSel SL a D η)`.
4. `smallAngleSel_peakShiftVar_le`: stage-level peak-shift and level-shift variation via
   `peakShiftVar_le_of_valley_crossings` (`K_thr = 3`).
5. `valley_angle_upper_tendsto_zero`: upper tail `ω_n{ |σ| > exp(ε * b₀) } → 0` (`R12` L135).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Invert `lowerPairMap` from an interior valley witness `z ∈ [1, pairLag)` of a finite pair `p`. -/
lemma lowerPairMap_of_interior_witness {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {p : LiftState Torus × ℝ} (hlag : 2 ≤ pairLag (SL.H p.1) p.2)
    {z : ℕ} (hz1 : 1 ≤ z) (hz_lt : z < pairLag (SL.H p.1) p.2) :
    let q : LiftState Torus × ℝ := (liftShiftZ (z : ℤ) p.1, SL.H p.1 (z : ℤ) - p.2)
    firstDropSide (SL.H q.1) (-1) q.2 = z ∧
    firstDropSide (SL.H q.1) 1 q.2 = pairLag (SL.H p.1) p.2 - z ∧
    lowerPairFinite SL q ∧ lowerPairMap SL q = p := by
  classical
  intro q
  have hfp := isFinitePair_pairLag hlag
  have hH0_lt : SL.H p.1 0 < p.2 := by rw [SL.H_zero]; exact hfp.2.1
  have hHlag_lt : SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ) < p.2 := hfp.2.2.1
  have hfd_L : firstDropSide (SL.H q.1) (-1) q.2 = z := by
    have hex : ∃ n : ℕ, SL.H q.1 ((-1 : ℤ) * ((n + 1 : ℕ) : ℤ)) < -q.2 :=
      ⟨z - 1, by
        dsimp only [q]; rw [H_shiftZ, show (-1 : ℤ) * (((z - 1 + 1 : ℕ) : ℤ)) + (z : ℤ) = 0 by omega]
        linarith⟩
    have hdef : firstDropSide (SL.H q.1) (-1) q.2 = Nat.find hex + 1 := by
      unfold firstDropSide; rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [hdef]
    have hle : Nat.find hex ≤ z - 1 := Nat.find_min' hex (by
      dsimp only [q]; rw [H_shiftZ, show (-1 : ℤ) * (((z - 1 + 1 : ℕ) : ℤ)) + (z : ℤ) = 0 by omega]
      linarith)
    have hge : z - 1 ≤ Nat.find hex := by
      by_contra hlt; push Not at hlt
      have hmh := Nat.find_spec hex
      dsimp only [q] at hmh; rw [H_shiftZ] at hmh
      have hgt := hfp.2.2.2 (z - (Nat.find hex + 1)) (by omega) (by omega)
      have hcast : (-1 : ℤ) * ((Nat.find hex + 1 : ℕ) : ℤ) + (z : ℤ) = ((z - (Nat.find hex + 1) : ℕ) : ℤ) := by omega
      rw [hcast] at hmh; linarith
    omega
  have hfd_R : firstDropSide (SL.H q.1) 1 q.2 = pairLag (SL.H p.1) p.2 - z := by
    have hex : ∃ n : ℕ, SL.H q.1 ((1 : ℤ) * ((n + 1 : ℕ) : ℤ)) < -q.2 :=
      ⟨pairLag (SL.H p.1) p.2 - z - 1, by
        dsimp only [q]; rw [H_shiftZ, show (1 : ℤ) * (((pairLag (SL.H p.1) p.2 - z - 1 + 1 : ℕ) : ℤ)) + (z : ℤ) =
          (pairLag (SL.H p.1) p.2 : ℤ) by omega]
        linarith⟩
    have hdef : firstDropSide (SL.H q.1) 1 q.2 = Nat.find hex + 1 := by
      unfold firstDropSide; rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [hdef]
    have hle : Nat.find hex ≤ pairLag (SL.H p.1) p.2 - z - 1 := Nat.find_min' hex (by
      dsimp only [q]; rw [H_shiftZ, show (1 : ℤ) * (((pairLag (SL.H p.1) p.2 - z - 1 + 1 : ℕ) : ℤ)) + (z : ℤ) =
        (pairLag (SL.H p.1) p.2 : ℤ) by omega]
      linarith)
    have hge : pairLag (SL.H p.1) p.2 - z - 1 ≤ Nat.find hex := by
      by_contra hlt; push Not at hlt
      have hmh := Nat.find_spec hex
      dsimp only [q] at hmh; rw [H_shiftZ] at hmh
      have hgt := hfp.2.2.2 (z + (Nat.find hex + 1)) (by omega) (by omega)
      have hcast : (1 : ℤ) * ((Nat.find hex + 1 : ℕ) : ℤ) + (z : ℤ) = ((z + (Nat.find hex + 1) : ℕ) : ℤ) := by omega
      rw [hcast] at hmh; linarith
    omega
  have hfin : lowerPairFinite SL q := ⟨by rw [hfd_L]; omega, by rw [hfd_R]; omega⟩
  have hmap : lowerPairMap SL q = p := by
    unfold lowerPairMap; dsimp only; rw [hfd_L]
    apply Prod.ext
    · simp only [reroot, q, liftShiftZ_add, neg_add_cancel, liftShiftZ_zero]
    · simp only [reroot, q, H_shiftZ, neg_add_cancel, SL.H_zero]; ring
  exact ⟨hfd_L, hfd_R, hfin, hmap⟩

/-- Pair selection `Sel` for `R12` Exclusion 2: `N_{a, D}(p) = 1` with its unique counted valley
carrying `HasSideShape7a`, `|σ| ≤ exp(-η * b_z)`, and `(1 - η/4) b_z < Δ_z ≤ (1 - η/6) b_z`. -/
def smallAngleSel {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (a D η : ℝ) : Set (LiftState Torus × ℝ) :=
  { p | valleyCount SL a D p = 1 ∧
    ∃ z : ℕ, 1 ≤ z ∧ z < pairLag (SL.H p.1) p.2 ∧
      ENNReal.ofReal D < valleyRiseAt SL p.1 (z : ℤ) ∧
      ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ) ∧
      HasSideShape7a SL (liftShiftZ (z : ℤ) p.1) ∧
      |valleyTransverseDet SL (liftShiftZ (z : ℤ) p.1)| ≤
        Real.exp (-η * (valleyRiseAt SL p.1 (z : ℤ)).toReal) ∧
      (1 - η / 4) * (valleyRiseAt SL p.1 (z : ℤ)).toReal < SL.H p.1 (z : ℤ) - p.2 ∧
      SL.H p.1 (z : ℤ) - p.2 ≤ (1 - η / 6) * (valleyRiseAt SL p.1 (z : ℤ)).toReal }

lemma measurableSet_smallAngleSel {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (a D η : ℝ) :
    MeasurableSet (smallAngleSel SL a D η) := by
  have hEq : smallAngleSel SL a D η = { p | valleyCount SL a D p = 1 } ∩ ⋃ z : ℕ, { p |
      1 ≤ z ∧ z < pairLag (SL.H p.1) p.2 ∧
      ENNReal.ofReal D < valleyRiseAt SL p.1 (z : ℤ) ∧
      ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ) ∧
      HasSideShape7a SL (liftShiftZ (z : ℤ) p.1) ∧
      |valleyTransverseDet SL (liftShiftZ (z : ℤ) p.1)| ≤
        Real.exp (-η * (valleyRiseAt SL p.1 (z : ℤ)).toReal) ∧
      (1 - η / 4) * (valleyRiseAt SL p.1 (z : ℤ)).toReal < SL.H p.1 (z : ℤ) - p.2 ∧
      SL.H p.1 (z : ℤ) - p.2 ≤ (1 - η / 6) * (valleyRiseAt SL p.1 (z : ℤ)).toReal } := by
    ext p; simp [smallAngleSel]
  rw [hEq]
  refine ((measurableSet_singleton 1).preimage (measurable_valleyCount SL a D)).inter
    (MeasurableSet.iUnion fun z => ?_)
  have hm_sh : Measurable fun p : LiftState Torus × ℝ => liftShiftZ (z : ℤ) p.1 :=
    (measurable_liftShiftZ (z : ℤ)).comp measurable_fst
  have hm_r : Measurable fun p : LiftState Torus × ℝ => valleyRiseAt SL p.1 (z : ℤ) :=
    (measurable_valleySmallerRise SL).comp hm_sh
  have hm_rR : Measurable fun p : LiftState Torus × ℝ => (valleyRiseAt SL p.1 (z : ℤ)).toReal :=
    ENNReal.measurable_toReal.comp hm_r
  have hm_Δ : Measurable fun p : LiftState Torus × ℝ => SL.H p.1 (z : ℤ) - p.2 :=
    ((SL.measurable_H (z : ℤ)).comp measurable_fst).sub measurable_snd
  exact (MeasurableSet.const _).inter
    ((measurableSet_lt measurable_const (measurable_pairLag SL)).inter
      ((measurableSet_lt measurable_const hm_r).inter
        ((measurableSet_le (ENNReal.measurable_ofReal.comp hm_Δ) (measurable_const.mul hm_r)).inter
          (((measurableSet_hasSideShape7a SL).preimage hm_sh).inter
            ((measurableSet_le (((measurable_valleyTransverseDet SL).comp hm_sh).abs)
                (Real.measurable_exp.comp (measurable_const.mul hm_rR))).inter
              ((measurableSet_lt (measurable_const.mul hm_rR) hm_Δ).inter
                (measurableSet_le hm_Δ (measurable_const.mul hm_rR))))))))

lemma valleyCount_mono_a {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {a₁ a₂ D : ℝ} (ha : a₁ ≤ a₂)
    (p : LiftState Torus × ℝ) :
    valleyCount SL a₁ D p ≤ valleyCount SL a₂ D p := by
  unfold valleyCount valleyCountPred
  rw [Finset.card_filter, Finset.card_filter]
  refine Finset.sum_le_sum fun z _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ha) bot_le)⟩
  · exact Nat.zero_le _
  · exact le_rfl

/-- Stage-level positive `highPairMeas` mass lower bound for `smallAngleSel`. -/
lemma smallAngleSel_mass_ge {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (hC₂ : 0 < C₂)
    {J D η δ_v L_cap a : ℝ} (hJ : 1 ≤ J) (hJD : J ≤ D)
    (hη_pos : 0 < η) (hη_hi : η < 1 / 20) (hδv_pos : 0 < δ_v) (hL_pos : 0 < L_cap)
    (ha_eq : a = 1 + (η * δ_v) / (100 * L_cap))
    (hω_le : (valleyMeas SL D univ).toReal ≤ L_cap)
    (h7a_lt : (valleyMeas SL D { q | ¬ HasSideShape7a SL q.1 }).toReal < δ_v / 4)
    (h50_lt : (valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (50 * D) }).toReal < δ_v / 4)
    (herr_lt : 2 * (J * (5 + 24 * C₂) / D) + 2 * (highPairMeas SL J { p | valleyCount SL 1 D p = 0 }).toReal < η * δ_v / 400)
    (hσ_ge : δ_v ≤ (valleyMeas SL D { q | |valleyTransverseDet SL q.1| ≤
      Real.exp (-η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) }).toReal) :
    ENNReal.ofReal (η * δ_v / 100) ≤ highPairMeas SL J (smallAngleSel SL a D η) := by
  have ha_gt1 : 1 < a := by
    have hpos : 0 < (η * δ_v) / (100 * L_cap) := by positivity
    linarith [ha_eq]
  have hJ_pos : 0 < J := by linarith
  have hD_pos : 0 < D := by linarith
  have hsat := stage_saturation_bounds SL hC₂ hJ_pos hJD
  have hω_lt_top : valleyMeas SL D univ < ⊤ := by
    have hup := (map_upperPairMap_le_and_total_mass_le SL hC₂ hJ_pos hD_pos).2.2
    have hμ_lt : highPairMeas SL J univ < ⊤ := by
      have hle : highPairMeas SL J univ ≤ pairMeas SL univ := by
        rw [highPairMeas, Measure.restrict_apply_univ, pairMeas, Measure.restrict_apply_univ]
        exact measure_mono fun q hq => hq.1
      exact lt_of_le_of_lt hle (pairMeas_univ_lt_top SL)
    exact lt_of_le_of_lt hup (ENNReal.add_lt_top.mpr ⟨hμ_lt, ENNReal.ofReal_lt_top⟩)
  let P_ang : LiftState Torus → Prop := fun x =>
    HasSideShape7a SL x ∧
    |valleyTransverseDet SL x| ≤ Real.exp (-η * (valleySmallerRise (SL.H x) x.2.2).toReal) ∧
    valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ ∧
    ENNReal.ofReal (50 * D) < valleySmallerRise (SL.H x) x.2.2
  have hPang_m : MeasurableSet { x | P_ang x } :=
    (measurableSet_hasSideShape7a SL).inter
      ((measurableSet_le (measurable_valleyTransverseDet SL).abs
          (Real.measurable_exp.comp (measurable_const.mul (ENNReal.measurable_toReal.comp (measurable_valleySmallerRise SL))))).inter
        (((measurableSet_singleton ⊤).preimage (measurable_valleySmallerRise SL)).compl.inter
          (measurableSet_lt measurable_const (measurable_valleySmallerRise SL))))
  have hPang_mass : δ_v / 2 ≤ (valleyMeas SL D { q | P_ang q.1 }).toReal := by
    have hsub1 : { q : LiftState Torus × ℝ | |valleyTransverseDet SL q.1| ≤
        Real.exp (-η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) } ⊆
        { q | P_ang q.1 } ∪ { q | ¬ HasSideShape7a SL q.1 } ∪
        { q | valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (50 * D) } ∪
        { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } := by
      intro q hq; by_contra hn; simp only [mem_union, P_ang, mem_ofPred_eq, not_or, not_not, not_le] at hn
      exact hn.1.1.1 ⟨hn.1.1.2, hq, hn.2, hn.1.2⟩
    have htop0 : valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } = 0 := by
      have hm0 : SL.ν { x | valleySmallerRise (SL.H x) x.2.2 = ⊤ } = 0 := by
        simpa only [ae_iff, not_ne_iff] using (ae_firstLowerDist_left_pos SL).2
      have h1 : (SL.ν.prod (volume : Measure ℝ)) ({ x | valleySmallerRise (SL.H x) x.2.2 = ⊤ } ×ˢ univ) = 0 := by
        rw [Measure.prod_prod, hm0, zero_mul]
      rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
      exact measure_mono_null (fun q hq => Set.mem_prod.mpr ⟨hq.1, mem_univ _⟩) h1
    have hle1 : valleyMeas SL D { q | |valleyTransverseDet SL q.1| ≤
        Real.exp (-η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) } ≤
        valleyMeas SL D { q | P_ang q.1 } + valleyMeas SL D { q | ¬ HasSideShape7a SL q.1 } +
        valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (50 * D) } := by
      refine (measure_mono hsub1).trans (((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)).trans ?_)
      rw [htop0, add_zero]
    have hf1 : valleyMeas SL D { q | P_ang q.1 } ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    have hf2 : valleyMeas SL D { q | ¬ HasSideShape7a SL q.1 } ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    have hf3 : valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (50 * D) } ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩, hf3⟩) hle1
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hf3, ENNReal.toReal_add hf1 hf2] at ht
    linarith
  let Win : Set (LiftState Torus × ℝ) := { q | P_ang q.1 ∧
    (1 - η / 4) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < q.2 ∧
    q.2 ≤ (1 - η / 6) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal }
  have hWin_m : MeasurableSet Win :=
    (hPang_m.preimage measurable_fst).inter
      ((measurableSet_lt (measurable_const.mul (ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst))) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.mul (ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst)))))
  have hWin_eq : valleyMeas SL D Win = ENNReal.ofReal (η / 12) * valleyMeas SL D { q | P_ang q.1 } := by
    have hP_m : MeasurableSet { q : LiftState Torus × ℝ | P_ang q.1 } := hPang_m.preimage measurable_fst
    simp only [valleyMeas]
    rw [Measure.restrict_apply hWin_m, Measure.restrict_apply hP_m,
      Measure.prod_apply (hWin_m.inter (measurableSet_valleyDom SL D)),
      Measure.prod_apply (hP_m.inter (measurableSet_valleyDom SL D)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    by_cases hx : P_ang x
    · set b₀ : ℝ := (valleySmallerRise (SL.H x) x.2.2).toReal
      have hb_eq : valleySmallerRise (SL.H x) x.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hx.2.2.1).symm
      have hb50 : 50 * D < b₀ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp (hb_eq ▸ hx.2.2.2)
      have hS1 : Prod.mk x ⁻¹' ({ q | P_ang q.1 } ∩ valleyDom SL D) = Ioo 0 b₀ := by
        ext u; simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, valleyDom, mem_Ioo, hx, true_and]
        constructor
        · rintro ⟨_, hu0, hub⟩; exact ⟨hu0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0.le).mp (hb_eq ▸ hub)⟩
        · rintro ⟨hu0, hub⟩
          exact ⟨hb_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith), hu0,
            hb_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hub⟩
      have hS2 : Prod.mk x ⁻¹' (Win ∩ valleyDom SL D) = Ioc ((1 - η / 4) * b₀) ((1 - η / 6) * b₀) := by
        ext u; simp only [mem_preimage, mem_inter_iff, Win, mem_ofPred_eq, valleyDom, mem_Ioc, hx, true_and]
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          have hclo_pos : 0 < (1 - η / 4) * b₀ := by nlinarith
          have hchi_lt : (1 - η / 6) * b₀ < b₀ := by nlinarith
          exact ⟨⟨h1, h2⟩, hb_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith),
            by linarith, hb_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)⟩
      rw [hS1, hS2, Real.volume_Ioo, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have h1 : Prod.mk x ⁻¹' (Win ∩ valleyDom SL D) = ∅ := by ext u; simp [Win, hx]
      have h2 : Prod.mk x ⁻¹' ({ q | P_ang q.1 } ∩ valleyDom SL D) = ∅ := by ext u; simp [hx]
      rw [h1, h2, measure_empty, mul_zero]
  have hWin_mass : η * δ_v / 24 ≤ (valleyMeas SL D Win).toReal := by
    rw [hWin_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; nlinarith [hPang_mass]
  let BadV : Set (LiftState Torus × ℝ) := { q | ¬ lowerPairFinite SL q ∨ valleyCount SL 1 D (lowerPairMap SL q) ≠ 1 }
  let DiffA : Set (LiftState Torus × ℝ) := { p | valleyCount SL a D p ≠ valleyCount SL 1 D p }
  have hDiffA_m : MeasurableSet DiffA :=
    (measurableSet_eq_fun (measurable_valleyCount SL a D) (measurable_valleyCount SL 1 D)).compl
  obtain ⟨_, _, _, hnull_tie⟩ := prod_null_tie_and_inj SL
  have hsub_Sel : Win ∩ valleyDom SL D ⊆ lowerPairMap SL ⁻¹' smallAngleSel SL a D η ∪ BadV ∪
      (lowerPairMap SL ⁻¹' DiffA) ∪ { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } := by
    intro q ⟨hqW, hdom⟩
    by_contra hn
    simp only [mem_union, mem_preimage, BadV, DiffA, mem_ofPred_eq, not_or, not_not, not_exists] at hn
    rcases hn with ⟨⟨⟨hnotSel, ⟨hfin, hN1⟩⟩, hNa_eq⟩, hno⟩
    have hsp := lowerPairMap_spec SL (by linarith) hdom hfin hno; dsimp only at hsp
    apply hnotSel
    refine ⟨hNa_eq.trans hN1, firstDropSide (SL.H q.1) (-1) q.2, hfin.1, by rw [hsp.2.2.1]; omega, ?_⟩
    have hsh_eq : liftShiftZ (firstDropSide (SL.H q.1) (-1) q.2 : ℤ) (lowerPairMap SL q).1 = q.1 := by
      simp only [lowerPairMap, reroot, liftShiftZ_add, add_neg_cancel, liftShiftZ_zero]
    have hΔ_eq : SL.H (lowerPairMap SL q).1 (firstDropSide (SL.H q.1) (-1) q.2 : ℤ) - (lowerPairMap SL q).2 = q.2 := by
      simp only [lowerPairMap, reroot, H_shiftZ, add_neg_cancel, SL.H_zero]; ring
    have hrise_eq : valleyRiseAt SL (lowerPairMap SL q).1 (firstDropSide (SL.H q.1) (-1) q.2 : ℤ) =
        valleySmallerRise (SL.H q.1) q.1.2.2 := by unfold valleyRiseAt; rw [hsh_eq]
    rw [hsh_eq, hΔ_eq, hrise_eq]
    refine ⟨hdom.1, ?_, hqW.1.1, hqW.1.2.1, hqW.2.1, hqW.2.2⟩
    exact hdom.2.2.le.trans (by
      have h1 : (1 : ℝ≥0∞) * valleySmallerRise (SL.H q.1) q.1.2.2 ≤
          ENNReal.ofReal a * valleySmallerRise (SL.H q.1) q.1.2.2 :=
        mul_le_mul_of_nonneg_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ha_gt1.le) bot_le
      rwa [one_mul] at h1)
  have hDiffA_le : (highPairMeas SL J DiffA).toReal ≤ η * δ_v / 100 := by
    have h1 : highPairMeas SL J DiffA ≤ pairMeas SL DiffA := by
      exact highPairMeas_le_pairMeas SL J DiffA
    have hmarkov : pairMeas SL DiffA ≤ ∫⁻ p, ((valleyCount SL a D p - valleyCount SL 1 D p : ℕ) : ℝ≥0∞) ∂(pairMeas SL) := by
      have hm := mul_meas_ge_le_lintegral₀ (μ := pairMeas SL)
        ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
          ((measurable_valleyCount SL a D).sub (measurable_valleyCount SL 1 D))).aemeasurable 1
      rw [one_mul] at hm
      refine (measure_mono fun p hp => ?_).trans hm
      have hmono : valleyCount SL 1 D p ≤ valleyCount SL a D p := valleyCount_mono_a SL ha_gt1.le p
      have hpos : 1 ≤ valleyCount SL a D p - valleyCount SL 1 D p := by
        change valleyCount SL a D p ≠ valleyCount SL 1 D p at hp; omega
      change (1 : ℝ≥0∞) ≤ ((valleyCount SL a D p - valleyCount SL 1 D p : ℕ) : ℝ≥0∞)
      exact_mod_cast hpos
    have hdiff := lintegral_valleyCount_diff_le SL (P_val := fun x => ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2)
      (measurableSet_lt measurable_const (measurable_valleySmallerRise SL)) zero_le_one ha_gt1.le
    have hint_eq : ∫⁻ x in { x | ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 },
        valleySmallerRise (SL.H x) x.2.2 ∂SL.ν = valleyMeas SL D univ := by
      rw [valleyMeas, Measure.restrict_apply_univ, Measure.prod_apply (measurableSet_valleyDom SL D),
        ← lintegral_indicator (measurableSet_lt measurable_const (measurable_valleySmallerRise SL))]
      refine lintegral_congr_ae ((ae_firstLowerDist_left_pos SL).2.mono fun x hxfin => ?_)
      by_cases hx : ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2
      · rw [Set.indicator_of_mem (show x ∈ { x | ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 } from hx)]
        set b₀ : ℝ := (valleySmallerRise (SL.H x) x.2.2).toReal
        have hb_eq : valleySmallerRise (SL.H x) x.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hxfin).symm
        have hS : Prod.mk x ⁻¹' valleyDom SL D = Ioo 0 b₀ := by
          ext u; simp only [mem_preimage, valleyDom, mem_Ioo]
          constructor
          · rintro ⟨_, hu0, hub⟩; exact ⟨hu0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0.le).mp (hb_eq ▸ hub)⟩
          · rintro ⟨hu0, hub⟩; exact ⟨hx, hu0, hb_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hub⟩
        dsimp only; rw [hS, Real.volume_Ioo, sub_zero, hb_eq]
      · rw [Set.indicator_of_notMem (show x ∉ { x | ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 } from hx)]
        have hS : Prod.mk x ⁻¹' valleyDom SL D = ∅ := by ext u; simp only [mem_preimage, valleyDom, mem_empty_iff_false, iff_false]; exact fun h => hx h.1
        dsimp only; rw [hS, measure_empty]
    have hω_ofReal : valleyMeas SL D univ ≤ ENNReal.ofReal L_cap := by
      rw [← ENNReal.ofReal_toReal hω_lt_top.ne]; exact ENNReal.ofReal_le_ofReal hω_le
    have htot_le : highPairMeas SL J DiffA ≤ ENNReal.ofReal (η * δ_v / 100) := by
      refine (h1.trans (hmarkov.trans hdiff)).trans ?_
      rw [hint_eq]
      refine (mul_le_mul_of_nonneg_left hω_ofReal bot_le).trans ?_
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr ha_gt1.le)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [ha_eq]; field_simp [hL_pos.ne']; ring
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_le).trans (by rw [ENNReal.toReal_ofReal (by positivity)])
  have htie0 : valleyMeas SL D { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } = 0 := by
    rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
    exact measure_mono_null inter_subset_left hnull_tie
  have hWin_le : valleyMeas SL D Win ≤ valleyMeas SL D (lowerPairMap SL ⁻¹' smallAngleSel SL a D η) +
      valleyMeas SL D BadV + valleyMeas SL D (lowerPairMap SL ⁻¹' DiffA) := by
    have h1 : valleyMeas SL D Win ≤ valleyMeas SL D (lowerPairMap SL ⁻¹' smallAngleSel SL a D η ∪ BadV ∪
        (lowerPairMap SL ⁻¹' DiffA) ∪ { q | ∃ t : ℤ, SL.H q.1 t = -q.2 }) := by
      rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D),
        Measure.restrict_apply' (measurableSet_valleyDom SL D)]
      exact measure_mono fun q hq => ⟨hsub_Sel hq, hq.2⟩
    refine h1.trans (((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)).trans ?_)
    rw [htie0, add_zero]
  have hf1 : valleyMeas SL D (lowerPairMap SL ⁻¹' smallAngleSel SL a D η) ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
  have hf2 : valleyMeas SL D BadV ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
  have hf3 : valleyMeas SL D (lowerPairMap SL ⁻¹' DiffA) ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
  have hW_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩, hf3⟩) hWin_le
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hf3, ENNReal.toReal_add hf1 hf2] at hW_real
  have hTV_Sel := (abs_le.mp (hsat.2.2.2.2.1 (smallAngleSel SL a D η) (measurableSet_smallAngleSel SL a D η)).1).2
  have hTV_Diff := (abs_le.mp (hsat.2.2.2.2.1 DiffA hDiffA_m).1).2
  have hBadV_le : (valleyMeas SL D BadV).toReal ≤ 3 * (J * (5 + 24 * C₂) / D) + 3 * (highPairMeas SL J { q | valleyCount SL 1 D q = 0 }).toReal := hsat.2.2.2.1
  have hηδ : 0 < η * δ_v := mul_pos hη_pos hδv_pos
  have hμ_ge : η * δ_v / 100 ≤ (highPairMeas SL J (smallAngleSel SL a D η)).toReal := by
    linarith only [hWin_mass, hW_real, hTV_Sel, hTV_Diff, hBadV_le, hDiffA_le, herr_lt, hηδ]
  have hμ_ne_top : highPairMeas SL J (smallAngleSel SL a D η) ≠ ⊤ := by
    have hle : highPairMeas SL J (smallAngleSel SL a D η) ≤ pairMeas SL univ := by
      exact (highPairMeas_le_pairMeas SL J _).trans (measure_mono (subset_univ _))
    exact (lt_of_le_of_lt hle (pairMeas_univ_lt_top SL)).ne
  rw [← ENNReal.ofReal_toReal hμ_ne_top]; exact ENNReal.ofReal_le_ofReal hμ_ge

private lemma valleyCount_eq_card_classical {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (a D : ℝ) (p : LiftState Torus × ℝ) :
    valleyCount SL a D p = ((Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter
      (fun z : ℕ => ENNReal.ofReal D < valleyRiseAt SL p.1 (z : ℤ) ∧
        ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ))).card := by
  unfold valleyCount valleyCountPred
  rw [Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold valleyRiseAt; split_ifs <;> tauto

private lemma valleyCount_exists_other {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {a D : ℝ} {p : LiftState Torus × ℝ}
    {z : ℕ} (hz1 : 1 ≤ z) (hz_lt : z < pairLag (SL.H p.1) p.2)
    (hzD : ENNReal.ofReal D < valleyRiseAt SL p.1 (z : ℤ))
    (hza : ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ))
    (hne1 : valleyCount SL a D p ≠ 1) :
    ∃ w : ℕ, 1 ≤ w ∧ w < pairLag (SL.H p.1) p.2 ∧ w ≠ z ∧
      ENNReal.ofReal D < valleyRiseAt SL p.1 (w : ℤ) ∧
      ENNReal.ofReal (SL.H p.1 (w : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (w : ℤ) := by
  rw [valleyCount_eq_card_classical] at hne1
  set S := (Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter
    (fun z : ℕ => ENNReal.ofReal D < valleyRiseAt SL p.1 (z : ℤ) ∧
      ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ))
  have hz_mem : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hz_lt⟩, hzD, hza⟩
  have hgt1 : 1 < S.card := by have := Finset.card_pos.mpr ⟨z, hz_mem⟩; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Finset.exists_mem_ne hgt1 z
  obtain ⟨hw_ioo, hwD, hwa⟩ := Finset.mem_filter.mp hw_mem
  obtain ⟨hw0, hw_lt⟩ := Finset.mem_Ioo.mp hw_ioo
  exact ⟨w, by omega, hw_lt, hw_ne, hwD, hwa⟩

private lemma valleyCount_eq_one_contradict {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {a D : ℝ} {p : LiftState Torus × ℝ}
    (heq1 : valleyCount SL a D p = 1) {z₁ z₂ : ℕ} (hne : z₁ ≠ z₂)
    (h1 : 1 ≤ z₁ ∧ z₁ < pairLag (SL.H p.1) p.2 ∧ ENNReal.ofReal D < valleyRiseAt SL p.1 (z₁ : ℤ) ∧
      ENNReal.ofReal (SL.H p.1 (z₁ : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z₁ : ℤ))
    (h2 : 1 ≤ z₂ ∧ z₂ < pairLag (SL.H p.1) p.2 ∧ ENNReal.ofReal D < valleyRiseAt SL p.1 (z₂ : ℤ) ∧
      ENNReal.ofReal (SL.H p.1 (z₂ : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z₂ : ℤ)) :
    False := by
  rw [valleyCount_eq_card_classical] at heq1
  set S := (Finset.Ioo 0 (pairLag (SL.H p.1) p.2)).filter
    (fun z : ℕ => ENNReal.ofReal D < valleyRiseAt SL p.1 (z : ℤ) ∧
      ENNReal.ofReal (SL.H p.1 (z : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (z : ℤ))
  have hm1 : z₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, h1.2.1⟩, h1.2.2⟩
  have hm2 : z₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, h2.2.1⟩, h2.2.2⟩
  have h2le : 2 ≤ S.card := by
    have hsub : ({z₁, z₂} : Finset ℕ) ⊆ S := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
    calc 2 = ({z₁, z₂} : Finset ℕ).card := (Finset.card_pair hne).symm
      _ ≤ S.card := Finset.card_le_card hsub
  omega

/-- Stage-level peak-shift and level-shift variation for `smallAngleSel` (`K_thr = 3`). -/
lemma smallAngleSel_peakShiftVar_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (hC₂ : 0 < C₂)
    {J D a η r : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) (ha : 1 < a) (hr : 0 ≤ r) :
    let Sel := smallAngleSel SL a D η
    let bound : ℝ := (4 / J + 1 / min J D + (3 : ℝ) / D) * (r * (5 + 24 * C₂))
    (SL.ν.prod (volume : Measure ℝ)
      (symmDiff ((fun q : LiftState Torus × ℝ => (q.1, q.2 + r)) ⁻¹' selPeakSet SL J Sel)
        (selPeakSet SL J Sel))).toReal ≤ bound ∧
    (highPairMeas SL J (symmDiff Sel (peakLevelShift SL r ⁻¹' Sel))).toReal ≤ bound := by
  let c_lo : ℝ := 1 - η / 4
  let c_hi : ℝ := 1 - η / 6
  have h1 := peakShiftVar_le_of_valley_crossings SL hC₂ hJ hD (measurableSet_smallAngleSel SL a D η)
    (K_thr := 3) (c_thr := ![a, c_lo, c_hi]) ?_ hr
  · simpa only [Nat.cast_ofNat] using h1
  · intro x H r' hr_inj hnoH hnoHr hr' hJH hHr p p' hdiff
    have hsp' := fromPeakEnd_spec SL (q := (x, H + r')) hr_inj hnoHr (by linarith) hHr
    have hsp := fromPeakEnd_spec SL (q := (x, H)) hr_inj hnoH (by linarith)
      ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hHr)
    dsimp only at hsp' hsp
    set pk' := pairPeakIdx (SL.H p'.1) p'.1.2.2 p'.2
    set pk := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
    have hlag_eq : pairLag (SL.H p.1) p.2 = firstDropSide (SL.H x) (-1) H + firstDropSide (SL.H x) 1 H :=
      (pairLag_eq_iff (by have := hsp.1; have := hsp.2.1; omega)).mpr hsp.2.2.1
    have hlag_ge2 : 2 ≤ pairLag (SL.H p.1) p.2 := by rw [hlag_eq]; have := hsp.1; have := hsp.2.1; omega
    have hlag'_eq : pairLag (SL.H p'.1) p'.2 = firstDropSide (SL.H x) (-1) (H + r') + firstDropSide (SL.H x) 1 (H + r') :=
      (pairLag_eq_iff (by have := hsp'.1; have := hsp'.2.1; omega)).mpr hsp'.2.2.1
    have hmono_fds : ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
        firstDropSide (SL.H x) dir H ≤ firstDropSide (SL.H x) dir (H + r') := fun dir hdir => by
      have hlt_per' : ENNReal.ofReal (H + r') < peakPersistSide (SL.H x) x.2.2 dir :=
        lt_of_lt_of_le hHr (by rcases hdir with rfl | rfl; exact min_le_left _ _; exact min_le_right _ _)
      have hlt_per : ENNReal.ofReal H < peakPersistSide (SL.H x) x.2.2 dir :=
        (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hlt_per'
      have hf' := firstDropSide_lt_peakPersist (by linarith) hlt_per'
      have hf := firstDropSide_lt_peakPersist (by linarith) hlt_per
      by_contra hgt; push Not at hgt
      have h1 := hf.2.2.1 (firstDropSide (SL.H x) dir (H + r')) hf'.1 hgt; linarith [hf'.2.1]
    have hpk_le_pk' : pk ≤ pk' := by rw [hsp.2.2.2.1, hsp'.2.2.2.1]; exact hmono_fds (-1) (Or.inl rfl)
    have hrt_le_rt' : pairLag (SL.H p.1) p.2 - pk ≤ pairLag (SL.H p'.1) p'.2 - pk' := by
      rw [hlag_eq, hlag'_eq, hsp.2.2.2.1, hsp'.2.2.2.1]; have := hmono_fds 1 (Or.inr rfl); omega
    have hrel_shift : ∀ (z t : ℕ), (t : ℤ) - (pk : ℤ) = (z : ℤ) - (pk' : ℤ) →
        liftShiftZ (z : ℤ) p'.1 = liftShiftZ (t : ℤ) p.1 ∧
        SL.H p'.1 (z : ℤ) - p'.2 = SL.H p.1 (t : ℤ) - p.2 + r' := fun z t hzt => by
      have hx' : liftShiftZ (pk' : ℤ) p'.1 = x := by have := congrArg Prod.fst hsp'.2.2.2.2.2; simpa [toPeakEnd, pk'] using this
      have hx : liftShiftZ (pk : ℤ) p.1 = x := by have := congrArg Prod.fst hsp.2.2.2.2.2; simpa [toPeakEnd, pk] using this
      have hΔ' : SL.H p'.1 (pk' : ℤ) - p'.2 = H + r' := by have := congrArg Prod.snd hsp'.2.2.2.2.2; simpa [toPeakEnd, pk'] using this
      have hΔ : SL.H p.1 (pk : ℤ) - p.2 = H := by have := congrArg Prod.snd hsp.2.2.2.2.2; simpa [toPeakEnd, pk] using this
      have hls : liftShiftZ (z : ℤ) p'.1 = liftShiftZ (t : ℤ) p.1 := by
        have h1 : liftShiftZ ((z : ℤ) - (pk' : ℤ)) x = liftShiftZ (z : ℤ) p'.1 := by rw [← hx', liftShiftZ_add]; congr 1; ring
        have h2 : liftShiftZ ((t : ℤ) - (pk : ℤ)) x = liftShiftZ (t : ℤ) p.1 := by rw [← hx, liftShiftZ_add]; congr 1; ring
        rw [← h1, ← h2, hzt]
      have hH : SL.H (liftShiftZ (pk' : ℤ) p'.1) ((z : ℤ) - (pk' : ℤ)) = SL.H (liftShiftZ (pk : ℤ) p.1) ((t : ℤ) - (pk : ℤ)) := by
        rw [hx', hx, hzt]
      rw [H_shiftZ, H_shiftZ, sub_add_cancel, sub_add_cancel] at hH
      exact ⟨hls, by linarith⟩
    have hdrop_a : ∀ t : ℕ, 1 ≤ t → t < pairLag (SL.H p.1) p.2 →
        ENNReal.ofReal D < valleyRiseAt SL p.1 (t : ℤ) →
        ENNReal.ofReal (SL.H p.1 (t : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (t : ℤ) →
        ¬ (ENNReal.ofReal (SL.H p'.1 ((t + (pk' - pk) : ℕ) : ℤ) - p'.2) ≤
            ENNReal.ofReal a * valleyRiseAt SL p'.1 ((t + (pk' - pk) : ℕ) : ℤ)) →
        ∃ (i : Fin 3) (z : ℕ), 1 ≤ z ∧ z < pairLag (SL.H p.1) p.2 ∧
          ENNReal.ofReal D < valleyRiseAt SL p.1 (z : ℤ) ∧
          (![a, c_lo, c_hi] : Fin 3 → ℝ) i * (valleyRiseAt SL p.1 (z : ℤ)).toReal - r' < SL.H p.1 (z : ℤ) - p.2 ∧
          SL.H p.1 (z : ℤ) - p.2 ≤ (![a, c_lo, c_hi] : Fin 3 → ℝ) i * (valleyRiseAt SL p.1 (z : ℤ)).toReal := by
      intro t ht1 htlt htD hta hnot'
      obtain ⟨hls, hΔeq⟩ := hrel_shift (t + (pk' - pk)) t (by omega)
      have hrise : valleyRiseAt SL p'.1 ((t + (pk' - pk) : ℕ) : ℤ) = valleyRiseAt SL p.1 (t : ℤ) := by unfold valleyRiseAt; rw [hls]
      rw [hrise, hΔeq, not_le] at hnot'
      have hb_fin : valleyRiseAt SL p.1 (t : ℤ) ≠ ⊤ := fun htop => by
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne'] at hnot'; exact not_top_lt hnot'
      set bt : ℝ := (valleyRiseAt SL p.1 (t : ℤ)).toReal
      have hbt_eq : valleyRiseAt SL p.1 (t : ℤ) = ENNReal.ofReal bt := (ENNReal.ofReal_toReal hb_fin).symm
      have hΔpos : 0 < SL.H p.1 (t : ℤ) - p.2 := sub_pos.mpr ((isFinitePair_pairLag hlag_ge2).2.2.2 t ht1 htlt)
      rw [hbt_eq, ← ENNReal.ofReal_mul (by linarith)] at hta hnot'
      have hhi := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) ENNReal.toReal_nonneg)).mp hta
      have hlo := (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < SL.H p.1 (t : ℤ) - p.2 + r')).mp hnot'
      exact ⟨0, t, ht1, htlt, htD, by change a * bt - r' < _; linarith, by change _ ≤ a * bt; exact hhi⟩
    by_cases hpS : p ∈ smallAngleSel SL a D η
    · have hp'not : p' ∉ smallAngleSel SL a D η := hdiff.mp hpS
      obtain ⟨hNa_p, t, ht1, htlt, htD, hta, ht7a, htσ, htlo, hthi⟩ := hpS
      let z' : ℕ := t + (pk' - pk)
      have hz'1 : 1 ≤ z' := by omega
      have hz'lt : z' < pairLag (SL.H p'.1) p'.2 := by omega
      obtain ⟨hls, hΔeq⟩ := hrel_shift z' t (by omega)
      have hrise : valleyRiseAt SL p'.1 (z' : ℤ) = valleyRiseAt SL p.1 (t : ℤ) := by unfold valleyRiseAt; rw [hls]
      by_cases hz'a : ENNReal.ofReal (SL.H p'.1 (z' : ℤ) - p'.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p'.1 (z' : ℤ)
      · by_cases hNa_p' : valleyCount SL a D p' = 1
        · have hnot_hi : ¬ (SL.H p'.1 (z' : ℤ) - p'.2 ≤ c_hi * (valleyRiseAt SL p'.1 (z' : ℤ)).toReal) := fun hhi' =>
            hp'not ⟨hNa_p', z', hz'1, hz'lt, hrise ▸ htD, hz'a, hls ▸ ht7a, hls ▸ hrise ▸ htσ,
              by rw [hrise, hΔeq]; linarith, hhi'⟩
          rw [hrise, hΔeq, not_le] at hnot_hi
          exact Or.inr ⟨2, t, ht1, htlt, htD, by change c_hi * _ - r' < _; linarith, by change _ ≤ c_hi * _; exact hthi⟩
        · obtain ⟨z2, hz2_1, hz2_lt, hz2_ne, hz2D, hz2a⟩ :=
            valleyCount_exists_other SL hz'1 hz'lt (hrise ▸ htD) hz'a hNa_p'
          left; refine ⟨z2, hz2_1, hz2_lt, hz2D, ?_⟩
          rintro ⟨t2, ht2_1, ht2_lt, hzt2⟩
          obtain ⟨hls2, hΔ2⟩ := hrel_shift z2 t2 hzt2
          have hrise2 : valleyRiseAt SL p.1 (t2 : ℤ) = valleyRiseAt SL p'.1 (z2 : ℤ) := by unfold valleyRiseAt; rw [hls2]
          exact valleyCount_eq_one_contradict SL hNa_p (show t ≠ t2 by intro heq; apply hz2_ne; dsimp only [z']; omega)
            ⟨ht1, htlt, htD, hta⟩
            ⟨ht2_1, ht2_lt, hrise2 ▸ hz2D, hrise2 ▸ (ENNReal.ofReal_le_ofReal (by linarith)).trans hz2a⟩
      · exact Or.inr (hdrop_a t ht1 htlt htD hta hz'a)
    · have hp'S : p' ∈ smallAngleSel SL a D η := by by_contra hno; exact hpS (hdiff.mpr hno)
      obtain ⟨hNa_p', z', hz'1, hz'lt, hz'D, hz'a, hz'7a, hz'σ, hz'lo, hz'hi⟩ := hp'S
      by_cases hex_t : ∃ t : ℕ, 1 ≤ t ∧ t < pairLag (SL.H p.1) p.2 ∧ (t : ℤ) - (pk : ℤ) = (z' : ℤ) - (pk' : ℤ)
      · obtain ⟨t, ht1, htlt, hzt⟩ := hex_t
        obtain ⟨hls, hΔeq⟩ := hrel_shift z' t hzt
        have hrise : valleyRiseAt SL p.1 (t : ℤ) = valleyRiseAt SL p'.1 (z' : ℤ) := by unfold valleyRiseAt; rw [hls]
        have hta : ENNReal.ofReal (SL.H p.1 (t : ℤ) - p.2) ≤ ENNReal.ofReal a * valleyRiseAt SL p.1 (t : ℤ) :=
          hrise ▸ (ENNReal.ofReal_le_ofReal (by linarith)).trans hz'a
        by_cases hNa_p : valleyCount SL a D p = 1
        · have hnot_lo : ¬ (c_lo * (valleyRiseAt SL p.1 (t : ℤ)).toReal < SL.H p.1 (t : ℤ) - p.2) := fun hlo' =>
            hpS ⟨hNa_p, t, ht1, htlt, hrise ▸ hz'D, hta, hls ▸ hz'7a, hls ▸ hrise ▸ hz'σ, hlo', by rw [hrise]; linarith⟩
          rw [not_lt] at hnot_lo
          exact Or.inr ⟨1, t, ht1, htlt, hrise ▸ hz'D, by change c_lo * _ - r' < _; rw [hrise]; dsimp only [c_lo]; linarith, by change _ ≤ c_lo * _; exact hnot_lo⟩
        · obtain ⟨t2, ht2_1, ht2_lt, ht2_ne, ht2D, ht2a⟩ :=
            valleyCount_exists_other SL ht1 htlt (hrise ▸ hz'D) hta hNa_p
          refine Or.inr (hdrop_a t2 ht2_1 ht2_lt ht2D ht2a fun hcnt2 => ?_)
          let z2 : ℕ := t2 + (pk' - pk)
          obtain ⟨hls2, _⟩ := hrel_shift z2 t2 (by dsimp only [z2]; omega)
          have hrise2 : valleyRiseAt SL p'.1 (z2 : ℤ) = valleyRiseAt SL p.1 (t2 : ℤ) := by unfold valleyRiseAt; rw [hls2]
          exact valleyCount_eq_one_contradict SL hNa_p' (show z' ≠ z2 by dsimp only [z2]; omega)
            ⟨hz'1, hz'lt, hz'D, hz'a⟩ ⟨by omega, by omega, hrise2 ▸ ht2D, hcnt2⟩
      · exact Or.inl ⟨z', hz'1, hz'lt, hz'D, hex_t⟩

/-- Upper tail of `|σ|` vanishes (`R12` L135): `ω_n{ |σ| > exp(ε * b₀) } → 0` for every `ε > 0`. -/
theorem valley_angle_upper_tendsto_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hC₂ : 0 < L.C₂) (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n)))
    {R_cap : ℕ → ℝ} (S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap)
    (hRP : RegularProfilesProp) (hVLR : VariableLabelRigidityProp)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
      { q | Real.exp (ε * (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) <
        |valleyTransverseDet (L.SL (S.sub' n)) q.1| }).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hsat_lim := saturation_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  obtain ⟨C_B, _, _, hCB6, _, _, _, hbase_unif⟩ :=
    exists_uniform_baseGoodPair (F := F) (M₀ := M₀) (M_area := M_area) (C₁ := L.C₁)
      hC₂ (W_const := 2) (m_min := 2) (ε := δ / 4) (by norm_num) le_rfl (by positivity)
  let C_T : ℝ := unifTriConst F M₀ M_area L.C₁ L.C₂ C_B
  have hCT2 : 2 ≤ C_T := unifTriConst_ge_two F M₀ M_area L.C₁ L.C₂ C_B
  let B_up : ℝ := max 1 (polyExpThresh (2 * C_T ^ 2) (2 * C_T) ε)
  have hJD_ev : ∀ᶠ n in atTop, 0 < S.J_seq n ∧ S.J_seq n ≤ S.D_seq n ∧ B_up ≤ S.D_seq n := by
    filter_upwards [S.tendsto_J.eventually_gt_atTop 0, S.tendsto_D.eventually_ge_atTop B_up,
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp S.tendsto_J_div_D 1 zero_lt_one)] with n hJ hDB hdiv
    have hD : 0 < S.D_seq n := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hDB
    rw [Real.dist_eq, sub_zero] at hdiv
    exact ⟨hJ, ((div_lt_one hD).mp (abs_lt.mp hdiv).2).le, hDB⟩
  have herr_ev : ∀ᶠ n in atTop,
      2 * (S.J_seq n * (5 + 24 * L.C₂) / S.D_seq n) +
      2 * (highPairMeas (L.SL (S.sub' n)) (S.J_seq n)
        { p | valleyCount (L.SL (S.sub' n)) 1 (S.D_seq n) p = 0 }).toReal < δ / 8 := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hsat_lim.1 (δ / 8) (by positivity))] with n h
    rw [Real.dist_eq, sub_zero] at h; exact (abs_lt.mp h).2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hJD_ev.and herr_ev)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨hJ, hJD, hDB⟩, herr_lt⟩ := hN n hn
  have hD : 0 < S.D_seq n := lt_of_lt_of_le hJ hJD
  set SL := L.SL (S.sub' n)
  set D := S.D_seq n
  obtain ⟨_, B_torus, hBm, hB0_prob, _, _, _⟩ := exists_globalBadTorus (SD_all (S.sub' n))
  obtain ⟨GoodDisk, hGDm, _, _, hGDprob⟩ := hbase_unif (SD_all (S.sub' n)) SL hBm hB0_prob
  have hsat := stage_saturation_bounds SL hC₂ hJ hJD
  let BadV : Set (LiftState Torus × ℝ) := { q | ¬ lowerPairFinite SL q ∨ valleyCount SL 1 D (lowerPairMap SL q) ≠ 1 }
  let BadB : Set (LiftState Torus × ℝ) := lowerPairMap SL ⁻¹' (BaseGoodPairSet (SD_all (S.sub' n)) SL B_torus GoodDisk C_B)ᶜ
  obtain ⟨_, hnull_inj, _, hnull_tie⟩ := prod_null_tie_and_inj SL
  let BadNull : Set (LiftState Torus × ℝ) :=
    { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∪ { q | ¬ Function.Injective q.1.2.2 } ∪ { q | ∃ t : ℤ, SL.H q.1 t = -q.2 }
  have hsub : { q | Real.exp (ε * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) < |valleyTransverseDet SL q.1| } ∩
      valleyDom SL D ⊆ BadV ∪ BadB ∪ BadNull := by
    intro q ⟨hgt, hdom⟩
    by_contra hnone
    simp only [mem_union, BadV, BadB, BadNull, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_or, not_not, not_exists] at hnone
    rcases hnone with ⟨⟨⟨hfin, hN1⟩, hgood⟩, ⟨hfin_b, hrinj⟩, hno⟩
    have hbd := valleyTransverseDet_poly_bound SL hCB6 hD.le hdom hrinj hfin_b hfin hno hN1 hgood
    dsimp only at hbd
    have hb_ge : polyExpThresh (2 * C_T ^ 2) (2 * C_T) ε ≤ (valleySmallerRise (SL.H q.1) q.1.2.2).toReal := by
      have h1 : D < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal := by
        have hb_eq : valleySmallerRise (SL.H q.1) q.1.2.2 = ENNReal.ofReal (valleySmallerRise (SL.H q.1) q.1.2.2).toReal :=
          (ENNReal.ofReal_toReal hfin_b).symm
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD.le).mp (hb_eq ▸ hdom.1)
      exact ((le_max_right _ _).trans hDB).trans h1.le
    have hpe := poly_le_exp_of_ge (A := 2 * C_T ^ 2) (P := 2 * C_T) (c := ε) (by positivity) (by positivity) hε hb_ge
    have hbd' : |valleyTransverseDet SL q.1| ≤ 2 * C_T ^ 2 * (2 + (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ^ (2 * C_T) := hbd
    have hgt' : Real.exp (ε * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) < |valleyTransverseDet SL q.1| := hgt
    linarith only [hbd', hpe, hgt']
  have hω_lt_top : valleyMeas SL D univ < ⊤ := by
    have hup := (map_upperPairMap_le_and_total_mass_le SL hC₂ hJ hD).2.2
    have hμ_lt : highPairMeas SL (S.J_seq n) univ < ⊤ := by
      have hle : highPairMeas SL (S.J_seq n) univ ≤ pairMeas SL univ := by
        rw [highPairMeas, Measure.restrict_apply_univ, pairMeas, Measure.restrict_apply_univ]
        exact measure_mono fun q hq => hq.1
      exact lt_of_le_of_lt hle (pairMeas_univ_lt_top SL)
    exact lt_of_le_of_lt hup (ENNReal.add_lt_top.mpr ⟨hμ_lt, ENNReal.ofReal_lt_top⟩)
  have hNull0 : valleyMeas SL D BadNull = 0 := by
    have htop0 : (SL.ν.prod (volume : Measure ℝ)) ({ q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∩ valleyDom SL D) = 0 := by
      have hm0 : SL.ν { x | valleySmallerRise (SL.H x) x.2.2 = ⊤ } = 0 := by
        simpa only [ae_iff, not_ne_iff] using (ae_firstLowerDist_left_pos SL).2
      have h1 : (SL.ν.prod (volume : Measure ℝ)) (({ x | valleySmallerRise (SL.H x) x.2.2 = ⊤ } ×ˢ univ)) = 0 := by
        rw [Measure.prod_prod, hm0, zero_mul]
      exact measure_mono_null (fun q hq => Set.mem_prod.mpr ⟨hq.1, mem_univ _⟩) h1
    rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
    have hsubN : BadNull ∩ valleyDom SL D ⊆ ({ q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∩ valleyDom SL D) ∪
        { q | ¬ Function.Injective q.1.2.2 } ∪ { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } := by
      rintro q ⟨(h1 | h2) | h3, hd⟩
      · exact Or.inl (Or.inl ⟨h1, hd⟩)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    exact measure_mono_null hsubN (measure_union_null (measure_union_null htop0 hnull_inj) hnull_tie)
  have hle_sum : valleyMeas SL D { q | Real.exp (ε * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) <
      |valleyTransverseDet SL q.1| } ≤ valleyMeas SL D BadV + valleyMeas SL D BadB := by
    have h1 : valleyMeas SL D { q | Real.exp (ε * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) <
        |valleyTransverseDet SL q.1| } ≤ valleyMeas SL D (BadV ∪ BadB ∪ BadNull) := by
      rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D),
        Measure.restrict_apply' (measurableSet_valleyDom SL D)]
      exact measure_mono fun q hq => ⟨hsub hq, hq.2⟩
    refine h1.trans (((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans ?_)
    rw [hNull0, add_zero]
  have hf1 : valleyMeas SL D BadV ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
  have hf2 : valleyMeas SL D BadB ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
  have htot := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hle_sum
  rw [ENNReal.toReal_add hf1 hf2] at htot
  have hBadB_le : (valleyMeas SL D BadB).toReal ≤ δ / 4 +
      (2 * (S.J_seq n * (5 + 24 * L.C₂) / D) +
       2 * (highPairMeas SL (S.J_seq n) { p | valleyCount SL 1 D p = 0 }).toReal) := by
    have hTV := (hsat.2.2.2.2.1 _ (measurableSet_baseGoodPairSet (SD_all (S.sub' n)) SL hBm hGDm C_B).compl).1
    have hμ_le : (highPairMeas SL (S.J_seq n) (BaseGoodPairSet (SD_all (S.sub' n)) SL B_torus GoodDisk C_B)ᶜ).toReal ≤ δ / 4 := by
      have h1 : highPairMeas SL (S.J_seq n) (BaseGoodPairSet (SD_all (S.sub' n)) SL B_torus GoodDisk C_B)ᶜ ≤
          pairMeas SL (BaseGoodPairSet (SD_all (S.sub' n)) SL B_torus GoodDisk C_B)ᶜ := by
        exact highPairMeas_le_pairMeas SL (S.J_seq n) _
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans hGDprob)).trans
        (by rw [ENNReal.toReal_ofReal (by positivity)])
    linarith [(abs_le.mp hTV).2]
  have hBadV_le : (valleyMeas SL D BadV).toReal ≤
      3 * (S.J_seq n * (5 + 24 * L.C₂) / D) +
      3 * (highPairMeas SL (S.J_seq n) { p | valleyCount SL 1 D p = 0 }).toReal := hsat.2.2.2.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  linarith

end

end SmallParameterStandardMap.TwoPeak.R18
