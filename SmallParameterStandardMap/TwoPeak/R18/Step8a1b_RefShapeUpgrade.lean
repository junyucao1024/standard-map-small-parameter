module

public import SmallParameterStandardMap.TwoPeak.R18.Step8a1a_OverlapBound

@[expose] public section

/-!
# `R18` Step 8a1b: Sequence Tightness of `(8)`, Rank-Connected Peak Identity & Reference Shape Upgrade

1. `overlap_violation_tight`: sequence-level tightness of `R12` eq. (8) (`ω_n(HasOverlapViolation θ β d) < ε`).
2. `valleyPDate_shift_eq_of_rank_conn`: general rank-interval identity `w + valleyPDate_w = P`
   whenever `w`'s rank interval is trapped in `(a_lo, a_hi)` where `P` is the unique lex-maximum and
   every date between `w` and `P` has rank strictly above `w` (used in both `R12` L115 and L125).
3. `reference_shape_upgrade_of_no_overlap` (`R12` L125): upgrades a reference shape `(λ₀, A₀)`
   (`1 ≤ λ₀ < 2`) at `x₀ ∈ [θ b₀, x)` to `max λ₀ (5 / 4) < 2` with additive bound `max A₀ C₄`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Sequence-Level Tightness of `R12` Eq. (8) -/

/-- Sequence-level tightness of `R12` eq. (8): for any `0 < θ < 1/8`, `β > 0`, and `ε > 0`,
there is `d₀` such that for all `d ≥ d₀`, eventually `ω_n(HasOverlapViolation θ β d) < ε`. -/
theorem overlap_violation_tight {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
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
    {θ β ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 8) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ᶠ n in atTop,
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
        { q | HasOverlapViolation (L.SL (S.sub' n)) θ β (d : ℝ) q }).toReal < ε := by
  let K : ℝ := max (1 / β) (2 / θ) + 1
  have hK_pos : 0 < 2 * (K + 1) := by dsimp only [K]; positivity
  have hsat_lim := saturation_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  obtain ⟨d₀, hd₀⟩ := S.valley_bin_tail (ε * β / 4) (by positivity)
  refine ⟨d₀, fun d hd => ?_⟩
  have hJD_ev : ∀ᶠ n in atTop, 0 < S.J_seq n ∧ S.J_seq n ≤ S.D_seq n := by
    filter_upwards [S.tendsto_J.eventually_gt_atTop 0, S.tendsto_D.eventually_gt_atTop 0,
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp S.tendsto_J_div_D 1 zero_lt_one)] with n hJ hD hdiv
    rw [Real.dist_eq, sub_zero] at hdiv
    exact ⟨hJ, ((div_lt_one hD).mp (abs_lt.mp hdiv).2).le⟩
  have herr_ev : ∀ᶠ n in atTop,
      (3 / 2 : ℝ) * (2 * (S.J_seq n * (5 + 24 * L.C₂) / S.D_seq n) +
        2 * (highPairMeas (L.SL (S.sub' n)) (S.J_seq n)
          { p | valleyCount (L.SL (S.sub' n)) 1 (S.D_seq n) p = 0 }).toReal) <
      ε / (4 * (2 * (K + 1) + 1)) := by
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hsat_lim.1 (ε / (6 * (2 * (K + 1) + 1))) (by positivity))] with n h
    rw [Real.dist_eq, sub_zero] at h
    have hlt := (abs_lt.mp h).2
    have hpos : 0 < 2 * (K + 1) + 1 := by linarith
    have heq : (3 / 2 : ℝ) * (ε / (6 * (2 * (K + 1) + 1))) = ε / (4 * (2 * (K + 1) + 1)) := by
      field_simp [hpos.ne']; ring
    linarith
  filter_upwards [hd₀ d hd, hJD_ev, herr_ev] with n hbin ⟨hJ, hJD⟩ herr_lt
  set SL := L.SL (S.sub' n)
  set D := S.D_seq n
  have hD : 0 < D := lt_of_lt_of_le hJ hJD
  have hsat := stage_saturation_bounds SL hC₂ hJ hJD
  let BadV : Set (LiftState Torus × ℝ) := { q | ¬ lowerPairFinite SL q ∨ valleyCount SL 1 D (lowerPairMap SL q) ≠ 1 }
  let GoodFin : Set (LiftState Torus × ℝ) :=
    { q | lowerPairFinite SL q ∧ valleyCount SL 1 D (lowerPairMap SL q) = 1 ∧
      (∀ t : ℤ, SL.H q.1 t ≠ -q.2) ∧ Function.Injective q.1.2.2 }
  let SmallOv : Set (LiftState Torus × ℝ) :=
    { q | ∃ w : ℤ, IsOverlapWitness SL θ β q w ∧
      ENNReal.ofReal (d : ℝ) < valleyRiseAt SL q.1 w ∧ valleyRiseAt SL q.1 w ≤ ENNReal.ofReal D }
  let BigOv : Set (LiftState Torus × ℝ) :=
    { q | ∃ w : ℤ, IsOverlapWitness SL θ β q w ∧ ENNReal.ofReal D < valleyRiseAt SL q.1 w }
  obtain ⟨_, hnull_inj, _, hnull_tie⟩ := prod_null_tie_and_inj SL
  have hsub : { q | HasOverlapViolation SL θ β (d : ℝ) q } ⊆
      (GoodFin ∩ SmallOv) ∪ BigOv ∪ BadV ∪ { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } ∪ { q | ¬ Function.Injective q.1.2.2 } := by
    intro q ⟨w, hw, hwd⟩
    by_cases hDlt : ENNReal.ofReal D < valleyRiseAt SL q.1 w
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨w, hw, hDlt⟩)))
    · push Not at hDlt
      by_cases hbad : q ∈ BadV
      · exact Or.inl (Or.inl (Or.inr hbad))
      · by_cases htie : ∃ t : ℤ, SL.H q.1 t = -q.2
        · exact Or.inl (Or.inr htie)
        · by_cases hinj : Function.Injective q.1.2.2
          · simp only [BadV, mem_ofPred_eq, not_or, not_not] at hbad
            push Not at htie
            exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hbad.1, hbad.2, htie, hinj⟩, ⟨w, hw, hwd, hDlt⟩⟩)))
          · exact Or.inr hinj
  have hnull1 : valleyMeas SL D { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } = 0 := by
    rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
    exact measure_mono_null inter_subset_left hnull_tie
  have hnull2 : valleyMeas SL D { q | ¬ Function.Injective q.1.2.2 } = 0 := by
    rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
    exact measure_mono_null inter_subset_left hnull_inj
  have hsm := smallOverlap_mass_le SL (θ := θ) (d := (d : ℝ)) hD hβ
  have hsm_le : valleyMeas SL D (GoodFin ∩ SmallOv) ≤ ENNReal.ofReal (ε / 2) := by
    have hsub_bin : { y : LiftState Torus | ENNReal.ofReal (d : ℝ) < valleySmallerRise (SL.H y) y.2.2 ∧
        valleySmallerRise (SL.H y) y.2.2 ≤ ENNReal.ofReal D } ⊆
        { y | (d : ℝ) < (valleySmallerRise (SL.H y) y.2.2).toReal ∧
          (valleySmallerRise (SL.H y) y.2.2).toReal ≤ D } := fun y ⟨h1, h2⟩ => by
      have hfin : valleySmallerRise (SL.H y) y.2.2 ≠ ⊤ := (lt_of_le_of_lt h2 ENNReal.ofReal_lt_top).ne
      have heq : valleySmallerRise (SL.H y) y.2.2 = ENNReal.ofReal (valleySmallerRise (SL.H y) y.2.2).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
      exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg d)).mp (heq ▸ h1),
        (ENNReal.ofReal_le_ofReal_iff hD.le).mp (heq ▸ h2)⟩
    refine hsm.trans ((mul_le_mul_of_nonneg_left ((lintegral_mono_set hsub_bin).trans hbin) bot_le).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by field_simp [hβ.ne']; linarith)
  have hbig := bigOverlap_mass_le SL hD hθ0 hθ1 hβ
  have hω_lt_top : valleyMeas SL D univ < ⊤ := by
    have hup := (map_upperPairMap_le_and_total_mass_le SL hC₂ hJ hD).2.2
    have hμ_lt : highPairMeas SL (S.J_seq n) univ < ⊤ := by
      have hle : highPairMeas SL (S.J_seq n) univ ≤ pairMeas SL univ := by
        exact highPairMeas_le_pairMeas SL (S.J_seq n) univ
      exact lt_of_le_of_lt hle (pairMeas_univ_lt_top SL)
    exact lt_of_le_of_lt hup (ENNReal.add_lt_top.mpr ⟨hμ_lt, ENNReal.ofReal_lt_top⟩)
  have hBad_ne : valleyMeas SL D BadV ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
  have hBad_real : (valleyMeas SL D BadV).toReal < ε / (4 * (2 * (K + 1) + 1)) :=
    lt_of_le_of_lt (by have := hsat.2.2.2.1; change (valleyMeas SL D BadV).toReal ≤ _ at this; linarith) herr_lt
  have htot : valleyMeas SL D { q | HasOverlapViolation SL θ β (d : ℝ) q } ≤
      ENNReal.ofReal (ε / 2) + (ENNReal.ofReal (2 * (K + 1)) + 1) * valleyMeas SL D BadV := by
    refine ((measure_mono hsub).trans (((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add hsm_le hbig)) le_rfl)) (le_of_eq hnull1))) (le_of_eq hnull2))))).trans ?_
    rw [add_zero, add_zero, add_assoc, add_mul, one_mul]
  have htot_r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩) hBad_ne⟩) htot
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩) hBad_ne),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.one_ne_top,
    ENNReal.toReal_ofReal hK_pos.le, ENNReal.toReal_one] at htot_r
  have hmul_lt : (2 * (K + 1) + 1) * (valleyMeas SL D BadV).toReal < ε / 4 := by
    have hpos : 0 < 2 * (K + 1) + 1 := by linarith
    calc (2 * (K + 1) + 1) * (valleyMeas SL D BadV).toReal
        < (2 * (K + 1) + 1) * (ε / (4 * (2 * (K + 1) + 1))) := mul_lt_mul_of_pos_left hBad_real hpos
      _ = ε / 4 := by field_simp [hpos.ne']
  linarith

/-! ## 2. General Rank-Connected Higher-Peak Identity (`R12` L115 & L125) -/

/-- If `w` and `P` lie in `(a_lo, a_hi)` with `H a_lo, H a_hi < H w < H P`, `P` is lex-maximal on
`(a_lo, a_hi)`, and every date between `w` and `P` has rank strictly above `w`, then `P` is the
exact higher peak of the shifted valley `liftShiftZ w x_path`: `w + valleyPDate_w = P`. -/
lemma valleyPDate_shift_eq_of_rank_conn {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {x_path : LiftState Torus} (hrinj : Function.Injective x_path.2.2)
    {a_lo a_hi w P : ℤ}
    (hw_lo : a_lo < w) (hw_hi : w < a_hi) (_hP_lo : a_lo < P) (_hP_hi : P < a_hi)
    (hH_lo : SL.H x_path a_lo < SL.H x_path w) (hH_hi : SL.H x_path a_hi < SL.H x_path w)
    (hP_gt_w : SL.H x_path w < SL.H x_path P)
    (hP_max : ∀ t : ℤ, a_lo < t → t < a_hi → t ≠ P → lexLt (SL.H x_path) x_path.2.2 t P)
    (hconn : ∀ t : ℤ, min w P ≤ t → t ≤ max w P → t ≠ w → lexLt (SL.H x_path) x_path.2.2 w t) :
    w + valleyPDate (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 = P := by
  have hPw_ne : P ≠ w := fun h => by rw [h] at hP_gt_w; linarith
  have hrinj_w : Function.Injective (liftShiftZ w x_path).2.2 := fun s t hst => by
    have := hrinj (show x_path.2.2 (s + w) = x_path.2.2 (t + w) from hst); omega
  -- Both first lower ranks of `w` lie inside `[a_lo, a_hi]`!
  have hfd_w_in : ∀ d_s : ℤ, (d_s = -1 ∨ d_s = 1) →
      1 ≤ firstLowerDist (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 d_s ∧
      a_lo ≤ w + d_s * (firstLowerDist (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 d_s : ℤ) ∧
      w + d_s * (firstLowerDist (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 d_s : ℤ) ≤ a_hi := fun d_s hds => by
    let dist_end : ℕ := if d_s = -1 then (w - a_lo).toNat else (a_hi - w).toNat
    have hde_pos : 1 ≤ dist_end := by dsimp only [dist_end]; rcases hds with rfl | rfl <;> simp <;> omega
    have hlt_end : lexLt (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 (d_s * ((dist_end - 1 + 1 : ℕ) : ℤ)) 0 := by
      rw [lexLt_shiftZ, zero_add]; left
      rcases hds with rfl | rfl
      · have h1 : (-1 : ℤ) * ((dist_end - 1 + 1 : ℕ) : ℤ) + w = a_lo := by dsimp only [dist_end]; simp; omega
        rw [h1]; exact hH_lo
      · have h1 : (1 : ℤ) * ((dist_end - 1 + 1 : ℕ) : ℤ) + w = a_hi := by dsimp only [dist_end]; simp; omega
        rw [h1]; exact hH_hi
    have hex : ∃ n : ℕ, lexLt (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 (d_s * ((n + 1 : ℕ) : ℤ)) 0 :=
      ⟨dist_end - 1, hlt_end⟩
    have hfd_pos : 1 ≤ firstLowerDist (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 d_s := by
      classical
      unfold firstLowerDist; simp only [hex, ↓reduceDIte]; omega
    have hfd_le : firstLowerDist (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 d_s ≤ dist_end := by
      classical
      unfold firstLowerDist; simp only [hex, ↓reduceDIte]
      have := Nat.find_min' hex hlt_end; omega
    refine ⟨hfd_pos, ?_, ?_⟩ <;> rcases hds with rfl | rfl <;> dsimp only [dist_end] at hfd_le <;> simp at hfd_le <;> omega
  let dir_P : ℤ := if P < w then -1 else 1
  have hdirP_or : dir_P = -1 ∨ dir_P = 1 := by dsimp only [dir_P]; split_ifs <;> simp
  have hP_lt_fd : (P - w).natAbs < firstLowerDist (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 dir_P := by
    have hfd1 := (hfd_w_in dir_P hdirP_or).1
    by_contra hle; push Not at hle
    have hspec := (firstLowerDist_spec (rfl : firstLowerDist _ _ _ = _) hfd1).1
    rw [lexLt_shiftZ, zero_add] at hspec
    let t_end : ℤ := dir_P * (firstLowerDist (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 dir_P : ℤ) + w
    have ht_in : min w P ≤ t_end ∧ t_end ≤ max w P ∧ t_end ≠ w := by
      dsimp only [t_end, dir_P] at hle hfd1 ⊢; split_ifs at hle hfd1 ⊢ <;> omega
    have hgt := hconn t_end ht_in.1 ht_in.2.1 ht_in.2.2
    rcases hspec with h1 | ⟨h1, h1'⟩ <;> rcases hgt with h2 | ⟨h2, h2'⟩ <;> linarith
  have hPw_abs_pos : 1 ≤ (P - w).natAbs := by omega
  have hfd_P_ge2 : 2 ≤ firstLowerDist (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 dir_P := by omega
  have hsideP_eq : sidePeakDate (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 dir_P = P - w := by
    have hspW := sidePeakDate_spec hdirP_or hrinj_w (SL.H_zero _) hfd_P_ge2
    obtain ⟨mW, hmW1, hmWlt, hmWeq⟩ := hspW.1
    by_contra hne
    have hP_dir_eq : dir_P * ((P - w).natAbs : ℤ) = P - w := by dsimp only [dir_P]; split_ifs <;> omega
    have hlt := hspW.2.2.2 (P - w).natAbs hPw_abs_pos hP_lt_fd (by rw [hP_dir_eq]; exact Ne.symm hne)
    rw [hP_dir_eq, lexLt_shiftZ, sub_add_cancel] at hlt
    let tW : ℤ := sidePeakDate (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 dir_P + w
    have htW_in : a_lo < tW ∧ tW < a_hi := by
      have hbd := hfd_w_in dir_P hdirP_or
      dsimp only [tW]; rw [hmWeq]; rcases hdirP_or with h1 | h1 <;> rw [h1] at hbd hmWlt ⊢ <;> omega
    have hmax := hP_max tW htW_in.1 htW_in.2 (by dsimp only [tW]; omega)
    rcases hlt with h1 | ⟨h1, h1'⟩ <;> rcases hmax with h2 | ⟨h2, h2'⟩ <;> linarith
  -- Now show `valleyPDir` equals `dir_P` (equivalently `valleyQDir` equals `-dir_P`)!
  let opp : ℤ := -dir_P
  have hopp_or : opp = -1 ∨ opp = 1 := by dsimp only [opp]; rcases hdirP_or with h | h <;> rw [h] <;> simp
  have hsr_P : sideRise (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 dir_P =
      ENNReal.ofReal (SL.H x_path P - SL.H x_path w) := by
    rw [← (sidePeakDate_spec hdirP_or hrinj_w (SL.H_zero _) hfd_P_ge2).2.1, hsideP_eq, H_shiftZ, sub_add_cancel]
  have hPdir_eq : valleyPDir (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 = dir_P := by
    by_cases hfd_opp : firstLowerDist (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 opp < 2
    · have hfd_o1 : firstLowerDist (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 opp = 1 := by
        have := (hfd_w_in opp hopp_or).1; omega
      have hsr_opp : sideRise (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 opp = 0 := by
        unfold sideRise; simp [hfd_o1]
      have hgt0 : 0 < sideRise (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 dir_P := by
        rw [hsr_P]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hP_gt_w)
      unfold valleyPDir valleyQDir
      rcases hdirP_or with h | h
      · have hopp1 : opp = 1 := by dsimp only [opp]; omega
        rw [h] at hsr_P hgt0; rw [hopp1] at hsr_opp
        rw [h, hsr_opp]; simp only [not_lt_zero, ↓reduceIte, hgt0]
      · have hopp1 : opp = -1 := by dsimp only [opp]; omega
        rw [h] at hsr_P hgt0; rw [hopp1] at hsr_opp
        rw [h, hsr_opp]; simp only [hgt0, ↓reduceIte]; norm_num
    · push Not at hfd_opp
      have hspO := sidePeakDate_spec hopp_or hrinj_w (SL.H_zero _) hfd_opp
      obtain ⟨mO, hmO1, hmOlt, hmOeq⟩ := hspO.1
      let tO : ℤ := sidePeakDate (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 opp + w
      have htO_in : a_lo < tO ∧ tO < a_hi := by
        have hbd := hfd_w_in opp hopp_or
        dsimp only [tO]; rw [hmOeq]; rcases hopp_or with h1 | h1 <;> rw [h1] at hbd hmOlt ⊢ <;> omega
      have htO_ne_P : tO ≠ P := by
        dsimp only [tO]; rw [hmOeq]; dsimp only [opp, dir_P] at *; split_ifs at * <;> omega
      have hlexO := hP_max tO htO_in.1 htO_in.2 htO_ne_P
      have hsr_O : sideRise (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 opp =
          ENNReal.ofReal (SL.H x_path tO - SL.H x_path w) := by rw [← hspO.2.1, H_shiftZ]
      have hsr_le : sideRise (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 opp ≤
          sideRise (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 dir_P := by
        rw [hsr_O, hsr_P]; exact ENNReal.ofReal_le_ofReal (by rcases hlexO with h1 | ⟨h1, _⟩ <;> linarith)
      have hlex_shift : lexLt (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2
          (sidePeakDate (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 opp)
          (sidePeakDate (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 dir_P) := by
        rw [lexLt_shiftZ, hsideP_eq, sub_add_cancel]; exact hlexO
      unfold valleyPDir valleyQDir
      rcases hdirP_or with h | h
      · have hopp1 : opp = 1 := by dsimp only [opp]; omega
        rw [h] at hsr_le hlex_shift; rw [hopp1] at hsr_le hlex_shift
        rw [h]; simp only [not_lt_of_ge hsr_le, ↓reduceIte]
        split_ifs with hlt hlex
        · rfl
        · exfalso; rcases hlex with h1 | ⟨h1, h1'⟩ <;> rcases hlex_shift with h2 | ⟨h2, h2'⟩ <;> linarith
        · rfl
      · have hopp1 : opp = -1 := by dsimp only [opp]; omega
        rw [h] at hsr_le hlex_shift; rw [hopp1] at hsr_le hlex_shift
        rw [h]; simp only [not_lt_of_ge hsr_le, ↓reduceIte]
        by_cases hlt : sideRise (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 (-1) <
            sideRise (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 1
        · simp only [hlt, ↓reduceIte]; norm_num
        · simp only [hlt, hlex_shift, ↓reduceIte]; norm_num
  unfold valleyPDate; rw [hPdir_eq, hsideP_eq]; omega

/-- Global lex-maximality of `valleyPDate` on the open lower pair `(-l, r)` when `N_{1, D} = 1`. -/
lemma lowerPair_valleyPDate_lexMax {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {D : ℝ} (hD : 0 ≤ D)
    {q : LiftState Torus × ℝ} (hq : q ∈ valleyDom SL D) (hrinj : Function.Injective q.1.2.2)
    (hfin : lowerPairFinite SL q) (hno : ∀ t : ℤ, SL.H q.1 t ≠ -q.2)
    (hN1 : valleyCount SL 1 D (lowerPairMap SL q) = 1) :
    let l := firstDropSide (SL.H q.1) (-1) q.2
    let r := firstDropSide (SL.H q.1) 1 q.2
    let P := valleyPDate (SL.H q.1) q.1.2.2
    (0 < SL.H q.1 P) ∧
    (∀ t : ℤ, -(l : ℤ) < t → t < (r : ℤ) → t ≠ P → lexLt (SL.H q.1) q.1.2.2 t P) := by
  intro l r P
  have hpk_full := lowerPair_peaks_and_piece_shape SL hD hq hrinj hfin hno hN1; dsimp only at hpk_full
  have hsp := lowerPairMap_spec SL hD hq hfin hno; dsimp only at hsp
  have hlag_ge2 : 2 ≤ pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 := by
    have := hsp.1; have := hsp.2.1; have := hsp.2.2.1; omega
  have hrinj_p : Function.Injective (lowerPairMap SL q).1.2.2 := fun t₁ t₂ h => by have := hrinj h; omega
  have hP_in := valleyPDate_mem_lowerPair SL hD hq hrinj hfin hno
  have hPdir0 : valleyPDir (SL.H q.1) q.1.2.2 = -1 ∨ valleyPDir (SL.H q.1) q.1.2.2 = 1 := by
    unfold valleyPDir valleyQDir; split_ifs <;> simp
  have hP_pos : 0 < SL.H q.1 P := by
    have hd0_ge2 : 2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 (valleyPDir (SL.H q.1) q.1.2.2) := by
      rcases hPdir0 with h1 | h1 <;> rw [h1]; exact hpk_full.1.1; exact hpk_full.2.1.1
    have hsp0 := sidePeakDate_spec hPdir0 hrinj (SL.H_zero q.1) hd0_ge2
    have h2 : ENNReal.ofReal D < sideRise (SL.H q.1) q.1.2.2 (valleyPDir (SL.H q.1) q.1.2.2) := by
      rcases hPdir0 with h1 | h1 <;> rw [h1]; exact lt_of_lt_of_le hq.1 (min_le_left _ _); exact lt_of_lt_of_le hq.1 (min_le_right _ _)
    have hD_lt : D < SL.H q.1 P := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD).mp (hsp0.2.1.symm ▸ h2)
    linarith
  refine ⟨hP_pos, fun t ht1 ht2 htP => ?_⟩
  let t_n : ℕ := (t + (l : ℤ)).toNat
  let P_n : ℕ := (P + (l : ℤ)).toNat
  have ht_eq : (t_n : ℤ) = t + (l : ℤ) := by dsimp only [t_n]; omega
  have hP_eq : (P_n : ℤ) = P + (l : ℤ) := by dsimp only [P_n, P, l]; omega
  have hPn_eq : P_n = pairPeakIdx (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).1.2.2 (lowerPairMap SL q).2 := by
    rw [hpk_full.2.2.2.2.1]
    rcases hPdir0 with h1 | h1
    · simp only [h1, ↓reduceIte]
      have h3 := hpk_full.2.2.1.2.2.1
      have hPdef : P = sidePeakDate (SL.H q.1) q.1.2.2 (-1) := by dsimp only [P, valleyPDate]; rw [h1]
      omega
    · simp only [show valleyPDir (SL.H q.1) q.1.2.2 ≠ -1 by omega, ↓reduceIte]
      have h3 := hpk_full.2.2.2.1.2.2.1
      have hPdef : P = sidePeakDate (SL.H q.1) q.1.2.2 1 := by dsimp only [P, valleyPDate]; rw [h1]
      omega
  have htn_1 : 1 ≤ t_n := by omega
  have htn_lt : t_n < pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 := by
    have := hsp.2.2.1; dsimp only [l, r] at *; omega
  have hlex_max : lexLt (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).1.2.2 (t_n : ℤ) (P_n : ℤ) := by
    have hP_idx_val : P_n = 1 + lexMaxIdx (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).1.2.2 1
        (pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 - 2) := by
      rw [hPn_eq]; unfold pairPeakIdx; simp only [hlag_ge2, ↓reduceIte]
    have hspec := lexMaxIdx_spec (H := SL.H (lowerPairMap SL q).1) hrinj_p (1 : ℤ)
      (pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 - 2) (t_n - 1) (by omega) (by omega)
    have h1 : (1 : ℤ) + ((t_n - 1 : ℕ) : ℤ) = (t_n : ℤ) := by omega
    have h2 : (1 : ℤ) + (lexMaxIdx (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).1.2.2 1
        (pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 - 2) : ℤ) = (P_n : ℤ) := by omega
    rwa [h1, h2] at hspec
  change lexLt (SL.H (liftShiftZ (-(l : ℤ)) q.1)) (liftShiftZ (-(l : ℤ)) q.1).2.2 _ _ at hlex_max
  rw [lexLt_shiftZ] at hlex_max
  rwa [show (t_n : ℤ) + -(l : ℤ) = t by omega, show (P_n : ℤ) + -(l : ℤ) = P by omega] at hlex_max

/-! ## 3. Reference Lower-Offset Shape Upgrade (`R12` L125) -/

/-- **`R12` L125**: Upgrading a reference shape `(λ₀, A₀)` (`1 ≤ λ₀ < 2`) at `x₀ ∈ [θ b₀, x)` to
`max λ₀ (5 / 4) < 2` with additive constant `max A₀ C₄` at `x ≤ (1 - θ / 2) b₀` whenever `q = (x_path, x)`
has no overlap violation at `(θ, 1 / 4, C₄)`. -/
theorem reference_shape_upgrade_of_no_overlap {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D θ x₀ x_off lam0 A₀ C₄ : ℝ} (hD : 0 < D) (hθ0 : 0 < θ)
    (hlam_lo : 1 ≤ lam0) (hlam_hi : lam0 < 2) (hC₄ : 0 ≤ C₄)
    {x_path : LiftState Torus} (hrinj : Function.Injective x_path.2.2)
    (hDom : (x_path, x_off) ∈ valleyDom SL D)
    (hfin : lowerPairFinite SL (x_path, x_off))
    (hno : ∀ t : ℤ, SL.H x_path t ≠ -x_off)
    (hN1 : valleyCount SL 1 D (lowerPairMap SL (x_path, x_off)) = 1)
    (hx₀_lo : θ * (valleySmallerRise (SL.H x_path) x_path.2.2).toReal ≤ x₀)
    (hx₀_lt : x₀ < x_off)
    (hx_hi : x_off ≤ (1 - θ / 2) * (valleySmallerRise (SL.H x_path) x_path.2.2).toReal)
    (hno_ov : ¬ HasOverlapViolation SL θ (1 / 4) C₄ (x_path, x_off))
    (href_shape : ∀ (dir : ℤ), (dir = -1 ∨ dir = 1) →
      ∀ (i : ℤ), (∀ s : ℤ, min (sidePeakDate (SL.H x_path) x_path.2.2 dir) i ≤ s →
          s ≤ max (sidePeakDate (SL.H x_path) x_path.2.2 dir) i → 0 < x₀ + SL.H x_path s) →
        ∀ (s : ℤ), min (sidePeakDate (SL.H x_path) x_path.2.2 dir) i ≤ s →
          s ≤ max (sidePeakDate (SL.H x_path) x_path.2.2 dir) i →
          x₀ + SL.H x_path i ≤ lam0 * (x₀ + SL.H x_path s) + A₀) :
    let l := firstDropSide (SL.H x_path) (-1) x_off
    let r := firstDropSide (SL.H x_path) 1 x_off
    1 ≤ max lam0 (5 / 4 : ℝ) ∧ max lam0 (5 / 4 : ℝ) < 2 ∧
    (∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
      ∀ i : ℤ, (if dir = -1 then -(l : ℤ) < i ∧ i ≤ 0 else 0 ≤ i ∧ i < (r : ℤ)) →
        ∀ s : ℤ, min (sidePeakDate (SL.H x_path) x_path.2.2 dir) i ≤ s →
          s ≤ max (sidePeakDate (SL.H x_path) x_path.2.2 dir) i →
          x_off + SL.H x_path i ≤ max lam0 (5 / 4 : ℝ) * (x_off + SL.H x_path s) + max A₀ C₄) := by
  intro l r
  refine ⟨le_trans hlam_lo (le_max_left _ _), max_lt hlam_hi (by norm_num), ?_⟩
  have hpk_full := lowerPair_peaks_and_piece_shape SL hD.le hDom hrinj hfin hno hN1
  dsimp only at hpk_full
  have hsp := lowerPairMap_spec SL hD.le hDom hfin hno; dsimp only at hsp
  have hlag_ge2 : 2 ≤ pairLag (SL.H (lowerPairMap SL (x_path, x_off)).1) (lowerPairMap SL (x_path, x_off)).2 := by
    have := hsp.1; have := hsp.2.1; have := hsp.2.2.1; omega
  have hfp := isFinitePair_pairLag hlag_ge2
  have hH_endL : SL.H x_path (-(l : ℤ)) < -x_off := by
    have h0 := lowerPairMap_H_sub SL (x_path, x_off) 0; rw [SL.H_zero, zero_sub, zero_sub] at h0; linarith [hfp.2.1]
  have hH_endR : SL.H x_path (r : ℤ) < -x_off := by
    have h0 := lowerPairMap_H_sub SL (x_path, x_off) (pairLag (SL.H (lowerPairMap SL (x_path, x_off)).1) (lowerPairMap SL (x_path, x_off)).2 : ℤ)
    have hsub : (pairLag (SL.H (lowerPairMap SL (x_path, x_off)).1) (lowerPairMap SL (x_path, x_off)).2 : ℤ) - (l : ℤ) = (r : ℤ) := by
      have := hsp.2.2.1; dsimp only [l, r]; omega
    rw [hsub] at h0; linarith [hfp.2.2.1]
  have hH_int_pos : ∀ t : ℤ, -(l : ℤ) < t → t < (r : ℤ) → 0 < x_off + SL.H x_path t := fun t ht1 ht2 => by
    let idx : ℕ := (t + (l : ℤ)).toNat
    have hpos := hfp.2.2.2 idx (by dsimp only [idx]; omega) (by have := hsp.2.2.1; dsimp only [idx, l, r]; omega)
    have h0 := lowerPairMap_H_sub SL (x_path, x_off) (idx : ℤ)
    have hsub : (idx : ℤ) - (l : ℤ) = t := by dsimp only [idx]; omega
    rw [hsub] at h0; linarith
  have hP_in := valleyPDate_mem_lowerPair SL hD.le hDom hrinj hfin hno
  intro dir hdir i hi s hs1 hs2
  let J := sidePeakDate (SL.H x_path) x_path.2.2 dir
  have hJ_in : -(l : ℤ) < J ∧ J < (r : ℤ) := by
    rcases hdir with rfl | rfl
    · have h1 := hpk_full.2.2.1.1; have h2 := hpk_full.2.2.1.2.1; have h3 := hpk_full.2.2.1.2.2.1
      have := hsp.2.1; dsimp only [J, l, r]; omega
    · have h1 := hpk_full.2.2.2.1.1; have h2 := hpk_full.2.2.2.1.2.1; have h3 := hpk_full.2.2.2.1.2.2.1
      have := hsp.1; have := hsp.2.2.1; dsimp only [J, l, r]; omega
  have hi_in : -(l : ℤ) < i ∧ i < (r : ℤ) := by
    rcases hdir with rfl | rfl <;> simp at hi <;> have := hsp.1 <;> have := hsp.2.1 <;> omega
  let a0 : ℕ := (min J i + (l : ℤ)).toNat
  let b0 : ℕ := (max J i + (l : ℤ)).toNat
  have ha0_eq : (a0 : ℤ) = min J i + (l : ℤ) := by dsimp only [a0]; omega
  have hb0_eq : (b0 : ℤ) = max J i + (l : ℤ) := by dsimp only [b0]; omega
  have hab_ne : (Finset.Icc a0 b0).Nonempty := ⟨a0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hrinj_p : Function.Injective (lowerPairMap SL (x_path, x_off)).1.2.2 := fun t₁ t₂ h => by have := hrinj h; omega
  obtain ⟨w_nat, hw_mem, hw_min⟩ := exists_lexMin_finset (H := SL.H (lowerPairMap SL (x_path, x_off)).1) hrinj_p hab_ne
  let w : ℤ := (w_nat : ℤ) - (l : ℤ)
  have hw_lo : min J i ≤ w := by have := (Finset.mem_Icc.mp hw_mem).1; dsimp only [w]; omega
  have hw_hi : w ≤ max J i := by have := (Finset.mem_Icc.mp hw_mem).2; dsimp only [w]; omega
  have hw_in : -(l : ℤ) < w ∧ w < (r : ℤ) := by omega
  have hw_min_lex : ∀ t : ℤ, min J i ≤ t → t ≤ max J i → t ≠ w → lexLt (SL.H x_path) x_path.2.2 w t := fun t ht1 ht2 htw => by
    let t_nat : ℕ := (t + (l : ℤ)).toNat
    have ht_eq : (t_nat : ℤ) = t + (l : ℤ) := by dsimp only [t_nat]; omega
    have hlex := hw_min t_nat (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    change lexLt (SL.H (liftShiftZ (-(l : ℤ)) x_path)) (liftShiftZ (-(l : ℤ)) x_path).2.2 (w_nat : ℤ) (t_nat : ℤ) at hlex
    rw [lexLt_shiftZ] at hlex
    rwa [show (w_nat : ℤ) + -(l : ℤ) = w by dsimp only [w]; omega,
      show (t_nat : ℤ) + -(l : ℤ) = t by omega] at hlex
  have hw_min_H : ∀ t : ℤ, min J i ≤ t → t ≤ max J i → SL.H x_path w ≤ SL.H x_path t := fun t ht1 ht2 => by
    by_cases htw : t = w
    · exact htw ▸ le_rfl
    · rcases hw_min_lex t ht1 ht2 htw with hlt | ⟨heq, _⟩; exact hlt.le; exact heq.le
  have hm_pos : 0 < x_off + SL.H x_path w := hH_int_pos w hw_in.1 hw_in.2
  have hm_le_s : x_off + SL.H x_path w ≤ x_off + SL.H x_path s := by linarith [hw_min_H s hs1 hs2]
  have hup := reference_offset_shape_upgrade (x₀ := x₀) (x := x_off) (lam0 := lam0) (A₀ := A₀) (C₄ := C₄)
    (m := x_off + SL.H x_path w) (Δ := x_off + SL.H x_path i) hx₀_lt hlam_lo hlam_hi hm_pos.le ?_ ?_
  · exact hup.2.2.trans (add_le_add (mul_le_mul_of_nonneg_left hm_le_s (show (0 : ℝ) ≤ max lam0 (5 / 4 : ℝ) by linarith [le_max_right lam0 (5 / 4 : ℝ)])) le_rfl)
  · intro hm_gt
    have href := href_shape dir hdir i (fun t ht1 ht2 => by linarith [hw_min_H t ht1 ht2]) w hw_lo hw_hi
    linarith
  · intro hm_le
    by_cases hΔ_le : SL.H x_path i ≤ SL.H x_path w
    · linarith [hm_pos]
    · push Not at hΔ_le
      have hJ_ge_i : SL.H x_path i ≤ SL.H x_path J := by
        by_cases hiJ : i = J
        · exact hiJ ▸ le_rfl
        · by_cases hi0 : i = 0
          · subst hi0; rw [SL.H_zero]
            have hsr : ENNReal.ofReal D < sideRise (SL.H x_path) x_path.2.2 dir := by
              rcases hdir with rfl | rfl; exact lt_of_lt_of_le hDom.1 (min_le_left _ _); exact lt_of_lt_of_le hDom.1 (min_le_right _ _)
            have hd_ge2 : 2 ≤ firstLowerDist (SL.H x_path) x_path.2.2 dir := by
              rcases hdir with rfl | rfl; exact hpk_full.1.1; exact hpk_full.2.1.1
            have h1 := (sidePeakDate_spec hdir hrinj (SL.H_zero x_path) hd_ge2).2.1
            exact (lt_trans hD ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD.le).mp (h1.symm ▸ hsr))).le
          · let k_nat : ℕ := (i + (l : ℤ)).toNat
            let J_nat : ℕ := (J + (l : ℤ)).toNat
            have hlex : lexLt (SL.H (lowerPairMap SL (x_path, x_off)).1) (lowerPairMap SL (x_path, x_off)).1.2.2 (k_nat : ℤ) (J_nat : ℤ) := by
              rcases hdir with rfl | rfl
              · simp at hi
                have hJeq : J_nat = l - (sidePeakDate (SL.H x_path) x_path.2.2 (-1)).natAbs := by
                  have := hpk_full.2.2.1.2.2.1; dsimp only [J_nat, J, l]; omega
                rw [hJeq]; exact hpk_full.2.2.1.2.2.2 k_nat (by dsimp only [k_nat]; omega) (by dsimp only [k_nat]; omega)
                  (by dsimp only [k_nat, J_nat] at *; omega)
              · simp at hi
                have hJeq : J_nat = l + (sidePeakDate (SL.H x_path) x_path.2.2 1).natAbs := by
                  have := hpk_full.2.2.2.1.2.2.1; dsimp only [J_nat, J, l]; omega
                rw [hJeq]; exact hpk_full.2.2.2.1.2.2.2 k_nat (by dsimp only [k_nat]; omega)
                  (by have := hsp.2.2.1; dsimp only [k_nat, l, r]; omega) (by dsimp only [k_nat, J_nat] at *; omega)
            change lexLt (SL.H (liftShiftZ (-(l : ℤ)) x_path)) (liftShiftZ (-(l : ℤ)) x_path).2.2 _ _ at hlex
            rw [lexLt_shiftZ] at hlex
            rw [show (k_nat : ℤ) + -(l : ℤ) = i by dsimp only [k_nat]; omega,
              show (J_nat : ℤ) + -(l : ℤ) = J by dsimp only [J_nat]; omega] at hlex
            rcases hlex with hlt | ⟨heq, _⟩; exact hlt.le; exact heq.le
      have hw_ne_J : w ≠ J := fun h => by rw [h] at hΔ_le; linarith
      have hw_ne_i : w ≠ i := fun h => by rw [h] at hΔ_le; linarith
      have hbw_ge : ENNReal.ofReal (SL.H x_path i - SL.H x_path w) ≤ valleyRiseAt SL x_path w := by
        have h1 := valleyRiseAt_ge_of_lexMin SL (lowerPairMap SL (x_path, x_off)).1 (u := a0) (v := b0) (w := w_nat)
          (by have := (Finset.mem_Icc.mp hw_mem).1; dsimp only [w] at *; omega)
          (by have := (Finset.mem_Icc.mp hw_mem).2; dsimp only [w] at *; omega)
          (fun t ht1 ht2 htw => hw_min t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩) htw)
        have hsh : liftShiftZ (w_nat : ℤ) (lowerPairMap SL (x_path, x_off)).1 = liftShiftZ w x_path := by
          change liftShiftZ (w_nat : ℤ) (liftShiftZ (-(l : ℤ)) x_path) = liftShiftZ w x_path
          rw [liftShiftZ_add, ← sub_eq_add_neg]
        have hrise_eq : valleyRiseAt SL (lowerPairMap SL (x_path, x_off)).1 (w_nat : ℤ) = valleyRiseAt SL x_path w := by
          unfold valleyRiseAt; rw [hsh]
        rw [hrise_eq] at h1
        refine (ENNReal.ofReal_le_ofReal ?_).trans h1
        have haH : SL.H (lowerPairMap SL (x_path, x_off)).1 (a0 : ℤ) - SL.H (lowerPairMap SL (x_path, x_off)).1 (w_nat : ℤ) =
            SL.H x_path (min J i) - SL.H x_path w := by
          have hA := lowerPairMap_H_sub SL (x_path, x_off) (a0 : ℤ)
          have hW := lowerPairMap_H_sub SL (x_path, x_off) (w_nat : ℤ)
          rw [show (a0 : ℤ) - (l : ℤ) = min J i by omega] at hA
          change SL.H (lowerPairMap SL (x_path, x_off)).1 (w_nat : ℤ) - (lowerPairMap SL (x_path, x_off)).2 = SL.H x_path w + x_off at hW; linarith
        have hbH : SL.H (lowerPairMap SL (x_path, x_off)).1 (b0 : ℤ) - SL.H (lowerPairMap SL (x_path, x_off)).1 (w_nat : ℤ) =
            SL.H x_path (max J i) - SL.H x_path w := by
          have hB := lowerPairMap_H_sub SL (x_path, x_off) (b0 : ℤ)
          have hW := lowerPairMap_H_sub SL (x_path, x_off) (w_nat : ℤ)
          rw [show (b0 : ℤ) - (l : ℤ) = max J i by omega] at hB
          change SL.H (lowerPairMap SL (x_path, x_off)).1 (w_nat : ℤ) - (lowerPairMap SL (x_path, x_off)).2 = SL.H x_path w + x_off at hW; linarith
        rw [← min_sub_sub_right, haH, hbH]
        rcases le_total J i with hJi | hiJ
        · rw [min_eq_left hJi, max_eq_right hJi]; exact le_min (by linarith) le_rfl
        · rw [min_eq_right hiJ, max_eq_left hiJ]; exact le_min le_rfl (by linarith)
      by_cases hsmall : SL.H x_path i - SL.H x_path w ≤ (1 / 4 : ℝ) * (x_off + SL.H x_path w)
      · linarith
      · push Not at hsmall
        have hb0_pos : 0 < (valleySmallerRise (SL.H x_path) x_path.2.2).toReal := by
          by_contra hle; push Not at hle
          have h0 : (valleySmallerRise (SL.H x_path) x_path.2.2).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
          rw [h0, mul_zero] at hx_hi; linarith [hDom.2.1]
        have hw_H_hi : SL.H x_path w ≤ -(θ / 2) * (valleySmallerRise (SL.H x_path) x_path.2.2).toReal := by
          nlinarith [hm_le, hx₀_lo]
        have hw_H_lo : -(1 - θ / 2) * (valleySmallerRise (SL.H x_path) x_path.2.2).toReal ≤ SL.H x_path w := by
          linarith [hm_pos, hx_hi]
        have hw_rise_ge : ENNReal.ofReal ((1 / 4 : ℝ) * |SL.H x_path w + x_off|) ≤ valleyRiseAt SL x_path w := by
          rw [abs_of_pos (by linarith [hm_pos])]; exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hbw_ge
        let P := valleyPDate (SL.H x_path) x_path.2.2
        obtain ⟨hP_pos, hP_max_all⟩ := lowerPair_valleyPDate_lexMax SL hD.le hDom hrinj hfin hno hN1
        have hconn_wP : ∀ t : ℤ, min w P ≤ t → t ≤ max w P → t ≠ w → lexLt (SL.H x_path) x_path.2.2 w t := fun t ht1 ht2 htw => by
          by_cases h_in_Ji : min J i ≤ t ∧ t ≤ max J i
          · exact hw_min_lex t h_in_Ji.1 h_in_Ji.2 htw
          · have ht_JP : min J P ≤ t ∧ t ≤ max J P := by omega
            have hH_t_nn : 0 ≤ SL.H x_path t := by
              by_cases ht0 : t = 0
              · rw [ht0, SL.H_zero]
              · let d_t : ℤ := if t < 0 then -1 else 1
                have hdL := hpk_full.1.1; have hdR := hpk_full.2.1.1
                have hJ_in0 : -(firstLowerDist (SL.H x_path) x_path.2.2 (-1) : ℤ) < J ∧ J < (firstLowerDist (SL.H x_path) x_path.2.2 1 : ℤ) := by
                  obtain ⟨mJ, _, hmJlt, hmJeq⟩ := (sidePeakDate_spec hdir hrinj (SL.H_zero x_path) (by rcases hdir with rfl | rfl; exact hdL; exact hdR)).1
                  dsimp only [J]; rw [hmJeq]; rcases hdir with rfl | rfl <;> omega
                have hP_in0 : -(firstLowerDist (SL.H x_path) x_path.2.2 (-1) : ℤ) < P ∧ P < (firstLowerDist (SL.H x_path) x_path.2.2 1 : ℤ) := by
                  have hPdir0 : valleyPDir (SL.H x_path) x_path.2.2 = -1 ∨ valleyPDir (SL.H x_path) x_path.2.2 = 1 := by
                    unfold valleyPDir valleyQDir; split_ifs <;> simp
                  obtain ⟨mP, _, hmPlt, hmPeq⟩ := (sidePeakDate_spec hPdir0 hrinj (SL.H_zero x_path) (by rcases hPdir0 with h1 | h1 <;> rw [h1]; exact hdL; exact hdR)).1
                  change _ < sidePeakDate _ _ _ ∧ sidePeakDate _ _ _ < _; rw [hmPeq]; rcases hPdir0 with h1 | h1 <;> rw [h1] at hmPlt ⊢ <;> omega
                have hlt_fd : t.natAbs < firstLowerDist (SL.H x_path) x_path.2.2 d_t := by
                  dsimp only [d_t]; split_ifs <;> omega
                have hnot := (firstLowerDist_spec (rfl : firstLowerDist (SL.H x_path) x_path.2.2 d_t = _) (by omega)).2 t.natAbs (by omega) hlt_fd
                have hteq : d_t * (t.natAbs : ℤ) = t := by dsimp only [d_t]; split_ifs <;> omega
                rw [hteq] at hnot
                by_contra hneg; push Not at hneg; exact hnot (Or.inl (by rw [SL.H_zero]; exact hneg))
            exact Or.inl (by nlinarith only [hw_H_hi, hH_t_nn, hθ0, hb0_pos])
        have hw_P : w + valleyPDate (SL.H (liftShiftZ w x_path)) (liftShiftZ w x_path).2.2 = P :=
          valleyPDate_shift_eq_of_rank_conn SL hrinj hw_in.1 hw_in.2 hP_in.1 hP_in.2
            (by linarith only [hH_endL, hm_pos]) (by linarith only [hH_endR, hm_pos])
            (by nlinarith only [hw_H_hi, hP_pos, hθ0, hb0_pos]) hP_max_all hconn_wP
        have hbw_le : valleyRiseAt SL x_path w ≤ ENNReal.ofReal C₄ := by
          by_contra hgt; push Not at hgt
          exact hno_ov ⟨w, ⟨hw_P, hw_H_lo, hw_H_hi, hw_rise_ge⟩, hgt⟩
        have hΔ_le_C4 : SL.H x_path i - SL.H x_path w ≤ C₄ :=
          (ENNReal.ofReal_le_ofReal_iff hC₄).mp (hbw_ge.trans hbw_le)
        linarith only [hΔ_le_C4, hm_pos]

end

end SmallParameterStandardMap.TwoPeak.R18
