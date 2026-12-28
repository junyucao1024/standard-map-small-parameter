module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2b2b_SinglePeakMatchLaw
public import SmallParameterStandardMap.TwoPeak.R18.Step7c1b2_PeakShiftVar
public import SmallParameterStandardMap.TwoPeak.R18.Step7c2a1_ShapeBlockNorm

@[expose] public section

/-!
# `R18` Step 7c2a2: `R12` Exclusion 1 — Vanishing Mass of Uncut Pairs (`μ(N_{a, D_n} = 0) → 0`)

Proves `uncut_selection_tendsto_zero` (`R12` eq. (2)): on any `SlowCutoffSubseq` with strict
exponent loss, under `RegularProfilesProp` and `VariableLabelRigidityProp`, for every fixed
`a > 1`, `(highPairMeas (L.SL (S.sub' n)) (S.J_seq n) { p | valleyCount ... a (S.D_seq n) p = 0 }).toReal → 0`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## `R12` Exclusion 1: `μ(N_{a, D_n} = 0) → 0` for Every Fixed `a > 1` (`R12` Eq. (2)) -/

/-- **Exclusion 1 (`R12` eq. (2))**: on any `SlowCutoffSubseq` with strict exponent loss, under
`RegularProfilesProp` and `VariableLabelRigidityProp`, for every fixed `a > 1`, the `highPairMeas`
mass of uncut pairs `{ p | valleyCount SL a (D_seq n) p = 0 }` tends to `0`. -/
theorem uncut_selection_tendsto_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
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
    {a : ℝ} (ha : 1 < a) :
    Tendsto (fun n => (highPairMeas (L.SL (S.sub' n)) (S.J_seq n)
      { p | valleyCount (L.SL (S.sub' n)) a (S.D_seq n) p = 0 }).toReal) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ₀, hδ₀_pos, hfreq⟩ := hnot
  -- Extract a strictly increasing subsequence `φ` past `N_init` (where `1 ≤ J_seq, D_seq`) along which mass `≥ δ₀`!
  obtain ⟨N_init, hN_init⟩ := Filter.eventually_atTop.mp
    ((S.tendsto_J.eventually_ge_atTop 1).and (S.tendsto_D.eventually_ge_atTop 1))
  have hex_next : ∀ N : ℕ, ∃ m ≥ max N N_init, δ₀ ≤ (highPairMeas (L.SL (S.sub' m)) (S.J_seq m)
      { p | valleyCount (L.SL (S.sub' m)) a (S.D_seq m) p = 0 }).toReal := fun N => by
    obtain ⟨m, hmN, hdist⟩ := hfreq (max N N_init)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hdist
    exact ⟨m, hmN, hdist⟩
  let φ : ℕ → ℕ := Nat.rec (hex_next 0).choose (fun _ prev => (hex_next (prev + 1)).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    have := (hex_next (φ n + 1)).choose_spec.1; change φ n < (hex_next (φ n + 1)).choose; omega
  have hφ_ge_N : ∀ n, N_init ≤ φ n := fun n => by
    cases n with
    | zero => exact (le_max_right 0 N_init).trans (hex_next 0).choose_spec.1
    | succ k => exact (le_max_right (φ k + 1) N_init).trans (hex_next (φ k + 1)).choose_spec.1
  have hφ_ge : ∀ n, δ₀ ≤ (highPairMeas (L.SL (S.sub' (φ n))) (S.J_seq (φ n))
      { p | valleyCount (L.SL (S.sub' (φ n))) a (S.D_seq (φ n)) p = 0 }).toReal := fun n => by
    cases n with
    | zero => exact (hex_next 0).choose_spec.2
    | succ k => exact (hex_next (φ k + 1)).choose_spec.2
  let sub1 : ℕ → ℕ := fun n => S.sub' (φ n)
  let J1 : ℕ → ℝ := fun n => S.J_seq (φ n)
  let D1 : ℕ → ℝ := fun n => S.D_seq (φ n)
  let Sel : ℕ → Set (LiftState Torus × ℝ) := fun n => { p | valleyCount (L.SL (sub1 n)) a (D1 n) p = 0 }
  have hJ1_ge1 : ∀ n, 1 ≤ J1 n := fun n => (hN_init (φ n) (hφ_ge_N n)).1
  have hD1_ge1 : ∀ n, 1 ≤ D1 n := fun n => (hN_init (φ n) (hφ_ge_N n)).2
  have hJ1_top : Tendsto J1 atTop atTop := S.tendsto_J.comp hφ_mono.tendsto_atTop
  have hD1_top : Tendsto D1 atTop atTop := S.tendsto_D.comp hφ_mono.tendsto_atTop
  -- Build global bad sets `(B_lift n, B_torus n)` via `exists_globalBadTorus`.
  have hB_ex : ∀ n, ∃ (B_lift : ℕ → Set (ℝ × ℝ)) (B_torus : Set Torus),
      MeasurableSet B_torus ∧ (F.sec (ks (L.sub (sub1 n)))).prob B_torus = 0 ∧
      (∀ sh : Bool, (SD_all (sub1 n)).chartBadPer sh ⊆ B_lift 0) ∧
      (∀ (m : ℕ) (z : Torus) (q : ℝ × ℝ), z ∈ F.goodCarrier (ks (L.sub (sub1 n))) →
        q ∈ stepBall F (ks (L.sub (sub1 n))) z → q ∈ B_lift m → ∀ k_int : ℤ,
          ((stepMapReal F (ks (L.sub (sub1 n))) ((F.sec (ks (L.sub (sub1 n)))).sheet z) q).1 + (k_int : ℝ),
           (stepMapReal F (ks (L.sub (sub1 n))) ((F.sec (ks (L.sub (sub1 n)))).sheet z) q).2) ∈ B_lift (m + 1)) ∧
      (∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier (ks (L.sub (sub1 n))) → z' ∉ B_torus →
        (F.phaseLift (ks (L.sub (sub1 n))) z', (F.sec (ks (L.sub (sub1 n)))).energy z') ∉ B_lift m) :=
    fun n => exists_globalBadTorus (SD_all (sub1 n))
  choose B_lift B_torus hBm hB0_prob hB0 hB_step hB_avoid using hB_ex
  -- Verify peak-shift and level-shift variation via `peakShiftVar_le_of_valley_crossings`!
  have hvar_bd : ∀ (n : ℕ) {r : ℝ}, 0 ≤ r →
      let bound : ℝ := (4 / J1 n + 1 / min (J1 n) (D1 n) + 1 / D1 n) * (r * (5 + 24 * L.C₂))
      ((L.SL (sub1 n)).ν.prod (volume : Measure ℝ)
        (symmDiff ((fun q : LiftState Torus × ℝ => (q.1, q.2 + r)) ⁻¹' selPeakSet (L.SL (sub1 n)) (J1 n) (Sel n))
          (selPeakSet (L.SL (sub1 n)) (J1 n) (Sel n)))).toReal ≤ bound ∧
      (highPairMeas (L.SL (sub1 n)) (J1 n)
        (symmDiff (Sel n) (peakLevelShift (L.SL (sub1 n)) r ⁻¹' Sel n))).toReal ≤ bound := by
    intro n r hr
    have h1 := peakShiftVar_le_of_valley_crossings (L.SL (sub1 n)) hC₂ (hJ1_ge1 n) (hD1_ge1 n)
      (Sel := Sel n) (hSel := (measurableSet_singleton 0).preimage (measurable_valleyCount (L.SL (sub1 n)) a (D1 n)))
      (K_thr := 1) (c_thr := fun _ => a) ?_ hr
    · simpa only [Nat.cast_one] using h1
    · intro x H r' hr_inj hnoH hnoHr hr' hJH hHr p p' hdiff
      have hsp' := fromPeakEnd_spec (L.SL (sub1 n)) (q := (x, H + r')) hr_inj hnoHr (by linarith [hJ1_ge1 n]) hHr
      have hsp := fromPeakEnd_spec (L.SL (sub1 n)) (q := (x, H)) hr_inj hnoH (by linarith [hJ1_ge1 n])
        ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hHr)
      dsimp only at hsp' hsp
      set pk' := pairPeakIdx ((L.SL (sub1 n)).H p'.1) p'.1.2.2 p'.2
      set pk := pairPeakIdx ((L.SL (sub1 n)).H p.1) p.1.2.2 p.2
      have hx_eq' : liftShiftZ (pk' : ℤ) p'.1 = x := by
        have := congrArg Prod.fst hsp'.2.2.2.2.2; simpa [toPeakEnd, pk'] using this
      have hx_eq : liftShiftZ (pk : ℤ) p.1 = x := by
        have := congrArg Prod.fst hsp.2.2.2.2.2; simpa [toPeakEnd, pk] using this
      have hΔpk' : (L.SL (sub1 n)).H p'.1 (pk' : ℤ) - p'.2 = H + r' := by
        have := congrArg Prod.snd hsp'.2.2.2.2.2; simpa [toPeakEnd, pk'] using this
      have hΔpk : (L.SL (sub1 n)).H p.1 (pk : ℤ) - p.2 = H := by
        have := congrArg Prod.snd hsp.2.2.2.2.2; simpa [toPeakEnd, pk] using this
      have hrel_shift : ∀ (z : ℕ) (t : ℕ), (t : ℤ) - (pk : ℤ) = (z : ℤ) - (pk' : ℤ) →
          liftShiftZ (z : ℤ) p'.1 = liftShiftZ (t : ℤ) p.1 ∧
          (L.SL (sub1 n)).H p'.1 (z : ℤ) - p'.2 = (L.SL (sub1 n)).H p.1 (t : ℤ) - p.2 + r' := fun z t hzt => by
        have hls : liftShiftZ (z : ℤ) p'.1 = liftShiftZ (t : ℤ) p.1 := by
          have h1 : liftShiftZ ((z : ℤ) - (pk' : ℤ)) x = liftShiftZ (z : ℤ) p'.1 := by
            rw [← hx_eq', liftShiftZ_add]; congr 1; ring
          have h2 : liftShiftZ ((t : ℤ) - (pk : ℤ)) x = liftShiftZ (t : ℤ) p.1 := by
            rw [← hx_eq, liftShiftZ_add]; congr 1; ring
          rw [← h1, ← h2, hzt]
        have hH : (L.SL (sub1 n)).H (liftShiftZ (pk' : ℤ) p'.1) ((z : ℤ) - (pk' : ℤ)) =
            (L.SL (sub1 n)).H (liftShiftZ (pk : ℤ) p.1) ((t : ℤ) - (pk : ℤ)) := by rw [hx_eq', hx_eq, hzt]
        rw [H_shiftZ, H_shiftZ, sub_add_cancel, sub_add_cancel] at hH
        exact ⟨hls, by linarith⟩
      by_cases hpS : p ∈ Sel n
      · have hp'not : p' ∉ Sel n := hdiff.mp hpS
        obtain ⟨z, hz1, hz2, hz_gt, hz_le⟩ := (valleyCountPred_pos_iff _ _ _ _).mp (Nat.pos_of_ne_zero hp'not)
        left; refine ⟨z, hz1, hz2, hz_gt, ?_⟩
        rintro ⟨t, ht1, htlt, hzt⟩
        obtain ⟨hls, hΔeq⟩ := hrel_shift z t hzt
        have hrise : valleyRiseAt (L.SL (sub1 n)) p.1 (t : ℤ) = valleyRiseAt (L.SL (sub1 n)) p'.1 (z : ℤ) := by
          unfold valleyRiseAt; rw [hls]
        exact (valleyCountPred_eq_zero_iff _ _ _ _).mp hpS t ht1 htlt
          ⟨by change ENNReal.ofReal (D1 n) < valleyRiseAt _ _ _; rw [hrise]; exact hz_gt,
            by rw [hrise]; exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hz_le⟩
      · have hp'S : p' ∈ Sel n := by by_contra hno; exact hpS (hdiff.mpr hno)
        obtain ⟨t, ht1, ht2, ht_gt, ht_le⟩ := (valleyCountPred_pos_iff _ _ _ _).mp (Nat.pos_of_ne_zero hpS)
        have hlag_eq : pairLag ((L.SL (sub1 n)).H p.1) p.2 =
            firstDropSide ((L.SL (sub1 n)).H x) (-1) H + firstDropSide ((L.SL (sub1 n)).H x) 1 H :=
          (pairLag_eq_iff (by have := hsp.1; have := hsp.2.1; omega)).mpr hsp.2.2.1
        have hlag'_eq : pairLag ((L.SL (sub1 n)).H p'.1) p'.2 =
            firstDropSide ((L.SL (sub1 n)).H x) (-1) (H + r') + firstDropSide ((L.SL (sub1 n)).H x) 1 (H + r') :=
          (pairLag_eq_iff (by have := hsp'.1; have := hsp'.2.1; omega)).mpr hsp'.2.2.1
        have hmono_fds : ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
            firstDropSide ((L.SL (sub1 n)).H x) dir H ≤ firstDropSide ((L.SL (sub1 n)).H x) dir (H + r') := by
          intro dir hdir
          have hlt_per' : ENNReal.ofReal (H + r') < peakPersistSide ((L.SL (sub1 n)).H x) x.2.2 dir :=
            lt_of_lt_of_le hHr (by rcases hdir with rfl | rfl; exact min_le_left _ _; exact min_le_right _ _)
          have hlt_per : ENNReal.ofReal H < peakPersistSide ((L.SL (sub1 n)).H x) x.2.2 dir :=
            (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hlt_per'
          have hf' := firstDropSide_lt_peakPersist (by linarith [hJ1_ge1 n]) hlt_per'
          have hf := firstDropSide_lt_peakPersist (by linarith [hJ1_ge1 n]) hlt_per
          by_contra hgt; push Not at hgt
          have h1 := hf.2.2.1 (firstDropSide ((L.SL (sub1 n)).H x) dir (H + r')) hf'.1 hgt
          linarith [hf'.2.1]
        have hpk_le_pk' : pk ≤ pk' := by rw [hsp.2.2.2.1, hsp'.2.2.2.1]; exact hmono_fds (-1) (Or.inl rfl)
        have hrt_le_rt' : pairLag ((L.SL (sub1 n)).H p.1) p.2 - pk ≤ pairLag ((L.SL (sub1 n)).H p'.1) p'.2 - pk' := by
          rw [hlag_eq, hlag'_eq, hsp.2.2.2.1, hsp'.2.2.2.1]; have := hmono_fds 1 (Or.inr rfl); omega
        let z' : ℕ := t + (pk' - pk)
        have hz'1 : 1 ≤ z' := by omega
        have hz'lt : z' < pairLag ((L.SL (sub1 n)).H p'.1) p'.2 := by omega
        have hzt : (t : ℤ) - (pk : ℤ) = (z' : ℤ) - (pk' : ℤ) := by omega
        obtain ⟨hls, hΔeq⟩ := hrel_shift z' t hzt
        have hrise : valleyRiseAt (L.SL (sub1 n)) p'.1 (z' : ℤ) = valleyRiseAt (L.SL (sub1 n)) p.1 (t : ℤ) := by
          unfold valleyRiseAt; rw [hls]
        have hz'_not_cnt : ENNReal.ofReal a * valleyRiseAt (L.SL (sub1 n)) p.1 (t : ℤ) <
            ENNReal.ofReal ((L.SL (sub1 n)).H p.1 (t : ℤ) - p.2 + r') := by
          by_contra hle; push Not at hle
          exact (valleyCountPred_eq_zero_iff _ _ _ _).mp hp'S z' hz'1 hz'lt
            ⟨by change ENNReal.ofReal (D1 n) < valleyRiseAt _ _ _; rw [hrise]; exact ht_gt,
              by rw [hrise, hΔeq]; exact hle⟩
        have hb_fin : valleyRiseAt (L.SL (sub1 n)) p.1 (t : ℤ) ≠ ⊤ := by
          intro htop; rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne'] at hz'_not_cnt
          exact not_top_lt hz'_not_cnt
        set bt : ℝ := (valleyRiseAt (L.SL (sub1 n)) p.1 (t : ℤ)).toReal
        have hbt_eq : valleyRiseAt (L.SL (sub1 n)) p.1 (t : ℤ) = ENNReal.ofReal bt := (ENNReal.ofReal_toReal hb_fin).symm
        have hbt_nn : 0 ≤ bt := ENNReal.toReal_nonneg
        have hhi_t : (L.SL (sub1 n)).H p.1 (t : ℤ) - p.2 ≤ a * bt := by
          have h2 := ht_le; rw [hbt_eq, ← ENNReal.ofReal_mul (by linarith)] at h2
          exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) hbt_nn)).mp h2
        have hlo_t : a * bt - r' < (L.SL (sub1 n)).H p.1 (t : ℤ) - p.2 := by
          rw [hbt_eq, ← ENNReal.ofReal_mul (by linarith)] at hz'_not_cnt
          have hlag_ge2 : 2 ≤ pairLag ((L.SL (sub1 n)).H p.1) p.2 := by have := hsp.1; have := hsp.2.1; omega
          have hfp := isFinitePair_pairLag hlag_ge2
          have hΔpos : 0 < (L.SL (sub1 n)).H p.1 (t : ℤ) - p.2 := sub_pos.mpr (hfp.2.2.2 t ht1 ht2)
          have hlt := (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < (L.SL (sub1 n)).H p.1 (t : ℤ) - p.2 + r')).mp hz'_not_cnt
          linarith
        right; exact ⟨0, t, ht1, ht2, ht_gt, hlo_t, hhi_t⟩
  -- Deduce `hSel_peakVar` and `hSel_levelVar` from `hvar_bd`!
  have hbound_zero : ∀ r : ℝ, 0 ≤ r → Tendsto (fun n =>
      (4 / J1 n + 1 / min (J1 n) (D1 n) + 1 / D1 n) * (r * (5 + 24 * L.C₂))) atTop (𝓝 0) := fun r _ => by
    have hmin_top : Tendsto (fun n => min (J1 n) (D1 n)) atTop atTop :=
      tendsto_atTop.mpr fun B => (hJ1_top.eventually_ge_atTop B).and (hD1_top.eventually_ge_atTop B) |>.mono
        fun _ ⟨h1, h2⟩ => le_min h1 h2
    have h1 : Tendsto (fun n => 4 / J1 n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hJ1_top
    have h2 : Tendsto (fun n => 1 / min (J1 n) (D1 n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hmin_top
    have h3 : Tendsto (fun n => 1 / D1 n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hD1_top
    simpa only [add_zero, zero_mul] using ((h1.add h2).add h3).mul_const (r * (5 + 24 * L.C₂))
  let κ : ℝ := min (1 / 4 : ℝ) ((a - 1) / (4 * a))
  have hκ_pos : 0 < κ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hκ_lt1 : κ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hκ_quarter : κ ≤ 1 / 4 := min_le_left _ _
  have hlam_le : 1 + 1 / a ≤ 2 - 4 * κ := by
    have h1 : κ ≤ (a - 1) / (4 * a) := min_le_right _ _
    have h2 : 4 * κ ≤ (a - 1) / a := by
      have hpos : (0 : ℝ) < a := by linarith
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * a)).mp h1
      rw [le_div_iff₀ hpos]; linarith
    have h3 : 1 + 1 / a = 2 - (a - 1) / a := by field_simp [(by linarith : a ≠ 0)]; ring
    linarith
  -- Construct `SinglePeakArmHyp` and apply `singlePeak_armHyp_contradiction`!
  have H : SinglePeakArmHyp L sub1 J1 Sel :=
    { strictMono_sub' := S.strictMono_sub'.comp hφ_mono
      hJ_pos := fun n => lt_of_lt_of_le zero_lt_one (hJ1_ge1 n)
      hJ_top := hJ1_top
      hwidth_L1 := S.tendsto_width_L1.comp hφ_mono.tendsto_atTop
      hSel_m := fun n => (measurableSet_singleton 0).preimage (measurable_valleyCount (L.SL (sub1 n)) a (D1 n))
      δ₀ := δ₀
      hδ₀ := hδ₀_pos
      hSel_mass := fun n => by
        have hlt_top : highPairMeas (L.SL (sub1 n)) (J1 n) (Sel n) ≠ ⊤ := by
          have hle : highPairMeas (L.SL (sub1 n)) (J1 n) (Sel n) ≤ pairMeas (L.SL (sub1 n)) univ := by
            have hdom_m : MeasurableSet { p : LiftState Torus × ℝ |
                2 ≤ pairLag ((L.SL (sub1 n)).H p.1) p.2 ∧ J1 n ≤ pairHeight ((L.SL (sub1 n)).H p.1) p.2 } :=
              (measurableSet_le measurable_const (measurable_pairLag _)).inter
                (measurableSet_le measurable_const (measurable_pairHeight _))
            rw [highPairMeas, Measure.restrict_apply' hdom_m, pairMeas, Measure.restrict_apply_univ]
            exact measure_mono fun p hp => hp.2.1
          exact (lt_of_le_of_lt hle (pairMeas_univ_lt_top _)).ne
        rw [← ENNReal.ofReal_toReal hlt_top]
        exact ENNReal.ofReal_le_ofReal (hφ_ge n)
      hSel_peakVar := fun r => squeeze_zero (fun _ => ENNReal.toReal_nonneg)
        (fun n => (hvar_bd n (Nat.cast_nonneg r)).1) (hbound_zero (r : ℝ) (Nat.cast_nonneg r))
      hSel_levelVar := fun r hr => squeeze_zero (fun _ => ENNReal.toReal_nonneg)
        (fun n => (hvar_bd n hr.le).2) (hbound_zero r hr.le)
      M₀ := M₀, M_area := M_area, SD := fun n => SD_all (sub1 n),
      B_lift := B_lift, B_torus := B_torus, hB0 := hB0, hB_step := hB_step, hB_avoid := hB_avoid,
      κ := κ, hκ_pos := hκ_pos, hκ_lt1 := hκ_lt1,
      tight_good := fun ε hε => by
        let ε_pair : ℝ := ε * δ₀ / 2
        have hεp_pos : 0 < ε_pair := by positivity
        obtain ⟨d₀, hd₀⟩ := S.valley_bin_tail (ε_pair / (2 * a)) (by positivity)
        have htail_ev := hφ_mono.tendsto_atTop.eventually (hd₀ d₀ le_rfl)
        obtain ⟨C_B, C_T, L_cut0, hCB6, hCT2, hL0_ge2, htri_unif, hbase_unif⟩ :=
          exists_uniform_baseGoodPair (F := F) (M₀ := M₀) (M_area := M_area) (C₁ := L.C₁)
            hC₂ (W_const := 2) (m_min := 2) (ε := ε_pair / 2) (by norm_num) le_rfl (by positivity)
        let m_cut : ℝ := max (L_cut0 : ℝ) (shapeBlockCutoff C_B (d₀ : ℝ) κ)
        let M_cut : ℝ := armPropCutoff κ C_B C_T (1 / 2) m_cut
        let L_max : ℕ := Nat.ceil ((C_B * (M_cut + C_B)) ^ (5 / 4 : ℝ))
        let B_term : ℝ := max 2 (C_B * (2 + (L_max : ℝ)) ^ C_B)
        let M_end : ℝ := max M_cut C_B
        choose GoodDisk hGDm hGDsub hGDdisk hGDprob using fun n =>
          hbase_unif (SD_all (sub1 n)) (L.SL (sub1 n)) (hBm n) (hB0_prob n)
        let G : ℕ → Set (LiftState Torus × ℝ) := fun n =>
          BaseGoodPairSet (SD_all (sub1 n)) (L.SL (sub1 n)) (B_torus n) (GoodDisk n) C_B ∩
          { p | Function.Injective p.1.2.2 } ∩
          { p | valleyCount (L.SL (sub1 n)) a (d₀ : ℝ) p = 0 } ∩
          { p | peakStepThresh C_B κ ≤ pairHeight ((L.SL (sub1 n)).H p.1) p.2 }
        refine ⟨C_B, C_T, 2, m_cut, B_term, M_end, L_max, G,
          by linarith, hCT2, by norm_num, le_max_left _ _,
          le_trans (by linarith) (le_max_right M_cut C_B), le_rfl, le_max_left _ _, ?_, ?_, ?_⟩
        · intro n
          obtain ⟨hm_inj, _, _, _⟩ := prod_null_tie_and_inj (L.SL (sub1 n))
          exact (((measurableSet_baseGoodPairSet _ _ (hBm n) (hGDm n) C_B).inter
            (hm_inj.preimage measurable_fst)).inter
            ((measurableSet_singleton 0).preimage (measurable_valleyCount (L.SL (sub1 n)) a (d₀ : ℝ)))).inter
            (measurableSet_le measurable_const (measurable_pairHeight (L.SL (sub1 n))))
        · intro n p ⟨⟨⟨hpB, hrinj⟩, hunc_d⟩, hpk_ge⟩
          have hcons : IsConsistentSectionOrbit F (ks (L.sub (sub1 n))) p.1.1 ((L.SL (sub1 n)).H p.1) p.1.2.1 :=
            BaseGoodPairSet.hcons hpB
          have hlag : 2 ≤ pairLag ((L.SL (sub1 n)).H p.1) p.2 := hpB.1
          have hstep_poly := hpB.2.2.2.2.2.2.2.2.1
          have hdepth := hpB.2.2.2.2.2.2.2.2.2
          have htri_p : ∀ {a' b' : ℕ} {m : ℝ}, a' ≤ pairLag ((L.SL (sub1 n)).H p.1) p.2 →
              b' ≤ pairLag ((L.SL (sub1 n)).H p.1) p.2 →
              (∀ i : ℕ, min a' b' ≤ i → i ≤ max a' b' → m ≤ (L.SL (sub1 n)).H p.1 (i : ℤ) - p.2) →
              eucOpNorm (transferMat (F.sec (ks (L.sub (sub1 n)))).returnDeriv p.1.1 (a' : ℤ) (b' : ℤ)) ≤
                C_T * (2 + |m|) ^ C_T * Real.exp (((L.SL (sub1 n)).H p.1 (a' : ℤ) - p.2) +
                  ((L.SL (sub1 n)).H p.1 (b' : ℤ) - p.2) - 2 * m) :=
            htri_unif (SD_all (sub1 n)) hcons hstep_poly hdepth
          have hdisk_mono : ∀ {e_ext : ℤ},
              HasScaleTransferDisks F (ks (L.sub (sub1 n))) p.1.1 e_ext 2 (L_cut0 : ℝ) →
              HasScaleTransferDisks F (ks (L.sub (sub1 n))) p.1.1 e_ext 2 m_cut :=
            fun h m hm => h m ((le_max_left (L_cut0 : ℝ) _).trans hm)
          have hdisk0 : HasScaleTransferDisks F (ks (L.sub (sub1 n))) p.1.1 0 2 m_cut :=
            hdisk_mono ((SD_all (sub1 n)).hasScaleTransferDisks_at_ext
              (fun t => (hcons.2 t).1) (fun t => (hcons.2 t).2.2.1) (hGDdisk n _ hpB.2.2.2.2.1))
          have hdiskj : HasScaleTransferDisks F (ks (L.sub (sub1 n))) p.1.1 (pairLag ((L.SL (sub1 n)).H p.1) p.2 : ℤ) 2 m_cut :=
            hdisk_mono ((SD_all (sub1 n)).hasScaleTransferDisks_at_ext
              (fun t => (hcons.2 t).1) (fun t => (hcons.2 t).2.2.1) (hGDdisk n _ hpB.2.2.2.2.2.1))
          have hstep_L : ∀ i : ℤ, 0 ≤ i → i ≤ (L_max : ℤ) →
              (F.sec (ks (L.sub (sub1 n)))).stepBound (p.1.1 i) ≤ B_term := fun i hi1 hi2 => by
            have h1 := hstep_poly i
            have hmin : (min i.natAbs (i - (pairLag ((L.SL (sub1 n)).H p.1) p.2 : ℤ)).natAbs : ℝ) ≤ (L_max : ℝ) := by
              have : min i.natAbs (i - (pairLag ((L.SL (sub1 n)).H p.1) p.2 : ℤ)).natAbs ≤ L_max :=
                (min_le_left _ _).trans (by omega)
              exact_mod_cast this
            exact (h1.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by linarith))).trans (le_max_right _ _)
          have hstep_R : ∀ i : ℤ, ((pairLag ((L.SL (sub1 n)).H p.1) p.2 : ℤ) - (L_max : ℤ)) ≤ i →
              i ≤ (pairLag ((L.SL (sub1 n)).H p.1) p.2 : ℤ) →
              (F.sec (ks (L.sub (sub1 n)))).stepBound (p.1.1 i) ≤ B_term := fun i hi1 hi2 => by
            have h1 := hstep_poly i
            have hmin : (min i.natAbs (i - (pairLag ((L.SL (sub1 n)).H p.1) p.2 : ℤ)).natAbs : ℝ) ≤ (L_max : ℝ) := by
              have : min i.natAbs (i - (pairLag ((L.SL (sub1 n)).H p.1) p.2 : ℤ)).natAbs ≤ L_max :=
                (min_le_right _ _).trans (by omega)
              exact_mod_cast this
            exact (h1.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by linarith))).trans (le_max_right _ _)
          have hΔ0 : |(L.SL (sub1 n)).H p.1 0 - p.2| ≤ M_end := by
            rw [(L.SL (sub1 n)).H_zero, zero_sub, abs_neg]
            exact hpB.2.2.2.2.2.2.1.trans (le_max_right _ _)
          have hΔj : |(L.SL (sub1 n)).H p.1 (pairLag ((L.SL (sub1 n)).H p.1) p.2 : ℤ) - p.2| ≤ M_end := by
            rw [abs_sub_comm]; exact hpB.2.2.2.2.2.2.2.1.trans (le_max_right _ _)
          have hpk_lt : pairPeakIdx ((L.SL (sub1 n)).H p.1) p.1.2.2 p.2 < pairLag ((L.SL (sub1 n)).H p.1) p.2 := by
            dsimp only [pairPeakIdx]; simp only [hlag, ↓reduceIte]
            have := lexMaxIdx_le ((L.SL (sub1 n)).H p.1) p.1.2.2 1 (pairLag ((L.SL (sub1 n)).H p.1) p.2 - 2); omega
          have hΔpk_eq : (L.SL (sub1 n)).H p.1 (pairPeakIdx ((L.SL (sub1 n)).H p.1) p.1.2.2 p.2 : ℤ) - p.2 =
              pairHeight ((L.SL (sub1 n)).H p.1) p.2 := (toPeakEnd_spec (L.SL (sub1 n)) hrinj hlag).2.1
          have hstep_pk : (F.sec (ks (L.sub (sub1 n)))).stepBound (p.1.1 (pairPeakIdx ((L.SL (sub1 n)).H p.1) p.1.2.2 p.2 : ℤ)) <
              Real.exp ((1 - 14 * armPropEps κ) *
                ((L.SL (sub1 n)).H p.1 (pairPeakIdx ((L.SL (sub1 n)).H p.1) p.1.2.2 p.2 : ℤ) - p.2)) :=
            stepBound_pk_lt_of_depth hCB6 hκ_pos hκ_lt1 hpk_lt.le hstep_poly hdepth (hΔpk_eq ▸ hpk_ge)
          -- Build `hblk` via `hasArmBlockChain_of_shape_bound` on `ArmBlockCtx`!
          have hblk : ∀ isLeft : Bool,
              let j := pairLag ((L.SL (sub1 n)).H p.1) p.2
              let pk := pairPeakIdx ((L.SL (sub1 n)).H p.1) p.1.2.2 p.2
              let Δ (i : ℕ) := (L.SL (sub1 n)).H p.1 (i : ℤ) - p.2
              let T (a' b' : ℕ) := transferMat (F.sec (ks (L.sub (sub1 n)))).returnDeriv p.1.1 (a' : ℤ) (b' : ℤ)
              HasArmBlockChain Δ T j pk (if isLeft then 0 else j) κ M_cut := fun isLeft => by
            let pk := pairPeakIdx ((L.SL (sub1 n)).H p.1) p.1.2.2 p.2
            let e_pk := p.1.2.1 (pk : ℤ)
            have he_unit : normSq2 e_pk = 1 := by
              have h1 := (hcons.2 (pk : ℤ)).2.2.2.2.1
              have h0 := Real.sq_sqrt (show 0 ≤ normSq2 e_pk by unfold normSq2; positivity)
              change Real.sqrt (normSq2 e_pk) = 1 at h1; rw [h1, one_pow] at h0; exact h0.symm
            let ctx0 : ArmBlockCtx (SD_all (sub1 n)) :=
              { orb := p.1.1, H := (L.SL (sub1 n)).H p.1, e := p.1.2.1, hcons := hcons,
                j := pairLag ((L.SL (sub1 n)).H p.1) p.2, hj2 := hlag, p := pk, hpj := hpk_lt.le,
                hdense := fun i _ _ => hpB.2.2.1 i, u := p.2, v := peakCoordAxis e_pk,
                hv := by unfold norm2; rw [normSq2_peakCoordAxis, Real.sqrt_one],
                d := det2 e_pk (peakCoordAxis e_pk), d_min := 1 / 2, hd_min_pos := by norm_num,
                hd_ge := by
                  have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
                  have hinv : (1 / 2 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
                    rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr zero_lt_two) hsq2
                  exact (hinv.trans (det2_peakCoordAxis_bounds he_unit).1).trans (le_abs_self _),
                hdet_pk := rfl, C_B := C_B, hCB := by linarith, C_T := C_T, hCT := hCT2,
                htri := htri_p, hdepth := hdepth, κ := κ, hκ_pos := hκ_pos, hκ_lt1 := hκ_lt1,
                W_const := 2, hW1 := by norm_num, m_cut := m_cut, hdisk0 := hdisk0, hdiskj := hdiskj }
            exact hasArmBlockChain_of_shape_bound (L.SL (sub1 n)) (ctx := ctx0) rfl rfl hCB6 hstep_poly
              (Nat.cast_nonneg d₀) hκ_quarter hlam_le (le_max_right _ _)
              (uncut_shape_of_valleyCount_zero (L.SL (sub1 n)) hlag hrinj ha (Nat.cast_nonneg d₀) hunc_d) isLeft
          exact ⟨hlag, hcons, fun i _ _ => hpB.2.2.1 i, hpB.2.2.2.1 _, htri_p, hdepth, hdisk0, hdiskj,
            hblk, hstep_L, hstep_R, hΔ0, hΔj, hstep_pk⟩
        · -- Eventually `normSelMeas (G n)ᶜ ≤ ofReal ε`!
          filter_upwards [htail_ev, hJ1_top.eventually_ge_atTop (peakStepThresh C_B κ),
            hD1_top.eventually_ge_atTop (d₀ : ℝ)] with n htail hJ_big hD_big
          have hband_le : pairMeas (L.SL (sub1 n)) { p | valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n) p ≠ 0 } ≤
              ENNReal.ofReal (ε_pair / 2) := by
            let P_band : LiftState Torus → Prop := fun x =>
              ENNReal.ofReal (d₀ : ℝ) < valleySmallerRise ((L.SL (sub1 n)).H x) x.2.2 ∧
              valleySmallerRise ((L.SL (sub1 n)).H x) x.2.2 ≤ ENNReal.ofReal (D1 n)
            have hPm : MeasurableSet { x | P_band x } :=
              (measurableSet_lt measurable_const (measurable_valleySmallerRise _)).inter
                (measurableSet_le (measurable_valleySmallerRise _) measurable_const)
            have hmarkov : pairMeas (L.SL (sub1 n)) { p | valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n) p ≠ 0 } ≤
                ∫⁻ p, (valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n) p : ℝ≥0∞) ∂(pairMeas (L.SL (sub1 n))) := by
              have h1 := mul_meas_ge_le_lintegral₀ (μ := pairMeas (L.SL (sub1 n)))
                ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
                  (measurable_valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n))).aemeasurable 1
              rw [one_mul] at h1
              exact (measure_mono fun p hp => by
                have hpos : 1 ≤ valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n) p := Nat.pos_of_ne_zero hp
                change (1 : ℝ≥0∞) ≤ (valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n) p : ℝ≥0∞)
                exact_mod_cast hpos).trans h1
            have hint := lintegral_valleyCountPred_le (L.SL (sub1 n)) hPm (by linarith : 0 ≤ a)
            let Q_band : Set (LiftState Torus) := { x : LiftState Torus |
              (d₀ : ℝ) < (valleySmallerRise ((L.SL (sub1 n)).H x) x.2.2).toReal ∧
              (valleySmallerRise ((L.SL (sub1 n)).H x) x.2.2).toReal ≤ D1 n }
            have hQm : MeasurableSet Q_band :=
              (measurableSet_lt measurable_const (ENNReal.measurable_toReal.comp (measurable_valleySmallerRise _))).inter
                (measurableSet_le (ENNReal.measurable_toReal.comp (measurable_valleySmallerRise _)) measurable_const)
            have hset_ae : ∫⁻ x in { x | P_band x }, valleySmallerRise ((L.SL (sub1 n)).H x) x.2.2 ∂(L.SL (sub1 n)).ν ≤
                ∫⁻ x in Q_band, valleySmallerRise ((L.SL (sub1 n)).H x) x.2.2 ∂(L.SL (sub1 n)).ν := by
              rw [← lintegral_indicator hPm, ← lintegral_indicator hQm]
              refine lintegral_mono_ae ((ae_firstLowerDist_left_pos (L.SL (sub1 n))).2.mono fun x hxfin => ?_)
              by_cases hxP : x ∈ { x | P_band x }
              · have hxQ : x ∈ Q_band := by
                  have hb_eq : valleySmallerRise ((L.SL (sub1 n)).H x) x.2.2 =
                      ENNReal.ofReal (valleySmallerRise ((L.SL (sub1 n)).H x) x.2.2).toReal := (ENNReal.ofReal_toReal hxfin).symm
                  obtain ⟨h1, h2⟩ := hxP
                  rw [hb_eq] at h1 h2
                  exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg d₀)).mp h1,
                    (ENNReal.ofReal_le_ofReal_iff (by linarith [hD1_ge1 n])).mp h2⟩
                rw [Set.indicator_of_mem hxP, Set.indicator_of_mem hxQ]
              · rw [Set.indicator_of_notMem hxP]; exact bot_le
            refine hmarkov.trans (hint.trans ((mul_le_mul_of_nonneg_left (hset_ae.trans htail) bot_le).trans ?_))
            rw [← ENNReal.ofReal_mul (by linarith)]
            exact ENNReal.ofReal_le_ofReal (by field_simp [(by linarith : a ≠ 0)]; linarith)
          have hSel_diff : highPairMeas (L.SL (sub1 n)) (J1 n) ((G n)ᶜ ∩ Sel n) ≤ ENNReal.ofReal ε_pair := by
            obtain ⟨_, hnull_inj, _, _⟩ := prod_null_tie_and_inj (L.SL (sub1 n))
            have hsub : (G n)ᶜ ∩ Sel n ∩ { p | 2 ≤ pairLag ((L.SL (sub1 n)).H p.1) p.2 ∧
                J1 n ≤ pairHeight ((L.SL (sub1 n)).H p.1) p.2 } ⊆
                (BaseGoodPairSet (SD_all (sub1 n)) (L.SL (sub1 n)) (B_torus n) (GoodDisk n) C_B)ᶜ ∪
                { p | ¬ Function.Injective p.1.2.2 } ∪
                { p | valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n) p ≠ 0 } := by
              intro p ⟨⟨hnotG, hpSel⟩, _, hH_ge⟩
              by_contra hnone
              simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hnone
              rcases hnone with ⟨⟨hpB, hrinj⟩, hband0⟩
              apply hnotG
              refine ⟨⟨⟨hpB, hrinj⟩, ?_⟩, hJ_big.trans hH_ge⟩
              exact (valleyCountPred_eq_zero_iff _ _ _ _).mpr fun z hz1 hz2 ⟨hgt_d, hle_a⟩ => by
                by_cases hle_D : valleyRiseAt (L.SL (sub1 n)) p.1 (z : ℤ) ≤ ENNReal.ofReal (D1 n)
                · exact (valleyCountPred_eq_zero_iff _ _ _ _).mp hband0 z hz1 hz2 ⟨⟨hgt_d, hle_D⟩, hle_a⟩
                · exact (valleyCountPred_eq_zero_iff _ _ _ _).mp hpSel z hz1 hz2 ⟨lt_of_not_ge hle_D, hle_a⟩
            have h1 : highPairMeas (L.SL (sub1 n)) (J1 n) ((G n)ᶜ ∩ Sel n) ≤
                pairMeas (L.SL (sub1 n)) ((BaseGoodPairSet (SD_all (sub1 n)) (L.SL (sub1 n)) (B_torus n) (GoodDisk n) C_B)ᶜ ∪
                  { p | ¬ Function.Injective p.1.2.2 } ∪
                  { p | valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n) p ≠ 0 }) := by
              have hdom_m : MeasurableSet { p : LiftState Torus × ℝ |
                  2 ≤ pairLag ((L.SL (sub1 n)).H p.1) p.2 ∧ J1 n ≤ pairHeight ((L.SL (sub1 n)).H p.1) p.2 } :=
                (measurableSet_le measurable_const (measurable_pairLag _)).inter
                  (measurableSet_le measurable_const (measurable_pairHeight _))
              rw [highPairMeas, Measure.restrict_apply' hdom_m,
                pairMeas, Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag _))]
              exact measure_mono fun p ⟨h1, h2⟩ => ⟨hsub ⟨h1, h2⟩, h2.1⟩
            have hnull_p : pairMeas (L.SL (sub1 n)) { p | ¬ Function.Injective p.1.2.2 } = 0 := by
              rw [pairMeas, Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag _))]
              exact measure_mono_null inter_subset_left hnull_inj
            refine h1.trans (((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
              (add_le_add (hGDprob n) (le_of_eq hnull_p))) hband_le)).trans ?_)
            rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
          unfold normSelMeas
          have hSel_mn : MeasurableSet (Sel n) :=
            (measurableSet_singleton 0).preimage (measurable_valleyCount (L.SL (sub1 n)) a (D1 n))
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hSel_mn]
          have hmass_ge : ENNReal.ofReal δ₀ ≤ highPairMeas (L.SL (sub1 n)) (J1 n) (Sel n) := by
            have hlt_top : highPairMeas (L.SL (sub1 n)) (J1 n) (Sel n) ≠ ⊤ := by
              have hle : highPairMeas (L.SL (sub1 n)) (J1 n) (Sel n) ≤ pairMeas (L.SL (sub1 n)) univ := by
                have hdom_m : MeasurableSet { p : LiftState Torus × ℝ |
                    2 ≤ pairLag ((L.SL (sub1 n)).H p.1) p.2 ∧ J1 n ≤ pairHeight ((L.SL (sub1 n)).H p.1) p.2 } :=
                  (measurableSet_le measurable_const (measurable_pairLag _)).inter
                    (measurableSet_le measurable_const (measurable_pairHeight _))
                rw [highPairMeas, Measure.restrict_apply' hdom_m, pairMeas, Measure.restrict_apply_univ]
                exact measure_mono fun p hp => hp.2.1
              exact (lt_of_le_of_lt hle (pairMeas_univ_lt_top _)).ne
            rw [← ENNReal.ofReal_toReal hlt_top]; exact ENNReal.ofReal_le_ofReal (hφ_ge n)
          have hinv_le : (highPairMeas (L.SL (sub1 n)) (J1 n) (Sel n))⁻¹ ≤ (ENNReal.ofReal δ₀)⁻¹ :=
            ENNReal.inv_le_inv.mpr hmass_ge
          refine (mul_le_mul' hinv_le hSel_diff).trans ?_
          rw [← ENNReal.ofReal_inv_of_pos hδ₀_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ₀_pos.le)]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [ε_pair]; field_simp [hδ₀_pos.ne']; linarith) }
  exact singlePeak_armHyp_contradiction hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim L hℓ_nn hℓ_lt hRP hVLR H

end

end SmallParameterStandardMap.TwoPeak.R18
