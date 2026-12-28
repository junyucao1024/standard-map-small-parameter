module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c3b2_AngleSelection

@[expose] public section

/-!
# `R18` Step 7c3b3: `R12` Exclusion 2 — Transverse Angle Concentration (`|log |σ|| / b → 0`)

Proves `valley_transverse_angle_tendsto_zero` (`R12` eq. (6)):
for every `ε > 0`,
`(valleyMeas (L.SL (S.sub' n)) (S.D_seq n) { q | σ(q.1) = 0 ∨ ε * b₀(q.1) < |log |σ(q.1)|| }).toReal → 0`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Lower tail of `|σ|` vanishes (`R12` L143–160): for `0 < η < 1 / 20`,
`ω_n{ |σ| ≤ exp(-η * b₀) } → 0`. -/
private lemma valley_angle_lower_tendsto_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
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
    {η : ℝ} (hη_pos : 0 < η) (hη_hi : η < 1 / 20) :
    Tendsto (fun n => (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
      { q | |valleyTransverseDet (L.SL (S.sub' n)) q.1| ≤
        Real.exp (-η * (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) }).toReal) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ_v, hδv_pos, hfreq⟩ := hnot
  have hsat_lim := saturation_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  have h7a_lim := valley_side_shape_7a_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  let L_lim : ℝ := ((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2
  have hL_pos : 0 < L_lim := by
    have hlt_top : limitingMeanExponent D_plus D_minus C ≠ ⊤ := (limitingMeanExponent_lt_top D_plus D_minus hC).ne
    have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hlt_top).mpr hℓ_lt
    rw [ENNReal.toReal_ofReal hℓ_nn] at hlt
    dsimp only [L_lim]; linarith
  let a : ℝ := 1 + (η * δ_v) / (100 * (L_lim + 1))
  have ha_gt1 : 1 < a := by
    dsimp only [a]
    have : 0 < (η * δ_v) / (100 * (L_lim + 1)) := by positivity
    linarith
  let δ₀ : ℝ := η * δ_v / 100
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hGood_ev : ∀ᶠ n in atTop,
      1 ≤ S.J_seq n ∧ 1 ≤ S.D_seq n ∧ S.J_seq n ≤ S.D_seq n ∧
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n) univ).toReal ≤ L_lim + 1 ∧
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n) { q | ¬ HasSideShape7a (L.SL (S.sub' n)) q.1 }).toReal < δ_v / 4 ∧
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
        { q | valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2 ≤ ENNReal.ofReal (50 * S.D_seq n) }).toReal < δ_v / 4 ∧
      2 * (S.J_seq n * (5 + 24 * L.C₂) / S.D_seq n) +
      2 * (highPairMeas (L.SL (S.sub' n)) (S.J_seq n)
        { p | valleyCount (L.SL (S.sub' n)) 1 (S.D_seq n) p = 0 }).toReal < η * δ_v / 400 := by
    filter_upwards [S.tendsto_J.eventually_ge_atTop 1, S.tendsto_D.eventually_ge_atTop 1,
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp S.tendsto_J_div_D 1 zero_lt_one),
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hsat_lim.2.1 1 zero_lt_one),
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp h7a_lim (δ_v / 4) (by positivity)),
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hsat_lim.2.2.1 50 (by norm_num)) (δ_v / 4) (by positivity)),
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hsat_lim.1 (η * δ_v / 400) (by positivity))] with
      n hJ1 hD1 hdiv hω h7a h50 herr
    rw [Real.dist_eq, sub_zero] at hdiv h7a h50 herr
    rw [Real.dist_eq] at hω
    exact ⟨hJ1, hD1, ((div_lt_one (by linarith)).mp (abs_lt.mp hdiv).2).le, by dsimp only [L_lim]; linarith [(abs_lt.mp hω).2],
      (abs_lt.mp h7a).2, (abs_lt.mp h50).2, (abs_lt.mp herr).2⟩
  obtain ⟨N_init, hN_init⟩ := Filter.eventually_atTop.mp hGood_ev
  have hex_next : ∀ N : ℕ, ∃ m ≥ max N N_init, δ_v ≤ (valleyMeas (L.SL (S.sub' m)) (S.D_seq m)
      { q | |valleyTransverseDet (L.SL (S.sub' m)) q.1| ≤
        Real.exp (-η * (valleySmallerRise ((L.SL (S.sub' m)).H q.1) q.1.2.2).toReal) }).toReal := fun N => by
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
  have hφ_ge : ∀ n, δ_v ≤ (valleyMeas (L.SL (S.sub' (φ n))) (S.D_seq (φ n))
      { q | |valleyTransverseDet (L.SL (S.sub' (φ n))) q.1| ≤
        Real.exp (-η * (valleySmallerRise ((L.SL (S.sub' (φ n))).H q.1) q.1.2.2).toReal) }).toReal := fun n => by
    cases n with
    | zero => exact (hex_next 0).choose_spec.2
    | succ k => exact (hex_next (φ k + 1)).choose_spec.2
  let sub1 : ℕ → ℕ := fun n => S.sub' (φ n)
  let J1 : ℕ → ℝ := fun n => S.J_seq (φ n)
  let D1 : ℕ → ℝ := fun n => S.D_seq (φ n)
  let Sel : ℕ → Set (LiftState Torus × ℝ) := fun n => smallAngleSel (L.SL (sub1 n)) a (D1 n) η
  have hJ1_top : Tendsto J1 atTop atTop := S.tendsto_J.comp hφ_mono.tendsto_atTop
  have hD1_top : Tendsto D1 atTop atTop := S.tendsto_D.comp hφ_mono.tendsto_atTop
  have hSel_mass : ∀ n, ENNReal.ofReal δ₀ ≤ highPairMeas (L.SL (sub1 n)) (J1 n) (Sel n) := fun n => by
    obtain ⟨hJ1, _, hJD, hω_le, h7a_lt, h50_lt, herr_lt⟩ := hN_init (φ n) (hφ_ge_N n)
    exact smallAngleSel_mass_ge (L.SL (sub1 n)) hC₂ hJ1 hJD hη_pos hη_hi hδv_pos (by linarith) rfl
      hω_le h7a_lt h50_lt herr_lt (hφ_ge n)
  have hbound_zero : ∀ r : ℝ, 0 ≤ r → Tendsto (fun n =>
      (4 / J1 n + 1 / min (J1 n) (D1 n) + (3 : ℝ) / D1 n) * (r * (5 + 24 * L.C₂))) atTop (𝓝 0) := fun r _ => by
    have hmin_top : Tendsto (fun n => min (J1 n) (D1 n)) atTop atTop :=
      tendsto_atTop.mpr fun B => (hJ1_top.eventually_ge_atTop B).and (hD1_top.eventually_ge_atTop B) |>.mono
        fun _ ⟨h1, h2⟩ => le_min h1 h2
    have h1 : Tendsto (fun n => 4 / J1 n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hJ1_top
    have h2 : Tendsto (fun n => 1 / min (J1 n) (D1 n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hmin_top
    have h3 : Tendsto (fun n => (3 : ℝ) / D1 n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hD1_top
    simpa only [add_zero, zero_mul] using ((h1.add h2).add h3).mul_const (r * (5 + 24 * L.C₂))
  choose B_lift B_torus hBm hB0_prob hB0 hB_step hB_avoid using fun n => exists_globalBadTorus (SD_all (sub1 n))
  let κ : ℝ := min (min (1 / 4 : ℝ) ((a - 1) / (4 * a))) (η / 10)
  have hκ_pos : 0 < κ := lt_min (lt_min (by norm_num) (div_pos (by linarith) (by linarith))) (by positivity)
  have hκ_lt1 : κ < 1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have H : SinglePeakArmHyp L sub1 J1 Sel :=
    { strictMono_sub' := S.strictMono_sub'.comp hφ_mono
      hJ_pos := fun n => lt_of_lt_of_le zero_lt_one (hN_init (φ n) (hφ_ge_N n)).1
      hJ_top := hJ1_top
      hwidth_L1 := S.tendsto_width_L1.comp hφ_mono.tendsto_atTop
      hSel_m := fun n => measurableSet_smallAngleSel (L.SL (sub1 n)) a (D1 n) η
      δ₀ := δ₀, hδ₀ := hδ₀_pos, hSel_mass := hSel_mass
      hSel_peakVar := fun r => squeeze_zero (fun _ => ENNReal.toReal_nonneg)
        (fun n => (smallAngleSel_peakShiftVar_le (L.SL (sub1 n)) hC₂ (hN_init (φ n) (hφ_ge_N n)).1
          (hN_init (φ n) (hφ_ge_N n)).2.1 ha_gt1 (Nat.cast_nonneg r)).1) (hbound_zero (r : ℝ) (Nat.cast_nonneg r))
      hSel_levelVar := fun r hr => squeeze_zero (fun _ => ENNReal.toReal_nonneg)
        (fun n => (smallAngleSel_peakShiftVar_le (L.SL (sub1 n)) hC₂ (hN_init (φ n) (hφ_ge_N n)).1
          (hN_init (φ n) (hφ_ge_N n)).2.1 ha_gt1 hr.le).2) (hbound_zero r hr.le)
      M₀ := M₀, M_area := M_area, SD := fun n => SD_all (sub1 n)
      B_lift := B_lift, B_torus := B_torus, hB0 := hB0, hB_step := hB_step, hB_avoid := hB_avoid
      κ := κ, hκ_pos := hκ_pos, hκ_lt1 := hκ_lt1
      tight_good := fun ε hε => by
        let ε_pair : ℝ := ε * δ₀ / 2
        obtain ⟨d₀, hd₀⟩ := hsat_lim.2.2.2 a ha_gt1.le (ε_pair / 2) (by positivity)
        have hband_ev := hφ_mono.tendsto_atTop.eventually (hd₀ d₀ le_rfl)
        obtain ⟨C_B, C_T, L_cut0, hCB6, hCT2, hL0_ge2, htri_unif, hbase_unif⟩ :=
          exists_uniform_baseGoodPair (F := F) (M₀ := M₀) (M_area := M_area) (C₁ := L.C₁)
            hC₂ (W_const := 2) (m_min := 2) (ε := ε_pair / 2) (by norm_num) le_rfl (by positivity)
        let m_cut : ℝ := max (L_cut0 : ℝ) (shapeBlockCutoff C_B (d₀ : ℝ) κ)
        let M_cut : ℝ := armPropCutoff κ C_B C_T (1 / 2) m_cut
        let L_max : ℕ := Nat.ceil ((C_B * (M_cut + C_B)) ^ (5 / 4 : ℝ))
        let B_term : ℝ := max 2 (C_B * (2 + (L_max : ℝ)) ^ C_B)
        let M_end : ℝ := max M_cut C_B
        let B_ang : ℝ := max (angleBlockCutoff C_B (unifTriConst F M₀ M_area L.C₁ L.C₂ C_B) η) (2 * M_cut + 20)
        choose GoodDisk hGDm _ hGDdisk hGDprob using fun n =>
          hbase_unif (SD_all (sub1 n)) (L.SL (sub1 n)) (hBm n) (hB0_prob n)
        let G : ℕ → Set (LiftState Torus × ℝ) := fun n =>
          BaseGoodPairSet (SD_all (sub1 n)) (L.SL (sub1 n)) (B_torus n) (GoodDisk n) C_B ∩
          { p | Function.Injective p.1.2.2 } ∩
          { p | ∀ t : ℤ, (L.SL (sub1 n)).H p.1 t ≠ p.2 } ∩
          { p | valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n) p = 0 } ∩
          { p | peakStepThresh C_B κ ≤ pairHeight ((L.SL (sub1 n)).H p.1) p.2 } ∩
          Sel n ∩
          { p | (d₀ : ℝ) ≤ D1 n ∧ B_ang ≤ D1 n }
        refine ⟨C_B, C_T, 2, m_cut, B_term, M_end, L_max, G,
          by linarith, hCT2, by norm_num, le_max_left _ _,
          le_trans (by linarith) (le_max_right M_cut C_B), le_rfl, le_max_left _ _, ?_, ?_, ?_⟩
        · intro n
          obtain ⟨hm_inj, _, hm_tie, _⟩ := prod_null_tie_and_inj (L.SL (sub1 n))
          have hm_no : MeasurableSet { p : LiftState Torus × ℝ | ∀ t : ℤ, (L.SL (sub1 n)).H p.1 t ≠ p.2 } := by
            have heq : { p : LiftState Torus × ℝ | ∀ t : ℤ, (L.SL (sub1 n)).H p.1 t ≠ p.2 } =
                ((fun p : LiftState Torus × ℝ => (p.1, -p.2)) ⁻¹' { q | ∃ t : ℤ, (L.SL (sub1 n)).H q.1 t = -q.2 })ᶜ := by
              ext p; simp
            rw [heq]; exact (hm_tie.preimage (measurable_fst.prodMk measurable_snd.neg)).compl
          exact ((((((measurableSet_baseGoodPairSet _ _ (hBm n) (hGDm n) C_B).inter
            (hm_inj.preimage measurable_fst)).inter hm_no).inter
            ((measurableSet_singleton 0).preimage (measurable_valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n)))).inter
            (measurableSet_le measurable_const (measurable_pairHeight (L.SL (sub1 n))))).inter
            (measurableSet_smallAngleSel (L.SL (sub1 n)) a (D1 n) η)).inter (MeasurableSet.const _)
        · intro n p ⟨⟨⟨⟨⟨⟨hpB, hrinj⟩, hnotie⟩, hBand0⟩, hpk_ge⟩, hpSel⟩, ⟨hdD, hBD⟩⟩
          set SL := L.SL (sub1 n)
          have hcons : IsConsistentSectionOrbit F (ks (L.sub (sub1 n))) p.1.1 (SL.H p.1) p.1.2.1 := BaseGoodPairSet.hcons hpB
          have hlag : 2 ≤ pairLag (SL.H p.1) p.2 := hpB.1
          have hstep_poly := hpB.2.2.2.2.2.2.2.2.1
          have hdepth := hpB.2.2.2.2.2.2.2.2.2
          have htri_p : ∀ {a' b' : ℕ} {m : ℝ}, a' ≤ pairLag (SL.H p.1) p.2 → b' ≤ pairLag (SL.H p.1) p.2 →
              (∀ i : ℕ, min a' b' ≤ i → i ≤ max a' b' → m ≤ SL.H p.1 (i : ℤ) - p.2) →
              eucOpNorm (transferMat (F.sec (ks (L.sub (sub1 n)))).returnDeriv p.1.1 (a' : ℤ) (b' : ℤ)) ≤
                C_T * (2 + |m|) ^ C_T * Real.exp ((SL.H p.1 (a' : ℤ) - p.2) + (SL.H p.1 (b' : ℤ) - p.2) - 2 * m) :=
            htri_unif (SD_all (sub1 n)) hcons hstep_poly hdepth
          have hdisk_mono : ∀ {e_ext : ℤ},
              HasScaleTransferDisks F (ks (L.sub (sub1 n))) p.1.1 e_ext 2 (L_cut0 : ℝ) →
              HasScaleTransferDisks F (ks (L.sub (sub1 n))) p.1.1 e_ext 2 m_cut :=
            fun h m hm => h m ((le_max_left (L_cut0 : ℝ) _).trans hm)
          have hdisk0 : HasScaleTransferDisks F (ks (L.sub (sub1 n))) p.1.1 0 2 m_cut :=
            hdisk_mono ((SD_all (sub1 n)).hasScaleTransferDisks_at_ext
              (fun t => (hcons.2 t).1) (fun t => (hcons.2 t).2.2.1) (hGDdisk n _ hpB.2.2.2.2.1))
          have hdiskj : HasScaleTransferDisks F (ks (L.sub (sub1 n))) p.1.1 (pairLag (SL.H p.1) p.2 : ℤ) 2 m_cut :=
            hdisk_mono ((SD_all (sub1 n)).hasScaleTransferDisks_at_ext
              (fun t => (hcons.2 t).1) (fun t => (hcons.2 t).2.2.1) (hGDdisk n _ hpB.2.2.2.2.2.1))
          have hstep_L : ∀ i : ℤ, 0 ≤ i → i ≤ (L_max : ℤ) → (F.sec (ks (L.sub (sub1 n)))).stepBound (p.1.1 i) ≤ B_term := fun i hi1 hi2 => by
            have hmin : (min i.natAbs (i - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℝ) ≤ (L_max : ℝ) := by
              exact_mod_cast (min_le_left _ _).trans (by omega : i.natAbs ≤ L_max)
            exact ((hstep_poly i).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by linarith))).trans (le_max_right _ _)
          have hstep_R : ∀ i : ℤ, ((pairLag (SL.H p.1) p.2 : ℤ) - (L_max : ℤ)) ≤ i → i ≤ (pairLag (SL.H p.1) p.2 : ℤ) →
              (F.sec (ks (L.sub (sub1 n)))).stepBound (p.1.1 i) ≤ B_term := fun i hi1 hi2 => by
            have hmin : (min i.natAbs (i - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℝ) ≤ (L_max : ℝ) := by
              exact_mod_cast (min_le_right _ _).trans (by omega : (i - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs ≤ L_max)
            exact ((hstep_poly i).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by linarith))).trans (le_max_right _ _)
          have hΔ0 : |SL.H p.1 0 - p.2| ≤ M_end := by rw [SL.H_zero, zero_sub, abs_neg]; exact hpB.2.2.2.2.2.2.1.trans (le_max_right _ _)
          have hΔj : |SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ) - p.2| ≤ M_end := by rw [abs_sub_comm]; exact hpB.2.2.2.2.2.2.2.1.trans (le_max_right _ _)
          have hpk_lt : pairPeakIdx (SL.H p.1) p.1.2.2 p.2 < pairLag (SL.H p.1) p.2 := by
            dsimp only [pairPeakIdx]; simp only [hlag, ↓reduceIte]
            have := lexMaxIdx_le (SL.H p.1) p.1.2.2 1 (pairLag (SL.H p.1) p.2 - 2); omega
          have hΔpk_eq : SL.H p.1 (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ) - p.2 = pairHeight (SL.H p.1) p.2 :=
            (toPeakEnd_spec SL hrinj hlag).2.1
          have hstep_pk : (F.sec (ks (L.sub (sub1 n)))).stepBound (p.1.1 (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ)) <
              Real.exp ((1 - 14 * armPropEps κ) * (SL.H p.1 (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ) - p.2)) :=
            stepBound_pk_lt_of_depth hCB6 hκ_pos hκ_lt1 hpk_lt.le hstep_poly hdepth (hΔpk_eq ▸ hpk_ge)
          have hblk : ∀ isLeft : Bool,
              let j := pairLag (SL.H p.1) p.2
              let pk := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
              let Δ (i : ℕ) := SL.H p.1 (i : ℤ) - p.2
              let T (a' b' : ℕ) := transferMat (F.sec (ks (L.sub (sub1 n)))).returnDeriv p.1.1 (a' : ℤ) (b' : ℤ)
              HasArmBlockChain Δ T j pk (if isLeft then 0 else j) κ M_cut := fun isLeft => by
            obtain ⟨hNa1, z, hz1, hzlt, hzD, hza, hz7a, hzσ, hzlo, hzhi⟩ := hpSel
            let q : LiftState Torus × ℝ := (liftShiftZ (z : ℤ) p.1, SL.H p.1 (z : ℤ) - p.2)
            have hinv := lowerPairMap_of_interior_witness SL hlag hz1 hzlt
            dsimp only at hinv
            have hfin_q : lowerPairFinite SL q := hinv.2.2.1
            have hmap_q : lowerPairMap SL q = p := hinv.2.2.2
            have hD1_ge1 : 1 ≤ D1 n := (hN_init (φ n) (hφ_ge_N n)).2.1
            have hrinj_q : Function.Injective q.1.2.2 := fun s t hst => by
              have h1 := hrinj (show p.1.2.2 (s + (z : ℤ)) = p.1.2.2 (t + (z : ℤ)) from hst); omega
            have hno_q : ∀ t : ℤ, SL.H q.1 t ≠ -q.2 := fun t ht => by
              dsimp only [q] at ht; rw [H_shiftZ] at ht; exact hnotie (t + (z : ℤ)) (by linarith)
            have hq2_pos : 0 < q.2 := sub_pos.mpr ((isFinitePair_pairLag hlag).2.2.2 z hz1 hzlt)
            have hb_fin : valleySmallerRise (SL.H q.1) q.1.2.2 ≠ ⊤ := by
              intro htop
              have h1 : (valleyRiseAt SL p.1 (z : ℤ)).toReal = 0 := by change (valleySmallerRise (SL.H q.1) q.1.2.2).toReal = 0; rw [htop]; simp
              rw [h1, mul_zero] at hzhi; linarith
            have hb_eq : valleySmallerRise (SL.H q.1) q.1.2.2 = ENNReal.ofReal (valleySmallerRise (SL.H q.1) q.1.2.2).toReal :=
              (ENNReal.ofReal_toReal hb_fin).symm
            have hD_lt_b : D1 n < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal :=
              (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp (hb_eq ▸ hzD)
            have hchi_lt : q.2 < (1 - η / 8) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal := by
              have h1 : q.2 ≤ (1 - η / 6) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal := hzhi
              nlinarith [hD_lt_b, hD1_ge1]
            have hq_dom : q ∈ valleyDom SL (D1 n) :=
              ⟨hzD, hq2_pos, hb_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by nlinarith [hD_lt_b, hD1_ge1])⟩
            have hN1_q : valleyCount SL 1 (D1 n) p = 1 := by
              have hle : valleyCount SL 1 (D1 n) p ≤ valleyCount SL a (D1 n) p := valleyCount_mono_a SL ha_gt1.le p
              have hNa1' : valleyCount SL a (D1 n) p = 1 := hNa1
              have hpos : 0 < valleyCount SL 1 (D1 n) p :=
                (valleyCountPred_pos_iff SL _ 1 p).mpr ⟨z, hz1, hzlt, hzD, by
                  rw [ENNReal.ofReal_one, one_mul]; exact hq_dom.2.2.le⟩
              omega
            let pk := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
            let e_pk := p.1.2.1 (pk : ℤ)
            have he_unit : normSq2 e_pk = 1 := by
              have h1 := (hcons.2 (pk : ℤ)).2.2.2.2.1
              have h0 := Real.sq_sqrt (show 0 ≤ normSq2 e_pk by unfold normSq2; positivity)
              change Real.sqrt (normSq2 e_pk) = 1 at h1; rw [h1, one_pow] at h0; exact h0.symm
            let ctx0 : ArmBlockCtx (SD_all (sub1 n)) :=
              { orb := p.1.1, H := SL.H p.1, e := p.1.2.1, hcons := hcons,
                j := pairLag (SL.H p.1) p.2, hj2 := hlag, p := pk, hpj := hpk_lt.le,
                hdense := fun i _ _ => hpB.2.2.1 i, u := p.2, v := peakCoordAxis e_pk,
                hv := (norm2_peakCoordAxis e_pk).le,
                d := det2 e_pk (peakCoordAxis e_pk), d_min := 1 / 2, hd_min_pos := by norm_num,
                hd_ge := by
                  have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
                  have hinv : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
                    rw [one_div, one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr zero_lt_two) hsq2
                  exact hinv.trans (abs_det2_peakCoordAxis_ge he_unit),
                hdet_pk := rfl, C_B := C_B, hCB := by linarith, C_T := C_T, hCT := hCT2,
                htri := htri_p, hdepth := hdepth, κ := κ, hκ_pos := hκ_pos, hκ_lt1 := hκ_lt1,
                W_const := 2, hW1 := by norm_num, m_cut := m_cut, hdisk0 := hdisk0, hdiskj := hdiskj }
            exact hasArmBlockChain_of_small_angle SL hCB6 (by linarith) (Nat.cast_nonneg d₀) hdD ha_gt1 hη_pos hη_hi
              hq_dom hrinj_q hfin_q hno_q (hmap_q.symm ▸ hN1_q) (hmap_q.symm ▸ hNa1) (hmap_q.symm ▸ hBand0)
              (hmap_q.symm ▸ hpB) hz7a hzσ hzlo hchi_lt (ctx := ctx0)
              (by simp [ctx0, hmap_q]) (by simp [ctx0, hmap_q]) (by simp [ctx0, hmap_q])
              (by simp [ctx0, hmap_q]; rfl) (by simp [ctx0, hmap_q]) rfl le_rfl (le_max_right _ _)
              (hBD.trans hD_lt_b.le) isLeft
          exact ⟨hlag, hcons, fun i _ _ => hpB.2.2.1 i, hpB.2.2.2.1 _, htri_p, hdepth, hdisk0, hdiskj,
            hblk, hstep_L, hstep_R, hΔ0, hΔj, hstep_pk⟩
        · filter_upwards [hband_ev, hJ1_top.eventually_ge_atTop (peakStepThresh C_B κ),
            hD1_top.eventually_ge_atTop (max (d₀ : ℝ) B_ang)] with n hband hJ_big hD_big
          have hdD : (d₀ : ℝ) ≤ D1 n := (le_max_left _ _).trans hD_big
          have hBD : B_ang ≤ D1 n := (le_max_right _ _).trans hD_big
          have hSel_diff : highPairMeas (L.SL (sub1 n)) (J1 n) ((G n)ᶜ ∩ Sel n) ≤ ENNReal.ofReal ε_pair := by
            obtain ⟨_, hnull_inj, hm_tie, hnull_tie⟩ := prod_null_tie_and_inj (L.SL (sub1 n))
            have hnull_no : pairMeas (L.SL (sub1 n)) { p | ∃ t : ℤ, (L.SL (sub1 n)).H p.1 t = p.2 } = 0 := by
              have : IsProbabilityMeasure (L.SL (sub1 n)).ν := (L.SL (sub1 n)).isProb
              have hmp : MeasurePreserving (fun p : LiftState Torus × ℝ => (p.1, -p.2))
                  ((L.SL (sub1 n)).ν.prod (volume : Measure ℝ)) ((L.SL (sub1 n)).ν.prod (volume : Measure ℝ)) :=
                (MeasurePreserving.id _).prod (Measure.measurePreserving_neg volume)
              have h0 : ((L.SL (sub1 n)).ν.prod (volume : Measure ℝ)) { p | ∃ t : ℤ, (L.SL (sub1 n)).H p.1 t = p.2 } = 0 := by
                have heq : { p : LiftState Torus × ℝ | ∃ t : ℤ, (L.SL (sub1 n)).H p.1 t = p.2 } =
                    (fun p : LiftState Torus × ℝ => (p.1, -p.2)) ⁻¹' { q | ∃ t : ℤ, (L.SL (sub1 n)).H q.1 t = -q.2 } := by
                  ext p; simp
                rw [heq, hmp.measure_preimage hm_tie.nullMeasurableSet]; exact hnull_tie
              rw [pairMeas, Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag _))]
              exact measure_mono_null inter_subset_left h0
            have hnull_inj_p : pairMeas (L.SL (sub1 n)) { p | ¬ Function.Injective p.1.2.2 } = 0 := by
              rw [pairMeas, Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag _))]
              exact measure_mono_null inter_subset_left hnull_inj
            have hsub : (G n)ᶜ ∩ Sel n ∩ { p | 2 ≤ pairLag ((L.SL (sub1 n)).H p.1) p.2 ∧
                J1 n ≤ pairHeight ((L.SL (sub1 n)).H p.1) p.2 } ⊆
                (BaseGoodPairSet (SD_all (sub1 n)) (L.SL (sub1 n)) (B_torus n) (GoodDisk n) C_B)ᶜ ∪
                { p | ¬ Function.Injective p.1.2.2 } ∪
                { p | ∃ t : ℤ, (L.SL (sub1 n)).H p.1 t = p.2 } ∪
                { p | valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n) p ≠ 0 } := by
              intro p ⟨⟨hnotG, hpSel⟩, _, hH_ge⟩
              by_contra hn; simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not, not_exists] at hn
              rcases hn with ⟨⟨⟨hpB, hrinj⟩, hnotie⟩, hband0⟩
              exact hnotG ⟨⟨⟨⟨⟨⟨hpB, hrinj⟩, hnotie⟩, hband0⟩, hJ_big.trans hH_ge⟩, hpSel⟩, ⟨hdD, hBD⟩⟩
            have hμ_le_pair : ∀ A : Set (LiftState Torus × ℝ), highPairMeas (L.SL (sub1 n)) (J1 n) A ≤ pairMeas (L.SL (sub1 n)) A := fun A => by
              exact highPairMeas_le_pairMeas (L.SL (sub1 n)) (J1 n) A
            have hband_ofReal : highPairMeas (L.SL (sub1 n)) (J1 n)
                { p | valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n) p ≠ 0 } ≤ ENNReal.ofReal (ε_pair / 2) := by
              have hne : highPairMeas (L.SL (sub1 n)) (J1 n)
                  { p | valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n) p ≠ 0 } ≠ ⊤ :=
                (lt_of_le_of_lt ((hμ_le_pair _).trans (measure_mono (subset_univ _))) (pairMeas_univ_lt_top _)).ne
              rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal hband.1.le
            have h1 : highPairMeas (L.SL (sub1 n)) (J1 n) ((G n)ᶜ ∩ Sel n) ≤
                highPairMeas (L.SL (sub1 n)) (J1 n)
                  ((BaseGoodPairSet (SD_all (sub1 n)) (L.SL (sub1 n)) (B_torus n) (GoodDisk n) C_B)ᶜ ∪
                   { p | ¬ Function.Injective p.1.2.2 } ∪
                   { p | ∃ t : ℤ, (L.SL (sub1 n)).H p.1 t = p.2 } ∪
                   { p | valleyCountBand (L.SL (sub1 n)) a (d₀ : ℝ) (D1 n) p ≠ 0 }) := by
              have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag ((L.SL (sub1 n)).H p.1) p.2 ∧
                  J1 n ≤ pairHeight ((L.SL (sub1 n)).H p.1) p.2 } :=
                (measurableSet_le measurable_const (measurable_pairLag _)).inter
                  (measurableSet_le measurable_const (measurable_pairHeight _))
              rw [highPairMeas, Measure.restrict_apply' hdom_m, Measure.restrict_apply' hdom_m]
              exact measure_mono fun p ⟨h1, h2⟩ => ⟨hsub ⟨h1, h2⟩, h2⟩
            refine h1.trans (((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
              (add_le_add ((measure_union_le _ _).trans (add_le_add ((hμ_le_pair _).trans (hGDprob n))
                ((hμ_le_pair _).trans (le_of_eq hnull_inj_p))))
                ((hμ_le_pair _).trans (le_of_eq hnull_no)))) hband_ofReal)).trans ?_)
            rw [add_zero, add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
          unfold normSelMeas
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_smallAngleSel _ _ _ _)]
          have hinv_le : (highPairMeas (L.SL (sub1 n)) (J1 n) (Sel n))⁻¹ ≤ (ENNReal.ofReal δ₀)⁻¹ :=
            ENNReal.inv_le_inv.mpr (hSel_mass n)
          refine (mul_le_mul' hinv_le hSel_diff).trans ?_
          rw [← ENNReal.ofReal_inv_of_pos hδ₀_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ₀_pos.le)]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [ε_pair]; field_simp [hδ₀_pos.ne']; linarith) }
  exact singlePeak_armHyp_contradiction hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim L hℓ_nn hℓ_lt hRP hVLR H

/-- **Exclusion 2 (`R12` eq. (6))**: on any `SlowCutoffSubseq` with strict exponent loss, under
`RegularProfilesProp` and `VariableLabelRigidityProp`, for every `ε > 0`,
`ω_n{ σ = 0 ∨ |log |σ|| > ε * b₀ } → 0`. -/
theorem valley_transverse_angle_tendsto_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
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
      { q | valleyTransverseDet (L.SL (S.sub' n)) q.1 = 0 ∨
        ε * (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal <
          |Real.log (|valleyTransverseDet (L.SL (S.sub' n)) q.1|)| }).toReal) atTop (𝓝 0) := by
  let η : ℝ := min (ε / 2) (1 / 40 : ℝ)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη_hi : η < 1 / 20 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη_le_ε : η ≤ ε := (min_le_left _ _).trans (by linarith)
  have hup := valley_angle_upper_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR hε
  have hlo := valley_angle_lower_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR hη_pos hη_hi
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ (by simpa only [add_zero] using hup.add hlo)
  filter_upwards [S.tendsto_J.eventually_gt_atTop 0, S.tendsto_D.eventually_gt_atTop 0] with n hJ hD
  set SL := L.SL (S.sub' n)
  set D := S.D_seq n
  have hω_lt_top : valleyMeas SL D univ < ⊤ := by
    have h1 := (map_upperPairMap_le_and_total_mass_le SL hC₂ hJ hD).2.2
    have hμ_lt : highPairMeas SL (S.J_seq n) univ < ⊤ := by
      have hle : highPairMeas SL (S.J_seq n) univ ≤ pairMeas SL univ := by
        rw [highPairMeas, Measure.restrict_apply_univ, pairMeas, Measure.restrict_apply_univ]
        exact measure_mono fun q hq => hq.1
      exact lt_of_le_of_lt hle (pairMeas_univ_lt_top SL)
    exact lt_of_le_of_lt h1 (ENNReal.add_lt_top.mpr ⟨hμ_lt, ENNReal.ofReal_lt_top⟩)
  have hsub : { q : LiftState Torus × ℝ | valleyTransverseDet SL q.1 = 0 ∨
      ε * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < |Real.log (|valleyTransverseDet SL q.1|)| } ⊆
      { q | Real.exp (ε * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) < |valleyTransverseDet SL q.1| } ∪
      { q | |valleyTransverseDet SL q.1| ≤ Real.exp (-η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) } := by
    rintro q (h0 | hgt)
    · right; change |valleyTransverseDet SL q.1| ≤ _; rw [h0, abs_zero]; exact (Real.exp_pos _).le
    · have hpos : 0 < |valleyTransverseDet SL q.1| := by
        by_contra hle; push Not at hle
        have h0 : |valleyTransverseDet SL q.1| = 0 := le_antisymm hle (abs_nonneg _)
        rw [h0, Real.log_zero, abs_zero] at hgt
        have : 0 ≤ ε * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal := mul_nonneg hε.le ENNReal.toReal_nonneg
        linarith
      rcases lt_or_ge (Real.log |valleyTransverseDet SL q.1|) 0 with hneg | hnn
      · right
        rw [abs_of_neg hneg] at hgt
        have h1 : Real.log |valleyTransverseDet SL q.1| ≤ -η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal := by
          have : η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ≤ ε * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal :=
            mul_le_mul_of_nonneg_right hη_le_ε ENNReal.toReal_nonneg
          linarith
        exact (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr h1)
      · left
        rw [abs_of_nonneg hnn] at hgt
        exact (Real.exp_lt_exp.mpr hgt).trans_eq (Real.exp_log hpos)
  have hf1 : valleyMeas SL D { q | Real.exp (ε * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) <
      |valleyTransverseDet SL q.1| } ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
  have hf2 : valleyMeas SL D { q | |valleyTransverseDet SL q.1| ≤
      Real.exp (-η * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) } ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) ((measure_mono hsub).trans (measure_union_le _ _))
  rwa [ENNReal.toReal_add hf1 hf2] at h1

end

end SmallParameterStandardMap.TwoPeak.R18
