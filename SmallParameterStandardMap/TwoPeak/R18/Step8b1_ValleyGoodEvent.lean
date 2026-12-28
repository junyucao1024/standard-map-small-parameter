module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c3b3_AngleExclusion
public import SmallParameterStandardMap.TwoPeak.R18.Step8a2b_OutwardTime
public import SmallParameterStandardMap.TwoPeak.R18.Step8a2c_OutwardRecord

@[expose] public section

/-!
# `R18` Step 8b1: Good Valley-Offset Event, Disk Shift & Dyadic Bands (`R16` L68–80)

1. `hasScaleTransferDisks_of_mem_goodDisk`: shift invariance turning `orb e_ext ∈ GoodDisk`
   into `HasScaleTransferDisks F k_s orb e_ext W_const m_cut` along any `IsConsistentSectionOrbit`.
2. `valleyMeas_scale_offset_le` & `valleyMeas_lowerPair_preimage_le`: offset-scaling (`X = c * x`)
   and `N = 1` lower-pair pushforward domination on `valleyMeas SL D`.
3. `dyadicBand` & `lowerBinEdge`: dyadic band `D_band = 2^k ≤ b < 2 D_band` and `1/D_band` bin edge.
4. `GoodOffsetSet` & `exists_goodOffsetSet_tight`: combines `BaseGoodPairSet` (`Step7c1a`),
   overlap exclusions at `(1/6400, 1/1000)` and `(1/200, 1/4)` (`Step8a1b`), and dyadic
   `OutwardTimeFail` exclusion (`Step8a2b`) for all `m ≥ m₀` and both sides, off arbitrarily
   small `valleyMeas` mass uniformly for large `n`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Shift Invariance of `HasScaleTransferDisks` -/

lemma goodOrb_eq_consistent_shift {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k_s orb h e) (e_ext t : ℤ) :
    goodOrb F k_s (orb e_ext) t = orb (e_ext + t) := by
  have hfwd : ∀ w ∈ F.goodCarrier k_s, (F.sec k_s).returnMap w ∈ F.goodCarrier k_s :=
    fun w hw => (SD.good_germs w hw).1
  have hinv : ∀ w ∈ F.goodCarrier k_s, F.returnInv k_s w ∈ F.goodCarrier k_s :=
    fun w hw => (SD.good_germs w hw).2.1
  have hleft : ∀ w ∈ F.goodCarrier k_s, F.returnInv k_s ((F.sec k_s).returnMap w) = w :=
    fun w hw => (SD.good_germs w hw).2.2.1
  have hright : ∀ w ∈ F.goodCarrier k_s, (F.sec k_s).returnMap (F.returnInv k_s w) = w :=
    fun w hw => (SD.good_germs w hw).2.2.2.1
  have he_mem : orb e_ext ∈ F.goodCarrier k_s := (hcons.2 e_ext).1
  induction t using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [goodOrb_succ F hinv hright he_mem, ih, ← (hcons.2 (e_ext + (n : ℤ))).2.2.1]
    congr 1; ring
  | pred n ih =>
    rw [goodOrb_pred F hfwd hinv hleft hright he_mem, ih]
    have hstep := (hcons.2 (e_ext + (-(n : ℤ) - 1))).2.2.1
    rw [show e_ext + (-(n : ℤ) - 1) + 1 = e_ext + -(n : ℤ) by ring] at hstep
    rw [hstep, hleft _ (hcons.2 _).1]

/-- Shift invariance of `HasScaleTransferDisks`: if `orb e_ext ∈ GoodDisk` along a consistent
section orbit, then `HasScaleTransferDisks F k_s orb e_ext W_const m_cut` holds directly. -/
lemma hasScaleTransferDisks_of_mem_goodDisk {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k_s orb h e)
    {GoodDisk : Set Torus} {W_const m_cut : ℝ}
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const m_cut)
    {e_ext : ℤ} (hmem : orb e_ext ∈ GoodDisk) :
    HasScaleTransferDisks F k_s orb e_ext W_const m_cut := by
  intro m hm t₁ t₂ a h₁ h₂ ht₁ ht₂
  have horb_eq : ∀ s : ℤ, goodOrb F k_s (orb e_ext) s = orb (e_ext + s) :=
    goodOrb_eq_consistent_shift SD hcons e_ext
  have htr_eq : ∀ s₁ s₂ : ℤ,
      transferMat (F.sec k_s).returnDeriv (goodOrb F k_s (orb e_ext)) s₁ s₂ =
        transferMat (F.sec k_s).returnDeriv orb (e_ext + s₁) (e_ext + s₂) := fun s₁ s₂ => by
    rw [show goodOrb F k_s (orb e_ext) = (fun s => orb (e_ext + s)) from funext horb_eq]
    exact transferMat_shift (F.sec k_s).returnDeriv orb e_ext s₁ s₂
  have hbase := hGD (orb e_ext) hmem m hm (t₁ - e_ext) (t₂ - e_ext) (a - e_ext)
    (by omega) (by omega) (by simpa using ht₁) (by simpa using ht₂)
  -- Identify `M_max`, `rad`, `U_disk` between the shifted segment `[t₁ - e_ext, t₂ - e_ext]` and `[t₁, t₂]`.
  let I_seg : Finset ℤ := Finset.Icc t₁ t₂
  let I_sh : Finset ℤ := Finset.Icc (t₁ - e_ext) (t₂ - e_ext)
  have hM_eq : Finset.sup' I_sh ⟨a - e_ext, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        (fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv (goodOrb F k_s (orb e_ext)) (a - e_ext) i)) =
      Finset.sup' I_seg ⟨a, Finset.mem_Icc.mpr ⟨h₁, h₂⟩⟩
        (fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv orb a i)) := by
    refine le_antisymm (Finset.sup'_le _ _ fun i hi => ?_) (Finset.sup'_le _ _ fun i hi => ?_)
    · rw [Finset.mem_Icc] at hi
      rw [htr_eq (a - e_ext) i, add_sub_cancel]
      exact Finset.le_sup' (fun j => eucOpNorm (transferMat (F.sec k_s).returnDeriv orb a j))
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · rw [Finset.mem_Icc] at hi
      have h1 := Finset.le_sup'
        (fun j => eucOpNorm (transferMat (F.sec k_s).returnDeriv (goodOrb F k_s (orb e_ext)) (a - e_ext) j))
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : i - e_ext ∈ I_sh)
      rwa [htr_eq (a - e_ext) (i - e_ext), add_sub_cancel, add_sub_cancel] at h1
  obtain ⟨Φ₀, DΦ₀, hΦa, hΦreg, hΦstep, hΦder⟩ := hbase
  rw [hM_eq] at hΦa hΦreg hΦstep hΦder
  refine ⟨fun i ζ => Φ₀ (i - e_ext) ζ, fun i ζ => DΦ₀ (i - e_ext) ζ, hΦa, ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact hΦreg (i - e_ext) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro i hi1 hi2 ζ hζ
    have hst := hΦstep (i - e_ext) (by omega) (by omega) ζ hζ
    rw [horb_eq (i - e_ext), add_sub_cancel, show i - e_ext + 1 = i + 1 - e_ext by omega] at hst
    exact hst
  · intro i hi ζ hζ T_ai ζ_norm p q
    rw [Finset.mem_Icc] at hi
    have hd := hΦder (i - e_ext) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ζ hζ p q
    rwa [htr_eq (a - e_ext) (i - e_ext), add_sub_cancel, add_sub_cancel] at hd

/-! ## 2. Offset Scaling & Lower-Pair Pushforward Domination -/

/-- Scaling the valley offset by `c ∈ (0, 1]` increases `valleyMeas SL D` by at most `c⁻¹`. -/
lemma valleyMeas_scale_offset_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {E : Set (LiftState Torus × ℝ)} (hEm : MeasurableSet E) :
    valleyMeas SL D { q | (q.1, c * q.2) ∈ E } ≤ ENNReal.ofReal c⁻¹ * valleyMeas SL D E := by
  have := SL.isProb
  let f : LiftState Torus × ℝ → LiftState Torus × ℝ := fun q => (q.1, c * q.2)
  have hf_m : Measurable f := measurable_fst.prodMk (measurable_const.mul measurable_snd)
  have hsub : { q : LiftState Torus × ℝ | (q.1, c * q.2) ∈ E } ∩ valleyDom SL D ⊆
      f ⁻¹' (E ∩ valleyDom SL D) := by
    intro q ⟨hqE, hqD⟩
    refine ⟨hqE, hqD.1, mul_pos hc0 hqD.2.1, ?_⟩
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by nlinarith [hqD.2.1])) hqD.2.2
  rw [valleyMeas, show { q : LiftState Torus × ℝ | (q.1, c * q.2) ∈ E } = f ⁻¹' E from rfl,
    Measure.restrict_apply (hEm.preimage hf_m), Measure.restrict_apply hEm]
  refine (measure_mono hsub).trans ?_
  have hS : MeasurableSet (E ∩ valleyDom SL D) := hEm.inter (measurableSet_valleyDom SL D)
  rw [Measure.prod_apply (hS.preimage hf_m), Measure.prod_apply hS, ← lintegral_const_mul _ (measurable_measure_prodMk_left hS)]
  refine lintegral_mono fun x => ?_
  have hpre : Prod.mk x ⁻¹' (f ⁻¹' (E ∩ valleyDom SL D)) = (fun r : ℝ => c * r) ⁻¹' (Prod.mk x ⁻¹' (E ∩ valleyDom SL D)) := rfl
  rw [hpre, Real.volume_preimage_mul_left hc0.ne', abs_of_pos (inv_pos.mpr hc0)]

/-- On `N = 1` finite lower pairs, `valleyMeas SL D` of any `lowerPairMap`-preimage is bounded by `pairMeas SL`. -/
lemma valleyMeas_lowerPair_preimage_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {J D : ℝ} (hJ : 0 < J) (hJD : J ≤ D)
    {B_pair : Set (LiftState Torus × ℝ)} (hBm : MeasurableSet B_pair) :
    valleyMeas SL D { q | lowerPairFinite SL q ∧ valleyCount SL 1 D (lowerPairMap SL q) = 1 ∧
      lowerPairMap SL q ∈ B_pair } ≤ pairMeas SL B_pair := by
  let A : Set (LiftState Torus × ℝ) := B_pair ∩ { p | valleyCount SL 1 D p = 1 }
  have hAm : MeasurableSet A := hBm.inter ((measurableSet_singleton 1).preimage (measurable_valleyCount SL 1 D))
  have hmap := map_lowerPairMap_eq_withDensity SL hJ hJD
  have hEq : { q | lowerPairFinite SL q ∧ valleyCount SL 1 D (lowerPairMap SL q) = 1 ∧
      lowerPairMap SL q ∈ B_pair } = (lowerPairMap SL ⁻¹' A) ∩ { q | lowerPairFinite SL q } := by
    ext q; simp [A]; tauto
  rw [hEq, ← Measure.restrict_apply (hAm.preimage (measurable_lowerPairMap SL)),
    ← Measure.map_apply (measurable_lowerPairMap SL) hAm, hmap, withDensity_apply _ hAm]
  calc ∫⁻ p in A, (valleyCount SL 1 D p : ℝ≥0∞) ∂highPairMeas SL J
      = ∫⁻ _p in A, (1 : ℝ≥0∞) ∂highPairMeas SL J := by
          refine setLIntegral_congr_fun hAm fun p hp => ?_
          have h1 : valleyCount SL 1 D p = 1 := hp.2
          rw [h1]; simp
    _ = highPairMeas SL J A := by simp
    _ ≤ pairMeas SL B_pair := by
          rw [highPairMeas, Measure.restrict_apply hAm, pairMeas, Measure.restrict_apply hBm]
          exact measure_mono fun p hp => ⟨hp.1.1, hp.2.1⟩

/-! ## 3. Dyadic Band & `1/D` Lower Bin Edge -/

/-- Dyadic band `D_band = 2 ^ ⌊log₂ b⌋` for `b > 0`. -/
def dyadicBand (b : ℝ) : ℝ :=
  (2 : ℝ) ^ (Int.floor (Real.log b / Real.log 2))

/-- Lower mesh `1 / D_band` bin edge `b_hat = ⌊b * D_band⌋ / D_band`. -/
def lowerBinEdge (b : ℝ) : ℝ :=
  (Int.floor (b * dyadicBand b) : ℝ) / dyadicBand b

lemma measurable_dyadicBand : Measurable dyadicBand := by
  have hfl : Measurable fun b : ℝ => Int.floor (Real.log b / Real.log 2) :=
    Int.measurable_floor.comp (Real.measurable_log.div_const _)
  exact (measurable_of_countable (fun k : ℤ => (2 : ℝ) ^ k)).comp hfl

lemma measurable_lowerBinEdge : Measurable lowerBinEdge :=
  ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (measurable_id.mul measurable_dyadicBand))).div measurable_dyadicBand

lemma dyadicBand_spec {b : ℝ} (hb : 1 ≤ b) :
    1 ≤ dyadicBand b ∧ dyadicBand b ≤ b ∧ b < 2 * dyadicBand b ∧
    dyadicBand b = (2 : ℝ) ^ (Nat.floor (Real.log b / Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_nn : 0 ≤ Real.log b / Real.log 2 := div_nonneg (Real.log_nonneg hb) hlog2.le
  set k : ℤ := Int.floor (Real.log b / Real.log 2)
  have hk_nn : 0 ≤ k := Int.floor_nonneg.mpr hq_nn
  have hk_le : (k : ℝ) ≤ Real.log b / Real.log 2 := Int.floor_le _
  have hk_lt : Real.log b / Real.log 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2k_eq : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [mul_comm (k : ℝ) (Real.log 2), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
  have h1 : 1 ≤ dyadicBand b := by
    change 1 ≤ (2 : ℝ) ^ k; rw [h2k_eq]
    have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_nn
    exact Real.one_le_exp (mul_nonneg hk_r hlog2.le)
  have h2 : dyadicBand b ≤ b := by
    change (2 : ℝ) ^ k ≤ b; rw [h2k_eq, ← Real.exp_log (by linarith : 0 < b)]
    exact Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hk_le)
  have h3 : b < 2 * dyadicBand b := by
    change b < 2 * (2 : ℝ) ^ k
    rw [h2k_eq, show (2 : ℝ) * Real.exp ((k : ℝ) * Real.log 2) = Real.exp (((k : ℝ) + 1) * Real.log 2) by
      rw [add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring,
      ← Real.exp_log (by linarith : 0 < b)]
    exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp hk_lt)
  have h4 : dyadicBand b = (2 : ℝ) ^ (Nat.floor (Real.log b / Real.log 2)) := by
    change (2 : ℝ) ^ k = (2 : ℝ) ^ (Nat.floor (Real.log b / Real.log 2))
    have hkn : k = ((Nat.floor (Real.log b / Real.log 2) : ℕ) : ℤ) := by
      dsimp only [k]; exact (Int.natCast_floor_eq_floor hq_nn).symm
    rw [hkn, zpow_natCast]
  exact ⟨h1, h2, h3, h4⟩

lemma lowerBinEdge_spec {b : ℝ} (hb : 1 ≤ b) :
    b - (dyadicBand b)⁻¹ < lowerBinEdge b ∧ lowerBinEdge b ≤ b := by
  have hD : 0 < dyadicBand b := lt_of_lt_of_le zero_lt_one (dyadicBand_spec hb).1
  constructor
  · have hlt := Int.lt_floor_add_one (b * dyadicBand b)
    have h1 : b * dyadicBand b - 1 < (Int.floor (b * dyadicBand b) : ℝ) := by linarith
    have h2 := (div_lt_div_iff_of_pos_right hD).mpr h1
    rw [sub_div, mul_div_cancel_right₀ b hD.ne', one_div] at h2
    exact h2
  · exact (div_le_iff₀ hD).mpr (Int.floor_le _)

/-! ## 4. Combined Good Valley-Offset Event & Uniform Tightness -/

/-- Combined measurable good valley-offset event at `(SD, SL, D, GoodDisk, C_B, C₃, C₄, m₀)`:
finite `N = 1` lower pair in `BaseGoodPairSet`, no overlap violation at either `(1/6400, 1/1000, C₃)`
or `(1/200, 1/4, C₄)`, and no dyadic `OutwardTimeFail` on either side for `m ≥ m₀`. -/
def GoodOffsetSet {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    (D : ℝ) (GoodDisk : Set Torus) (C_B C₃ C₄ : ℝ) (m₀ : ℕ) : Set (LiftState Torus × ℝ) :=
  { q | lowerPairFinite SL q ∧
    valleyCount SL 1 D (lowerPairMap SL q) = 1 ∧
    (∀ t : ℤ, SL.H q.1 t ≠ -q.2) ∧
    Function.Injective q.1.2.2 ∧
    lowerPairMap SL q ∈ BaseGoodPairSet SD SL ∅ GoodDisk C_B ∧
    ¬ HasOverlapViolation SL (1 / 6400) (1 / 1000) C₃ q ∧
    ¬ HasOverlapViolation SL (1 / 200) (1 / 4) C₄ q ∧
    ∀ m ≥ m₀, q ∉ OutwardTimeFail SL D C_B C₃ false (2 ^ m) ∧
      q ∉ OutwardTimeFail SL D C_B C₃ true (2 ^ m) }

lemma measurableSet_goodOffsetSet {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {D : ℝ} {GoodDisk : Set Torus} (hGDm : MeasurableSet GoodDisk) (C_B C₃ C₄ : ℝ) (m₀ : ℕ) :
    MeasurableSet (GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀) := by
  obtain ⟨hm_inj, _, hm_tie, _⟩ := prod_null_tie_and_inj SL
  have hm_no : MeasurableSet { q : LiftState Torus × ℝ | ∀ t : ℤ, SL.H q.1 t ≠ -q.2 } := by
    have : { q : LiftState Torus × ℝ | ∀ t : ℤ, SL.H q.1 t ≠ -q.2 } = { q | ∃ t : ℤ, SL.H q.1 t = -q.2 }ᶜ := by ext q; simp
    rw [this]; exact hm_tie.compl
  have hm_time : MeasurableSet { q : LiftState Torus × ℝ | ∀ m ≥ m₀,
      q ∉ OutwardTimeFail SL D C_B C₃ false (2 ^ m) ∧ q ∉ OutwardTimeFail SL D C_B C₃ true (2 ^ m) } := by
    have heq : { q : LiftState Torus × ℝ | ∀ m ≥ m₀,
        q ∉ OutwardTimeFail SL D C_B C₃ false (2 ^ m) ∧ q ∉ OutwardTimeFail SL D C_B C₃ true (2 ^ m) } =
        ⋂ m : ℕ, ⋂ (_ : m₀ ≤ m),
          ((OutwardTimeFail SL D C_B C₃ false (2 ^ m))ᶜ ∩ (OutwardTimeFail SL D C_B C₃ true (2 ^ m))ᶜ) := by
      ext q; simp
    rw [heq]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      (measurableSet_outwardTimeFail SL D C_B C₃ false (2 ^ m)).compl.inter
        (measurableSet_outwardTimeFail SL D C_B C₃ true (2 ^ m)).compl
  exact (measurableSet_lowerPairFinite SL).inter
    ((((measurableSet_singleton 1).preimage (measurable_valleyCount SL 1 D)).preimage (measurable_lowerPairMap SL)).inter
      (hm_no.inter ((hm_inj.preimage measurable_fst).inter
        (((measurableSet_baseGoodPairSet SD SL MeasurableSet.empty hGDm C_B).preimage (measurable_lowerPairMap SL)).inter
          ((measurableSet_hasOverlapViolation SL (1 / 6400) (1 / 1000) C₃).compl.inter
            ((measurableSet_hasOverlapViolation SL (1 / 200) (1 / 4) C₄).compl.inter hm_time))))))

private lemma dyadic_quarter_tail_bound {m₀ : ℕ} :
    ∑' m : ℕ, (if m₀ ≤ m then ENNReal.ofReal (4 * ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) else 0) ≤
      ENNReal.ofReal (40 * ((2 ^ m₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
  let r : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr_le : r ≤ 9 / 10 := by
    -- `(9/10)^4 = 6561/10000 > 1/2 = r^4`
    have h4 : r ^ (4 : ℕ) < (9 / 10 : ℝ) ^ (4 : ℕ) := by
      have hr4 : r ^ (4 : ℕ) = (2 : ℝ) ^ (-1 : ℝ) := by
        dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hr4, Real.rpow_neg_one]; norm_num
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
    linarith
  have hterm : ∀ k : ℕ, ((2 ^ (m₀ + k) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) = ((2 ^ m₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * r ^ k := fun k => by
    rw [pow_add, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    congr 1; dsimp only [r]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hsum_range : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, (if m₀ ≤ m then ENNReal.ofReal (4 * ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) else 0) ≤
        ENNReal.ofReal (40 * ((2 ^ m₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := fun N => by
    have hge : ∀ m ∈ Finset.range N,
        (if m₀ ≤ m then ENNReal.ofReal (4 * ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) else 0) =
        if m ∈ Finset.Ico m₀ N then ENNReal.ofReal (4 * ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) else 0 := fun m hm => by
      have hmN : m < N := Finset.mem_range.mp hm
      by_cases h : m₀ ≤ m <;> simp [h, hmN]
    rw [Finset.sum_congr rfl hge, ← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (· ∈ Finset.Ico m₀ N) = Finset.Ico m₀ N := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt]
    have hsub : Finset.Ico m₀ N ⊆ (Finset.range N).image (fun k => m₀ + k) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_image]
      exact ⟨m - m₀, Finset.mem_range.mpr (by omega), by omega⟩
    have hle1 : ∑ m ∈ Finset.Ico m₀ N, ENNReal.ofReal (4 * ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) ≤
        ∑ k ∈ Finset.range N, ENNReal.ofReal (4 * ((2 ^ (m₀ + k) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
      calc ∑ m ∈ Finset.Ico m₀ N, _
          ≤ ∑ m ∈ (Finset.range N).image (fun k => m₀ + k), ENNReal.ofReal (4 * ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :=
            Finset.sum_le_sum_of_subset hsub
        _ = ∑ k ∈ Finset.range N, ENNReal.ofReal (4 * ((2 ^ (m₀ + k) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :=
            Finset.sum_image fun a _ b _ h => Nat.add_left_cancel h
    refine hle1.trans ?_
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgeom : ∑ k ∈ Finset.range N, r ^ k ≤ 10 := by
      have h1 : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) = 1 - r ^ N := by
        have := geom_sum_mul_neg r N; linarith
      have h1mr_ge : (1 / 10 : ℝ) ≤ 1 - r := by linarith
      have hrN_nn : 0 ≤ r ^ N := pow_nonneg hr_pos.le N
      nlinarith
    have hfac : ∑ k ∈ Finset.range N, 4 * (((2 ^ m₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * r ^ k) =
        (4 * ((2 ^ m₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) * ∑ k ∈ Finset.range N, r ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfac]
    have hbase_nn : 0 ≤ ((2 ^ m₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    nlinarith
  exact ENNReal.tsum_le_of_sum_range_le hsum_range

/-- Uniform stage-independent tightness of `GoodOffsetSet` on any `SlowCutoffSubseq` (`R12` + `R16` L68–80):
for every `M_idx : ℕ` and `ε > 0`, produces stage-independent `C_B ≥ 6, C_T ≥ 2, L_cut ≥ 2, C₃ ≥ 0,
C₄ ≥ 0, m₀ ≥ 2` such that eventually there exists `GoodDisk ⊆ F.goodCarrier` giving `HasScaleTransferDisks`
with `W_const = M_idx + 1, m_cut = L_cut`, all dyadic gap conditions hold for `m ≥ m₀`, and
`valleyMeas (SL n) (D n) (GoodOffsetSet ...)ᶜ < ε`. -/
theorem exists_goodOffsetSet_tight {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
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
    (M_idx : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_B C_T C₃ C₄ : ℝ) (L_cut m₀ : ℕ),
      6 ≤ C_B ∧ 2 ≤ C_T ∧ 2 ≤ (L_cut : ℝ) ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 2 ≤ m₀ ∧
      (∀ m ≥ m₀,
        C₃ ≤ ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) ∧
        2 * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) < (((2 ^ m / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B - C₃) ∧
      ∀ᶠ n in atTop,
        ∃ GoodDisk : Set Torus,
          MeasurableSet GoodDisk ∧ GoodDisk ⊆ F.goodCarrier (ks (L.sub (S.sub' n))) ∧
          (∀ z₀ ∈ GoodDisk,
            HasScaleTransferDisks F (ks (L.sub (S.sub' n)))
              (goodOrb F (ks (L.sub (S.sub' n))) z₀) 0 ((M_idx + 1 : ℕ) : ℝ) (L_cut : ℝ)) ∧
          (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
            (GoodOffsetSet (SD_all (S.sub' n)) (L.SL (S.sub' n)) (S.D_seq n) GoodDisk C_B C₃ C₄ m₀)ᶜ).toReal < ε := by
  have hW1 : (1 : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M_idx
  obtain ⟨C_B, C_T, L_cut, hCB6, hCT2, hL2, _, hBase_unif⟩ :=
    exists_uniform_baseGoodPair (F := F) (M₀ := M₀) (M_area := M_area) (C₁ := L.C₁) hC₂
      hW1 le_rfl (show 0 < ε / 8 by linarith)
  obtain ⟨d₃, hd₃⟩ := overlap_violation_tight hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR (θ := 1 / 6400) (β := 1 / 1000) (ε := ε / 8)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
  obtain ⟨d₄, hd₄⟩ := overlap_violation_tight hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR (θ := 1 / 200) (β := 1 / 4) (ε := ε / 8)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
  let C₃ : ℝ := (d₃ : ℝ)
  let C₄ : ℝ := (d₄ : ℝ)
  have hC3_nn : 0 ≤ C₃ := Nat.cast_nonneg _
  have hC4_nn : 0 ≤ C₄ := Nat.cast_nonneg _
  -- Choose `m₀ ≥ 2` large enough for both dyadic gap bounds and the `80 * (2^m₀)^{-1/4} < ε / 8` tail.
  have htend_gap : Tendsto (fun m : ℕ => (2 : ℝ) ^ ((m : ℝ) * (1 / 20 : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 20))
  have htend_tail : Tendsto (fun m : ℕ => 80 * ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ => ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      have h2m : Tendsto (fun m : ℕ => ((2 ^ m : ℕ) : ℝ)) atTop atTop := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h2m
    simpa only [mul_zero] using hpow.const_mul 80
  have hm₀_ev : ∀ᶠ m : ℕ in atTop,
      2 ≤ m ∧
      C₃ ≤ ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) ∧
      2 * C_B * (2 + C_B + C₃) + 1 < (2 : ℝ) ^ ((m : ℝ) * (1 / 20 : ℝ)) ∧
      80 * ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) < ε / 8 := by
    have h1 : ∀ᶠ m : ℕ in atTop, 2 ≤ m := eventually_ge_atTop 2
    have h2 : ∀ᶠ m : ℕ in atTop, C₃ ≤ ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      have h2m : Tendsto (fun m : ℕ => ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp (by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      exact h2m.eventually_ge_atTop C₃
    have h3 := htend_gap.eventually_gt_atTop (2 * C_B * (2 + C_B + C₃) + 1)
    have h4 : ∀ᶠ m : ℕ in atTop, 80 * ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) < ε / 8 := by
      filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp htend_tail (ε / 8) (by linarith))] with m hm
      rw [Real.dist_eq, sub_zero] at hm; exact (abs_lt.mp hm).2
    filter_upwards [h1, h2, h3, h4] with m hm1 hm2 hm3 hm4 using ⟨hm1, hm2, hm3, hm4⟩
  obtain ⟨m₀, hm₀_all⟩ := Filter.eventually_atTop.mp hm₀_ev
  have hm₀_ge2 : 2 ≤ m₀ := (hm₀_all m₀ le_rfl).1
  have hm₀_tail : 80 * ((2 ^ m₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) < ε / 8 := (hm₀_all m₀ le_rfl).2.2.2
  have hm_gap : ∀ m ≥ m₀,
      C₃ ≤ ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) ∧
      2 * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) < (((2 ^ m / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B - C₃ := fun m hm => by
    obtain ⟨hm2, hC3m, hgap_m, _⟩ := hm₀_all m hm
    refine ⟨hC3m, ?_⟩
    have hdiv2 : (2 ^ m / 2 : ℕ) = 2 ^ (m - 1) := by
      have : 2 ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    rw [hdiv2]
    have hpow_l : (((2 ^ (m - 1) : ℕ) : ℝ) ^ (4 / 5 : ℝ)) =
        (2 : ℝ) ^ (-(4 / 5 : ℝ)) * (2 : ℝ) ^ ((m : ℝ) * (1 / 20 : ℝ)) * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), hm1]
      congr 1; ring
    have h2_neg : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(4 / 5 : ℝ)) := by
      have h1 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(4 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_neg_one] at h1; linarith
    have h2m_ge1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast Nat.one_le_two_pow) (by norm_num)
    rw [hpow_l, lt_sub_iff_add_lt, lt_sub_iff_add_lt, lt_div_iff₀ (by linarith : 0 < C_B)]
    have hmul_gt : (2 + C_B + C₃) * C_B < (1 / 2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) * (1 / 20 : ℝ)) := by nlinarith
    have hle_rhs : (1 / 2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) * (1 / 20 : ℝ)) * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤
        (2 : ℝ) ^ (-(4 / 5 : ℝ)) * (2 : ℝ) ^ ((m : ℝ) * (1 / 20 : ℝ)) * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_neg (by positivity)) (by positivity)
    have hmul_lhs : (2 * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) + C₃ + C_B) * C_B ≤
        (2 + C_B + C₃) * C_B * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      have hlin : 2 * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) + C₃ + C_B ≤
          (2 + C_B + C₃) * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right hlin (by linarith : 0 ≤ C_B)
      linarith
    have hstrict : (2 + C_B + C₃) * C_B * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) <
        (1 / 2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) * (1 / 20 : ℝ)) * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
      mul_lt_mul_of_pos_right hmul_gt (by linarith)
    linarith
  refine ⟨C_B, C_T, C₃, C₄, L_cut, m₀, hCB6, hCT2, hL2, hC3_nn, hC4_nn, hm₀_ge2, hm_gap, ?_⟩
  have hsat_lim := saturation_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  have hJD_ev : ∀ᶠ n in atTop, 0 < S.J_seq n ∧ S.J_seq n ≤ S.D_seq n := by
    filter_upwards [S.tendsto_J.eventually_gt_atTop 0, S.tendsto_D.eventually_gt_atTop 0,
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp S.tendsto_J_div_D 1 zero_lt_one)] with n hJ hD hdiv
    rw [Real.dist_eq, sub_zero] at hdiv
    exact ⟨hJ, ((div_lt_one hD).mp (abs_lt.mp hdiv).2).le⟩
  have herr_ev : ∀ᶠ n in atTop,
      (3 / 2 : ℝ) * (2 * (S.J_seq n * (5 + 24 * L.C₂) / S.D_seq n) +
        2 * (highPairMeas (L.SL (S.sub' n)) (S.J_seq n)
          { p | valleyCount (L.SL (S.sub' n)) 1 (S.D_seq n) p = 0 }).toReal) < ε / 8 := by
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hsat_lim.1 (ε / 12) (by linarith))] with n h
    rw [Real.dist_eq, sub_zero] at h; linarith [(abs_lt.mp h).2]
  filter_upwards [hJD_ev, herr_ev, hd₃ d₃ le_rfl, hd₄ d₄ le_rfl] with n ⟨hJ, hJD⟩ herr_lt hov3 hov4
  set SL := L.SL (S.sub' n)
  set SD := SD_all (S.sub' n)
  set D := S.D_seq n
  have hD : 0 < D := lt_of_lt_of_le hJ hJD
  obtain ⟨GoodDisk, hGDm, hGDsub, hGDdisk, hBase_le⟩ := hBase_unif SD SL MeasurableSet.empty measure_empty
  refine ⟨GoodDisk, hGDm, hGDsub, hGDdisk, ?_⟩
  obtain ⟨_, hnull_inj, _, hnull_tie⟩ := prod_null_tie_and_inj SL
  have hsat := stage_saturation_bounds SL hC₂ hJ hJD
  let BadV : Set (LiftState Torus × ℝ) := { q | ¬ lowerPairFinite SL q ∨ valleyCount SL 1 D (lowerPairMap SL q) ≠ 1 }
  let BadBase : Set (LiftState Torus × ℝ) :=
    { q | lowerPairFinite SL q ∧ valleyCount SL 1 D (lowerPairMap SL q) = 1 ∧
      lowerPairMap SL q ∈ (BaseGoodPairSet SD SL ∅ GoodDisk C_B)ᶜ }
  let BadT_F : Set (LiftState Torus × ℝ) := ⋃ m : ℕ, ⋃ (_ : m₀ ≤ m), OutwardTimeFail SL D C_B C₃ false (2 ^ m)
  let BadT_T : Set (LiftState Torus × ℝ) := ⋃ m : ℕ, ⋃ (_ : m₀ ≤ m), OutwardTimeFail SL D C_B C₃ true (2 ^ m)
  have hsub : (GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀)ᶜ ⊆
      BadV ∪ { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } ∪ { q | ¬ Function.Injective q.1.2.2 } ∪
      BadBase ∪ { q | HasOverlapViolation SL (1 / 6400) (1 / 1000) C₃ q } ∪
      { q | HasOverlapViolation SL (1 / 200) (1 / 4) C₄ q } ∪ BadT_F ∪ BadT_T := by
    intro q hq
    by_contra hnot
    simp only [mem_union, not_or, BadV, BadBase, BadT_F, BadT_T, mem_iUnion, mem_compl_iff,
      mem_ofPred_eq, not_exists, not_and, not_not] at hnot
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hnot
    exact hq ⟨h1.1, h1.2, h2, h3, h4 h1.1 h1.2, h5, h6, fun m hm => ⟨h7 m hm, h8 m hm⟩⟩
  have hω_lt_top : valleyMeas SL D univ < ⊤ := by
    have h1 := (map_upperPairMap_le_and_total_mass_le SL hC₂ hJ hD).2.2
    have hμ_lt : highPairMeas SL (S.J_seq n) univ < ⊤ :=
      lt_of_le_of_lt (by rw [highPairMeas, Measure.restrict_apply_univ, pairMeas, Measure.restrict_apply_univ]; exact measure_mono fun q hq => hq.1)
        (pairMeas_univ_lt_top SL)
    exact lt_of_le_of_lt h1 (ENNReal.add_lt_top.mpr ⟨hμ_lt, ENNReal.ofReal_lt_top⟩)
  have hBadV_le : valleyMeas SL D BadV ≤ ENNReal.ofReal (ε / 8) := by
    have hne : valleyMeas SL D BadV ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    exact (ENNReal.ofReal_toReal hne).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith [hsat.2.2.2.1]))
  have hnull1 : valleyMeas SL D { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq hnull_tie)) bot_le
  have hnull2 : valleyMeas SL D { q | ¬ Function.Injective q.1.2.2 } = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq hnull_inj)) bot_le
  have hBadBase_le : valleyMeas SL D BadBase ≤ ENNReal.ofReal (ε / 8) :=
    (valleyMeas_lowerPair_preimage_le SL hJ hJD (measurableSet_baseGoodPairSet SD SL MeasurableSet.empty hGDm C_B).compl).trans hBase_le
  have hOv3_le : valleyMeas SL D { q | HasOverlapViolation SL (1 / 6400) (1 / 1000) C₃ q } ≤ ENNReal.ofReal (ε / 8) := by
    have hne : valleyMeas SL D { q | HasOverlapViolation SL (1 / 6400) (1 / 1000) C₃ q } ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    exact (ENNReal.ofReal_toReal hne).symm.trans_le (ENNReal.ofReal_le_ofReal hov3.le)
  have hOv4_le : valleyMeas SL D { q | HasOverlapViolation SL (1 / 200) (1 / 4) C₄ q } ≤ ENNReal.ofReal (ε / 8) := by
    have hne : valleyMeas SL D { q | HasOverlapViolation SL (1 / 200) (1 / 4) C₄ q } ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    exact (ENNReal.ofReal_toReal hne).symm.trans_le (ENNReal.ofReal_le_ofReal hov4.le)
  have hBadT_le : ∀ goNeg : Bool,
      valleyMeas SL D (⋃ m : ℕ, ⋃ (_ : m₀ ≤ m), OutwardTimeFail SL D C_B C₃ goNeg (2 ^ m)) ≤
        ENNReal.ofReal (40 * ((2 ^ m₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := fun goNeg => by
    refine (measure_iUnion_le _).trans ?_
    refine (ENNReal.tsum_le_tsum fun m => ?_).trans dyadic_quarter_tail_bound
    by_cases hm : m₀ ≤ m
    · simp only [hm, ↓reduceIte, iUnion_true]
      exact outwardTimeFail_mass_le SL hD goNeg (Nat.one_le_two_pow) (hm_gap m hm).1 (hm_gap m hm).2
    · simp [hm]
  have htot : valleyMeas SL D (GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀)ᶜ ≤
      ENNReal.ofReal (ε / 8 + ε / 8 + ε / 8 + ε / 8 + 80 * ((2 ^ m₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
    have hu := (measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add
                ((measure_union_le _ _).trans (add_le_add
                  ((measure_union_le _ _).trans (add_le_add hBadV_le (le_of_eq hnull1)))
                  (le_of_eq hnull2)))
                hBadBase_le))
              hOv3_le))
            hOv4_le))
          (hBadT_le false)))
        (hBadT_le true)))
    refine hu.trans ?_
    simp only [add_zero]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
  rw [ENNReal.toReal_ofReal (by positivity)] at htoR
  linarith

end

end SmallParameterStandardMap.TwoPeak.R18
