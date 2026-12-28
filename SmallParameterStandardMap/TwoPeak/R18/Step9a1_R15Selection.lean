module

public import SmallParameterStandardMap.TwoPeak.R18.Step8b2b_ValleySelection

@[expose] public section

/-!
# `R18` Step 9a1: `R15` Reference Valley Selection & Reference Arm Context (`R15` L30–55, `R16` Part 1)

Refines `GoodValleySelection` (`Step8b2b_ValleySelection`) for `R15`–`R17` without altering any prior
module:
1. `R15ShapeEvent` & `R15ValleySelection`: enforces `valleyCount SL a_ref D = 1` and
   `valleyCountBand SL a_ref d_shape D = 0` at the common reference offset `x₀ = ρ_n * dyadicBand b₀`
   for a fixed stage-independent `a_ref > 1` (giving shape ratio `lam₀ = 1 + 1 / a_ref < 2`),
   and removes the `SL.ν`-null set `{ x | ∃ t, x.1 t ∈ B_torus }` (`exists_globalBadTorus`).
2. `exists_r15ValleySelection_and_pOnLeft`: retains mass `≥ (13 / 16) L_loss`, side mass
   `≥ (13 / 32) L_loss` on some `pOnLeft : Bool`, and simultaneous `(x, (99/100) x)` failure `< ε_bad`.
3. `r15Valley_ref_shape` & `r15Valley_ref_armCtx`: extracts the reference shape bound
   `Δ_i ≤ lam₀ Δ_s + d_shape` and builds `ArmBlockCtx SD` + the greedy block-norm hypothesis on the
   reference pair `lowerPairMap SL (x, x₀)` from either peak `J ∈ {P, Q}` toward the valley `l_ref`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. `R15` Reference Shape Event & Valley Selection -/

/-- Reference-offset `R12` eq. (3) shape event at ratio parameter `a_ref > 1` and additive cutoff
`d_shape`: `N_{a_ref, D}(lower) = 1` and `N_{a_ref, (d_shape, D]}(lower) = 0`. -/
def R15ShapeEvent {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (a_ref d_shape D : ℝ) :
    Set (LiftState Torus × ℝ) :=
  { q | valleyCount SL a_ref D (lowerPairMap SL q) = 1 ∧
    valleyCountBand SL a_ref d_shape D (lowerPairMap SL q) = 0 }

lemma measurableSet_r15ShapeEvent {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (a_ref d_shape D : ℝ) :
    MeasurableSet (R15ShapeEvent SL a_ref d_shape D) :=
  (((measurableSet_singleton 1).preimage (measurable_valleyCount SL a_ref D)).preimage
    (measurable_lowerPairMap SL)).inter
    (((measurableSet_singleton 0).preimage (measurable_valleyCountBand SL a_ref d_shape D)).preimage
      (measurable_lowerPairMap SL))

/-- `R15` valley selection: `GoodValleySelection` intersected with global `B_torus` avoidance and
`R15ShapeEvent` at the common reference offset `x₀ = ρ * dyadicBand b₀`. -/
def R15ValleySelection {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    (D : ℝ) (B_torus GoodDisk : Set Torus) (C_B C₃ C₄ : ℝ) (m₀ : ℕ)
    (a_ref d_shape ρ β : ℝ) : Set (LiftState Torus) :=
  { x | x ∈ GoodValleySelection SD SL D GoodDisk C_B C₃ C₄ m₀ ρ β ∧
    (∀ t : ℤ, x.1 t ∉ B_torus) ∧
    (x, ρ * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) ∈
      R15ShapeEvent SL a_ref d_shape D }

lemma measurableSet_r15ValleySelection {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {D : ℝ} {B_torus GoodDisk : Set Torus} (hBm : MeasurableSet B_torus) (hGDm : MeasurableSet GoodDisk)
    (C_B C₃ C₄ : ℝ) (m₀ : ℕ) (a_ref d_shape ρ β : ℝ) :
    MeasurableSet (R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β) := by
  have hm_B : MeasurableSet { x : LiftState Torus | ∀ t : ℤ, x.1 t ∉ B_torus } := by
    have heq : { x : LiftState Torus | ∀ t : ℤ, x.1 t ∉ B_torus } =
        ⋂ t : ℤ, (fun x : LiftState Torus => x.1 t) ⁻¹' B_torusᶜ := by ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun t =>
      hBm.compl.preimage ((measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp measurable_fst)
  have hD_m : Measurable fun x : LiftState Torus => dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal :=
    measurable_dyadicBand.comp (ENNReal.measurable_toReal.comp (measurable_valleySmallerRise SL))
  exact (measurableSet_goodValleySelection SD SL hGDm C_B C₃ C₄ m₀ ρ β).inter
    (hm_B.inter ((measurableSet_r15ShapeEvent SL a_ref d_shape D).preimage
      (measurable_id.prodMk (measurable_const.mul hD_m))))

/-- On `GoodOffsetSet`, failure of `valleyCount SL a_ref D (lowerPairMap SL q) = 1` has
`valleyMeas SL D` at most `(a_ref - 1) * (5 + 24 C₂)`. -/
private lemma valleyMeas_count_ne_one_of_good_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (_hC₂ : 0 < C₂)
    {J D a_ref : ℝ} (hJ : 0 < J) (hJD : J ≤ D) (ha : 1 ≤ a_ref)
    (GoodDisk : Set Torus) (C_B C₃ C₄ : ℝ) (m₀ : ℕ) :
    valleyMeas SL D (GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀ ∩
      { q | valleyCount SL a_ref D (lowerPairMap SL q) ≠ 1 }) ≤
      ENNReal.ofReal ((a_ref - 1) * (5 + 24 * C₂)) := by
  let B_pair : Set (LiftState Torus × ℝ) := { p | 1 ≤ valleyCount SL a_ref D p - valleyCount SL 1 D p }
  have hBm : MeasurableSet B_pair :=
    measurableSet_le measurable_const ((measurable_valleyCount SL a_ref D).sub (measurable_valleyCount SL 1 D))
  have hsub : GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀ ∩
      { q | valleyCount SL a_ref D (lowerPairMap SL q) ≠ 1 } ⊆
      { q | lowerPairFinite SL q ∧ valleyCount SL 1 D (lowerPairMap SL q) = 1 ∧
        lowerPairMap SL q ∈ B_pair } := by
    intro q ⟨hG, hne⟩
    refine ⟨hG.1, hG.2.1, ?_⟩
    have hge : valleyCount SL 1 D (lowerPairMap SL q) ≤ valleyCount SL a_ref D (lowerPairMap SL q) := by
      classical
      unfold valleyCount valleyCountPred
      refine Finset.card_le_card fun z hz => ?_
      simp only [Finset.mem_filter] at hz ⊢
      refine ⟨hz.1, hz.2.1, hz.2.2.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ha) bot_le)⟩
    have h1 : valleyCount SL 1 D (lowerPairMap SL q) = 1 := hG.2.1
    change 1 ≤ valleyCount SL a_ref D (lowerPairMap SL q) - valleyCount SL 1 D (lowerPairMap SL q)
    set c1 := valleyCount SL 1 D (lowerPairMap SL q)
    set ca := valleyCount SL a_ref D (lowerPairMap SL q)
    change ca ≠ 1 at hne
    omega
  refine (measure_mono hsub).trans ((valleyMeas_lowerPair_preimage_le SL hJ hJD hBm).trans ?_)
  have hmeas : Measurable fun p : LiftState Torus × ℝ =>
      ((valleyCount SL a_ref D p - valleyCount SL 1 D p : ℕ) : ℝ≥0∞) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
      ((measurable_valleyCount SL a_ref D).sub (measurable_valleyCount SL 1 D))
  have hmarkov : pairMeas SL B_pair ≤
      ∫⁻ p, ((valleyCount SL a_ref D p - valleyCount SL 1 D p : ℕ) : ℝ≥0∞) ∂(pairMeas SL) := by
    have h1 := mul_meas_ge_le_lintegral₀ (μ := pairMeas SL) hmeas.aemeasurable 1
    rw [one_mul] at h1
    exact (measure_mono fun p hp => by change (1 : ℝ≥0∞) ≤ _; exact_mod_cast hp).trans h1
  have hint := lintegral_valleyCount_diff_le SL (P_val := fun x => ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2)
    (measurableSet_lt measurable_const (measurable_valleySmallerRise SL)) zero_le_one ha
  have hnu_le : ∫⁻ x in { x | ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 },
      valleySmallerRise (SL.H x) x.2.2 ∂SL.ν ≤ ENNReal.ofReal (5 + 24 * C₂) :=
    (setLIntegral_le_lintegral _ _).trans
      ((map_upperPeakMap_le_and_lintegral_valleySmallerRise_le SL).2.trans (pairMeas_univ_le_five_add SL))
  refine hmarkov.trans (hint.trans ?_)
  calc ENNReal.ofReal (a_ref - 1) *
        ∫⁻ x in { x | ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 },
          valleySmallerRise (SL.H x) x.2.2 ∂SL.ν
      ≤ ENNReal.ofReal (a_ref - 1) * ENNReal.ofReal (5 + 24 * C₂) :=
        mul_le_mul_of_nonneg_left hnu_le bot_le
    _ = ENNReal.ofReal ((a_ref - 1) * (5 + 24 * C₂)) :=
        (ENNReal.ofReal_mul (sub_nonneg.mpr ha)).symm

/-- `SL.ν`-nullity of `{ x | ∃ t, x.1 t ∈ B_torus }` whenever `(F.sec k).prob B_torus = 0`. -/
private lemma nu_exists_mem_null {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {B_torus : Set Torus} (hBm : MeasurableSet B_torus) (hB0 : (F.sec k).prob B_torus = 0) :
    SL.ν { x : LiftState Torus | ∃ t : ℤ, x.1 t ∈ B_torus } = 0 := by
  have heq : { x : LiftState Torus | ∃ t : ℤ, x.1 t ∈ B_torus } =
      ⋃ t : ℤ, (liftShiftZ t) ⁻¹' ((fun x : LiftState Torus => x.1 0) ⁻¹' B_torus) := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, liftShiftZ, zero_add]
  rw [heq]
  refine measure_iUnion_null fun t => ?_
  have hm0 : Measurable fun x : LiftState Torus => x.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst
  rw [(liftShiftZ_mp SL t).measure_preimage (hm0 hBm).nullMeasurableSet,
    ← Measure.map_apply hm0 hBm, SL.marg_zero, hB0]

/-- **Master `R15`/`R16` Part 1 valley selection theorem**: produces stage-independent constants
`C_B ≥ 6, C_T ≥ 2, L_cut ≥ 2, C₃ ≥ 0, C₄ ≥ 0, m₀ ≥ 2, a_ref > 1, d_shape ≥ 0` (hence
`lam₀ = 1 + 1 / a_ref < 2` and `lam = max lam₀ (5/4) < 2`), `β_seq → 0`, and eventually
`B_lift, B_torus, GoodDisk, ρ_n ∈ [1/512, 1/384]` such that `R15ValleySelection` retains mass
`≥ (13/16) L_loss`, side mass `≥ (13/32) L_loss` on some `pOnLeft : Bool`, and simultaneous
`(x, (99/100) x)` failure of `GoodOffsetSet` has mass `< ε_bad`. -/
theorem exists_r15ValleySelection_and_pOnLeft {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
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
    (M_idx : ℕ) {ε_bad : ℝ} (hε_bad : 0 < ε_bad) :
    let L_loss : ℝ := ((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2
    ∃ (C_B C_T C₃ C₄ a_ref : ℝ) (L_cut m₀ d_shape : ℕ) (β_seq : ℕ → ℝ),
      6 ≤ C_B ∧ 2 ≤ C_T ∧ 2 ≤ (L_cut : ℝ) ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 2 ≤ m₀ ∧ 1 < a_ref ∧
      (∀ n, 0 < β_seq n) ∧ Tendsto β_seq atTop (𝓝 0) ∧
      (∀ m ≥ m₀,
        C₃ ≤ ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) ∧
        2 * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) < (((2 ^ m / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B - C₃) ∧
      (∀ n {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
        IsConsistentSectionOrbit F (ks (L.sub (S.sub' n))) orb h e →
        (∀ t : ℤ, (F.sec (ks (L.sub (S.sub' n)))).stepBound (orb t) ≤
          C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
        (∀ i : ℕ, i ≤ j →
          ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
        ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
          (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
          eucOpNorm (transferMat (F.sec (ks (L.sub (S.sub' n)))).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
            C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m)) ∧
      ∀ᶠ n in atTop,
        let k_s := ks (L.sub (S.sub' n))
        let SL := L.SL (S.sub' n)
        let SD := SD_all (S.sub' n)
        let D := S.D_seq n
        ∃ (B_lift : ℕ → Set (ℝ × ℝ)) (B_torus GoodDisk : Set Torus) (ρ_n : ℝ),
          MeasurableSet B_torus ∧ (F.sec k_s).prob B_torus = 0 ∧
          (∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0) ∧
          (∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
            p ∈ B_lift m → ∀ k_int : ℤ,
              ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
               (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1)) ∧
          (∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
            (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m) ∧
          MeasurableSet GoodDisk ∧ GoodDisk ⊆ F.goodCarrier k_s ∧
          ρ_n ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ) ∧
          (∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 ((M_idx + 1 : ℕ) : ℝ) (L_cut : ℝ)) ∧
          let ValSel := R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref (d_shape : ℝ) ρ_n (β_seq n)
          let RetDom := { q : LiftState Torus × ℝ | q.1 ∈ ValSel } ∩ TrimmedOffsetDom SL
          (13 / 16 : ℝ) * L_loss ≤ (valleyMeas SL D RetDom).toReal ∧
          (∃ pOnLeft : Bool,
            (13 / 32 : ℝ) * L_loss ≤
              (valleyMeas SL D (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = pOnLeft })).toReal) ∧
          (valleyMeas SL D (RetDom ∩
            { q | q ∉ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀ ∨
              (q.1, (99 / 100 : ℝ) * q.2) ∉ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀ })).toReal < ε_bad := by
  intro L_loss
  have hL_pos : 0 < L_loss := by
    have hlt_top := limitingMeanExponent_lt_top D_plus D_minus hC
    have hlt := ENNReal.toReal_strict_mono hlt_top.ne hℓ_lt
    rw [ENNReal.toReal_ofReal hℓ_nn] at hlt; dsimp only [L_loss]; linarith
  let ε_off : ℝ := min (L_loss / (128 * 30000)) (ε_bad / 4)
  have hε_off : 0 < ε_off := lt_min (by positivity) (by positivity)
  obtain ⟨C_B, _C_T0, C₃, C₄, L_cut, m₀, hCB6, _hCT0, hL2, hC3, hC4, hm₀2, hm_gap, hGO_ev⟩ :=
    exists_goodOffsetSet_tight hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
      L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR M_idx hε_off
  obtain ⟨C_T, hCT2, htri_unif⟩ := unif_triangle_bound_symm (F := F) (M₀ := M₀) (M_area := M_area)
    (C₁ := L.C₁) (C₂ := L.C₂) (by linarith : 2 ≤ C_B)
  obtain ⟨β_seq, hβ_pos, hβ_lim, hAng_lim⟩ :=
    exists_slow_angle_cutoff hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
      L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  have hsat := saturation_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  have h7a := valley_side_shape_7a_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  let M_cnt : ℝ := 5 + 24 * L.C₂
  have hMcnt_pos : 0 < M_cnt := by dsimp only [M_cnt]; linarith
  let a_ref : ℝ := 1 + L_loss / (256 * 30000 * M_cnt)
  have ha_gt1 : 1 < a_ref := by dsimp only [a_ref]; linarith [div_pos hL_pos (by positivity : 0 < 256 * 30000 * M_cnt)]
  obtain ⟨d_shape, hd_shape_ev⟩ := hsat.2.2.2 a_ref ha_gt1.le (L_loss / (256 * 30000)) (by positivity)
  have hband_ev := hd_shape_ev d_shape le_rfl
  refine ⟨C_B, C_T, C₃, C₄, a_ref, L_cut, m₀, d_shape, β_seq,
    hCB6, hCT2, hL2, hC3, hC4, hm₀2, ha_gt1, hβ_pos, hβ_lim, hm_gap,
    fun n => htri_unif (SD_all (S.sub' n)), ?_⟩
  have htot_ev : ∀ᶠ n in atTop, (63 / 64 : ℝ) * L_loss ≤ (valleyMeas (L.SL (S.sub' n)) (S.D_seq n) univ).toReal ∧
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n) univ).toReal ≤ 2 * L_loss := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hsat.2.1 (L_loss / 64) (by positivity))] with n h
    rw [Real.dist_eq] at h; have := abs_lt.mp h; dsimp only [L_loss] at *; constructor <;> linarith
  have h7a_ev : ∀ᶠ n in atTop,
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n) { q | ¬ HasSideShape7a (L.SL (S.sub' n)) q.1 }).toReal < L_loss / 256 := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp h7a (L_loss / 256) (by positivity))] with n h
    rw [Real.dist_eq, sub_zero] at h; exact (abs_lt.mp h).2
  have hang_ev : ∀ᶠ n in atTop,
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
        { q | valleyTransverseDet (L.SL (S.sub' n)) q.1 = 0 ∨
          (Real.sqrt (dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) +
            β_seq n * dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) / 10 <
          |Real.log (|valleyTransverseDet (L.SL (S.sub' n)) q.1|)| }).toReal < L_loss / 256 := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hAng_lim (L_loss / 256) (by positivity))] with n h
    rw [Real.dist_eq, sub_zero] at h; exact (abs_lt.mp h).2
  have hJD_ev : ∀ᶠ n in atTop, 0 < S.J_seq n ∧ S.J_seq n ≤ S.D_seq n := by
    filter_upwards [S.tendsto_J.eventually_gt_atTop 0, S.tendsto_D.eventually_gt_atTop 0,
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp S.tendsto_J_div_D 1 zero_lt_one)] with n hJ hD hdiv
    rw [Real.dist_eq, sub_zero] at hdiv; exact ⟨hJ, ((div_lt_one hD).mp (abs_lt.mp hdiv).2).le⟩
  filter_upwards [hGO_ev, hband_ev, htot_ev, h7a_ev, hang_ev, hJD_ev,
    S.tendsto_D.eventually_ge_atTop 1000] with n ⟨GoodDisk, hGDm, hGDsub, hGDdisk, hGO_le⟩
      ⟨_, hband_lt⟩ ⟨htot_lo, htot_hi⟩ h7a_le hang_le ⟨hJ_pos, hJD⟩ hD1000
  set SL := L.SL (S.sub' n)
  set SD := SD_all (S.sub' n)
  set D := S.D_seq n
  have hD_pos : 0 < D := by linarith
  have hω_fin : valleyMeas SL D univ < ⊤ := by
    have h1 := (map_upperPairMap_le_and_total_mass_le SL hC₂ hJ_pos hD_pos).2.2
    have hμ_lt : highPairMeas SL (S.J_seq n) univ < ⊤ :=
      lt_of_le_of_lt (by rw [highPairMeas, Measure.restrict_apply_univ, pairMeas, Measure.restrict_apply_univ]; exact measure_mono fun q hq => hq.1)
        (pairMeas_univ_lt_top _)
    exact lt_of_le_of_lt h1 (ENNReal.add_lt_top.mpr ⟨hμ_lt, ENNReal.ofReal_lt_top⟩)
  obtain ⟨B_lift, B_torus, hBm, hB0_prob, hB0, hB_step, hB_avoid⟩ := exists_globalBadTorus SD
  let Good := GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀
  let ShapeG := R15ShapeEvent SL a_ref (d_shape : ℝ) D
  let Good15 := Good ∩ ShapeG
  have hGood_m : MeasurableSet Good := measurableSet_goodOffsetSet SD SL hGDm C_B C₃ C₄ m₀
  have hGood15_m : MeasurableSet Good15 := hGood_m.inter (measurableSet_r15ShapeEvent SL a_ref (d_shape : ℝ) D)
  -- Bound `(valleyMeas SL D Good15ᶜ).toReal < L_loss / (64 * 30000)`
  have hGood15_le : (valleyMeas SL D Good15ᶜ).toReal < L_loss / (64 * 30000) := by
    have hsub : Good15ᶜ ⊆ Goodᶜ ∪ (Good ∩ { q | valleyCount SL a_ref D (lowerPairMap SL q) ≠ 1 }) ∪
        { q | ¬ lowerPairFinite SL q ∨ valleyCountBand SL a_ref (d_shape : ℝ) D (lowerPairMap SL q) ≠ 0 } := by
      intro q hq
      by_cases hG : q ∈ Good
      · by_cases hc1 : valleyCount SL a_ref D (lowerPairMap SL q) = 1
        · right; right; intro h0; exact hq ⟨hG, hc1, h0⟩
        · left; right; exact ⟨hG, hc1⟩
      · left; left; exact hG
    have hcnt := valleyMeas_count_ne_one_of_good_le SD SL hC₂ hJ_pos hJD ha_gt1.le GoodDisk C_B C₃ C₄ m₀
    have hcnt_r : (valleyMeas SL D (Good ∩ { q | valleyCount SL a_ref D (lowerPairMap SL q) ≠ 1 })).toReal ≤
        L_loss / (256 * 30000) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcnt
      rw [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr ha_gt1.le) hMcnt_pos.le)] at h1
      have hrew : (a_ref - 1) * (5 + 24 * L.C₂) = L_loss / (256 * 30000) := by
        dsimp only [a_ref, M_cnt]; field_simp [hMcnt_pos.ne']; ring
      rwa [hrew] at h1
    have hf1 : valleyMeas SL D Goodᶜ ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have hf2 : valleyMeas SL D (Good ∩ { q | valleyCount SL a_ref D (lowerPairMap SL q) ≠ 1 }) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have hf3 : valleyMeas SL D { q | ¬ lowerPairFinite SL q ∨
        valleyCountBand SL a_ref (d_shape : ℝ) D (lowerPairMap SL q) ≠ 0 } ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have hu : valleyMeas SL D Good15ᶜ ≤ valleyMeas SL D Goodᶜ +
        valleyMeas SL D (Good ∩ { q | valleyCount SL a_ref D (lowerPairMap SL q) ≠ 1 }) +
        valleyMeas SL D { q | ¬ lowerPairFinite SL q ∨
          valleyCountBand SL a_ref (d_shape : ℝ) D (lowerPairMap SL q) ≠ 0 } :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩, hf3⟩) hu
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hf3, ENNReal.toReal_add hf1 hf2] at hto
    have hε1 : ε_off ≤ L_loss / (128 * 30000) := min_le_left _ _
    linarith only [hto, hGO_le, hcnt_r, hband_lt, hε1]
  -- Pick common `ρ_n ∈ [1/512, 1/384]` using `Good15`!
  obtain ⟨ρ_n, hρ_mem, hρ_fail⟩ := exists_common_ref_fraction SL (by linarith : 1 ≤ D) hGood15_m hω_fin
  refine ⟨B_lift, B_torus, GoodDisk, ρ_n, hBm, hB0_prob, hB0, hB_step, hB_avoid, hGDm, hGDsub, hρ_mem, hGDdisk, ?_⟩
  let ValSel := R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref (d_shape : ℝ) ρ_n (β_seq n)
  let RetDom := { q : LiftState Torus × ℝ | q.1 ∈ ValSel } ∩ TrimmedOffsetDom SL
  have hValSel_m : MeasurableSet ValSel :=
    measurableSet_r15ValleySelection SD SL hBm hGDm C_B C₃ C₄ m₀ a_ref (d_shape : ℝ) ρ_n (β_seq n)
  -- Nullity of `B_torus` orbit hits under `valleyMeas SL D`
  have hB_null : valleyMeas SL D { q : LiftState Torus × ℝ | ∃ t : ℤ, q.1.1 t ∈ B_torus } = 0 := by
    have := SL.isProb
    have hm_B : MeasurableSet { x : LiftState Torus | ∃ t : ℤ, x.1 t ∈ B_torus } := by
      have heq : { x : LiftState Torus | ∃ t : ℤ, x.1 t ∈ B_torus } =
          ⋃ t : ℤ, (fun x : LiftState Torus => x.1 t) ⁻¹' B_torus := by ext x; simp
      rw [heq]
      exact MeasurableSet.iUnion fun t =>
        hBm.preimage ((measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp measurable_fst)
    have hpreB : { q : LiftState Torus × ℝ | ∃ t : ℤ, q.1.1 t ∈ B_torus } =
        Prod.fst ⁻¹' { x : LiftState Torus | ∃ t : ℤ, x.1 t ∈ B_torus } := rfl
    rw [valleyMeas, hpreB, Measure.restrict_apply (hm_B.preimage measurable_fst),
      Measure.prod_apply ((hm_B.preimage measurable_fst).inter (measurableSet_valleyDom SL D))]
    have hae : ∀ᵐ x ∂SL.ν, ¬ (∃ t : ℤ, x.1 t ∈ B_torus) := by
      rw [ae_iff]; simpa using nu_exists_mem_null SL hBm hB0_prob
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left
      ((hm_B.preimage measurable_fst).inter (measurableSet_valleyDom SL D)))).mpr ?_
    filter_upwards [hae] with x hx
    have hemp : Prod.mk x ⁻¹' ((Prod.fst ⁻¹' { x : LiftState Torus | ∃ t : ℤ, x.1 t ∈ B_torus }) ∩ valleyDom SL D) = ∅ := by
      ext t; simp [hx]
    rw [hemp, measure_empty]; rfl
  -- Nullity of `valleySmallerRise = ⊤`
  have htop_null : valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } = 0 := by
    have := SL.isProb
    have hm_top : MeasurableSet { q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } :=
      (measurableSet_singleton ⊤).preimage ((measurable_valleySmallerRise SL).comp measurable_fst)
    rw [valleyMeas, Measure.restrict_apply hm_top, Measure.prod_apply (hm_top.inter (measurableSet_valleyDom SL D))]
    have hν0 : SL.ν { x : LiftState Torus | valleySmallerRise (SL.H x) x.2.2 = ⊤ } = 0 := by
      by_contra hne0
      have hinf : valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } = ⊤ := by
        rw [valleyMeas, Measure.restrict_apply hm_top, Measure.prod_apply (hm_top.inter (measurableSet_valleyDom SL D))]
        have hge : ∀ x ∈ { x : LiftState Torus | valleySmallerRise (SL.H x) x.2.2 = ⊤ },
            (⊤ : ℝ≥0∞) ≤ volume (Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∩ valleyDom SL D)) := fun x hx => by
          have hsec : Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∩ valleyDom SL D) = Ioi 0 := by
            change valleySmallerRise (SL.H x) x.2.2 = ⊤ at hx; ext t; simp [valleyDom, hx, ENNReal.ofReal_lt_top]
          rw [hsec, Real.volume_Ioi]
        have hm_x : MeasurableSet { x : LiftState Torus | valleySmallerRise (SL.H x) x.2.2 = ⊤ } :=
          (measurableSet_singleton ⊤).preimage (measurable_valleySmallerRise SL)
        have h1 : (⊤ : ℝ≥0∞) * SL.ν { x : LiftState Torus | valleySmallerRise (SL.H x) x.2.2 = ⊤ } ≤
            ∫⁻ x, volume (Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∩ valleyDom SL D)) ∂SL.ν := by
          rw [← setLIntegral_const]; exact (setLIntegral_mono' hm_x hge).trans (setLIntegral_le_lintegral _ _)
        rw [ENNReal.top_mul hne0] at h1; exact top_le_iff.mp h1
      exact hω_fin.ne (top_le_iff.mp (hinf ▸ measure_mono (subset_univ _)))
    have hae : ∀ᵐ x ∂SL.ν, valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := by rw [ae_iff]; simpa using hν0
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hm_top.inter (measurableSet_valleyDom SL D)))).mpr ?_
    filter_upwards [hae] with x hx
    have hemp : Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∩ valleyDom SL D) = ∅ := by
      ext t; simp [hx]
    rw [hemp, measure_empty]; rfl
  -- Bound the auxiliary-slice, 9/10-slice, and trimming losses exactly as in `Step8b2b`
  have hAuxFail_le : (valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
      volume { t : ℝ | (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < t ∧
        t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧ (q.1, t) ∈ Good } = 0 }).toReal ≤
      25600 * (valleyMeas SL D Goodᶜ).toReal := by
    let SB : Set (LiftState Torus) := { x | valleySmallerRise (SL.H x) x.2.2 < ⊤ ∧
      volume { t : ℝ | (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H x) x.2.2).toReal < t ∧
        t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H x) x.2.2).toReal ∧ (x, t) ∈ Good } = 0 }
    have hb_m : Measurable fun q : LiftState Torus × ℝ => (valleySmallerRise (SL.H q.1) q.1.2.2).toReal :=
      ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst)
    have hS_aux_m : MeasurableSet { q : LiftState Torus × ℝ |
        (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < q.2 ∧
        q.2 < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧ q ∈ Good } :=
      (measurableSet_lt (measurable_const.mul hb_m) measurable_snd).inter
        ((measurableSet_lt measurable_snd (measurable_const.mul hb_m)).inter hGood_m)
    have hSB_m : MeasurableSet SB :=
      (measurableSet_lt (measurable_valleySmallerRise SL) measurable_const).inter
        ((measurableSet_singleton 0).preimage (measurable_measure_prodMk_left hS_aux_m))
    have hle := valleyMeas_slice_fail_le SL hD_pos (α := 1 / 25600) (by norm_num) hGood_m hSB_m
      (fun x hx => hx.1.ne) fun x hx hxD hxTop => by
        set b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
        have hb_pos : 0 < b₀ := by
          have h1 := ENNReal.toReal_strict_mono hxTop.ne hxD; rw [ENNReal.toReal_ofReal hD_pos.le] at h1; linarith
        let Iaux : Set ℝ := Ioo ((1 - 3 / 25600 : ℝ) * b₀) ((1 - 1 / 12800 : ℝ) * b₀)
        have hsub : Iaux ⊆ { t | 0 < t ∧ t < b₀ ∧ (x, t) ∉ Good } ∪
            { t | (1 - 3 / 25600 : ℝ) * b₀ < t ∧ t < (1 - 1 / 12800 : ℝ) * b₀ ∧ (x, t) ∈ Good } := fun t ht => by
          by_cases hG : (x, t) ∈ Good
          · exact Or.inr ⟨ht.1, ht.2, hG⟩
          · exact Or.inl ⟨by nlinarith [ht.1], by nlinarith [ht.2], hG⟩
        have hvol : volume Iaux = ENNReal.ofReal ((1 / 25600 : ℝ) * b₀) := by
          dsimp only [Iaux]; rw [Real.volume_Ioo]; congr 1; ring
        rw [← hvol]
        have hu : volume Iaux ≤ volume { t | 0 < t ∧ t < b₀ ∧ (x, t) ∉ Good } +
            volume { t | (1 - 3 / 25600 : ℝ) * b₀ < t ∧ t < (1 - 1 / 12800 : ℝ) * b₀ ∧ (x, t) ∈ Good } :=
          (measure_mono hsub).trans (measure_union_le _ _)
        have h0 : volume { t | (1 - 3 / 25600 : ℝ) * b₀ < t ∧ t < (1 - 1 / 12800 : ℝ) * b₀ ∧ (x, t) ∈ Good } = 0 := hx.2
        rw [h0, add_zero] at hu; exact hu
    have hne : ENNReal.ofReal (1 / 25600 : ℝ)⁻¹ * valleyMeas SL D Goodᶜ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have h1 := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
    simpa only [SB, Set.mem_ofPred_eq, show ((1 / 25600 : ℝ)⁻¹) = 25600 by norm_num] using h1
  have h910Fail_le : (valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
      ¬ ENNReal.ofReal ((9 / 10 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ≤
        volume { t : ℝ | 0 < t ∧ t < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧
          lowerPairFinite SL (q.1, t) ∧ valleyCount SL 1 D (lowerPairMap SL (q.1, t)) = 1 } }).toReal ≤
      10 * (valleyMeas SL D Goodᶜ).toReal := by
    let SB : Set (LiftState Torus) := { x | valleySmallerRise (SL.H x) x.2.2 < ⊤ ∧
      ¬ ENNReal.ofReal ((9 / 10 : ℝ) * (valleySmallerRise (SL.H x) x.2.2).toReal) ≤
        volume { t : ℝ | 0 < t ∧ t < (valleySmallerRise (SL.H x) x.2.2).toReal ∧
          lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D (lowerPairMap SL (x, t)) = 1 } }
    have hb_m : Measurable fun q : LiftState Torus × ℝ => (valleySmallerRise (SL.H q.1) q.1.2.2).toReal :=
      ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst)
    have hS910_m : MeasurableSet { q : LiftState Torus × ℝ |
        0 < q.2 ∧ q.2 < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧
        lowerPairFinite SL q ∧ valleyCount SL 1 D (lowerPairMap SL q) = 1 } :=
      (measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_snd hb_m).inter ((measurableSet_lowerPairFinite SL).inter
          (((measurableSet_singleton 1).preimage (measurable_valleyCount SL 1 D)).preimage (measurable_lowerPairMap SL))))
    have hSB_m : MeasurableSet SB :=
      (measurableSet_lt (measurable_valleySmallerRise SL) measurable_const).inter
        (measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_const.mul
          (ENNReal.measurable_toReal.comp (measurable_valleySmallerRise SL))))
          (measurable_measure_prodMk_left hS910_m)).compl
    have hle := valleyMeas_slice_fail_le SL hD_pos (α := 1 / 10) (by norm_num) hGood_m hSB_m
      (fun x hx => hx.1.ne) fun x hx hxD hxTop => by
        set b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
        have hb_pos : 0 < b₀ := by
          have h1 := ENNReal.toReal_strict_mono hxTop.ne hxD; rw [ENNReal.toReal_ofReal hD_pos.le] at h1; linarith
        have hcov : Ioo 0 b₀ ⊆ { t | 0 < t ∧ t < b₀ ∧ lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D (lowerPairMap SL (x, t)) = 1 } ∪
            { t | 0 < t ∧ t < b₀ ∧ (x, t) ∉ Good } := fun t ht => by
          by_cases hG : (x, t) ∈ Good
          · exact Or.inl ⟨ht.1, ht.2, hG.1, hG.2.1⟩
          · exact Or.inr ⟨ht.1, ht.2, hG⟩
        have hlt : volume { t | 0 < t ∧ t < b₀ ∧ lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D (lowerPairMap SL (x, t)) = 1 } <
            ENNReal.ofReal ((9 / 10 : ℝ) * b₀) := lt_of_not_ge hx.2
        have hu : volume (Ioo 0 b₀) ≤
            volume { t | 0 < t ∧ t < b₀ ∧ lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D (lowerPairMap SL (x, t)) = 1 } +
            volume { t | 0 < t ∧ t < b₀ ∧ (x, t) ∉ Good } :=
          (measure_mono hcov).trans (measure_union_le _ _)
        rw [Real.volume_Ioo, sub_zero] at hu
        have hsplit : ENNReal.ofReal b₀ = ENNReal.ofReal ((9 / 10 : ℝ) * b₀) + ENNReal.ofReal ((1 / 10 : ℝ) * b₀) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        rw [hsplit] at hu; by_contra hlt2; push Not at hlt2
        exact not_lt.mpr hu (ENNReal.add_lt_add hlt hlt2)
    have hne : ENNReal.ofReal (1 / 10 : ℝ)⁻¹ * valleyMeas SL D Goodᶜ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have h1 := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
    simpa only [SB, Set.mem_ofPred_eq, show ((1 / 10 : ℝ)⁻¹) = 10 by norm_num] using h1
  have hTrim_le : (valleyMeas SL D (TrimmedOffsetDom SL)ᶜ).toReal ≤ (1 / 16 + 1 / 500 : ℝ) * (valleyMeas SL D univ).toReal := by
    have := SL.isProb
    have hle_enn : valleyMeas SL D (TrimmedOffsetDom SL)ᶜ ≤
        ENNReal.ofReal (1 / 16 + 1 / 500 : ℝ) * valleyMeas SL D univ +
        valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } := by
      have hm_top : MeasurableSet { q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } :=
        (measurableSet_singleton ⊤).preimage ((measurable_valleySmallerRise SL).comp measurable_fst)
      have hsub1 : (TrimmedOffsetDom SL)ᶜ ⊆ ((TrimmedOffsetDom SL)ᶜ ∩ { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ }) ∪
          { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } := fun q hq => by
        by_cases ht : valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤
        · exact Or.inr ht
        · exact Or.inl ⟨hq, lt_top_iff_ne_top.mpr ht⟩
      refine (measure_mono hsub1).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
      have hT_m : MeasurableSet ((TrimmedOffsetDom SL)ᶜ ∩ { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ }) :=
        (measurableSet_trimmedOffsetDom SL).compl.inter (measurableSet_lt ((measurable_valleySmallerRise SL).comp measurable_fst) measurable_const)
      rw [valleyMeas, Measure.restrict_apply hT_m, Measure.restrict_apply_univ,
        Measure.prod_apply (hT_m.inter (measurableSet_valleyDom SL D)),
        Measure.prod_apply (measurableSet_valleyDom SL D), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      by_cases hx : ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 ∧ valleySmallerRise (SL.H x) x.2.2 < ⊤
      · set b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
        have hb_eq : valleySmallerRise (SL.H x) x.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hx.2.ne).symm
        have hbD : 1000 < b₀ := by
          have := ENNReal.toReal_strict_mono hx.2.ne hx.1; rw [ENNReal.toReal_ofReal hD_pos.le] at this; linarith
        have hDspec := dyadicBand_spec (by linarith : 1 ≤ b₀)
        have hEspec := lowerBinEdge_spec (by linarith : 1 ≤ b₀)
        have hD_ge500 : 500 < dyadicBand b₀ := by linarith [hDspec.2.2.1]
        have hD_inv : (dyadicBand b₀)⁻¹ ≤ b₀ / 500 := by
          have h1 : (dyadicBand b₀)⁻¹ ≤ 1 / 500 := by rw [one_div]; exact inv_anti₀ (by norm_num) hD_ge500.le
          nlinarith
        have hdom_eq : Prod.mk x ⁻¹' valleyDom SL D = Ioo 0 b₀ := by
          ext t; simp only [mem_preimage, valleyDom, mem_ofPred_eq, mem_Ioo]
          exact ⟨fun ⟨_, ht0, ht⟩ => ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp (hb_eq ▸ ht)⟩,
            fun ⟨ht0, ht⟩ => ⟨hx.1, ht0, hb_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ht⟩⟩
        have hsub_t : Prod.mk x ⁻¹' (((TrimmedOffsetDom SL)ᶜ ∩ { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ }) ∩ valleyDom SL D) ⊆
            Ioc 0 ((1 / 32 : ℝ) * dyadicBand b₀) ∪ Ico (lowerBinEdge b₀ - (1 / 32 : ℝ) * dyadicBand b₀) b₀ := by
          intro t ⟨⟨ht_not, _⟩, ht_dom⟩
          have htI : t ∈ Ioo 0 b₀ := hdom_eq ▸ ht_dom
          simp only [TrimmedOffsetDom, mem_compl_iff, mem_ofPred_eq, not_and, not_lt] at ht_not
          by_cases h1 : (1 / 32 : ℝ) * dyadicBand b₀ < t
          · exact Or.inr ⟨ht_not h1, htI.2⟩
          · exact Or.inl ⟨htI.1, le_of_not_gt h1⟩
        rw [hdom_eq, Real.volume_Ioo, sub_zero]
        refine (measure_mono hsub_t).trans ((measure_union_le _ _).trans ?_)
        rw [Real.volume_Ioc, sub_zero, Real.volume_Ico, ← ENNReal.ofReal_add (by linarith [hDspec.1]) (by linarith [hEspec.2, hDspec.1]),
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hDspec.2.1, hEspec.1, hD_inv])
      · have hemp : Prod.mk x ⁻¹' (((TrimmedOffsetDom SL)ᶜ ∩ { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ }) ∩ valleyDom SL D) = ∅ := by
          ext t; simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, valleyDom, mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, hlt⟩, hDlt, _, _⟩; exact hx ⟨hDlt, hlt⟩
        rw [hemp, measure_empty]; exact zero_le
    rw [htop_null, add_zero] at hle_enn
    have hfin : ENNReal.ofReal (1 / 16 + 1 / 500 : ℝ) * valleyMeas SL D univ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω_fin.ne
    have h1 := ENNReal.toReal_mono hfin hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
  -- Combine all losses for `RetDomᶜ`
  have hRet_ge : (13 / 16 : ℝ) * L_loss ≤ (valleyMeas SL D RetDom).toReal := by
    obtain ⟨_, hnull_inj, _, _⟩ := prod_null_tie_and_inj SL
    have hInj_null : valleyMeas SL D { q | ¬ Function.Injective q.1.2.2 } = 0 := by
      rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
      exact measure_mono_null inter_subset_left hnull_inj
    have hD_null : valleyMeas SL D { q | ¬ ENNReal.ofReal (max D 100) < valleySmallerRise (SL.H q.1) q.1.2.2 } = 0 := by
      have hmax : max D 100 = D := max_eq_left (by linarith)
      rw [hmax, valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
      have hemp : { q : LiftState Torus × ℝ | ¬ ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 } ∩ valleyDom SL D = ∅ := by
        ext q; simp only [mem_inter_iff, mem_ofPred_eq, valleyDom, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _, _⟩; exact h1 h2
      rw [hemp, measure_empty]
    have hcov : RetDomᶜ ⊆ { q | ¬ Function.Injective q.1.2.2 } ∪
        { q | ¬ ENNReal.ofReal (max D 100) < valleySmallerRise (SL.H q.1) q.1.2.2 } ∪
        { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∪
        { q | ∃ t : ℤ, q.1.1 t ∈ B_torus } ∪
        { q | ¬ HasSideShape7a SL q.1 } ∪
        { q | valleyTransverseDet SL q.1 = 0 ∨
          (Real.sqrt (dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) +
            β_seq n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) / 10 <
          |Real.log (|valleyTransverseDet SL q.1|)| } ∪
        { q | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧
          valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
          (q.1, ρ_n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ∉ Good15 } ∪
        { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
          volume { t : ℝ | (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < t ∧
            t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧ (q.1, t) ∈ Good } = 0 } ∪
        { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
          ¬ ENNReal.ofReal ((9 / 10 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ≤
            volume { t : ℝ | 0 < t ∧ t < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧
              lowerPairFinite SL (q.1, t) ∧ valleyCount SL 1 D (lowerPairMap SL (q.1, t)) = 1 } } ∪
        (TrimmedOffsetDom SL)ᶜ := by
      intro q hq
      by_cases hT : q ∈ TrimmedOffsetDom SL
      · left
        have hnotV : q.1 ∉ ValSel := fun hv => hq ⟨hv, hT⟩
        by_cases h1 : Function.Injective q.1.2.2
        · by_cases h2 : ENNReal.ofReal (max D 100) < valleySmallerRise (SL.H q.1) q.1.2.2
          · by_cases h3 : valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤
            · by_cases hB : ∀ t : ℤ, q.1.1 t ∉ B_torus
              · by_cases h4 : HasSideShape7a SL q.1
                · by_cases h5 : valleyTransverseDet SL q.1 ≠ 0 ∧
                      |Real.log (|valleyTransverseDet SL q.1|)| ≤
                        (Real.sqrt (dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) +
                          β_seq n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) / 10
                  · by_cases h6 : (q.1, ρ_n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ∈ Good15
                    · by_cases h7 : 0 < volume { t : ℝ |
                          (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < t ∧
                          t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧ (q.1, t) ∈ Good }
                      · by_cases h8 : ENNReal.ofReal ((9 / 10 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ≤
                            volume { t : ℝ | 0 < t ∧ t < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧
                              lowerPairFinite SL (q.1, t) ∧ valleyCount SL 1 D (lowerPairMap SL (q.1, t)) = 1 }
                        · exact absurd ⟨⟨h1, h2, h3, h4, h5.1, h5.2, h6.1, h7, h8⟩, hB, h6.2⟩ hnotV
                        · exact Or.inr ⟨h3, h8⟩
                      · exact Or.inl (Or.inr ⟨h3, le_antisymm (not_lt.mp h7) bot_le⟩)
                    · have hD2 : ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 :=
                        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left D 100)) h2
                      exact Or.inl (Or.inl (Or.inr ⟨hD2, h3, h6⟩))
                  · push Not at h5
                    refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
                    by_cases hdet0 : valleyTransverseDet SL q.1 = 0
                    · exact Or.inl hdet0
                    · exact Or.inr (h5 hdet0)
                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4))))
              · push Not at hB; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hB)))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (top_le_iff.mp (not_lt.mp h3))))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))))
      · exact Or.inr hT
    have hfin_u : ∀ S : Set (LiftState Torus × ℝ), valleyMeas SL D S ≠ ⊤ :=
      fun S => (lt_of_le_of_lt (measure_mono (subset_univ S)) hω_fin).ne
    have h_toR_u : ∀ A B : Set (LiftState Torus × ℝ),
        (valleyMeas SL D (A ∪ B)).toReal ≤ (valleyMeas SL D A).toReal + (valleyMeas SL D B).toReal := fun A B => by
      rw [← ENNReal.toReal_add (hfin_u A) (hfin_u B)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_u A, hfin_u B⟩) (measure_union_le A B)
    have hRet_compl_le : (valleyMeas SL D RetDomᶜ).toReal ≤
        L_loss / 256 + L_loss / 256 + 3072 * (valleyMeas SL D Good15ᶜ).toReal +
        25600 * (valleyMeas SL D Goodᶜ).toReal + 10 * (valleyMeas SL D Goodᶜ).toReal +
        (1 / 16 + 1 / 500 : ℝ) * (valleyMeas SL D univ).toReal := by
      have h0 := (ENNReal.toReal_mono (hfin_u _) (measure_mono hcov)).trans (h_toR_u _ _)
      have h1 := h0.trans (add_le_add (h_toR_u _ _) le_rfl)
      have h2 := h1.trans (add_le_add (add_le_add (h_toR_u _ _) le_rfl) le_rfl)
      have h3 := h2.trans (add_le_add (add_le_add (add_le_add (h_toR_u _ _) le_rfl) le_rfl) le_rfl)
      have h4 := h3.trans (add_le_add (add_le_add (add_le_add (add_le_add (h_toR_u _ _) le_rfl) le_rfl) le_rfl) le_rfl)
      have h5 := h4.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (h_toR_u _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
      have h6 := h5.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (h_toR_u _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
      have h7 := h6.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (h_toR_u _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
      have h8 := h7.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (h_toR_u _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
      rw [hInj_null, hD_null, htop_null, hB_null, ENNReal.toReal_zero] at h8
      linarith only [h8, h7a_le, hang_le, hρ_fail, hAuxFail_le, h910Fail_le, hTrim_le]
    have hRet_m : MeasurableSet RetDom := (hValSel_m.preimage measurable_fst).inter (measurableSet_trimmedOffsetDom SL)
    have hsumR : (valleyMeas SL D RetDom).toReal + (valleyMeas SL D RetDomᶜ).toReal = (valleyMeas SL D univ).toReal := by
      have hadd := measure_add_measure_compl (μ := valleyMeas SL D) hRet_m
      rw [← ENNReal.toReal_add (hfin_u _) (hfin_u _), hadd]
    have hε1 : ε_off ≤ L_loss / (128 * 30000) := min_le_left _ _
    nlinarith only [hsumR, hRet_compl_le, htot_lo, htot_hi, hGO_le, hGood15_le, hε1]
  -- Temporal-side pigeonhole via `R16.retained_valley_mass_and_side_pigeonhole`
  have hSide_ex : ∃ pOnLeft : Bool,
      (13 / 32 : ℝ) * L_loss ≤
        (valleyMeas SL D (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = pOnLeft })).toReal := by
    let ZL := (valleyMeas SL D (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = true })).toReal
    let ZR := (valleyMeas SL D (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = false })).toReal
    have hmR : MeasurableSet { q : LiftState Torus × ℝ | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = false } := by
      have heq : { q : LiftState Torus × ℝ | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = false } =
          { q | valleyPDir (SL.H q.1) q.1.2.2 = -1 }ᶜ := by ext q; simp
      rw [heq]; exact ((measurableSet_singleton (-1 : ℤ)).preimage ((measurable_valleyPDir SL).comp measurable_fst)).compl
    have hRet_m : MeasurableSet RetDom := (hValSel_m.preimage measurable_fst).inter (measurableSet_trimmedOffsetDom SL)
    have hdisj : Disjoint (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = true })
        (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = false }) :=
      Set.disjoint_left.mpr fun q h1 h2 => Bool.noConfusion (h1.2.symm.trans h2.2)
    have hunion : (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = true }) ∪
        (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = false }) = RetDom := by
      ext q; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; cases decide (valleyPDir (SL.H q.1) q.1.2.2 = -1) <;> [exact Or.inr ⟨h, rfl⟩; exact Or.inl ⟨h, rfl⟩]
    have hsum : ZL + ZR = (valleyMeas SL D RetDom).toReal := by
      have hf1 : valleyMeas SL D (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = true }) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
      have hf2 : valleyMeas SL D (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = false }) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
      dsimp only [ZL, ZR]
      rw [← ENNReal.toReal_add hf1 hf2, ← measure_union hdisj (hRet_m.inter hmR), hunion]
    obtain ⟨_, _, pOnLeft, hp_ge, _⟩ := retained_valley_mass_and_side_pigeonhole (Z_left := ZL) (Z_right := ZR) hL_pos
      (by linarith only [hsum, hRet_ge])
    refine ⟨pOnLeft, ?_⟩
    cases pOnLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp_ge; exact hp_ge
    · simp only [↓reduceIte] at hp_ge; exact hp_ge
  -- Simultaneous `(x, (99/100) x)` failure mass on `RetDom` is `< ε_bad`
  have hSim_lt : (valleyMeas SL D (RetDom ∩
      { q | q ∉ Good ∨ (q.1, (99 / 100 : ℝ) * q.2) ∉ Good })).toReal < ε_bad := by
    have hsub : RetDom ∩ { q | q ∉ Good ∨ (q.1, (99 / 100 : ℝ) * q.2) ∉ Good } ⊆
        Goodᶜ ∪ { q | (q.1, (99 / 100 : ℝ) * q.2) ∈ Goodᶜ } := by
      rintro q ⟨_, h1 | h2⟩; exact Or.inl h1; exact Or.inr h2
    have hsc := valleyMeas_scale_offset_le SL (D := D) (c := 99 / 100) (by norm_num) (by norm_num) hGood_m.compl
    have hle_enn : valleyMeas SL D (RetDom ∩ { q | q ∉ Good ∨ (q.1, (99 / 100 : ℝ) * q.2) ∉ Good }) ≤
        (1 + ENNReal.ofReal (99 / 100 : ℝ)⁻¹) * valleyMeas SL D Goodᶜ := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [add_mul, one_mul]; exact add_le_add le_rfl hsc
    have hne : (1 + ENNReal.ofReal (99 / 100 : ℝ)⁻¹) * valleyMeas SL D Goodᶜ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
        (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have h1 := ENNReal.toReal_mono hne hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (by norm_num)] at h1
    have hε2 : ε_off ≤ ε_bad / 4 := min_le_right _ _
    have hnn : 0 ≤ (valleyMeas SL D Goodᶜ).toReal := ENNReal.toReal_nonneg
    nlinarith only [h1, hGO_le, hε2, hnn]
  exact ⟨hRet_ge, hSide_ex, hSim_lt⟩

/-! ## 2. Reference Piece Shape & Reference `ArmBlockCtx` (`R15` L36–47 & L83–92) -/

/-- Reference piece shape on `p_ref = lowerPairMap SL (x, x₀)` for any `x ∈ R15ValleySelection`
(`lam₀ = 1 + 1 / a_ref < 2`, additive constant `d_shape`). -/
lemma r15Valley_ref_shape {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D) {B_torus GoodDisk : Set Torus} {C_B C₃ C₄ : ℝ} {m₀ : ℕ}
    {a_ref d_shape ρ β : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    {x : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β) :
    let b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
    let x₀ := ρ * dyadicBand b₀
    let p_ref := lowerPairMap SL (x, x₀)
    let l_ref := firstDropSide (SL.H x) (-1) x₀
    let r_ref := firstDropSide (SL.H x) 1 x₀
    (x, x₀) ∈ valleyDom SL D ∧
    1 ≤ l_ref ∧ 1 ≤ r_ref ∧ pairLag (SL.H p_ref.1) p_ref.2 = l_ref + r_ref ∧
    (∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
      let J := sidePeakDate (SL.H x) x.2.2 dir
      let p_J : ℕ := (J + (l_ref : ℤ)).toNat
      (p_J : ℤ) = J + (l_ref : ℤ) ∧ 1 ≤ p_J ∧ p_J < l_ref + r_ref ∧
      (if dir = -1 then p_J < l_ref else l_ref < p_J) ∧
      (∀ i : ℕ, inSeg p_J l_ref i → x₀ ≤ SL.H p_ref.1 (i : ℤ) - p_ref.2) ∧
      (∀ i : ℕ, (if dir = -1 then 1 ≤ i ∧ i ≤ l_ref else l_ref ≤ i ∧ i < l_ref + r_ref) →
        ∀ s : ℕ, inSeg p_J i s →
          SL.H p_ref.1 (i : ℤ) - p_ref.2 ≤
            (1 + 1 / a_ref) * (SL.H p_ref.1 (s : ℤ) - p_ref.2) + d_shape)) := by
  intro b₀ x₀ p_ref l_ref r_ref
  have hG := hx.1
  have hb_eq : valleySmallerRise (SL.H x) x.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hG.2.2.1.ne).symm
  have hb_gt : max D 100 < b₀ := by
    have := ENNReal.toReal_strict_mono hG.2.2.1.ne hG.2.1
    rwa [ENNReal.toReal_ofReal (by linarith [le_max_left D 100])] at this
  have hDb := dyadicBand_spec (by linarith [le_max_left D 100] : 1 ≤ b₀)
  have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; nlinarith [hρ.1, hDb.1]
  have hx₀_lt : x₀ < b₀ := by dsimp only [x₀]; nlinarith [hρ.2, hDb.2.1]
  have hDom : (x, x₀) ∈ valleyDom SL D :=
    ⟨lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left D 100)) hG.2.1, hx₀_pos,
      hb_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hx₀_lt⟩
  have hGO := hG.2.2.2.2.2.2.1
  have hsp := lowerPairMap_spec SL (by linarith : 0 ≤ D) hDom hGO.1 hGO.2.2.1; dsimp only at hsp
  have hpk := lowerPair_peaks_and_piece_shape SL (by linarith : 0 ≤ D) hDom hG.1 hGO.1 hGO.2.2.1 hGO.2.1
  dsimp only at hpk
  have hsh := hpk.2.2.2.2.2 ha.le hd_nn hd_le hx.2.2.1 hx.2.2.2
  refine ⟨hDom, hsp.1, hsp.2.1, hsp.2.2.1, fun dir hdir => ?_⟩
  intro J p_J
  have hJ_lt_ld : (J.natAbs : ℕ) < firstLowerDist (SL.H x) x.2.2 dir ∧ 1 ≤ J.natAbs ∧
      (if dir = -1 then J = -(J.natAbs : ℤ) else J = (J.natAbs : ℤ)) := by
    have hfd2 : 2 ≤ firstLowerDist (SL.H x) x.2.2 dir := by
      rcases hdir with rfl | rfl; exact hpk.1.1; exact hpk.2.1.1
    obtain ⟨m, hm1, hm2, hmeq⟩ := (sidePeakDate_spec hdir hG.1 (SL.H_zero x) hfd2).1
    dsimp only [J]; rw [hmeq]
    rcases hdir with rfl | rfl
    · simp; exact ⟨hm2, hm1⟩
    · simp; exact ⟨hm2, hm1⟩
  have hld_le_fd : firstLowerDist (SL.H x) x.2.2 dir ≤ firstDropSide (SL.H x) dir x₀ := by
    rcases hdir with rfl | rfl; exact hpk.1.2; exact hpk.2.1.2
  have hpJ_cast : (p_J : ℤ) = J + (l_ref : ℤ) := by
    dsimp only [p_J]
    rcases hdir with rfl | rfl
    · simp only [↓reduceIte] at hJ_lt_ld; omega
    · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hJ_lt_ld; omega
  have hpJ_bds : 1 ≤ p_J ∧ p_J < l_ref + r_ref ∧ (if dir = -1 then p_J < l_ref else l_ref < p_J) := by
    rcases hdir with rfl | rfl
    · simp only [↓reduceIte] at hJ_lt_ld ⊢; have := hsp.2.1; omega
    · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hJ_lt_ld ⊢; have := hsp.1; omega
  refine ⟨hpJ_cast, hpJ_bds.1, hpJ_bds.2.1, hpJ_bds.2.2, ?_, ?_⟩
  · -- Every `i ∈ inSeg p_J l_ref` lies inside the valley's defining side, so `SL.H x (i - l_ref) ≥ 0`, hence `Δ_ref i ≥ x₀`!
    intro i hi
    have hH_sub := lowerPairMap_H_sub SL (x, x₀) (i : ℤ)
    change SL.H p_ref.1 (i : ℤ) - p_ref.2 = SL.H x ((i : ℤ) - (l_ref : ℤ)) + x₀ at hH_sub
    rw [hH_sub]
    suffices hnn : 0 ≤ SL.H x ((i : ℤ) - (l_ref : ℤ)) by linarith
    by_cases hil : i = l_ref
    · rw [hil, sub_self, SL.H_zero]
    · let dist : ℕ := ((i : ℤ) - (l_ref : ℤ)).natAbs
      have hdist_pos : 1 ≤ dist := by dsimp only [dist]; omega
      have hdist_lt : dist < firstLowerDist (SL.H x) x.2.2 dir := by
        dsimp only [dist, inSeg] at hi ⊢
        rcases hdir with rfl | rfl
        · simp only [↓reduceIte] at hpJ_bds hJ_lt_ld; omega
        · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hpJ_bds hJ_lt_ld; omega
      have hfd_pos : 0 < firstLowerDist (SL.H x) x.2.2 dir := by omega
      have hnot := (firstLowerDist_spec (rfl : firstLowerDist (SL.H x) x.2.2 dir = _) hfd_pos).2 dist hdist_pos hdist_lt
      have heq : dir * (dist : ℤ) = (i : ℤ) - (l_ref : ℤ) := by
        dsimp only [dist, inSeg] at hi ⊢
        rcases hdir with rfl | rfl
        · simp only [↓reduceIte] at hpJ_bds; omega
        · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hpJ_bds; omega
      rw [heq] at hnot
      by_contra hneg; push Not at hneg
      exact hnot (Or.inl (by rw [SL.H_zero]; exact hneg))
  · -- Shape inequality from `hsh` (`lowerPair_peaks_and_piece_shape`)
    intro i hi s hs
    rcases hdir with rfl | rfl
    · simp only [↓reduceIte] at hi hJ_lt_ld hpJ_bds
      have hpJ_eq : p_J = l_ref - J.natAbs := by omega
      rw [hpJ_eq] at hs
      have hs1 := hsh.1 i hi.1 hi.2 s hs.1 hs.2
      simpa only [p_ref, l_ref, J] using hs1
    · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hi hJ_lt_ld hpJ_bds
      have hpJ_eq : p_J = l_ref + J.natAbs := by omega
      rw [hpJ_eq] at hs
      have hs2 := hsh.2 i hi.1 (by rw [hsp.2.2.1]; exact hi.2) s hs.1 hs.2
      simpa only [p_ref, l_ref, J] using hs2

/-- Builds the `ArmBlockCtx SD` and greedy block-norm hypothesis on the reference pair
`p_ref = lowerPairMap SL (x, x₀)` from either peak `J = sidePeakDate (SL.H x) x.2.2 dir` toward
the valley `l_ref` (`R15` L83–92). -/
lemma r15Valley_ref_armCtx {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D) {B_torus GoodDisk : Set Torus} {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (_hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ)) {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    {x : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    {dir : ℤ} (hdir : dir = -1 ∨ dir = 1)
    {v_J : ℝ × ℝ} (hv_norm : norm2 v_J ≤ 1)
    (hd_ge : 1 / Real.sqrt 2 ≤ det2 (x.2.1 (sidePeakDate (SL.H x) x.2.2 dir)) v_J) :
    let b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
    let x₀ := ρ * dyadicBand b₀
    let p_ref := lowerPairMap SL (x, x₀)
    let l_ref := firstDropSide (SL.H x) (-1) x₀
    let J := sidePeakDate (SL.H x) x.2.2 dir
    let p_J : ℕ := (J + (l_ref : ℤ)).toNat
    let lam₀ : ℝ := 1 + 1 / a_ref
    let κ : ℝ := (2 - lam₀) / 4
    let m_cut : ℝ := max (L_cut : ℝ) (shapeBlockCutoff C_B d_shape κ)
    ∃ ctx : ArmBlockCtx SD,
      ctx.orb = p_ref.1.1 ∧ ctx.H = SL.H p_ref.1 ∧ ctx.e = p_ref.1.2.1 ∧
      ctx.j = pairLag (SL.H p_ref.1) p_ref.2 ∧ ctx.p = p_J ∧ ctx.u = p_ref.2 ∧
      ctx.v = v_J ∧ ctx.d = det2 (x.2.1 J) v_J ∧
      ctx.d_min = 1 / Real.sqrt 2 ∧ ctx.C_B = C_B ∧ ctx.C_T = C_T ∧
      ctx.κ = κ ∧ ctx.W_const = W_const ∧ ctx.m_cut = m_cut ∧
      l_ref ≤ ctx.j ∧
      (∀ t : ℤ, (F.sec k_s).stepBound (ctx.orb t) ≤
        C_B * (2 + (min t.natAbs (t - (ctx.j : ℤ)).natAbs : ℝ)) ^ C_B) ∧
      (∀ a c : ℕ, inSeg ctx.p l_ref a → inSeg a l_ref c →
        (∀ i : ℕ, inSeg ctx.p a i → ctx.Δ a ≤ ctx.Δ i) →
        ctx.M_cut ≤ ctx.Δ a → ctx.Δ c ≤ ctx.Δ a - 1 →
        (∀ i : ℕ, inSeg a c i → i ≠ c → ctx.Δ a - 1 < ctx.Δ i) →
        ∀ i : ℕ, inSeg a c i → eucOpNorm (ctx.T a i) ≤ Real.exp ((1 - ctx.κ) * ctx.Δ a)) := by
  intro b₀ x₀ p_ref l_ref J p_J lam₀ κ m_cut
  have hsh := r15Valley_ref_shape hD ha hd_nn hd_le hρ hx
  dsimp only at hsh
  have hdir_sh := hsh.2.2.2.2 dir hdir
  have hBGP := hx.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hcons : IsConsistentSectionOrbit F k_s p_ref.1.1 (SL.H p_ref.1) p_ref.1.2.1 := by
    by_contra hnc
    exact hBGP.2.1 (subset_toMeasurable SL.ν _ hnc)
  have hlam₀_lt2 : lam₀ < 2 := by
    dsimp only [lam₀]; have : 1 / a_ref < 1 := (div_lt_one (by linarith)).mpr ha; linarith
  have hlam₀_gt1 : 1 < lam₀ := by
    dsimp only [lam₀]; have : 0 < 1 / a_ref := div_pos one_pos (by linarith); linarith
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  have hκ_le_q : κ ≤ 1 / 4 := by dsimp only [κ]; linarith
  have hκ_lt1 : κ < 1 := by linarith
  have hd_min_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hpJ_cast : (p_J : ℤ) = J + (l_ref : ℤ) := hdir_sh.1
  have hdet_eq : det2 (p_ref.1.2.1 (p_J : ℤ)) v_J = det2 (x.2.1 J) v_J := by
    change det2 (x.2.1 ((p_J : ℤ) + -(l_ref : ℤ))) v_J = det2 (x.2.1 J) v_J
    rw [show (p_J : ℤ) + -(l_ref : ℤ) = J by omega]
  have hd_abs : 1 / Real.sqrt 2 ≤ |det2 (x.2.1 J) v_J| :=
    hd_ge.trans (le_abs_self _)
  have hdisk0_raw := hasScaleTransferDisks_of_mem_goodDisk SD hcons hGD hBGP.2.2.2.2.1
  have hdiskj_raw := hasScaleTransferDisks_of_mem_goodDisk SD hcons hGD hBGP.2.2.2.2.2.1
  have hm_ge_L : (L_cut : ℝ) ≤ m_cut := le_max_left _ _
  have hdisk0 : HasScaleTransferDisks F k_s p_ref.1.1 0 W_const m_cut :=
    fun m hm => hdisk0_raw m (hm_ge_L.trans hm)
  have hdiskj : HasScaleTransferDisks F k_s p_ref.1.1 (pairLag (SL.H p_ref.1) p_ref.2 : ℤ) W_const m_cut :=
    fun m hm => hdiskj_raw m (hm_ge_L.trans hm)
  let ctx : ArmBlockCtx SD := {
    orb := p_ref.1.1
    H := SL.H p_ref.1
    e := p_ref.1.2.1
    hcons := hcons
    j := pairLag (SL.H p_ref.1) p_ref.2
    hj2 := hBGP.1
    p := p_J
    hpj := by rw [hsh.2.2.2.1]; exact hdir_sh.2.2.1.le
    hdense := fun i _ _ => hBGP.2.2.1 i
    u := p_ref.2
    v := v_J
    hv := hv_norm
    d := det2 (x.2.1 J) v_J
    d_min := 1 / Real.sqrt 2
    hd_min_pos := hd_min_pos
    hd_ge := hd_abs
    hdet_pk := hdet_eq
    C_B := C_B
    hCB := by linarith
    C_T := C_T
    hCT := hCT2
    htri := fun ha' hb' hm' => htri_all hcons hBGP.2.2.2.2.2.2.2.2.1 hBGP.2.2.2.2.2.2.2.2.2 ha' hb' hm'
    hdepth := hBGP.2.2.2.2.2.2.2.2.2
    κ := κ
    hκ_pos := hκ_pos
    hκ_lt1 := hκ_lt1
    W_const := W_const
    hW1 := hW1
    m_cut := m_cut
    hdisk0 := hdisk0
    hdiskj := hdiskj
  }
  have hlag_eq : pairLag (SL.H p_ref.1) p_ref.2 = l_ref + firstDropSide (SL.H x) 1 x₀ := hsh.2.2.2.1
  refine ⟨ctx, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by change l_ref ≤ pairLag (SL.H p_ref.1) p_ref.2; rw [hlag_eq]; omega,
    hBGP.2.2.2.2.2.2.2.2.1, fun a c ha_seg hc_seg _ hcut hdrop hfirst => ?_⟩
  have hl_le_j : l_ref ≤ ctx.j := by change l_ref ≤ pairLag (SL.H p_ref.1) p_ref.2; rw [hlag_eq]; omega
  have haj : a ≤ ctx.j := ha_seg.2.trans (max_le ctx.hpj hl_le_j)
  have hcj : c ≤ ctx.j := hc_seg.2.trans (max_le haj hl_le_j)
  refine ordinary_block_norm_of_shape SL (ctx := ctx) (x := p_ref.1) (lam := lam₀) rfl rfl hCB6
    hBGP.2.2.2.2.2.2.2.2.1 hd_nn hκ_le_q (by dsimp only [ctx, κ]; linarith)
    (le_max_right (L_cut : ℝ) (shapeBlockCutoff C_B d_shape κ))
    haj hcj hcut hdrop hfirst fun i hi hic => ?_
  have hi_piece : if dir = -1 then 1 ≤ i ∧ i ≤ l_ref else l_ref ≤ i ∧ i < l_ref + firstDropSide (SL.H x) 1 x₀ := by
    have hpJ_side := hdir_sh.2.2.2.1
    have hpJ_1 := hdir_sh.2.1
    have hpJ_2 := hdir_sh.2.2.1
    change inSeg p_J l_ref a at ha_seg
    dsimp only [inSeg] at ha_seg hc_seg hi
    rcases hdir with rfl | rfl
    · simp only [↓reduceIte] at hpJ_side ⊢
      change p_J < l_ref at hpJ_side
      change 1 ≤ p_J at hpJ_1
      omega
    · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hpJ_side ⊢
      change l_ref < p_J at hpJ_side
      change p_J < l_ref + firstDropSide (SL.H x) 1 x₀ at hpJ_2
      omega
  have ha_in : inSeg p_J i a := by
    change inSeg p_J l_ref a at ha_seg
    dsimp only [inSeg] at ha_seg hc_seg hi ⊢; omega
  exact hdir_sh.2.2.2.2.2 i hi_piece a ha_in

end

end SmallParameterStandardMap.TwoPeak.R18
