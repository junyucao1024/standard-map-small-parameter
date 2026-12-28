module

public import SmallParameterStandardMap.Convergence.R27.Step8a2b_MarkedGridBridge
public import SmallParameterStandardMap.Convergence.R27.Step8a2c_AnalyticMatchShift
public import SmallParameterStandardMap.Convergence.R27.Step8a2d_BorelRecenterShift
public import SmallParameterStandardMap.Convergence.R27.Step7a_GridDiffDiscrepancy

@[expose] public section

/-!
# R27 (`21e61dbd7a0debde`): Matching from a Two-Peak Profile Grid

Main theorem `SmallParameterStandardMap.twoPeakGridMatching_proof : TwoPeakGridMatchingProp`:
for every `γ > 1`, outside the countable exclusion set `D_exc := D_09 ∪ D_24 ⊆ (0, ∞)`
from `R09` (`FixedScheduleCurveTestProp`) and `R24` (`ScaleResponseObstructionProp`),
every `G : MarkedProfileGrid γ D_all` (`D_exc ⊆ D_all`) upgrades `(G.X, G.Z)` under `G.π`
to a simultaneous `(Φ_r, S_t)`-invariant `CrossingMatchLaw γ D_all`.

Pipeline:
1. `Step8a2b.build_marked_grid_bridge` constructs `(B : R26SamplingBridge, G_prof : R26GridProfileData)`
   with `B.μ_pair = law(toLastGeOneSection (G.X), toLastGeOneSection (G.Z))`.
2. `Step6b.ae_simultaneous_stable_invariance` + `Step8a2d.ae_stable_inv_of_section_inv`
   transfer a.e.-`t` simultaneous `S_t`-invariance from `B.μ_pair` to `(G.X, G.Z)`.
3. `Step7a.tendsto_integral_pairDiscrepancy_zero` + `Step7b.prob_alpha_ne_one_eq_zero_and_discrepancy_one_ae_zero`
   + `Step7b1b.pairDiscrepancy_pos_of_ne_one` force `pairDiscrepancy γ (G.m + 1) X_sec Z_sec 1 = 0` a.s.
4. `Step7b.exists_simultaneous_analytic_match_of_discrepancy_zero` + `Step8a2c.hasAnalyticMatch_shiftDate`
   produce the real-analytic physical-determinant-1 matching matrix germ `L(t)` on `(G.X, G.Z)`.
-/

namespace SmallParameterStandardMap

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step6 SmallParameterStandardMap.R27.Step7
  SmallParameterStandardMap.R27.Step8

/-- R27 (`21e61dbd7a0debde`): Matching from a Two-Peak Profile Grid. -/
theorem twoPeakGridMatching_proof : TwoPeakGridMatchingProp := by
  intro _hR08 hR09 hR23 hR24 γ hγ
  obtain ⟨D_09, hD09_cnt, hD09_pos, h09_raw⟩ := hR09 γ hγ
  obtain ⟨D_24, hD24_cnt, hD24_pos, h24_raw⟩ := hR24 γ hγ
  refine ⟨D_09 ∪ D_24, hD09_cnt.union hD24_cnt, Set.union_subset hD09_pos hD24_pos,
    fun D_all hsub G => ?_⟩
  let _ := G.mΩ
  let _ : IsProbabilityMeasure G.π := G.isProb
  -- Unpack `R09` and `R24` into the exact hypotheses of `Step8a2b.build_marked_grid_bridge`
  have h09 : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
      ∀ A : ℝ, 0 < A → A ∉ D_09 →
        ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.det ≠ 0 →
          ∀ᵐ z ∂scheduleArea d,
            ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
              radianLiftProj z_lift = z.2 →
              IsScheduleRegular A d z E Y χ → B.det * det2 E Y = 1 →
              Nonempty (CanonicalStableCurve A d z.1.val z_lift E Y B.det) ∧
              ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y B.det,
                ∀ c : ℝ → ℝ, Measurable c →
                  c 0 = B.det * det2 (curveCompSeq B C 0 0) E →
                  (∀ᵐ t ∂(volume : Measure ℝ),
                    ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
                      B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
                      IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t))
                        E_t (deriv (C.Γ 0) t) χ_t ∧
                      c t = B.det * det2 (curveCompSeq B C 0 t) E_t) →
                  HasApproxContAt c 0 ∧
                  ∃ c_dag : ℝ → ℝ, Measurable c_dag ∧
                    ∀ᵐ t ∂(volume : Measure ℝ),
                      HasApproxDerivAt c (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t := by
    intro d hd A hA hA09 B hB
    filter_upwards [(h09_raw d hd A hA hA09).2 B hB] with z hz
    intro z_lift E Y χ hzl hreg hbr
    obtain ⟨hne, hall⟩ := hz z_lift E Y χ hzl hreg hbr
    exact ⟨hne, fun C c hc hc0 hct =>
      let h1 := (hall C).1 c hc hc0 hct; ⟨h1.1, h1.2.1⟩⟩
  have h24 : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
      ∀ A : ℝ, 0 < A → A ∉ D_24 →
        ∃ (V_star : (Fin d.period × RadianTorus) → ℝ × ℝ),
          Measurable V_star ∧
          (∀ (z : Fin d.period × RadianTorus) (E Y : ℝ × ℝ) (χ : ℝ),
            IsScheduleRegular A d z E Y χ →
            V_star (scheduleMap A d z) =
              matApp (scheduleDerivMat A d z) (V_star z) +
                (A * d.entry z.1.val * sineRad z.2.1, 0) ∧
            ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
              norm2 (V_star ((scheduleMap A d)^[n] z)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
              norm2 (V_star ((scheduleInvMap A d)^[n] z)) ≤ C_ε * Real.exp (ε * (n : ℝ))) ∧
          (∀ᵐ z ∂scheduleArea d,
            ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
              radianLiftProj z_lift = z.2 →
              IsScheduleRegular A d z E Y χ → det2 E Y = 1 →
              ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y 1,
                ∀ᵐ t ∂(volume : Measure ℝ),
                  ¬ ∃ w : ℝ × ℝ,
                    HasApproxDerivAt (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).1) w.1 t ∧
                    HasApproxDerivAt (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).2) w.2 t) := by
    intro d hd A hA hA24
    obtain ⟨V_star, _, hV_m, _, hV_rec, _, hV_no⟩ := h24_raw d hd A hA hA24
    exact ⟨V_star, hV_m, hV_rec, hV_no.mono fun z hz z_lift E Y χ hzl hreg hbr C =>
      (hz z_lift E Y χ hzl hreg hbr C).2⟩
  obtain ⟨B, hμ_pair, ⟨G_prof⟩⟩ := build_marked_grid_bridge hD09_cnt hD24_cnt hsub h09 hR23 h24 G
  let _ : MeasurableSpace (Step3.ExtTailSpace MarkCode MarkCode G.m) := Prod.instMeasurableSpace
  let _ : MeasurableSpace (ℝ × MarkCode) := Prod.instMeasurableSpace
  let _ : MeasurableSpace ((ℝ × MarkCode) × (ℝ × MarkCode)) := Prod.instMeasurableSpace
  let _ : MeasurableSpace (Step3.ExtTailSpace MarkCode MarkCode G.m × (ℝ × MarkCode) × ℝ × MarkCode) :=
    Prod.instMeasurableSpace
  have hae_gm := ae_markGoodMark_and_goodCurve_of_grid hD09_cnt hD24_cnt hsub h09 hR23 h24 G
  let _ := B.prob_H; let _ := B.markov_κ₁; let _ := B.markov_κ₂
  let _ := B.isProb_μ_base; let _ := B.prob_pair
  let secPairMap : G.Ω → CrossingCode × CrossingCode :=
    fun ω => ((toLastGeOneSection (G.X ω)).encode, (toLastGeOneSection (G.Z ω)).encode)
  have hsecPair_m : Measurable secPairMap := by
    have h1 : secPairMap = fun ω =>
        (toLastGeOneSectionCode γ (G.X ω).encode, toLastGeOneSectionCode γ (G.Z ω).encode) := by
      funext ω; simp [secPairMap, toLastGeOneSectionCode_encode]
    rw [h1]
    exact ((measurable_toLastGeOneSectionCode γ).comp G.meas_X).prodMk
      ((measurable_toLastGeOneSectionCode γ).comp G.meas_Z)
  -- Step A: Simultaneous a.e.-`t` stable recentering invariance (`Step6b` + `Step8a2d`)
  have hstable_inv := ae_stable_inv_of_section_inv G.π hR23 G.meas_X G.meas_Z
    (hae_gm.mono fun _ h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    (by simpa only [hμ_pair] using B.ae_simultaneous_stable_invariance hR23)
  -- Step B: `pairDiscrepancy γ (G.m + 1) X_sec Z_sec 1 = 0` a.s. (`Step7a` + `Step7b`)
  have htend_D := tendsto_integral_pairDiscrepancy_zero B hR23 G_prof
  let δ_seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ_seq n := fun n => by dsimp [δ_seq]; positivity
  have hδ_tend : Tendsto δ_seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hδ_pos)
  have hpos_ne_one : ∀ᵐ pq ∂B.μ_pair, ∀ β : ℝ, β ≠ 1 → 0 < pairDiscrepancy γ (G.m + 1) pq.1 pq.2 β := by
    filter_upwards [G_prof.good_pair_ae] with pq ⟨_, ⟨Q, _, hQ_enc, _, hQ_bg⟩⟩ β hβ
    rw [← hQ_enc]
    exact pairDiscrepancy_pos_of_ne_one (by omega : 1 ≤ G.m + 1) hR23 hQ_bg hβ
  let _ : IsProbabilityMeasure (B.μ_base.map (baseAlpha B)) :=
    ⟨by rw [Measure.map_apply (measurable_baseAlpha B) MeasurableSet.univ]; simp⟩
  have hD_ae0 := (prob_alpha_ne_one_eq_zero_and_discrepancy_one_ae_zero
    (γ := γ) (m := G.m + 1) (l := atTop) (fun _ : ℕ => B.μ_base)
    (fun n z => (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log (δ_seq n)))).encode)
    (fun n z => (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log (δ_seq n)))).encode)
    (fun _ => baseAlpha B)
    (fun n => B.measurable_secHeightShift_row (δ_seq n))
    (fun n => B.measurable_secHeightShift_col (δ_seq n))
    (fun _ => measurable_baseAlpha B)
    B.μ_pair (B.μ_base.map (baseAlpha B))
    (fun n => B.μ_pair_eq_heightShift (δ_seq n) (hδ_pos n))
    (fun _ => rfl)
    hpos_ne_one
    (htend_D.comp hδ_tend)).2
  have hD_ω0 : ∀ᵐ ω ∂G.π,
      pairDiscrepancy γ (G.m + 1)
        (toLastGeOneSection (G.X ω)).encode (toLastGeOneSection (G.Z ω)).encode 1 = 0 := by
    have hmeas0 : MeasurableSet { pq : CrossingCode × CrossingCode |
        pairDiscrepancy γ (G.m + 1) pq.1 pq.2 1 = 0 } :=
      measurableSet_eq_fun (measurable_pairDiscrepancy γ (G.m + 1)).of_uncurry_right measurable_const
    rw [hμ_pair] at hD_ae0
    exact (ae_map_iff hsecPair_m.aemeasurable hmeas0).mp hD_ae0
  -- Step C: Real-analytic matching germ transported from `(X_sec, Z_sec)` to `(G.X, G.Z)` (`Step7b` + `Step8a2c`)
  have hanalytic_match : ∀ᵐ ω ∂G.π, HasAnalyticMatch (G.X ω) (G.Z ω) := by
    filter_upwards [hae_gm, hD_ω0] with ω ⟨_, _, ⟨χX, hregX⟩, ⟨χZ, hregZ⟩, hbg⟩ hD0
    set n₁ := lastGeOneDateCode γ (G.X ω).encode
    set n₂ := lastGeOneDateCode γ (G.Z ω).encode
    have hmatch_sec : HasAnalyticMatch (toLastGeOneSection (G.X ω)) (toLastGeOneSection (G.Z ω)) :=
      exists_simultaneous_analytic_match_of_discrepancy_zero (by omega : 1 ≤ G.m + 1) hR23
        (isScheduleRegular_shiftDate hregX n₁) (isScheduleRegular_shiftDate hregZ n₂)
        (hbg n₁).1 (hbg n₂).2 hD0
    have hback := hasAnalyticMatch_shiftDate hmatch_sec (-n₁) (-n₂)
    have h1 : (toLastGeOneSection (G.X ω)).shiftDate (-n₁) = G.X ω := by
      unfold toLastGeOneSection; rw [shiftDate_add, add_neg_cancel, shiftDate_zero]
    have h2 : (toLastGeOneSection (G.Z ω)).shiftDate (-n₂) = G.Z ω := by
      unfold toLastGeOneSection; rw [shiftDate_add, add_neg_cancel, shiftDate_zero]
    rwa [h1, h2] at hback
  -- Step D: Assemble `CrossingMatchLaw γ D_all` with `f := id`
  let M : CrossingMatchLaw γ D_all :=
    { Ω := G.Ω
      mΩ := G.mΩ
      π := G.π
      isProb := G.isProb
      X₁ := G.X
      X₂ := G.Z
      meas₁ := G.meas_X
      meas₂ := G.meas_Z
      regular_and_scale := by
        filter_upwards [G.regular_and_scale, hae_gm] with ω ⟨hLX, hLZ, hP, hQ, _, _⟩ ⟨_, _, hregX, hregZ, _⟩
        exact ⟨by rw [← hLX]; exact (hP 0).1, by rw [← hLZ]; exact (hQ 0).1, hregX, hregZ⟩
      ac₁ := G.ac_X
      ac₂ := G.ac_Z
      height_inv := fun r S hS hinv => G.height_inv (r : ℝ) S hS hinv
      stable_inv := hstable_inv
      analytic_match := hanalytic_match }
  exact ⟨M, id, measurable_id, MeasurePreserving.id G.π, fun _ => ⟨rfl, rfl⟩⟩

end SmallParameterStandardMap
