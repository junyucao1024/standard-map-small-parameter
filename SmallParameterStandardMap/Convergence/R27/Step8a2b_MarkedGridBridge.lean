module

public import SmallParameterStandardMap.Convergence.R27.Step8a2b1_MarkedProfileCov
public import SmallParameterStandardMap.Convergence.R27.Step3_Elimination
public import SmallParameterStandardMap.Convergence.R27.Step4_JetGraphsAndDerivs
public import SmallParameterStandardMap.Convergence.R27.Step5a_UnitColumnSpeed

@[expose] public section

/-!
# R27 Step 8a2b (`R27` Marked Grid → `R26SamplingBridge` & `R26GridProfileData`)

Assembles the complete `R25` + `R26` bridge from any `G : MarkedProfileGrid γ D_all`:
- `build_marked_grid_bridge`: applies `Step3.ae_tensor_separation`, `Step3.ae_elim_row_tuple`,
  `Step4.build_r25_part_system`, `Step4.build_r25_col_part_system`, `Step5.ae_unit_column_speed`,
  and `Step8a2b1.marked_profile_cov_mod_deg4` on `mkMarkedExchangeableData G` and
  `mkMarkedChartSystem` to produce `(B : R26SamplingBridge, G_prof : R26GridProfileData B G.m)`
  with `B.μ_pair = G.π.map (fun ω => ((toLastGeOneSection (G.X ω)).encode, (toLastGeOneSection (G.Z ω)).encode))`.
-/

namespace SmallParameterStandardMap.R27.Step8

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3 SmallParameterStandardMap.R27.Step4
  SmallParameterStandardMap.R27.Step5 SmallParameterStandardMap.R27.Step6 SmallParameterStandardMap.R27.Step7 SmallParameterStandardMap.Rigidity.R23

/-- Upgrades any `G : MarkedProfileGrid γ D_all` (with `D_09 ∪ D_24 ⊆ D_all`) to a complete
`R26SamplingBridge` and `R26GridProfileData B G.m` whose section pair law `B.μ_pair` is the
law of `((toLastGeOneSection (G.X ω)).encode, (toLastGeOneSection (G.Z ω)).encode)`. -/
theorem build_marked_grid_bridge {γ : ℝ} {D_09 D_24 D_all : Set ℝ}
    (hD09 : D_09.Countable) (hD24 : D_24.Countable) (hsub : D_09 ∪ D_24 ⊆ D_all)
    (h09 : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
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
                      HasApproxDerivAt c (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t)
    (hR23 : RegularProfilesProp)
    (h24 : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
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
                    HasApproxDerivAt (fun s => (V_star (z.1, radianLiftProj (C.Γ 0 s))).2) w.2 t))
    (G : MarkedProfileGrid γ D_all) :
    letI := G.mΩ
    ∃ (B : R26SamplingBridge γ G.R_bound (ExtTailSpace MarkCode MarkCode G.m) MarkCode MarkCode),
      B.μ_pair = G.π.map (fun ω =>
        ((toLastGeOneSection (G.X ω)).encode, (toLastGeOneSection (G.Z ω)).encode)) ∧
      Nonempty (R26GridProfileData B G.m) := by
  let _ := G.mΩ
  have _ : IsProbabilityMeasure G.π := G.isProb
  let _ : MeasurableSpace (ExtTailSpace MarkCode MarkCode G.m) := Prod.instMeasurableSpace
  let _ : MeasurableSpace (ℝ × MarkCode) := Prod.instMeasurableSpace
  let _ : MeasurableSpace (ExtTailSpace MarkCode MarkCode G.m × (ℝ × MarkCode) × (ℝ × MarkCode)) :=
    Prod.instMeasurableSpace
  have hV_star : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
      ∀ (A : ℝ), 0 < A → A ∉ D_24 →
        ∃ (V_star : (Fin d.period × RadianTorus) → ℝ × ℝ),
          ∀ (w : Fin d.period × RadianTorus) (E_w Y_w : ℝ × ℝ) (χ_w : ℝ),
            IsScheduleRegular A d w E_w Y_w χ_w →
            V_star (scheduleMap A d w) =
              matApp (scheduleDerivMat A d w) (V_star w) + (A * d.entry w.1.val * sineRad w.2.1, 0) ∧
            ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
              norm2 (V_star ((scheduleMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
              norm2 (V_star ((scheduleInvMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)) := by
    intro d hd A hA hA24
    obtain ⟨V_star, _, hV, _⟩ := h24 d hd A hA hA24
    exact ⟨V_star, hV⟩
  let C := mkMarkedChartSystem G.frameFamily_analytic G.frameFamily_det_ne_zero
    G.R_pos hD24 hR23 hV_star
  let D := mkMarkedExchangeableData G
  let H := ExtTailSpace MarkCode MarkCode G.m
  let P_H : Measure H := D.extTailLaw G.m
  have hprob_H : IsProbabilityMeasure P_H := D.isProbabilityMeasure_extTailLaw G.m
  let κ₁ : Kernel H (ℝ × MarkCode) := D.μ_H.comap Prod.fst measurable_fst
  let κ₂ : Kernel H (ℝ × MarkCode) := D.ν_H.comap Prod.fst measurable_fst
  let a₁ : H → ℝ := fun h => h.1.1.1
  let b₁ : H → ℝ := fun h => h.1.1.2.1
  let a₂ : H → ℝ := fun h => h.1.1.2.2.1
  let b₂ : H → ℝ := fun h => h.1.1.2.2.2
  have ha₁ : Measurable a₁ := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hb₁ : Measurable b₁ := measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have ha₂ : Measurable a₂ := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hb₂ : Measurable b₂ := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hgrid := ae_grid_polynomial_eq_F_val_F_dag hD09 hD24 hsub h09 hR23 h24 G
  have hae_gm := ae_markGoodMark_and_goodCurve_of_grid hD09 hD24 hsub h09 hR23 h24 G
  have hdis := D.disintegrate_ext_pair G.m
  have hΨ_m : Measurable (fun ω => (D.extTailMap G.m ω, D.row 0 ω, D.col 0 ω)) :=
    (D.measurable_extTailMap G.m).prodMk ((D.measurable_row 0).prodMk (D.measurable_col 0))
  -- 1. Interval bounds and conditional uniform / GoodMark hypotheses on `P_H`
  have hiv_bounds : ∀ᵐ h ∂P_H,
      -G.R_bound ≤ a₁ h ∧ a₁ h < b₁ h ∧ b₁ h ≤ G.R_bound ∧
      -G.R_bound ≤ a₂ h ∧ a₂ h < b₂ h ∧ b₂ h ≤ G.R_bound := by
    let IvSet : Set H := { h | -G.R_bound ≤ a₁ h ∧ a₁ h < b₁ h ∧ b₁ h ≤ G.R_bound ∧
      -G.R_bound ≤ a₂ h ∧ a₂ h < b₂ h ∧ b₂ h ≤ G.R_bound }
    have hIv_m : MeasurableSet IvSet :=
      (measurableSet_le measurable_const ha₁).inter ((measurableSet_lt ha₁ hb₁).inter
        ((measurableSet_le hb₁ measurable_const).inter ((measurableSet_le measurable_const ha₂).inter
          ((measurableSet_lt ha₂ hb₂).inter (measurableSet_le hb₂ measurable_const)))))
    exact (ae_map_iff (D.measurable_extTailMap G.m).aemeasurable hIv_m).mpr
      (G.intervals_sub.mono fun ω h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
  have hunif_ext : ∀ᵐ h ∂P_H,
      a₁ h < b₁ h ∧ a₂ h < b₂ h ∧
      (κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h) ∧
      (κ₂ h).map Prod.fst = unifIooMeasure (a₂ h) (b₂ h) := by
    have h1 := D.ae_fst_kernel_eq_unif
    rw [← D.extTailLaw_map_fst G.m] at h1
    exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun h hh => hh
  have hgm_pair : ∀ᵐ z ∂(P_H ⊗ₘ (κ₁ ×ₖ κ₂)), z.2.1.2 ∈ C.GoodMark ∧ z.2.2.2 ∈ C.GoodMark := by
    let GMSet : Set (H × (ℝ × MarkCode) × (ℝ × MarkCode)) :=
      { z | z.2.1.2 ∈ C.GoodMark ∧ z.2.2.2 ∈ C.GoodMark }
    have hGM_m : MeasurableSet GMSet :=
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)) C.meas_goodMark).inter
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)) C.meas_goodMark)
    rw [← hdis.2, ae_map_iff hΨ_m.aemeasurable hGM_m]
    exact hae_gm.mono fun ω h => ⟨h.1 0, h.2.1 0⟩
  have hgm_cond : ∀ᵐ h ∂P_H,
      (∀ᵐ r ∂(κ₁ h), r.2 ∈ C.GoodMark) ∧ (∀ᵐ b ∂(κ₂ h), b.2 ∈ C.GoodMark) := by
    let GM1 : Set (H × (ℝ × MarkCode) × (ℝ × MarkCode)) := { z | z.2.1.2 ∈ C.GoodMark }
    let GM2 : Set (H × (ℝ × MarkCode) × (ℝ × MarkCode)) := { z | z.2.2.2 ∈ C.GoodMark }
    have h1m : MeasurableSet GM1 := (measurable_snd.comp (measurable_fst.comp measurable_snd)) C.meas_goodMark
    have h2m : MeasurableSet GM2 := (measurable_snd.comp (measurable_snd.comp measurable_snd)) C.meas_goodMark
    have hz1 : (P_H ⊗ₘ (κ₁ ×ₖ κ₂)) GM1ᶜ = 0 := ae_iff.mp (hgm_pair.mono fun _ h => h.1)
    have hz2 : (P_H ⊗ₘ (κ₁ ×ₖ κ₂)) GM2ᶜ = 0 := ae_iff.mp (hgm_pair.mono fun _ h => h.2)
    rw [Measure.compProd_apply h1m.compl, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left h1m.compl)] at hz1
    rw [Measure.compProd_apply h2m.compl, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left h2m.compl)] at hz2
    filter_upwards [hz1, hz2] with h h1 h2
    refine ⟨?_, ?_⟩
    · rw [Kernel.prod_apply] at h1
      have hsec : Prod.mk h ⁻¹' GM1ᶜ = { r : ℝ × MarkCode | r.2 ∉ C.GoodMark } ×ˢ Set.univ := by
        ext ⟨r, b⟩; simp [GM1]
      rw [hsec, Measure.prod_prod, measure_univ, mul_one] at h1
      exact ae_iff.mpr h1
    · rw [Kernel.prod_apply] at h2
      have hsec : Prod.mk h ⁻¹' GM2ᶜ = Set.univ ×ˢ { b : ℝ × MarkCode | b.2 ∉ C.GoodMark } := by
        ext ⟨r, b⟩; simp [GM2]
      rw [hsec, Measure.prod_prod, measure_univ, one_mul] at h2
      exact ae_iff.mpr h2
  have hiv_full : ∀ᵐ h ∂P_H,
      -G.R_bound ≤ a₁ h ∧ a₁ h < b₁ h ∧ b₁ h ≤ G.R_bound ∧
      -G.R_bound ≤ a₂ h ∧ a₂ h < b₂ h ∧ b₂ h ≤ G.R_bound ∧
      (κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h) ∧
      (κ₂ h).map Prod.fst = unifIooMeasure (a₂ h) (b₂ h) ∧
      (∀ᵐ r ∂(κ₁ h), r.2 ∈ C.GoodMark) ∧ (∀ᵐ b ∂(κ₂ h), b.2 ∈ C.GoodMark) := by
    filter_upwards [hiv_bounds, hunif_ext, hgm_cond] with h hb hu hg
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2,
      hu.2.2.1, hu.2.2.2, hg.1, hg.2⟩
  -- 2. Tensor separation & row/column part systems (`Step3` + `Step4` + `Step5a`)
  let p₁ : H → ℝ × MarkCode → Fin (G.m + 1) → ℝ :=
    fun h r => explicitRowPolyCoeffs G.m C.F_val C.F_val (h, r)
  let p₂ : H → ℝ × MarkCode → Fin (G.m + 1) → ℝ :=
    fun h b => explicitColPolyCoeffs G.m C.F_val C.F_val (h, b)
  have hp₁_m : ∀ h, Measurable (p₁ h) := fun h =>
    (measurable_explicitRowPolyCoeffs G.m C.measurable_F_val C.measurable_F_val).comp
      (measurable_const.prodMk measurable_id)
  have hp₂_m : ∀ h, Measurable (p₂ h) := fun h =>
    (measurable_explicitColPolyCoeffs G.m C.measurable_F_val C.measurable_F_val).comp
      (measurable_const.prodMk measurable_id)
  have hid : ∀ᵐ h ∂P_H, ∀ᵐ rb ∂((κ₁ h).prod (κ₂ h)),
      C.F_val rb.1.2 rb.2.1 + (polyOfCoeffs (p₁ h rb.1)).eval rb.2.1 =
        C.F_val rb.2.2 rb.1.1 + (polyOfCoeffs (p₂ h rb.2)).eval rb.1.1 :=
    (D.ae_tensor_separation G.m C.measurable_F_val C.measurable_F_val hgrid).mono fun _ h => h.2.2
  obtain ⟨P_row, hrow_exh, hrow_der⟩ :=
    build_r25_part_system P_H κ₁ κ₂ C C ha₁ hb₁ hp₁_m hp₂_m hiv_full hid
  obtain ⟨P_col, hcol_exh, hcol_der⟩ :=
    build_r25_col_part_system P_H κ₁ κ₂ C C ha₂ hb₂ hp₁_m hp₂_m hiv_full hid
  have helim_ext : ∀ᵐ h ∂P_H, ∀ᵐ rs ∂(kernelPiFin κ₁ (G.m + 2) h),
      Function.Injective (fun i : Fin (G.m + 2) => (rs i).1) ∧
      ∃ P : Polynomial ℝ, P.natDegree ≤ G.m ∧
        ∀ᵐ b ∂(κ₂ h),
          (∑ i : Fin (G.m + 2), lagrangeWeights G.m (fun l => (rs l).1) i *
            (C.F_val (rs i).2 b.1 - C.F_val b.2 (rs i).1) = P.eval b.1) ∧
          (∑ i : Fin (G.m + 2), lagrangeWeights G.m (fun l => (rs l).1) i *
            (C.F_dag (rs i).2 b.1 - C.F_dag b.2 (rs i).1) = (Polynomial.derivative P).eval b.1) := by
    have h1 := D.ae_elim_row_tuple G.m C.measurable_F_val (measurable_F_dag C)
      C.measurable_F_val (measurable_F_dag C) hgrid
    rw [← D.extTailLaw_map_fst G.m] at h1
    refine (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun h hh => ?_
    have hker : kernelPiFin κ₁ (G.m + 2) h = kernelPiFin D.μ_H (G.m + 2) h.1 := by
      rw [kernelPiFin_apply, kernelPiFin_apply]; rfl
    rwa [hker]
  have hcol_speed := ae_unit_column_speed P_H κ₁ κ₂ C C P_col hiv_full hcol_exh hcol_der helim_ext
  -- 3. Section pair law `μ_pair`, regularity, and `heightShift` invariance
  let ev := evalMark γ D_24 G.frameFamily
  have hev_m : Measurable (fun p : MarkCode × ℝ => (ev p.1 p.2).encode) :=
    measurable_evalMark_encode G.frameFamily_analytic hD24
  let secPairMap : G.Ω → CrossingCode × CrossingCode :=
    fun ω => ((toLastGeOneSection (G.X ω)).encode, (toLastGeOneSection (G.Z ω)).encode)
  have hsecPair_m : Measurable secPairMap := by
    have h1 : secPairMap = fun ω =>
        (toLastGeOneSectionCode γ (G.X ω).encode, toLastGeOneSectionCode γ (G.Z ω).encode) := by
      funext ω; simp [secPairMap, toLastGeOneSectionCode_encode]
    rw [h1]
    exact ((measurable_toLastGeOneSectionCode γ).comp G.meas_X).prodMk
      ((measurable_toLastGeOneSectionCode γ).comp G.meas_Z)
  let μ_pair : Measure (CrossingCode × CrossingCode) := G.π.map secPairMap
  have hprob_pair : IsProbabilityMeasure μ_pair :=
    ⟨by rw [Measure.map_apply hsecPair_m MeasurableSet.univ]; simp⟩
  have hμ_pair_reg : μ_pair (RegularSecCodeSet γ ×ˢ RegularSecCodeSet γ) = 1 := by
    rw [Measure.map_apply hsecPair_m ((measurableSet_regularSecCodeSet γ).prod (measurableSet_regularSecCodeSet γ)),
      ← prob_compl_eq_zero_iff (hsecPair_m ((measurableSet_regularSecCodeSet γ).prod
        (measurableSet_regularSecCodeSet γ)))]
    refine measure_mono_null (fun ω hnot => ?_) (ae_iff.mp hae_gm)
    intro hgm; apply hnot
    obtain ⟨χ_X, hregX⟩ := hgm.2.2.1
    obtain ⟨χ_Z, hregZ⟩ := hgm.2.2.2.1
    exact ⟨toLastGeOneSection_mem_regularSecCodeSet hregX,
      toLastGeOneSection_mem_regularSecCodeSet hregZ⟩
  have hae_eval_same : ∀ᵐ ω ∂G.π,
      (SameCrossingClass (ev (D.markL 0 ω) (G.t_pos 0 ω)) (G.X ω) ∧
        ∃ χ_X, IsScheduleRegular (ev (D.markL 0 ω) (G.t_pos 0 ω)).label.scale
          (ev (D.markL 0 ω) (G.t_pos 0 ω)).label.schedule
          (ev (D.markL 0 ω) (G.t_pos 0 ω)).point
          (ev (D.markL 0 ω) (G.t_pos 0 ω)).E
          (ev (D.markL 0 ω) (G.t_pos 0 ω)).Y χ_X) ∧
      (SameCrossingClass (ev (D.markR 0 ω) (G.s_pos 0 ω)) (G.Z ω) ∧
        ∃ χ_Z, IsScheduleRegular (ev (D.markR 0 ω) (G.s_pos 0 ω)).label.scale
          (ev (D.markR 0 ω) (G.s_pos 0 ω)).label.schedule
          (ev (D.markR 0 ω) (G.s_pos 0 ω)).point
          (ev (D.markR 0 ω) (G.s_pos 0 ω)).E
          (ev (D.markR 0 ω) (G.s_pos 0 ω)).Y χ_Z) := by
    filter_upwards [hae_gm, G.regular_and_scale] with ω hgm hreg
    exact ⟨evalMark_sameCrossingClass_of_isCanonicalRecentering G.frameFamily_det_ne_zero hR23
        (hgm.1 0) hreg.2.2.2.2.1,
      evalMark_sameCrossingClass_of_isCanonicalRecentering G.frameFamily_det_ne_zero hR23
        (hgm.2.1 0) hreg.2.2.2.2.2⟩
  have hinit1_m : Measurable (fun z : H × (ℝ × MarkCode) × (ℝ × MarkCode) => (ev z.2.1.2 z.2.2.1).encode) :=
    hev_m.comp ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hinit2_m : Measurable (fun z : H × (ℝ × MarkCode) × (ℝ × MarkCode) => (ev z.2.2.2 z.2.1.1).encode) :=
    hev_m.comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have hμ_init1_reg : ((P_H ⊗ₘ (κ₁ ×ₖ κ₂)).map (fun z => (ev z.2.1.2 z.2.2.1).encode)) (RegularCodeSet γ) = 1 := by
    rw [← hdis.2, Measure.map_map hinit1_m hΨ_m, Measure.map_apply (hinit1_m.comp hΨ_m) (measurableSet_regularCodeSet γ),
      ← prob_compl_eq_zero_iff ((hinit1_m.comp hΨ_m) (measurableSet_regularCodeSet γ))]
    refine measure_mono_null (fun ω hnot => ?_) (ae_iff.mp hae_eval_same)
    intro hs; apply hnot
    obtain ⟨χ_X, hregX⟩ := hs.1.2
    exact encode_mem_regularCodeSet hregX
  have hμ_init2_reg : ((P_H ⊗ₘ (κ₁ ×ₖ κ₂)).map (fun z => (ev z.2.2.2 z.2.1.1).encode)) (RegularCodeSet γ) = 1 := by
    rw [← hdis.2, Measure.map_map hinit2_m hΨ_m, Measure.map_apply (hinit2_m.comp hΨ_m) (measurableSet_regularCodeSet γ),
      ← prob_compl_eq_zero_iff ((hinit2_m.comp hΨ_m) (measurableSet_regularCodeSet γ))]
    refine measure_mono_null (fun ω hnot => ?_) (ae_iff.mp hae_eval_same)
    intro hs; apply hnot
    obtain ⟨χ_Z, hregZ⟩ := hs.2.2
    exact encode_mem_regularCodeSet hregZ
  have hμ_pair_eq_heightShift : ∀ δ : ℝ, 0 < δ →
      (P_H ⊗ₘ (κ₁ ×ₖ κ₂)).map (fun z =>
        ((toLastGeOneSection ((ev z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode,
         (toLastGeOneSection ((ev z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode)) = μ_pair := by
    intro δ _
    let f_sh : H × (ℝ × MarkCode) × (ℝ × MarkCode) → CrossingCode × CrossingCode := fun z =>
      ((toLastGeOneSection ((ev z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode,
       (toLastGeOneSection ((ev z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode)
    have hf_sh_m : Measurable f_sh := by
      have hrew : f_sh = fun z =>
          (toLastGeOneSectionCode γ (codeHeightShift (Real.log δ) (ev z.2.1.2 z.2.2.1).encode),
           toLastGeOneSectionCode γ (codeHeightShift (Real.log δ) (ev z.2.2.2 z.2.1.1).encode)) := by
        funext z; simp [f_sh, toLastGeOneSectionCode_encode, codeHeightShift_encode]
      rw [hrew]
      exact ((measurable_toLastGeOneSectionCode γ).comp
        (measurable_codeHeightShift.comp (measurable_const.prodMk hinit1_m))).prodMk
        ((measurable_toLastGeOneSectionCode γ).comp
          (measurable_codeHeightShift.comp (measurable_const.prodMk hinit2_m)))
    rw [← hdis.2, Measure.map_map hf_sh_m hΨ_m]
    ext S hS
    rw [Measure.map_apply (hf_sh_m.comp hΨ_m) hS, Measure.map_apply hsecPair_m hS]
    let S' : Set (CrossingCode × CrossingCode) :=
      (Prod.fst ⁻¹' RegularCodeSet γ ∩ Prod.snd ⁻¹' RegularCodeSet γ) ∩
        ((fun p : CrossingCode × CrossingCode =>
          (toLastGeOneSectionCode γ p.1, toLastGeOneSectionCode γ p.2)) ⁻¹' S)
    have hS'_m : MeasurableSet S' :=
      ((measurable_fst (measurableSet_regularCodeSet γ)).inter
        (measurable_snd (measurableSet_regularCodeSet γ))).inter
        ((((measurable_toLastGeOneSectionCode γ).comp measurable_fst).prodMk
          ((measurable_toLastGeOneSectionCode γ).comp measurable_snd)) hS)
    have hS'_inv : IsDateInvariantPairSet γ S' := by
      intro X₁ X₂ n₁ n₂
      have hreg_iff : ∀ (X : LabeledCrossing γ) (n : ℤ),
          (X.shiftDate n).encode ∈ RegularCodeSet γ ↔ X.encode ∈ RegularCodeSet γ := fun X n => by
        constructor
        · intro h
          obtain ⟨χ, hχ⟩ := exists_regular_of_encode_mem_regularCodeSet h
          have h0 : (X.shiftDate n).shiftDate (-n) = X := by
            rw [shiftDate_add, add_neg_cancel, shiftDate_zero]
          rw [← h0]; exact encode_mem_regularCodeSet (isScheduleRegular_shiftDate hχ (-n))
        · intro h
          obtain ⟨χ, hχ⟩ := exists_regular_of_encode_mem_regularCodeSet h
          exact encode_mem_regularCodeSet (isScheduleRegular_shiftDate hχ n)
      simp only [S', Set.mem_inter_iff, Set.mem_preimage, hreg_iff]
      refine and_congr_right fun ⟨h1, h2⟩ => ?_
      obtain ⟨χ₁, hχ₁⟩ := exists_regular_of_encode_mem_regularCodeSet h1
      obtain ⟨χ₂, hχ₂⟩ := exists_regular_of_encode_mem_regularCodeSet h2
      rw [toLastGeOneSectionCode_encode, toLastGeOneSectionCode_encode,
        toLastGeOneSectionCode_encode, toLastGeOneSectionCode_encode,
        toLastGeOneSection_shiftDate hχ₁ n₁, toLastGeOneSection_shiftDate hχ₂ n₂]
    have hlhs_ae : G.π ((f_sh ∘ fun ω => (D.extTailMap G.m ω, D.row 0 ω, D.col 0 ω)) ⁻¹' S) =
        G.π { ω | (((G.X ω).heightShift (Real.log δ)).encode,
          ((G.Z ω).heightShift (Real.log δ)).encode) ∈ S' } := by
      refine measure_congr ?_
      filter_upwards [hae_eval_same, hae_gm] with ω ⟨⟨⟨n₁, hn₁⟩, χ₁, hreg₁⟩, ⟨⟨n₂, hn₂⟩, χ₂, hreg₂⟩⟩ hgm
      obtain ⟨χX, hregX⟩ := hgm.2.2.1
      obtain ⟨χZ, hregZ⟩ := hgm.2.2.2.1
      have hsec1 : toLastGeOneSection ((ev (D.markL 0 ω) (G.t_pos 0 ω)).heightShift (Real.log δ)) =
          toLastGeOneSection ((G.X ω).heightShift (Real.log δ)) := by
        rw [hn₁, ← heightShift_shiftDate,
          toLastGeOneSection_shiftDate (isScheduleRegular_heightShift hreg₁ (Real.log δ)) n₁]
      have hsec2 : toLastGeOneSection ((ev (D.markR 0 ω) (G.s_pos 0 ω)).heightShift (Real.log δ)) =
          toLastGeOneSection ((G.Z ω).heightShift (Real.log δ)) := by
        rw [hn₂, ← heightShift_shiftDate,
          toLastGeOneSection_shiftDate (isScheduleRegular_heightShift hreg₂ (Real.log δ)) n₂]
      have hregX' := encode_mem_regularCodeSet (isScheduleRegular_heightShift hregX (Real.log δ))
      have hregZ' := encode_mem_regularCodeSet (isScheduleRegular_heightShift hregZ (Real.log δ))
      change (((toLastGeOneSection ((ev (D.markL 0 ω) (G.t_pos 0 ω)).heightShift (Real.log δ))).encode,
          (toLastGeOneSection ((ev (D.markR 0 ω) (G.s_pos 0 ω)).heightShift (Real.log δ))).encode) ∈ S) ↔
        ((((G.X ω).heightShift (Real.log δ)).encode,
          ((G.Z ω).heightShift (Real.log δ)).encode) ∈ S')
      rw [hsec1, hsec2]
      simp only [S', Set.mem_inter_iff, Set.mem_preimage, toLastGeOneSectionCode_encode]
      exact ⟨fun h => ⟨⟨hregX', hregZ'⟩, h⟩, fun h => h.2⟩
    have hrhs_ae : G.π (secPairMap ⁻¹' S) = G.π { ω | ((G.X ω).encode, (G.Z ω).encode) ∈ S' } := by
      refine measure_congr ?_
      filter_upwards [hae_gm] with ω hgm
      obtain ⟨χX, hregX⟩ := hgm.2.2.1
      obtain ⟨χZ, hregZ⟩ := hgm.2.2.2.1
      simp only [Set.mem_preimage, secPairMap, S', Set.mem_inter_iff, toLastGeOneSectionCode_encode]
      exact ⟨fun h => ⟨⟨encode_mem_regularCodeSet hregX, encode_mem_regularCodeSet hregZ⟩, h⟩,
        fun h => h.2⟩
    change G.π ((f_sh ∘ fun ω => (D.extTailMap G.m ω, D.row 0 ω, D.col 0 ω)) ⁻¹' S) = G.π (secPairMap ⁻¹' S)
    rw [hlhs_ae, hrhs_ae]
    exact G.height_inv (Real.log δ) S' hS'_m hS'_inv
  -- 4. Package `B : R26SamplingBridge`
  let B : R26SamplingBridge γ G.R_bound H MarkCode MarkCode :=
    { P_H := P_H
      prob_H := hprob_H
      κ₁ := κ₁
      markov_κ₁ := inferInstance
      κ₂ := κ₂
      markov_κ₂ := inferInstance
      C₁ := C
      C₂ := C
      a₁ := a₁
      b₁ := b₁
      a₂ := a₂
      b₂ := b₂
      P_row := P_row
      P_col := P_col
      hunif₁ := hunif_ext.mono fun _ h => ⟨h.1, h.2.2.1⟩
      hunif₂ := hunif_ext.mono fun _ h => ⟨h.2.1, h.2.2.2⟩
      hiv := hiv_bounds
      hrow_exh := hrow_exh
      hcol_exh := hcol_exh
      hrow_der := hrow_der
      hcol_der := hcol_der
      hcol_speed := hcol_speed
      evalRow := ev
      evalCol := ev
      meas_evalRow := hev_m
      meas_evalCol := hev_m
      μ_pair := μ_pair
      prob_pair := hprob_pair
      μ_pair_reg := hμ_pair_reg
      μ_init₁_reg := hμ_init1_reg
      μ_init₂_reg := hμ_init2_reg
      μ_pair_eq_heightShift := hμ_pair_eq_heightShift
      L_mul₁ := markFrameDetLip G.frameFamily G.frameFamily_analytic G.frameFamily_det_ne_zero
      L_mul₂ := markFrameDetLip G.frameFamily G.frameFamily_analytic G.frameFamily_det_ne_zero
      L_mul₁_nn := markFrameDetLip_nonneg G.frameFamily_analytic G.frameFamily_det_ne_zero
      L_mul₂_nn := markFrameDetLip_nonneg G.frameFamily_analytic G.frameFamily_det_ne_zero
      evalRow_align := fun hu hu' hx hx' hch =>
        evalMark_align G.frameFamily_analytic G.frameFamily_det_ne_zero G.R_pos hD24 hR23 hV_star hu hu' hx hx' hch
      evalCol_align := fun hu hu' hx hx' hch =>
        evalMark_align G.frameFamily_analytic G.frameFamily_det_ne_zero G.R_pos hD24 hR23 hV_star hu hu' hx hx' hch }
  -- 5. Package `G_prof : R26GridProfileData B G.m`
  let SepPair : Set (H × (ℝ × MarkCode) × (ℝ × MarkCode)) :=
    { z | C.F_val z.2.1.2 z.2.2.1 + (polyOfCoeffs (p₁ z.1 z.2.1)).eval z.2.2.1 =
        C.F_val z.2.2.2 z.2.1.1 + (polyOfCoeffs (p₂ z.1 z.2.2)).eval z.2.1.1 }
  have hSep_m : MeasurableSet SepPair := by
    have hms : Measurable (fun z : H × (ℝ × MarkCode) × (ℝ × MarkCode) => z.2.1.1) :=
      measurable_fst.comp (measurable_fst.comp measurable_snd)
    have hmA : Measurable (fun z : H × (ℝ × MarkCode) × (ℝ × MarkCode) => z.2.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_snd)
    have hmt : Measurable (fun z : H × (ℝ × MarkCode) × (ℝ × MarkCode) => z.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hmB : Measurable (fun z : H × (ℝ × MarkCode) × (ℝ × MarkCode) => z.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hL := (C.measurable_F_val.comp (hmA.prodMk hmt)).add
      (measurable_eval_polyOfCoeffs
        ((measurable_explicitRowPolyCoeffs G.m C.measurable_F_val C.measurable_F_val).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hmt)
    have hR := (C.measurable_F_val.comp (hmB.prodMk hms)).add
      (measurable_eval_polyOfCoeffs
        ((measurable_explicitColPolyCoeffs G.m C.measurable_F_val C.measurable_F_val).comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) hms)
    exact measurableSet_eq_fun hL hR
  have hae_Sep : ∀ᵐ z ∂B.μ_base, z ∈ SepPair := by
    rw [ae_iff]; change (P_H ⊗ₘ (κ₁ ×ₖ κ₂)) SepPairᶜ = 0
    rw [Measure.compProd_apply hSep_m.compl,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hSep_m.compl)]
    filter_upwards [hid] with h hh
    rw [Kernel.prod_apply]; exact ae_iff.mp hh
  let GoodRow : Set (H × (ℝ × MarkCode) × (ℝ × MarkCode)) :=
    { z | z.2.1.2 ∈ C.GoodMark ∧ z.2.2.1 ∈ Icc (-G.R_bound) G.R_bound ∧ (z.2.1.2, z.2.2.1) ∈ C.GoodEval }
  let GoodCol : Set (H × (ℝ × MarkCode) × (ℝ × MarkCode)) :=
    { z | z.2.2.2 ∈ C.GoodMark ∧ z.2.1.1 ∈ Icc (-G.R_bound) G.R_bound ∧ (z.2.2.2, z.2.1.1) ∈ C.GoodEval }
  have hGR_m : MeasurableSet GoodRow :=
    ((measurable_snd.comp (measurable_fst.comp measurable_snd)) C.meas_goodMark).inter
      (((measurable_fst.comp (measurable_snd.comp measurable_snd)) measurableSet_Icc).inter
        (((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))) C.meas_goodEval))
  have hGC_m : MeasurableSet GoodCol :=
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)) C.meas_goodMark).inter
      (((measurable_fst.comp (measurable_fst.comp measurable_snd)) measurableSet_Icc).inter
        (((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_fst.comp (measurable_fst.comp measurable_snd))) C.meas_goodEval))
  have hae_GR : ∀ᵐ z ∂B.μ_base, z ∈ GoodRow := by
    rw [ae_iff]; change (P_H ⊗ₘ (κ₁ ×ₖ κ₂)) GoodRowᶜ = 0
    rw [Measure.compProd_apply hGR_m.compl,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hGR_m.compl)]
    filter_upwards [hiv_full] with h ⟨_, _, _, ha2_lo, hab2, hb2_hi, _, hκ₂_unif, hgm1, _⟩
    rw [Kernel.prod_apply]; change ((κ₁ h).prod (κ₂ h)) (Prod.mk h ⁻¹' GoodRowᶜ) = 0
    have hsec_m : MeasurableSet (Prod.mk h ⁻¹' GoodRowᶜ) :=
      (measurable_const.prodMk measurable_id) hGR_m.compl
    rw [Measure.prod_apply hsec_m, lintegral_eq_zero_iff (measurable_measure_prodMk_left hsec_m)]
    filter_upwards [hgm1] with r hr
    have hnull_t : volume { t : ℝ | t ∈ Icc (-G.R_bound) G.R_bound ∧ (r.2, t) ∉ C.GoodEval } = 0 := by
      have h1 := ae_iff.mp (C.ae_goodEval r.2 hr)
      simpa only [not_imp] using h1
    have hsub_t : Prod.mk r ⁻¹' (Prod.mk h ⁻¹' GoodRowᶜ) ⊆
        Prod.fst ⁻¹' ((Ioo (a₂ h) (b₂ h))ᶜ ∪ { t : ℝ | t ∈ Icc (-G.R_bound) G.R_bound ∧ (r.2, t) ∉ C.GoodEval }) := by
      rintro b hb
      by_contra hnot
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_ofPred_eq, not_and] at hnot
      have hb_Icc : b.1 ∈ Icc (-G.R_bound) G.R_bound := ⟨ha2_lo.trans hnot.1.1.le, hnot.1.2.le.trans hb2_hi⟩
      exact hb ⟨hr, hb_Icc, hnot.2 hb_Icc⟩
    refine measure_mono_null hsub_t ?_
    have hmeas_u : MeasurableSet ((Ioo (a₂ h) (b₂ h))ᶜ ∪
        { t : ℝ | t ∈ Icc (-G.R_bound) G.R_bound ∧ (r.2, t) ∉ C.GoodEval }) :=
      measurableSet_Ioo.compl.union (measurableSet_Icc.inter
        ((measurable_const.prodMk measurable_id) C.meas_goodEval).compl)
    rw [← Measure.map_apply measurable_fst hmeas_u, hκ₂_unif]
    refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
    have hcompl0 : unifIooMeasure (a₂ h) (b₂ h) (Ioo (a₂ h) (b₂ h))ᶜ = 0 := by
      rw [unifIooMeasure_of_lt hab2, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioo.compl,
        Set.compl_inter_self, measure_empty, smul_zero]
    rw [hcompl0, zero_add]
    exact le_of_eq (unifIooMeasure_null_of_volume_null hab2 hnull_t)
  have hae_GC : ∀ᵐ z ∂B.μ_base, z ∈ GoodCol := by
    rw [ae_iff]; change (P_H ⊗ₘ (κ₁ ×ₖ κ₂)) GoodColᶜ = 0
    rw [Measure.compProd_apply hGC_m.compl,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hGC_m.compl)]
    filter_upwards [hiv_full] with h ⟨ha1_lo, hab1, hb1_hi, _, _, _, hκ₁_unif, _, _, hgm2⟩
    rw [Kernel.prod_apply]; change ((κ₁ h).prod (κ₂ h)) (Prod.mk h ⁻¹' GoodColᶜ) = 0
    have hsec_m : MeasurableSet (Prod.mk h ⁻¹' GoodColᶜ) :=
      (measurable_const.prodMk measurable_id) hGC_m.compl
    rw [Measure.prod_apply_symm hsec_m, lintegral_eq_zero_iff (measurable_measure_prodMk_right hsec_m)]
    filter_upwards [hgm2] with b hb
    have hnull_s : volume { s : ℝ | s ∈ Icc (-G.R_bound) G.R_bound ∧ (b.2, s) ∉ C.GoodEval } = 0 := by
      have h1 := ae_iff.mp (C.ae_goodEval b.2 hb)
      simpa only [not_imp] using h1
    have hsub_s : (fun r => (r, b)) ⁻¹' (Prod.mk h ⁻¹' GoodColᶜ) ⊆
        Prod.fst ⁻¹' ((Ioo (a₁ h) (b₁ h))ᶜ ∪ { s : ℝ | s ∈ Icc (-G.R_bound) G.R_bound ∧ (b.2, s) ∉ C.GoodEval }) := by
      rintro r hr
      by_contra hnot
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_ofPred_eq, not_and] at hnot
      have hr_Icc : r.1 ∈ Icc (-G.R_bound) G.R_bound := ⟨ha1_lo.trans hnot.1.1.le, hnot.1.2.le.trans hb1_hi⟩
      exact hr ⟨hb, hr_Icc, hnot.2 hr_Icc⟩
    refine measure_mono_null hsub_s ?_
    have hmeas_u : MeasurableSet ((Ioo (a₁ h) (b₁ h))ᶜ ∪
        { s : ℝ | s ∈ Icc (-G.R_bound) G.R_bound ∧ (b.2, s) ∉ C.GoodEval }) :=
      measurableSet_Ioo.compl.union (measurableSet_Icc.inter
        ((measurable_const.prodMk measurable_id) C.meas_goodEval).compl)
    rw [← Measure.map_apply measurable_fst hmeas_u, hκ₁_unif]
    refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
    have hcompl0 : unifIooMeasure (a₁ h) (b₁ h) (Ioo (a₁ h) (b₁ h))ᶜ = 0 := by
      rw [unifIooMeasure_of_lt hab1, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioo.compl,
        Set.compl_inter_self, measure_empty, smul_zero]
    rw [hcompl0, zero_add]
    exact le_of_eq (unifIooMeasure_null_of_volume_null hab1 hnull_s)
  have hgood_pair_ae : ∀ᵐ p ∂B.μ_pair, GoodCurveCode γ p.1 ∧ GoodCurveCode γ p.2 := by
    have hae_set : ∀ᵐ p ∂B.μ_pair, p ∈ GoodCurveCodeSet γ ×ˢ GoodCurveCodeSet γ := by
      change ∀ᵐ p ∂(G.π.map secPairMap), p.1 ∈ GoodCurveCodeSet γ ∧ p.2 ∈ GoodCurveCodeSet γ
      rw [ae_map_iff hsecPair_m.aemeasurable
        ((measurableSet_goodCurveCodeSet γ).prod (measurableSet_goodCurveCodeSet γ))]
      filter_upwards [hae_gm] with ω ⟨_, _, ⟨χX, hregX⟩, ⟨χZ, hregZ⟩, hbg⟩
      exact ⟨encode_mem_goodCurveCodeSet (isScheduleRegular_shiftDate hregX _) (hbg _).1,
        encode_mem_goodCurveCodeSet (isScheduleRegular_shiftDate hregZ _) (hbg _).2⟩
    exact hae_set.mono fun p ⟨h1, h2⟩ =>
      ⟨goodCurveCode_of_mem_goodCurveCodeSet h1, goodCurveCode_of_mem_goodCurveCodeSet h2⟩
  let G_prof : R26GridProfileData B G.m :=
    { hq_ge := G.m_ge_four
      F_L := C.F_val
      F_R := C.F_val
      p_row := fun h r => polyOfCoeffs (p₁ h r)
      q_col := fun h b => polyOfCoeffs (p₂ h b)
      hp_deg := fun h r => natDegree_polyOfCoeffs_le _
      hq_deg := fun h b => natDegree_polyOfCoeffs_le _
      SepPair := SepPair
      meas_SepPair := hSep_m
      ae_SepPair := hae_Sep
      sep_eq := fun _ hz => hz
      GoodRow := GoodRow
      GoodCol := GoodCol
      meas_GoodRow := hGR_m
      meas_GoodCol := hGC_m
      ae_GoodRow := hae_GR
      ae_GoodCol := hae_GC
      row_prof_cov := fun h r b₀ hb₀ δ hδ => by
        obtain ⟨P, hP_deg, hP⟩ := marked_profile_cov_mod_deg4 G.frameFamily_analytic
          G.frameFamily_det_ne_zero G.R_pos hD24 hR23 hV_star hb₀.1 hb₀.2.2 hδ
        exact ⟨P, hP_deg, fun b hb => hP b.1 hb.2.1 hb.2.2⟩
      col_prof_cov := fun h b r₀ hr₀ δ hδ => by
        obtain ⟨Q, hQ_deg, hQ⟩ := marked_profile_cov_mod_deg4 G.frameFamily_analytic
          G.frameFamily_det_ne_zero G.R_pos hD24 hR23 hV_star hr₀.1 hr₀.2.2 hδ
        exact ⟨Q, hQ_deg, fun r hr => hQ r.1 hr.2.1 hr.2.2⟩
      good_pair_ae := hgood_pair_ae }
  exact ⟨B, rfl, ⟨G_prof⟩⟩

end SmallParameterStandardMap.R27.Step8
