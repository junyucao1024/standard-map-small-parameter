module

public import SmallParameterStandardMap.Convergence.R27.Step8a2a1_MarkedEval
public import SmallParameterStandardMap.Convergence.R27.Step2_DeFinetti
public import SmallParameterStandardMap.Convergence.R27.Step5a1_DetDerivs
public import SmallParameterStandardMap.Convergence.R27.Step6b4a1_LyapBinsAndPolish

@[expose] public section

/-!
# R27 Step 8a2a2 (`R27` Marked Exchangeable Data, Full-Measure Good Marks & Grid Transfer)

Connects any `G : MarkedProfileGrid γ D_all` to `TwoListExchangeableData MarkCode MarkCode`
and transfers `G.grid_polynomial_eq` onto `(C.F_val, C.F_dag)`:
1. `instPolishSpaceMarkCode`, `instStandardBorelSpaceMarkCode`, `instNonemptyMarkCode`, and
   `mkMarkedExchangeableData`.
2. `ae_markGoodMark_and_goodCurve_of_grid`: full-measure `markGoodMark` for every `P_mark i` /
   `Q_mark j`, regularity of `X` / `Z`, and `BorelGoodCurve` (in `diagFrameMat`) for every integer
   date shift of `X` and `Z`.
3. `ae_eq_F_dag_of_hasApproxDerivAt`: Lebesgue-density + `Step5a1.tendsto_F_val_arg_secant`
   identification of approximate derivatives with `C.F_dag`.
4. `ae_grid_polynomial_eq_F_val_F_dag`: transfers `G.grid_polynomial_eq` onto `(C.F_val, C.F_dag)`
   via `Step2.ae_avoid_cross_null_L` / `ae_avoid_cross_null_R`.
-/

namespace SmallParameterStandardMap.R27.Step8

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step4 SmallParameterStandardMap.R27.Step5
  SmallParameterStandardMap.R27.Step6 SmallParameterStandardMap.Rigidity.R23

/-! ## 1. `StandardBorelSpace MarkCode` and `TwoListExchangeableData` from `MarkedProfileGrid` -/

instance instPolishSpaceMarkCode : PolishSpace MarkCode :=
  inferInstanceAs (PolishSpace (ℕ × CrossingCode))

instance instBorelSpaceMarkCode : BorelSpace MarkCode :=
  inferInstanceAs (BorelSpace (ℕ × CrossingCode))

instance instStandardBorelSpaceMarkCode : StandardBorelSpace MarkCode :=
  inferInstance

instance instNonemptyMarkCode : Nonempty MarkCode :=
  ⟨(0, (false, 1, 1, 0, (0, 0), (1, 0), (0, 1)))⟩

/-- Packages a `MarkedProfileGrid γ D_all` as a `TwoListExchangeableData MarkCode MarkCode`. -/
noncomputable def mkMarkedExchangeableData {γ : ℝ} {D_all : Set ℝ}
    (G : MarkedProfileGrid γ D_all) : TwoListExchangeableData MarkCode MarkCode where
  Ω := G.Ω
  mΩ := G.mΩ
  π := G.π
  isProb := G.isProb
  aL := G.aL
  bL := G.bL
  aR := G.aR
  bR := G.bR
  s_pos := G.s_pos
  t_pos := G.t_pos
  markL := fun i ω => (G.frameIdxP i ω, (G.P_mark i ω).encode)
  markR := fun j ω => (G.frameIdxQ j ω, (G.Q_mark j ω).encode)
  meas_intervals := G.meas_intervals
  meas_s := G.meas_s
  meas_t := G.meas_t
  meas_markL := fun i => (G.meas_frameIdxP i).prodMk (G.meas_P i)
  meas_markR := fun j => (G.meas_frameIdxQ j).prodMk (G.meas_Q j)
  intervals_lt := G.intervals_sub.mono fun _ h => ⟨h.2.1, h.2.2.2.2.1⟩
  exchangeable := G.exchangeable_marks
  positions_cond_uniform := G.positions_cond_uniform

/-! ## 2. Almost-sure `markGoodMark` and `BorelGoodCurve` (in `diagFrameMat`) -/

private lemma diagFrameDet_analytic {frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
    (k : ℕ) (u v : Fin 2) :
    AnalyticOnNhd ℝ (fun A => diagFrameMat (frameFamily k A).det u v) (Ioi 0) := by
  have hdet : AnalyticOnNhd ℝ (fun A => (frameFamily k A).det) (Ioi 0) := by
    have heq : (fun A => (frameFamily k A).det) =
        fun A => frameFamily k A 0 0 * frameFamily k A 1 1 -
          frameFamily k A 0 1 * frameFamily k A 1 0 :=
      funext fun A => Matrix.det_fin_two _
    rw [heq]
    exact ((hB_ana k 0 0).mul (hB_ana k 1 1)).sub ((hB_ana k 0 1).mul (hB_ana k 1 0))
  fin_cases u <;> fin_cases v <;> simp [diagFrameMat]
  · exact analyticOnNhd_const
  · exact analyticOnNhd_const
  · exact analyticOnNhd_const
  · exact hdet

private lemma mem_markGoodMark_of_crossing {γ : ℝ} {D_24 : Set ℝ}
    {frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)
    {fIdx : ℕ} {X : LabeledCrossing γ} {χ : ℝ}
    (hscale : X.label.scale ∉ D_24)
    (hdet : (frameFamily fIdx X.label.scale).det = X.label.multiplier)
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (hbg : BorelGoodCurve (frameFamily fIdx X.label.scale)
      X.label.scale X.label.schedule X.point X.Y) :
    (fIdx, X.encode) ∈ markGoodMark γ D_24 frameFamily := by
  have hd_eq : markSched γ (markIsAlt (fIdx, X.encode)) = X.label.schedule := by
    rcases X.label.valid_schedule with h | h <;>
      simp [markSched, markIsAlt, LabeledCrossing.encode, h, SineSchedule.isAlternating]
  have hBne : (frameFamily fIdx X.label.scale).det ≠ 0 := hB_det fIdx X.label.scale X.label.scale_pos
  have hE_eq : X.E = borelExpandingE (frameFamily fIdx X.label.scale) X.label.scale X.label.schedule
      X.point X.Y :=
    ((borelExpandingE_eq_of_regular hBne hreg (by rw [hdet]; exact X.bracket_one)).2.2).symm
  have hgen : ∀ (d₁ d₂ : SineSchedule) (hd : d₁ = d₂) (i : Fin d₂.period)
      (hi : i.val < d₁.period) (qp : RadianTorus) (E Y : ℝ × ℝ),
      E = borelExpandingE (frameFamily fIdx X.label.scale) X.label.scale d₂ (i, qp) Y →
      BorelGoodCurve (frameFamily fIdx X.label.scale) X.label.scale d₂ (i, qp) Y →
      E = borelExpandingE (frameFamily fIdx X.label.scale) X.label.scale d₁ (⟨i.val, hi⟩, qp) Y ∧
      BorelGoodCurve (frameFamily fIdx X.label.scale) X.label.scale d₁ (⟨i.val, hi⟩, qp) Y := by
    intro d₁ d₂ hd i hi qp E Y h1 h2; subst hd
    exact ⟨h1, h2⟩
  refine ⟨X.label.scale_pos, hscale, ?_⟩
  have hph : X.point.1.val < (markSched γ (markIsAlt (fIdx, X.encode))).period := by
    rw [hd_eq]; exact X.point.1.isLt
  have hres := hgen _ X.label.schedule hd_eq X.point.1 hph X.point.2 X.E X.Y hE_eq hbg
  exact ⟨hph, hdet, hres.1, hres.2⟩

/-- Full-measure `markGoodMark` for all `P_mark i` and `Q_mark j`, and full-measure
`BorelGoodCurve` (in `diagFrameMat`) for all integer date shifts of `G.X` and `G.Z`. -/
theorem ae_markGoodMark_and_goodCurve_of_grid {γ : ℝ} {D_09 D_24 D_all : Set ℝ}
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
    ∀ᵐ ω ∂G.π,
      (∀ i, (G.frameIdxP i ω, (G.P_mark i ω).encode) ∈ markGoodMark γ D_24 G.frameFamily) ∧
      (∀ j, (G.frameIdxQ j ω, (G.Q_mark j ω).encode) ∈ markGoodMark γ D_24 G.frameFamily) ∧
      (∃ χ_X, IsScheduleRegular (G.X ω).label.scale (G.X ω).label.schedule
        (G.X ω).point (G.X ω).E (G.X ω).Y χ_X) ∧
      (∃ χ_Z, IsScheduleRegular (G.Z ω).label.scale (G.Z ω).label.schedule
        (G.Z ω).point (G.Z ω).E (G.Z ω).Y χ_Z) ∧
      (∀ m : ℤ,
        let Xm := (G.X ω).shiftDate m
        let Zm := (G.Z ω).shiftDate m
        BorelGoodCurve (diagFrameMat Xm.label.multiplier) Xm.label.scale Xm.label.schedule Xm.point Xm.Y ∧
        BorelGoodCurve (diagFrameMat Zm.label.multiplier) Zm.label.scale Zm.label.schedule Zm.point Zm.Y) := by
  let _ := G.mΩ
  have hP_bg : ∀ i k : ℕ, ∀ᵐ ω ∂G.π,
      (G.frameFamily k (G.P_mark i ω).label.scale).det = (G.P_mark i ω).label.multiplier →
      BorelGoodCurve (G.frameFamily k (G.P_mark i ω).label.scale)
        (G.P_mark i ω).label.scale (G.P_mark i ω).label.schedule
        (G.P_mark i ω).point (G.P_mark i ω).Y := fun i k =>
    ae_borelGoodCurve_of_crossingVolumeAC hD09 hD24 h09 hR23 h24
      (G.frameFamily_analytic k) (G.frameFamily_det_ne_zero k) (G.ac_P i)
      (G.regular_and_scale.mono fun ω h =>
        ⟨fun hm => (h.2.2.1 i).1 (hsub hm), (h.2.2.1 i).2.2⟩) 0
  have hQ_bg : ∀ j k : ℕ, ∀ᵐ ω ∂G.π,
      (G.frameFamily k (G.Q_mark j ω).label.scale).det = (G.Q_mark j ω).label.multiplier →
      BorelGoodCurve (G.frameFamily k (G.Q_mark j ω).label.scale)
        (G.Q_mark j ω).label.scale (G.Q_mark j ω).label.schedule
        (G.Q_mark j ω).point (G.Q_mark j ω).Y := fun j k =>
    ae_borelGoodCurve_of_crossingVolumeAC hD09 hD24 h09 hR23 h24
      (G.frameFamily_analytic k) (G.frameFamily_det_ne_zero k) (G.ac_Q j)
      (G.regular_and_scale.mono fun ω h =>
        ⟨fun hm => (h.2.2.2.1 j).1 (hsub hm), (h.2.2.2.1 j).2.2⟩) 0
  have hreg_XZ : ∀ᵐ ω ∂G.π,
      ((G.X ω).label.scale ∉ D_09 ∪ D_24 ∧
        ∃ χ_X, IsScheduleRegular (G.X ω).label.scale (G.X ω).label.schedule
          (G.X ω).point (G.X ω).E (G.X ω).Y χ_X) ∧
      ((G.Z ω).label.scale ∉ D_09 ∪ D_24 ∧
        ∃ χ_Z, IsScheduleRegular (G.Z ω).label.scale (G.Z ω).label.schedule
          (G.Z ω).point (G.Z ω).E (G.Z ω).Y χ_Z) := by
    filter_upwards [G.regular_and_scale] with ω ⟨hLX, hLZ, hP, hQ, hrecX, hrecZ⟩
    rcases hrecX with ⟨_, _, _, χ_X, _, _, _, _, hregW_X, n_X, hX_eq⟩
    rcases hrecZ with ⟨_, _, _, χ_Z, _, _, _, _, hregW_Z, n_Z, hZ_eq⟩
    refine ⟨⟨fun hm => (hP 0).1 (hsub (by rwa [hLX])), χ_X, by
        rw [hX_eq]; exact isScheduleRegular_shiftDate hregW_X n_X⟩,
      ⟨fun hm => (hQ 0).1 (hsub (by rwa [hLZ])), χ_Z, by
        rw [hZ_eq]; exact isScheduleRegular_shiftDate hregW_Z n_Z⟩⟩
  have hX_bg : ∀ (k : ℕ) (m : ℤ), ∀ᵐ ω ∂G.π,
      let Xm := (G.X ω).shiftDate m
      (diagFrameMat (G.frameFamily k Xm.label.scale).det).det = Xm.label.multiplier →
      BorelGoodCurve (diagFrameMat (G.frameFamily k Xm.label.scale).det)
        Xm.label.scale Xm.label.schedule Xm.point Xm.Y := fun k m =>
    ae_borelGoodCurve_of_crossingVolumeAC hD09 hD24 h09 hR23 h24
      (diagFrameDet_analytic G.frameFamily_analytic k)
      (fun A hA => by rw [diagFrameMat_det]; exact G.frameFamily_det_ne_zero k A hA)
      G.ac_X (hreg_XZ.mono fun _ h => h.1) m
  have hZ_bg : ∀ (k : ℕ) (m : ℤ), ∀ᵐ ω ∂G.π,
      let Zm := (G.Z ω).shiftDate m
      (diagFrameMat (G.frameFamily k Zm.label.scale).det).det = Zm.label.multiplier →
      BorelGoodCurve (diagFrameMat (G.frameFamily k Zm.label.scale).det)
        Zm.label.scale Zm.label.schedule Zm.point Zm.Y := fun k m =>
    ae_borelGoodCurve_of_crossingVolumeAC hD09 hD24 h09 hR23 h24
      (diagFrameDet_analytic G.frameFamily_analytic k)
      (fun A hA => by rw [diagFrameMat_det]; exact G.frameFamily_det_ne_zero k A hA)
      G.ac_Z (hreg_XZ.mono fun _ h => h.2) m
  filter_upwards [G.regular_and_scale, hreg_XZ,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hP_bg i),
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hQ_bg j),
    ae_all_iff.mpr fun k => ae_all_iff.mpr (hX_bg k),
    ae_all_iff.mpr fun k => ae_all_iff.mpr (hZ_bg k)] with
      ω ⟨hLX, hLZ, hP, hQ, _, _⟩ ⟨⟨_, hregX⟩, ⟨_, hregZ⟩⟩ hPb hQb hXb hZb
  refine ⟨fun i => ?_, fun j => ?_, hregX, hregZ, fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨χ_i, hreg_i⟩ := (hP i).2.2
    exact mem_markGoodMark_of_crossing G.frameFamily_det_ne_zero
      (fun hm => (hP i).1 (hsub (Or.inr hm))) (hP i).2.1 hreg_i
      (hPb i (G.frameIdxP i ω) (hP i).2.1)
  · obtain ⟨χ_j, hreg_j⟩ := (hQ j).2.2
    exact mem_markGoodMark_of_crossing G.frameFamily_det_ne_zero
      (fun hm => (hQ j).1 (hsub (Or.inr hm))) (hQ j).2.1 hreg_j
      (hQb j (G.frameIdxQ j ω) (hQ j).2.1)
  · have hlab : ((G.X ω).shiftDate m).label = (G.P_mark 0 ω).label := by
      rw [shiftDate_label, hLX]
    have hdet : (G.frameFamily (G.frameIdxP 0 ω) ((G.X ω).shiftDate m).label.scale).det =
        ((G.X ω).shiftDate m).label.multiplier := by
      rw [hlab]; exact (hP 0).2.1
    have h1 := hXb (G.frameIdxP 0 ω) m (by rw [diagFrameMat_det]; exact hdet)
    rwa [hdet] at h1
  · have hlab : ((G.Z ω).shiftDate m).label = (G.Q_mark 0 ω).label := by
      rw [shiftDate_label, hLZ]
    have hdet : (G.frameFamily (G.frameIdxQ 0 ω) ((G.Z ω).shiftDate m).label.scale).det =
        ((G.Z ω).shiftDate m).label.multiplier := by
      rw [hlab]; exact (hQ 0).2.1
    have h1 := hZb (G.frameIdxQ 0 ω) m (by rw [diagFrameMat_det]; exact hdet)
    rwa [hdet] at h1

/-! ## 3. Transfer of `G.grid_polynomial_eq` from `(profileP/Q)` to `(C.F_val, C.F_dag)` -/

/-- If `f` agrees a.e. on `Icc (-R) R` with `C.F_val u` (`u ∈ C.GoodMark`) and has approximate
derivative `df x` a.e., then `df x = C.F_dag u x` for a.e. `x ∈ Icc (-R) R`. -/
lemma ae_eq_F_dag_of_hasApproxDerivAt {R : ℝ} {α : Type*} [MeasurableSpace α]
    (C : R25ChartSystem R α) {u : α} (hu : u ∈ C.GoodMark)
    {f df : ℝ → ℝ}
    (hf_m : Measurable f)
    (heq : ∀ᵐ x ∂(volume.restrict (Icc (-R) R)), f x = C.F_val u x)
    (hder : ∀ᵐ x ∂(volume : Measure ℝ), HasApproxDerivAt f (df x) x) :
    ∀ᵐ x ∂(volume.restrict (Icc (-R) R)), df x = C.F_dag u x := by
  let EqSet : Set ℝ := { x ∈ Icc (-R) R | f x = C.F_val u x }
  have hEq_m : MeasurableSet EqSet :=
    measurableSet_Icc.inter (measurableSet_eq_fun hf_m
      (C.measurable_F_val.comp (measurable_const.prodMk measurable_id)))
  let E_M : ℕ → Set ℝ := fun M =>
    EqSet ∩ { x : ℝ | (u, x) ∈ C.GoodEval ∧ C.m_cut u x ≤ M }
  have hEM_m : ∀ M, MeasurableSet (E_M M) := fun M =>
    hEq_m.inter (((measurable_const.prodMk measurable_id) C.meas_goodEval).inter
      (measurableSet_le (C.meas_m_cut.comp (measurable_const.prodMk measurable_id)) measurable_const))
  have hEM_ae : ∀ M : ℕ, ∀ᵐ x ∂(volume : Measure ℝ), x ∈ E_M M →
      Tendsto (fun r : ℝ => (volume (Icc (x - r) (x + r) \ E_M M)).toReal / (2 * r))
        (𝓝[>] 0) (𝓝 0) := fun M =>
    (ae_restrict_iff' (hEM_m M)).mp (ae_rel_compl_tendsto_zero (hEM_m M))
  have hge_ae : ∀ᵐ x ∂(volume.restrict (Icc (-R) R)), (u, x) ∈ C.GoodEval :=
    (ae_restrict_iff' measurableSet_Icc).mpr (C.ae_goodEval u hu)
  filter_upwards [heq, hge_ae, ae_restrict_of_ae hder,
    ae_restrict_of_ae (ae_all_iff.mpr hEM_ae), ae_restrict_mem measurableSet_Icc]
    with x hfx hge hder_x hdens hx_Icc
  set M := C.m_cut u x
  have hx_EM : x ∈ E_M M := ⟨⟨hx_Icc, hfx⟩, hge, le_rfl⟩
  have hdens_x := hdens M hx_EM
  have hpick : ∀ n : ℕ, ∃ y ∈ E_M M, y ≠ x ∧ |y - x| ≤ 1 / ((n : ℝ) + 1) ∧
      |(f y - f x) / (y - x) - df x| ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let Bad_n : Set ℝ := { t : ℝ | ε * |t - x| < |f t - f x - df x * (t - x)| }
    have hbad_t : Tendsto (fun r : ℝ =>
        (volume (Icc (x - r) (x + r) ∩ Bad_n)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0) := hder_x ε hε
    have hsum_t : Tendsto (fun r : ℝ =>
        (volume (Icc (x - r) (x + r) \ E_M M)).toReal / (2 * r) +
        (volume (Icc (x - r) (x + r) ∩ Bad_n)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hdens_x.add hbad_t
    have hev := (hsum_t.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (Ioo_mem_nhdsGT hε)
    obtain ⟨r, hr_lt, hr_pos, hr_le⟩ := hev.exists
    set I := Icc (x - r) (x + r)
    let Good_n : Set ℝ := (E_M M \ Bad_n) \ {x}
    have hvolI : (volume I).toReal = 2 * r := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hsub : I \ Good_n ⊆ (I \ E_M M) ∪ (I ∩ Bad_n) ∪ {x} := by
      intro y hy
      by_cases hyx : y = x
      · exact Or.inr hyx
      · by_cases hyE : y ∈ E_M M
        · by_cases hyB : y ∈ Bad_n
          · exact Or.inl (Or.inr ⟨hy.1, hyB⟩)
          · exact False.elim (hy.2 ⟨⟨hyE, hyB⟩, hyx⟩)
        · exact Or.inl (Or.inl ⟨hy.1, hyE⟩)
    have hfin1 : volume (I \ E_M M) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [I]) (measure_mono sdiff_subset)
    have hfin2 : volume (I ∩ Bad_n) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [I]) (measure_mono inter_subset_left)
    have hcompl_lt : (volume (I \ Good_n)).toReal < 2 * r := by
      have h1 : volume (I \ Good_n) ≤
          volume (I \ E_M M) + volume (I ∩ Bad_n) + volume ({x} : Set ℝ) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      rw [Real.volume_singleton, add_zero] at h1
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) h1
      rw [ENNReal.toReal_add hfin1 hfin2] at htr
      have h2r : 0 < 2 * r := by linarith
      have hlt_mul : (volume (I \ E_M M)).toReal + (volume (I ∩ Bad_n)).toReal < r := by
        have h2 : ((volume (I \ E_M M)).toReal + (volume (I ∩ Bad_n)).toReal) / (2 * r) < 1 / 2 := by
          rwa [add_div]
        have h3 := (div_lt_iff₀ h2r).mp h2
        linarith
      linarith
    have hne : (I ∩ Good_n).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have heqI : I \ Good_n = I := by
        ext y; simp only [Set.mem_sdiff, and_iff_left_iff_imp]
        intro hyI hyG; exact Set.notMem_empty y (hemp ▸ ⟨hyI, hyG⟩)
      rw [heqI, hvolI] at hcompl_lt; linarith
    obtain ⟨y, hyI, ⟨hyEM, hyNotBad⟩, hyne⟩ := hne
    refine ⟨y, hyEM, hyne, ?_, ?_⟩
    · have habs : |y - x| ≤ r := abs_le.mpr ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
      exact habs.trans hr_le.le
    · have hle : |f y - f x - df x * (y - x)| ≤ ε * |y - x| := le_of_not_gt hyNotBad
      have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hyne
      have hrew : (f y - f x) / (y - x) - df x = (f y - f x - df x * (y - x)) / (y - x) := by
        rw [eq_div_iff hsub_ne, sub_mul, div_mul_cancel₀ _ hsub_ne]
      rw [hrew, abs_div, div_le_iff₀ (abs_pos.mpr hsub_ne)]
      exact hle
  choose x_seq hx_EM hx_ne hx_dist hx_sec using hpick
  have htend_x : Tendsto x_seq atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.dist_eq]
    exact (hx_dist n).trans_lt ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)
  have htend_df : Tendsto (fun n => (C.F_val u (x_seq n) - C.F_val u x) / (x_seq n - x))
      atTop (𝓝 (df x)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.dist_eq, ← (hx_EM n).1.2, ← hfx]
    exact (hx_sec n).trans_lt ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)
  have htend_Fdag := tendsto_F_val_arg_secant C hu hge hx_Icc le_rfl
    (fun n => ⟨(hx_EM n).1.1, (hx_EM n).2.1, (hx_EM n).2.2, hx_ne n⟩) htend_x
  exact tendsto_nhds_unique htend_df htend_Fdag

/-- Transfers `G.grid_polynomial_eq` from `(G.profileP, G.profileDerivP, G.profileQ, G.profileDerivQ)`
to `(C.F_val, C.F_dag)` for `C := mkMarkedChartSystem`. -/
theorem ae_grid_polynomial_eq_F_val_F_dag {γ : ℝ} {D_09 D_24 D_all : Set ℝ}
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
    let hV_star := fun d hd A hA hA24 =>
      let ⟨V_star, _, hV, _⟩ := h24 d hd A hA hA24; ⟨V_star, hV⟩
    let C := mkMarkedChartSystem G.frameFamily_analytic G.frameFamily_det_ne_zero
      G.R_pos hD24 hR23 hV_star
    let D := mkMarkedExchangeableData G
    ∀ᵐ ω ∂D.π,
      ∃ (p_poly q_poly L_poly : Fin (G.m + 2) → Polynomial ℝ),
        (∀ i, (p_poly i).natDegree ≤ G.m ∧ (q_poly i).natDegree ≤ G.m ∧ (L_poly i).natDegree ≤ G.m) ∧
        ∀ i j : Fin (G.m + 2),
          C.F_val (D.markL i.val ω) (D.t_pos j.val ω) + (p_poly i).eval (D.t_pos j.val ω) =
            C.F_val (D.markR j.val ω) (D.s_pos i.val ω) + (q_poly j).eval (D.s_pos i.val ω) ∧
          C.F_dag (D.markL i.val ω) (D.t_pos j.val ω) +
              (Polynomial.derivative (p_poly i)).eval (D.t_pos j.val ω) =
            C.F_dag (D.markR j.val ω) (D.s_pos i.val ω) +
              (Polynomial.derivative (q_poly j)).eval (D.s_pos i.val ω) +
              (L_poly j).eval (D.s_pos i.val ω) := by
  let _ := G.mΩ
  intro hV_star C D
  let Bad : Set (MarkCode × ℝ) :=
    { p | p.1 ∈ C.GoodMark ∧ p.2 ∈ Icc (-G.R_bound) G.R_bound ∧
      (G.markProfile p.1 p.2 ≠ C.F_val p.1 p.2 ∨ G.markProfileDeriv p.1 p.2 ≠ C.F_dag p.1 p.2) }
  have hBad_m : MeasurableSet Bad :=
    (measurable_fst C.meas_goodMark).inter
      ((measurable_snd measurableSet_Icc).inter
        ((measurableSet_eq_fun G.meas_markProfile C.measurable_F_val).compl.union
          (measurableSet_eq_fun G.meas_markProfileDeriv (measurable_F_dag C)).compl))
  have hfiber_null : ∀ {fIdx : ℕ} {X : LabeledCrossing γ}
      (hu : (fIdx, X.encode) ∈ markGoodMark γ D_24 G.frameFamily)
      (z_lift : ℝ × ℝ)
      (C_i : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z_lift
        X.E X.Y X.label.multiplier)
      (hz_lift : radianLiftProj z_lift = X.point.2)
      (hcan : ∀ᵐ t ∂(volume : Measure ℝ),
        HasApproxDerivAt (G.markProfile (fIdx, X.encode)) (G.markProfileDeriv (fIdx, X.encode) t) t ∧
        ∃ (E_t : ℝ × ℝ) (χ_t : ℝ),
          (G.frameFamily fIdx X.label.scale).det * det2 E_t (deriv (C_i.Γ 0) t) = 1 ∧
          IsScheduleRegular X.label.scale X.label.schedule
            (X.point.1, radianLiftProj (C_i.Γ 0 t)) E_t (deriv (C_i.Γ 0) t) χ_t ∧
          G.markProfile (fIdx, X.encode) t =
            (G.frameFamily fIdx X.label.scale).det *
              det2 (curveCompSeq (G.frameFamily fIdx X.label.scale) C_i 0 t) E_t +
              curveShearSeries (G.frameFamily fIdx X.label.scale) C_i t),
      volume { t : ℝ | ((fIdx, X.encode), t) ∈ Bad } = 0 := by
    intro fIdx X hu z_lift C_i hz_lift hcan
    set u : MarkCode := (fIdx, X.encode)
    set B := G.frameFamily fIdx X.label.scale
    set z₀ := canonicalRadianLift X.point.2
    have hBdet_eq : B.det = X.label.multiplier := hu.2.2.choose_spec.1
    have hBdet_ne : B.det ≠ 0 := G.frameFamily_det_ne_zero fIdx X.label.scale X.label.scale_pos
    have hd_eq : markSched γ (markIsAlt u) = X.label.schedule := by
      rcases X.label.valid_schedule with h | h <;>
        simp [u, markSched, markIsAlt, LabeledCrossing.encode, h, SineSchedule.isAlternating]
    have hz_proj : radianLiftProj z_lift = radianLiftProj z₀ := by
      rw [hz_lift, radianLiftProj_canonicalRadianLift]
    let C_sh := canonicalStableCurve_shift_two_pi C_i hz_proj
    have hsh := canonicalStableCurve_shift_two_pi_props C_i hz_proj
    let C_can : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z₀
        X.E X.Y B.det :=
      { Γ := C_sh.Γ, analytic := C_sh.analytic, base := C_sh.base, vel0 := C_sh.vel0,
        transport := C_sh.transport, decay := C_sh.decay,
        normalization := fun s => by rw [hBdet_eq]; exact C_sh.normalization s }
    have hgood := hu.2.2.choose_spec.2.2
    have hE_eq := hu.2.2.choose_spec.2.1
    let χ₀ : ℝ := hgood.1.2.choose
    have hreg₀ : IsScheduleRegular X.label.scale X.label.schedule
        (X.point.1, radianLiftProj z₀) X.E X.Y χ₀ := by
      have h1 := (congrArg (fun e => IsScheduleRegular (markA u) (markSched γ (markIsAlt u))
        (⟨markPhase u, hu.2.2.choose⟩, markQP u) e (markY u) χ₀) hE_eq).mpr hgood.1.2.choose_spec
      have hgen : ∀ (d₁ d₂ : SineSchedule) (hd : d₁ = d₂) (i : Fin d₂.period) (hi : i.val < d₁.period),
          IsScheduleRegular X.label.scale d₁ (⟨i.val, hi⟩, X.point.2) X.E X.Y χ₀ →
          IsScheduleRegular X.label.scale d₂ (i, radianLiftProj z₀) X.E X.Y χ₀ := by
        intro d₁ d₂ hd i hi; subst hd
        rw [show (⟨i.val, hi⟩ : Fin d₁.period) = i from Fin.ext rfl, radianLiftProj_canonicalRadianLift]
        exact id
      exact hgen _ X.label.schedule hd_eq X.point.1 hu.2.2.choose h1
    have hbr₀ : B.det * det2 X.E X.Y = 1 := by rw [hBdet_eq]; exact X.bracket_one
    have hval_ae : ∀ᵐ t ∂(volume.restrict (Icc (-G.R_bound) G.R_bound)),
        G.markProfile u t = C.F_val u t := by
      filter_upwards [ae_restrict_of_ae hcan, ae_restrict_mem measurableSet_Icc] with
        t ⟨_, E_t, χ_t, hbr_t, hreg_t, hprof_t⟩ ht_Icc
      have hF_eq := mkMarkedChartSystem_F_val_eq G.frameFamily_analytic G.frameFamily_det_ne_zero
        G.R_pos hD24 hR23 hV_star hu ht_Icc
      have hprof_gen : ∀ (d₁ d₂ : SineSchedule) (hd : d₁ = d₂) (i : Fin d₂.period) (hi : i.val < d₁.period),
          borelProfile B X.label.scale d₁ ⟨i.val, hi⟩ z₀ X.Y t =
            borelProfile B X.label.scale d₂ i z₀ X.Y t := by
        intro d₁ d₂ hd i hi; subst hd; congr 1
      have hF_bp : C.F_val u t = borelProfile B X.label.scale X.label.schedule X.point.1 z₀ X.Y t :=
        hF_eq.trans (hprof_gen _ X.label.schedule hd_eq X.point.1 hu.2.2.choose)
      rw [hF_bp, hprof_t]
      have hΓ_t := (borelGamma_eq_of_regular hR23 X.label.scale_pos hBdet_ne hbr₀ hreg₀).2 C_can 0 t
      have hY_t := (borelShearSeries_eq_of_regular hR23 X.label.scale_pos hBdet_ne hbr₀ hreg₀ C_can).1 0 t
      have hG_t := (borelShearSeries_eq_of_regular hR23 X.label.scale_pos hBdet_ne hbr₀ hreg₀ C_can).2.2 t
      have hshear0 : curveShearSeries B C_can t = curveShearSeries B C_i t := hsh.2.2.2 B t
      have hc_t : borelCurveCoeffC B X.label.scale X.label.schedule X.point.1 z₀ X.Y t =
          B.det * det2 (curveCompSeq B C_i 0 t) E_t := by
        unfold borelCurveCoeffC
        rw [hΓ_t, hsh.1 t, hY_t, hsh.2.1 0 t]
        exact (borelExpandingE_eq_of_regular hBdet_ne hreg_t hbr_t).2.1
      unfold borelProfile
      rw [hc_t, hG_t, hshear0]
    have hdag_ae : ∀ᵐ t ∂(volume.restrict (Icc (-G.R_bound) G.R_bound)),
        G.markProfileDeriv u t = C.F_dag u t :=
      ae_eq_F_dag_of_hasApproxDerivAt C hu
        (G.meas_markProfile.comp (measurable_const.prodMk measurable_id))
        hval_ae (hcan.mono fun _ h => h.1)
    have hboth : ∀ᵐ t ∂(volume : Measure ℝ), (u, t) ∉ Bad := by
      have hrest : ∀ᵐ t ∂(volume.restrict (Icc (-G.R_bound) G.R_bound)), (u, t) ∉ Bad := by
        filter_upwards [hval_ae, hdag_ae] with t hv hd hbad
        rcases hbad.2.2 with h1 | h2
        · exact h1 hv
        · exact h2 hd
      rw [ae_restrict_iff' measurableSet_Icc] at hrest
      exact hrest.mono fun t ht hbad => ht hbad.2.1 hbad
    have hzero := ae_iff.mp hboth
    simpa only [not_not] using hzero
  have hae_gm := ae_markGoodMark_and_goodCurve_of_grid hD09 hD24 hsub h09 hR23 h24 G
  have hnull_L : ∀ᵐ ω ∂D.π, volume { t : ℝ | (D.markL 0 ω, t) ∈ Bad } = 0 := by
    filter_upwards [hae_gm, G.profile_is_canonical] with ω hgm hcan
    obtain ⟨z_lift, C_0, hz_lift, hcan0⟩ := hcan.1 0
    have hcan0' : ∀ᵐ t ∂(volume : Measure ℝ),
        HasApproxDerivAt (G.markProfile (D.markL 0 ω)) (G.markProfileDeriv (D.markL 0 ω) t) t ∧
        ∃ (E_t : ℝ × ℝ) (χ_t : ℝ),
          (G.frameFamily (G.frameIdxP 0 ω) (G.P_mark 0 ω).label.scale).det *
            det2 E_t (deriv (C_0.Γ 0) t) = 1 ∧
          IsScheduleRegular (G.P_mark 0 ω).label.scale (G.P_mark 0 ω).label.schedule
            ((G.P_mark 0 ω).point.1, radianLiftProj (C_0.Γ 0 t)) E_t (deriv (C_0.Γ 0) t) χ_t ∧
          G.markProfile (D.markL 0 ω) t =
            (G.frameFamily (G.frameIdxP 0 ω) (G.P_mark 0 ω).label.scale).det *
              det2 (curveCompSeq (G.frameFamily (G.frameIdxP 0 ω) (G.P_mark 0 ω).label.scale) C_0 0 t) E_t +
              curveShearSeries (G.frameFamily (G.frameIdxP 0 ω) (G.P_mark 0 ω).label.scale) C_0 t := by
      have hfp : G.profileP 0 ω = G.markProfile (D.markL 0 ω) :=
        funext fun t => ((G.profile_from_mark ω).1 0 t).1
      have hfd : G.profileDerivP 0 ω = G.markProfileDeriv (D.markL 0 ω) :=
        funext fun t => ((G.profile_from_mark ω).1 0 t).2
      simpa [hfp, hfd] using hcan0
    exact hfiber_null (hgm.1 0) z_lift C_0 hz_lift hcan0'
  have hnull_R : ∀ᵐ ω ∂D.π, volume { s : ℝ | (D.markR 0 ω, s) ∈ Bad } = 0 := by
    filter_upwards [hae_gm, G.profile_is_canonical] with ω hgm hcan
    obtain ⟨z_lift, C_0, hz_lift, hcan0⟩ := hcan.2 0
    have hcan0' : ∀ᵐ s ∂(volume : Measure ℝ),
        HasApproxDerivAt (G.markProfile (D.markR 0 ω)) (G.markProfileDeriv (D.markR 0 ω) s) s ∧
        ∃ (E_s : ℝ × ℝ) (χ_s : ℝ),
          (G.frameFamily (G.frameIdxQ 0 ω) (G.Q_mark 0 ω).label.scale).det *
            det2 E_s (deriv (C_0.Γ 0) s) = 1 ∧
          IsScheduleRegular (G.Q_mark 0 ω).label.scale (G.Q_mark 0 ω).label.schedule
            ((G.Q_mark 0 ω).point.1, radianLiftProj (C_0.Γ 0 s)) E_s (deriv (C_0.Γ 0) s) χ_s ∧
          G.markProfile (D.markR 0 ω) s =
            (G.frameFamily (G.frameIdxQ 0 ω) (G.Q_mark 0 ω).label.scale).det *
              det2 (curveCompSeq (G.frameFamily (G.frameIdxQ 0 ω) (G.Q_mark 0 ω).label.scale) C_0 0 s) E_s +
              curveShearSeries (G.frameFamily (G.frameIdxQ 0 ω) (G.Q_mark 0 ω).label.scale) C_0 s := by
      have hfq : G.profileQ 0 ω = G.markProfile (D.markR 0 ω) :=
        funext fun s => ((G.profile_from_mark ω).2 0 s).1
      have hfd : G.profileDerivQ 0 ω = G.markProfileDeriv (D.markR 0 ω) :=
        funext fun s => ((G.profile_from_mark ω).2 0 s).2
      simpa [hfq, hfd] using hcan0
    exact hfiber_null (hgm.2.1 0) z_lift C_0 hz_lift hcan0'
  have havoid_L : ∀ᵐ ω ∂D.π, ∀ i j : Fin (G.m + 2), (D.markL i.val ω, D.t_pos j.val ω) ∉ Bad :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => D.ae_avoid_cross_null_L hBad_m hnull_L i.val j.val
  have havoid_R : ∀ᵐ ω ∂D.π, ∀ i j : Fin (G.m + 2), (D.markR j.val ω, D.s_pos i.val ω) ∉ Bad :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => D.ae_avoid_cross_null_R hBad_m hnull_R i.val j.val
  filter_upwards [G.grid_polynomial_eq, G.intervals_sub, hae_gm, havoid_L, havoid_R] with
    ω ⟨p_poly, q_poly, L_poly, hdeg, heq⟩ hiv hgm hL_ok hR_ok
  refine ⟨p_poly, q_poly, L_poly, hdeg, fun i j => ?_⟩
  have ht_Icc : D.t_pos j.val ω ∈ Icc (-G.R_bound) G.R_bound :=
    ⟨hiv.2.2.2.1.trans (hiv.2.2.2.2.2.2.2 j.val).1.le,
     (hiv.2.2.2.2.2.2.2 j.val).2.le.trans hiv.2.2.2.2.2.1⟩
  have hs_Icc : D.s_pos i.val ω ∈ Icc (-G.R_bound) G.R_bound :=
    ⟨hiv.1.trans (hiv.2.2.2.2.2.2.1 i.val).1.le,
     (hiv.2.2.2.2.2.2.1 i.val).2.le.trans hiv.2.2.1⟩
  have hP_eq : G.profileP i.val ω (D.t_pos j.val ω) = C.F_val (D.markL i.val ω) (D.t_pos j.val ω) ∧
      G.profileDerivP i.val ω (D.t_pos j.val ω) = C.F_dag (D.markL i.val ω) (D.t_pos j.val ω) := by
    rw [((G.profile_from_mark ω).1 i.val _).1, ((G.profile_from_mark ω).1 i.val _).2]
    by_contra hne
    rw [not_and_or] at hne
    exact hL_ok i j ⟨hgm.1 i.val, ht_Icc, hne⟩
  have hQ_eq : G.profileQ j.val ω (D.s_pos i.val ω) = C.F_val (D.markR j.val ω) (D.s_pos i.val ω) ∧
      G.profileDerivQ j.val ω (D.s_pos i.val ω) = C.F_dag (D.markR j.val ω) (D.s_pos i.val ω) := by
    rw [((G.profile_from_mark ω).2 j.val _).1, ((G.profile_from_mark ω).2 j.val _).2]
    by_contra hne
    rw [not_and_or] at hne
    exact hR_ok i j ⟨hgm.2.1 j.val, hs_Icc, hne⟩
  have hij := heq i j
  change G.profileP i.val ω (D.t_pos j.val ω) + (p_poly i).eval (D.t_pos j.val ω) =
      G.profileQ j.val ω (D.s_pos i.val ω) + (q_poly j).eval (D.s_pos i.val ω) ∧
    G.profileDerivP i.val ω (D.t_pos j.val ω) +
        (Polynomial.derivative (p_poly i)).eval (D.t_pos j.val ω) =
      G.profileDerivQ j.val ω (D.s_pos i.val ω) +
        (Polynomial.derivative (q_poly j)).eval (D.s_pos i.val ω) +
        (L_poly j).eval (D.s_pos i.val ω) at hij
  rw [hP_eq.1, hP_eq.2, hQ_eq.1, hQ_eq.2] at hij
  exact hij

end SmallParameterStandardMap.R27.Step8
