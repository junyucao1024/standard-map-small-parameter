module

public import SmallParameterStandardMap.Convergence.R27.Step8a2a2_GridExchangeable
public import SmallParameterStandardMap.Convergence.R27.Step7a3_GridDiffParts

@[expose] public section

/-!
# R27 Step 8a2b1 (`R27` Regular Section, Borel `GoodCurveCodeSet` & Marked Profile Covariance)

Auxiliary lemmas preparing `Step8a2b_MarkedGridBridge`:
1. `toLastGeOneSection_mem_regularSecCodeSet`, `exists_regular_of_encode_mem_regularCodeSet`.
2. `GoodCurveCodeSet`, `measurableSet_goodCurveCodeSet`, `goodCurveCode_of_mem_goodCurveCodeSet`,
   `encode_mem_goodCurveCodeSet`: Borel subset of `CrossingCode` certifying `GoodCurveCode γ`.
3. `marked_profile_cov_mod_deg4`: combines `Step6.profile_affine_covariant` (in `diagFrameMat`)
   with `Step8a1a.canonicalProfile_frame_indep_mod_deg4` (switching from `frameFamily fIdx A`
   to `diagFrameMat a` mod degree `≤ 4`) on `markGoodEval`.
-/

namespace SmallParameterStandardMap.R27.Step8

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4 SmallParameterStandardMap.R27.Step6 SmallParameterStandardMap.R27.Step7
  SmallParameterStandardMap.Rigidity.R23

/-! ## 1. Regular section helpers & Borel `GoodCurveCodeSet` -/

lemma toLastGeOneSection_mem_regularSecCodeSet {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    (toLastGeOneSection X).encode ∈ RegularSecCodeSet γ := by
  refine ⟨encode_mem_regularCodeSet (isScheduleRegular_shiftDate hreg _), ?_⟩
  obtain ⟨i, hi⟩ := exists_isLastGeOneAt_of_regular hreg
  have hdate : lastGeOneDateCode γ X.encode = i := by
    have hex : ∃ j, isLastGeOneAt γ X.encode j := ⟨i, hi⟩
    simp only [lastGeOneDateCode, hex, ↓reduceDIte]
    exact isLastGeOneAt_unique (Classical.choose_spec hex) hi
  refine ⟨?_, fun j hj => ?_⟩
  · change 1 ≤ norm2 (codeShiftDate γ 0 (X.shiftDate (lastGeOneDateCode γ X.encode)).encode).2.2.2.2.2.2
    rw [hdate, codeShiftDate_encode, shiftDate_add, add_zero, ← codeShiftDate_encode]
    exact hi.1
  · change norm2 (codeShiftDate γ j (X.shiftDate (lastGeOneDateCode γ X.encode)).encode).2.2.2.2.2.2 < 1
    rw [hdate, codeShiftDate_encode, shiftDate_add, ← codeShiftDate_encode]
    exact hi.2 (i + j) (by omega)

lemma exists_regular_of_encode_mem_regularCodeSet {γ : ℝ} {X : LabeledCrossing γ}
    (hmem : X.encode ∈ RegularCodeSet γ) :
    ∃ χ : ℝ, IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ := by
  rcases hmem with ⟨_, _, _, _, hly, hEf, hYf, hEb, hYb⟩
  have hdet_ne : det2 X.E X.Y ≠ 0 := fun h0 => by
    have h1 := X.bracket_one; rw [h0, mul_zero] at h1; norm_num at h1
  refine ⟨lyapExpCode γ X.encode, hly, hdet_ne, ?_, ?_, ?_, ?_⟩
  · exact hEf.congr fun n => by rw [(codeShiftDate_encode_E_Y_nat X n).1]
  · exact hYf.congr fun n => by rw [(codeShiftDate_encode_E_Y_nat X n).2]
  · exact hEb.congr fun n => by rw [(codeShiftDate_encode_E_Y_neg X n).1]
  · exact hYb.congr fun n => by rw [(codeShiftDate_encode_E_Y_neg X n).2]

/-- Borel subset of `CrossingCode` certifying `GoodCurveCode γ`. -/
def GoodCurveCodeSet (γ : ℝ) : Set CrossingCode :=
  RegularCodeSet γ ∩
    ((({ c : CrossingCode | c.1 = false } ∩ { c : CrossingCode | c.2.2.2.1 = 0 } ∩
      { c : CrossingCode | BorelGoodCurve (diagFrameMat c.2.2.1) c.2.1 .constant
        (⟨0, by simp [SineSchedule.period]⟩, c.2.2.2.2.1) c.2.2.2.2.2.2 }) ∪
    ({ c : CrossingCode | c.1 = true } ∩ { c : CrossingCode | c.2.2.2.1 = 0 } ∩
      { c : CrossingCode | BorelGoodCurve (diagFrameMat c.2.2.1) c.2.1 (.alternating γ)
        (⟨0, by simp [SineSchedule.period]⟩, c.2.2.2.2.1) c.2.2.2.2.2.2 })) ∪
    ({ c : CrossingCode | c.1 = true } ∩ { c : CrossingCode | c.2.2.2.1 = 1 } ∩
      { c : CrossingCode | BorelGoodCurve (diagFrameMat c.2.2.1) c.2.1 (.alternating γ)
        (⟨1, by simp [SineSchedule.period]⟩, c.2.2.2.2.1) c.2.2.2.2.2.2 }))

lemma measurableSet_goodCurveCodeSet (γ : ℝ) : MeasurableSet (GoodCurveCodeSet γ) := by
  have hA_m : Measurable (fun c : CrossingCode => c.2.1) := measurable_fst.comp measurable_snd
  have ha_m : Measurable (fun c : CrossingCode => c.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hi_m : Measurable (fun c : CrossingCode => c.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hqp_m : Measurable (fun c : CrossingCode => c.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hY_m : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hB_m : ∀ r c' : Fin 2, Measurable (fun x : CrossingCode => diagFrameMat x.2.2.1 r c') := by
    intro r c'; fin_cases r <;> fin_cases c' <;> simp [diagFrameMat]
    exact ha_m
  have hb0 : MeasurableSet { c : CrossingCode | c.1 = false } := measurable_fst (MeasurableSet.singleton false)
  have hb1 : MeasurableSet { c : CrossingCode | c.1 = true } := measurable_fst (MeasurableSet.singleton true)
  have hi0 : MeasurableSet { c : CrossingCode | c.2.2.2.1 = 0 } := hi_m (MeasurableSet.singleton 0)
  have hi1 : MeasurableSet { c : CrossingCode | c.2.2.2.1 = 1 } := hi_m (MeasurableSet.singleton 1)
  exact (measurableSet_regularCodeSet γ).inter
    ((((hb0.inter hi0).inter (measurableSet_borelGoodCurve_sheet ⟨0, by simp [SineSchedule.period]⟩ hB_m hA_m hqp_m hY_m)).union
      ((hb1.inter hi0).inter (measurableSet_borelGoodCurve_sheet ⟨0, by simp [SineSchedule.period]⟩ hB_m hA_m hqp_m hY_m))).union
      ((hb1.inter hi1).inter (measurableSet_borelGoodCurve_sheet ⟨1, by simp [SineSchedule.period]⟩ hB_m hA_m hqp_m hY_m)))

lemma goodCurveCode_of_mem_goodCurveCodeSet {γ : ℝ} {c : CrossingCode}
    (hc : c ∈ GoodCurveCodeSet γ) : GoodCurveCode γ c := by
  rcases hc with ⟨hreg_c, hbr_c⟩
  have hreg_sec : c ∈ RegularCodeSet γ := hreg_c
  rcases hreg_c with ⟨hA, ha, hi, hbr, _, _, _, _, _⟩
  let d : SineSchedule := if c.1 then .alternating γ else .constant
  have hvalid : d = .constant ∨ d = .alternating γ := by dsimp [d]; cases c.1 <;> simp
  let X : LabeledCrossing γ :=
    { label := { schedule := d, valid_schedule := hvalid, scale := c.2.1, scale_pos := hA,
                 multiplier := c.2.2.1, multiplier_ne_zero := ha }
      point := (⟨c.2.2.2.1, hi⟩, c.2.2.2.2.1)
      E := c.2.2.2.2.2.1
      Y := c.2.2.2.2.2.2
      bracket_one := hbr }
  have henc : X.encode = c := by rcases c with ⟨b, A, a, i, z, E, Y⟩; cases b <;> rfl
  obtain ⟨χ, hχ⟩ := exists_regular_of_encode_mem_regularCodeSet (by rw [henc]; exact hreg_sec)
  refine ⟨X, χ, henc, hχ, ?_⟩
  rcases c with ⟨b, A, a, i, z, E, Y⟩
  rcases hbr_c with (⟨⟨hb, hi0⟩, hbg⟩ | ⟨⟨hb, hi0⟩, hbg⟩) | ⟨⟨hb, hi1⟩, hbg⟩
  · subst hb; subst hi0; exact hbg
  · subst hb; subst hi0; exact hbg
  · subst hb; subst hi1; exact hbg

lemma encode_mem_goodCurveCodeSet {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hregX : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (hbgX : BorelGoodCurve (diagFrameMat X.label.multiplier) X.label.scale X.label.schedule X.point X.Y) :
    X.encode ∈ GoodCurveCodeSet γ := by
  refine ⟨encode_mem_regularCodeSet hregX, ?_⟩
  cases X with | mk lab pt E Y br =>
  cases lab with | mk sched hval scale hsp mul hmn =>
  rcases pt with ⟨idx, qp⟩
  dsimp only [LabeledCrossing.encode] at hbgX ⊢
  rcases hval with rfl | rfl
  · left; left
    have h0 : idx.val = 0 := by have := idx.isLt; simp [SineSchedule.period] at this; omega
    have hidx : idx = ⟨0, by simp [SineSchedule.period]⟩ := Fin.ext h0
    subst hidx
    exact ⟨⟨rfl, rfl⟩, hbgX⟩
  · have hlt : idx.val < 2 := by simpa [SineSchedule.period] using idx.isLt
    have hcase : idx.val = 0 ∨ idx.val = 1 := by omega
    rcases hcase with h0 | h1
    · left; right
      have hidx : idx = ⟨0, by simp [SineSchedule.period]⟩ := Fin.ext h0
      subst hidx
      exact ⟨⟨rfl, rfl⟩, hbgX⟩
    · right
      have hidx : idx = ⟨1, by simp [SineSchedule.period]⟩ := Fin.ext h1
      subst hidx
      exact ⟨⟨rfl, rfl⟩, hbgX⟩

/-! ## 2. Marked affine + frame-change profile covariance mod degree `≤ 4` -/

/-- Combines `Step6.profile_affine_covariant` (in `diagFrameMat`) with
`Step8a1a.canonicalProfile_frame_indep_mod_deg4` (`frameFamily → diagFrameMat`) on `GoodEval`. -/
lemma marked_profile_cov_mod_deg4 {γ R : ℝ} {D_24 : Set ℝ}
    {frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
    (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)
    (hR : 0 < R) (hD24 : D_24.Countable) (hR23 : RegularProfilesProp)
    (hV_star : ∀ (d : SineSchedule), (d = .constant ∨ d = .alternating γ) →
      ∀ (A : ℝ), 0 < A → A ∉ D_24 →
        ∃ (V_star : (Fin d.period × RadianTorus) → ℝ × ℝ),
          ∀ (w : Fin d.period × RadianTorus) (E_w Y_w : ℝ × ℝ) (χ_w : ℝ),
            IsScheduleRegular A d w E_w Y_w χ_w →
            V_star (scheduleMap A d w) =
              matApp (scheduleDerivMat A d w) (V_star w) + (A * d.entry w.1.val * sineRad w.2.1, 0) ∧
            ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
              norm2 (V_star ((scheduleMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
              norm2 (V_star ((scheduleInvMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)))
    {u : MarkCode} {x₀ δ : ℝ}
    (hu : u ∈ markGoodMark γ D_24 frameFamily)
    (he₀ : (u, x₀) ∈ markGoodEval γ D_24 frameFamily) (hδ : 0 < δ) :
    let C_sys := mkMarkedChartSystem hB_ana hB_det hR hD24 hR23 hV_star
    ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧
      ∀ x : ℝ, x ∈ Icc (-R) R → (u, x) ∈ markGoodEval γ D_24 frameFamily →
        borelProfileCode γ
          (toLastGeOneSection ((evalMark γ D_24 frameFamily u x₀).heightShift (Real.log δ))).encode
          ((x - x₀) / δ) =
        (δ ^ 2)⁻¹ * C_sys.F_val u x + P.eval ((x - x₀) / δ) := by
  intro C_sys
  have hph := hu.2.2.choose
  set d := markSched γ (markIsAlt u)
  set i₀ : Fin d.period := ⟨markPhase u, hph⟩
  set z₀ := canonicalRadianLift (markQP u)
  set B_u := frameFamily (markFIdx u) (markA u)
  set B_d := diagFrameMat (markMul u)
  have hA := hu.1
  have hBu_eq : B_u.det = markMul u := hu.2.2.choose_spec.1
  have hBu_ne : B_u.det ≠ 0 := hB_det (markFIdx u) (markA u) hA
  have hmul_ne : markMul u ≠ 0 := by rw [← hBu_eq]; exact hBu_ne
  have hBd_det : B_d.det = markMul u := diagFrameMat_det (markMul u)
  have hBd_eq_Bu : B_d.det = B_u.det := hBd_det.trans hBu_eq.symm
  have hE_eq := hu.2.2.choose_spec.2.1
  have hgood := hu.2.2.choose_spec.2.2
  let χ₀ : ℝ := hgood.1.2.choose
  have hreg₀ : IsScheduleRegular (markA u) d (i₀, markQP u) (markE u) (markY u) χ₀ :=
    (congrArg (fun e => IsScheduleRegular (markA u) d (i₀, markQP u) e (markY u) χ₀)
      hE_eq).mpr hgood.1.2.choose_spec
  have hbr₀_Bu : B_u.det * det2 (markE u) (markY u) = 1 :=
    (congrArg (fun e => B_u.det * det2 e (markY u) = 1) hE_eq).mpr hgood.1.1
  have hbr₀_mul : markMul u * det2 (markE u) (markY u) = 1 := by rwa [← hBu_eq]
  let X_u : LabeledCrossing γ :=
    { label :=
        { schedule := d, valid_schedule := markSched_valid γ (markIsAlt u),
          scale := markA u, scale_pos := hA,
          multiplier := markMul u, multiplier_ne_zero := hmul_ne }
      point := (i₀, markQP u)
      E := markE u
      Y := markY u
      bracket_one := hbr₀_mul }
  obtain ⟨⟨C_u, _, _⟩, hCu_uniq, _, _⟩ :=
    (hR23.1 d (markA u) B_u hA hBu_ne).1 (i₀, markQP u) z₀ (markE u) (markY u) χ₀
      (radianLiftProj_canonicalRadianLift (markQP u)) hreg₀ hbr₀_Bu
  let C_d : CanonicalStableCurve (markA u) d i₀.val z₀ (markE u) (markY u) B_d.det :=
    { Γ := C_u.Γ, analytic := C_u.analytic, base := C_u.base, vel0 := C_u.vel0,
      transport := C_u.transport, decay := C_u.decay,
      normalization := fun s => by rw [hBd_eq_Bu]; exact C_u.normalization s }
  have hΓ_eq : ∀ s : ℝ, borelGamma (markA u) d i₀.val z₀ (markY u) 0 s = C_u.Γ 0 s :=
    (borelGamma_eq_of_regular hR23 hA hBu_ne hbr₀_Bu
      (by rwa [radianLiftProj_canonicalRadianLift])).2 C_u 0
  have hY_eq : ∀ s : ℝ, borelGammaDeriv (markA u) d i₀.val z₀ (markY u) 0 s = deriv (C_u.Γ 0) s :=
    (borelShearSeries_eq_of_regular hR23 hA hBu_ne hbr₀_Bu
      (by rwa [radianLiftProj_canonicalRadianLift]) C_u).1 0
  have hG_Bu : ∀ s : ℝ, borelShearSeries B_u (markA u) d i₀.val z₀ (markY u) s =
      curveShearSeries B_u C_u s :=
    (borelShearSeries_eq_of_regular hR23 hA hBu_ne hbr₀_Bu
      (by rwa [radianLiftProj_canonicalRadianLift]) C_u).2.2
  have hG_Bd : ∀ s : ℝ, borelShearSeries B_d (markA u) d i₀.val z₀ (markY u) s =
      curveShearSeries B_d C_d s :=
    (borelShearSeries_eq_of_regular hR23 hA (by rw [hBd_det]; exact hmul_ne)
      (by rw [hBd_det]; exact hbr₀_mul)
      (by rwa [radianLiftProj_canonicalRadianLift]) C_d).2.2
  have hunpack_pt : ∀ s : ℝ, (u, s) ∈ markGoodEval γ D_24 frameFamily →
      B_u.det * det2 (borelCurveE B_u (markA u) d i₀ z₀ (markY u) s) (deriv (C_u.Γ 0) s) = 1 ∧
      ∃ χ_s : ℝ, IsScheduleRegular (markA u) d (i₀, radianLiftProj (C_u.Γ 0 s))
        (borelCurveE B_u (markA u) d i₀ z₀ (markY u) s) (deriv (C_u.Γ 0) s) χ_s := by
    intro s hs
    obtain ⟨_, χ_s, C_s, _, _, hreg_s, hbr_s, _⟩ := markGoodEval_unpack hB_det hR23 hs
    have hCs_eq : C_s.Γ 0 = C_u.Γ 0 := funext fun t => hCu_uniq C_s C_u 0 t
    rw [hCs_eq] at hreg_s hbr_s
    exact ⟨hbr_s, χ_s, hreg_s⟩
  obtain ⟨hbr_x₀_Bu, χ_x₀, hreg_x₀'⟩ := hunpack_pt x₀ he₀
  let E_x₀ := borelCurveE B_u (markA u) d i₀ z₀ (markY u) x₀
  have hbr_x₀ : B_d.det * det2 E_x₀ (deriv (C_u.Γ 0) x₀) = 1 := by
    rw [hBd_eq_Bu]; exact hbr_x₀_Bu
  set m_sec : ℤ := lastGeOneDateCode γ ((evalMark γ D_24 frameFamily u x₀).heightShift (Real.log δ)).encode
  have hev₀_eq : (evalMark γ D_24 frameFamily u x₀).heightShift (Real.log δ) =
      { label := X_u.label
        point := (X_u.point.1, radianLiftProj (C_d.Γ 0 x₀))
        E := δ⁻¹ • E_x₀
        Y := δ • deriv (C_d.Γ 0) x₀
        bracket_one := by
          have h1 : det2 (δ⁻¹ • E_x₀) (δ • deriv (C_d.Γ 0) x₀) = det2 E_x₀ (deriv (C_d.Γ 0) x₀) := by
            unfold det2; change (δ⁻¹ * E_x₀.1) * (δ * (deriv (C_d.Γ 0) x₀).2) -
              (δ⁻¹ * E_x₀.2) * (δ * (deriv (C_d.Γ 0) x₀).1) = _
            calc _ = (δ⁻¹ * δ) * (E_x₀.1 * (deriv (C_d.Γ 0) x₀).2 - E_x₀.2 * (deriv (C_d.Γ 0) x₀).1) := by ring
              _ = _ := by rw [inv_mul_cancel₀ hδ.ne', one_mul]
          dsimp only [X_u]; rw [h1, ← hBd_det]; exact hbr_x₀ } := by
    have hp0 := evalMark_eq_of_goodMark hB_det hR23 hu x₀
    have hexp_neg : Real.exp (-(Real.log δ)) = δ⁻¹ := by rw [Real.exp_neg, Real.exp_log hδ]
    have hexp_pos : Real.exp (Real.log δ) = δ := Real.exp_log hδ
    have hlab : (evalMark γ D_24 frameFamily u x₀).label = X_u.label := by
      have hs := hp0.1; have hAs := hp0.2.1; have hms := hp0.2.2.1
      cases hL1 : (evalMark γ D_24 frameFamily u x₀).label
      rw [hL1] at hs hAs hms; dsimp only [X_u] at hs hAs hms ⊢; congr
    cases hEv : evalMark γ D_24 frameFamily u x₀ with
    | mk lab pt E Y br =>
      rw [hEv] at hlab hp0
      have hlab' : lab = X_u.label := hlab
      subst hlab'
      have hpt : pt = (X_u.point.1, radianLiftProj (C_d.Γ 0 x₀)) :=
        Prod.ext (Fin.ext hp0.2.2.2.1) (hp0.2.2.2.2.1.trans (congrArg radianLiftProj (hΓ_eq x₀)))
      have hE0 : E = E_x₀ := hp0.2.2.2.2.2.1
      have hY0 : Y = deriv (C_d.Γ 0) x₀ := hp0.2.2.2.2.2.2.trans (hY_eq x₀)
      subst hpt; subst hE0; subst hY0
      simp only [LabeledCrossing.heightShift, hexp_neg, hexp_pos]
  obtain ⟨P₁, hP₁_deg, hP₁⟩ := profile_affine_covariant hR23 (X := X_u) (B := B_d) hBd_det hreg₀
    C_d hδ hbr_x₀ hreg_x₀' m_sec
  obtain ⟨P₂, hP₂_deg, hP₂⟩ := canonicalProfile_frame_indep_mod_deg4 hA hBu_ne hBd_eq_Bu
    (radianLiftProj_canonicalRadianLift (markQP u)) hreg₀ hbr₀_Bu C_u C_d
  let P : Polynomial ℝ :=
    P₁ + Polynomial.C ((δ ^ 2)⁻¹) * P₂.comp (Polynomial.C x₀ + Polynomial.C δ * Polynomial.X)
  have hP_deg : P.natDegree ≤ 4 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le hP₁_deg ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((natDegree_comp_affine_le P₂ x₀ δ).trans hP₂_deg)
  refine ⟨P, hP_deg, fun x hx he => ?_⟩
  obtain ⟨hbr_x_Bu, χ_x, hreg_x_clean⟩ := hunpack_pt x he
  let E_x := borelCurveE B_u (markA u) d i₀ z₀ (markY u) x
  have hx_rew : x₀ + δ * ((x - x₀) / δ) = x := by field_simp [hδ.ne']; ring
  have hbr_x : B_d.det * det2 E_x (deriv (C_d.Γ 0) (x₀ + δ * ((x - x₀) / δ))) = 1 := by
    dsimp only [C_d]; rw [hx_rew, hBd_eq_Bu]; exact hbr_x_Bu
  have hreg_x' : IsScheduleRegular (markA u) d
      (i₀, radianLiftProj (C_d.Γ 0 (x₀ + δ * ((x - x₀) / δ))))
      E_x (deriv (C_d.Γ 0) (x₀ + δ * ((x - x₀) / δ))) χ_x := by
    rw [hx_rew]; exact hreg_x_clean
  have hlhs_eq : borelProfileCode γ
      (toLastGeOneSection ((evalMark γ D_24 frameFamily u x₀).heightShift (Real.log δ))).encode
      ((x - x₀) / δ) =
      (δ ^ 2)⁻¹ * borelProfile B_d (markA u) d i₀ z₀ (markY u) x + P₁.eval ((x - x₀) / δ) := by
    rw [borelProfileCode_encode]
    have hW_eq : toLastGeOneSection ((evalMark γ D_24 frameFamily u x₀).heightShift (Real.log δ)) =
        ({ label := X_u.label
           point := (X_u.point.1, radianLiftProj (C_d.Γ 0 x₀))
           E := δ⁻¹ • E_x₀
           Y := δ • deriv (C_d.Γ 0) x₀
           bracket_one := by
             have h1 : det2 (δ⁻¹ • E_x₀) (δ • deriv (C_d.Γ 0) x₀) = det2 E_x₀ (deriv (C_d.Γ 0) x₀) := by
               unfold det2; change (δ⁻¹ * E_x₀.1) * (δ * (deriv (C_d.Γ 0) x₀).2) -
                 (δ⁻¹ * E_x₀.2) * (δ * (deriv (C_d.Γ 0) x₀).1) = _
               calc _ = (δ⁻¹ * δ) * (E_x₀.1 * (deriv (C_d.Γ 0) x₀).2 - E_x₀.2 * (deriv (C_d.Γ 0) x₀).1) := by ring
                 _ = _ := by rw [inv_mul_cancel₀ hδ.ne', one_mul]
             dsimp only [X_u]; rw [h1, ← hBd_det]; exact hbr_x₀ } : LabeledCrossing γ).shiftDate m_sec := by
      unfold toLastGeOneSection; dsimp only [m_sec]; rw [hev₀_eq]
    have hmul_W : (toLastGeOneSection ((evalMark γ D_24 frameFamily u x₀).heightShift (Real.log δ))).label.multiplier =
        markMul u := by
      rw [hW_eq, shiftDate_label]
    rw [hmul_W]
    change borelProfile B_d _ _ _ _ _ _ = _
    rw [hW_eq]
    simpa [hx_rew, X_u, z₀] using hP₁ ((x - x₀) / δ) E_x χ_x hbr_x hreg_x'
  have hframe_eq : borelProfile B_d (markA u) d i₀ z₀ (markY u) x =
      borelProfile B_u (markA u) d i₀ z₀ (markY u) x + P₂.eval x := by
    have hc_Bu : borelCurveCoeffC B_u (markA u) d i₀ z₀ (markY u) x =
        B_u.det * det2 (curveCompSeq B_u C_u 0 x) E_x := by
      unfold borelCurveCoeffC; rw [hΓ_eq x, hY_eq x]
      exact (borelExpandingE_eq_of_regular hBu_ne hreg_x_clean hbr_x_Bu).2.1
    have hc_Bd : borelCurveCoeffC B_d (markA u) d i₀ z₀ (markY u) x =
        B_d.det * det2 (curveCompSeq B_d C_d 0 x) E_x := by
      unfold borelCurveCoeffC; rw [hΓ_eq x, hY_eq x]
      exact (borelExpandingE_eq_of_regular (by rw [hBd_det]; exact hmul_ne)
        hreg_x_clean (by rw [hBd_eq_Bu]; exact hbr_x_Bu)).2.1
    unfold borelProfile
    rw [hc_Bu, hc_Bd, hG_Bu x, hG_Bd x]
    exact hP₂ x E_x hbr_x_Bu
  have hF_eq : C_sys.F_val u x = borelProfile B_u (markA u) d i₀ z₀ (markY u) x :=
    mkMarkedChartSystem_F_val_eq hB_ana hB_det hR hD24 hR23 hV_star hu hx
  rw [hlhs_eq, hframe_eq, ← hF_eq]
  simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_X, hx_rew]
  ring

end SmallParameterStandardMap.R27.Step8
