module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b2a2_CoordMeasureAndGoodSet
public import SmallParameterStandardMap.ReturnGeom.R02.Step4a2b4b_FirstReturnMinimality
public import SmallParameterStandardMap.ReturnGeom.R02.Step4a2b3b_UniformFrameBounds
public import SmallParameterStandardMap.ReturnGeom.R02.Step4b2b_ReturnGerms

@[expose] public section

/-!
# `R02` Stage 5b2b1a: Fallback Section, Cut-Off Coordinate Maps, and Pushforward Interfaces

Builds on `Step5b2a2_CoordMeasureAndGoodSet`, `Step4a2b4b_FirstReturnMinimality`,
`Step4a2b3b_UniformFrameBounds`, and `Step4b2b_ReturnGerms` to provide:
1. `measurable_matrix_inv2`, `continuous_cosine`, `continuous_sine`, and `dummyReturnSection`.
2. `kickMapCut`, `physReturnTimeCut`, `returnDerivCut`, and their unconditional Borel measurability.
3. `PointwiseSectionData` and `PointwiseReturnBundle`: the pointwise input/output interfaces for
   `mkPointwiseReturnSection` in `Step5b2b1b_SectionPushforward`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix ENNReal

/-! ## 1. Fallback `dummyReturnSection` and general measurability helpers -/

lemma measurable_matrix_inv2 :
    Measurable (fun M : Matrix (Fin 2) (Fin 2) ℝ => M⁻¹) := by
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  have hfun : (fun M : Matrix (Fin 2) (Fin 2) ℝ => M⁻¹ r c) =
      fun M => M.det⁻¹ * M.adjugate r c := by
    funext M; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hfun]
  have hdet_c : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.det) := by
    have : (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.det) =
        fun M => M 0 0 * M 1 1 - M 0 1 * M 1 0 := funext fun M => Matrix.det_fin_two M
    rw [this]; fun_prop
  have hadj_c : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.adjugate r c) := by
    have : (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.adjugate r c) =
        fun M => !![M 1 1, -M 0 1; -M 1 0, M 0 0] r c :=
      funext fun M => by rw [Matrix.adjugate_fin_two]
    rw [this]
    fin_cases r <;> fin_cases c
    · change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1); fun_prop
    · change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => -M 0 1); fun_prop
    · change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => -M 1 0); fun_prop
    · change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0); fun_prop
  exact (measurable_inv.comp hdet_c.measurable).mul hadj_c.measurable

lemma continuous_cosine : Continuous SmallParameterStandardMap.cosine := by
  refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
  have heq : SmallParameterStandardMap.cosine ∘ (QuotientAddGroup.mk : ℝ → SmallParameterStandardMap.Circle) =
      fun x : ℝ => Real.cos (2 * Real.pi * x) := funext fun x => SmallParameterStandardMap.cosine_periodic.lift_coe x
  rw [heq]; fun_prop

lemma continuous_sine : Continuous SmallParameterStandardMap.sine := by
  refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
  have heq : SmallParameterStandardMap.sine ∘ (QuotientAddGroup.mk : ℝ → SmallParameterStandardMap.Circle) =
      fun x : ℝ => Real.sin (2 * Real.pi * x) := funext fun x => SmallParameterStandardMap.sine_periodic.lift_coe x
  rw [heq]; fun_prop

lemma measurable_standardDerivMat (k : ℝ) : Measurable (SmallParameterStandardMap.standardDerivMat k) := by
  have hc : Continuous (fun z : SmallParameterStandardMap.Torus => 2 * Real.pi * k * SmallParameterStandardMap.cosine z.1) :=
    continuous_const.mul (continuous_cosine.comp continuous_fst)
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  fin_cases r <;> fin_cases c
  · change Measurable (fun z : SmallParameterStandardMap.Torus => 1 + 2 * Real.pi * k * SmallParameterStandardMap.cosine z.1)
    exact (continuous_const.add hc).measurable
  · change Measurable (fun _ : SmallParameterStandardMap.Torus => (1 : ℝ)); exact measurable_const
  · change Measurable (fun z : SmallParameterStandardMap.Torus => 2 * Real.pi * k * SmallParameterStandardMap.cosine z.1)
    exact hc.measurable
  · change Measurable (fun _ : SmallParameterStandardMap.Torus => (1 : ℝ)); exact measurable_const

/-- Fallback `ReturnSection k` on `univ` (used for parameters outside the small-`k` neighborhood). -/
noncomputable def dummyReturnSection (k : ℝ) : SmallParameterStandardMap.ReturnSection k where
  carrier := univ
  measurable_carrier := MeasurableSet.univ
  area_pos := by
    unfold SmallParameterStandardMap.area
    rw [← univ_prod_univ, Measure.prod_prod, AddCircle.measure_univ, ENNReal.ofReal_one, one_mul]
    exact zero_lt_one
  returnTime := fun _ => 1
  measurable_returnTime := measurable_const
  isFirstReturn := Eventually.of_forall fun _ => ⟨Nat.zero_lt_one, mem_univ _, fun _ h1 h2 => by omega⟩
  sheet := fun _ => true
  measurable_sheet := measurable_const
  phase := fun _ => (0 : SmallParameterStandardMap.Circle)
  measurable_phase := measurable_const
  energy := fun _ => 0
  measurable_energy := measurable_const
  returnDeriv := SmallParameterStandardMap.standardDerivMat k
  measurable_returnDeriv := measurable_standardDerivMat k
  det_returnDeriv := Eventually.of_forall fun z => by
    simp [SmallParameterStandardMap.standardDerivMat, Matrix.det_fin_two]
  chartFrame := fun _ => 1
  measurable_chartFrame := measurable_const
  chartFrame_det_ne_zero := Eventually.of_forall fun _ => by simp
  chartFrame_intertwines := Eventually.of_forall fun z => by
    simp [SmallParameterStandardMap.cocycleProd, SmallParameterStandardMap.cocycleProdGen]
  chartFrame_bounded := ⟨0, le_rfl, Eventually.of_forall fun _ => by
    have h1 : SmallParameterStandardMap.eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 := by
      unfold SmallParameterStandardMap.eucOpNorm
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      have hv : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ))) v = v := by
        ext i; simp [Matrix.toEuclideanLin]
      rw [hv, one_mul]
    rw [Real.exp_zero, inv_one]; exact ⟨h1, h1⟩⟩
  stepBound := fun _ => 2
  measurable_stepBound := measurable_const
  meanExponent := ⨅ n : ℕ, ENNReal.ofReal
    ((∫ z in (univ : Set SmallParameterStandardMap.Torus),
        Real.log (SmallParameterStandardMap.eucOpNorm (SmallParameterStandardMap.cocycleProd (fun w => (SmallParameterStandardMap.standardMap k)^[1] w)
          (SmallParameterStandardMap.standardDerivMat k) z (n + 1))) ∂SmallParameterStandardMap.area) /
      ((SmallParameterStandardMap.area univ).toReal * (n + 1 : ℝ)))
  meanExponent_eq := rfl

/-! ## 2. Measurable cut-off kick, return time, and return derivative on coordinates -/

/-- Cut-off complex kick map on `Bool × ℝ × ℝ`, vanishing outside `|h * w| < 2 C`. -/
noncomputable def kickMapCut (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ) (p : Bool × ℝ × ℝ) : ℂ × ℂ :=
  if |Splitting.R01.hSaddle K * p.2.2| < 2 * C then
    kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))
  else (0, 0)

/-- Cut-off physical return time on `Bool × ℝ × ℝ` agreeing with `physReturnTime` on `G_coord`. -/
noncomputable def physReturnTimeCut (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ) (p : Bool × ℝ × ℝ) : ℕ :=
  let w_out := kickMapCut pack ρ₂_s loc K b_k C p
  let x' : ℝ := w_out.1.re
  let w' : ℝ := w_out.2.re
  let j : Bool := if 0 < w' then p.1 else !p.1
  let X_out : ℝ := x' + delayCut pack ρ₂_s loc K b_k C p.1 w'
  let r : ℤ := (if p.1 then (1 : ℤ) else -1) + (if j then 1 else -1) - 3 * ⌊X_out⌋
  3 * flightSteps loc.H K + r.toNat

/-- Cut-off real Jacobian of `sectionLiftStep` on `Bool × ℝ × ℝ`, equal to `1` outside the open domain. -/
noncomputable def returnDerivCut (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C : ℝ) (p : Bool × ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let h := Splitting.R01.hSaddle K
  let w_out := kickMap pack ρ₂_s loc K (sheetSign p.1) b_k ((p.2.1 : ℂ), (p.2.2 : ℂ))
  if |h * p.2.2| < 2 * C ∧ w_out.2.re ≠ 0 ∧ |h * w_out.2.re| < 2 * C then
    Matrix.of fun row col =>
      (jacMat (sectionLiftStep pack ρ₂_s loc K b_k p.1) ((p.2.1 : ℂ), (p.2.2 : ℂ)) row col).re
  else 1

lemma measurable_kickMapCut_and_returnTimeCut {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ}
    (hW_diff : ∀ (i : Bool) (p : ℂ × ℂ), |p.1.im| ≤ 1 →
      ‖(Splitting.R01.hSaddle K : ℂ) * p.2‖ ≤ 2 * C →
      DifferentiableAt ℂ (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p)
    (hP_cont : ∀ i : Bool, ContinuousOn (fun w : ℝ => delayReal pack ρ₂_s loc K b_k i w)
      { w : ℝ | w ≠ 0 ∧ |Splitting.R01.hSaddle K * w| < 2 * C }) :
    Measurable (kickMapCut pack ρ₂_s loc K b_k C) ∧
    Measurable (physReturnTimeCut pack ρ₂_s loc K b_k C) := by
  classical
  set h := Splitting.R01.hSaddle K
  have hU_open : IsOpen { q : ℝ × ℝ | |h * q.2| < 2 * C } :=
    isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const
  have hkick_sheet : ∀ i : Bool, Measurable (fun q : ℝ × ℝ => kickMapCut pack ρ₂_s loc K b_k C (i, q)) := fun i => by
    have heq : (fun q : ℝ × ℝ => kickMapCut pack ρ₂_s loc K b_k C (i, q)) =
        fun q => if q ∈ { q : ℝ × ℝ | |h * q.2| < 2 * C } then
          kickMap pack ρ₂_s loc K (sheetSign i) b_k ((q.1 : ℂ), (q.2 : ℂ)) else (0, 0) := rfl
    rw [heq]
    refine measurable_ite_of_continuousOn_open hU_open (fun q hq => ?_) measurable_const
    have hq_bd : ‖(h : ℂ) * (q.2 : ℂ)‖ ≤ 2 * C := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hq.le
    have hcont_c := (hW_diff i ((q.1 : ℂ), (q.2 : ℂ)) (by simp) hq_bd).continuousAt
    have hreal_c : Continuous (fun r : ℝ × ℝ => ((r.1 : ℂ), (r.2 : ℂ))) :=
      (Complex.continuous_ofReal.comp continuous_fst).prodMk (Complex.continuous_ofReal.comp continuous_snd)
    exact (ContinuousAt.comp (g := kickMap pack ρ₂_s loc K (sheetSign i) b_k)
      (f := fun r : ℝ × ℝ => ((r.1 : ℂ), (r.2 : ℂ))) hcont_c hreal_c.continuousAt).continuousWithinAt
  have hkick_m : Measurable (kickMapCut pack ρ₂_s loc K b_k C) :=
    measurable_bool_prod (hkick_sheet true) (hkick_sheet false)
  have hdel_m : ∀ i : Bool, Measurable (delayCut pack ρ₂_s loc K b_k C i) := fun i =>
    measurable_delayCut i (hP_cont i)
  have hret_sheet : ∀ i : Bool, Measurable (fun q : ℝ × ℝ => physReturnTimeCut pack ρ₂_s loc K b_k C (i, q)) := fun i => by
    have hm_wout := hkick_sheet i
    have hm_x' : Measurable (fun q : ℝ × ℝ => (kickMapCut pack ρ₂_s loc K b_k C (i, q)).1.re) :=
      Complex.continuous_re.measurable.comp (measurable_fst.comp hm_wout)
    have hm_w' : Measurable (fun q : ℝ × ℝ => (kickMapCut pack ρ₂_s loc K b_k C (i, q)).2.re) :=
      Complex.continuous_re.measurable.comp (measurable_snd.comp hm_wout)
    have hm_j : Measurable (fun q : ℝ × ℝ => if 0 < (kickMapCut pack ρ₂_s loc K b_k C (i, q)).2.re then i else !i) :=
      Measurable.ite ((isOpen_lt continuous_const continuous_id).measurableSet.preimage hm_w')
        measurable_const measurable_const
    have hm_X : Measurable (fun q : ℝ × ℝ =>
        (kickMapCut pack ρ₂_s loc K b_k C (i, q)).1.re +
          delayCut pack ρ₂_s loc K b_k C i (kickMapCut pack ρ₂_s loc K b_k C (i, q)).2.re) :=
      hm_x'.add ((hdel_m i).comp hm_w')
    have hm_sgn : Measurable (fun b : Bool => if b then (1 : ℤ) else -1) := measurable_of_countable _
    have hm_r : Measurable (fun q : ℝ × ℝ =>
        (if i then (1 : ℤ) else -1) +
        (if (if 0 < (kickMapCut pack ρ₂_s loc K b_k C (i, q)).2.re then i else !i) then (1 : ℤ) else -1) -
        3 * ⌊(kickMapCut pack ρ₂_s loc K b_k C (i, q)).1.re +
          delayCut pack ρ₂_s loc K b_k C i (kickMapCut pack ρ₂_s loc K b_k C (i, q)).2.re⌋) :=
      (measurable_const.add (hm_sgn.comp hm_j)).sub (measurable_const.mul (Int.measurable_floor.comp hm_X))
    exact measurable_const.add ((measurable_of_countable Int.toNat).comp hm_r)
  exact ⟨hkick_m, measurable_bool_prod (hret_sheet true) (hret_sheet false)⟩

lemma measurable_returnDerivCut {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C : ℝ}
    (hW_diff : ∀ (i : Bool) (p : ℂ × ℂ), |p.1.im| ≤ 1 →
      ‖(Splitting.R01.hSaddle K : ℂ) * p.2‖ ≤ 2 * C →
      DifferentiableAt ℂ (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p)
    (hW_real : ∀ (i : Bool) (x w : ℝ), |Splitting.R01.hSaddle K * w| < 2 * C →
      (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.im = 0)
    (hdel_diff : ∀ (i : Bool) (σ : ℝ), σ = 1 ∨ σ = -1 → ∀ w : ℂ,
      0 < σ * w.re → |w.im| < σ * w.re → ‖(Splitting.R01.hSaddle K : ℂ) * w‖ ≤ 2 * C →
      DifferentiableAt ℂ (delayHolo pack ρ₂_s loc K b_k i) w) :
    Measurable (returnDerivCut pack ρ₂_s loc K b_k C) := by
  classical
  set h := Splitting.R01.hSaddle K
  have hsheet : ∀ i : Bool, Measurable (fun q : ℝ × ℝ => returnDerivCut pack ρ₂_s loc K b_k C (i, q)) := fun i => by
    let W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
    let F := sectionLiftStep pack ρ₂_s loc K b_k i
    let U_base : Set (ℂ × ℂ) := { p | |p.1.im| < 1 ∧ ‖(h : ℂ) * p.2‖ < 2 * C }
    have hUb_open : IsOpen U_base :=
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_snd)) continuous_const)
    have hW_cont : ContinuousOn W U_base := fun p hp =>
      (hW_diff i p hp.1.le hp.2.le).continuousAt.continuousWithinAt
    let Ω : Set (ℂ × ℂ) := U_base ∩ { p | |(W p).2.im| < |(W p).2.re| ∧ ‖(h : ℂ) * (W p).2‖ < 2 * C }
    have hΩ_open : IsOpen Ω := hW_cont.isOpen_inter_preimage hUb_open
      ((isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd))
        (continuous_abs.comp (Complex.continuous_re.comp continuous_snd))).inter
        (isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_snd)) continuous_const))
    have hF_diff : ∀ p ∈ Ω, DifferentiableAt ℂ F p := fun p hp => by
      have hWd := hW_diff i p hp.1.1.le hp.1.2.le
      set σ : ℝ := if 0 < (W p).2.re then 1 else -1
      have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
      have hre_ne : (W p).2.re ≠ 0 := by
        intro h0; have := hp.2.1; rw [h0, abs_zero] at this; linarith [abs_nonneg (W p).2.im]
      have hσre : σ * (W p).2.re = |(W p).2.re| := by
        dsimp [σ]; split_ifs with hpos
        · rw [one_mul, abs_of_pos hpos]
        · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hre_ne)]; ring
      have hdd := hdel_diff i σ hσ (W p).2 (by rw [hσre]; exact abs_pos.mpr hre_ne)
        (by rw [hσre]; exact hp.2.1) hp.2.2.le
      have hTd : DifferentiableAt ℂ (delayMap pack ρ₂_s loc K b_k i) (W p) :=
        (differentiableAt_fst.add (hdd.comp (W p) differentiableAt_snd)).prodMk differentiableAt_snd
      exact hTd.comp p hWd
    let F_ind : ℂ × ℂ → ℂ × ℂ := fun p => if p ∈ Ω then F p else (0, 0)
    have hF_ind_m : Measurable F_ind :=
      measurable_ite_of_continuousOn_open hΩ_open
        (fun p hp => (hF_diff p hp).continuousAt.continuousWithinAt) measurable_const
    let embC : ℝ × ℝ → ℂ × ℂ := fun q => ((q.1 : ℂ), (q.2 : ℂ))
    have hembC_cont : Continuous embC :=
      (Complex.continuous_ofReal.comp continuous_fst).prodMk (Complex.continuous_ofReal.comp continuous_snd)
    let U_R : Set (ℝ × ℝ) := embC ⁻¹' Ω
    have hUR_meas : MeasurableSet U_R := (hΩ_open.preimage hembC_cont).measurableSet
    have hUR_iff : ∀ q : ℝ × ℝ, q ∈ U_R ↔ |h * q.2| < 2 * C ∧ (W (embC q)).2.re ≠ 0 ∧ |h * (W (embC q)).2.re| < 2 * C := fun q => by
      simp only [U_R, Ω, U_base, embC, mem_preimage, mem_inter_iff, mem_ofPred_eq,
        Complex.ofReal_im, abs_zero, zero_lt_one, true_and]
      have h1 : ‖(h : ℂ) * (q.2 : ℂ)‖ = |h * q.2| := by
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [h1]
      constructor
      · rintro ⟨hq1, hq2, hq3⟩
        have him0 : (W ((q.1 : ℂ), (q.2 : ℂ))).2.im = 0 := hW_real i q.1 q.2 hq1
        have h2 : (W ((q.1 : ℂ), (q.2 : ℂ))).2 = ((W ((q.1 : ℂ), (q.2 : ℂ))).2.re : ℂ) := Complex.ext rfl him0
        rw [h2, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at hq3
        refine ⟨hq1, fun h0 => ?_, hq3⟩
        rw [h0, abs_zero] at hq2; linarith [abs_nonneg (W ((q.1 : ℂ), (q.2 : ℂ))).2.im]
      · rintro ⟨hq1, hq2, hq3⟩
        have him0 : (W ((q.1 : ℂ), (q.2 : ℂ))).2.im = 0 := hW_real i q.1 q.2 hq1
        have h2 : (W ((q.1 : ℂ), (q.2 : ℂ))).2 = ((W ((q.1 : ℂ), (q.2 : ℂ))).2.re : ℂ) := Complex.ext rfl him0
        refine ⟨hq1, by rw [him0, abs_zero]; exact abs_pos.mpr hq2, ?_⟩
        rw [h2, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hq3
    have hdir_m : ∀ v : ℂ × ℂ, Measurable (fun q : ℝ × ℝ =>
        if q ∈ U_R then fderiv ℂ F (embC q) v else (0, 0)) := fun v => by
      let seq : ℕ → ℝ × ℝ → ℂ × ℂ := fun n q =>
        if q ∈ U_R then (((n + 1 : ℕ) : ℂ)) •
          (F_ind (embC q + (((n + 1 : ℕ) : ℂ)⁻¹) • v) - F_ind (embC q))
        else (0, 0)
      have hseq_m : ∀ n : ℕ, Measurable (seq n) := fun n => by
        have ha : Measurable (fun q : ℝ × ℝ => embC q + (((n + 1 : ℕ) : ℂ)⁻¹) • v) :=
          hembC_cont.measurable.add measurable_const
        have hsub : Measurable (fun q : ℝ × ℝ =>
            F_ind (embC q + (((n + 1 : ℕ) : ℂ)⁻¹) • v) - F_ind (embC q)) :=
          (hF_ind_m.comp ha).sub (hF_ind_m.comp hembC_cont.measurable)
        exact Measurable.ite hUR_meas (hsub.const_smul (((n + 1 : ℕ) : ℂ))) measurable_const
      refine measurable_of_tendsto_metrizable hseq_m (tendsto_pi_nhds.mpr fun q => ?_)
      by_cases hq : q ∈ U_R
      · have hqΩ : embC q ∈ Ω := hq
        have hfd := (hF_diff (embC q) hqΩ).hasFDerivAt
        have hlin : HasDerivAt (fun τ : ℂ => embC q + τ • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (embC q)
        have hcomp : HasDerivAt (fun τ : ℂ => F (embC q + τ • v)) (fderiv ℂ F (embC q) v) 0 := by
          have h0 : embC q + (0 : ℂ) • v = embC q := by simp
          have hfd0 := hfd; rw [← h0] at hfd0
          exact (hfd0.comp_hasDerivAt (f := fun τ : ℂ => embC q + τ • v) (0 : ℂ) hlin).congr_deriv (by rw [h0])
        have hinv_t : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun n => inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
          have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
        have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).comp hinv_t
        have hev_Ω : ∀ᶠ n : ℕ in atTop, embC q + (((n + 1 : ℕ) : ℂ)⁻¹) • v ∈ Ω := by
          have ht : Tendsto (fun n : ℕ => embC q + (((n + 1 : ℕ) : ℂ)⁻¹) • v) atTop (𝓝 (embC q)) := by
            simpa using tendsto_const_nhds.add ((hinv_t.mono_right nhdsWithin_le_nhds).smul_const v)
          exact ht.eventually (hΩ_open.mem_nhds hqΩ)
        simp only [hq, ↓reduceIte]
        refine hslope.congr' ?_
        filter_upwards [hev_Ω] with n hn
        simp only [Function.comp_apply, seq, F_ind, hq, hn, hqΩ, ↓reduceIte,
          inv_inv, zero_smul, add_zero, zero_add]
      · simp only [seq, hq, ↓reduceIte]; exact tendsto_const_nhds
    let mkMat : (ℂ × ℂ) × (ℂ × ℂ) → Matrix (Fin 2) (Fin 2) ℝ := fun q =>
      !![q.1.1.re, q.2.1.re; q.1.2.re, q.2.2.re]
    have hmk_m : Measurable mkMat := by
      refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
      fin_cases r <;> fin_cases c
      · change Measurable (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.1.1.re); exact (by fun_prop : Continuous _).measurable
      · change Measurable (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.2.1.re); exact (by fun_prop : Continuous _).measurable
      · change Measurable (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.1.2.re); exact (by fun_prop : Continuous _).measurable
      · change Measurable (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.2.2.re); exact (by fun_prop : Continuous _).measurable
    have hfun : (fun q : ℝ × ℝ => returnDerivCut pack ρ₂_s loc K b_k C (i, q)) =
        fun q => if q ∈ U_R then mkMat ((if q ∈ U_R then fderiv ℂ F (embC q) (1, 0) else (0, 0)),
          (if q ∈ U_R then fderiv ℂ F (embC q) (0, 1) else (0, 0))) else 1 := by
      funext q
      by_cases hq : q ∈ U_R
      · have hq' := (hUR_iff q).mp hq
        simp only [returnDerivCut, hq, ↓reduceIte]
        rw [ite_eq_left_iff.mpr (fun hno => absurd hq' hno)]
        ext r c; fin_cases r <;> fin_cases c <;> rfl
      · have hq' : ¬(|h * q.2| < 2 * C ∧ (W (embC q)).2.re ≠ 0 ∧ |h * (W (embC q)).2.re| < 2 * C) :=
          fun hc => hq ((hUR_iff q).mpr hc)
        simp only [returnDerivCut, hq, ↓reduceIte]
        rw [ite_eq_right_iff.mpr (fun hyes => absurd hyes hq')]
    rw [hfun]
    exact Measurable.ite hUR_meas (hmk_m.comp ((hdir_m (1, 0)).prodMk (hdir_m (0, 1)))) measurable_const
  exact measurable_bool_prod (hsheet true) (hsheet false)

/-! ## 3. Pointwise pushforward input/output interfaces -/

/-- All pointwise small-`k` geometric, analytic, and dynamical hypotheses needed to construct
the physical `ReturnSection k` by pushforward from `A_coord`. -/
structure PointwiseSectionData (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (k b_k C C₁ M_log M_ret r_emb r_min : ℝ) : Prop where
  hk0 : 0 < k
  hKK' : SmallParameterStandardMap.K k ≤ loc.K₀'
  hh14 : Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 4
  hb0 : 0 < b_k
  hKinv1 : |SmallParameterStandardMap.K k| ≤ kMaxInv 1
  hC : 0 < C
  hC1 : 4 ≤ C₁
  hMlog : 1 ≤ M_log
  hMret : 0 ≤ M_ret
  ht₀ : ∀ s : Bool, |symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign s)| < 1 / 4
  hr_emb_pos : 0 < r_emb
  hr_emb_le : r_emb ≤ loc.r_E
  hr_min_pos : 0 < r_min
  hr_min_le : r_min ≤ r_emb
  hbr_lt : b_k * (2 * C / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) < min r_min (pack.RA / 32)
  conf : ∃ γ_pos γ_neg W_inv, CollarConfData pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k C γ_pos γ_neg W_inv
  hW_det : ∀ (i : Bool) (p : ℂ × ℂ), |p.1.im| ≤ 1 →
    ‖(Splitting.R01.hSaddle (SmallParameterStandardMap.K k) : ℂ) * p.2‖ ≤ 2 * C →
    (jacMat (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k) p).det = 1
  hdel_diff : ∀ (i : Bool) (σ : ℝ), σ = 1 ∨ σ = -1 → ∀ w : ℂ,
    0 < σ * w.re → |w.im| < σ * w.re →
    ‖(Splitting.R01.hSaddle (SmallParameterStandardMap.K k) : ℂ) * w‖ ≤ 2 * C →
    DifferentiableAt ℂ (delayHolo pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i) w
  hsq : ∀ (i : Bool) (p : ℝ × ℝ), p.1 ∈ Ico (0 : ℝ) 1 → |b_k * p.2| < r_emb →
    sectionEmbTurn pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  hinj : InjOn (fun q : Bool × ℝ × ℝ => sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k q.1 q.2)
    { q | q.2.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * q.2.2| < r_emb }
  hfirst_min : ∀ (i : Bool) (x w : ℝ), x ∈ Ico (0 : ℝ) 1 → |b_k * w| < r_min →
    let K := SmallParameterStandardMap.K k
    let w' := (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re
    w' ≠ 0 → |b_k * w'| < r_min →
    0 < physWaitSteps pack ρ₂_s loc K b_k i (x, w) →
    ∀ m : ℕ, 1 ≤ m → m < physReturnTime pack ρ₂_s loc K b_k i (x, w) →
    ∀ (i' : Bool) (x' w'' : ℝ), x' ∈ Ico (0 : ℝ) 1 → |b_k * w''| < r_min →
      (SmallParameterStandardMap.standardMap k)^[m] (sectionEmb pack ρ₂_s loc K b_k i (x, w)) ≠
        sectionEmb pack ρ₂_s loc K b_k i' (x', w'')
  hret_asymp : ∀ (i : Bool) (x w : ℝ), x ∈ Ico (0 : ℝ) 1 →
    |Splitting.R01.hSaddle (SmallParameterStandardMap.K k) * w| ≤ 2 * C →
    let K := SmallParameterStandardMap.K k
    let h := Splitting.R01.hSaddle K
    let w' := (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re
    w' ≠ 0 → |h * w'| ≤ 2 * C →
    0 < physWaitSteps pack ρ₂_s loc K b_k i (x, w) ∧
    |(physReturnTime pack ρ₂_s loc K b_k i (x, w) : ℝ) -
      (3 / h) * (Real.log (h / b_k) - Real.log |h * w'|)| ≤ M_ret / h

/-- Complete pointwise physical return section package produced by pushing forward `A_coord`. -/
structure PointwiseReturnBundle (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (k b_k C C₁ M_log M_ret : ℝ) where
  sec : SmallParameterStandardMap.ReturnSection k
  phaseLift : SmallParameterStandardMap.Torus → ℝ
  measurable_phaseLift : Measurable phaseLift
  phaseLift_coe : ∀ z, ((phaseLift z : ℝ) : SmallParameterStandardMap.Circle) = sec.phase z
  phaseLift_mem : ∀ z, phaseLift z ∈ Ico (0 : ℝ) 1
  goodCarrier : Set SmallParameterStandardMap.Torus
  measurable_goodCarrier : MeasurableSet goodCarrier
  goodCarrier_subset : goodCarrier ⊆ sec.carrier
  returnInv : SmallParameterStandardMap.Torus → SmallParameterStandardMap.Torus
  measurable_returnInv : Measurable returnInv
  revInv : SmallParameterStandardMap.Torus → SmallParameterStandardMap.Torus
  measurable_revInv : Measurable revInv
  returnMap_mp : MeasurePreserving sec.returnMap sec.prob sec.prob
  revInv_mp : MeasurePreserving revInv sec.prob sec.prob
  goodCarrier_prob : sec.prob goodCarrier = 1
  emb_injOn : InjOn (fun p : Bool × ℝ × ℝ => sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k p.1 p.2)
    { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2.2| < 2 * C / Splitting.R01.hSaddle (SmallParameterStandardMap.K k) }
  goodCarrier_chart : ∀ z ∈ goodCarrier,
    |sec.energy z| < C / Splitting.R01.hSaddle (SmallParameterStandardMap.K k) + 3 * C ∧
    sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k (sec.sheet z) (phaseLift z, sec.energy z) = z
  ae_carrier_chart : ∀ᵐ z ∂(SmallParameterStandardMap.area.restrict sec.carrier),
    |sec.energy z| < C / Splitting.R01.hSaddle (SmallParameterStandardMap.K k) + 3 * C ∧
    sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k (sec.sheet z) (phaseLift z, sec.energy z) = z
  inner_chart : ∀ i : Bool,
    ∀ᵐ p ∂(volume.restrict (Ico (0 : ℝ) 1 ×ˢ
      Ioo (-(C / Splitting.R01.hSaddle (SmallParameterStandardMap.K k) - 3 * C))
        (C / Splitting.R01.hSaddle (SmallParameterStandardMap.K k) - 3 * C))),
      sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i p ∈ sec.carrier ∧
      sec.sheet (sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i p) = i ∧
      phaseLift (sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i p) = p.1 ∧
      sec.energy (sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i p) = p.2
  sheet_area : ∀ (E : Set SmallParameterStandardMap.Torus), MeasurableSet E → E ⊆ sec.carrier → ∀ i : Bool,
    SmallParameterStandardMap.area (E ∩ { z | sec.sheet z = i }) =
      ENNReal.ofReal (SmallParameterStandardMap.aScale k * Splitting.R01.hSaddle (SmallParameterStandardMap.K k) * b_k / (4 * Real.pi ^ 2)) *
        volume { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧
          |p.2| < C / Splitting.R01.hSaddle (SmallParameterStandardMap.K k) + 3 * C ∧
          sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i p ∈ E }
  area_law :
    |((SmallParameterStandardMap.area sec.carrier).toReal /
        (SmallParameterStandardMap.aScale k * Splitting.R01.hSaddle (SmallParameterStandardMap.K k) * b_k / (4 * Real.pi ^ 2))) -
      4 * C / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)| ≤ 12 * C
  good_dyn : ∀ z ∈ goodCarrier,
    let K := SmallParameterStandardMap.K k
    let h := Splitting.R01.hSaddle K
    let s := sec.action h z
    let s' := sec.action h (sec.returnMap z)
    let x₀ := phaseLift z
    let w₀ := sec.energy z
    let sh₀ := sec.sheet z
    let w_out := kickMap pack ρ₂_s loc K (sheetSign sh₀) b_k ((x₀ : ℂ), (w₀ : ℂ))
    sec.returnMap z ∈ goodCarrier ∧
    returnInv z ∈ goodCarrier ∧
    returnInv (sec.returnMap z) = z ∧
    sec.returnMap (returnInv z) = z ∧
    revInv (revInv z) = z ∧
    sec.returnMap (revInv (sec.returnMap z)) = revInv z ∧
    s ≠ 0 ∧ s' ≠ 0 ∧
    |h * w₀| < (3 / 2 : ℝ) * C ∧
    w_out.2.re = sec.energy (sec.returnMap z) ∧
    sec.sheet (sec.returnMap z) = (if 0 < w_out.2.re then sh₀ else !sh₀) ∧
    (∃ m_step : ℤ,
      sectionLiftStep pack ρ₂_s loc K b_k sh₀ ((x₀ : ℂ), (w₀ : ℂ)) =
        (((phaseLift (sec.returnMap z) + (m_step : ℝ) : ℝ) : ℂ),
         (((sec.energy (sec.returnMap z) : ℝ) : ℂ)))) ∧
    sec.stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹) ∧
    sec.returnDeriv z = Matrix.of (fun row col =>
      (jacMat (sectionLiftStep pack ρ₂_s loc K b_k sh₀) ((x₀ : ℂ), (w₀ : ℂ)) row col).re) ∧
    |(sec.returnTime z : ℝ) - (3 / h) * (Real.log (h / b_k) - Real.log |s'|)| ≤ M_ret / h

end SmallParameterStandardMap.ReturnGeom.R02
