module

public import SmallParameterStandardMap.TwoPeak.R18.Step5d_CrossingShifts

@[expose] public section

/-!
# `R18` Step 5e: Crossing-Volume & Action Absolute Continuity under Date Shifts (`R18` L100–113)

Proves `limitingAction_ac` and `isCrossingVolumeAC_of_shiftDate_limitingMeasure`: any random
`LabeledCrossing` obtained `π`-almost surely by shifting `mkLimitingCrossing` of an
Oseledets-regular `(W, U)` with `Law(W, U) ≪ limitingMeasure C × volume` by a measurable integer
date shift `K_shift` satisfies `IsCrossingVolumeAC π X`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap
open scoped ENNReal BigOperators Topology Matrix

/-- Action projection `x ↦ x.1` of any law `≪ limitingMeasure C` is Lebesgue absolutely continuous. -/
lemma limitingAction_ac {Ω : Type*} [MeasurableSpace Ω] {C : ℝ} {π : Measure Ω}
    {W : Ω → LimitingState} (hW : Measurable W)
    (hAC : Measure.map W π ≪ limitingMeasure C) :
    Measure.map (fun ω => (W ω).1) π ≪ (volume : Measure ℝ) := by
  have := isProbabilityMeasure_radianArea
  have h2 : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
    refine ⟨?_⟩
    simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let μ_s : Measure ℝ := (ENNReal.ofReal (2 * C))⁻¹ • ((volume : Measure ℝ).restrict (Ioo (-C) C))
  have hfst_mp : MeasurePreserving Prod.fst (limitingMeasure C) μ_s := by
    unfold limitingMeasure; exact measurePreserving_fst
  have h1 : Measure.map (fun ω => (W ω).1) π ≪ μ_s := by
    rw [show (fun ω => (W ω).1) = Prod.fst ∘ W from rfl, ← Measure.map_map measurable_fst hW,
      ← hfst_mp.map_eq]
    exact hAC.map measurable_fst
  exact h1.trans (Measure.AbsolutelyContinuous.mk fun E _ hE => by
    have h0 : ((volume : Measure ℝ).restrict (Ioo (-C) C)) E = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hE.le)
    simp [μ_s, h0])

private lemma prod_volume_shift_measure_zero {α : Type*} [MeasurableSpace α]
    {μ_α : Measure α} [SigmaFinite μ_α] {d : SineSchedule}
    {f : α → Fin d.period × RadianTorus} (hf : MeasurePreserving f μ_α (scheduleArea d))
    {φ : α → ℝ} (hφ : Measurable φ)
    {S : Set ((Fin d.period × RadianTorus) × ℝ)} (hS : MeasurableSet S)
    (hnull : ((scheduleArea d).prod (volume : Measure ℝ)) S = 0) :
    (μ_α.prod (volume : Measure ℝ)) { p : α × ℝ | (f p.1, p.2 + φ p.1) ∈ S } = 0 := by
  have := isProbabilityMeasure_scheduleArea d
  have hm_map : Measurable fun p : α × ℝ => (f p.1, p.2 + φ p.1) :=
    (hf.measurable.comp measurable_fst).prodMk (measurable_snd.add (hφ.comp measurable_fst))
  have hpre_meas : MeasurableSet { p : α × ℝ | (f p.1, p.2 + φ p.1) ∈ S } := hS.preimage hm_map
  rw [Measure.prod_apply hpre_meas]
  have hslice : ∀ a : α,
      (volume : Measure ℝ) (Prod.mk a ⁻¹' { p : α × ℝ | (f p.1, p.2 + φ p.1) ∈ S }) =
        (volume : Measure ℝ) (Prod.mk (f a) ⁻¹' S) := fun a => by
    have hSa : MeasurableSet (Prod.mk (f a) ⁻¹' S) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    have hpre : Prod.mk a ⁻¹' { p : α × ℝ | (f p.1, p.2 + φ p.1) ∈ S } =
        (fun u => u + φ a) ⁻¹' (Prod.mk (f a) ⁻¹' S) := rfl
    rw [hpre, ← Measure.map_apply (measurable_add_const (φ a)) hSa,
      map_add_right_eq_self (volume : Measure ℝ) (φ a)]
  rw [lintegral_congr hslice]
  have hfn_meas : Measurable fun z : Fin d.period × RadianTorus =>
      (volume : Measure ℝ) (Prod.mk z ⁻¹' S) :=
    measurable_measure_prodMk_left hS
  rw [← lintegral_map hfn_meas hf.measurable, hf.map_eq, ← Measure.prod_apply hS]
  exact hnull

private lemma measurePreserving_limPointAt_pos {γ s : ℝ} (hs : 0 < s) (sh : Bool) :
    MeasurePreserving (fun qp : RadianTorus => limPointAt γ s (s, sh, qp))
      radianArea (scheduleArea (limSchedule γ s)) := by
  have := isProbabilityMeasure_radianArea
  have hper : (limSchedule γ s).period = 1 := by simp [limSchedule, hs, SineSchedule.period]
  have hprob1 : IsProbabilityMeasure
      (((limSchedule γ s).period : ℝ≥0∞)⁻¹ •
        (Measure.count : Measure (Fin (limSchedule γ s).period))) := by
    refine ⟨?_⟩; simp [Measure.count_univ, ENat.card_eq_coe_fintype_card, hper]
  let idx₀ : Fin (limSchedule γ s).period := ⟨limIdxValAt s sh, limIdxValAt_lt_period γ s sh⟩
  have hm : Measurable fun qp : RadianTorus => (idx₀, qp) := measurable_const.prodMk measurable_id
  refine ⟨hm, (Measure.prod_eq fun E F hE hF => ?_).symm⟩
  change (Measure.map (fun qp : RadianTorus => (idx₀, qp)) radianArea) (E ×ˢ F) = _
  rw [Measure.map_apply hm (MeasurableSet.prod hE hF)]
  by_cases hmem : idx₀ ∈ E
  · have hpre : (fun qp : RadianTorus => (idx₀, qp)) ⁻¹' (E ×ˢ F) = F := by
      ext qp; simp [hmem]
    have huniv : E = Set.univ := by
      ext ⟨j, hj⟩; simp only [mem_univ, iff_true]
      have heq : (⟨j, hj⟩ : Fin (limSchedule γ s).period) = idx₀ := by
        ext; simp [idx₀, limIdxValAt, hs]; omega
      rwa [heq]
    have hE1 : (((limSchedule γ s).period : ℝ≥0∞)⁻¹ •
        (Measure.count : Measure (Fin (limSchedule γ s).period))) E = 1 := by
      simp [huniv, hper]
    rw [hpre, hE1, one_mul]
  · have hpre : (fun qp : RadianTorus => (idx₀, qp)) ⁻¹' (E ×ˢ F) = ∅ := by
      ext qp; simp [hmem]
    have hemp : E = ∅ := by
      ext ⟨j, hj⟩; simp only [mem_empty_iff_false, iff_false]
      have heq : (⟨j, hj⟩ : Fin (limSchedule γ s).period) = idx₀ := by
        ext; simp [idx₀, limIdxValAt, hs]; omega
      rw [heq]; exact hmem
    rw [hpre]; simp [hemp]

private lemma measurePreserving_limPointAt_nonpos {γ s : ℝ} (hs : ¬ 0 < s) :
    MeasurePreserving (fun y : Bool × RadianTorus => limPointAt γ s (s, y.1, y.2))
      (((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)).prod radianArea)
      (scheduleArea (limSchedule γ s)) := by
  have := isProbabilityMeasure_radianArea
  let f_idx (sh : Bool) : Fin (limSchedule γ s).period :=
    ⟨limIdxValAt s sh, limIdxValAt_lt_period γ s sh⟩
  have hf_mp : MeasurePreserving f_idx
      ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool))
      (((limSchedule γ s).period : ℝ≥0∞)⁻¹ •
        (Measure.count : Measure (Fin (limSchedule γ s).period))) := by
    refine ⟨measurable_of_finite f_idx, ?_⟩
    ext E _
    rw [Measure.map_apply (measurable_of_finite f_idx) MeasurableSet.of_discrete]
    have hper : (limSchedule γ s).period = 2 := by simp [limSchedule, hs, SineSchedule.period]
    simp only [Measure.smul_apply, smul_eq_mul, hper, Nat.cast_ofNat]
    congr 1
    rw [Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]
    congr 1
    have hbij : Function.Bijective f_idx := by
      refine ⟨fun b₁ b₂ h => ?_, fun j => ?_⟩
      · have hv := congrArg Fin.val h
        cases b₁ <;> cases b₂ <;> simp [f_idx, limIdxValAt, hs] at hv ⊢
      · have hj : j.val < 2 := hper ▸ j.isLt
        by_cases hj0 : j.val = 0
        · refine ⟨true, ?_⟩; ext; simp [f_idx, limIdxValAt, hs, hj0]
        · refine ⟨false, ?_⟩; ext; simp [f_idx, limIdxValAt, hs]; omega
    let e := Equiv.ofBijective f_idx hbij
    refine Finset.card_bij (fun b _ => e b)
      (fun b hb => by simp only [Set.Finite.mem_toFinset, Set.mem_preimage] at hb ⊢; exact hb)
      (fun _ _ _ _ h => e.injective h)
      (fun y hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩)
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage] at hy ⊢
    change e (e.symm y) ∈ E; rwa [e.apply_symm_apply]
  unfold scheduleArea
  convert hf_mp.prod (MeasurePreserving.id radianArea) using 1
  funext y; rfl

/-- Any random `LabeledCrossing (D_minus / D_plus)` obtained `π`-a.s. by shifting
`mkLimitingCrossing` of an Oseledets-regular `(W, U)` with `Law(W, U) ≪ limitingMeasure C × volume`
by a measurable integer date shift `K_shift` satisfies `IsCrossingVolumeAC π X`. -/
theorem isCrossingVolumeAC_of_shiftDate_limitingMeasure {Ω : Type*} [MeasurableSpace Ω]
    {D_plus D_minus C : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (isLeft : Bool) {π : Measure Ω} {W : Ω → LimitingState} {U : Ω → ℝ}
    {S_sign : Ω → Bool} {K_shift : Ω → ℤ} {X : Ω → LabeledCrossing (D_minus / D_plus)}
    (hW : Measurable W) (hU : Measurable U)
    (hAC : Measure.map (fun ω => (W ω, U ω)) π ≪
      (limitingMeasure C).prod (volume : Measure ℝ))
    (hreg : ∀ᵐ ω ∂π, W ω ∈ (limSys D_plus D_minus hC).oseledetsSet ∧
      0 < (limSys D_plus D_minus hC).chi (W ω))
    (hX : ∀ᵐ ω ∂π, (X ω).encode =
      ((mkLimitingCrossing hDp hDm hC isLeft (W ω)
        (Real.exp (-U ω) • ((if S_sign ω then (1 : ℝ) else -1) •
          (limSys D_plus D_minus hC).E_dir (W ω)))).shiftDate (K_shift ω)).encode) :
    IsCrossingVolumeAC π X := by
  have := isProbabilityMeasure_radianArea
  have := isProbabilityMeasure_limitingMeasure hC
  let γ := D_minus / D_plus
  let S_sys := limSys D_plus D_minus hC
  intro N hN hN_null
  let X_ref (k : ℤ) (w : LimitingState) : LabeledCrossing γ :=
    (mkLimitingCrossing hDp hDm hC isLeft w (S_sys.E_dir w)).shiftDate k
  let φ_ref (k : ℤ) (w : LimitingState) : ℝ :=
    Real.log (norm2 ((X_ref k w).encode.2.2.2.2.2.2))
  let Bk (k : ℤ) : Set (LimitingState × ℝ) :=
    { p | p.1.1 ≠ 0 ∧
      let c := (X_ref k p.1).encode
      (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, p.2 + φ_ref k p.1) ∈ N }
  have hae_sub : ∀ᵐ ω ∂π,
      ((X ω).label.schedule.isAlternating, (X ω).label.scale,
        (X ω).label.multiplier, (X ω).point.1.val, (X ω).point.2,
        Real.log (norm2 (X ω).Y)) ∈ N →
      ∃ k : ℤ, (W ω, U ω) ∈ Bk k := by
    filter_upwards [hreg, hX] with ω ⟨hw_os, hχ_pos⟩ hX_enc hmem
    refine ⟨K_shift ω, (S_sys.oseledetsSet_subset_G₀ hw_os).1, ?_⟩
    let w := W ω
    let k := K_shift ω
    let s_pm : ℝ := if S_sign ω then 1 else -1
    have hs_abs : |s_pm| = 1 := by dsimp [s_pm]; split_ifs <;> norm_num
    have hs_ne : s_pm ≠ 0 := by intro h0; rw [h0, abs_zero] at hs_abs; norm_num at hs_abs
    let c_E : ℝ := Real.exp (-U ω) * s_pm
    have hc_E : c_E ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) hs_ne
    have hE_eq : Real.exp (-U ω) • (s_pm • S_sys.E_dir w) = c_E • S_sys.E_dir w :=
      smul_smul _ _ _
    have hmk := mkLimitingCrossing_regular hDp hDm hC isLeft hw_os hχ_pos hc_E hE_eq
    have hmk1 := mkLimitingCrossing_regular hDp hDm hC isLeft hw_os hχ_pos one_ne_zero
      (one_smul ℝ (S_sys.E_dir w)).symm
    let X₀ := mkLimitingCrossing hDp hDm hC isLeft w (Real.exp (-U ω) • (s_pm • S_sys.E_dir w))
    let X₁ := mkLimitingCrossing hDp hDm hC isLeft w (S_sys.E_dir w)
    have henc₀ := shiftDate_encode k X₀
    have henc₁ := shiftDate_encode k X₁
    have hbase_eq : X₀.label = X₁.label ∧ X₀.point = X₁.point := ⟨rfl, rfl⟩
    have h1 : (X ω).label.schedule.isAlternating = (X_ref k w).encode.1 :=
      (congrArg Prod.fst (hX_enc.trans henc₀)).trans (congrArg Prod.fst henc₁).symm
    have h2 : (X ω).label.scale = (X_ref k w).encode.2.1 :=
      (congrArg (fun c => c.2.1) (hX_enc.trans henc₀)).trans (congrArg (fun c => c.2.1) henc₁).symm
    have h3 : (X ω).label.multiplier = (X_ref k w).encode.2.2.1 :=
      (congrArg (fun c => c.2.2.1) (hX_enc.trans henc₀)).trans
        (congrArg (fun c => c.2.2.1) henc₁).symm
    have h4 : (X ω).point.1.val = (X_ref k w).encode.2.2.2.1 :=
      (congrArg (fun c => c.2.2.2.1) (hX_enc.trans henc₀)).trans
        (congrArg (fun c => c.2.2.2.1) henc₁).symm
    have h5 : (X ω).point.2 = (X_ref k w).encode.2.2.2.2.1 :=
      (congrArg (fun c => c.2.2.2.2.1) (hX_enc.trans henc₀)).trans
        (congrArg (fun c => c.2.2.2.2.1) henc₁).symm
    have h6 : (X ω).Y = matApp (scheduleShiftCocycle X₁.label.scale X₁.label.schedule k X₁.point)
        X₀.Y := congrArg (fun c => c.2.2.2.2.2.2) (hX_enc.trans henc₀)
    have h7 : (X_ref k w).encode.2.2.2.2.2.2 =
        matApp (scheduleShiftCocycle X₁.label.scale X₁.label.schedule k X₁.point) X₁.Y :=
      congrArg (fun c => c.2.2.2.2.2.2) henc₁
    have hY_rel : X₀.Y = c_E⁻¹ • X₁.Y := by
      rw [hmk.2.1, hmk1.2.1, hE_eq, det2_smul_left, smul_smul]
      congr 1
      change (limMult isLeft (W ω).1 *
          (c_E * det2 (S_sys.E_dir w) ((limSys D_plus D_minus hC).Y_dir (W ω))))⁻¹ =
        c_E⁻¹ * (limMult isLeft (W ω).1 *
          det2 (S_sys.E_dir w) ((limSys D_plus D_minus hC).Y_dir (W ω)))⁻¹
      rw [← mul_assoc, mul_comm _ c_E, mul_assoc, mul_inv]
    let Mk := scheduleShiftCocycle X₁.label.scale X₁.label.schedule k X₁.point
    have hY_norm : Real.log (norm2 (X ω).Y) = U ω + φ_ref k w := by
      dsimp only [φ_ref]
      rw [h6, h7, hY_rel]
      change Real.log (sl2Norm2 (sl2MatApp Mk (c_E⁻¹ • X₁.Y))) =
        U ω + Real.log (sl2Norm2 (sl2MatApp Mk X₁.Y))
      rw [sl2MatApp_smul, sl2Norm2_smul]
      have habs_c : |c_E⁻¹| = Real.exp (U ω) := by
        dsimp [c_E]
        simp only [mul_inv, abs_mul, abs_inv, hs_abs, inv_one, mul_one, Real.exp_neg, inv_inv,
          abs_of_pos (Real.exp_pos _)]
      have hsp := S_sys.pos_chi_splitting hw_os hχ_pos
      have hd1_ne : X₁.label.multiplier * det2 (S_sys.E_dir w) (S_sys.Y_dir w) ≠ 0 :=
        mul_ne_zero (limMult_ne_zero isLeft w.1) hsp.1
      have hMk_det : (Mk.det) ^ 2 = 1 := by rw [scheduleShiftCocycle_det_one, one_pow]
      have hMk_pos : 0 < sl2Norm2 (sl2MatApp Mk X₁.Y) := by
        rw [hmk1.2.1, sl2MatApp_smul, sl2Norm2_smul]
        exact mul_pos (abs_pos.mpr (inv_ne_zero hd1_ne))
          (lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one
            (sl2OpNorm_ge_one_of_det_sq_one hMk_det)))
            (sl2Norm2_matApp_ge_inv_of_unit hMk_det (S_sys.normSq2_Y_dir w)))
      rw [habs_c, Real.log_mul (Real.exp_pos _).ne' hMk_pos.ne', Real.log_exp]
    rwa [h1, h2, h3, h4, h5, hY_norm] at hmem
  have hBk_meas_and_zero : ∀ k : ℤ, MeasurableSet (Bk k) ∧
      ((limitingMeasure C).prod (volume : Measure ℝ)) (Bk k) = 0 := fun k => by
    have hm_Xref : Measurable fun w : LimitingState => (X_ref k w).encode :=
      measurableCrossingRV_shiftDate
        (measurableCrossingRV_mkLimitingCrossing hDp hDm hC isLeft
          measurable_id S_sys.measurable_E_dir) measurable_const
    have hm_n2 : Measurable (norm2 : ℝ × ℝ → ℝ) :=
      Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add
        (measurable_snd.pow_const 2))
    have hm_φ : Measurable (φ_ref k) :=
      Real.measurable_log.comp (hm_n2.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hm_Xref)))))))
    have hm_c : Measurable fun p : LimitingState × ℝ => (X_ref k p.1).encode :=
      hm_Xref.comp measurable_fst
    have hm_tup : Measurable fun p : LimitingState × ℝ =>
        let c := (X_ref k p.1).encode
        (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, p.2 + φ_ref k p.1) :=
      (measurable_fst.comp hm_c).prodMk
        ((measurable_fst.comp (measurable_snd.comp hm_c)).prodMk
          ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hm_c))).prodMk
            ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
              (measurable_snd.comp hm_c)))).prodMk
              ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
                (measurable_snd.comp (measurable_snd.comp hm_c))))).prodMk
                (measurable_snd.add (hm_φ.comp measurable_fst))))))
    have hm_Bk : MeasurableSet (Bk k) :=
      ((measurable_fst.comp measurable_fst)
        (MeasurableSingletonClass.measurableSet_singleton 0)).compl.inter (hN.preimage hm_tup)
    refine ⟨hm_Bk, ?_⟩
    let μ_s : Measure ℝ := (ENNReal.ofReal (2 * C))⁻¹ • ((volume : Measure ℝ).restrict (Ioo (-C) C))
    let μ_b : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)
    have hμ_b_prob : IsProbabilityMeasure μ_b := by
      refine ⟨?_⟩
      simp only [μ_b, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
        ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    have hμ_s_prob : IsProbabilityMeasure μ_s := by
      refine ⟨?_⟩
      simp only [μ_s, Measure.smul_apply, Measure.restrict_apply_univ,
        Real.volume_Ioo, sub_neg_eq_add, smul_eq_mul]
      rw [show C + C = 2 * C by ring]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top
    unfold limitingMeasure
    rw [Measure.prod_apply hm_Bk]
    have hinner : ∀ w : LimitingState, w.1 ≠ 0 →
        (volume : Measure ℝ) (Prod.mk w ⁻¹' Bk k) =
          (volume : Measure ℝ) { u : ℝ |
            let zk := scheduleShiftPoint (limScale D_plus D_minus w) (limSchedule γ w.1) k
              (limPointAt γ w.1 w)
            ((limSchedule γ w.1).isAlternating, limScale D_plus D_minus w, limMult isLeft w.1,
              zk.1.val, zk.2, u + φ_ref k w) ∈ N } := fun w hs0 => by
      congr 1; ext u
      have henc := shiftDate_encode k (mkLimitingCrossing hDp hDm hC isLeft w (S_sys.E_dir w))
      have hc1 := congrArg Prod.fst henc
      have hc2 := congrArg (fun c => c.2.1) henc
      have hc3 := congrArg (fun c => c.2.2.1) henc
      have hc4 := congrArg (fun c => c.2.2.2.1) henc
      have hc5 := congrArg (fun c => c.2.2.2.2.1) henc
      dsimp only [Bk, X_ref]
      simp only [mem_preimage, mem_ofPred_eq, hs0, ne_eq, not_false_eq_true, true_and,
        hc1, hc2, hc3, hc4, hc5]
      rfl
    rw [lintegral_prod _ (measurable_measure_prodMk_left hm_Bk).aemeasurable]
    refine (lintegral_eq_zero_iff
      (measurable_measure_prodMk_left hm_Bk).lintegral_prod_right').mpr
      (Eventually.of_forall fun s => ?_)
    dsimp only [Pi.zero_apply]
    by_cases hs0 : s = 0
    · refine (lintegral_eq_zero_iff ((measurable_measure_prodMk_left hm_Bk).comp
        (measurable_const.prodMk measurable_id))).mpr (Eventually.of_forall fun y => ?_)
      dsimp only [Pi.zero_apply]
      have hemp : Prod.mk (s, y) ⁻¹' Bk k = ∅ := by ext u; simp [Bk, hs0]
      simp [hemp]
    · by_cases hpos : 0 < s
      · have hm_sy : Measurable fun y : Bool × RadianTorus =>
            (volume : Measure ℝ) (Prod.mk (s, y) ⁻¹' Bk k) :=
          (measurable_measure_prodMk_left hm_Bk).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_prod (fun y : Bool × RadianTorus =>
          (volume : Measure ℝ) (Prod.mk (s, y) ⁻¹' Bk k)) hm_sy.aemeasurable]
        refine (lintegral_eq_zero_iff (measurable_of_finite _)).mpr
          (Eventually.of_forall fun sh => ?_)
        dsimp only [Pi.zero_apply]
        let A := limScale D_plus D_minus (s, sh, 0, 0)
        have hA_eq : ∀ qp : RadianTorus, limScale D_plus D_minus (s, sh, qp) = A := fun _ => rfl
        let f_pos (qp : RadianTorus) : Fin (limSchedule γ s).period × RadianTorus :=
          scheduleShiftPoint A (limSchedule γ s) k (limPointAt γ s (s, sh, qp))
        have hf_mp : MeasurePreserving f_pos radianArea (scheduleArea (limSchedule γ s)) :=
          (measurePreserving_scheduleShiftPoint A (limSchedule γ s) k).comp
            (measurePreserving_limPointAt_pos hpos sh)
        let S_pos : Set ((Fin (limSchedule γ s).period × RadianTorus) × ℝ) :=
          { q | (false, A, limMult isLeft s, q.1.1.val, q.1.2, q.2) ∈ N }
        have hS_meas : MeasurableSet S_pos :=
          hN.preimage (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
            (((measurable_of_finite Fin.val).comp (measurable_fst.comp measurable_fst)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))))
        have hsch_eq : limSchedule γ s = .constant := by simp [limSchedule, hpos]
        have hS_null : ((scheduleArea (limSchedule γ s)).prod (volume : Measure ℝ)) S_pos = 0 := by
          dsimp only [S_pos]; rw [hsch_eq]; exact hN_null false A (limMult isLeft s)
        have hm_φ_pos : Measurable fun qp : RadianTorus => φ_ref k (s, sh, qp) :=
          hm_φ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have hzero := prod_volume_shift_measure_zero hf_mp hm_φ_pos hS_meas hS_null
        have hpre_p : MeasurableSet
            { p : RadianTorus × ℝ | (f_pos p.1, p.2 + φ_ref k (s, sh, p.1)) ∈ S_pos } :=
          hS_meas.preimage ((hf_mp.measurable.comp measurable_fst).prodMk
            (measurable_snd.add (hm_φ_pos.comp measurable_fst)))
        rw [Measure.prod_apply hpre_p] at hzero
        refine Eq.trans (lintegral_congr fun qp => ?_) hzero
        rw [hinner (s, sh, qp) hs0]
        congr 1; ext u
        have hsch_b : (limSchedule γ s).isAlternating = false := by
          rw [hsch_eq]; rfl
        simp only [mem_preimage, mem_ofPred_eq, f_pos, S_pos, hA_eq qp, hsch_b]
      · let A := 2 * Real.pi * D_plus / |s|
        have hA_eq : ∀ y : Bool × RadianTorus, limScale D_plus D_minus (s, y.1, y.2) = A := by
          intro y; simp [limScale, hs0, hpos, A]
        let f_neg (y : Bool × RadianTorus) : Fin (limSchedule γ s).period × RadianTorus :=
          scheduleShiftPoint A (limSchedule γ s) k (limPointAt γ s (s, y.1, y.2))
        have hf_mp : MeasurePreserving f_neg (μ_b.prod radianArea)
            (scheduleArea (limSchedule γ s)) :=
          (measurePreserving_scheduleShiftPoint A (limSchedule γ s) k).comp
            (measurePreserving_limPointAt_nonpos hpos)
        let S_neg : Set ((Fin (limSchedule γ s).period × RadianTorus) × ℝ) :=
          { q | (true, A, limMult isLeft s, q.1.1.val, q.1.2, q.2) ∈ N }
        have hS_meas : MeasurableSet S_neg :=
          hN.preimage (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
            (((measurable_of_finite Fin.val).comp (measurable_fst.comp measurable_fst)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))))
        have hsch_eq : limSchedule γ s = .alternating (D_minus / D_plus) := by
          simp [limSchedule, hpos, γ]
        have hS_null : ((scheduleArea (limSchedule γ s)).prod (volume : Measure ℝ)) S_neg = 0 := by
          dsimp only [S_neg]; rw [hsch_eq]; exact hN_null true A (limMult isLeft s)
        have hm_φ_neg : Measurable fun y : Bool × RadianTorus => φ_ref k (s, y) :=
          hm_φ.comp (measurable_const.prodMk measurable_id)
        have hzero := prod_volume_shift_measure_zero hf_mp hm_φ_neg hS_meas hS_null
        have hpre_n : MeasurableSet
            { p : (Bool × RadianTorus) × ℝ | (f_neg p.1, p.2 + φ_ref k (s, p.1.1, p.1.2)) ∈ S_neg } :=
          hS_meas.preimage ((hf_mp.measurable.comp measurable_fst).prodMk
            (measurable_snd.add (hm_φ_neg.comp measurable_fst)))
        rw [Measure.prod_apply hpre_n] at hzero
        refine Eq.trans (lintegral_congr fun y => ?_) hzero
        rw [hinner (s, y.1, y.2) hs0]
        congr 1; ext u
        have hsch_b : (limSchedule γ s).isAlternating = true := by
          rw [hsch_eq]; rfl
        simp only [mem_preimage, mem_ofPred_eq, f_neg, S_neg, hA_eq y, hsch_b]
  have hWU_null : ∀ k : ℤ, π ((fun ω => (W ω, U ω)) ⁻¹' Bk k) = 0 := fun k => by
    rw [← Measure.map_apply (hW.prodMk hU) (hBk_meas_and_zero k).1]
    exact hAC (hBk_meas_and_zero k).2
  have hunion_null : π (⋃ k : ℤ, (fun ω => (W ω, U ω)) ⁻¹' Bk k) = 0 :=
    measure_iUnion_null hWU_null
  refine measure_mono_null ?_ (measure_union_null (ae_iff.mp hae_sub) hunion_null)
  intro ω hω
  by_cases hsub : ((X ω).label.schedule.isAlternating, (X ω).label.scale,
      (X ω).label.multiplier, (X ω).point.1.val, (X ω).point.2,
      Real.log (norm2 (X ω).Y)) ∈ N → ∃ k : ℤ, (W ω, U ω) ∈ Bk k
  · right
    obtain ⟨k, hmemk⟩ := hsub hω
    exact mem_iUnion.mpr ⟨k, hmemk⟩
  · left; exact hsub

end SmallParameterStandardMap.TwoPeak.R18
