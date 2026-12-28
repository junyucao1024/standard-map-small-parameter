module

public import SmallParameterStandardMap.Rigidity.R10.Step1b3_ClosingSaddle
public import SmallParameterStandardMap.Rigidity.R10.Step2_AnalyticIdentity
public import SmallParameterStandardMap.Rigidity.R08
public import SmallParameterStandardMap.Rigidity.R08.Step4b2b_FourPhaseOrientation
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

/-!
# Track 5 (`R10`, Stage 3): Two Transverse Families Return Obstruction

Combines:
- Stage 1 (`Step1a*`, `Step1b*`): Pesin blocks and the uniform hyperbolic closing lemma
  (`uniform_hyperbolic_closing`);
- Stage 2 (`Step2_AnalyticIdentity`): analytic identity propagation on connected components
  outside a countable union of null zero sets (`exists_nullBad_intertwining_components`);
- `R08` (`uniformSaddleData_part2_of_not_mem_D_exc_1`, `exists_point_avoiding_four_phases`,
  `fourPhase_intertwining_det_one`): two-scale saddle trace rigidity and 4-phase orientation
  rigidity `(fderiv ℝ Ψ p_lift).det = 1`.

Proves `twoTransverseFamiliesObstruction_core : TwoTransverseFamiliesObstructionProp`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R10

open MeasureTheory Filter Topology Set
open scoped ENNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08

/-! ### 1. Compact positive-area extraction inside a small lifted closed ball -/

private lemma continuous_radianLiftProj' : Continuous radianLiftProj :=
  (AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_fst |>.prodMk
    ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_snd)

private lemma scheduleArea_image_lift_pos_iff {d : SineSchedule} (i₀ : Fin d.period)
    {C : Set (ℝ × ℝ)} (hC_comp : IsCompact C) :
    0 < scheduleArea d ((fun u => (i₀, radianLiftProj u)) '' C) ↔
      0 < (volume : Measure (ℝ × ℝ)) C := by
  have hproj_cont := continuous_radianLiftProj'
  have hImg_comp : IsCompact (radianLiftProj '' C) := hC_comp.image hproj_cont
  have hProd_eq : (fun u => (i₀, radianLiftProj u)) '' C =
      ({i₀} : Set (Fin d.period)) ×ˢ (radianLiftProj '' C) := by
    ext ⟨i, x⟩; simp only [mem_image, mem_prod, mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, heq⟩
      exact ⟨(congrArg Prod.fst heq).symm, u, hu, congrArg Prod.snd heq⟩
    · rintro ⟨rfl, u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  have hArea_eq : scheduleArea d ((fun u => (i₀, radianLiftProj u)) '' C) =
      (d.period : ℝ≥0∞)⁻¹ * radianArea (radianLiftProj '' C) := by
    rw [hProd_eq]
    change (scheduleSheetMeasure d).prod radianArea (({i₀} : Set (Fin d.period)) ×ˢ (radianLiftProj '' C)) = _
    rw [Measure.prod_prod]
    congr 1
    simp [scheduleSheetMeasure]
  have hper_pos : (0 : ℝ≥0∞) < (d.period : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top d.period)
  constructor
  · intro hpos
    by_contra h0
    have hv0 : (volume : Measure (ℝ × ℝ)) C = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    exact hpos.ne' (scheduleArea_image_lift_zero_of_compact_volume_zero i₀ hC_comp hv0)
  · intro hvol_pos
    rw [hArea_eq]
    refine ENNReal.mul_pos hper_pos.ne' ?_
    intro hrad0
    have hv_can : (volume : Measure (ℝ × ℝ)) (R23.torusCanonLift '' (radianLiftProj '' C)) = 0 :=
      (R23.radianArea_eq_zero_iff_volume_lift hImg_comp.isClosed.measurableSet).mp hrad0
    have hsub : C ⊆ ⋃ k : ℤ × ℤ,
        (fun w : ℝ × ℝ => w + (2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ))) ''
          (R23.torusCanonLift '' (radianLiftProj '' C)) := by
      intro u huC
      have hpeq : radianLiftProj (R23.torusCanonLift (radianLiftProj u)) = radianLiftProj u :=
        R23.radianLiftProj_torusCanonLift (radianLiftProj u)
      have h1 := congrArg Prod.fst hpeq; have h2 := congrArg Prod.snd hpeq
      dsimp only [radianLiftProj] at h1 h2
      rw [QuotientAddGroup.eq] at h1 h2
      obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
      simp only [zsmul_eq_mul] at hk₁ hk₂
      refine mem_iUnion.mpr ⟨(k₁, k₂), R23.torusCanonLift (radianLiftProj u),
        ⟨radianLiftProj u, ⟨u, huC, rfl⟩, rfl⟩, ?_⟩
      ext
      · simp only [Prod.fst_add, radianLiftProj]; linarith
      · simp only [Prod.snd_add, radianLiftProj]; linarith
    have hvC : (volume : Measure (ℝ × ℝ)) C = 0 := by
      refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
      have hpre : (fun w : ℝ × ℝ => w + (2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ))) ''
            (R23.torusCanonLift '' (radianLiftProj '' C)) =
          (fun w : ℝ × ℝ => w + (-(2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ)))) ⁻¹'
            (R23.torusCanonLift '' (radianLiftProj '' C)) := by
        ext w; simp only [mem_image, mem_preimage]; constructor
        · rintro ⟨x, hx, rfl⟩
          have hc : x + (2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ)) +
              -(2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ)) = x := by abel
          rwa [hc]
        · intro hw; exact ⟨w + -(2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ)), hw, by abel⟩
      rw [hpre, measure_preimage_add_right volume _ _, hv_can]
    exact hvol_pos.ne' hvC

private lemma exists_compact_pos_area_subset_ball {d : SineSchedule} (i₀ : Fin d.period)
    {K₁ : Set (Fin d.period × RadianTorus)} (hK₁ : MeasurableSet K₁)
    (q : ℝ × ℝ) (r : ℝ)
    (hpos : 0 < scheduleArea d (K₁ ∩ (fun u => (i₀, radianLiftProj u)) '' Metric.closedBall q r)) :
    ∃ P : Set (Fin d.period × RadianTorus),
      IsCompact P ∧ P ⊆ K₁ ∩ (fun u => (i₀, radianLiftProj u)) '' Metric.closedBall q r ∧
      0 < scheduleArea d P := by
  have hproj_cont := continuous_radianLiftProj'
  have hmap_cont : Continuous (fun u : ℝ × ℝ => (i₀, radianLiftProj u)) :=
    continuous_const.prodMk hproj_cont
  let L : Set (ℝ × ℝ) := Metric.closedBall q r ∩ (fun u => (i₀, radianLiftProj u)) ⁻¹' K₁
  have hL_meas : MeasurableSet L :=
    Metric.isClosed_closedBall.measurableSet.inter (hK₁.preimage hmap_cont.measurable)
  have hL_fin : (volume : Measure (ℝ × ℝ)) L ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall q r).measure_lt_top.ne
      (measure_mono inter_subset_left)
  have hS_eq : K₁ ∩ (fun u => (i₀, radianLiftProj u)) '' Metric.closedBall q r =
      (fun u => (i₀, radianLiftProj u)) '' L := by
    ext z; simp only [L, mem_inter_iff, mem_image, mem_preimage]
    constructor
    · rintro ⟨hzK, u, huB, rfl⟩; exact ⟨u, ⟨huB, hzK⟩, rfl⟩
    · rintro ⟨u, ⟨huB, huK⟩, rfl⟩; exact ⟨huK, u, huB, rfl⟩
  have hL_vol_pos : 0 < (volume : Measure (ℝ × ℝ)) L := by
    by_contra h0
    have hv0 : (volume : Measure (ℝ × ℝ)) L = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hS_meas : MeasurableSet (K₁ ∩ (fun u => (i₀, radianLiftProj u)) '' Metric.closedBall q r) :=
      hK₁.inter ((isCompact_closedBall q r).image hmap_cont).isClosed.measurableSet
    let T : Set RadianTorus := { x | (i₀, x) ∈ K₁ ∩ (fun u => (i₀, radianLiftProj u)) '' Metric.closedBall q r }
    have hT_meas : MeasurableSet T :=
      hS_meas.preimage (continuous_const.prodMk continuous_id).measurable
    have hT_sub : R23.torusCanonLift '' T ⊆ ⋃ k : ℤ × ℤ,
        (fun u : ℝ × ℝ => u + (2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ))) '' L := by
      rintro w ⟨x, hxT, rfl⟩
      have hxS : (i₀, x) ∈ (fun u => (i₀, radianLiftProj u)) '' L := hS_eq ▸ hxT
      obtain ⟨u, huL, heq⟩ := hxS
      have hux : radianLiftProj u = x := congrArg Prod.snd heq
      have hpeq : radianLiftProj (R23.torusCanonLift x) = radianLiftProj u := by
        rw [R23.radianLiftProj_torusCanonLift, hux]
      have h1 := congrArg Prod.fst hpeq; have h2 := congrArg Prod.snd hpeq
      dsimp only [radianLiftProj] at h1 h2
      rw [QuotientAddGroup.eq] at h1 h2
      obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
      simp only [zsmul_eq_mul] at hk₁ hk₂
      refine mem_iUnion.mpr ⟨(-k₁, -k₂), u, huL, ?_⟩
      ext
      · simp only [Prod.fst_add, Int.cast_neg]; linarith
      · simp only [Prod.snd_add, Int.cast_neg]; linarith
    have hrad0 : radianArea T = 0 := by
      rw [R23.radianArea_eq_zero_iff_volume_lift hT_meas]
      refine measure_mono_null hT_sub (measure_iUnion_null fun k => ?_)
      have hpre : (fun u : ℝ × ℝ => u + (2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ))) '' L =
          (fun u : ℝ × ℝ => u + (-(2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ)))) ⁻¹' L := by
        ext w; simp only [mem_image, mem_preimage]; constructor
        · rintro ⟨x, hx, rfl⟩
          have hc : x + (2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ)) +
              -(2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ)) = x := by abel
          rwa [hc]
        · intro hw; exact ⟨w + -(2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ)), hw, by abel⟩
      rw [hpre, measure_preimage_add_right volume _ _, hv0]
    have hProd : K₁ ∩ (fun u => (i₀, radianLiftProj u)) '' Metric.closedBall q r =
        ({i₀} : Set (Fin d.period)) ×ˢ T := by
      ext ⟨i, x⟩; simp only [T, mem_prod, mem_singleton_iff, mem_ofPred_eq]
      constructor
      · intro h
        have hi : i = i₀ := by
          obtain ⟨_, u, _, heq⟩ := h; exact (congrArg Prod.fst heq).symm
        subst hi; exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩; exact h
    have harea0 : scheduleArea d (K₁ ∩ (fun u => (i₀, radianLiftProj u)) '' Metric.closedBall q r) = 0 := by
      rw [hProd]
      change (scheduleSheetMeasure d).prod radianArea (({i₀} : Set (Fin d.period)) ×ˢ T) = 0
      rw [Measure.prod_prod, hrad0, mul_zero]
    exact hpos.ne' harea0
  obtain ⟨C, hCL, hC_comp, hC_lt⟩ :=
    hL_meas.exists_isCompact_sdiff_lt hL_fin hL_vol_pos.ne'
  have hC_vol_pos : 0 < (volume : Measure (ℝ × ℝ)) C := by
    by_contra h0
    have hvC : (volume : Measure (ℝ × ℝ)) C = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hdiff : (volume : Measure (ℝ × ℝ)) (L \ C) = (volume : Measure (ℝ × ℝ)) L := by
      rw [measure_sdiff hCL hC_comp.isClosed.measurableSet.nullMeasurableSet (by simp [hvC]), hvC, tsub_zero]
    rw [hdiff] at hC_lt
    exact lt_irrefl _ hC_lt
  refine ⟨(fun u => (i₀, radianLiftProj u)) '' C, hC_comp.image hmap_cont, ?_, ?_⟩
  · rw [hS_eq]; exact image_mono hCL
  · exact (scheduleArea_image_lift_pos_iff i₀ hC_comp).mpr hC_vol_pos

/-! ### 2. Periodic return & trace equality from local intertwining germ -/

private lemma intertwining_saddle_trace_eq {A B : ℝ} {d d' : SineSchedule}
    {i₀ : Fin d.period} {j₀ : Fin d'.period} {p_lift : ℝ × ℝ} {n m : ℕ}
    (hdvd_n : d.period ∣ n) (hdvd_m : d'.period ∣ m)
    {k_q k_p c_q c_p : ℤ}
    (hper : scheduleLiftIter A d i₀.val n p_lift =
      (p_lift.1 + 2 * Real.pi * k_q, p_lift.2 + 2 * Real.pi * k_p))
    {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ_an : AnalyticAt ℝ Ψ p_lift)
    (hΨ_det : (fderiv ℝ Ψ p_lift).det ≠ 0)
    (hinter : ∀ᶠ x in 𝓝 p_lift,
      Ψ (scheduleLiftIter A d i₀.val n x - (2 * Real.pi * k_q, 2 * Real.pi * k_p)) =
        scheduleLiftIter B d' j₀.val m (Ψ x) - (2 * Real.pi * c_q, 2 * Real.pi * c_p)) :
    let p : Fin d.period × RadianTorus := (i₀, radianLiftProj p_lift)
    let w : Fin d'.period × RadianTorus := (j₀, radianLiftProj (Ψ p_lift))
    (scheduleMap A d)^[n] p = p ∧
    (scheduleMap B d')^[m] w = w ∧
    (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p n).trace =
      (cocycleProdGen (scheduleMap B d') (scheduleDerivMat B d') w m).trace := by
  intro p w
  let H1 : ℝ × ℝ → ℝ × ℝ := fun u =>
    scheduleLiftIter A d i₀.val n u - (2 * Real.pi * k_q, 2 * Real.pi * k_p)
  let H2 : ℝ × ℝ → ℝ × ℝ := fun v =>
    scheduleLiftIter B d' j₀.val m v - (2 * Real.pi * c_q, 2 * Real.pi * c_p)
  have hH1_fix : H1 p_lift = p_lift := by dsimp only [H1]; rw [hper]; ext <;> simp
  have hH2_fix : H2 (Ψ p_lift) = Ψ p_lift := by
    have h0 : Ψ (H1 p_lift) = H2 (Ψ p_lift) := hinter.self_of_nhds
    rw [hH1_fix] at h0; exact h0.symm
  have hper_w : scheduleLiftIter B d' j₀.val m (Ψ p_lift) =
      ((Ψ p_lift).1 + 2 * Real.pi * c_q, (Ψ p_lift).2 + 2 * Real.pi * c_p) := by
    ext
    · have := congrArg Prod.fst hH2_fix; dsimp only [H2, Prod.fst_sub] at this; linarith
    · have := congrArg Prod.snd hH2_fix; dsimp only [H2, Prod.snd_sub] at this; linarith
  have hrad_shift : ∀ (x : ℝ) (k : ℤ), ((x + 2 * Real.pi * (k : ℝ) : ℝ) : RadianCircle) = (x : RadianCircle) :=
    fun x k => by
      rw [QuotientAddGroup.eq]; refine ⟨-k, ?_⟩; simp only [zsmul_eq_mul, Int.cast_neg]; ring
  have hp_per : (scheduleMap A d)^[n] p = p := by
    rw [scheduleMap_iterate_proj]
    refine Prod.ext (Fin.ext ?_) ?_
    · obtain ⟨q, hq⟩ := hdvd_n; dsimp only; rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i₀.isLt]
    · rw [hper]; exact Prod.ext (hrad_shift p_lift.1 k_q) (hrad_shift p_lift.2 k_p)
  have hw_per : (scheduleMap B d')^[m] w = w := by
    rw [scheduleMap_iterate_proj]
    refine Prod.ext (Fin.ext ?_) ?_
    · obtain ⟨q, hq⟩ := hdvd_m; dsimp only; rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₀.isLt]
    · rw [hper_w]; exact Prod.ext (hrad_shift (Ψ p_lift).1 c_q) (hrad_shift (Ψ p_lift).2 c_p)
  have hH1_fd : HasFDerivAt H1 (matAppCLM (scheduleLiftDerivIter A d i₀.val n p_lift)) p_lift := by
    simpa [H1] using (scheduleLiftIter_hasFDerivAt A d i₀.val n p_lift).sub_const
      (2 * Real.pi * k_q, 2 * Real.pi * k_p)
  have hH2_fd : HasFDerivAt H2 (matAppCLM (scheduleLiftDerivIter B d' j₀.val m (Ψ p_lift))) (Ψ p_lift) := by
    simpa [H2] using (scheduleLiftIter_hasFDerivAt B d' j₀.val m (Ψ p_lift)).sub_const
      (2 * Real.pi * c_q, 2 * Real.pi * c_p)
  have hfd_eq : (fderiv ℝ Ψ p_lift).comp (matAppCLM (scheduleLiftDerivIter A d i₀.val n p_lift)) =
      (matAppCLM (scheduleLiftDerivIter B d' j₀.val m (Ψ p_lift))).comp (fderiv ℝ Ψ p_lift) := by
    have hL : HasFDerivAt (fun u => Ψ (H1 u))
        ((fderiv ℝ Ψ p_lift).comp (matAppCLM (scheduleLiftDerivIter A d i₀.val n p_lift))) p_lift :=
      (by rw [hH1_fix]; exact hΨ_an.differentiableAt.hasFDerivAt : HasFDerivAt Ψ _ (H1 p_lift)).comp p_lift hH1_fd
    have hR : HasFDerivAt (fun u => H2 (Ψ u))
        ((matAppCLM (scheduleLiftDerivIter B d' j₀.val m (Ψ p_lift))).comp (fderiv ℝ Ψ p_lift)) p_lift :=
      hH2_fd.comp p_lift hΨ_an.differentiableAt.hasFDerivAt
    exact (hL.congr_of_eventuallyEq (hinter.mono fun _ hu => hu.symm)).unique hR
  let LΨ := fderiv ℝ Ψ p_lift
  let MΨ : Matrix (Fin 2) (Fin 2) ℝ := !![(LΨ (1, 0)).1, (LΨ (0, 1)).1; (LΨ (1, 0)).2, (LΨ (0, 1)).2]
  have hLΨ_eq : ∀ v : ℝ × ℝ, LΨ v = matApp MΨ v := fun v => by
    have hv : v = v.1 • ((1 : ℝ), 0) + v.2 • (0, (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]; ext <;> simp [MΨ, matApp] <;> ring
  have hMΨ_det : MΨ.det = (fderiv ℝ Ψ p_lift).det :=
    (linearMap_det_eq_matrix_det LΨ.toLinearMap MΨ hLΨ_eq).symm
  have hMΨ_conj : MΨ * scheduleLiftDerivIter A d i₀.val n p_lift =
      scheduleLiftDerivIter B d' j₀.val m (Ψ p_lift) * MΨ := by
    have happ : ∀ v : ℝ × ℝ,
        matApp (MΨ * scheduleLiftDerivIter A d i₀.val n p_lift) v =
        matApp (scheduleLiftDerivIter B d' j₀.val m (Ψ p_lift) * MΨ) v := fun v => by
      have h := congrArg (fun g : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => g v) hfd_eq
      change LΨ (matApp (scheduleLiftDerivIter A d i₀.val n p_lift) v) =
        matApp (scheduleLiftDerivIter B d' j₀.val m (Ψ p_lift)) (LΨ v) at h
      rw [hLΨ_eq, hLΨ_eq, ← matApp_mul_eq, ← matApp_mul_eq] at h
      exact h
    ext i j
    have h1 := happ (1, 0); have h2 := happ (0, 1)
    fin_cases i <;> fin_cases j
    · simpa [matApp] using congrArg Prod.fst h1
    · simpa [matApp] using congrArg Prod.fst h2
    · simpa [matApp] using congrArg Prod.snd h1
    · simpa [matApp] using congrArg Prod.snd h2
  refine ⟨hp_per, hw_per, ?_⟩
  rw [cocycleProdGen_eq_scheduleLiftDerivIter A d i₀ p_lift n,
    cocycleProdGen_eq_scheduleLiftDerivIter B d' j₀ (Ψ p_lift) m]
  have hu : IsUnit MΨ.det := isUnit_iff_ne_zero.mpr (hMΨ_det.symm ▸ hΨ_det)
  have hsim : scheduleLiftDerivIter B d' j₀.val m (Ψ p_lift) =
      MΨ * scheduleLiftDerivIter A d i₀.val n p_lift * MΨ⁻¹ := by
    calc scheduleLiftDerivIter B d' j₀.val m (Ψ p_lift)
        = (scheduleLiftDerivIter B d' j₀.val m (Ψ p_lift) * MΨ) * MΨ⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv MΨ hu, Matrix.mul_one]
      _ = MΨ * scheduleLiftDerivIter A d i₀.val n p_lift * MΨ⁻¹ := by rw [← hMΨ_conj]
  rw [hsim, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul MΨ hu, Matrix.one_mul]

/-! ### 3. Main Theorem `R10` (`TwoTransverseFamiliesObstructionProp`) -/

private lemma period_dvd_of_iterate_fst_eq {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {n : ℕ}
    (hfst : ((scheduleMap A d)^[n] z).1 = z.1) : d.period ∣ n := by
  have h1 : ∀ (k : ℕ) (w : Fin d.period × RadianTorus),
      ((scheduleMap A d)^[k] w).1.val = (w.1.val + k) % d.period := fun k w => by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt w.1.isLt]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change (((scheduleMap A d)^[k] w).1.val + 1) % d.period = (w.1.val + (k + 1)) % d.period
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]
  have h1z := h1 n z
  rw [hfst] at h1z
  have hmod : (z.1.val + n) % d.period = z.1.val % d.period := by
    rw [← h1z, Nat.mod_eq_of_lt z.1.isLt]
  have h0 : n % d.period = 0 := by
    have hadd := Nat.add_mod z.1.val n d.period
    rw [hmod, Nat.mod_eq_of_lt z.1.isLt] at hadd
    have hlt1 : z.1.val < d.period := z.1.isLt
    have hlt2 : n % d.period < d.period := Nat.mod_lt n d.period_pos
    rcases lt_or_ge (z.1.val + n % d.period) d.period with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hadd; omega
    · have hsub : (z.1.val + n % d.period) % d.period = z.1.val + n % d.period - d.period := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hadd; omega
  exact Nat.dvd_of_mod_eq_zero h0

theorem twoTransverseFamiliesObstruction_core : TwoTransverseFamiliesObstructionProp := by
  intro γ hγ
  refine ⟨D_exc_R08 γ hγ, D_exc_R08_countable hγ, D_exc_R08_subset_Ioi hγ, ?_⟩
  intro d d' hd hd' A B d₁ d₂ hA hA_not hB hd₁ hd₂ E Θ _hE_comp _hE_pos hE_reg hret hchart
  obtain ⟨i₀, j₀, U, P₀, Ψ, hU_open, _hU_ne, hU_inj, hP₀_meas, hP₀_sub, hP₀_pos, hΨ_an, hP₀_lift, hΨ_det⟩ := hchart
  have hnot1 : A ∉ D_exc_1_R08 γ hγ := not_mem_D_exc_1_of_not_mem_D_exc_R08 hγ hA hA_not
  have hd_pos : ∀ k, 0 < d.entry k := schedule_entry_pos_of_mem hγ hd
  have hP₀_reg : P₀ ⊆ scheduleRegSet A d := fun z hz => hE_reg z (hP₀_sub hz)
  obtain ⟨χ₀, C, hχ₀, hC, hK_pos⟩ := exists_pesinBlock_pos_area hP₀_pos hP₀_reg
  let K : Set (Fin d.period × RadianTorus) := P₀ ∩ PesinBlock A d χ₀ (χ₀ / 40) C
  have hK_meas : MeasurableSet K :=
    hP₀_meas.inter (isCompact_pesinBlock A d χ₀ (χ₀ / 40) C).isClosed.measurableSet
  obtain ⟨η₀, ρ₁, C_close, N₀, hη₀, hρ₁, hCclose, _hN₀, hclose⟩ :=
    uniform_hyperbolic_closing (A := A) (d := d) hχ₀ hC
  obtain ⟨NullBad, hNullBad, hInter_comp⟩ :=
    exists_nullBad_intertwining_components (A := A) (B := B) (d := d) (d' := d')
      (i₀ := i₀) (j₀ := j₀) hU_open hΨ_an
  -- Define the set `S_sad_lift ⊆ U` of locally-intertwining saddle periodic points
  let S_sad_lift : Set (ℝ × ℝ) :=
    { p_lift ∈ U |
      ∃ (n m : ℕ) (k_q k_p c_q c_p : ℤ),
        0 < n ∧ 0 < m ∧ d.period ∣ n ∧ d'.period ∣ m ∧
        scheduleLiftIter A d i₀.val n p_lift =
          (p_lift.1 + 2 * Real.pi * k_q, p_lift.2 + 2 * Real.pi * k_p) ∧
        2 < |(scheduleLiftDerivIter A d i₀.val n p_lift).trace| ∧
        ∀ᶠ x in 𝓝 p_lift,
          Ψ (scheduleLiftIter A d i₀.val n x - (2 * Real.pi * k_q, 2 * Real.pi * k_p)) =
            scheduleLiftIter B d' j₀.val m (Ψ x) - (2 * Real.pi * c_q, 2 * Real.pi * c_p) }
  let S_sad : Set (Fin d.period × RadianTorus) := (fun p => (i₀, radianLiftProj p)) '' S_sad_lift
  have hproj_cont := continuous_radianLiftProj'
  have hmap_cont : Continuous (fun u : ℝ × ℝ => (i₀, radianLiftProj u)) :=
    continuous_const.prodMk hproj_cont
  -- Step 1: Prove `0 < scheduleArea d (closure S_sad)` by contradiction
  have hS_pos : 0 < scheduleArea d (closure S_sad) := by
    by_contra h0
    have hcl0 : scheduleArea d (closure S_sad) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    let K₁ : Set (Fin d.period × RadianTorus) := K \ closure S_sad
    have hK₁_meas : MeasurableSet K₁ := hK_meas.diff isClosed_closure.measurableSet
    have hK₁_pos : 0 < scheduleArea d K₁ := by
      have hK_le : scheduleArea d K ≤ scheduleArea d (K ∩ closure S_sad) + scheduleArea d K₁ := by
        calc scheduleArea d K = scheduleArea d ((K ∩ closure S_sad) ∪ K₁) := by
              congr 1; ext z; simp only [K₁, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
          _ ≤ scheduleArea d (K ∩ closure S_sad) + scheduleArea d K₁ := measure_union_le _ _
      have hzero : scheduleArea d (K ∩ closure S_sad) = 0 :=
        measure_mono_null inter_subset_right hcl0
      rw [hzero, zero_add] at hK_le
      exact lt_of_lt_of_le hK_pos hK_le
    -- Countable cover of `K₁` by small rational balls with uniform frame closeness & margin in `U ∩ (closure S_sad)ᶜ`
    let ValidIdx : Set ((ℚ × ℚ) × ℚ) :=
      { t |
        let q : ℝ × ℝ := ((t.1.1 : ℝ), (t.1.2 : ℝ))
        let r : ℝ := (t.2 : ℝ)
        let R_big : ℝ := (4 * C_close + 2) * r
        0 < r ∧ 4 * r ≤ ρ₁ ∧
        Metric.ball q R_big ⊆ U ∧
        (fun x => (i₀, radianLiftProj x)) '' Metric.ball q R_big ⊆ (closure S_sad)ᶜ ∧
        ∃ E_ref : ℝ × ℝ,
          ∀ w ∈ ((fun x => (i₀, radianLiftProj x)) '' Metric.closedBall q r) ∩
              PesinBlock A d χ₀ (χ₀ / 40) C,
            ∃ E_w Y_w : ℝ × ℝ,
              (w, E_w, Y_w) ∈ PesinTuple A d χ₀ (χ₀ / 40) C ∧ norm2 (E_w - E_ref) < η₀ / 2 }
    have hcov : K₁ ⊆ ⋃ t : ValidIdx,
        K₁ ∩ (fun x => (i₀, radianLiftProj x)) ''
          Metric.closedBall (((t.1.1.1 : ℝ), (t.1.1.2 : ℝ))) (t.1.2 : ℝ) := by
      intro z hzK₁
      have hzP₀ : z ∈ P₀ := hzK₁.1.1
      have hzPes : z ∈ PesinBlock A d χ₀ (χ₀ / 40) C := hzK₁.1.2
      have hzNot : z ∈ (closure S_sad)ᶜ := hzK₁.2
      obtain ⟨hz_i, u, huU, hu_proj, _⟩ := hP₀_lift z hzP₀
      obtain ⟨⟨z', E_z, Y_z⟩, htz, hz'_eq⟩ := hzPes
      dsimp only at hz'_eq; subst z'
      obtain ⟨V_z, hVz_open, hzVz, hVz_frame⟩ :=
        pesinTuple_frame_nhds (by positivity : 0 < χ₀ / 40) (by linarith only [hχ₀])
          (lt_of_lt_of_le zero_lt_one hC) htz (half_pos hη₀)
      let W_u : Set (ℝ × ℝ) := U ∩ (fun x => (i₀, radianLiftProj x)) ⁻¹' (V_z ∩ (closure S_sad)ᶜ)
      have hWu_open : IsOpen W_u :=
        hU_open.inter ((hVz_open.inter isClosed_closure.isOpen_compl).preimage hmap_cont)
      have huWu : u ∈ W_u := ⟨huU, by
        have hz_eq : (i₀, radianLiftProj u) = z := Prod.ext hz_i.symm hu_proj
        rw [mem_preimage, hz_eq]; exact ⟨hzVz, hzNot⟩⟩
      obtain ⟨δ, hδ, hball_u⟩ := Metric.isOpen_iff.mp hWu_open u huWu
      obtain ⟨r_q, hr_pos, hr_lt⟩ := exists_rat_btwn
        (show (0 : ℝ) < min (ρ₁ / 4) (δ / (4 * C_close + 3)) by positivity)
      have hr_ρ : 4 * (r_q : ℝ) ≤ ρ₁ := by
        have := hr_lt.le.trans (min_le_left _ _); linarith
      have hr_δ : (4 * C_close + 3) * (r_q : ℝ) < δ := by
        have h1 : (r_q : ℝ) < δ / (4 * C_close + 3) := hr_lt.trans_le (min_le_right _ _)
        have hpos3 : (0 : ℝ) < 4 * C_close + 3 := by positivity
        calc (4 * C_close + 3) * (r_q : ℝ) < (4 * C_close + 3) * (δ / (4 * C_close + 3)) :=
              mul_lt_mul_of_pos_left h1 hpos3
          _ = δ := mul_div_cancel₀ δ hpos3.ne'
      obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (show u.1 - (r_q : ℝ) < u.1 by linarith)
      obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (show u.2 - (r_q : ℝ) < u.2 by linarith)
      set q : ℝ × ℝ := ((q₁ : ℝ), (q₂ : ℝ))
      have hdist_uq : dist u q < (r_q : ℝ) := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
        exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      have hsub_Wu : Metric.ball q ((4 * C_close + 2) * (r_q : ℝ)) ⊆ W_u := fun x hx => by
        refine hball_u ?_
        rw [Metric.mem_ball] at hx ⊢
        have htri := dist_triangle x q u
        rw [dist_comm u q] at hdist_uq
        linarith
      have hvalid : ((q₁, q₂), r_q) ∈ ValidIdx := by
        refine ⟨hr_pos, hr_ρ, hsub_Wu.trans inter_subset_left, ?_, E_z, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩; exact (hsub_Wu hx).2.2
        · rintro w ⟨⟨x, hxB, rfl⟩, hwPes⟩
          have hxBig : x ∈ Metric.ball q ((4 * C_close + 2) * (r_q : ℝ)) := by
            rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hxB
            nlinarith [hr_pos, hCclose]
          obtain ⟨E_w, Y_w, htw, hEw, _⟩ := hVz_frame (i₀, radianLiftProj x) ⟨hwPes, (hsub_Wu hxBig).2.1⟩
          exact ⟨E_w, Y_w, htw, hEw⟩
      refine mem_iUnion.mpr ⟨⟨((q₁, q₂), r_q), hvalid⟩, hzK₁, u, Metric.mem_closedBall.mpr hdist_uq.le, ?_⟩
      exact Prod.ext hz_i.symm hu_proj
    have hex_idx : ∃ t : ValidIdx,
        0 < scheduleArea d (K₁ ∩ (fun x => (i₀, radianLiftProj x)) ''
          Metric.closedBall (((t.1.1.1 : ℝ), (t.1.1.2 : ℝ))) (t.1.2 : ℝ)) := by
      by_contra hall; push Not at hall
      have h0' : scheduleArea d K₁ = 0 :=
        measure_mono_null hcov (measure_iUnion_null fun t => nonpos_iff_eq_zero.mp (hall t))
      exact hK₁_pos.ne' h0'
    obtain ⟨⟨⟨⟨q₁, q₂⟩, r_q⟩, hr_pos, hr_ρ, hBig_U, hBig_compl, E_ref, hframe⟩, hSq_pos⟩ := hex_idx
    set q : ℝ × ℝ := ((q₁ : ℝ), (q₂ : ℝ))
    set r : ℝ := (r_q : ℝ)
    set R_big : ℝ := (4 * C_close + 2) * r
    obtain ⟨P, hP_comp, hP_sub_Sq, hP_pos⟩ :=
      exists_compact_pos_area_subset_ball i₀ hK₁_meas q r hSq_pos
    have hP_sub_E : P ⊆ E := fun z hz => hP₀_sub (hP_sub_Sq hz).1.1.1
    have hae_ret := hret P hP_comp hP_sub_E hP_pos
    have hae_good : ∀ᵐ z ∂(scheduleArea d).restrict P,
        z ∈ P ∧ z ∉ NullBad ∧
        ∀ N : ℕ, ∃ n m : ℕ, N ≤ n ∧ 0 < n ∧ 0 < m ∧
          (scheduleMap A d)^[n] z ∈ P ∧
          Θ ((scheduleMap A d)^[n] z) = (scheduleMap B d')^[m] (Θ z) := by
      have hae_P : ∀ᵐ z ∂(scheduleArea d).restrict P, z ∈ P :=
        ae_restrict_mem hP_comp.isClosed.measurableSet
      have hae_notBad : ∀ᵐ z ∂(scheduleArea d).restrict P, z ∉ NullBad := by
        rw [ae_iff]; simp only [Classical.not_not]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hNullBad) bot_le
      exact hae_P.and (hae_notBad.and hae_ret)
    have hrest_ne : ((scheduleArea d).restrict P) ≠ 0 := by
      intro h0'; have := congrArg (fun μ : Measure _ => μ univ) h0'
      rw [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at this
      exact hP_pos.ne' this
    have : (ae ((scheduleArea d).restrict P)).NeBot := ae_neBot.mpr hrest_ne
    obtain ⟨z, hzP, hz_notBad, hz_ret⟩ := hae_good.exists
    obtain ⟨n, m, hn_ge, hn_pos, hm_pos, hFnzP, hΘ_eq⟩ := hz_ret N₀
    -- Lifts `u, v ∈ closedBall q r ⊆ U` for `z` and `F^n z`
    obtain ⟨u, huB, huz_eq⟩ := (hP_sub_Sq hzP).2
    obtain ⟨v, hvB, hvz_eq⟩ := (hP_sub_Sq hFnzP).2
    dsimp only at huz_eq hvz_eq
    have hball_sub_big : Metric.closedBall q r ⊆ Metric.ball q R_big := fun x hx => by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx
      dsimp only [R_big]; nlinarith [hr_pos, hCclose]
    have huU : u ∈ U := hBig_U (hball_sub_big huB)
    have hvU : v ∈ U := hBig_U (hball_sub_big hvB)
    have hΘ_u : Θ z = (j₀, radianLiftProj (Ψ u)) := by
      obtain ⟨_, u', hu'U, hu'p, hΘu'⟩ := hP₀_lift z (hP_sub_Sq hzP).1.1.1
      have hu_eq : u' = u := hU_inj hu'U huU (hu'p.trans (congrArg Prod.snd huz_eq).symm)
      rw [hΘu', hu_eq]
    have hΘ_v : Θ ((scheduleMap A d)^[n] z) = (j₀, radianLiftProj (Ψ v)) := by
      obtain ⟨_, v', hv'U, hv'p, hΘv'⟩ := hP₀_lift ((scheduleMap A d)^[n] z) (hP_sub_Sq hFnzP).1.1.1
      have hv_eq : v' = v := hU_inj hv'U hvU (hv'p.trans (congrArg Prod.snd hvz_eq).symm)
      rw [hΘv', hv_eq]
    have hdvd_n : d.period ∣ n := period_dvd_of_iterate_fst_eq (by
      have h1 : z.1 = i₀ := (congrArg Prod.fst huz_eq).symm
      have h2 : ((scheduleMap A d)^[n] z).1 = i₀ := (congrArg Prod.fst hvz_eq).symm
      rw [h1, h2])
    have hdvd_m : d'.period ∣ m := period_dvd_of_iterate_fst_eq (by
      have h1 : (Θ z).1 = j₀ := congrArg Prod.fst hΘ_u
      have h2 : ((scheduleMap B d')^[m] (Θ z)).1 = j₀ := by
        rw [← hΘ_eq]; exact congrArg Prod.fst hΘ_v
      rw [h1, h2])
    -- Integer shifts `(k_q, k_p)` and `(c_q, c_p)`
    have hFn_proj : radianLiftProj (scheduleLiftIter A d i₀.val n u) = radianLiftProj v := by
      have hp := scheduleLiftIter_proj A d i₀ n u
      rw [huz_eq, ← hvz_eq] at hp
      exact (congrArg Prod.snd hp).symm
    have hk_ex : ∃ k_q k_p : ℤ,
        scheduleLiftIter A d i₀.val n u = v + (2 * Real.pi * k_q, 2 * Real.pi * k_p) := by
      have h1 := congrArg Prod.fst hFn_proj; have h2 := congrArg Prod.snd hFn_proj
      dsimp only [radianLiftProj] at h1 h2
      rw [QuotientAddGroup.eq] at h1 h2
      obtain ⟨k_q, hk_q⟩ := h1; obtain ⟨k_p, hk_p⟩ := h2
      simp only [zsmul_eq_mul] at hk_q hk_p
      exact ⟨-k_q, -k_p, by ext <;> simp only [Prod.fst_add, Prod.snd_add, Int.cast_neg] <;> linarith⟩
    obtain ⟨k_q, k_p, hk_eq⟩ := hk_ex
    have hGm_proj : radianLiftProj (scheduleLiftIter B d' j₀.val m (Ψ u)) = radianLiftProj (Ψ v) := by
      have hp := scheduleLiftIter_proj B d' j₀ m (Ψ u)
      rw [← hΘ_u, ← hΘ_eq, hΘ_v] at hp
      exact (congrArg Prod.snd hp).symm
    have hc_ex : ∃ c_q c_p : ℤ,
        Ψ v = scheduleLiftIter B d' j₀.val m (Ψ u) - (2 * Real.pi * c_q, 2 * Real.pi * c_p) := by
      have h1 := congrArg Prod.fst hGm_proj; have h2 := congrArg Prod.snd hGm_proj
      dsimp only [radianLiftProj] at h1 h2
      rw [QuotientAddGroup.eq] at h1 h2
      obtain ⟨c_q, hc_q⟩ := h1; obtain ⟨c_p, hc_p⟩ := h2
      simp only [zsmul_eq_mul] at hc_q hc_p
      exact ⟨-c_q, -c_p, by ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_neg] <;> linarith⟩
    obtain ⟨c_q, c_p, hc_eq⟩ := hc_ex
    -- Frame closeness & shift norm bound for `uniform_hyperbolic_closing`
    obtain ⟨E₀, Y₀, h0_pes, hE₀_ref⟩ := hframe z ⟨⟨u, huB, huz_eq⟩, (hP_sub_Sq hzP).1.1.2⟩
    obtain ⟨E_n, Y_n, hn_pes, hEn_ref⟩ := hframe ((scheduleMap A d)^[n] z)
      ⟨⟨v, hvB, hvz_eq⟩, (hP_sub_Sq hFnzP).1.1.2⟩
    have hEn_close : norm2 (E_n - E₀) ≤ η₀ := by
      have hrew : E_n - E₀ = (E_n - E_ref) + -(E₀ - E_ref) := by abel
      rw [hrew]
      have hneg : norm2 (-(E₀ - E_ref)) = norm2 (E₀ - E_ref) := by
        simpa using norm2_smul' (-1 : ℝ) (E₀ - E_ref)
      calc norm2 ((E_n - E_ref) + -(E₀ - E_ref))
          ≤ norm2 (E_n - E_ref) + norm2 (-(E₀ - E_ref)) := norm2_add_le' _ _
        _ = norm2 (E_n - E_ref) + norm2 (E₀ - E_ref) := by rw [hneg]
        _ ≤ η₀ := by linarith
    set Δ : ℝ × ℝ := scheduleLiftIter A d i₀.val n u - (2 * Real.pi * k_q, 2 * Real.pi * k_p) - u
    have hΔ_eq : Δ = v - u := by dsimp only [Δ]; rw [hk_eq]; ext <;> simp
    have hΔ_le : norm2 Δ ≤ 4 * r := by
      rw [hΔ_eq]
      have hdu : dist u q ≤ r := Metric.mem_closedBall.mp huB
      have hdv : dist v q ≤ r := Metric.mem_closedBall.mp hvB
      have hdist_vu : dist v u ≤ 2 * r := by
        have ht := dist_triangle v q u
        rw [dist_comm q u] at ht
        linarith only [ht, hdu, hdv]
      have hnorm_vu : ‖v - u‖ ≤ 2 * r := by rwa [← dist_eq_norm]
      have h1 : |(v - u).1| ≤ 2 * r := (Real.norm_eq_abs _ ▸ norm_fst_le (v - u)).trans hnorm_vu
      have h2 : |(v - u).2| ≤ 2 * r := (Real.norm_eq_abs _ ▸ norm_snd_le (v - u)).trans hnorm_vu
      have hs1 : (v - u).1 ^ 2 ≤ (2 * r) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hs2 : (v - u).2 ^ 2 ≤ (2 * r) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      unfold norm2 normSq2
      exact (Real.sqrt_le_sqrt (by nlinarith [hr_pos])).trans_eq (Real.sqrt_sq (by linarith))
    have h0_pes' : ((i₀, radianLiftProj u), E₀, Y₀) ∈ PesinTuple A d χ₀ (χ₀ / 40) C := by
      rwa [huz_eq]
    have hn_pes' : ((scheduleMap A d)^[n] (i₀, radianLiftProj u), E_n, Y_n) ∈ PesinTuple A d χ₀ (χ₀ / 40) C := by
      rwa [huz_eq]
    obtain ⟨p_lift, γ_path, hp_per, _, hγ_cont, hγ0, hγ1, hγ_bd, htr_gt⟩ :=
      hclose hn_ge h0_pes' hn_pes' hEn_close (hΔ_le.trans hr_ρ)
    -- Show `γ_path '' Icc 0 1 ⊆ O` and `p_lift ∈ connectedComponentIn O u`
    let O : Set (ℝ × ℝ) := U ∩ { x | scheduleLiftIter A d i₀.val n x - (2 * Real.pi * k_q, 2 * Real.pi * k_p) ∈ U }
    have hnorm_le_norm2 : ∀ w : ℝ × ℝ, ‖w‖ ≤ norm2 w := fun w => by
      rw [Prod.norm_def, max_le_iff]; constructor
      · rw [Real.norm_eq_abs, norm2, normSq2, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.2])
      · rw [Real.norm_eq_abs, norm2, normSq2, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.1])
    have hγ_big : ∀ t ∈ Icc (0 : ℝ) 1,
        γ_path t ∈ Metric.ball q R_big ∧
        scheduleLiftIter A d i₀.val n (γ_path t) - (2 * Real.pi * k_q, 2 * Real.pi * k_p) ∈
          Metric.ball q R_big := fun t ht => by
      obtain ⟨hb1, hb2⟩ := hγ_bd t ht
      have hdu : dist u q ≤ r := Metric.mem_closedBall.mp huB
      have h1 : dist (γ_path t) u ≤ 4 * C_close * r := by
        rw [dist_eq_norm]
        calc ‖γ_path t - u‖ ≤ norm2 (γ_path t - u) := hnorm_le_norm2 _
          _ ≤ C_close * norm2 Δ := hb1
          _ ≤ C_close * (4 * r) := mul_le_mul_of_nonneg_left hΔ_le hCclose.le
          _ = 4 * C_close * r := by ring
      have h2 : dist (scheduleLiftIter A d i₀.val n (γ_path t) - (2 * Real.pi * k_q, 2 * Real.pi * k_p)) u ≤
          4 * C_close * r := by
        rw [dist_eq_norm]
        calc ‖scheduleLiftIter A d i₀.val n (γ_path t) - (2 * Real.pi * k_q, 2 * Real.pi * k_p) - u‖
            ≤ norm2 _ := hnorm_le_norm2 _
          _ ≤ C_close * norm2 Δ := hb2
          _ ≤ C_close * (4 * r) := mul_le_mul_of_nonneg_left hΔ_le hCclose.le
          _ = 4 * C_close * r := by ring
      constructor
      · rw [Metric.mem_ball]
        have ht1 := dist_triangle (γ_path t) u q
        dsimp only [R_big]; linarith only [ht1, h1, hdu, hr_pos]
      · rw [Metric.mem_ball]
        have ht2 := dist_triangle (scheduleLiftIter A d i₀.val n (γ_path t) -
          (2 * Real.pi * k_q, 2 * Real.pi * k_p)) u q
        dsimp only [R_big]; linarith only [ht2, h2, hdu, hr_pos]
    have hγ_sub_O : γ_path '' Icc (0 : ℝ) 1 ⊆ O := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hBig_U (hγ_big t ht).1, hBig_U (hγ_big t ht).2⟩
    have hu_in_img : u ∈ γ_path '' Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩
    have hp_in_img : p_lift ∈ γ_path '' Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩
    have hconn_img : IsPreconnected (γ_path '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ_path hγ_cont.continuousOn
    have hp_comp : p_lift ∈ connectedComponentIn O u :=
      hconn_img.subset_connectedComponentIn hu_in_img hγ_sub_O hp_in_img
    have hu_in_O : u ∈ O := hγ_sub_O hu_in_img
    have hu_eq_inter : Ψ (scheduleLiftIter A d i₀.val n u - (2 * Real.pi * k_q, 2 * Real.pi * k_p)) =
        scheduleLiftIter B d' j₀.val m (Ψ u) - (2 * Real.pi * c_q, 2 * Real.pi * c_p) := by
      rw [show scheduleLiftIter A d i₀.val n u - (2 * Real.pi * k_q, 2 * Real.pi * k_p) = v by
        rw [hk_eq]; ext <;> simp, hc_eq]
    have hO_open : IsOpen O :=
      hU_open.inter (hU_open.preimage
        ((continuous_iff_continuousAt.mpr fun x =>
          (scheduleLiftIter_analyticAt_all A d i₀.val n x).continuousAt).sub continuous_const))
    have hall_comp := hInter_comp n m k_q k_p c_q c_p u hu_in_O (huz_eq.symm ▸ hz_notBad) hu_eq_inter
    have hp_inter : ∀ᶠ x in 𝓝 p_lift,
        Ψ (scheduleLiftIter A d i₀.val n x - (2 * Real.pi * k_q, 2 * Real.pi * k_p)) =
          scheduleLiftIter B d' j₀.val m (Ψ x) - (2 * Real.pi * c_q, 2 * Real.pi * c_p) :=
      Filter.eventually_of_mem (hO_open.connectedComponentIn.mem_nhds hp_comp) hall_comp
    have hp_big : p_lift ∈ Metric.ball q R_big := by
      rw [← hγ1]; exact (hγ_big 1 ⟨zero_le_one, le_rfl⟩).1
    have hp_sad_lift : p_lift ∈ S_sad_lift :=
      ⟨hBig_U hp_big, n, m, k_q, k_p, c_q, c_p, hn_pos, hm_pos, hdvd_n, hdvd_m,
        hp_per, htr_gt, hp_inter⟩
    have hp_sad : (i₀, radianLiftProj p_lift) ∈ S_sad := ⟨p_lift, hp_sad_lift, rfl⟩
    exact hBig_compl ⟨p_lift, hp_big, rfl⟩ (subset_closure hp_sad)
  -- Step 2: Apply `R08` Part 2 to `S_sad` to get `d' = d` and `B = A`
  have hmatch : ∀ z ∈ S_sad, ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      (scheduleMap A d)^[n] z = z ∧
      2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace| ∧
      ∃ w : Fin d'.period × RadianTorus,
        (scheduleMap B d')^[m] w = w ∧
        (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace =
        (cocycleProdGen (scheduleMap B d') (scheduleDerivMat B d') w m).trace := by
    rintro z ⟨p_lift, ⟨hpU, n, m, k_q, k_p, c_q, c_p, hn, hm, hdvd_n, hdvd_m, hp_per, htr_gt, hp_inter⟩, rfl⟩
    have hΨ_det_ne : (fderiv ℝ Ψ p_lift).det ≠ 0 := by
      rw [hΨ_det p_lift hpU]; exact div_ne_zero hd₁ hd₂
    obtain ⟨hper_p, hper_w, htr_eq⟩ := intertwining_saddle_trace_eq hdvd_n hdvd_m hp_per
      (hΨ_an p_lift hpU) hΨ_det_ne hp_inter
    have hhyp : 2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
        (i₀, radianLiftProj p_lift) n).trace| := by
      rwa [cocycleProdGen_eq_scheduleLiftDerivIter A d i₀ p_lift n]
    exact ⟨n, m, hn, hm, hper_p, hhyp, (j₀, radianLiftProj (Ψ p_lift)), hper_w, htr_eq⟩
  obtain ⟨hd_eq, hBA⟩ :=
    uniformSaddleData_part2_of_not_mem_D_exc_1 hγ hd hd' hA hnot1 hB hS_pos hmatch
  subst d'
  subst B
  -- Step 3: Select a 4-phase saddle `p ∈ S_sad` and apply `fourPhase_intertwining_det_one` (`R08` Step 4b)
  obtain ⟨p, hp_sad, hp_avoid, hp_dist⟩ :=
    exists_point_avoiding_four_phases hA hd_pos (∅ : Finset RadianCircle) hS_pos
  obtain ⟨p_lift, ⟨hpU, n, m, k_q, k_p, c_q, c_p, hn, hm, hdvd_n, hdvd_m, hp_per, htr_gt, hp_inter⟩, rfl⟩ := hp_sad
  have hΨ_det_ne : (fderiv ℝ Ψ p_lift).det ≠ 0 := by
    rw [hΨ_det p_lift hpU]; exact div_ne_zero hd₁ hd₂
  have hhyp : 2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
      (i₀, radianLiftProj p_lift) n).trace| := by
    rwa [cocycleProdGen_eq_scheduleLiftDerivIter A d i₀ p_lift n]
  have hdet_one : (fderiv ℝ Ψ p_lift).det = 1 :=
    fourPhase_intertwining_det_one hγ hd hA hA_not hn hm hdvd_n hdvd_m hp_per
      (hΨ_an p_lift hpU) hΨ_det_ne hp_inter hhyp
      (fun j => ⟨(hp_avoid j).2.2.1, (hp_avoid j).2.2.2⟩)
      (fun j₁ j₂ hne => hp_dist j₁ j₂ hne)
  rw [hΨ_det p_lift hpU] at hdet_one
  exact ⟨rfl, rfl, (div_eq_one_iff_eq hd₂).mp hdet_one⟩

end SmallParameterStandardMap.Rigidity.R10
