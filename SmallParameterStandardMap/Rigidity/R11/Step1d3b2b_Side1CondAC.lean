module

public import SmallParameterStandardMap.Rigidity.R11.Step1d3b2a_BorelRegAndPiSys

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1d3b2b): Conditional Side-1 Absolute Continuity Given Both Labels

Proves `cond_side1_ac_of_crossingVolumeAC`: from `IsCrossingVolumeAC π X₁` and rational `Φ_r`
invariance (`height_inv`), conditioning `(codeToFund X₁, codeToFund X₂)` on the label pair
`(ℓ₁, ℓ₂)` retains `≪ (crossingRef L₁.schedule).restrict (fundDomCoord L₁)` for a.e. `(ℓ₁, ℓ₂)`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

instance instStandardBorelSpace_crossingCode : StandardBorelSpace CrossingCode := by
  have : StandardBorelSpace ((ℝ × ℝ) × (ℝ × ℝ)) := StandardBorelSpace.prod
  have : StandardBorelSpace (RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := StandardBorelSpace.prod
  have : StandardBorelSpace (ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := StandardBorelSpace.prod
  have : StandardBorelSpace (ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := StandardBorelSpace.prod
  have : StandardBorelSpace (ℝ × ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

private def kernelMap_b2b {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (κ : Kernel α β) (f : β → γ) (hf : Measurable f) : Kernel α γ where
  toFun a := (κ a).map f
  measurable' := (Measure.measurable_map _ hf).comp κ.measurable

private instance isMarkovKernel_kernelMap_b2b {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) [IsMarkovKernel κ] (f : β → γ) (hf : Measurable f) :
    IsMarkovKernel (kernelMap_b2b κ f hf) :=
  ⟨fun a => ⟨by
    change (κ a).map f univ = 1
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩

private def kernelSlice_b2b {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (κ : Kernel (α × β) γ) (a : α) : Kernel β γ where
  toFun b := κ (a, b)
  measurable' := κ.measurable.comp (measurable_const.prodMk measurable_id)

private instance isMarkovKernel_kernelSlice_b2b {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel (α × β) γ) [IsMarkovKernel κ] (a : α) :
    IsMarkovKernel (kernelSlice_b2b κ a) :=
  ⟨fun b => ⟨by change κ (a, b) univ = 1; exact measure_univ⟩⟩

private lemma labelCodeOf_decodeLabel {γ : ℝ} (ℓ : LabelCode) (hA : 0 < ℓ.2.1) (ha : ℓ.2.2 ≠ 0) :
    ((decodeLabel (γ := γ) ℓ hA ha).schedule.isAlternating,
      (decodeLabel (γ := γ) ℓ hA ha).scale,
      (decodeLabel (γ := γ) ℓ hA ha).multiplier) = ℓ := by
  rcases ℓ with ⟨b, A, a⟩; cases b <;> rfl

lemma labelCodeOf_shiftDate {γ : ℝ} (X : LabeledCrossing γ) (n : ℤ) :
    labelCodeOf (X.shiftDate n).encode = labelCodeOf X.encode := by
  cases n with
  | ofNat m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      have hiter : X.shiftDate (Int.ofNat (m + 1)) = (X.shiftDate (Int.ofNat m)).stepFwd :=
        Function.iterate_succ_apply' LabeledCrossing.stepFwd m X
      rw [hiter]; exact ih
  | negSucc m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      have hiter : X.shiftDate (Int.negSucc (m + 1)) = (X.shiftDate (Int.negSucc m)).stepBwd :=
        Function.iterate_succ_apply' LabeledCrossing.stepBwd (m + 1) X
      rw [hiter]; exact ih

private lemma mem_fundDomCoord_of_fundDomCode {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hreg : IsRegCode γ c) (hfd : c ∈ fundDomCode γ) :
    codeToCoord L c ∈ fundDomCoord L := by
  obtain ⟨_, hreg_set, henc, _⟩ := regular_of_isRegCode_label hlbl hreg
  refine ⟨hreg_set, ?_, fun k => ?_⟩
  · have hE_eq : coordE L.scale L.schedule L.multiplier (codeToCoord L c) = c.2.2.2.2.2.1 := by
      unfold coordToCode at henc
      exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj henc).2).2).2).2).2).1
    rw [hE_eq]; exact hfd.1
  · have hsh := codeShift_coordToCode L hreg_set ((k + 1 : ℕ) : ℤ)
    have hE := coordE_dateShiftCoord_nat L.multiplier_ne_zero hreg_set (k + 1)
    have hk := hfd.2 k
    change norm2 ((codeShift γ ((k + 1 : ℕ) : ℤ) c).2.2.2.2.2.1) ≥ 1 at hk
    rw [← henc, hsh] at hk
    dsimp only [coordToCode] at hk
    rwa [← hE]

private lemma projCrossingVol_ac_of_coord_ac {γ : ℝ} (L : RigidityLabel γ)
    {ν : Measure CrossingCode}
    (hreg_supp : ν { c | ¬ (labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) ∧ IsRegCode γ c) } = 0)
    (hac : ν.map (codeToCoord L) ≪ (crossingRef L.schedule).restrict (fundDomCoord L)) :
    ν.map projCrossingVol ≪ refCrossingVolOfBool γ L.schedule.isAlternating := by
  have hac_ref : ν.map (codeToCoord L) ≪ crossingRef L.schedule :=
    hac.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  intro S hS0
  obtain ⟨S', hSS', hS'_m, hS'_0⟩ := exists_measurable_superset_of_null hS0
  refine measure_mono_null hSS' ?_
  rw [Measure.map_apply measurable_projCrossingVol hS'_m]
  let d := L.schedule
  have hd_eq : (if d.isAlternating then SineSchedule.alternating γ else .constant) = d := by
    rcases L.valid_schedule with h | h <;> simp [d, h, SineSchedule.isAlternating]
  have hS'_prod0 : ((scheduleArea d).prod (volume : Measure ℝ))
      ((fun p : (Fin d.period × RadianTorus) × ℝ => (p.1.1.val, p.1.2, p.2)) ⁻¹' S') = 0 := by
    have hfin0 : ((scheduleArea d).prod volFinReal)
        ((fun p : (Fin d.period × RadianTorus) × ℝ => (p.1.1.val, p.1.2, p.2)) ⁻¹' S') = 0 := by
      have hmap_m : Measurable (fun p : (Fin d.period × RadianTorus) × ℝ => (p.1.1.val, p.1.2, p.2)) :=
        ((measurable_of_countable Fin.val).comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      rw [← Measure.map_apply hmap_m hS'_m]
      have htransport : ∀ (d' : SineSchedule) (hd' : d' = d),
          ((scheduleArea d').prod volFinReal).map
            (fun p : (Fin d'.period × RadianTorus) × ℝ => (p.1.1.val, p.1.2, p.2)) S' = 0 →
          ((scheduleArea d).prod volFinReal).map
            (fun p : (Fin d.period × RadianTorus) × ℝ => (p.1.1.val, p.1.2, p.2)) S' = 0 := by
        rintro _ rfl h; exact h
      exact htransport _ hd_eq hS'_0
    exact (Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl volume_ac_volFinReal) hfin0
  let E : Set (CrossingCoord d) := { p | (p.1.1.1.val, p.1.1.2, p.2) ∈ S' }
  have hE_m : MeasurableSet E :=
    (((measurable_of_countable Fin.val).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)) hS'_m
  have hE0 : crossingRef d E = 0 := by
    unfold crossingRef
    rw [Measure.prod_apply hE_m]
    unfold orientedArea
    rw [lintegral_prod _ (measurable_measure_prodMk_left hE_m).aemeasurable]
    let g : (Fin d.period × RadianTorus) × ℝ → ℕ × RadianTorus × ℝ := fun p => (p.1.1.val, p.1.2, p.2)
    have hg_m : Measurable g :=
      ((measurable_of_countable Fin.val).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h0' : ∫⁻ z, volume (Prod.mk z ⁻¹' (g ⁻¹' S')) ∂scheduleArea d = 0 := by
      rw [← Measure.prod_apply (hg_m hS'_m)]; exact hS'_prod0
    have hae0 := (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hg_m hS'_m))).mp h0'
    refine (lintegral_eq_zero_iff ?_).mpr ?_
    · exact (measurable_measure_prodMk_left hE_m).lintegral_prod_right'
    · filter_upwards [hae0] with z hz
      rw [lintegral_count, tsum_bool]
      have hslice : ∀ o : Bool, volume (Prod.mk (z, o) ⁻¹' E) = volume (Prod.mk z ⁻¹' (g ⁻¹' S')) := fun _ => rfl
      rw [hslice false, hslice true]
      change volume (Prod.mk z ⁻¹' (g ⁻¹' S')) + volume (Prod.mk z ⁻¹' (g ⁻¹' S')) = 0
      change volume (Prod.mk z ⁻¹' (g ⁻¹' S')) = 0 at hz
      rw [hz, add_zero]
  have hνE0 : ν (codeToCoord L ⁻¹' E) = 0 := by
    rw [← Measure.map_apply (measurable_codeToCoord L) hE_m]; exact hac_ref hE0
  refine measure_mono_null (s := projCrossingVol ⁻¹' S')
    (t := codeToCoord L ⁻¹' E ∪ { c | ¬ (labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) ∧ IsRegCode γ c) })
    (fun c hc => ?_) (measure_union_null hνE0 hreg_supp)
  by_cases hgood : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) ∧ IsRegCode γ c
  · left
    obtain ⟨hi, _, _, _⟩ := regular_of_isRegCode_label hgood.1 hgood.2
    change ((codeToCoord L c).1.1.1.val, (codeToCoord L c).1.1.2, (codeToCoord L c).2) ∈ S'
    have hval : ((codeToCoord L c).1.1.1.val, (codeToCoord L c).1.1.2, (codeToCoord L c).2) = projCrossingVol c := by
      unfold codeToCoord projCrossingVol; dsimp only
      rw [Nat.mod_eq_of_lt hi]
    rwa [hval]
  · right; exact hgood

theorem cond_side1_ac_of_crossingVolumeAC {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {π : Measure Ω} [IsProbabilityMeasure π]
    {X₁ X₂ : Ω → LabeledCrossing γ}
    (hmeas₁ : MeasurableCrossingRV X₁) (hmeas₂ : MeasurableCrossingRV X₂)
    (hreg₁ : ∀ᵐ ω ∂π, ∃ χ₁ : ℝ, IsScheduleRegular (X₁ ω).label.scale (X₁ ω).label.schedule
      (X₁ ω).point (X₁ ω).E (X₁ ω).Y χ₁)
    (hac₁ : IsCrossingVolumeAC π X₁)
    (hinv : ∀ (r : ℚ) (S : Set (CrossingCode × CrossingCode)),
      MeasurableSet S → IsDateInvariantPairSet γ S →
      π { ω | (((X₁ ω).heightShift (r : ℝ)).encode, ((X₂ ω).heightShift (r : ℝ)).encode) ∈ S } =
        π { ω | ((X₁ ω).encode, (X₂ ω).encode) ∈ S }) :
    let P_pair : Measure ((LabelCode × LabelCode) × (CrossingCode × CrossingCode)) :=
      π.map (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
        (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode)))
    ∀ᵐ p ∂P_pair.fst,
      0 < p.1.2.1 ∧ p.1.2.2 ≠ 0 ∧
      ∀ (hA : 0 < p.1.2.1) (ha : p.1.2.2 ≠ 0),
        let L₁ : RigidityLabel γ := decodeLabel p.1 hA ha
        ((P_pair.condKernel p).fst.map (codeToCoord L₁)) ≪
          (crossingRef L₁.schedule).restrict (fundDomCoord L₁) := by
  intro P_pair
  have hℓ₁_m : Measurable (fun ω => labelCodeOf (X₁ ω).encode) := measurable_labelCodeOf.comp hmeas₁
  have hℓ₂_m : Measurable (fun ω => labelCodeOf (X₂ ω).encode) := measurable_labelCodeOf.comp hmeas₂
  have hf₁_m : Measurable (fun ω => codeToFund γ (X₁ ω).encode) := (measurable_codeToFund γ).comp hmeas₁
  have hf₂_m : Measurable (fun ω => codeToFund γ (X₂ ω).encode) := (measurable_codeToFund γ).comp hmeas₂
  have hP_m : Measurable (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
      (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode))) :=
    (hℓ₁_m.prodMk hℓ₂_m).prodMk (hf₁_m.prodMk hf₂_m)
  have : IsProbabilityMeasure P_pair :=
    ⟨by rw [Measure.map_apply hP_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let P_raw₁ : Measure (LabelCode × CrossingCode) := π.map (fun ω => (labelCodeOf (X₁ ω).encode, (X₁ ω).encode))
  let Q₁ : Measure (LabelCode × (CrossingCode × LabelCode)) :=
    π.map (fun ω => (labelCodeOf (X₁ ω).encode, (codeToFund γ (X₁ ω).encode, labelCodeOf (X₂ ω).encode)))
  let P_12 : Measure ((LabelCode × LabelCode) × CrossingCode) :=
    π.map (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode), codeToFund γ (X₁ ω).encode))
  let ν₁ : Measure (LabelCode × (ℕ × RadianTorus × ℝ)) :=
    π.map (fun ω => (labelCodeOf (X₁ ω).encode, projCrossingVol (X₁ ω).encode))
  have hPraw_m : Measurable (fun ω => (labelCodeOf (X₁ ω).encode, (X₁ ω).encode)) := hℓ₁_m.prodMk hmeas₁
  have hQ₁_m : Measurable (fun ω => (labelCodeOf (X₁ ω).encode, (codeToFund γ (X₁ ω).encode, labelCodeOf (X₂ ω).encode))) :=
    hℓ₁_m.prodMk (hf₁_m.prodMk hℓ₂_m)
  have hP12_m : Measurable (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode), codeToFund γ (X₁ ω).encode)) :=
    (hℓ₁_m.prodMk hℓ₂_m).prodMk hf₁_m
  have hν₁_m : Measurable (fun ω => (labelCodeOf (X₁ ω).encode, projCrossingVol (X₁ ω).encode)) :=
    hℓ₁_m.prodMk (measurable_projCrossingVol.comp hmeas₁)
  have : IsProbabilityMeasure P_raw₁ := ⟨by rw [Measure.map_apply hPraw_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure Q₁ := ⟨by rw [Measure.map_apply hQ₁_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure P_12 := ⟨by rw [Measure.map_apply hP12_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ν₁ := ⟨by rw [Measure.map_apply hν₁_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hfst_raw_Q : P_raw₁.fst = Q₁.fst := by
    ext s hs; rw [Measure.fst_apply hs, Measure.fst_apply hs, Measure.map_apply hPraw_m (measurable_fst hs),
      Measure.map_apply hQ₁_m (measurable_fst hs)]; rfl
  have hfst_ν_Q : ν₁.fst = Q₁.fst := by
    ext s hs; rw [Measure.fst_apply hs, Measure.fst_apply hs, Measure.map_apply hν₁_m (measurable_fst hs),
      Measure.map_apply hQ₁_m (measurable_fst hs)]; rfl
  have hfst_12_pair : P_12.fst = P_pair.fst := by
    ext s hs; rw [Measure.fst_apply hs, Measure.fst_apply hs, Measure.map_apply hP12_m (measurable_fst hs),
      Measure.map_apply hP_m (measurable_fst hs)]; rfl
  -- Step A: `(P_pair.condKernel p).fst = P_12.condKernel p` for `P_pair.fst`-a.e. `p`
  have hP12_eq_pair : ∀ᵐ p ∂P_pair.fst, P_12.condKernel p = (P_pair.condKernel p).fst := by
    let κ_fst := kernelMap_b2b P_pair.condKernel Prod.fst measurable_fst
    have hcomp : P_12 = P_12.fst ⊗ₘ κ_fst := by
      refine Measure.ext_prod fun {A C} hA hC => ?_
      rw [Measure.compProd_apply_prod hA hC, hfst_12_pair]
      have h1 : ∀ p, κ_fst p C = P_pair.condKernel p (C ×ˢ univ) := fun _ => by
        change (P_pair.condKernel _).fst C = _; rw [Measure.fst_apply hC]; congr 1; ext ⟨_, _⟩; simp
      simp_rw [h1]
      rw [← Measure.compProd_apply_prod hA (hC.prod MeasurableSet.univ), Measure.disintegrate P_pair P_pair.condKernel,
        Measure.map_apply hP_m (hA.prod (hC.prod MeasurableSet.univ)), Measure.map_apply hP12_m (hA.prod hC)]
      congr 1; ext ω; simp
    have huniq := eq_condKernel_of_measure_eq_compProd (ρ := P_12) κ_fst hcomp
    rw [hfst_12_pair] at huniq
    filter_upwards [huniq] with p hp; exact hp.symm
  -- Step B: `(P_raw₁.condKernel ℓ₁).map projCrossingVol = ν₁.condKernel ℓ₁` and `(P_raw₁.condKernel ℓ₁).map (codeToFund γ) = (Q₁.condKernel ℓ₁).fst`
  have hraw_proj : ∀ᵐ ℓ₁ ∂Q₁.fst, (P_raw₁.condKernel ℓ₁).map projCrossingVol = ν₁.condKernel ℓ₁ := by
    let κp := kernelMap_b2b P_raw₁.condKernel projCrossingVol measurable_projCrossingVol
    have hcomp : ν₁ = ν₁.fst ⊗ₘ κp := by
      refine Measure.ext_prod fun {A S} hA hS => ?_
      rw [Measure.compProd_apply_prod hA hS, hfst_ν_Q, ← hfst_raw_Q]
      have h1 : ∀ ℓ₁, κp ℓ₁ S = P_raw₁.condKernel ℓ₁ (projCrossingVol ⁻¹' S) := fun _ =>
        Measure.map_apply measurable_projCrossingVol hS
      simp_rw [h1]
      rw [← Measure.compProd_apply_prod hA (measurable_projCrossingVol hS), Measure.disintegrate P_raw₁ P_raw₁.condKernel,
        Measure.map_apply hPraw_m (hA.prod (measurable_projCrossingVol hS)), Measure.map_apply hν₁_m (hA.prod hS)]
      rfl
    have huniq := eq_condKernel_of_measure_eq_compProd (ρ := ν₁) κp hcomp
    rw [hfst_ν_Q] at huniq; filter_upwards [huniq] with ℓ₁ h; exact h
  have hraw_fund : ∀ᵐ ℓ₁ ∂Q₁.fst, (P_raw₁.condKernel ℓ₁).map (codeToFund γ) = (Q₁.condKernel ℓ₁).fst := by
    let κf := kernelMap_b2b P_raw₁.condKernel (codeToFund γ) (measurable_codeToFund γ)
    let Q₁_fst_meas : Measure (LabelCode × CrossingCode) := π.map (fun ω => (labelCodeOf (X₁ ω).encode, codeToFund γ (X₁ ω).encode))
    have hQf_m : Measurable (fun ω => (labelCodeOf (X₁ ω).encode, codeToFund γ (X₁ ω).encode)) := hℓ₁_m.prodMk hf₁_m
    have : IsProbabilityMeasure Q₁_fst_meas := ⟨by rw [Measure.map_apply hQf_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hfst_Qf : Q₁_fst_meas.fst = Q₁.fst := by
      ext s hs; rw [Measure.fst_apply hs, Measure.fst_apply hs, Measure.map_apply hQf_m (measurable_fst hs),
        Measure.map_apply hQ₁_m (measurable_fst hs)]; rfl
    have hcomp1 : Q₁_fst_meas = Q₁_fst_meas.fst ⊗ₘ κf := by
      refine Measure.ext_prod fun {A C} hA hC => ?_
      rw [Measure.compProd_apply_prod hA hC, hfst_Qf, ← hfst_raw_Q]
      have h1 : ∀ ℓ₁, κf ℓ₁ C = P_raw₁.condKernel ℓ₁ (codeToFund γ ⁻¹' C) := fun _ =>
        Measure.map_apply (measurable_codeToFund γ) hC
      simp_rw [h1]
      rw [← Measure.compProd_apply_prod hA ((measurable_codeToFund γ) hC), Measure.disintegrate P_raw₁ P_raw₁.condKernel,
        Measure.map_apply hPraw_m (hA.prod ((measurable_codeToFund γ) hC)), Measure.map_apply hQf_m (hA.prod hC)]
      rfl
    let κq := kernelMap_b2b Q₁.condKernel Prod.fst measurable_fst
    have hcomp2 : Q₁_fst_meas = Q₁_fst_meas.fst ⊗ₘ κq := by
      refine Measure.ext_prod fun {A C} hA hC => ?_
      rw [Measure.compProd_apply_prod hA hC, hfst_Qf]
      have h1 : ∀ ℓ₁, κq ℓ₁ C = Q₁.condKernel ℓ₁ (C ×ˢ univ) := fun _ => by
        change (Q₁.condKernel _).fst C = _; rw [Measure.fst_apply hC]; congr 1; ext ⟨_, _⟩; simp
      simp_rw [h1]
      rw [← Measure.compProd_apply_prod hA (hC.prod MeasurableSet.univ), Measure.disintegrate Q₁ Q₁.condKernel,
        Measure.map_apply hQ₁_m (hA.prod (hC.prod MeasurableSet.univ)), Measure.map_apply hQf_m (hA.prod hC)]
      congr 1; ext ω; simp
    have hu1 := eq_condKernel_of_measure_eq_compProd (ρ := Q₁_fst_meas) κf hcomp1
    have hu2 := eq_condKernel_of_measure_eq_compProd (ρ := Q₁_fst_meas) κq hcomp2
    rw [hfst_Qf] at hu1 hu2
    filter_upwards [hu1, hu2] with ℓ₁ h1 h2; exact h1.trans h2.symm
  -- Step C: Support & regularity of `P_raw₁.condKernel ℓ₁`, `Q₁.condKernel ℓ₁`, `P_12.condKernel p`
  have hℓ₁_valid : ∀ᵐ ℓ₁ ∂Q₁.fst, 0 < ℓ₁.2.1 ∧ ℓ₁.2.2 ≠ 0 := by
    have hm : MeasurableSet { ℓ : LabelCode | 0 < ℓ.2.1 ∧ ℓ.2.2 ≠ 0 } :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        ((measurable_snd.comp measurable_snd) (measurableSet_singleton 0)).compl
    rw [ae_iff]
    change Q₁.fst { ℓ : LabelCode | 0 < ℓ.2.1 ∧ ℓ.2.2 ≠ 0 }ᶜ = 0
    rw [Measure.fst_apply hm.compl, Measure.map_apply hQ₁_m (measurable_fst hm.compl)]
    refine measure_mono_null (fun ω hω => ?_) (measure_empty (μ := π))
    exact (hω ⟨(X₁ ω).label.scale_pos, (X₁ ω).label.multiplier_ne_zero⟩).elim
  have hraw_reg : ∀ᵐ ℓ₁ ∂Q₁.fst,
      P_raw₁.condKernel ℓ₁ { c : CrossingCode | labelCodeOf c = ℓ₁ ∧ IsRegCode γ c }ᶜ = 0 := by
    let G : Set (LabelCode × CrossingCode) := { x | labelCodeOf x.2 = x.1 ∧ IsRegCode γ x.2 }
    have hG_m : MeasurableSet G :=
      (measurableSet_eq_fun (measurable_labelCodeOf.comp measurable_snd) measurable_fst).inter
        (measurable_snd (measurableSet_isRegCode γ))
    have hP0 : P_raw₁ Gᶜ = 0 := by
      rw [Measure.map_apply hPraw_m hG_m.compl]
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hreg₁)
      intro ⟨χ₁, hreg⟩; exact hω ⟨rfl, isRegCode_of_regular (X₁ ω) hreg⟩
    have hint0 : ∫⁻ ℓ₁, P_raw₁.condKernel ℓ₁ (Prod.mk ℓ₁ ⁻¹' Gᶜ) ∂P_raw₁.fst = 0 := by
      rw [← Measure.compProd_apply hG_m.compl, Measure.disintegrate P_raw₁ P_raw₁.condKernel]; exact hP0
    have hae0 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hG_m.compl)).mp hint0
    rwa [hfst_raw_Q] at hae0
  have hQ₁_fund_supp : ∀ᵐ ℓ₁ ∂Q₁.fst,
      Q₁.condKernel ℓ₁ ({ x : CrossingCode × LabelCode | labelCodeOf x.1 = ℓ₁ ∧ IsRegCode γ x.1 ∧ x.1 ∈ fundDomCode γ })ᶜ = 0 := by
    let G : Set (LabelCode × (CrossingCode × LabelCode)) :=
      { x | labelCodeOf x.2.1 = x.1 ∧ IsRegCode γ x.2.1 ∧ x.2.1 ∈ fundDomCode γ }
    have hG_m : MeasurableSet G :=
      (measurableSet_eq_fun (measurable_labelCodeOf.comp (measurable_fst.comp measurable_snd)) measurable_fst).inter
        (((measurable_fst.comp measurable_snd) (measurableSet_isRegCode γ)).inter
          ((measurable_fst.comp measurable_snd) (measurableSet_fundDomCode γ)))
    have hQ0 : Q₁ Gᶜ = 0 := by
      rw [Measure.map_apply hQ₁_m hG_m.compl]
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hreg₁)
      intro ⟨χ₁, hreg⟩
      obtain ⟨n, hn⟩ := exists_shiftDate_eq_codeToFund (X₁ ω) hreg
      have hreg_n := isScheduleRegular_shiftDate hreg n
      have hlbl : labelCodeOf (codeToFund γ (X₁ ω).encode) = labelCodeOf (X₁ ω).encode := by
        rw [hn, labelCodeOf_shiftDate]
      have hmem_fd : codeToFund γ (X₁ ω).encode ∈ fundDomCode γ := by
        have h1 := codeToCoord_encode_of_label (L := (X₁ ω).label) rfl hreg
        rw [← h1.1, codeToFund_coordToCode (X₁ ω).label h1.2.2]
        have hfd := toFundDom_mem_fundDomCoord (X₁ ω).label h1.2.2
        refine ⟨hfd.2.1, fun k => ?_⟩
        have hsh := codeShift_coordToCode (X₁ ω).label hfd.1 ((k + 1 : ℕ) : ℤ)
        have hE := coordE_dateShiftCoord_nat (X₁ ω).label.multiplier_ne_zero hfd.1 (k + 1)
        change norm2 ((codeShift γ ((k + 1 : ℕ) : ℤ) (coordToCode (X₁ ω).label (toFundDom (X₁ ω).label (codeToCoord (X₁ ω).label (X₁ ω).encode)))).2.2.2.2.2.1) ≥ 1
        rw [hsh]; dsimp only [coordToCode]; rw [hE]; exact hfd.2.2 k
      exact hω ⟨hlbl, by dsimp only; rw [hn]; exact isRegCode_of_regular _ hreg_n, hmem_fd⟩
    have hint0 : ∫⁻ ℓ₁, Q₁.condKernel ℓ₁ (Prod.mk ℓ₁ ⁻¹' Gᶜ) ∂Q₁.fst = 0 := by
      rw [← Measure.compProd_apply hG_m.compl, Measure.disintegrate Q₁ Q₁.condKernel]; exact hQ0
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hG_m.compl)).mp hint0
  have hP12_fund_supp : ∀ᵐ p ∂P_12.fst,
      0 < p.1.2.1 ∧ p.1.2.2 ≠ 0 ∧
      P_12.condKernel p ({ c : CrossingCode | labelCodeOf c = p.1 ∧ IsRegCode γ c ∧ c ∈ fundDomCode γ })ᶜ = 0 := by
    let G : Set ((LabelCode × LabelCode) × CrossingCode) :=
      { x | 0 < x.1.1.2.1 ∧ x.1.1.2.2 ≠ 0 ∧ labelCodeOf x.2 = x.1.1 ∧ IsRegCode γ x.2 ∧ x.2 ∈ fundDomCode γ }
    have hG_m : MeasurableSet G :=
      (measurableSet_lt measurable_const (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))).inter
      (((measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))) (measurableSet_singleton 0)).compl.inter
      ((measurableSet_eq_fun (measurable_labelCodeOf.comp measurable_snd) (measurable_fst.comp measurable_fst)).inter
      ((measurable_snd (measurableSet_isRegCode γ)).inter (measurable_snd (measurableSet_fundDomCode γ)))))
    have hP0 : P_12 Gᶜ = 0 := by
      rw [Measure.map_apply hP12_m hG_m.compl]
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hreg₁)
      intro ⟨χ₁, hreg⟩
      obtain ⟨n, hn⟩ := exists_shiftDate_eq_codeToFund (X₁ ω) hreg
      have hreg_n := isScheduleRegular_shiftDate hreg n
      have hlbl : labelCodeOf (codeToFund γ (X₁ ω).encode) = labelCodeOf (X₁ ω).encode := by
        rw [hn, labelCodeOf_shiftDate]
      have hmem_fd : codeToFund γ (X₁ ω).encode ∈ fundDomCode γ := by
        have h1 := codeToCoord_encode_of_label (L := (X₁ ω).label) rfl hreg
        rw [← h1.1, codeToFund_coordToCode (X₁ ω).label h1.2.2]
        have hfd := toFundDom_mem_fundDomCoord (X₁ ω).label h1.2.2
        refine ⟨hfd.2.1, fun k => ?_⟩
        have hsh := codeShift_coordToCode (X₁ ω).label hfd.1 ((k + 1 : ℕ) : ℤ)
        have hE := coordE_dateShiftCoord_nat (X₁ ω).label.multiplier_ne_zero hfd.1 (k + 1)
        change norm2 ((codeShift γ ((k + 1 : ℕ) : ℤ) (coordToCode (X₁ ω).label (toFundDom (X₁ ω).label (codeToCoord (X₁ ω).label (X₁ ω).encode)))).2.2.2.2.2.1) ≥ 1
        rw [hsh]; dsimp only [coordToCode]; rw [hE]; exact hfd.2.2 k
      exact hω ⟨(X₁ ω).label.scale_pos, (X₁ ω).label.multiplier_ne_zero, hlbl,
        by dsimp only; rw [hn]; exact isRegCode_of_regular _ hreg_n, hmem_fd⟩
    have hint0 : ∫⁻ p, P_12.condKernel p (Prod.mk p ⁻¹' Gᶜ) ∂P_12.fst = 0 := by
      rw [← Measure.compProd_apply hG_m.compl, Measure.disintegrate P_12 P_12.condKernel]; exact hP0
    have hae0 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hG_m.compl)).mp hint0
    filter_upwards [hae0] with p hp
    have hnonempty : (Prod.mk p ⁻¹' G).Nonempty := by
      by_contra hne
      have huniv : Prod.mk p ⁻¹' Gᶜ = univ := by
        ext c; simp only [mem_preimage, mem_compl_iff, mem_univ, iff_true]
        intro hc; exact hne ⟨c, hc⟩
      rw [huniv, measure_univ] at hp; exact one_ne_zero hp
    obtain ⟨c₀, hc₀⟩ := hnonempty
    refine ⟨hc₀.1, hc₀.2.1, ?_⟩
    refine measure_mono_null (fun c hc => ?_) hp
    intro hG; exact hc ⟨hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2⟩
  -- Step D: Rational `Φ_r` invariance of `Q₁.condKernel ℓ₁` for `Q₁.fst`-a.e. `ℓ₁`
  have hnc_CL : ¬ Countable (CrossingCode × LabelCode) := fun _ =>
    not_countable_crossingCode (Function.Injective.countable (f := fun c : CrossingCode => (c, (false, (0 : ℝ), (0 : ℝ))))
      (fun _ _ h => (Prod.mk.inj h).1))
  obtain ⟨B_CL, hBCL_m, hBCL_ext⟩ := exists_countable_piSystem_prob_ext hnc_CL
  have hQ₁_hinv : ∀ᵐ ℓ₁ ∂Q₁.fst, ∀ r : ℚ,
      (Q₁.condKernel ℓ₁).map (fun x : CrossingCode × LabelCode => (codeToFund γ (codeHeightShift (r : ℝ) x.1), x.2)) =
        Q₁.condKernel ℓ₁ := by
    have h_each : ∀ (r : ℚ) (k : ℕ), ∀ᵐ ℓ₁ ∂Q₁.fst,
        (Q₁.condKernel ℓ₁).map (fun x : CrossingCode × LabelCode => (codeToFund γ (codeHeightShift (r : ℝ) x.1), x.2)) (B_CL k) =
          Q₁.condKernel ℓ₁ (B_CL k) := fun r k => by
      let T : CrossingCode × LabelCode → CrossingCode × LabelCode :=
        fun x => (codeToFund γ (codeHeightShift (r : ℝ) x.1), x.2)
      have hT_m : Measurable T :=
        ((measurable_codeToFund γ).comp ((measurable_codeHeightShift (r : ℝ)).comp measurable_fst)).prodMk measurable_snd
      have hf1 : Measurable (fun ℓ₁ => (Q₁.condKernel ℓ₁).map T (B_CL k)) := by
        have : (fun ℓ₁ => (Q₁.condKernel ℓ₁).map T (B_CL k)) = fun ℓ₁ => Q₁.condKernel ℓ₁ (T ⁻¹' B_CL k) :=
          funext fun _ => Measure.map_apply hT_m (hBCL_m k)
        rw [this]; exact Kernel.measurable_coe _ (hT_m (hBCL_m k))
      have hf2 : Measurable (fun ℓ₁ => Q₁.condKernel ℓ₁ (B_CL k)) := Kernel.measurable_coe _ (hBCL_m k)
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf1 hf2 fun A hA _ => ?_
      change ∫⁻ ℓ₁ in A, (Q₁.condKernel ℓ₁).map T (B_CL k) ∂Q₁.fst = _
      have hval : ∀ ℓ₁, (Q₁.condKernel ℓ₁).map T (B_CL k) = Q₁.condKernel ℓ₁ (T ⁻¹' B_CL k) :=
        fun _ => Measure.map_apply hT_m (hBCL_m k)
      simp_rw [hval]
      rw [← Measure.compProd_apply_prod hA (hT_m (hBCL_m k)), ← Measure.compProd_apply_prod hA (hBCL_m k),
        Measure.disintegrate Q₁ Q₁.condKernel,
        Measure.map_apply hQ₁_m (hA.prod (hT_m (hBCL_m k))), Measure.map_apply hQ₁_m (hA.prod (hBCL_m k))]
      let S_pair : Set (CrossingCode × CrossingCode) :=
        { p | labelCodeOf p.1 ∈ A ∧ (codeToFund γ p.1, labelCodeOf p.2) ∈ B_CL k }
      have hSp_m : MeasurableSet S_pair :=
        ((measurable_labelCodeOf.comp measurable_fst) hA).inter
          ((((measurable_codeToFund γ).comp measurable_fst).prodMk (measurable_labelCodeOf.comp measurable_snd)) (hBCL_m k))
      have hSp_inv : IsDateInvariantPairSet γ S_pair := fun Y₁ Y₂ n₁ n₂ => by
        simp only [S_pair, mem_ofPred_eq, codeToFund_shiftDate, labelCodeOf_shiftDate]
      have hinv_eq := hinv r S_pair hSp_m hSp_inv
      have hpre_rhs : (fun ω => (labelCodeOf (X₁ ω).encode, (codeToFund γ (X₁ ω).encode, labelCodeOf (X₂ ω).encode))) ⁻¹'
          (A ×ˢ B_CL k) = { ω | ((X₁ ω).encode, (X₂ ω).encode) ∈ S_pair } := by ext ω; rfl
      have hpre_lhs : (fun ω => (labelCodeOf (X₁ ω).encode, (codeToFund γ (X₁ ω).encode, labelCodeOf (X₂ ω).encode))) ⁻¹'
          (A ×ˢ (T ⁻¹' B_CL k)) =ᵐ[π]
          { ω | (((X₁ ω).heightShift (r : ℝ)).encode, ((X₂ ω).heightShift (r : ℝ)).encode) ∈ S_pair } := by
        filter_upwards [hreg₁] with ω ⟨χ₁, hreg⟩
        change (labelCodeOf (X₁ ω).encode ∈ A ∧ (codeToFund γ (codeHeightShift (r : ℝ) (codeToFund γ (X₁ ω).encode)),
          labelCodeOf (X₂ ω).encode) ∈ B_CL k) ↔
          (labelCodeOf ((X₁ ω).heightShift (r : ℝ)).encode ∈ A ∧
            (codeToFund γ ((X₁ ω).heightShift (r : ℝ)).encode, labelCodeOf ((X₂ ω).heightShift (r : ℝ)).encode) ∈ B_CL k)
        rw [codeToFund_heightShift_codeToFund (r : ℝ) hreg]; rfl
      rw [measure_congr hpre_lhs, hpre_rhs, hinv_eq]
    have hall := ae_all_iff.mpr fun r => ae_all_iff.mpr fun k => h_each r k
    filter_upwards [hall] with ℓ₁ hℓ₁ r
    let T : CrossingCode × LabelCode → CrossingCode × LabelCode :=
      fun x => (codeToFund γ (codeHeightShift (r : ℝ) x.1), x.2)
    have hT_m : Measurable T :=
      ((measurable_codeToFund γ).comp ((measurable_codeHeightShift (r : ℝ)).comp measurable_fst)).prodMk measurable_snd
    have : IsProbabilityMeasure ((Q₁.condKernel ℓ₁).map T) :=
      ⟨by rw [Measure.map_apply hT_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
    exact hBCL_ext _ _ (hℓ₁ r)
  -- Step E: Successive disintegration: `(Q₁.condKernel ℓ₁).map Prod.swap = (Q₁.condKernel ℓ₁).snd ⊗ₘ kernelSlice_b2b P_12.condKernel ℓ₁`
  let κ_snd := kernelMap_b2b Q₁.condKernel Prod.snd measurable_snd
  have hQ₁_pair : P_12.fst = Q₁.fst ⊗ₘ κ_snd := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB]
    have h1 : ∀ ℓ₁, κ_snd ℓ₁ B = Q₁.condKernel ℓ₁ (univ ×ˢ B) := fun _ => by
      change (Q₁.condKernel _).snd B = _; rw [Measure.snd_apply hB]; congr 1; ext ⟨_, _⟩; simp
    simp_rw [h1]
    rw [← Measure.compProd_apply_prod hA (MeasurableSet.univ.prod hB), Measure.disintegrate Q₁ Q₁.condKernel,
      Measure.map_apply hQ₁_m (hA.prod (MeasurableSet.univ.prod hB)), Measure.fst_apply (hA.prod hB),
      Measure.map_apply hP12_m (measurable_fst (hA.prod hB))]
    congr 1; ext ω; simp
  have hnc_LC : ¬ Countable (LabelCode × CrossingCode) := fun _ =>
    not_countable_crossingCode (Function.Injective.countable (f := fun c : CrossingCode => ((false, (0 : ℝ), (0 : ℝ)), c))
      (fun _ _ h => (Prod.mk.inj h).2))
  obtain ⟨B_LC, hBLC_m, hBLC_ext⟩ := exists_countable_piSystem_prob_ext hnc_LC
  have hQ₁_dis : ∀ᵐ ℓ₁ ∂Q₁.fst,
      (Q₁.condKernel ℓ₁).map Prod.swap =
        (Q₁.condKernel ℓ₁).snd ⊗ₘ kernelSlice_b2b P_12.condKernel ℓ₁ := by
    have h_each : ∀ k : ℕ, ∀ᵐ ℓ₁ ∂Q₁.fst,
        ((Q₁.condKernel ℓ₁).map Prod.swap) (B_LC k) =
          ((Q₁.condKernel ℓ₁).snd ⊗ₘ kernelSlice_b2b P_12.condKernel ℓ₁) (B_LC k) := fun k => by
      have hf1 : Measurable (fun ℓ₁ => ((Q₁.condKernel ℓ₁).map Prod.swap) (B_LC k)) := by
        have : (fun ℓ₁ => ((Q₁.condKernel ℓ₁).map Prod.swap) (B_LC k)) =
            fun ℓ₁ => Q₁.condKernel ℓ₁ (Prod.swap ⁻¹' B_LC k) := funext fun _ =>
          Measure.map_apply measurable_swap (hBLC_m k)
        rw [this]; exact Kernel.measurable_coe _ (measurable_swap (hBLC_m k))
      let S_lift : Set ((LabelCode × LabelCode) × CrossingCode) := { x | (x.1.2, x.2) ∈ B_LC k }
      have hSl_m : MeasurableSet S_lift :=
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd) (hBLC_m k)
      have hf2 : Measurable (fun ℓ₁ => ((Q₁.condKernel ℓ₁).snd ⊗ₘ kernelSlice_b2b P_12.condKernel ℓ₁) (B_LC k)) := by
        have hval : (fun ℓ₁ => ((Q₁.condKernel ℓ₁).snd ⊗ₘ kernelSlice_b2b P_12.condKernel ℓ₁) (B_LC k)) =
            fun ℓ₁ => ∫⁻ ℓ₂, P_12.condKernel (ℓ₁, ℓ₂) (Prod.mk (ℓ₁, ℓ₂) ⁻¹' S_lift) ∂(κ_snd ℓ₁) := funext fun ℓ₁ => by
          rw [Measure.compProd_apply (hBLC_m k)]; rfl
        rw [hval]
        exact (Kernel.measurable_kernel_prodMk_left hSl_m).lintegral_kernel_prod_right
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf1 hf2 fun A hA _ => ?_
      have hlhs : ∫⁻ ℓ₁ in A, ((Q₁.condKernel ℓ₁).map Prod.swap) (B_LC k) ∂Q₁.fst =
          P_12 ((A ×ˢ univ) ×ˢ univ ∩ S_lift) := by
        have h1 : ∀ ℓ₁, ((Q₁.condKernel ℓ₁).map Prod.swap) (B_LC k) =
            Q₁.condKernel ℓ₁ (Prod.swap ⁻¹' B_LC k) := fun _ => Measure.map_apply measurable_swap (hBLC_m k)
        simp_rw [h1]
        rw [← Measure.compProd_apply_prod hA (measurable_swap (hBLC_m k)), Measure.disintegrate Q₁ Q₁.condKernel,
          Measure.map_apply hQ₁_m (hA.prod (measurable_swap (hBLC_m k))),
          Measure.map_apply hP12_m (((hA.prod MeasurableSet.univ).prod MeasurableSet.univ).inter hSl_m)]
        congr 1; ext ω; simp [S_lift]
      have hrhs : ∫⁻ ℓ₁ in A, ((Q₁.condKernel ℓ₁).snd ⊗ₘ kernelSlice_b2b P_12.condKernel ℓ₁) (B_LC k) ∂Q₁.fst =
          P_12 ((A ×ˢ univ) ×ˢ univ ∩ S_lift) := by
        have hval : ∀ ℓ₁, ((Q₁.condKernel ℓ₁).snd ⊗ₘ kernelSlice_b2b P_12.condKernel ℓ₁) (B_LC k) =
            ∫⁻ ℓ₂, P_12.condKernel (ℓ₁, ℓ₂) (Prod.mk (ℓ₁, ℓ₂) ⁻¹' S_lift) ∂(κ_snd ℓ₁) := fun ℓ₁ => by
          rw [Measure.compProd_apply (hBLC_m k)]; rfl
        simp_rw [hval]
        rw [← lintegral_indicator hA]
        have hcomb : ∀ ℓ₁, A.indicator (fun x => ∫⁻ ℓ₂, P_12.condKernel (x, ℓ₂) (Prod.mk (x, ℓ₂) ⁻¹' S_lift) ∂(κ_snd x)) ℓ₁ =
            ∫⁻ ℓ₂, (A ×ˢ univ).indicator (fun p => P_12.condKernel p (Prod.mk p ⁻¹' S_lift)) (ℓ₁, ℓ₂) ∂(κ_snd ℓ₁) := fun ℓ₁ => by
          by_cases h1 : ℓ₁ ∈ A
          · simp only [indicator_of_mem h1]; congr 1; ext ℓ₂; simp [h1]
          · simp only [indicator_of_notMem h1]
            symm
            calc ∫⁻ ℓ₂, (A ×ˢ univ).indicator (fun p => P_12.condKernel p (Prod.mk p ⁻¹' S_lift)) (ℓ₁, ℓ₂) ∂(κ_snd ℓ₁)
                = ∫⁻ _ℓ₂, (0 : ℝ≥0∞) ∂(κ_snd ℓ₁) := lintegral_congr fun _ => by simp [h1]
              _ = 0 := lintegral_zero
        simp_rw [hcomb]
        rw [← Measure.lintegral_compProd ((Kernel.measurable_kernel_prodMk_left hSl_m).indicator (hA.prod MeasurableSet.univ)),
          ← hQ₁_pair]
        have hset : ∀ p, (A ×ˢ univ).indicator (fun q => P_12.condKernel q (Prod.mk q ⁻¹' S_lift)) p =
            P_12.condKernel p (Prod.mk p ⁻¹' ((A ×ˢ univ) ×ˢ univ ∩ S_lift)) := fun p => by
          by_cases hp : p ∈ A ×ˢ univ
          · rw [indicator_of_mem hp]; congr 1; ext c; simp [hp]
          · rw [indicator_of_notMem hp]
            have hempty : Prod.mk p ⁻¹' ((A ×ˢ univ) ×ˢ univ ∩ S_lift) = ∅ := by ext c; simp [hp]
            rw [hempty, measure_empty]
        simp_rw [hset]
        rw [← Measure.compProd_apply (((hA.prod MeasurableSet.univ).prod MeasurableSet.univ).inter hSl_m),
          Measure.disintegrate P_12 P_12.condKernel]
      rw [hlhs, hrhs]
    have hall := ae_all_iff.mpr h_each
    filter_upwards [hall] with ℓ₁ hℓ₁
    have : IsProbabilityMeasure ((Q₁.condKernel ℓ₁).map Prod.swap) :=
      ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure ((Q₁.condKernel ℓ₁).snd) :=
      ⟨by rw [Measure.snd_apply MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure ((Q₁.condKernel ℓ₁).snd ⊗ₘ kernelSlice_b2b P_12.condKernel ℓ₁) :=
      ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
    exact hBLC_ext _ _ hℓ₁
  -- Step F: Apply `Step1c3.cond_ac_of_dateLift_rat_inv` at each good `ℓ₁` and lift to `P_12.fst` via `Kernel.measurableSet_absolutelyContinuous`
  let κ_proj12 := kernelMap_b2b P_12.condKernel projCrossingVol measurable_projCrossingVol
  let η_proj12 : Kernel (LabelCode × LabelCode) (ℕ × RadianTorus × ℝ) :=
    { toFun := fun p => refCrossingVolKernel γ p.1
      measurable' := (refCrossingVolKernel γ).measurable.comp measurable_fst }
  have : IsFiniteKernel η_proj12 := by
    have h0 := (isFiniteMeasure_refCrossingVolOfBool γ false).measure_univ_lt_top
    have h1 := (isFiniteMeasure_refCrossingVolOfBool γ true).measure_univ_lt_top
    refine ⟨max (refCrossingVolOfBool γ false univ) (refCrossingVolOfBool γ true univ),
      max_lt h0 h1, fun p => ?_⟩
    change refCrossingVolOfBool γ p.1.1 univ ≤ _
    cases p.1.1
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hSac_m : MeasurableSet { p : LabelCode × LabelCode | κ_proj12 p ≪ η_proj12 p } :=
    Kernel.measurableSet_absolutelyContinuous κ_proj12 η_proj12
  have hν_ac := cond_projCrossingVol_ac_of_isCrossingVolumeAC hmeas₁ hac₁
  dsimp only at hν_ac
  rw [hfst_ν_Q] at hν_ac
  have hae_comp : ∀ᵐ p ∂(Q₁.fst ⊗ₘ κ_snd), κ_proj12 p ≪ η_proj12 p := by
    rw [Measure.ae_compProd_iff hSac_m]
    filter_upwards [hℓ₁_valid, hraw_proj, hraw_fund, hraw_reg, hQ₁_fund_supp, hQ₁_hinv, hQ₁_dis, hν_ac]
      with ℓ₁ ⟨hA, ha⟩ hproj hfund hrawr hQfd hQhinv hQdis hνac
    let L₁ : RigidityLabel γ := decodeLabel ℓ₁ hA ha
    have hL₁_lbl : (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) = ℓ₁ :=
      labelCodeOf_decodeLabel ℓ₁ hA ha
    let ρ : Measure (CrossingCoord L₁.schedule × LabelCode) :=
      (Q₁.condKernel ℓ₁).map (Prod.map (codeToCoord L₁) id)
    have hmap_m : Measurable (Prod.map (codeToCoord L₁) (id : LabelCode → LabelCode)) :=
      (measurable_codeToCoord L₁).prodMap measurable_id
    have : IsProbabilityMeasure ρ :=
      ⟨by rw [Measure.map_apply hmap_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hρ_supp : ρ ((fundDomCoord L₁ ×ˢ univ)ᶜ) = 0 := by
      rw [Measure.map_apply hmap_m ((measurableSet_fundDomCoord L₁).prod MeasurableSet.univ).compl]
      refine measure_mono_null (fun x hx => ?_) hQfd
      rintro ⟨hlbl, hreg, hfd⟩
      exact hx ⟨mem_fundDomCoord_of_fundDomCode L₁ (hlbl.trans hL₁_lbl.symm) hreg hfd, trivial⟩
    have hρ_fst_ac : ρ.fst ≪ crossingRef L₁.schedule := by
      have hraw_ac_coord : (P_raw₁.condKernel ℓ₁).map (codeToCoord L₁) ≪ crossingRef L₁.schedule := by
        refine ac_codeToCoord_of_projCrossingVol_ac L₁ ?_ ?_
        · refine measure_mono_null (fun c hc => ?_) hrawr
          rintro ⟨hlbl, hreg⟩; exact hc (regular_of_isRegCode_label (hlbl.trans hL₁_lbl.symm) hreg).1
        · rw [hproj]; change ν₁.condKernel ℓ₁ ≪ refCrossingVolKernel γ (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier)
          rw [hL₁_lbl]; exact hνac
      have hρ_fst_eq : ρ.fst = ((P_raw₁.condKernel ℓ₁).map (codeToCoord L₁)).map (toFundDom L₁) := by
        have h1 : ρ.fst = (Q₁.condKernel ℓ₁).fst.map (codeToCoord L₁) := by
          ext E hE
          rw [Measure.fst_apply hE, Measure.map_apply hmap_m (measurable_fst hE),
            Measure.map_apply (measurable_codeToCoord L₁) hE, Measure.fst_apply (measurable_codeToCoord L₁ hE)]
          rfl
        rw [h1, ← hfund, Measure.map_map (measurable_codeToCoord L₁) (measurable_codeToFund γ),
          Measure.map_map (measurable_toFundDom L₁) (measurable_codeToCoord L₁)]
        refine Measure.map_congr ?_
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun c hc => ?_) hrawr
        rintro ⟨hlbl, hreg⟩; apply hc
        obtain ⟨_, hreg_set, henc, _⟩ := regular_of_isRegCode_label (hlbl.trans hL₁_lbl.symm) hreg
        change codeToCoord L₁ (codeToFund γ c) = toFundDom L₁ (codeToCoord L₁ c)
        conv_lhs => rw [← henc]
        rw [codeToFund_coordToCode L₁ hreg_set, codeToCoord_coordToCode]
      rw [hρ_fst_eq]
      exact ac_toFundDom_crossingRef L₁ hraw_ac_coord
    have hρ_hinv : ∀ r : ℚ,
        ρ.map (fun x : CrossingCoord L₁.schedule × LabelCode => (toFundDom L₁ (heightShiftCoord (r : ℝ) x.1), x.2)) = ρ := fun r => by
      have hhr : Measurable (heightShiftCoord (d := L₁.schedule) (r : ℝ)) :=
        measurable_fst.prodMk (measurable_snd.add measurable_const)
      have hm_lhs : Measurable (fun x : CrossingCoord L₁.schedule × LabelCode => (toFundDom L₁ (heightShiftCoord (r : ℝ) x.1), x.2)) :=
        ((measurable_toFundDom L₁).comp (hhr.comp measurable_fst)).prodMk measurable_snd
      have hm_T : Measurable (fun x : CrossingCode × LabelCode => (codeToFund γ (codeHeightShift (r : ℝ) x.1), x.2)) :=
        ((measurable_codeToFund γ).comp ((measurable_codeHeightShift (r : ℝ)).comp measurable_fst)).prodMk measurable_snd
      dsimp only [ρ]
      rw [Measure.map_map hm_lhs hmap_m]
      conv_rhs => rw [← hQhinv r, Measure.map_map hmap_m hm_T]
      refine Measure.map_congr ?_
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx => ?_) hQfd
      rintro ⟨hlbl, hreg, _⟩; apply hx
      obtain ⟨_, hreg_set, henc, _⟩ := regular_of_isRegCode_label (hlbl.trans hL₁_lbl.symm) hreg
      have hreg_h : (heightShiftCoord (r : ℝ) (codeToCoord L₁ x.1)).1.1 ∈ scheduleRegSet L₁.scale L₁.schedule := hreg_set
      change (toFundDom L₁ (heightShiftCoord (r : ℝ) (codeToCoord L₁ x.1)), x.2) =
        (codeToCoord L₁ (codeToFund γ (codeHeightShift (r : ℝ) x.1)), x.2)
      congr 1
      conv_rhs => rw [← henc]
      rw [codeHeightShift_coordToCode, codeToFund_coordToCode L₁ hreg_h, codeToCoord_coordToCode]
    have hcond_ac := cond_ac_of_dateLift_rat_inv L₁ ρ hρ_supp hρ_fst_ac hρ_hinv
    -- Identify `(ρ.map Prod.swap).condKernel ℓ₂` with `(P_12.condKernel (ℓ₁, ℓ₂)).map (codeToCoord L₁)`
    let τ_coord := kernelMap_b2b (kernelSlice_b2b P_12.condKernel ℓ₁) (codeToCoord L₁) (measurable_codeToCoord L₁)
    have hρ_snd_eq : ρ.snd = (Q₁.condKernel ℓ₁).snd := by
      ext s hs; rw [Measure.snd_apply hs, Measure.snd_apply hs, Measure.map_apply hmap_m (measurable_snd hs)]; rfl
    have hρ_swap_comp : ρ.map Prod.swap = (ρ.map Prod.swap).fst ⊗ₘ τ_coord := by
      have hfst_sw : (ρ.map Prod.swap).fst = (Q₁.condKernel ℓ₁).snd := by rw [Measure.fst_map_swap, hρ_snd_eq]
      refine Measure.ext_prod fun {F E} hF hE => ?_
      rw [Measure.compProd_apply_prod hF hE, hfst_sw, Measure.map_apply measurable_swap (hF.prod hE)]
      dsimp only [ρ]
      rw [Measure.map_apply hmap_m (measurable_swap (hF.prod hE))]
      have h1 : (Prod.map (codeToCoord L₁) id) ⁻¹' (Prod.swap ⁻¹' (F ×ˢ E)) =
          Prod.swap ⁻¹' (F ×ˢ (codeToCoord L₁ ⁻¹' E)) := by ext ⟨c, ℓ₂⟩; simp
      rw [h1, ← Measure.map_apply measurable_swap (hF.prod (measurable_codeToCoord L₁ hE)), hQdis,
        Measure.compProd_apply_prod hF (measurable_codeToCoord L₁ hE)]
      refine setLIntegral_congr_fun hF fun ℓ₂ _ => ?_
      exact (Measure.map_apply (measurable_codeToCoord L₁) hE).symm
    have huniq := eq_condKernel_of_measure_eq_compProd (ρ := ρ.map Prod.swap) τ_coord hρ_swap_comp
    rw [Measure.fst_map_swap, hρ_snd_eq] at huniq
    rw [hρ_snd_eq] at hcond_ac
    -- Also transfer `hQfd` to `κ_snd ℓ₁`-a.e. `ℓ₂`
    have hP12_reg_ℓ₂ : ∀ᵐ ℓ₂ ∂(κ_snd ℓ₁),
        P_12.condKernel (ℓ₁, ℓ₂) { c : CrossingCode | ¬ (labelCodeOf c = ℓ₁ ∧ IsRegCode γ c) } = 0 := by
      let B_bad : Set (LabelCode × CrossingCode) := { x | ¬ (labelCodeOf x.2 = ℓ₁ ∧ IsRegCode γ x.2) }
      have hBb_m : MeasurableSet B_bad :=
        ((measurableSet_eq_fun (measurable_labelCodeOf.comp measurable_snd) measurable_const).inter
          (measurable_snd (measurableSet_isRegCode γ))).compl
      have h0 : ((Q₁.condKernel ℓ₁).map Prod.swap) B_bad = 0 := by
        rw [Measure.map_apply measurable_swap hBb_m]
        refine measure_mono_null (fun x hx => ?_) hQfd
        rintro ⟨hlbl, hreg, _⟩; exact hx ⟨hlbl, hreg⟩
      rw [hQdis, Measure.compProd_apply hBb_m] at h0
      exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hBb_m)).mp h0
    filter_upwards [hcond_ac, huniq, hP12_reg_ℓ₂] with ℓ₂ hac2 hu2 hreg2
    rw [← hu2] at hac2
    change (P_12.condKernel (ℓ₁, ℓ₂)).map (codeToCoord L₁) ≪ _ at hac2
    change (P_12.condKernel (ℓ₁, ℓ₂)).map projCrossingVol ≪ refCrossingVolOfBool γ ℓ₁.1
    rw [← hL₁_lbl]
    exact projCrossingVol_ac_of_coord_ac L₁ (by rwa [hL₁_lbl]) (by rwa [hL₁_lbl])
  rw [← hQ₁_pair] at hae_comp
  rw [hfst_12_pair] at hae_comp hP12_fund_supp
  filter_upwards [hae_comp, hP12_fund_supp, hP12_eq_pair] with p hp_ac ⟨hA, ha, hp_supp⟩ hp_eq
  refine ⟨hA, ha, fun hA' ha' => ?_⟩
  intro L₁
  have hL₁_lbl : (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) = p.1 :=
    labelCodeOf_decodeLabel p.1 hA' ha'
  rw [← hp_eq]
  have hac_full : (P_12.condKernel p).map (codeToCoord L₁) ≪ crossingRef L₁.schedule := by
    refine ac_codeToCoord_of_projCrossingVol_ac L₁ ?_ ?_
    · refine measure_mono_null (fun c hc => ?_) hp_supp
      rintro ⟨hlbl, hreg, _⟩; exact hc (regular_of_isRegCode_label (hlbl.trans hL₁_lbl.symm) hreg).1
    · change κ_proj12 p ≪ refCrossingVolKernel γ (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier)
      rw [hL₁_lbl]; exact hp_ac
  intro E hE0
  obtain ⟨E', hEE', hE'_m, hE'_0⟩ := exists_measurable_superset_of_null hE0
  refine measure_mono_null hEE' ?_
  rw [Measure.restrict_apply hE'_m] at hE'_0
  have h1 : ((P_12.condKernel p).map (codeToCoord L₁)) (E' ∩ fundDomCoord L₁) = 0 := hac_full hE'_0
  have h2 : ((P_12.condKernel p).map (codeToCoord L₁)) (fundDomCoord L₁)ᶜ = 0 := by
    rw [Measure.map_apply (measurable_codeToCoord L₁) (measurableSet_fundDomCoord L₁).compl]
    refine measure_mono_null (fun c hc => ?_) hp_supp
    rintro ⟨hlbl, hreg, hfd⟩
    exact hc (mem_fundDomCoord_of_fundDomCode L₁ (hlbl.trans hL₁_lbl.symm) hreg hfd)
  refine measure_mono_null (s := E') (t := (E' ∩ fundDomCoord L₁) ∪ (fundDomCoord L₁)ᶜ)
    (fun q hq => by by_cases h : q ∈ fundDomCoord L₁; exact Or.inl ⟨hq, h⟩; exact Or.inr h)
    (measure_union_null h1 h2)

end SmallParameterStandardMap.Rigidity.R11
