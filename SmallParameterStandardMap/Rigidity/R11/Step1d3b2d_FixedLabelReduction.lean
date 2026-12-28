module

public import SmallParameterStandardMap.Rigidity.R11.Step1d3b2c_FixedLabelLaw

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1d3b2d): Stage 1 Completion (`exists_fixedLabelMatchLaw_of_pos_ne`)

Completes Stage 1 of `R11`: given any `M : CrossingMatchLaw γ (D_exc_R08 γ hγ)` that assigns
positive probability to unequal labels, conditioning `(codeToFund X₁, codeToFund X₂)` on the
label pair `(ℓ₁, ℓ₂)` yields two distinct labels `L₁, L₂ : RigidityLabel γ` with scales outside
`D_exc_R08 γ hγ` and a `FixedLabelMatchLaw γ L₁ L₂`.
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

private lemma labelCodeOf_decodeLabel_b2d {γ : ℝ} (ℓ : LabelCode) (hA : 0 < ℓ.2.1) (ha : ℓ.2.2 ≠ 0) :
    ((decodeLabel (γ := γ) ℓ hA ha).schedule.isAlternating,
      (decodeLabel (γ := γ) ℓ hA ha).scale,
      (decodeLabel (γ := γ) ℓ hA ha).multiplier) = ℓ := by
  rcases ℓ with ⟨b, A, a⟩; cases b <;> rfl

private lemma measurable_measure_slice_right_b2d {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] {S : Set (α × β)} (hS : MeasurableSet S) :
    Measurable (fun b : β => μ ((fun a : α => (a, b)) ⁻¹' S)) := by
  let κ : Kernel β α := Kernel.const β μ
  have hEq : (fun b : β => μ ((fun a : α => (a, b)) ⁻¹' S)) =
      fun b => κ b (Prod.mk b ⁻¹' (Prod.swap ⁻¹' S)) := funext fun _ => rfl
  rw [hEq]
  exact Kernel.measurable_kernel_prodMk_left (measurable_swap hS)

private lemma ae_flip_prod_b2d {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {S : Set (α × β)} (hS : MeasurableSet S)
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, (a, b) ∈ S) :
    ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, (a, b) ∈ S := by
  have hprod0 : (μ.prod ν) Sᶜ = 0 := by
    rw [Measure.prod_apply hS.compl]
    have h0 : (fun a => ν (Prod.mk a ⁻¹' Sᶜ)) =ᵐ[μ] (fun _ => (0 : ℝ≥0∞)) := by
      filter_upwards [h] with a ha
      exact ae_iff.mp ha
    rw [lintegral_congr_ae h0, lintegral_zero]
  rw [Measure.prod_apply_symm hS.compl] at hprod0
  have hae := (lintegral_eq_zero_iff (measurable_measure_slice_right_b2d μ hS.compl)).mp hprod0
  filter_upwards [hae] with b hb
  exact ae_iff.mpr hb

private lemma pairMap_measurable_b2d {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X₁ X₂ : Ω → LabeledCrossing γ} (hmeas₁ : MeasurableCrossingRV X₁) (hmeas₂ : MeasurableCrossingRV X₂) :
    Measurable (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
      (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode))) :=
  ((measurable_labelCodeOf.comp hmeas₁).prodMk (measurable_labelCodeOf.comp hmeas₂)).prodMk
    (((measurable_codeToFund γ).comp hmeas₁).prodMk ((measurable_codeToFund γ).comp hmeas₂))

private lemma cond_side2_ac_b2d {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {π : Measure Ω} [IsProbabilityMeasure π]
    {X₁ X₂ : Ω → LabeledCrossing γ}
    (hmeas₁ : MeasurableCrossingRV X₁) (hmeas₂ : MeasurableCrossingRV X₂)
    (hreg₂ : ∀ᵐ ω ∂π, ∃ χ₂ : ℝ, IsScheduleRegular (X₂ ω).label.scale (X₂ ω).label.schedule
      (X₂ ω).point (X₂ ω).E (X₂ ω).Y χ₂)
    (hac₂ : IsCrossingVolumeAC π X₂)
    (hinv : ∀ (r : ℚ) (S : Set (CrossingCode × CrossingCode)),
      MeasurableSet S → IsDateInvariantPairSet γ S →
      π { ω | (((X₁ ω).heightShift (r : ℝ)).encode, ((X₂ ω).heightShift (r : ℝ)).encode) ∈ S } =
        π { ω | ((X₁ ω).encode, (X₂ ω).encode) ∈ S }) :
    let P_pair : Measure ((LabelCode × LabelCode) × (CrossingCode × CrossingCode)) :=
      π.map (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
        (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode)))
    ∀ᵐ p ∂P_pair.fst,
      0 < p.2.2.1 ∧ p.2.2.2 ≠ 0 ∧
      ∀ (hA : 0 < p.2.2.1) (ha : p.2.2.2 ≠ 0),
        let L₂ : RigidityLabel γ := decodeLabel p.2 hA ha
        ((P_pair.condKernel p).snd.map (codeToCoord L₂)) ≪
          (crossingRef L₂.schedule).restrict (fundDomCoord L₂) := by
  intro P_pair
  have hΦ_m := pairMap_measurable_b2d hmeas₁ hmeas₂
  have : IsProbabilityMeasure P_pair :=
    ⟨by rw [Measure.map_apply hΦ_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hinv_sw : ∀ (r : ℚ) (S : Set (CrossingCode × CrossingCode)),
      MeasurableSet S → IsDateInvariantPairSet γ S →
      π { ω | (((X₂ ω).heightShift (r : ℝ)).encode, ((X₁ ω).heightShift (r : ℝ)).encode) ∈ S } =
        π { ω | ((X₂ ω).encode, (X₁ ω).encode) ∈ S } := fun r S hS hSinv =>
    hinv r (Prod.swap ⁻¹' S) (measurable_swap hS) (fun Y₁ Y₂ n₁ n₂ => hSinv Y₂ Y₁ n₂ n₁)
  have hAC₂_sw := cond_side1_ac_of_crossingVolumeAC hmeas₂ hmeas₁ hreg₂ hac₂ hinv_sw
  dsimp only at hAC₂_sw
  let P_sw : Measure ((LabelCode × LabelCode) × (CrossingCode × CrossingCode)) :=
    π.map (fun ω => ((labelCodeOf (X₂ ω).encode, labelCodeOf (X₁ ω).encode),
      (codeToFund γ (X₂ ω).encode, codeToFund γ (X₁ ω).encode)))
  have hPsw_eq : P_sw = P_pair.map (Prod.map Prod.swap Prod.swap) := by
    rw [Measure.map_map (measurable_swap.prodMap measurable_swap) hΦ_m]; rfl
  have hPsw_fst : P_sw.fst = P_pair.fst.map Prod.swap := by
    ext A hA
    rw [Measure.fst_apply hA, Measure.map_apply measurable_swap hA, Measure.fst_apply (measurable_swap hA),
      hPsw_eq, Measure.map_apply (measurable_swap.prodMap measurable_swap) (measurable_fst hA)]
    rfl
  have : IsProbabilityMeasure P_sw := by
    rw [hPsw_eq]
    exact ⟨by rw [Measure.map_apply (measurable_swap.prodMap measurable_swap) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let κ_sw : Kernel (LabelCode × LabelCode) (CrossingCode × CrossingCode) :=
    { toFun := fun q => (P_pair.condKernel q.swap).map Prod.swap
      measurable' := (Measure.measurable_map _ measurable_swap).comp (P_pair.condKernel.measurable.comp measurable_swap) }
  have : IsMarkovKernel κ_sw := ⟨fun q => ⟨by
    change (P_pair.condKernel q.swap).map Prod.swap univ = 1
    rw [Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  have hcomp_sw : P_sw = P_sw.fst ⊗ₘ κ_sw := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB, hPsw_fst,
      setLIntegral_map hA (Kernel.measurable_coe κ_sw hB) measurable_swap]
    have h1 : ∀ p : LabelCode × LabelCode, κ_sw p.swap B = P_pair.condKernel p (Prod.swap ⁻¹' B) := fun p => by
      change (P_pair.condKernel p.swap.swap).map Prod.swap B = _
      rw [Prod.swap_swap, Measure.map_apply measurable_swap hB]
    simp_rw [h1]
    rw [← Measure.compProd_apply_prod (measurable_swap hA) (measurable_swap hB),
      Measure.disintegrate P_pair P_pair.condKernel,
      hPsw_eq, Measure.map_apply (measurable_swap.prodMap measurable_swap) (hA.prod hB)]
    rfl
  have huniq_sw := eq_condKernel_of_measure_eq_compProd (ρ := P_sw) κ_sw hcomp_sw
  have hcomb_sw : ∀ᵐ q ∂P_pair.fst.map Prod.swap,
      κ_sw q = P_sw.condKernel q ∧
      0 < q.1.2.1 ∧ q.1.2.2 ≠ 0 ∧
      ∀ (hA : 0 < q.1.2.1) (ha : q.1.2.2 ≠ 0),
        let L₂ : RigidityLabel γ := decodeLabel q.1 hA ha
        ((P_sw.condKernel q).fst.map (codeToCoord L₂)) ≪
          (crossingRef L₂.schedule).restrict (fundDomCoord L₂) := by
    rw [← hPsw_fst]
    filter_upwards [huniq_sw, hAC₂_sw] with q h1 h2; exact ⟨h1, h2⟩
  have hback : ∀ {Q : LabelCode × LabelCode → Prop},
      (∀ᵐ q ∂P_pair.fst.map Prod.swap, Q q) → ∀ᵐ p ∂P_pair.fst, Q p.swap := fun {Q} hQ => by
    obtain ⟨N, hN_sub, hN_m, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hQ)
    rw [Measure.map_apply measurable_swap hN_m] at hN0
    rw [ae_iff]
    exact measure_mono_null (fun p hp => show p.swap ∈ N from hN_sub hp) hN0
  filter_upwards [hback hcomb_sw] with p ⟨hu, hA, ha, hac⟩
  refine ⟨hA, ha, fun hA' ha' => ?_⟩
  intro L₂
  have hfst_eq : (P_sw.condKernel p.swap).fst = (P_pair.condKernel p).snd := by
    rw [← hu]
    change ((P_pair.condKernel p.swap.swap).map Prod.swap).fst = (P_pair.condKernel p).snd
    rw [Prod.swap_swap, Measure.fst_map_swap]
  rw [← hfst_eq]
  exact hac hA' ha'

private lemma cond_supp_and_shear_b2d {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ} {D_exc : Set ℝ}
    (hD_m : MeasurableSet D_exc) {π : Measure Ω} [IsProbabilityMeasure π]
    {X₁ X₂ : Ω → LabeledCrossing γ}
    (hmeas₁ : MeasurableCrossingRV X₁) (hmeas₂ : MeasurableCrossingRV X₂)
    (hreg_scale : ∀ᵐ ω ∂π,
      (X₁ ω).label.scale ∉ D_exc ∧ (X₂ ω).label.scale ∉ D_exc ∧
      (∃ χ₁ : ℝ, IsScheduleRegular (X₁ ω).label.scale (X₁ ω).label.schedule (X₁ ω).point (X₁ ω).E (X₁ ω).Y χ₁) ∧
      (∃ χ₂ : ℝ, IsScheduleRegular (X₂ ω).label.scale (X₂ ω).label.schedule (X₂ ω).point (X₂ ω).E (X₂ ω).Y χ₂))
    (ham_ae : ∀ᵐ ω ∂π, AnalyticMatchCrossing (X₁ ω) (X₂ ω)) :
    let P_pair : Measure ((LabelCode × LabelCode) × (CrossingCode × CrossingCode)) :=
      π.map (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
        (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode)))
    ∀ᵐ p ∂P_pair.fst,
      p.1.2.1 ∉ D_exc ∧ p.2.2.1 ∉ D_exc ∧
      P_pair.condKernel p { c : CrossingCode × CrossingCode |
        labelCodeOf c.1 = p.1 ∧ labelCodeOf c.2 = p.2 ∧
        IsRegCode γ c.1 ∧ IsRegCode γ c.2 ∧
        c.1 ∈ fundDomCode γ ∧ c.2 ∈ fundDomCode γ }ᶜ = 0 ∧
      ∀ᵐ c ∂P_pair.condKernel p, HasAnalyticShearMatch γ c := by
  intro P_pair
  have hΦ_m := pairMap_measurable_b2d hmeas₁ hmeas₂
  have : IsProbabilityMeasure P_pair :=
    ⟨by rw [Measure.map_apply hΦ_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let G_supp : Set ((LabelCode × LabelCode) × (CrossingCode × CrossingCode)) :=
    { x | x.1.1.2.1 ∉ D_exc ∧ x.1.2.2.1 ∉ D_exc ∧
      labelCodeOf x.2.1 = x.1.1 ∧ labelCodeOf x.2.2 = x.1.2 ∧
      IsRegCode γ x.2.1 ∧ IsRegCode γ x.2.2 ∧
      x.2.1 ∈ fundDomCode γ ∧ x.2.2 ∈ fundDomCode γ ∧
      HasAnalyticShearMatch γ x.2 }
  have hGs_m : MeasurableSet G_supp :=
    (((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))) hD_m).compl).inter
    ((((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))) hD_m).compl).inter
    ((measurableSet_eq_fun (measurable_labelCodeOf.comp (measurable_fst.comp measurable_snd)) (measurable_fst.comp measurable_fst)).inter
    ((measurableSet_eq_fun (measurable_labelCodeOf.comp (measurable_snd.comp measurable_snd)) (measurable_snd.comp measurable_fst)).inter
    (((measurable_fst.comp measurable_snd) (measurableSet_isRegCode γ)).inter
    (((measurable_snd.comp measurable_snd) (measurableSet_isRegCode γ)).inter
    (((measurable_fst.comp measurable_snd) (measurableSet_fundDomCode γ)).inter
    (((measurable_snd.comp measurable_snd) (measurableSet_fundDomCode γ)).inter
    (measurable_snd (measurableSet_hasAnalyticShearMatch γ)))))))))
  have hP_G0 : P_pair G_suppᶜ = 0 := by
    rw [Measure.map_apply hΦ_m hGs_m.compl]
    have hgood : ∀ᵐ ω ∂π,
        ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
          (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode)) ∈ G_supp := by
      filter_upwards [hreg_scale, ham_ae] with ω ⟨hD₁, hD₂, ⟨χ₁, hr₁⟩, ⟨χ₂, hr₂⟩⟩ ham
      obtain ⟨n₁, hn₁⟩ := exists_shiftDate_eq_codeToFund (X₁ ω) hr₁
      obtain ⟨n₂, hn₂⟩ := exists_shiftDate_eq_codeToFund (X₂ ω) hr₂
      have hfd : ∀ (X : LabeledCrossing γ) {χ : ℝ},
          IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ →
          codeToFund γ X.encode ∈ fundDomCode γ := fun X {χ} hr => by
        have h1 := codeToCoord_encode_of_label (L := X.label) rfl hr
        rw [← h1.1, codeToFund_coordToCode X.label h1.2.2]
        have hfd := toFundDom_mem_fundDomCoord X.label h1.2.2
        refine ⟨hfd.2.1, fun k => ?_⟩
        have hsh := codeShift_coordToCode X.label hfd.1 ((k + 1 : ℕ) : ℤ)
        have hE := coordE_dateShiftCoord_nat X.label.multiplier_ne_zero hfd.1 (k + 1)
        change norm2 ((codeShift γ ((k + 1 : ℕ) : ℤ) (coordToCode X.label (toFundDom X.label (codeToCoord X.label X.encode)))).2.2.2.2.2.1) ≥ 1
        rw [hsh]; dsimp only [coordToCode]; rw [hE]; exact hfd.2.2 k
      refine ⟨hD₁, hD₂, by dsimp only; rw [hn₁, labelCodeOf_shiftDate],
        by dsimp only; rw [hn₂, labelCodeOf_shiftDate],
        by dsimp only; rw [hn₁]; exact isRegCode_of_regular _ (isScheduleRegular_shiftDate hr₁ n₁),
        by dsimp only; rw [hn₂]; exact isRegCode_of_regular _ (isScheduleRegular_shiftDate hr₂ n₂),
        hfd (X₁ ω) hr₁, hfd (X₂ ω) hr₂,
        hasAnalyticShearMatch_of_analyticMatchCrossing_fund hr₁ hr₂ ham⟩
    exact measure_mono_null (fun ω hω => hω) (ae_iff.mp hgood)
  have hint0 : ∫⁻ p, P_pair.condKernel p (Prod.mk p ⁻¹' G_suppᶜ) ∂P_pair.fst = 0 := by
    rw [← Measure.compProd_apply hGs_m.compl, Measure.disintegrate P_pair P_pair.condKernel]; exact hP_G0
  have hae0 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hGs_m.compl)).mp hint0
  filter_upwards [hae0] with p hp
  have hne_p : (Prod.mk p ⁻¹' G_supp).Nonempty := by
    by_contra h
    have huniv : Prod.mk p ⁻¹' G_suppᶜ = univ := by
      ext c; simp only [mem_preimage, mem_compl_iff, mem_univ, iff_true]
      intro hc; exact h ⟨c, hc⟩
    rw [huniv, measure_univ] at hp; exact one_ne_zero hp
  obtain ⟨c₀, hc₀⟩ := hne_p
  refine ⟨hc₀.1, hc₀.2.1, ?_, ?_⟩
  · refine measure_mono_null (fun c hc => ?_) hp
    intro hG; exact hc ⟨hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2.1, hG.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.1⟩
  · rw [ae_iff]
    refine measure_mono_null (fun c hc => ?_) hp
    intro hG; exact hc hG.2.2.2.2.2.2.2.2

private lemma cond_hinv_b2d {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {π : Measure Ω} [IsProbabilityMeasure π]
    {X₁ X₂ : Ω → LabeledCrossing γ}
    (hmeas₁ : MeasurableCrossingRV X₁) (hmeas₂ : MeasurableCrossingRV X₂)
    (hreg₁ : ∀ᵐ ω ∂π, ∃ χ₁ : ℝ, IsScheduleRegular (X₁ ω).label.scale (X₁ ω).label.schedule (X₁ ω).point (X₁ ω).E (X₁ ω).Y χ₁)
    (hreg₂ : ∀ᵐ ω ∂π, ∃ χ₂ : ℝ, IsScheduleRegular (X₂ ω).label.scale (X₂ ω).label.schedule (X₂ ω).point (X₂ ω).E (X₂ ω).Y χ₂)
    (hinv : ∀ (r : ℚ) (S : Set (CrossingCode × CrossingCode)),
      MeasurableSet S → IsDateInvariantPairSet γ S →
      π { ω | (((X₁ ω).heightShift (r : ℝ)).encode, ((X₂ ω).heightShift (r : ℝ)).encode) ∈ S } =
        π { ω | ((X₁ ω).encode, (X₂ ω).encode) ∈ S }) :
    let P_pair : Measure ((LabelCode × LabelCode) × (CrossingCode × CrossingCode)) :=
      π.map (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
        (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode)))
    ∀ᵐ p ∂P_pair.fst, ∀ r : ℚ,
      (P_pair.condKernel p).map (fun c => (codeToFund γ (codeHeightShift (r : ℝ) c.1),
        codeToFund γ (codeHeightShift (r : ℝ) c.2))) = P_pair.condKernel p := by
  intro P_pair
  have hΦ_m := pairMap_measurable_b2d hmeas₁ hmeas₂
  have : IsProbabilityMeasure P_pair :=
    ⟨by rw [Measure.map_apply hΦ_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hnc_CC : ¬ Countable (CrossingCode × CrossingCode) := fun _ =>
    not_countable_crossingCode (Function.Injective.countable (f := fun c : CrossingCode => (c, c))
      (fun _ _ h => (Prod.mk.inj h).1))
  obtain ⟨B_CC, hBCC_m, hBCC_ext⟩ := exists_countable_piSystem_prob_ext hnc_CC
  have h_each : ∀ (r : ℚ) (k : ℕ), ∀ᵐ p ∂P_pair.fst,
      (P_pair.condKernel p).map (fun c => (codeToFund γ (codeHeightShift (r : ℝ) c.1),
        codeToFund γ (codeHeightShift (r : ℝ) c.2))) (B_CC k) = P_pair.condKernel p (B_CC k) := fun r k => by
    let H : CrossingCode × CrossingCode → CrossingCode × CrossingCode :=
      fun c => (codeToFund γ (codeHeightShift (r : ℝ) c.1), codeToFund γ (codeHeightShift (r : ℝ) c.2))
    have hH_m : Measurable H :=
      ((measurable_codeToFund γ).comp ((measurable_codeHeightShift (r : ℝ)).comp measurable_fst)).prodMk
        ((measurable_codeToFund γ).comp ((measurable_codeHeightShift (r : ℝ)).comp measurable_snd))
    have hf1 : Measurable (fun p => (P_pair.condKernel p).map H (B_CC k)) := by
      have : (fun p => (P_pair.condKernel p).map H (B_CC k)) = fun p => P_pair.condKernel p (H ⁻¹' B_CC k) :=
        funext fun _ => Measure.map_apply hH_m (hBCC_m k)
      rw [this]; exact Kernel.measurable_coe _ (hH_m (hBCC_m k))
    have hf2 : Measurable (fun p => P_pair.condKernel p (B_CC k)) := Kernel.measurable_coe _ (hBCC_m k)
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf1 hf2 fun A hA _ => ?_
    change ∫⁻ p in A, (P_pair.condKernel p).map H (B_CC k) ∂P_pair.fst = _
    have hval : ∀ p, (P_pair.condKernel p).map H (B_CC k) = P_pair.condKernel p (H ⁻¹' B_CC k) :=
      fun _ => Measure.map_apply hH_m (hBCC_m k)
    simp_rw [hval]
    rw [← Measure.compProd_apply_prod hA (hH_m (hBCC_m k)), ← Measure.compProd_apply_prod hA (hBCC_m k),
      Measure.disintegrate P_pair P_pair.condKernel,
      Measure.map_apply hΦ_m (hA.prod (hH_m (hBCC_m k))), Measure.map_apply hΦ_m (hA.prod (hBCC_m k))]
    let S_pair : Set (CrossingCode × CrossingCode) :=
      { c | (labelCodeOf c.1, labelCodeOf c.2) ∈ A ∧ (codeToFund γ c.1, codeToFund γ c.2) ∈ B_CC k }
    have hSp_m : MeasurableSet S_pair :=
      (((measurable_labelCodeOf.comp measurable_fst).prodMk (measurable_labelCodeOf.comp measurable_snd)) hA).inter
        ((((measurable_codeToFund γ).comp measurable_fst).prodMk ((measurable_codeToFund γ).comp measurable_snd)) (hBCC_m k))
    have hSp_inv : IsDateInvariantPairSet γ S_pair := fun Y₁ Y₂ n₁ n₂ => by
      simp only [S_pair, mem_ofPred_eq, codeToFund_shiftDate, labelCodeOf_shiftDate]
    have hpre_rhs : (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
        (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode))) ⁻¹' (A ×ˢ B_CC k) =
        { ω | ((X₁ ω).encode, (X₂ ω).encode) ∈ S_pair } := rfl
    have hpre_lhs : (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
        (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode))) ⁻¹' (A ×ˢ (H ⁻¹' B_CC k)) =ᵐ[π]
        { ω | (((X₁ ω).heightShift (r : ℝ)).encode, ((X₂ ω).heightShift (r : ℝ)).encode) ∈ S_pair } := by
      filter_upwards [hreg₁, hreg₂] with ω ⟨χ₁, hr₁⟩ ⟨χ₂, hr₂⟩
      change ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode) ∈ A ∧
          (codeToFund γ (codeHeightShift (r : ℝ) (codeToFund γ (X₁ ω).encode)),
            codeToFund γ (codeHeightShift (r : ℝ) (codeToFund γ (X₂ ω).encode))) ∈ B_CC k) ↔
        ((labelCodeOf ((X₁ ω).heightShift (r : ℝ)).encode, labelCodeOf ((X₂ ω).heightShift (r : ℝ)).encode) ∈ A ∧
          (codeToFund γ ((X₁ ω).heightShift (r : ℝ)).encode,
            codeToFund γ ((X₂ ω).heightShift (r : ℝ)).encode) ∈ B_CC k)
      rw [codeToFund_heightShift_codeToFund (r : ℝ) hr₁, codeToFund_heightShift_codeToFund (r : ℝ) hr₂]; rfl
    rw [measure_congr hpre_lhs, hpre_rhs, hinv r S_pair hSp_m hSp_inv]
  have hall := ae_all_iff.mpr fun r => ae_all_iff.mpr fun k => h_each r k
  filter_upwards [hall] with p hp r
  let H : CrossingCode × CrossingCode → CrossingCode × CrossingCode :=
    fun c => (codeToFund γ (codeHeightShift (r : ℝ) c.1), codeToFund γ (codeHeightShift (r : ℝ) c.2))
  have hH_m : Measurable H :=
    ((measurable_codeToFund γ).comp ((measurable_codeHeightShift (r : ℝ)).comp measurable_fst)).prodMk
      ((measurable_codeToFund γ).comp ((measurable_codeHeightShift (r : ℝ)).comp measurable_snd))
  have : IsProbabilityMeasure ((P_pair.condKernel p).map H) :=
    ⟨by rw [Measure.map_apply hH_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact hBCC_ext _ _ (hp r)

private lemma measurable_kernel_map_param_b2d {α β δ ε : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ] [MeasurableSpace ε]
    (κ : Kernel β δ) [IsMarkovKernel κ]
    (f : α × δ → ε) (hf : Measurable f)
    {B : Set ε} (hB : MeasurableSet B) :
    Measurable (fun ab : α × β => (κ ab.2).map (fun d => f (ab.1, d)) B) := by
  let E : Set ((α × β) × δ) := { x | f (x.1.1, x.2) ∈ B }
  have hE_m : MeasurableSet E := (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) hB
  let κ_lift : Kernel (α × β) δ :=
    { toFun := fun ab => κ ab.2, measurable' := κ.measurable.comp measurable_snd }
  have : IsMarkovKernel κ_lift := ⟨fun ab => ⟨by change κ ab.2 univ = 1; exact measure_univ⟩⟩
  have hEq : (fun ab : α × β => (κ ab.2).map (fun d => f (ab.1, d)) B) = fun ab => κ_lift ab (Prod.mk ab ⁻¹' E) :=
    funext fun ab => by
      have hfab : Measurable (fun d : δ => f (ab.1, d)) := hf.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hfab hB]; rfl
  rw [hEq]
  exact Kernel.measurable_kernel_prodMk_left hE_m

private lemma measurable_stableShiftFund_pair_b2d (γ : ℝ) :
    Measurable (fun tc : ℝ × (CrossingCode × CrossingCode) =>
      (stableShiftFund γ tc.1 tc.2.1, stableShiftFund γ tc.1 tc.2.2)) := by
  have h1 : Measurable (fun tc : ℝ × (CrossingCode × CrossingCode) => stableShiftFund γ tc.1 tc.2.1) := by
    convert (measurable_stableShiftFund γ).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) using 1
    funext tc; rfl
  have h2 : Measurable (fun tc : ℝ × (CrossingCode × CrossingCode) => stableShiftFund γ tc.1 tc.2.2) := by
    convert (measurable_stableShiftFund γ).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) using 1
    funext tc; rfl
  exact h1.prodMk h2

private lemma measurable_stableShiftFund_pair_at_b2d (γ t : ℝ) :
    Measurable (fun c : CrossingCode × CrossingCode =>
      (stableShiftFund γ t c.1, stableShiftFund γ t c.2)) := by
  convert (measurable_stableShiftFund_pair_b2d γ).comp (measurable_const.prodMk measurable_id) using 1
  funext c; rfl

private lemma cond_sinv_b2d {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {π : Measure Ω} [IsProbabilityMeasure π]
    {X₁ X₂ : Ω → LabeledCrossing γ}
    (hmeas₁ : MeasurableCrossingRV X₁) (hmeas₂ : MeasurableCrossingRV X₂)
    (hreg₁ : ∀ᵐ ω ∂π, ∃ χ₁ : ℝ, IsScheduleRegular (X₁ ω).label.scale (X₁ ω).label.schedule (X₁ ω).point (X₁ ω).E (X₁ ω).Y χ₁)
    (hreg₂ : ∀ᵐ ω ∂π, ∃ χ₂ : ℝ, IsScheduleRegular (X₂ ω).label.scale (X₂ ω).label.schedule (X₂ ω).point (X₂ ω).E (X₂ ω).Y χ₂)
    (hsinv : ∀ᵐ t ∂(volume : Measure ℝ),
      ∃ X₁_t X₂_t : Ω → LabeledCrossing γ,
        MeasurableCrossingRV X₁_t ∧ MeasurableCrossingRV X₂_t ∧
        (∀ᵐ ω ∂π, IsCanonicalRecentering (X₁ ω) (X₁_t ω) t ∧ IsCanonicalRecentering (X₂ ω) (X₂_t ω) t) ∧
        ∀ S : Set (CrossingCode × CrossingCode), MeasurableSet S → IsDateInvariantPairSet γ S →
          π { ω | ((X₁_t ω).encode, (X₂_t ω).encode) ∈ S } = π { ω | ((X₁ ω).encode, (X₂ ω).encode) ∈ S }) :
    let P_pair : Measure ((LabelCode × LabelCode) × (CrossingCode × CrossingCode)) :=
      π.map (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
        (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode)))
    ∀ᵐ p ∂P_pair.fst, ∀ᵐ t ∂(volume : Measure ℝ),
      (P_pair.condKernel p).map (fun c => (stableShiftFund γ t c.1, stableShiftFund γ t c.2)) =
        P_pair.condKernel p := by
  intro P_pair
  have hΦ_m := pairMap_measurable_b2d hmeas₁ hmeas₂
  have : IsProbabilityMeasure P_pair :=
    ⟨by rw [Measure.map_apply hΦ_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hnc_CC : ¬ Countable (CrossingCode × CrossingCode) := fun _ =>
    not_countable_crossingCode (Function.Injective.countable (f := fun c : CrossingCode => (c, c))
      (fun _ _ h => (Prod.mk.inj h).1))
  obtain ⟨B_CC, hBCC_m, hBCC_ext⟩ := exists_countable_piSystem_prob_ext hnc_CC
  have h_each : ∀ k : ℕ, ∀ᵐ p ∂P_pair.fst, ∀ᵐ t ∂(volume : Measure ℝ),
      (P_pair.condKernel p).map (fun c => (stableShiftFund γ t c.1, stableShiftFund γ t c.2)) (B_CC k) =
        P_pair.condKernel p (B_CC k) := fun k => by
    have hf_joint := measurable_kernel_map_param_b2d P_pair.condKernel
      (fun tc : ℝ × (CrossingCode × CrossingCode) => (stableShiftFund γ tc.1 tc.2.1, stableShiftFund γ tc.1 tc.2.2))
      (measurable_stableShiftFund_pair_b2d γ) (hBCC_m k)
    have hg_joint : Measurable (fun tp : ℝ × (LabelCode × LabelCode) => P_pair.condKernel tp.2 (B_CC k)) :=
      (Kernel.measurable_coe _ (hBCC_m k)).comp measurable_snd
    refine ae_flip_prod_b2d (measurableSet_eq_fun hf_joint hg_joint) ?_
    filter_upwards [hsinv] with t ⟨X₁_t, X₂_t, _, _, hrec_ae, hS_inv⟩
    let St : CrossingCode × CrossingCode → CrossingCode × CrossingCode :=
      fun c => (stableShiftFund γ t c.1, stableShiftFund γ t c.2)
    have hSt_m : Measurable St := measurable_stableShiftFund_pair_at_b2d γ t
    have hf1 : Measurable (fun p => (P_pair.condKernel p).map St (B_CC k)) := by
      have : (fun p => (P_pair.condKernel p).map St (B_CC k)) = fun p => P_pair.condKernel p (St ⁻¹' B_CC k) :=
        funext fun _ => Measure.map_apply hSt_m (hBCC_m k)
      rw [this]; exact Kernel.measurable_coe _ (hSt_m (hBCC_m k))
    have hf2 : Measurable (fun p => P_pair.condKernel p (B_CC k)) := Kernel.measurable_coe _ (hBCC_m k)
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf1 hf2 fun A hA _ => ?_
    change ∫⁻ p in A, (P_pair.condKernel p).map St (B_CC k) ∂P_pair.fst = _
    have hval : ∀ p, (P_pair.condKernel p).map St (B_CC k) = P_pair.condKernel p (St ⁻¹' B_CC k) :=
      fun _ => Measure.map_apply hSt_m (hBCC_m k)
    simp_rw [hval]
    rw [← Measure.compProd_apply_prod hA (hSt_m (hBCC_m k)), ← Measure.compProd_apply_prod hA (hBCC_m k),
      Measure.disintegrate P_pair P_pair.condKernel,
      Measure.map_apply hΦ_m (hA.prod (hSt_m (hBCC_m k))), Measure.map_apply hΦ_m (hA.prod (hBCC_m k))]
    let S_pair : Set (CrossingCode × CrossingCode) :=
      { c | (labelCodeOf c.1, labelCodeOf c.2) ∈ A ∧ (codeToFund γ c.1, codeToFund γ c.2) ∈ B_CC k }
    have hSp_m : MeasurableSet S_pair :=
      (((measurable_labelCodeOf.comp measurable_fst).prodMk (measurable_labelCodeOf.comp measurable_snd)) hA).inter
        ((((measurable_codeToFund γ).comp measurable_fst).prodMk ((measurable_codeToFund γ).comp measurable_snd)) (hBCC_m k))
    have hSp_inv : IsDateInvariantPairSet γ S_pair := fun Y₁ Y₂ n₁ n₂ => by
      simp only [S_pair, mem_ofPred_eq, codeToFund_shiftDate, labelCodeOf_shiftDate]
    have hpre_rhs : (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
        (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode))) ⁻¹' (A ×ˢ B_CC k) =
        { ω | ((X₁ ω).encode, (X₂ ω).encode) ∈ S_pair } := rfl
    have hpre_lhs : (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
        (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode))) ⁻¹' (A ×ˢ (St ⁻¹' B_CC k)) =ᵐ[π]
        { ω | ((X₁_t ω).encode, (X₂_t ω).encode) ∈ S_pair } := by
      filter_upwards [hreg₁, hreg₂, hrec_ae] with ω ⟨χ₁, hr₁⟩ ⟨χ₂, hr₂⟩ ⟨hrec₁, hrec₂⟩
      obtain ⟨n₁, hn₁⟩ := exists_shiftDate_eq_codeToFund (X₁ ω) hr₁
      obtain ⟨n₂, hn₂⟩ := exists_shiftDate_eq_codeToFund (X₂ ω) hr₂
      have hst₁ : stableShiftFund γ t (codeToFund γ (X₁ ω).encode) = codeToFund γ (X₁_t ω).encode := by
        rw [hn₁]; exact stableShiftFund_eq_of_isCanonicalRecentering (isCanonicalRecentering_shiftDate hrec₁ n₁)
      have hst₂ : stableShiftFund γ t (codeToFund γ (X₂ ω).encode) = codeToFund γ (X₂_t ω).encode := by
        rw [hn₂]; exact stableShiftFund_eq_of_isCanonicalRecentering (isCanonicalRecentering_shiftDate hrec₂ n₂)
      have hlbl₁ : labelCodeOf (X₁_t ω).encode = labelCodeOf (X₁ ω).encode := by
        obtain ⟨_, _, _, _, _, _, _, _, _, ⟨m₁, hm₁⟩⟩ := hrec₁
        rw [hm₁, labelCodeOf_shiftDate]; rfl
      have hlbl₂ : labelCodeOf (X₂_t ω).encode = labelCodeOf (X₂ ω).encode := by
        obtain ⟨_, _, _, _, _, _, _, _, _, ⟨m₂, hm₂⟩⟩ := hrec₂
        rw [hm₂, labelCodeOf_shiftDate]; rfl
      change ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode) ∈ A ∧
          (stableShiftFund γ t (codeToFund γ (X₁ ω).encode),
            stableShiftFund γ t (codeToFund γ (X₂ ω).encode)) ∈ B_CC k) ↔
        ((labelCodeOf (X₁_t ω).encode, labelCodeOf (X₂_t ω).encode) ∈ A ∧
          (codeToFund γ (X₁_t ω).encode, codeToFund γ (X₂_t ω).encode) ∈ B_CC k)
      rw [hst₁, hst₂, hlbl₁, hlbl₂]
    rw [measure_congr hpre_lhs, hpre_rhs, hS_inv S_pair hSp_m hSp_inv]
  have hall := ae_all_iff.mpr h_each
  filter_upwards [hall] with p hp
  have hall_t := ae_all_iff.mpr hp
  filter_upwards [hall_t] with t ht
  let St : CrossingCode × CrossingCode → CrossingCode × CrossingCode :=
    fun c => (stableShiftFund γ t c.1, stableShiftFund γ t c.2)
  have hSt_m : Measurable St := measurable_stableShiftFund_pair_at_b2d γ t
  have : IsProbabilityMeasure ((P_pair.condKernel p).map St) :=
    ⟨by rw [Measure.map_apply hSt_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact hBCC_ext _ _ ht

private lemma cond_creg_b2d {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {π : Measure Ω} [IsProbabilityMeasure π]
    {X₁ X₂ : Ω → LabeledCrossing γ}
    (hmeas₁ : MeasurableCrossingRV X₁) (hmeas₂ : MeasurableCrossingRV X₂)
    (hreg₁ : ∀ᵐ ω ∂π, ∃ χ₁ : ℝ, IsScheduleRegular (X₁ ω).label.scale (X₁ ω).label.schedule (X₁ ω).point (X₁ ω).E (X₁ ω).Y χ₁)
    (hreg₂ : ∀ᵐ ω ∂π, ∃ χ₂ : ℝ, IsScheduleRegular (X₂ ω).label.scale (X₂ ω).label.schedule (X₂ ω).point (X₂ ω).E (X₂ ω).Y χ₂)
    (hsinv : ∀ᵐ t ∂(volume : Measure ℝ),
      ∃ X₁_t X₂_t : Ω → LabeledCrossing γ,
        MeasurableCrossingRV X₁_t ∧ MeasurableCrossingRV X₂_t ∧
        (∀ᵐ ω ∂π, IsCanonicalRecentering (X₁ ω) (X₁_t ω) t ∧ IsCanonicalRecentering (X₂ ω) (X₂_t ω) t) ∧
        ∀ S : Set (CrossingCode × CrossingCode), MeasurableSet S → IsDateInvariantPairSet γ S →
          π { ω | ((X₁_t ω).encode, (X₂_t ω).encode) ∈ S } = π { ω | ((X₁ ω).encode, (X₂ ω).encode) ∈ S }) :
    let P_pair : Measure ((LabelCode × LabelCode) × (CrossingCode × CrossingCode)) :=
      π.map (fun ω => ((labelCodeOf (X₁ ω).encode, labelCodeOf (X₂ ω).encode),
        (codeToFund γ (X₁ ω).encode, codeToFund γ (X₂ ω).encode)))
    ∀ᵐ p ∂P_pair.fst, ∀ᵐ c ∂P_pair.condKernel p, ∀ᵐ t ∂(volume : Measure ℝ),
      IsRegCode γ (stableShiftRaw γ t c.1) ∧ IsRegCode γ (stableShiftRaw γ t c.2) := by
  intro P_pair
  have hΦ_m := pairMap_measurable_b2d hmeas₁ hmeas₂
  have : IsProbabilityMeasure P_pair :=
    ⟨by rw [Measure.map_apply hΦ_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let E_reg : Set (ℝ × (CrossingCode × CrossingCode)) :=
    { tc | IsRegCode γ (stableShiftRaw γ tc.1 tc.2.1) ∧ IsRegCode γ (stableShiftRaw γ tc.1 tc.2.2) }
  have hEr_m : MeasurableSet E_reg :=
    (((measurable_stableShiftRaw γ).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (measurableSet_isRegCode γ)).inter
    (((measurable_stableShiftRaw γ).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      (measurableSet_isRegCode γ))
  have hae_tc : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ c ∂P_pair.snd, (t, c) ∈ E_reg := by
    filter_upwards [hsinv] with t ⟨X₁_t, X₂_t, _, _, hrec_ae, _⟩
    have hEt_m : MeasurableSet { c : CrossingCode × CrossingCode | (t, c) ∈ E_reg } :=
      (measurable_const.prodMk measurable_id) hEr_m
    rw [ae_iff]
    change P_pair.snd { c | (t, c) ∈ E_reg }ᶜ = 0
    rw [Measure.snd_apply hEt_m.compl, Measure.map_apply hΦ_m (measurable_snd hEt_m.compl)]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp (hreg₁.and (hreg₂.and hrec_ae)))
    rintro ⟨⟨χ₁, hr₁⟩, ⟨χ₂, hr₂⟩, hrec₁, hrec₂⟩
    obtain ⟨n₁, hn₁⟩ := exists_shiftDate_eq_codeToFund (X₁ ω) hr₁
    obtain ⟨n₂, hn₂⟩ := exists_shiftDate_eq_codeToFund (X₂ ω) hr₂
    apply hω
    change IsRegCode γ (stableShiftRaw γ t (codeToFund γ (X₁ ω).encode)) ∧
      IsRegCode γ (stableShiftRaw γ t (codeToFund γ (X₂ ω).encode))
    rw [hn₁, hn₂]
    exact ⟨isRegCode_stableShiftRaw_of_isCanonicalRecentering (isCanonicalRecentering_shiftDate hrec₁ n₁),
      isRegCode_stableShiftRaw_of_isCanonicalRecentering (isCanonicalRecentering_shiftDate hrec₂ n₂)⟩
  have hae_ct : ∀ᵐ c ∂P_pair.snd, ∀ᵐ t ∂(volume : Measure ℝ), (t, c) ∈ E_reg :=
    ae_flip_prod_b2d hEr_m hae_tc
  let B_bad : Set (CrossingCode × CrossingCode) := { c | (volume : Measure ℝ) ((fun t => (t, c)) ⁻¹' E_regᶜ) ≠ 0 }
  have hBb_m : MeasurableSet B_bad :=
    ((measurable_measure_slice_right_b2d (volume : Measure ℝ) hEr_m.compl) (measurableSet_singleton 0)).compl
  have hP_B0 : P_pair (univ ×ˢ B_bad) = 0 := by
    have h1 : P_pair (univ ×ˢ B_bad) = P_pair.snd B_bad := by
      rw [Measure.snd_apply hBb_m]; congr 1; ext ⟨_, _⟩; simp
    rw [h1]; exact ae_iff.mp hae_ct
  have hint0 : ∫⁻ p, P_pair.condKernel p B_bad ∂P_pair.fst = 0 := by
    rw [← setLIntegral_univ, ← Measure.compProd_apply_prod MeasurableSet.univ hBb_m,
      Measure.disintegrate P_pair P_pair.condKernel]
    exact hP_B0
  have hae0 := (lintegral_eq_zero_iff (Kernel.measurable_coe _ hBb_m)).mp hint0
  filter_upwards [hae0] with p hp
  rw [ae_iff]; exact hp

/-- Stage 1 main theorem: if a `CrossingMatchLaw γ (D_exc_R08 γ hγ)` assigns positive
probability to unequal labels, there exist two distinct labels `L₁, L₂ : RigidityLabel γ`
with scales outside `D_exc_R08 γ hγ` supporting a `FixedLabelMatchLaw γ L₁ L₂`. -/
theorem exists_fixedLabelMatchLaw_of_pos_ne {γ : ℝ} (hγ : 1 < γ)
    (M : CrossingMatchLaw γ (D_exc_R08 γ hγ))
    (hne : 0 < M.π { ω | ¬ ((M.X₁ ω).label.schedule = (M.X₂ ω).label.schedule ∧
      (M.X₁ ω).label.scale = (M.X₂ ω).label.scale ∧
      (M.X₁ ω).label.multiplier = (M.X₂ ω).label.multiplier) }) :
    ∃ (L₁ L₂ : RigidityLabel γ),
      L₁.scale ∉ D_exc_R08 γ hγ ∧ L₂.scale ∉ D_exc_R08 γ hγ ∧
      ¬ (L₁.schedule = L₂.schedule ∧ L₁.scale = L₂.scale ∧ L₁.multiplier = L₂.multiplier) ∧
      Nonempty (FixedLabelMatchLaw γ L₁ L₂) := by
  let _ : MeasurableSpace M.Ω := M.mΩ
  have : IsProbabilityMeasure M.π := M.isProb
  let D_exc := D_exc_R08 γ hγ
  have hD_m : MeasurableSet D_exc := (D_exc_R08_countable hγ).measurableSet
  have hΦ_m := pairMap_measurable_b2d M.meas₁ M.meas₂
  let P_pair : Measure ((LabelCode × LabelCode) × (CrossingCode × CrossingCode)) :=
    M.π.map (fun ω => ((labelCodeOf (M.X₁ ω).encode, labelCodeOf (M.X₂ ω).encode),
      (codeToFund γ (M.X₁ ω).encode, codeToFund γ (M.X₂ ω).encode)))
  have : IsProbabilityMeasure P_pair :=
    ⟨by rw [Measure.map_apply hΦ_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hreg₁ : ∀ᵐ ω ∂M.π, ∃ χ₁ : ℝ, IsScheduleRegular (M.X₁ ω).label.scale (M.X₁ ω).label.schedule
      (M.X₁ ω).point (M.X₁ ω).E (M.X₁ ω).Y χ₁ := by
    filter_upwards [M.regular_and_scale] with ω h; exact h.2.2.1
  have hreg₂ : ∀ᵐ ω ∂M.π, ∃ χ₂ : ℝ, IsScheduleRegular (M.X₂ ω).label.scale (M.X₂ ω).label.schedule
      (M.X₂ ω).point (M.X₂ ω).E (M.X₂ ω).Y χ₂ := by
    filter_upwards [M.regular_and_scale] with ω h; exact h.2.2.2
  have hAC₁ := cond_side1_ac_of_crossingVolumeAC M.meas₁ M.meas₂ hreg₁ M.ac₁ M.height_inv
  have hAC₂ := cond_side2_ac_b2d M.meas₁ M.meas₂ hreg₂ M.ac₂ M.height_inv
  have hsupp := cond_supp_and_shear_b2d hD_m M.meas₁ M.meas₂ M.regular_and_scale M.analytic_match
  have hhinv := cond_hinv_b2d M.meas₁ M.meas₂ hreg₁ hreg₂ M.height_inv
  have hsinv := cond_sinv_b2d M.meas₁ M.meas₂ hreg₁ hreg₂ M.stable_inv
  have hcreg := cond_creg_b2d M.meas₁ M.meas₂ hreg₁ hreg₂ M.stable_inv
  dsimp only at hAC₁ hAC₂ hsupp hhinv hsinv hcreg
  have hne_m : MeasurableSet { p : LabelCode × LabelCode | p.1 ≠ p.2 } :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hne_pos : 0 < P_pair.fst { p : LabelCode × LabelCode | p.1 ≠ p.2 } := by
    rw [Measure.fst_apply hne_m, Measure.map_apply hΦ_m (measurable_fst hne_m)]
    refine lt_of_lt_of_le hne (measure_mono fun ω hω heq => hω ?_)
    have hb : (M.X₁ ω).label.schedule.isAlternating = (M.X₂ ω).label.schedule.isAlternating := congrArg Prod.fst heq
    have hA : (M.X₁ ω).label.scale = (M.X₂ ω).label.scale := congrArg (fun x => x.2.1) heq
    have ha : (M.X₁ ω).label.multiplier = (M.X₂ ω).label.multiplier := congrArg (fun x => x.2.2) heq
    have hsched : (M.X₁ ω).label.schedule = (M.X₂ ω).label.schedule := by
      rcases (M.X₁ ω).label.valid_schedule with h1 | h1 <;> rcases (M.X₂ ω).label.valid_schedule with h2 | h2
      · rw [h1, h2]
      · simp [h1, h2, SineSchedule.isAlternating] at hb
      · simp [h1, h2, SineSchedule.isAlternating] at hb
      · rw [h1, h2]
    exact ⟨hsched, hA, ha⟩
  have hall_good := hAC₁.and (hAC₂.and (hsupp.and (hhinv.and (hsinv.and hcreg))))
  have hex : ∃ p : LabelCode × LabelCode, p.1 ≠ p.2 ∧
      (0 < p.1.2.1 ∧ p.1.2.2 ≠ 0 ∧ ∀ hA ha,
        let L₁ : RigidityLabel γ := decodeLabel p.1 hA ha
        ((P_pair.condKernel p).fst.map (codeToCoord L₁)) ≪ (crossingRef L₁.schedule).restrict (fundDomCoord L₁)) ∧
      (0 < p.2.2.1 ∧ p.2.2.2 ≠ 0 ∧ ∀ hA ha,
        let L₂ : RigidityLabel γ := decodeLabel p.2 hA ha
        ((P_pair.condKernel p).snd.map (codeToCoord L₂)) ≪ (crossingRef L₂.schedule).restrict (fundDomCoord L₂)) ∧
      (p.1.2.1 ∉ D_exc ∧ p.2.2.1 ∉ D_exc ∧
        P_pair.condKernel p { c : CrossingCode × CrossingCode |
          labelCodeOf c.1 = p.1 ∧ labelCodeOf c.2 = p.2 ∧
          IsRegCode γ c.1 ∧ IsRegCode γ c.2 ∧
          c.1 ∈ fundDomCode γ ∧ c.2 ∈ fundDomCode γ }ᶜ = 0 ∧
        ∀ᵐ c ∂P_pair.condKernel p, HasAnalyticShearMatch γ c) ∧
      (∀ r : ℚ, (P_pair.condKernel p).map (fun c => (codeToFund γ (codeHeightShift (r : ℝ) c.1),
        codeToFund γ (codeHeightShift (r : ℝ) c.2))) = P_pair.condKernel p) ∧
      (∀ᵐ t ∂(volume : Measure ℝ), (P_pair.condKernel p).map (fun c => (stableShiftFund γ t c.1,
        stableShiftFund γ t c.2)) = P_pair.condKernel p) ∧
      (∀ᵐ c ∂P_pair.condKernel p, ∀ᵐ t ∂(volume : Measure ℝ),
        IsRegCode γ (stableShiftRaw γ t c.1) ∧ IsRegCode γ (stableShiftRaw γ t c.2)) := by
    by_contra hno
    have h0 : P_pair.fst { p : LabelCode × LabelCode | p.1 ≠ p.2 } = 0 :=
      by
        refine measure_mono_null ?_ (ae_iff.mp hall_good)
        intro p hp hgood
        exact hno ⟨p, hp, hgood⟩
    exact ne_of_gt hne_pos h0
  obtain ⟨p, hp_ne, ⟨hA₁, ha₁, hac₁⟩, ⟨hA₂, ha₂, hac₂⟩, ⟨hD₁, hD₂, hsupp_p, hsh⟩, hhinv_p, hsinv_p, hcreg_p⟩ := hex
  let L₁ : RigidityLabel γ := decodeLabel p.1 hA₁ ha₁
  let L₂ : RigidityLabel γ := decodeLabel p.2 hA₂ ha₂
  have hL₁_lbl : (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) = p.1 :=
    labelCodeOf_decodeLabel_b2d p.1 hA₁ ha₁
  have hL₂_lbl : (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) = p.2 :=
    labelCodeOf_decodeLabel_b2d p.2 hA₂ ha₂
  have hL₁_D : L₁.scale ∉ D_exc := by
    have : L₁.scale = p.1.2.1 := congrArg (fun x => x.2.1) hL₁_lbl
    rwa [this]
  have hL₂_D : L₂.scale ∉ D_exc := by
    have : L₂.scale = p.2.2.1 := congrArg (fun x => x.2.1) hL₂_lbl
    rwa [this]
  have hL_ne : ¬ (L₁.schedule = L₂.schedule ∧ L₁.scale = L₂.scale ∧ L₁.multiplier = L₂.multiplier) := by
    rintro ⟨hs, hA, ha⟩
    apply hp_ne
    rw [← hL₁_lbl, ← hL₂_lbl, hs, hA, ha]
  refine ⟨L₁, L₂, hL₁_D, hL₂_D, hL_ne, ⟨{
    μ := P_pair.condKernel p
    isProb := inferInstance
    supp := by rwa [hL₁_lbl, hL₂_lbl]
    ac₁ := hac₁ hA₁ ha₁
    ac₂ := hac₂ hA₂ ha₂
    height_inv := hhinv_p
    stable_inv := hsinv_p
    shear_match := hsh
    curve_reg := hcreg_p }⟩⟩

end SmallParameterStandardMap.Rigidity.R11
