module

public import SmallParameterStandardMap.Rigidity.R11.Step2b2a_CompensatedMeasure

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2b2b): Transfer of `calC₂ - calC₁ ∈ ℝ₄[t]` to the Compensated Law

Transfers the degree-`≤ 4` `calC₂ - calC₁` polynomial identity and a.e.-`t` canonical-curve
regularity from `F : FixedLabelMatchLaw γ L₁ L₂` to `C.σ_fin` for any
`C : CompensatedMatchLaw γ L₁ L₂ F` (`CompensatedMatchLaw.calCDiff_poly4_ae`).
Closes Stage 2b of `R11`.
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

private lemma label_shiftDate_eq_2b2b {γ : ℝ} (X : LabeledCrossing γ) (n : ℤ) :
    (X.shiftDate n).label = X.label := by
  have h := labelCodeOf_shiftDate X n
  cases hZ : (X.shiftDate n).label with
  | mk s1 v1 A1 hA1 a1 ha1 =>
    cases hX : X.label with
    | mk s2 v2 A2 hA2 a2 ha2 =>
      have h1 : s1.isAlternating = s2.isAlternating := by
        simpa [LabeledCrossing.encode, labelCodeOf, hZ, hX] using congrArg Prod.fst h
      have h2 : A1 = A2 := by
        simpa [LabeledCrossing.encode, labelCodeOf, hZ, hX] using congrArg (fun x => x.2.1) h
      have h3 : a1 = a2 := by
        simpa [LabeledCrossing.encode, labelCodeOf, hZ, hX] using congrArg (fun x => x.2.2) h
      have hs : s1 = s2 := by
        rcases v1 with hs1 | hs1 <;> rcases v2 with hs2 | hs2
        · rw [hs1, hs2]
        · simp [hs1, hs2, SineSchedule.isAlternating] at h1
        · simp [hs1, hs2, SineSchedule.isAlternating] at h1
        · rw [hs1, hs2]
      subst hs; subst h2; subst h3; rfl

private lemma codeToFund_eq_self_of_fundDom_2b2b {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) (hfd : c ∈ fundDomCode γ) :
    codeToFund γ c = c := by
  obtain ⟨_, hreg_p, henc, _, _⟩ := regular_of_isRegCode_label hlbl hr
  let p : CrossingCoord L.schedule := codeToCoord L c
  have hfd_p : p ∈ fundDomCoord L :=
    mem_fundDomCoord_of_mem_fundDomCode L hreg_p (by rw [henc]; exact hfd)
  have h1 := codeToFund_coordToCode L hreg_p
  have h0 : ∀ q : CrossingCoord L.schedule, dateShiftCoord L.scale L.schedule 0 q = q := fun _ => rfl
  have htf : toFundDom L p = p := by
    unfold toFundDom; rw [fundDomDate_eq_of_mem L (p := p) (n := 0) hfd_p, h0]
  rw [henc] at h1
  rw [h1, htf, henc]

/-- Stage 2b main transfer theorem: for `C.σ_fin`-a.e. `(q, W)`, the normalized source crossing
`normCrossingCode L₁ q` and compensated target crossing `W` are regular with a.e.-`t` curve
regularity and `calC₂ - calC₁ ∈ ℝ₄[t]` at `0` and a.e. on `(-δ, δ)`. -/
theorem CompensatedMatchLaw.calCDiff_poly4_ae {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F) :
    ∀ᵐ x ∂C.σ_fin,
      ∃ (X₁ X₂ : LabeledCrossing γ) (χ₁ χ₂ : ℝ)
        (hreg₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁)
        (hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂),
        X₁.label = L₁ ∧ X₂.label = L₂ ∧
        X₁.encode = normCrossingCode L₁ x.1 ∧ X₂.encode = x.2 ∧
        (∀ᵐ t : ℝ, IsRegCode γ (stableShiftRaw γ t X₁.encode) ∧ IsRegCode γ (stableShiftRaw γ t X₂.encode)) ∧
        ∃ (P : Polynomial ℝ) (δ : ℝ),
          P.natDegree ≤ 4 ∧ 0 < δ ∧
          calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) 0 -
            calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) 0 = P.eval 0 ∧
          ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
            calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) t -
              calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) t = P.eval t := by
  have : SigmaFinite C.σ := C.σ_sf
  refine C.σ_fin_ac (ae_of_product_eq_ae C.product_eq ?_)
  let ρ : Measure (CrossingCoord L₁.schedule × CrossingCode) :=
    F.μ.map (Prod.map (codeToCoord L₁) id)
  let ν := (dateLift L₁ ρ).map (compMap γ L₁)
  have hmap_m : Measurable (Prod.map (codeToCoord L₁) (id : CrossingCode → CrossingCode)) :=
    (measurable_codeToCoord L₁).prodMap measurable_id
  have hsupp_F : ∀ᵐ p ∂F.μ,
      labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
      labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧
      p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ := ae_iff.mpr F.supp
  let BadF : Set (CrossingCode × CrossingCode) :=
    { p | ¬ ((labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
        labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
        IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧
        p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ) ∧
      (∀ᵐ t : ℝ, IsRegCode γ (stableShiftRaw γ t p.1) ∧ IsRegCode γ (stableShiftRaw γ t p.2)) ∧
      ∃ (X₁ X₂ : LabeledCrossing γ) (χ₁ χ₂ : ℝ)
        (hreg₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁)
        (hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂),
        X₁.label = L₁ ∧ X₂.label = L₂ ∧
        X₁.encode = p.1 ∧ X₂.encode = p.2 ∧
        ∃ (P : Polynomial ℝ) (δ : ℝ),
          P.natDegree ≤ 4 ∧ 0 < δ ∧
          calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) 0 -
            calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) 0 = P.eval 0 ∧
          ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
            calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) t -
              calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) t = P.eval t) }
  have hBadF0 : F.μ BadF = 0 := ae_iff.mp (hsupp_F.and (F.curve_reg.and F.calCDiff_poly4_ae))
  obtain ⟨NF, hBNF, hNF_m, hNF0⟩ := exists_measurable_superset_of_null hBadF0
  let compInv : CrossingCoord L₁.schedule × CrossingCode → CrossingCoord L₁.schedule × CrossingCode :=
    fun y => ((y.1.1, y.1.2 + logNormStableVel L₁.scale L₁.schedule y.1.1),
      codeToFund γ (codeHeightShift y.1.2 y.2))
  have hci_m : Measurable compInv := by
    have hu : Measurable (fun y : CrossingCoord L₁.schedule × CrossingCode => y.1.2) :=
      measurable_snd.comp measurable_fst
    exact ((measurable_fst.comp measurable_fst).prodMk
      (hu.add ((measurable_logNormStableVel L₁.scale L₁.schedule).comp (measurable_fst.comp measurable_fst)))).prodMk
      ((measurable_codeToFund γ).comp (measurable_codeHeightShift_uncurry.comp (hu.prodMk measurable_snd)))
  let toF : ℤ → CrossingCoord L₁.schedule × CrossingCode → CrossingCode × CrossingCode :=
    fun n x => (coordToCode L₁ (dateShiftCoord L₁.scale L₁.schedule (-n) x.1), x.2)
  have htoF_m : ∀ n : ℤ, Measurable (toF n) := fun n =>
    ((measurable_coordToCode L₁).comp
      ((measurable_dateShiftCoord L₁.scale L₁.schedule (-n)).comp measurable_fst)).prodMk measurable_snd
  let GoodSet : Set (CrossingCoord L₁.schedule × CrossingCode) :=
    { y | y.1.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
      labelCodeOf y.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ y.2 ∧ y.2 ∈ fundDomCode γ } ∩
    ⋃ n : ℤ, (toF n ∘ compInv) ⁻¹' NFᶜ
  have hGood_m : MeasurableSet GoodSet := by
    have h1 : MeasurableSet { y : CrossingCoord L₁.schedule × CrossingCode |
        y.1.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
        labelCodeOf y.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
        IsRegCode γ y.2 ∧ y.2 ∈ fundDomCode γ } :=
      ((measurable_fst.comp (measurable_fst.comp measurable_fst))
          (measurableSet_scheduleRegSet L₁.scale L₁.schedule)).inter
        (((measurable_labelCodeOf.comp measurable_snd) (measurableSet_singleton _)).inter
          ((measurable_snd (measurableSet_isRegCode γ)).inter (measurable_snd (measurableSet_fundDomCode γ))))
    exact h1.inter (MeasurableSet.iUnion fun n => ((htoF_m n).comp hci_m) hNF_m.compl)
  let Badν : Set (CrossingCoord L₁.schedule × CrossingCode) :=
    { y | ¬ ∃ (X₁ X₂ : LabeledCrossing γ) (χ₁ χ₂ : ℝ)
        (hreg₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁)
        (hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂),
        X₁.label = L₁ ∧ X₂.label = L₂ ∧
        X₁.encode = normCrossingCode L₁ y.1.1 ∧ X₂.encode = y.2 ∧
        (∀ᵐ t : ℝ, IsRegCode γ (stableShiftRaw γ t X₁.encode) ∧ IsRegCode γ (stableShiftRaw γ t X₂.encode)) ∧
        ∃ (P : Polynomial ℝ) (δ : ℝ),
          P.natDegree ≤ 4 ∧ 0 < δ ∧
          calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) 0 -
            calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) 0 = P.eval 0 ∧
          ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
            calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) t -
              calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) t = P.eval t }
  rw [ae_iff]; change ν Badν = 0
  have hsub : Badν ⊆ GoodSetᶜ := fun y hy hG => by
    rcases hG with ⟨⟨hreg_y, hl₂_y, hr₂_y, hfd₂_y⟩, hU⟩
    rw [mem_iUnion] at hU
    obtain ⟨n, hn⟩ := hU
    have hnotBad : toF n (compInv y) ∉ BadF := fun hb => hn (hBNF hb)
    have hgood_p := not_not.mp hnotBad
    rcases hgood_p with ⟨_, hp_creg, X₁, X₂, χ₁, χ₂, hreg₁, hreg₂, hL₁, hL₂, hX₁_enc, hX₂_enc, P, δ, hP_deg, hδ, h0, hae⟩
    let u := y.1.2
    have hX₂_reg_h := isScheduleRegular_heightShift hreg₂ (-u)
    obtain ⟨m₂, hm₂⟩ := exists_shiftDate_eq_codeToFund (X₂.heightShift (-u)) hX₂_reg_h
    have htrans := calCDiff_poly4_heightShift_and_shiftDate hreg₁ hreg₂
      (by rwa [hX₁_enc, hX₂_enc]) hP_deg hδ h0 hae n m₂ (-u)
    have hZ₁_lbl : ((X₁.heightShift (-u)).shiftDate n).label = L₁ :=
      (label_shiftDate_eq_2b2b (X₁.heightShift (-u)) n).trans hL₁
    have hZ₂_lbl : ((X₂.heightShift (-u)).shiftDate m₂).label = L₂ :=
      (label_shiftDate_eq_2b2b (X₂.heightShift (-u)) m₂).trans hL₂
    have hZ₁_enc : ((X₁.heightShift (-u)).shiftDate n).encode = normCrossingCode L₁ y.1.1 := by
      have hreg_ci : (compInv y).1.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule := hreg_y
      have hreg_p1 : (heightShiftCoord (-u) (dateShiftCoord L₁.scale L₁.schedule (-n) (compInv y).1)).1.1 ∈
          scheduleRegSet L₁.scale L₁.schedule := dateShiftCoord_reg hreg_ci (-n)
      rw [← codeShift_encode, ← codeHeightShift_encode, hX₁_enc]
      change codeShift γ n (codeHeightShift (-u) (coordToCode L₁ (dateShiftCoord L₁.scale L₁.schedule (-n) (compInv y).1))) =
        normCrossingCode L₁ y.1.1
      have h0d : ∀ q : CrossingCoord L₁.schedule, dateShiftCoord L₁.scale L₁.schedule 0 q = q := fun _ => rfl
      rw [codeHeightShift_coordToCode L₁ (-u),
        codeShift_coordToCode L₁ hreg_p1 n,
        dateShiftCoord_heightShift, ← dateShiftCoord_add hreg_ci n (-n), add_neg_cancel, h0d]
      unfold normCrossingCode heightShiftCoord compInv; dsimp only [u]
      congr 1; exact Prod.ext rfl (by ring)
    have hZ₂_enc : ((X₂.heightShift (-u)).shiftDate m₂).encode = y.2 := by
      rw [← hm₂, ← codeHeightShift_encode, hX₂_enc]
      change codeToFund γ (codeHeightShift (-u) (codeToFund γ (codeHeightShift u y.2))) = y.2
      rw [codeToFund_heightShift_comp_2b L₂ hl₂_y hr₂_y (-u) u, neg_add_cancel]
      have h0h : codeHeightShift 0 y.2 = y.2 := by
        rcases y.2 with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
      rw [h0h]
      exact codeToFund_eq_self_of_fundDom_2b2b L₂ hl₂_y hr₂_y hfd₂_y
    exact hy ⟨_, _, χ₁, χ₂, _, _, hZ₁_lbl, hZ₂_lbl, hZ₁_enc, hZ₂_enc, htrans.1, htrans.2⟩
  refine measure_mono_null hsub ?_
  rw [Measure.map_apply (measurable_compMap γ L₁) hGood_m.compl,
    dateLift_apply L₁ ρ ((measurable_compMap γ L₁) hGood_m.compl)]
  refine ENNReal.tsum_eq_zero.mpr fun n => ?_
  rw [Measure.map_apply hmap_m (((measurable_dateShiftCoord L₁.scale L₁.schedule n).prodMap measurable_id)
    ((measurable_compMap γ L₁) hGood_m.compl))]
  have hunion0 : F.μ ({ p : CrossingCode × CrossingCode |
      labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
      labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧
      p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ }ᶜ ∪ NF) = 0 :=
    le_antisymm (le_trans (measure_union_le _ _) (by rw [F.supp, hNF0]; simp)) bot_le
  refine measure_mono_null (fun p hp => ?_) hunion0
  by_cases hNFp : p ∈ NF
  · exact Or.inr hNFp
  · left; intro hgood
    apply hp
    obtain ⟨_, _, henc₁, χ₁, hreg₁⟩ := regular_of_isRegCode_label hgood.1 hgood.2.2.1
    have hreg_n : (dateShiftCoord L₁.scale L₁.schedule n (codeToCoord L₁ p.1)).1.1 ∈
        scheduleRegSet L₁.scale L₁.schedule := dateShiftCoord_reg ⟨_, _, χ₁, hreg₁⟩ n
    refine ⟨⟨hreg_n, labelCodeOf_codeToFund_heightShift_2b L₂ hgood.2.1 hgood.2.2.2.1 _⟩,
      mem_iUnion.mpr ⟨n, ?_⟩⟩
    have hback_pair : toF n (compInv (compMap γ L₁
        (dateShiftCoord L₁.scale L₁.schedule n (codeToCoord L₁ p.1), p.2))) = p := by
      dsimp only [toF, compInv, compMap, Function.comp_apply]
      refine Prod.ext ?_ ?_
      · have hcoord : ((dateShiftCoord L₁.scale L₁.schedule n (codeToCoord L₁ p.1)).1,
            (dateShiftCoord L₁.scale L₁.schedule n (codeToCoord L₁ p.1)).2 -
              logNormStableVel L₁.scale L₁.schedule (dateShiftCoord L₁.scale L₁.schedule n (codeToCoord L₁ p.1)).1 +
              logNormStableVel L₁.scale L₁.schedule (dateShiftCoord L₁.scale L₁.schedule n (codeToCoord L₁ p.1)).1) =
            dateShiftCoord L₁.scale L₁.schedule n (codeToCoord L₁ p.1) := by ext <;> simp
        rw [hcoord, ← dateShiftCoord_add ⟨_, _, χ₁, hreg₁⟩ (-n) n, neg_add_cancel]
        exact henc₁
      · rw [codeToFund_heightShift_comp_2b L₂ hgood.2.1 hgood.2.2.2.1, add_neg_cancel]
        have h0h : codeHeightShift 0 p.2 = p.2 := by
          rcases p.2 with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
        rw [h0h]
        exact codeToFund_eq_self_of_fundDom_2b2b L₂ hgood.2.1 hgood.2.2.2.1 hgood.2.2.2.2.2
    show toF n (compInv (compMap γ L₁
        (dateShiftCoord L₁.scale L₁.schedule n (codeToCoord L₁ p.1), p.2))) ∉ NF
    rwa [hback_pair]

end SmallParameterStandardMap.Rigidity.R11
