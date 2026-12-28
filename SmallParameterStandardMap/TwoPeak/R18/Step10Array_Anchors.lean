module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cArray2_ExteriorMoves
public import SmallParameterStandardMap.TwoPeak.R18.Step10Array_Laws

@[expose] public section

/-!
# Exterior limits on the anchor row and column

Read the two marked endpoints on the original time scale of the coupled
paths. The second endpoint uses the opposite orientation, which reverses
the alternatives in the sheet, angle, and frame formulas.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology Matrix

noncomputable section

namespace ArrayCoupling

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    {A : AsymptoticMainArraySeq L SD_all S}
    {hℓ_nn : 0 ≤ ℓ} {hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C}
    {G : PathEvents} (J : ArrayCoupling A hℓ_nn hℓ_lt G)

namespace RegularPaths

variable {J} {ω : J.Ω} (p : J.RegularPaths ω)
    (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus)

include p

/-- The first mark on the anchor column, for every row index. -/
theorem anchorP (i : ℕ) :
    ∃ sh₀ : Bool,
      let sh_in : Bool := if A.pOnLeft then sh₀ else (if 0 < J.sP i ω then sh₀ else !sh₀)
      (∀ᶠ n in atTop,
        let k := ks (J.idx n)
        (F.sec k).sheet ((J.mainPath n (i + 1) 0 ω).1 (J.oP n (i + 1) 0 ω)) = sh₀) ∧
      (J.Pmark H i ω).label.scale =
        2 * Real.pi * (if 0 < J.sP i ω then sheetD D_plus D_minus sh_in else D_plus) /
          |J.sP i ω| ∧
      (J.Pmark H i ω).point.1.val = (if 0 < J.sP i ω then 0 else if sh_in then 0 else 1) ∧
      Tendsto (fun n =>
        let k := ks (J.idx n)
        let z := (J.mainPath n (i + 1) 0 ω).1 (J.oP n (i + 1) 0 ω)
        (F.sec k).action (h_mult k) z)
        atTop (𝓝 (J.sP i ω)) ∧
      Tendsto (fun n =>
        let k := ks (J.idx n)
        let oP := J.oP n (i + 1) 0 ω
        let z := (J.mainPath n (i + 1) 0 ω).1 oP
        let s := (F.sec k).action (h_mult k) z
        let qr := 2 * Real.pi * (F.phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0)
        let pr := qr - 2 * Real.pi * F.delay k ((F.sec k).sheet z) ((F.sec k).energy z)
        if A.pOnLeft then ((qr : RadianCircle), (pr : RadianCircle))
        else (-(pr : RadianCircle), -(qr : RadianCircle)))
        atTop (𝓝 (J.Pmark H i ω).point.2) ∧
      Tendsto (fun n =>
        let k := ks (J.idx n)
        let oP := J.oP n (i + 1) 0 ω
        let z := (J.mainPath n (i + 1) 0 ω).1 oP
        let s := (F.sec k).action (h_mult k) z
        let B_in := if A.pOnLeft then actionFrame s else actionFrame s * reversalFrame
        Real.exp ((J.SL n).H (J.mainPath n (i + 1) 0 ω) oP + J.x n ω) •
          matApp B_in⁻¹ ((J.mainPath n (i + 1) 0 ω).2.1 oP))
        atTop (𝓝 (J.Pmark H i ω).E) := by
  obtain ⟨K,hK⟩ := p.offsets (i+1) 0 .main false
  exact (anchor_of_stageEndRec (σ := J.liftIdx) (SD_all := SD_all) (L := L)
    (q := fun n => J.pair (i+1) 0 .main false n ω)
    H.hDp H.hDm H.hRP (hK.mono fun _ h => h.2)
    (p.ends (i+1) 0 .main false) (p.limits (i+1) 0 .main false) A.pOnLeft).2

/-- The second mark on the anchor row, for every column index. -/
theorem anchorQ (j : ℕ) :
    ∃ sh₀ : Bool,
      let sh_in : Bool := if A.pOnLeft then (if 0 < J.sQ j ω then sh₀ else !sh₀) else sh₀
      (∀ᶠ n in atTop,
        let k := ks (J.idx n)
        (F.sec k).sheet ((J.mainPath n 0 (j + 1) ω).1 (J.oQ n 0 (j + 1) ω)) = sh₀) ∧
      (J.Qmark H j ω).label.scale =
        2 * Real.pi * (if 0 < J.sQ j ω then sheetD D_plus D_minus sh_in else D_plus) /
          |J.sQ j ω| ∧
      (J.Qmark H j ω).point.1.val = (if 0 < J.sQ j ω then 0 else if sh_in then 0 else 1) ∧
      Tendsto (fun n =>
        let k := ks (J.idx n)
        let z := (J.mainPath n 0 (j + 1) ω).1 (J.oQ n 0 (j + 1) ω)
        (F.sec k).action (h_mult k) z)
        atTop (𝓝 (J.sQ j ω)) ∧
      Tendsto (fun n =>
        let k := ks (J.idx n)
        let oQ := J.oQ n 0 (j + 1) ω
        let z := (J.mainPath n 0 (j + 1) ω).1 oQ
        let s := (F.sec k).action (h_mult k) z
        let qr := 2 * Real.pi * (F.phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0)
        let pr := qr - 2 * Real.pi * F.delay k ((F.sec k).sheet z) ((F.sec k).energy z)
        if A.pOnLeft then (-(pr : RadianCircle), -(qr : RadianCircle))
        else ((qr : RadianCircle), (pr : RadianCircle)))
        atTop (𝓝 (J.Qmark H j ω).point.2) ∧
      Tendsto (fun n =>
        let k := ks (J.idx n)
        let oQ := J.oQ n 0 (j + 1) ω
        let z := (J.mainPath n 0 (j + 1) ω).1 oQ
        let s := (F.sec k).action (h_mult k) z
        let B_in := if A.pOnLeft then actionFrame s * reversalFrame else actionFrame s
        Real.exp ((J.SL n).H (J.mainPath n 0 (j + 1) ω) oQ + J.x n ω) •
          matApp B_in⁻¹ ((J.mainPath n 0 (j + 1) ω).2.1 oQ))
        atTop (𝓝 (J.Qmark H j ω).E) := by
  obtain ⟨K,hK⟩ := p.offsets 0 (j+1) .main false
  have h := (anchor_of_stageEndRec (σ := J.liftIdx) (SD_all := SD_all) (L := L)
    (q := fun n => J.pair 0 (j+1) .main false n ω)
    H.hDp H.hDm H.hRP (hK.mono fun _ h => h.2)
    (p.ends 0 (j+1) .main false) (p.limits 0 (j+1) .main false) (!A.pOnLeft)).2
  have hswap {α : Type} (x y : α) :
      (if !A.pOnLeft then x else y) = (if A.pOnLeft then y else x) := by
    cases A.pOnLeft <;> rfl
  simp only [hswap] at h
  exact h

end RegularPaths
end ArrayCoupling
end
end SmallParameterStandardMap.TwoPeak.R18
