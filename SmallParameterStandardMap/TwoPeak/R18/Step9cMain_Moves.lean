module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cMain_Geometry

@[expose] public section

/-!
# R18 Step 9c. Main moves in the exterior recentering coordinates

We identify the two peak dates from the common temporal orientation. The same
physical displacement works at both offsets, with the parameter multiplied by
`exp (-x / 100)` at the smaller offset.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal Topology

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C}

/-- The side of the higher peak is encoded in the tag. -/
lemma sidePeakDate_P_of_dir {H u : ℤ → ℝ} {left : Bool}
    (h : decide (valleyPDir H u = -1) = left) :
    sidePeakDate H u (if left then -1 else 1) = valleyPDate H u := by
  rw [← h, valleyPDate]
  rcases valleyPDir_eq_neg_one_or_one H u with hd | hd <;> simp [hd]

/-- The lower peak is on the opposite side. -/
lemma sidePeakDate_Q_of_dir {H u : ℤ → ℝ} {left : Bool}
    (h : decide (valleyPDir H u = -1) = left) :
    sidePeakDate H u (if !left then -1 else 1) = valleyQDate H u := by
  rw [← h, valleyQDate, valleyPDir]
  rcases valleyQDir_eq_neg_one_or_one H u with hd | hd <;> simp [hd]

/-- One stage of the move hypothesis in `move_shift_recentering`. The height,
determinant and displacement are measured from the unprimed anchor at date `J`. -/
def MainShiftMove {C₂ k : ℝ} (SL : SectionStationaryLift h_mult b C F C₂ k) (left : Bool)
    (x x' : LiftState Torus) (J : ℤ) (v : ℝ × ℝ) (D Y t : ℝ) : Prop :=
  let H := SL.H x J
  let H' := SL.H x' J
  let dJ := det2 (x.2.1 J) v
  let dJ' := det2 (x'.2.1 J) v
  let z := x.1 J
  let z' := x'.1 J
  let base := (Real.exp (-H - Y) * t / dJ) • v
  sidePeakDate (SL.H x) x.2.2 (if left then -1 else 1) = J ∧
  sidePeakDate (SL.H x') x'.2.2 (if left then -1 else 1) = J ∧
  norm2 v ≤ 1 ∧ 1 / 2 ≤ dJ ∧ 1 / 2 ≤ dJ' ∧
  |H' - H| ≤ D⁻¹ ∧ |dJ' - dJ| ≤ D⁻¹ ∧
  (F.sec k).sheet z' = (F.sec k).sheet z ∧
  ∃ m : ℤ, let δ := (F.phaseLift k z' + (m : ℝ) - F.phaseLift k z, (F.sec k).energy z' - (F.sec k).energy z)
  δ = base ∨ H + Y ≤ 4 * D ∧ Real.exp (-50 * D) ≤ |t| ∧ norm2 (δ - base) ≤ Real.exp (-196 * D)

/-- Changing the offset leaves the displacement unchanged after rescaling the parameter. -/
lemma main_rescale_X (x t H : ℝ) :
    Real.exp (-H - (99 / 100 : ℝ) * x) * (Real.exp (-(x / 100)) * t) =
      Real.exp (-H - x) * t := by
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma half_le_sector_bound : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 :=
  one_div_le_one_div_of_le (by positivity) (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)

namespace AsymptoticMainArraySeq.MainGeometry

variable {M₀ M_area : ℝ} {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
  {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
  {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
  {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
  {A : AsymptoticMainArraySeq L SD_all S} {n : ℕ} {ω : MainOmega n}
  (h : A.MainGeometry ω) (r c : Fin (n + 2))

local notation "SLₙ" => (L.SL (S.sub' (A.sub₀ n)))

include h

lemma hleft :
    decide (valleyPDir ((SLₙ).H (ω.2.2 r c)) (ω.2.2 r c).2.2 = -1) = A.pOnLeft :=
  (congrArg R15Tag.pOnLeft (h.tag r c)).trans h.side

lemma sideP :
    sidePeakDate ((SLₙ).H (ω.2.2 r c)) (ω.2.2 r c).2.2 (if A.pOnLeft then -1 else 1) =
      r15DateP SLₙ (ω.2.2 r c) :=
  sidePeakDate_P_of_dir (h.hleft r c)

lemma sideQ :
    sidePeakDate ((SLₙ).H (ω.2.2 r c)) (ω.2.2 r c).2.2 (if !A.pOnLeft then -1 else 1) =
      r15DateQ SLₙ (ω.2.2 r c) :=
  sidePeakDate_Q_of_dir (h.hleft r c)

lemma dateP_row : r15DateP SLₙ (ω.2.2 r 0) = r15DateP SLₙ (ω.2.2 r c) :=
  (h.moveP r c).1

lemma dateQ_col : r15DateQ SLₙ (ω.2.2 0 c) = r15DateQ SLₙ (ω.2.2 r c) :=
  (h.cell 0 c).dateQ.trans (h.cell r c).dateQ.symm

lemma lowerEdge :
    lowerBinEdge (valleySmallerRise ((SLₙ).H (ω.2.2 r c)) (ω.2.2 r c).2.2).toReal =
      (A.mainTag ω).bHat ω.1 := by
  rw [← h.tag r c, ← h.band r c]
  rfl

lemma x_bounds : 0 < ω.2.1 ∧ ω.2.1 < 2 * ω.1 := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp h.trim
  constructor
  · linarith only [h₁, h.D1]
  · linarith only [h₂, h.edge_hi, h.D1]

lemma heightQ_lt :
    (SLₙ).H (ω.2.2 r c) (r15DateQ SLₙ (ω.2.2 r c)) < 2 * ω.1 := by
  have hg := (h.sel r c).1
  have hb := ENNReal.toReal_strict_mono hg.2.2.1.ne hg.2.1
  have h1 := (A.hD1 n).trans (le_max_left _ (100 : ℝ))
  rw [ENNReal.toReal_ofReal (zero_le_one.trans h1)] at hb
  have hlt := (dyadicBand_spec (h1.trans hb.le)).2.2.1
  rw [h.band r c] at hlt
  exact (valley_H_Q_eq_and_nonneg_H_P SLₙ hg.1 (lt_of_le_of_lt bot_le hg.2.1)
    hg.2.2.1).1.trans_lt hlt

private lemma hmP_at {Y t : ℝ} (ht : ∀ H, Real.exp (-H - Y) * t =
    Real.exp (-H - ω.2.1) * A.mainTMove ω r c) :
    MainShiftMove SLₙ A.pOnLeft (ω.2.2 r 0) (ω.2.2 r c) (r15DateP SLₙ (ω.2.2 r c))
      (unitSectorAxis (A.mainTag ω).s_P) ω.1 Y t := by
  obtain ⟨hJ, hsh, m, hdisp⟩ := h.moveP r c
  have hd := (h.cell r 0).detP
  have hH := (h.cell r c).heightP_diff
  have hdiff := (h.cell r c).detP_diff
  rw [hJ] at hd hH hdiff hsh hdisp
  refine ⟨(h.sideP r 0).trans hJ, h.sideP r c, h.axisP.le, half_le_sector_bound.trans hd,
    half_le_sector_bound.trans (h.cell r c).detP, hH, hdiff, hsh, m, Or.inl ?_⟩
  rw [ht]
  exact hdisp

private lemma hmQ_at {Y s : ℝ} (hY : Y ≤ ω.2.1) (hs : ∀ H, Real.exp (-H - Y) * s =
    Real.exp (-H - ω.2.1) * A.mainSMove ω r c)
    (hlo : r = 0 ∨ Real.exp (-50 * ω.1) ≤ |s|) :
    MainShiftMove SLₙ (!A.pOnLeft) (ω.2.2 0 c) (ω.2.2 r c) (r15DateQ SLₙ (ω.2.2 r c))
      (unitSectorAxis (A.mainTag ω).s_Q) ω.1 Y s := by
  obtain ⟨hsh, m, hdisp⟩ := h.moveQ r c
  have hd := (h.cell 0 c).detQ
  rw [h.dateQ_col r c] at hd
  refine ⟨(h.sideQ 0 c).trans (h.dateQ_col r c), h.sideQ r c, h.axisQ.le,
    half_le_sector_bound.trans hd, half_le_sector_bound.trans (h.cell r c).detQ,
    (h.cell r c).heightQ_diff, (h.cell r c).detQ_diff, hsh, ?_⟩
  dsimp only
  rw [hs]
  rcases hlo with rfl | hlo
  · refine ⟨0, Or.inl ?_⟩
    simp [h.s_zero c]
  · refine ⟨m, Or.inr ⟨?_, hlo, hdisp⟩⟩
    rw [← h.dateQ_col r c]
    linarith only [h.heightQ_lt 0 c, h.x_bounds.2, hY]

/-- Exact move from the row anchor at offset `x`. -/
lemma hmP :
    MainShiftMove SLₙ A.pOnLeft (ω.2.2 r 0) (ω.2.2 r c) (r15DateP SLₙ (ω.2.2 r c))
      (unitSectorAxis (A.mainTag ω).s_P) ω.1 ω.2.1 (A.mainTMove ω r c) :=
  h.hmP_at r c fun _ => rfl

/-- Exact move from the row anchor at offset `X`. -/
lemma hmPX :
    MainShiftMove SLₙ A.pOnLeft (ω.2.2 r 0) (ω.2.2 r c) (r15DateP SLₙ (ω.2.2 r c))
      (unitSectorAxis (A.mainTag ω).s_P) ω.1 ((99 / 100 : ℝ) * ω.2.1)
      (Real.exp (-(ω.2.1 / 100)) * A.mainTMove ω r c) :=
  h.hmP_at r c (main_rescale_X _ _)

/-- Rounded move from the column anchor at offset `x`. -/
lemma hmQ (hs : Real.exp (-50 * ω.1) ≤ |A.mainSMove ω r c|) :
    MainShiftMove SLₙ (!A.pOnLeft) (ω.2.2 0 c) (ω.2.2 r c) (r15DateQ SLₙ (ω.2.2 r c))
      (unitSectorAxis (A.mainTag ω).s_Q) ω.1 ω.2.1 (A.mainSMove ω r c) :=
  h.hmQ_at r c le_rfl (fun _ => rfl) (Or.inr hs)

/-- Rounded move from the column anchor at offset `X`. -/
lemma hmQX (hs : Real.exp (-50 * ω.1) ≤ |Real.exp (-(ω.2.1 / 100)) * A.mainSMove ω r c|) :
    MainShiftMove SLₙ (!A.pOnLeft) (ω.2.2 0 c) (ω.2.2 r c) (r15DateQ SLₙ (ω.2.2 r c))
      (unitSectorAxis (A.mainTag ω).s_Q) ω.1 ((99 / 100 : ℝ) * ω.2.1)
      (Real.exp (-(ω.2.1 / 100)) * A.mainSMove ω r c) :=
  h.hmQ_at r c (by linarith only [h.x_bounds.1]) (main_rescale_X _ _) (Or.inr hs)

/-- The anchor column move is exact even though its parameter vanishes. -/
lemma hmQ_zero :
    MainShiftMove SLₙ (!A.pOnLeft) (ω.2.2 0 c) (ω.2.2 0 c) (r15DateQ SLₙ (ω.2.2 0 c))
      (unitSectorAxis (A.mainTag ω).s_Q) ω.1 ω.2.1 (A.mainSMove ω 0 c) :=
  h.hmQ_at 0 c le_rfl (fun _ => rfl) (Or.inl rfl)

lemma hmQX_zero :
    MainShiftMove SLₙ (!A.pOnLeft) (ω.2.2 0 c) (ω.2.2 0 c) (r15DateQ SLₙ (ω.2.2 0 c))
      (unitSectorAxis (A.mainTag ω).s_Q) ω.1 ((99 / 100 : ℝ) * ω.2.1)
      (Real.exp (-(ω.2.1 / 100)) * A.mainSMove ω 0 c) :=
  h.hmQ_at 0 c (by linarith only [h.x_bounds.1]) (main_rescale_X _ _) (Or.inl rfl)

end AsymptoticMainArraySeq.MainGeometry

end

end SmallParameterStandardMap.TwoPeak.R18
