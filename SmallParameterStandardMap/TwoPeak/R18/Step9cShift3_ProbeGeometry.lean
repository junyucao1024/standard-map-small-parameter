module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2b_StageProbeGeometry
public import SmallParameterStandardMap.TwoPeak.R18.Step9cMain_Moves

@[expose] public section

/-!
# R18 Step 9c. Exact probe moves

Project the stage law onto the main geometry and the three families of probes.
Their conditioning maps fix the temporal orientation. The peak displacements
therefore give exact moves with zero integer turn at the appropriate offset.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C}

namespace AsymptoticMainArraySeq

variable {M₀ M_area : ℝ} {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
  {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
  {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
  {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
  (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ)

local notation "SLₙ" => (L.SL (S.sub' (A.sub₀ n)))
local notation "kₙ" => (ks (L.sub (S.sub' (A.sub₀ n))))
local notation "βₙ" => (A.β_seq (A.sub₀ n))

/-- A single X probe, measured at its main cell's chosen peak date. -/
structure XProbeGeometry (x y : LiftState Torus) (dateOf : LiftState Torus → ℤ)
    (v : ℝ × ℝ) (D X t : ℝ) : Prop where
  sel : y ∈ A.valSel n
  consistent : IsConsistentSectionOrbit F kₙ y.1 ((SLₙ).H y) y.2.1
  date : dateOf y = dateOf x
  height : |(SLₙ).H y (dateOf x) - (SLₙ).H x (dateOf x)| ≤ D⁻¹
  det : |det2 (y.2.1 (dateOf x)) v - det2 (x.2.1 (dateOf x)) v| ≤ D⁻¹
  sheet : (F.sec kₙ).sheet (y.1 (dateOf x)) = (F.sec kₙ).sheet (x.1 (dateOf x))
  disp : let J := dateOf x
         (F.phaseLift kₙ (y.1 J) - F.phaseLift kₙ (x.1 J),
           (F.sec kₙ).energy (y.1 J) - (F.sec kₙ).energy (x.1 J)) =
           (Real.exp (-(SLₙ).H x J - X) * t / det2 (x.2.1 J) v) • v
  param : |t| ≤ 2

/-- A tiny P probe fixes both peak dates and the valley direction up to a small error. -/
structure TinyProbeGeometry (x y : LiftState Torus) (v w : ℝ × ℝ)
    (D off t : ℝ) : Prop where
  sel : y ∈ A.valSel n
  consistent : IsConsistentSectionOrbit F kₙ y.1 ((SLₙ).H y) y.2.1
  dateP : r15DateP SLₙ y = r15DateP SLₙ x
  dateQ : r15DateQ SLₙ y = r15DateQ SLₙ x
  heightP : |(SLₙ).H y (r15DateP SLₙ x) - (SLₙ).H x (r15DateP SLₙ x)| ≤ D⁻¹
  detP : |det2 (y.2.1 (r15DateP SLₙ x)) v - det2 (x.2.1 (r15DateP SLₙ x)) v| ≤ D⁻¹
  heightQ : |(SLₙ).H y (r15DateQ SLₙ x) - (SLₙ).H x (r15DateQ SLₙ x)| ≤ D⁻¹
  detQ : |det2 (y.2.1 (r15DateQ SLₙ x)) w - det2 (x.2.1 (r15DateQ SLₙ x)) w| ≤ D⁻¹
  valVec : norm2 (y.2.1 0 - x.2.1 0) ≤ 2 * Real.exp (-Real.sqrt D)
  sheet : (F.sec kₙ).sheet (y.1 (r15DateP SLₙ x)) = (F.sec kₙ).sheet (x.1 (r15DateP SLₙ x))
  disp : let J := r15DateP SLₙ x
         (F.phaseLift kₙ (y.1 J) - F.phaseLift kₙ (x.1 J),
           (F.sec kₙ).energy (y.1 J) - (F.sec kₙ).energy (x.1 J)) =
           (Real.exp (-(SLₙ).H x J - off) * t / det2 (x.2.1 J) v) • v

variable {n}

/-- All probe comparisons in the frame determined by the origin of the main array. -/
structure ProbeGeometry (ω : StageOmega n) : Prop where
  main : A.MainGeometry ω.1
  D16 : 16 ≤ ω.1.1
  dom : ∀ r c, (ω.1.2.2 r c, ω.1.2.1) ∈ A.domAct n
  xpTag : ∀ r c u, r15TagOf SLₙ βₙ (ω.2.1 (r, c) u) = A.mainTag ω.1
  xqTag : ∀ r c u, r15TagOf SLₙ βₙ (ω.2.2.1 (r, c) u) = A.mainTag ω.1
  tinyBand : ∀ r c l, r15BandOf SLₙ (ω.2.2.2 (r, c, l)) = r15BandOf SLₙ (ω.1.2.2 r c)
  tinyTag : ∀ r c l, r15TagOf SLₙ βₙ (ω.2.2.2 (r, c, l)) = r15TagOf SLₙ βₙ (ω.1.2.2 r c)
  xp : ∀ r c u, A.XProbeGeometry n (ω.1.2.2 r c) (ω.2.1 (r, c) u) (r15DateP SLₙ)
    (unitSectorAxis (A.mainTag ω.1).s_P) ω.1.1 ((99 / 100 : ℝ) * ω.1.2.1)
    (stageProbeParamP_X SLₙ βₙ r c u ω)
  xq : ∀ r c u, A.XProbeGeometry n (ω.1.2.2 r c) (ω.2.2.1 (r, c) u) (r15DateQ SLₙ)
    (unitSectorAxis (A.mainTag ω.1).s_Q) ω.1.1 ((99 / 100 : ℝ) * ω.1.2.1)
    (stageProbeParamQ_X SLₙ βₙ r c u ω)
  tiny : ∀ r c l, A.TinyProbeGeometry n (ω.1.2.2 r c) (ω.2.2.2 (r, c, l))
    (unitSectorAxis (A.mainTag ω.1).s_P) (unitSectorAxis (A.mainTag ω.1).s_Q)
    ω.1.1 ω.1.2.1 (stageTinyParam SLₙ βₙ r c l ω)

/-- The joint comparison holds simultaneously for every main cell and every probe. -/
theorem stageLaw_ae_probeGeometry (hℓ_nn : 0 ≤ ℓ)
    (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C) (n : ℕ) :
    ∀ᵐ ω ∂A.stageLaw hℓ_nn hℓ_lt n, A.ProbeGeometry ω := by
  let SL := L.SL (S.sub' (A.sub₀ n))
  let β := A.β_seq (A.sub₀ n)
  let k := ks (L.sub (S.sub' (A.sub₀ n)))
  have hb := A.stageLaw_basic_props hℓ_nn hℓ_lt n
  have h₀ := A.mainLaw_ae_geometry hℓ_nn hℓ_lt n
  rw [← hb.2.1] at h₀
  have hmain := ae_of_ae_map measurable_fst.aemeasurable h₀
  have hX : ∀ᵐ ω ∂A.stageLaw hℓ_nn hℓ_lt n, ∀ r c u : Fin (n + 2),
      r15PhiXP SL β (ω.2.1 (r, c) u, ω.1.2.1) = r15PhiXP SL β (ω.1.2.2 r c, ω.1.2.1) ∧
      r15PhiXQ SL β (ω.2.2.1 (r, c) u, ω.1.2.1) = r15PhiXQ SL β (ω.1.2.2 r c, ω.1.2.1) :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun c => ae_all_iff.mpr fun u =>
      (hb.2.2.2.2.1 r c u).1.and (hb.2.2.2.2.1 r c u).2
  have hT : ∀ᵐ ω ∂A.stageLaw hℓ_nn hℓ_lt n, ∀ (r c : Fin (n + 2)) (l : Fin 216),
      r15PhiTiny SL β l (ω.2.2.2 (r, c, l), ω.1.2.1) =
        r15PhiTiny SL β l (ω.1.2.2 r c, ω.1.2.1) :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun c => ae_all_iff.mpr fun l =>
      hb.2.2.2.2.2.1 r c l
  have hcons {y : LiftState Torus} (hy : y ∈ A.valSel n) :
      IsConsistentSectionOrbit F k y.1 (SL.H y) y.2.1 :=
    isConsistentSectionOrbit_of_lowerPair SL hy.1.2.2.2.2.2.2.1.2.2.2.2.1
  filter_upwards [hmain, hX, hT, A.stageLaw_ae_probe_geometry hℓ_nn hℓ_lt n] with ω h hx ht hg
  obtain ⟨idx, hi, hd, htrim, hm, hcell⟩ := hg
  have hθ : A.mainTag ω.1 = idx.2.1 := (hm 0 0).1.2
  have hD : 16 ≤ ω.1.1 := by
    rw [hd]
    exact le_trans (by norm_num : (16 : ℝ) ≤ 128) (A.hI_spec n idx hi).2.2.1
  rw [← hd, ← hθ] at hcell
  refine ⟨h, hD, fun r c => mem_iUnion₂.mpr ⟨idx, hi, hm r c, htrim⟩,
    fun r c u => ?_, fun r c u => ?_, fun r c l => ?_, fun r c l => ?_,
    fun r c u => ?_, fun r c u => ?_, fun r c l => ?_⟩
  · exact (congrArg (fun z => z.1.2.2) (hx r c u).1).trans (h.tag r c)
  · exact (congrArg (fun z => z.1.2) (hx r c u).2).trans (h.tag r c)
  · exact congrArg (fun z => z.1.1) (ht r c l)
  · exact congrArg (fun z => z.1.2.2) (ht r c l)
  · obtain ⟨hs, _, hJ, _, hH, hd', _, _, hsh, _, hδ, _, hparam, _⟩ := (hcell r c).2.1 u
    exact ⟨hs, hcons hs, hJ, hH, hd', hsh, hδ, hparam⟩
  · obtain ⟨_, hs, _, hJ, _, _, hH, hd', _, hsh, _, hδ, _, hparam, _⟩ := (hcell r c).2.1 u
    exact ⟨hs, hcons hs, hJ, hH, hd', hsh, hδ, hparam⟩
  · obtain ⟨hs, hP, hQ, hHP, hdP, hHQ, hdQ, hv, hsh, hδ, _⟩ := (hcell r c).2.2.2 l
    exact ⟨hs, hcons hs, hP, hQ, hHP, hdP, hHQ, hdQ, hv, hsh, hδ⟩

private lemma half_le_probe_det {D d d' : ℝ} (hD : 16 ≤ D)
    (hd : 1 / Real.sqrt 2 ≤ d) (hdiff : |d' - d| ≤ D⁻¹) : 1 / 2 ≤ d' := by
  have hs : Real.sqrt 2 ≤ (3 : ℝ) / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h₁ := one_div_le_one_div_of_le (by positivity) hs
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) hD
  rw [one_div, one_div] at h₂
  linarith only [h₁, hd, (abs_le.mp hdiff).1, h₂]

variable {A}

lemma XProbeGeometry.turn {x y : LiftState Torus} {dateOf : LiftState Torus → ℤ}
    {v : ℝ × ℝ} {D X t : ℝ} (g : A.XProbeGeometry n x y dateOf v D X t) :
    ∃ m : ℤ, let J := dateOf x
    (F.phaseLift kₙ (y.1 J) + (m : ℝ) - F.phaseLift kₙ (x.1 J),
      (F.sec kₙ).energy (y.1 J) - (F.sec kₙ).energy (x.1 J)) =
      (Real.exp (-(SLₙ).H x J - X) * t / det2 (x.2.1 J) v) • v := by
  exact ⟨0, by simpa only [Int.cast_zero, add_zero] using g.disp⟩

lemma TinyProbeGeometry.turn {x y : LiftState Torus} {v w : ℝ × ℝ} {D off t : ℝ}
    (g : A.TinyProbeGeometry n x y v w D off t) :
    ∃ m : ℤ, let J := r15DateP SLₙ x
    (F.phaseLift kₙ (y.1 J) + (m : ℝ) - F.phaseLift kₙ (x.1 J),
      (F.sec kₙ).energy (y.1 J) - (F.sec kₙ).energy (x.1 J)) =
      (Real.exp (-(SLₙ).H x J - off) * t / det2 (x.2.1 J) v) • v := by
  exact ⟨0, by simpa only [Int.cast_zero, add_zero] using g.disp⟩

namespace ProbeGeometry

variable {ω : StageOmega n} (h : A.ProbeGeometry ω) (r c : Fin (n + 2))

include h

lemma tinyMainTag (l : Fin 216) :
    r15TagOf SLₙ βₙ (ω.2.2.2 (r, c, l)) = A.mainTag ω.1 :=
  (h.tinyTag r c l).trans (h.main.tag r c)

/-- The tiny displacement in the frame of its main cell. -/
lemma tinyDisp (l : Fin 216) :
    let x := ω.1.2.2 r c
    let y := ω.2.2.2 (r, c, l)
    let J := r15DateP SLₙ x
    let v := unitSectorAxis (r15TagOf SLₙ βₙ x).s_P
    (F.phaseLift kₙ (y.1 J) - F.phaseLift kₙ (x.1 J),
      (F.sec kₙ).energy (y.1 J) - (F.sec kₙ).energy (x.1 J)) =
      (Real.exp (-(SLₙ).H x J - ω.1.2.1) * stageTinyParam SLₙ βₙ r c l ω /
        det2 (x.2.1 J) v) • v := by
  dsimp only
  rw [h.main.tag r c]
  exact (h.tiny r c l).disp

/-- An exact P move at the smaller offset. -/
lemma hmXP (u : Fin (n + 2)) :
    MainShiftMove SLₙ A.pOnLeft (ω.1.2.2 r c) (ω.2.1 (r, c) u) (r15DateP SLₙ (ω.1.2.2 r c))
      (unitSectorAxis (A.mainTag ω.1).s_P) ω.1.1 ((99 / 100 : ℝ) * ω.1.2.1)
      (stageProbeParamP_X SLₙ βₙ r c u ω) := by
  have g := h.xp r c u
  have hd := (h.main.cell r c).detP
  have hj : let y := ω.2.1 (r, c) u
            decide (valleyPDir ((SLₙ).H y) y.2.2 = -1) = A.pOnLeft :=
    (congrArg R15Tag.pOnLeft (h.xpTag r c u)).trans h.main.side
  exact ⟨h.main.sideP r c, (sidePeakDate_P_of_dir hj).trans g.date, h.main.axisP.le,
    half_le_sector_bound.trans hd, half_le_probe_det h.D16 hd g.det, g.height, g.det, g.sheet,
    0, Or.inl (by simpa only [Int.cast_zero, add_zero] using g.disp)⟩

/-- An exact Q move at the smaller offset. -/
lemma hmXQ (u : Fin (n + 2)) :
    MainShiftMove SLₙ (!A.pOnLeft) (ω.1.2.2 r c) (ω.2.2.1 (r, c) u) (r15DateQ SLₙ (ω.1.2.2 r c))
      (unitSectorAxis (A.mainTag ω.1).s_Q) ω.1.1 ((99 / 100 : ℝ) * ω.1.2.1)
      (stageProbeParamQ_X SLₙ βₙ r c u ω) := by
  have g := h.xq r c u
  have hd := (h.main.cell r c).detQ
  have hj : let y := ω.2.2.1 (r, c) u
            decide (valleyPDir ((SLₙ).H y) y.2.2 = -1) = A.pOnLeft :=
    (congrArg R15Tag.pOnLeft (h.xqTag r c u)).trans h.main.side
  exact ⟨h.main.sideQ r c, (sidePeakDate_Q_of_dir hj).trans g.date, h.main.axisQ.le,
    half_le_sector_bound.trans hd, half_le_probe_det h.D16 hd g.det, g.height, g.det, g.sheet,
    0, Or.inl (by simpa only [Int.cast_zero, add_zero] using g.disp)⟩

/-- An exact P move at the original offset, including arbitrarily small parameters. -/
lemma hmTiny (l : Fin 216) :
    MainShiftMove SLₙ A.pOnLeft (ω.1.2.2 r c) (ω.2.2.2 (r, c, l)) (r15DateP SLₙ (ω.1.2.2 r c))
      (unitSectorAxis (A.mainTag ω.1).s_P) ω.1.1 ω.1.2.1 (stageTinyParam SLₙ βₙ r c l ω) := by
  have g := h.tiny r c l
  have hd := (h.main.cell r c).detP
  have hj : let y := ω.2.2.2 (r, c, l)
            decide (valleyPDir ((SLₙ).H y) y.2.2 = -1) = A.pOnLeft :=
    (congrArg R15Tag.pOnLeft (h.tinyMainTag r c l)).trans h.main.side
  exact ⟨h.main.sideP r c, (sidePeakDate_P_of_dir hj).trans g.dateP, h.main.axisP.le,
    half_le_sector_bound.trans hd, half_le_probe_det h.D16 hd g.detP, g.heightP, g.detP, g.sheet,
    0, Or.inl (by simpa only [Int.cast_zero, add_zero] using g.disp)⟩

end ProbeGeometry

end AsymptoticMainArraySeq

end

end SmallParameterStandardMap.TwoPeak.R18
