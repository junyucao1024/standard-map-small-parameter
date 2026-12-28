module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cArray3_UniformBounds

@[expose] public section

/-!
# R18. Geometric estimates for a fixed square

The paths in each cell are the actual coupled orbits. Their vectors and heights
are read directly from the stationary lift. The compactness argument supplies
bounds simultaneously at the two exteriors of each arm, the offset probes,
and every one of the 216 tiny probes.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology Matrix

noncomputable section

set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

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

abbrev mainOrb (n r c : ℕ) (ω : J.Ω) := (J.mainPath n r c ω).1

abbrev mainH (n r c : ℕ) (ω : J.Ω) := (J.SL n).H (J.mainPath n r c ω)

abbrev mainVec (n r c : ℕ) (ω : J.Ω) := (J.mainPath n r c ω).2.1

abbrev probeOrbP_X (n r c u : ℕ) (ω : J.Ω) := (J.state r c (.xp u) n ω).1

abbrev probeHP_X (n r c u : ℕ) (ω : J.Ω) := (J.SL n).H (J.state r c (.xp u) n ω)

abbrev probeVecP_X (n r c u : ℕ) (ω : J.Ω) := (J.state r c (.xp u) n ω).2.1

abbrev probeOrbQ_X (n r c u : ℕ) (ω : J.Ω) := (J.state r c (.xq u) n ω).1

abbrev probeHQ_X (n r c u : ℕ) (ω : J.Ω) := (J.SL n).H (J.state r c (.xq u) n ω)

abbrev probeVecQ_X (n r c u : ℕ) (ω : J.Ω) := (J.state r c (.xq u) n ω).2.1

abbrev tinyOrbP (n r c : ℕ) (l : Fin 216) (ω : J.Ω) := (J.state r c (.tiny l) n ω).1

abbrev tinyH (n r c : ℕ) (l : Fin 216) (ω : J.Ω) := (J.SL n).H (J.state r c (.tiny l) n ω)

abbrev tinyVecP (n r c : ℕ) (l : Fin 216) (ω : J.Ω) := (J.state r c (.tiny l) n ω).2.1

/-- Orbit and exterior comparison at the contracted offset. -/
def ProbeLaw (n r c u : ℕ) (ω : J.Ω) (C_B : ℝ) : Prop :=
  let k := ks (J.idx n)
  let orb := J.mainOrb n r c ω
  let h := J.mainH n r c ω
  let e := J.mainVec n r c ω
  let tP := J.dateP n r c ω
  let tQ := J.dateQ n r c ω
  let aP := J.aP n r c ω
  let aQ := J.aQ n r c ω
  let X_off := (99 / 100 : ℝ) * J.x n ω
  let pOrbP := J.probeOrbP_X n r c u ω
  let pHP := J.probeHP_X n r c u ω
  let pVecP := J.probeVecP_X n r c u ω
  let pExtP := J.pExtP n r c u ω
  let pOrbQ := J.probeOrbQ_X n r c u ω
  let pHQ := J.probeHQ_X n r c u ω
  let pVecQ := J.probeVecQ_X n r c u ω
  let pExtQ := J.pExtQ n r c u ω
  IsConsistentSectionOrbit F k pOrbP pHP pVecP ∧
  IsConsistentSectionOrbit F k pOrbQ pHQ pVecQ ∧
  |pHP tP - h tP| ≤ (J.D n ω)⁻¹ ∧
  |det2 (pVecP tP) (J.axisP n ω) - det2 (e tP) (J.axisP n ω)| ≤ (J.D n ω)⁻¹ ∧
  |(pExtP - aP : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
  |pHP pExtP + X_off| ≤ C_B ∧ |pHP aP + X_off| ≤ C_B ∧
  |pHQ tQ - h tQ| ≤ (J.D n ω)⁻¹ ∧
  |det2 (pVecQ tQ) (J.axisQ n ω) - det2 (e tQ) (J.axisQ n ω)| ≤ (J.D n ω)⁻¹ ∧
  |(pExtQ - aQ : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
  |pHQ pExtQ + X_off| ≤ C_B ∧ |pHQ aQ + X_off| ≤ C_B ∧
  (F.sec k).sheet (pOrbP tP) = (F.sec k).sheet (orb tP) ∧
  (F.sec k).sheet (pOrbQ tQ) = (F.sec k).sheet (orb tQ) ∧
  (∃ m_turn : ℤ,
    let dP := det2 (e tP) (J.axisP n ω)
    let disp := (Real.exp (-(h tP) - X_off) * J.paramP n r c u ω / dP) • J.axisP n ω
    (F.phaseLift k (pOrbP tP) + (m_turn : ℝ) - F.phaseLift k (orb tP),
     (F.sec k).energy (pOrbP tP) - (F.sec k).energy (orb tP)) = disp) ∧
  (∃ m_turn : ℤ,
    let dQ := det2 (e tQ) (J.axisQ n ω)
    let disp := (Real.exp (-(h tQ) - X_off) * J.paramQ n r c u ω / dQ) • J.axisQ n ω
    (F.phaseLift k (pOrbQ tQ) + (m_turn : ℝ) - F.phaseLift k (orb tQ),
     (F.sec k).energy (pOrbQ tQ) - (F.sec k).energy (orb tQ)) = disp)

/-- Comparison of a tiny probe at both exterior dates of both paths. -/
def TinyLaw (n r c : ℕ) (l : Fin 216) (ω : J.Ω) (C_B c_vel : ℝ) : Prop :=
  let k := ks (J.idx n)
  let orb := J.mainOrb n r c ω
  let h := J.mainH n r c ω
  let e := J.mainVec n r c ω
  let tP := J.dateP n r c ω
  let tQ := J.dateQ n r c ω
  let oP := J.oP n r c ω
  let oQ := J.oQ n r c ω
  let ℓ_n := J.edge n ω - J.x n ω
  let tOrb := J.tinyOrbP n r c l ω
  let th := J.tinyH n r c l ω
  let te := J.tinyVecP n r c l ω
  let toP := J.toP n r c l ω
  let toQ := J.toQ n r c l ω
  IsConsistentSectionOrbit F k tOrb th te ∧
  Real.exp (-1.8 * ℓ_n) ≤ |J.tinyParam n r c l ω| ∧
  |J.tinyParam n r c l ω| ≤ Real.exp (-1.6 * ℓ_n) ∧
  |th tP - h tP| ≤ (J.D n ω)⁻¹ ∧
  |det2 (te tP) (J.axisP n ω) - det2 (e tP) (J.axisP n ω)| ≤ (J.D n ω)⁻¹ ∧
  |th tQ - h tQ| ≤ (J.D n ω)⁻¹ ∧
  |det2 (te tQ) (J.axisQ n ω) - det2 (e tQ) (J.axisQ n ω)| ≤ (J.D n ω)⁻¹ ∧
  |(toP - oP : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
  |(toQ - oQ : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
  |th toP + J.x n ω| ≤ C_B ∧ |th toQ + J.x n ω| ≤ C_B ∧
  norm2 (te 0 - e 0) ≤ C_B * Real.exp (-Real.sqrt (J.D n ω)) ∧
  (∀ t : ℤ,
    (F.sec k).stepBound (tOrb t) ≤
      C_B * (2 + (min (t - toP).natAbs (t - toQ).natAbs : ℝ)) ^ C_B) ∧
  (∀ t : ℤ, min (min 0 tP) toP ≤ t → t ≤ max (max 0 tP) toP →
    th t ≤ th tP + C_B ∧
    (∀ s : ℤ, min tP t ≤ s → s ≤ max tP t →
      J.x n ω + th t ≤ pathRatio A.a_ref * (J.x n ω + th s) + C_B)) ∧
  (∀ t : ℤ, min (min 0 tQ) toQ ≤ t → t ≤ max (max 0 tQ) toQ →
    th t ≤ th tQ + C_B ∧
    (∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t →
      J.x n ω + th t ≤ pathRatio A.a_ref * (J.x n ω + th s) + C_B)) ∧
  (∀ t : ℤ, min toP toQ ≤ t → t ≤ max toP toQ →
    ((min (t - toP).natAbs (t - toQ).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
      J.x n ω + th t) ∧
  (F.sec k).sheet (tOrb tP) = (F.sec k).sheet (orb tP) ∧
  (∃ m_turn : ℤ,
    let dP := det2 (e tP) (J.axisP n ω)
    let disp := (Real.exp (-(h tP) - J.x n ω) *
      J.tinyParam n r c l ω / dP) • J.axisP n ω
    (F.phaseLift k (tOrb tP) + (m_turn : ℝ) - F.phaseLift k (orb tP),
     (F.sec k).energy (tOrb tP) - (F.sec k).energy (orb tP)) = disp) ∧
  (∀ t : ℤ, min tQ toQ ≤ t → t ≤ max tQ toQ →
    let dQ := det2 (te tQ) (J.axisQ n ω)
    let T_Qt := transferMat ((F.sec k).returnDeriv) tOrb tQ t
    norm2 (matApp T_Qt ((Real.exp (-(th tQ) - J.x n ω) / dQ) • J.axisQ n ω)) ≤
      C_B * Real.exp (-c_vel * (J.x n ω + th t))) ∧
  IsOutwardRecordAt F k tOrb (te toP) toP A.pOnLeft ℓ_n C_B ∧
  IsOutwardRecordAt F k tOrb (te toQ) toQ (!A.pOnLeft) ℓ_n C_B ∧
  IsOutwardRecordAt F k tOrb (te oP) oP A.pOnLeft ℓ_n C_B ∧
  IsOutwardRecordAt F k tOrb (te oQ) oQ (!A.pOnLeft) ℓ_n C_B

private lemma half_of_probe_det {D d d' : ℝ}
    (hD : 16 ≤ D) (hd : 1 / Real.sqrt 2 ≤ d) (hdiff : |d' - d| ≤ D⁻¹) : 1 / 2 ≤ d' := by
  have hs : Real.sqrt 2 ≤ (3 : ℝ) / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h₁ := one_div_le_one_div_of_le (by positivity) hs
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) hD
  rw [one_div, one_div] at h₂
  linarith only [h₁, hd, (abs_le.mp hdiff).1, h₂]

namespace RegularPaths

variable {J} {ω : J.Ω} (p : J.RegularPaths ω) (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus)
  (hg : ∀ n, A.ProbeGeometry (J.stage n ω))

include p H hg

theorem probe_law (r c u : ℕ) :
    ∀ᶠ z in boundStages, J.ProbeLaw z.1 r c u ω z.2.1 := by
  filter_upwards [(p.probeP_shift H hg r c u).eventually, (p.probeQ_shift H hg r c u).eventually]
    with z hp hq
  have a := (hg z.1).xp (J.ix z.1 r) (J.ix z.1 c) (J.ix z.1 u)
  have b := (hg z.1).xq (J.ix z.1 r) (J.ix z.1 c) (J.ix z.1 u)
  exact ⟨a.consistent, b.consistent, a.height, a.det, hp.1, hp.2.1, hp.2.2,
    b.height, b.det, hq.1, hq.2.1, hq.2.2, a.sheet, b.sheet, a.turn, b.turn⟩

theorem tiny_law (r c : ℕ) (l : Fin 216) :
    ∀ᶠ z in boundStages, J.TinyLaw z.1 r c l ω z.2.1 z.2.2 := by
  filter_upwards [p.tiny_outward H hg r c l, p.uniform_path r c (.tiny l) 0,
    eventually_stage (p.tiny_bands r c).1, eventually_bound 2] with z ho hpath hτ hB
  obtain ⟨_,h⟩ := hpath
  have ht := (hg z.1).tiny (J.ix z.1 r) (J.ix z.1 c) l
  have d := half_of_probe_det (hg z.1).D16
    ((p.geom z.1).cell (J.ix z.1 r) (J.ix z.1 c)).detQ ht.detQ
  have hP := h.hP
  have hQ := h.hQ
  change PathArm _ _ (r15DateP (J.SL z.1) (J.state r c (.tiny l) z.1 ω)) _ _ _ _ _ at hP
  change PathArm _ _ (r15DateQ (J.SL z.1) (J.state r c (.tiny l) z.1 ω)) _ _ _ _ _ at hQ
  have hdP : r15DateP (J.SL z.1) (J.state r c (.tiny l) z.1 ω) = J.dateP z.1 r c ω := ht.dateP
  have hdQ : r15DateQ (J.SL z.1) (J.state r c (.tiny l) z.1 ω) = J.dateQ z.1 r c ω := ht.dateQ
  rw [hdP] at hP
  rw [hdQ] at hQ
  exact ⟨ht.consistent, (hτ l).1, (hτ l).2, ht.heightP, ht.detP, ht.heightQ, ht.detQ,
    ho.1, ho.2.1, hP.hheight, hQ.hheight,
    ht.valVec.trans (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le),
    h.hstep, hP.hshape, hQ.hshape, h.hend, ht.sheet, ht.turn,
    hQ.hvel (J.axisQ z.1 ω) (p.geom z.1).axisQ.le d, ho.2.2⟩

end RegularPaths

/-- All geometric estimates for one cell at one stage. -/
def CellLaw (n M_idx r c : ℕ) (ω : J.Ω) (C_B c_vel : ℝ) : Prop :=
  let k := ks (J.idx n)
  let orb := J.mainOrb n r c ω
  let h := J.mainH n r c ω
  let e := J.mainVec n r c ω
  let tP := J.dateP n r c ω
  let tQ := J.dateQ n r c ω
  let oP := J.oP n r c ω
  let oQ := J.oQ n r c ω
  let aP := J.aP n r c ω
  let aQ := J.aQ n r c ω
  let X_off := (99 / 100 : ℝ) * J.x n ω
  let ℓ_n := J.edge n ω - J.x n ω
  let W_zP : ℝ × ℝ :=
    matApp (transferMat ((F.sec k).returnDeriv) orb tP 0)
      ((Real.exp (-(h tP)) / det2 (e tP) (J.axisP n ω)) • J.axisP n ω)
  let W_zQ : ℝ × ℝ :=
    matApp (transferMat ((F.sec k).returnDeriv) orb tQ 0)
      ((Real.exp (-(h tQ)) / det2 (e tQ) (J.axisQ n ω)) • J.axisQ n ω)
  let orb00 := J.mainOrb n 0 0 ω
  let h00 := J.mainH n 0 0 ω
  let e00 := J.mainVec n 0 0 ω
  let tP00 := J.dateP n 0 0 ω
  let tQ00 := J.dateQ n 0 0 ω
  let W_zP00 : ℝ × ℝ :=
    matApp (transferMat ((F.sec k).returnDeriv) orb00 tP00 0)
      ((Real.exp (-(h00 tP00)) / det2 (e00 tP00) (J.axisP n ω)) • J.axisP n ω)
  let W_zQ00 : ℝ × ℝ :=
    matApp (transferMat ((F.sec k).returnDeriv) orb00 tQ00 0)
      ((Real.exp (-(h00 tQ00)) / det2 (e00 tQ00) (J.axisQ n ω)) • J.axisQ n ω)
  IsConsistentSectionOrbit F k orb h e ∧
  tQ = tQ00 ∧
  (if A.pOnLeft then oP < aP ∧ aP < tP ∧ tP < 0 ∧ 0 < tQ ∧ tQ < aQ ∧ aQ < oQ
    else oQ < aQ ∧ aQ < tQ ∧ tQ < 0 ∧ 0 < tP ∧ tP < aP ∧ aP < oP) ∧
  |h tQ - J.edge n ω| ≤ (J.D n ω)⁻¹ ∧
  h tQ ≤ h tP ∧
  (1 / Real.sqrt 2 : ℝ) ≤ det2 (e tP) (J.axisP n ω) ∧
  (1 / Real.sqrt 2 : ℝ) ≤ det2 (e tQ) (J.axisQ n ω) ∧
  |det2 (e tP) (J.axisP n ω) - det2 (J.mainVec n r 0 ω (J.dateP n r 0 ω)) (J.axisP n ω)| ≤
    (J.D n ω)⁻¹ ∧
  |h tP - J.mainH n r 0 ω (J.dateP n r 0 ω)| ≤ (J.D n ω)⁻¹ ∧
  |det2 (e tQ) (J.axisQ n ω) - det2 (J.mainVec n 0 c ω tQ) (J.axisQ n ω)| ≤ (J.D n ω)⁻¹ ∧
  |h tQ - J.mainH n 0 c ω tQ| ≤ (J.D n ω)⁻¹ ∧
  -- Valley compatibility and common tag bounds (`R17` L35 & L52, `R21` L35–36)
  (F.sec k).sheet (orb 0) = (F.sec k).sheet (orb00 0) ∧
  (∃ m_val : ℤ,
    norm2 ((F.phaseLift k (orb 0) + (m_val : ℝ) - F.phaseLift k (orb00 0),
      (F.sec k).energy (orb 0) - (F.sec k).energy (orb00 0))) ≤ (J.D n ω)⁻¹) ∧
  norm2 (e 0 - e00 0) ≤ C_B * Real.exp (-Real.sqrt (J.D n ω)) ∧
  norm2 (W_zP - W_zP00) ≤ C_B * Real.exp (-Real.sqrt (J.D n ω)) ∧
  norm2 (W_zQ - W_zQ00) ≤ C_B * Real.exp (-Real.sqrt (J.D n ω)) ∧
  det2 W_zP W_zQ ≠ 0 ∧
  |Real.log (|det2 W_zP W_zQ|)| ≤ J.x n ω / (M_idx + 1000 : ℝ) + C_B ∧
  -- Exterior heights, running minima, and bounded exterior date shifts (`R17`, `R22` item 1)
  |h oP + J.x n ω| ≤ C_B ∧ |h oQ + J.x n ω| ≤ C_B ∧
  |h aP + X_off| ≤ C_B ∧ |h aQ + X_off| ≤ C_B ∧
  (∀ s : ℤ, min tP oP ≤ s → s ≤ max tP oP → h oP ≤ h s) ∧
  (∀ s : ℤ, min tQ oQ ≤ s → s ≤ max tQ oQ → h oQ ≤ h s) ∧
  (∀ s : ℤ, min tP aP ≤ s → s ≤ max tP aP → h aP ≤ h s) ∧
  (∀ s : ℤ, min tQ aQ ≤ s → s ≤ max tQ aQ → h aQ ≤ h s) ∧
  |(oP - J.oP n r 0 ω : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
  |(oQ - J.oQ n 0 c ω : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
  |(aP - J.aP n r 0 ω : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
  |(aQ - J.aQ n 0 c ω : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧
  -- Step bounds relative to both `(oP, oQ)` and `(aP, aQ)` (`R17` L29, `R22` item 1)
  (∀ t : ℤ,
    (F.sec k).stepBound (orb t) ≤
      C_B * (2 + (min (t - oP).natAbs (t - oQ).natAbs : ℝ)) ^ C_B ∧
    (F.sec k).stepBound (orb t) ≤
      C_B * (2 + (min (t - aP).natAbs (t - aQ).natAbs : ℝ)) ^ C_B) ∧
  -- Shape (`1 ≤ pathRatio A.a_ref < 2`), inner `[0, J]`, and end `(4/5)` bounds at both `x` and `X`
  (∀ t : ℤ, min (min 0 tP) oP ≤ t → t ≤ max (max 0 tP) oP →
    h t ≤ h tP + C_B ∧
    (∀ s : ℤ, min tP t ≤ s → s ≤ max tP t →
      J.x n ω + h t ≤ pathRatio A.a_ref * (J.x n ω + h s) + C_B)) ∧
  (∀ t : ℤ, min (min 0 tQ) oQ ≤ t → t ≤ max (max 0 tQ) oQ →
    h t ≤ h tQ + C_B ∧
    (∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t →
      J.x n ω + h t ≤ pathRatio A.a_ref * (J.x n ω + h s) + C_B)) ∧
  (∀ t : ℤ, min (min 0 tP) aP ≤ t → t ≤ max (max 0 tP) aP →
    h t ≤ h tP + C_B ∧
    (∀ s : ℤ, min tP t ≤ s → s ≤ max tP t →
      X_off + h t ≤ pathRatio A.a_ref * (X_off + h s) + C_B)) ∧
  (∀ t : ℤ, min (min 0 tQ) aQ ≤ t → t ≤ max (max 0 tQ) aQ →
    h t ≤ h tQ + C_B ∧
    (∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t →
      X_off + h t ≤ pathRatio A.a_ref * (X_off + h s) + C_B)) ∧
  (∀ t : ℤ, min 0 tP ≤ t → t ≤ max 0 tP →
    0 ≤ h t ∧ ∀ s : ℤ, min tP t ≤ s → s ≤ max tP t →
      h t ≤ 2 * h s + J.x n ω / 12 + C_B) ∧
  (∀ t : ℤ, min 0 tQ ≤ t → t ≤ max 0 tQ →
    0 ≤ h t ∧ ∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t →
      h t ≤ 2 * h s + J.x n ω / 12 + C_B) ∧
  (∀ t : ℤ, min oP oQ ≤ t → t ≤ max oP oQ →
    ((min (t - oP).natAbs (t - oQ).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
      J.x n ω + h t) ∧
  (∀ t : ℤ, min aP aQ ≤ t → t ≤ max aP aQ →
    ((min (t - aP).natAbs (t - aQ).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
      X_off + h t) ∧
  -- Scale-`m` analytic displacement transfer disks near all four exteriors (`R22` item 1)
  HasScaleTransferDisks F k orb oP ((M_idx + 1 : ℕ) : ℝ) C_B ∧
  HasScaleTransferDisks F k orb oQ ((M_idx + 1 : ℕ) : ℝ) C_B ∧
  HasScaleTransferDisks F k orb aP ((M_idx + 1 : ℕ) : ℝ) C_B ∧
  HasScaleTransferDisks F k orb aQ ((M_idx + 1 : ℕ) : ℝ) C_B ∧
  -- Exact row `P`-move & `O(e^{-196 D})` rounded column `Q`-move in section charts (`R16`/`R17`)
  (let zP := orb tP
   let zP0 := J.mainOrb n r 0 ω (J.dateP n r 0 ω)
   J.dateP n r 0 ω = tP ∧
   (F.sec k).sheet zP = (F.sec k).sheet zP0 ∧
   ∃ m_turn : ℤ,
     let dP := det2 (J.mainVec n r 0 ω tP) (J.axisP n ω)
     let disp := (Real.exp (-(J.mainH n r 0 ω tP) - J.x n ω) *
       J.tMove n r c ω / dP) • J.axisP n ω
     (F.phaseLift k zP + (m_turn : ℝ) - F.phaseLift k zP0,
      (F.sec k).energy zP - (F.sec k).energy zP0) = disp) ∧
  (let zQ := orb tQ
   let zQ0 := J.mainOrb n 0 c ω tQ
   (F.sec k).sheet zQ = (F.sec k).sheet zQ0 ∧
   ∃ m_turn : ℤ,
     let dQ := det2 (J.mainVec n 0 c ω tQ) (J.axisQ n ω)
     let disp := (Real.exp (-(J.mainH n 0 c ω tQ) - J.x n ω) *
       J.sMove n r c ω / dQ) • J.axisQ n ω
     norm2 ((F.phaseLift k zQ + (m_turn : ℝ) - F.phaseLift k zQ0,
       (F.sec k).energy zQ - (F.sec k).energy zQ0) - disp) ≤
       C_B * Real.exp (-196 * J.D n ω)) ∧
  (∀ u ≤ M_idx, J.ProbeLaw n r c u ω C_B) ∧
  (∀ l, J.TinyLaw n r c l ω C_B c_vel) ∧
  IsOutwardRecordAt F k orb (e oP) oP A.pOnLeft ℓ_n C_B ∧
  IsOutwardRecordAt F k orb (e oQ) oQ (!A.pOnLeft) ℓ_n C_B

/-- The square inspected at precision `M_idx` includes both anchors. -/
def SquareLaw (n M_idx : ℕ) (ω : J.Ω) (C_B c_vel : ℝ) : Prop :=
  M_idx < J.width n ∧
  1 ≤ J.D n ω ∧ J.D n ω ≤ J.edge n ω ∧ J.edge n ω < 2 * J.D n ω ∧
  (1 / 32 : ℝ) * J.D n ω ≤ min (J.x n ω) (J.edge n ω - J.x n ω) ∧
  norm2 (J.axisP n ω) = 1 ∧ norm2 (J.axisQ n ω) = 1 ∧
  (∀ r ≤ M_idx, J.tMove n r 0 ω = 0) ∧
  (∀ c ≤ M_idx, J.sMove n 0 c ω = 0) ∧
  ∀ r ≤ M_idx, ∀ c ≤ M_idx, J.CellLaw n M_idx r c ω C_B c_vel

namespace RegularPaths

variable {J} {ω : J.Ω} (p : J.RegularPaths ω) (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus)
  (hg : ∀ n, A.ProbeGeometry (J.stage n ω))

include p H hg

theorem cell_law (M r c : ℕ) :
    ∀ᶠ z in boundStages, J.CellLaw z.1 M r c ω z.2.1 z.2.2 := by
  have hprobe : ∀ᶠ z in boundStages, ∀ u ≤ M, J.ProbeLaw z.1 r c u ω z.2.1 :=
    eventually_bounded_indices M fun u _ => p.probe_law H hg r c u
  have htiny : ∀ᶠ z in boundStages, ∀ l, J.TinyLaw z.1 r c l ω z.2.1 z.2.2 :=
    eventually_all.mpr (p.tiny_law H hg r c)
  have hangle := A.eventually_mainAngle J.mono.tendsto_atTop (Eventually.of_forall p.geom) M
  filter_upwards [hprobe, htiny, eventually_stage hangle, p.uniform_path r c .main M,
    p.main_outward r c, p.main_shifts H r c, eventually_bound 2]
    with z hpr hti hang hpath hout hshift hB
  obtain ⟨_,h⟩ := hpath
  obtain ⟨hoP,hoQ,haP,haQ⟩ := hshift
  let i := J.ix z.1 r
  let j := J.ix z.1 c
  have g := (p.geom z.1).cell i j
  have hmul : 2 * Real.exp (-Real.sqrt (J.D z.1 ω)) ≤
      z.2.1 * Real.exp (-Real.sqrt (J.D z.1 ω)) :=
    mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
  have ha := (hang i j).trans (le_add_of_nonneg_right (le_trans (by norm_num) hB))
  obtain ⟨hsh,m,hδ⟩ := (p.geom z.1).moveQ i j
  have hδ' := hδ.trans (le_mul_of_one_le_left (Real.exp_pos _).le
    (le_trans (by norm_num) hB))
  exact ⟨g.consistent, g.dateQ, h.horder, g.level, g.heights, g.detP, g.detQ,
    g.detP_diff, g.heightP_diff, g.detQ_diff, g.heightQ_diff,
    g.sheet, g.valley, g.vec.trans hmul, g.WP.trans hmul, g.WQ.trans hmul, g.angle_ne, ha,
    h.hP.hheight, h.hQ.hheight, h.hPX.hheight, h.hQX.hheight,
    h.hP.hmin, h.hQ.hmin, h.hPX.hmin, h.hQX.hmin, hoP, hoQ, haP, haQ,
    fun t => ⟨h.hstep t, h.hstepX t⟩,
    h.hP.hshape, h.hQ.hshape, h.hPX.hshape, h.hQX.hshape,
    h.hinnerP, h.hinnerQ, h.hend, h.hendX,
    h.hP.hdisk, h.hQ.hdisk, h.hPX.hdisk, h.hQX.hdisk,
    (p.geom z.1).moveP i j, ⟨hsh,m,hδ'⟩, hpr, hti, hout⟩

theorem square_law (M : ℕ) :
    ∀ᶠ z in boundStages, J.SquareLaw z.1 M ω z.2.1 z.2.2 := by
  have hcell : ∀ᶠ z in boundStages,
      ∀ r ≤ M, ∀ c ≤ M, J.CellLaw z.1 M r c ω z.2.1 z.2.2 :=
    eventually_bounded_indices M fun r _ =>
      eventually_bounded_indices M fun c _ => p.cell_law H hg M r c
  filter_upwards [hcell, eventually_stage (J.width_top.eventually_gt_atTop M)] with z hc hw
  have g := p.geom z.1
  exact ⟨hw, g.D1, g.edge_lo, g.edge_hi, g.trim, g.axisP, g.axisQ,
    fun r _ => g.t_zero (J.ix z.1 r), fun c _ => g.s_zero (J.ix z.1 c), hc⟩

/-- A common pair of constants works simultaneously on a tail of the square. -/
theorem uniform_square (M : ℕ) :
    ∃ (B c : ℝ) (n₀ : ℕ), 1 ≤ B ∧ 0 < c ∧ ∀ n ≥ n₀, J.SquareLaw n M ω B c :=
  extract_bounds (P := fun n B c => J.SquareLaw n M ω B c) (p.square_law H hg M)

end RegularPaths

end ArrayCoupling

end

end SmallParameterStandardMap.TwoPeak.R18
