module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cTiny_Exterior
public import SmallParameterStandardMap.TwoPeak.R18.Step9cArray1_RegularPaths
public import SmallParameterStandardMap.TwoPeak.R18.Step9cShift3_ProbeGeometry

@[expose] public section

/-!
# R18 Step 9c. Tiny P probes in the coupled array

The shared dyadic band and valley tag give the same depth at every stage.
For each regular pair the upper bound on the tiny parameter then gives a
bounded shift of the Q exterior date along the coupled subsequence.
-/

namespace SmallParameterStandardMap.TwoPeak.R18.ArrayCoupling.RegularPaths

open Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal
open TinyShift

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    {A : AsymptoticMainArraySeq L SD_all S}
    {hℓ_nn : 0 ≤ ℓ} {hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C}
    {G : PathEvents} {J : ArrayCoupling A hℓ_nn hℓ_lt G} {ω : J.Ω}
    (h : J.RegularPaths ω) (hg : ∀ n, A.ProbeGeometry (J.stage n ω))

include h hg

/-- Tiny samples use the main dyadic band and the main lower bin edge. -/
lemma tiny_edges (r c : ℕ) (l : Fin 216) (n : ℕ) :
    dyadicBand (rise (J.SL n) (J.state r c (.tiny l) n ω)) = J.D n ω ∧
    lowerBinEdge (rise (J.SL n) (J.state r c (.tiny l) n ω)) = J.edge n ω := by
  have hband {x : LiftState Torus} (hx : x ∈ A.valSel (J.sub n)) :
      dyadicBand (rise (J.SL n) x) = (2 : ℝ) ^ r15BandOf (J.SL n) x := by
    have hr := ENNReal.toReal_strict_mono hx.1.2.2.1.ne hx.1.2.1
    have h₁ := (A.hD1 (J.sub n)).trans (le_max_left _ (100 : ℝ))
    rw [ENNReal.toReal_ofReal (zero_le_one.trans h₁)] at hr
    exact (dyadicBand_spec (h₁.trans hr.le)).2.2.2
  let i := J.ix n r
  let j := J.ix n c
  have hD : dyadicBand (rise (J.SL n) (J.state r c (.tiny l) n ω)) = J.D n ω :=
    calc
      _ = (2 : ℝ) ^ r15BandOf (J.SL n) (J.state r c (.tiny l) n ω) :=
        hband ((hg n).tiny i j l).sel
      _ = (2 : ℝ) ^ r15BandOf (J.SL n) (J.state r c .main n ω) :=
        congrArg (fun b : ℕ => (2 : ℝ) ^ b) ((hg n).tinyBand i j l)
      _ = dyadicBand (rise (J.SL n) (J.state r c .main n ω)) :=
        (hband ((h.geom n).sel i j)).symm
      _ = _ := (h.geom n).band i j
  have ht := ((hg n).tinyTag i j l).trans ((h.geom n).tag i j)
  refine ⟨hD, ?_⟩
  change _ = (A.mainTag (J.main n ω)).bHat (J.D n ω)
  rw [← ht, ← hD]
  rfl

/-- A fixed tiny P probe moves the Q exterior by a bounded number of dates. -/
theorem tiny_Q_shift (r c : ℕ) (l : Fin 216) :
    ∃ K : ℕ, ∀ᶠ n in atTop,
      |J.exterior r c (.tiny l) false (!A.pOnLeft) n ω -
        J.exterior r c .main false (!A.pOnLeft) n ω| ≤ (K : ℤ) := by
  obtain ⟨_, hK⟩ := h.paths r c .main 0
  obtain ⟨_, hK'⟩ := h.paths r c (.tiny l) 0
  apply A.tiny_Q_exterior_shift J.mono.tendsto_atTop (x := fun n => J.state r c .main n ω)
    (y := fun n => J.state r c (.tiny l) n ω) (off := fun n => J.x n ω)
    (τ := fun n => J.tinyParam n r c l ω)
  filter_upwards [hK, hK', (h.toParameterLimits.tiny_bands r c).1] with n hn hn' hτ
  let i := J.ix n r
  let j := J.ix n c
  have ht := (hg n).tiny i j l
  refine ⟨hn.1, ht.sel, hn.2, hn'.2, (hg n).tinyBand i j l, (hg n).tinyTag i j l, ht.dateP, ?_, ?_⟩
  · rw [show r15TagOf (J.SL n) (A.stageBeta (J.sub n)) (J.state r c .main n ω) =
        A.mainTag (J.main n ω) from (h.geom n).tag i j]
    exact ht.disp
  · have he : lowerBinEdge (rise (J.SL n) (J.state r c .main n ω)) = J.edge n ω :=
      (h.geom n).lowerEdge i j
    rw [he, show (8 / 5 : ℝ) = 1.6 by norm_num]
    exact (hτ l).2

end

end SmallParameterStandardMap.TwoPeak.R18.ArrayCoupling.RegularPaths
