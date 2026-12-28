module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2a3b2_SinglePeakHyp
public import SmallParameterStandardMap.TwoPeak.R18.Step6e2c2a2_SelectionCrossings
public import SmallParameterStandardMap.TwoPeak.R18.Step6e2c2b2_HeightInvariance

@[expose] public section

/-!
# `R18` Step 7b2b1b: Germ-Indicator Selection Limit & Multi-Copy Peak-Displacement Coupling

Constructs the compact auxiliary record space `GermIndSpace := GermSpace × (ℤ → I1)` tracking both
the stage transfer germ `stageGerm` and the countable family of `SinglePeakGoodPair` indicators
`G_good k` (`k : ℕ`, failure mass `≤ 1 / (k + 2)`).
Exports:
1. `GermIndSpace`, `indI1`, `measurable_indI1`: compact metric germ-plus-indicator space.
2. `SinglePeakSelPack`, `exists_singlePeakSelPack`: packages the `CoupledSelectionLimit` `CS` on
   `GermIndSpace`, the events `Ω_good k = { (z_aux ω).2 k = 1 }` with `CS.ℙ_s (Ω_good k)ᶜ ≤ 1 / (k + 2)`
   and `CS.ℙ_s (⋃ k, Ω_good k) = 1`, and eventual membership `CS.stg m ω ∈ G_good k` on `Ω_good k`.
3. `exists_coupled_multi_peak_limit`: for any `N : ℕ` and `τ : Fin N → ℝ`, constructs a coupled
   multi-copy probability space `(Ω_c, ℙ_c)` via diagonal `exists_asymp_peak_displacement_coupling` +
   `NestedCoupling.exists_subseq_ae_coupled_restoration` whose `0`-th marginal law matches `CS`
   (including `z_aux : GermIndSpace`), whose `a`-th marginal laws match `CS`'s endpoints, and whose
   simultaneous `G_good k'` + `PeakDispMatch` i.o. failure probability is `≤ (N + 1) / (k' + 2)`
   (or `≤ N / (k' + 2)` for the copies alone).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Compact metric Borel space encoding a `2 × 2` matrix germ plus countable `I1`-indicators. -/
abbrev GermIndSpace := GermSpace × (ℤ → I1)

/-- Compact metric space of left/right endpoint records `(w_L, u_L_sq, w_R, u_R_sq)`. -/
abbrev EndRecSpace := (KLimPath × I1) × (KLimPath × I1)

@[instance_reducible]
instance instMeasurableSpaceFinEndRec (N : ℕ) : MeasurableSpace (Fin N → EndRecSpace) :=
  @MeasurableSpace.pi (Fin N) (fun _ => EndRecSpace) (fun _ => inferInstance)

@[instance_reducible]
noncomputable instance instMetricSpaceFinEndRec (N : ℕ) : MetricSpace (Fin N → EndRecSpace) :=
  @metricSpacePi (Fin N) (fun _ => EndRecSpace) _ (fun _ => inferInstance)

instance instCompactSpaceFinEndRec (N : ℕ) : CompactSpace (Fin N → EndRecSpace) :=
  @Pi.compactSpace (Fin N) (fun _ => EndRecSpace) (fun _ => inferInstance) (fun _ => inferInstance)

instance instBorelSpaceFinEndRec (N : ℕ) : BorelSpace (Fin N → EndRecSpace) := by
  have _ : BorelSpace KLimStep := inferInstance
  have _ : BorelSpace KLimPath := Pi.borelSpace
  have h3 : BorelSpace EndRecSpace := inferInstance
  exact @Pi.borelSpace (Fin N) (fun _ => EndRecSpace) _ (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => h3)

/-- Compact metric space of full `0`-th copy records `(EndRecSpace, GermIndSpace)`. -/
abbrev FullRecSpace := (KLimPath × I1) × (KLimPath × I1) × GermIndSpace

private lemma measurableSet_peakDispMatch_all {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {N : ℕ} (τ : Fin N → ℝ) (ε₀ : ℝ) :
    MeasurableSet { p : (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ) |
      ∀ a : Fin N, PeakDispMatch SL (τ a) ε₀ ε₀ p.1 (p.2 a) } := by
  have hq_m : ∀ τ₀ : ℝ,
      MeasurableSet { q : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) | PeakDispMatch SL τ₀ ε₀ ε₀ q.1 q.2 } := fun τ₀ => by
    have hq1 : Measurable fun q : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) => toPeakEnd SL q.1 :=
      (measurable_toPeakEnd SL).comp measurable_fst
    have hq2 : Measurable fun q : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) => toPeakEnd SL q.2 :=
      (measurable_toPeakEnd SL).comp measurable_snd
    have hz1 := (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp (measurable_fst.comp (measurable_fst.comp hq1))
    have hz2 := (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp (measurable_fst.comp (measurable_fst.comp hq2))
    have he1 := (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) 0).comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp hq1)))
    have he2 := (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) 0).comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp hq2)))
    have hs1 := (measurable_fst.comp (measurable_unitTag 0)).comp he1
    have hax_m : Measurable (peakCoordAxis : ℝ × ℝ → ℝ × ℝ) := by
      rw [show (peakCoordAxis : ℝ × ℝ → ℝ × ℝ) = fun e => unitSectorAxis (unitSector e) from funext fun e => (unitSectorAxis_eq_peakCoordAxis e).symm]
      exact (measurable_from_top (f := unitSectorAxis)).comp (measurable_fst.comp (measurable_unitTag 0))
    have htr1 := (measurable_from_prod_countable_right (f := fun q : Fin 4 × Torus => sheetTransCoord F k q.1 q.2)
      fun s => measurable_sheetTransCoord F k s).comp (hs1.prodMk hz1)
    have htr2 := (measurable_from_prod_countable_right (f := fun q : Fin 4 × Torus => sheetTransCoord F k q.1 q.2)
      fun s => measurable_sheetTransCoord F k s).comp (hs1.prodMk hz2)
    have hnorm2_m : Measurable (norm2 : ℝ × ℝ → ℝ) :=
      Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
    have hdet2_m : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => det2 p.1 p.2 :=
      ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_snd)).sub
        ((measurable_snd.comp measurable_fst).mul (measurable_fst.comp measurable_snd))
    have hdisp_m : Measurable fun q : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) =>
        norm2 ((F.phaseLift k ((toPeakEnd SL q.2).1.1 0) - F.phaseLift k ((toPeakEnd SL q.1).1.1 0),
          (F.sec k).energy ((toPeakEnd SL q.2).1.1 0) - (F.sec k).energy ((toPeakEnd SL q.1).1.1 0)) -
          (Real.exp (-(toPeakEnd SL q.1).2) * (τ₀ / det2 ((toPeakEnd SL q.1).1.2.1 0) (peakCoordAxis ((toPeakEnd SL q.1).1.2.1 0)))) •
            peakCoordAxis ((toPeakEnd SL q.1).1.2.1 0)) :=
      hnorm2_m.comp (((((F.measurable_phaseLift k).comp hz2).sub ((F.measurable_phaseLift k).comp hz1)).prodMk
        (((F.sec k).measurable_energy.comp hz2).sub ((F.sec k).measurable_energy.comp hz1))).sub
        (((Real.measurable_exp.comp (measurable_snd.comp hq1).neg).mul
          (measurable_const.div (hdet2_m.comp (he1.prodMk (hax_m.comp he1))))).smul (hax_m.comp he1)))
    have hm1 : MeasurableSet { q : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) | (toPeakEnd SL q.2).2 = (toPeakEnd SL q.1).2 } :=
      measurableSet_eq_fun (measurable_snd.comp hq2) (measurable_snd.comp hq1)
    have hm2 : MeasurableSet { q : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) |
        (F.sec k).sheet ((toPeakEnd SL q.2).1.1 0) = (F.sec k).sheet ((toPeakEnd SL q.1).1.1 0) } :=
      measurableSet_eq_fun ((F.sec k).measurable_sheet.comp hz2) ((F.sec k).measurable_sheet.comp hz1)
    have hm3 : MeasurableSet { q : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) |
        peakCoordAxis ((toPeakEnd SL q.2).1.2.1 0) = peakCoordAxis ((toPeakEnd SL q.1).1.2.1 0) } :=
      measurableSet_eq_fun (hax_m.comp he2) (hax_m.comp he1)
    have hm4 : MeasurableSet { q : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) |
        sheetTransCoord F k (unitSector ((toPeakEnd SL q.1).1.2.1 0)) ((toPeakEnd SL q.2).1.1 0) =
        sheetTransCoord F k (unitSector ((toPeakEnd SL q.1).1.2.1 0)) ((toPeakEnd SL q.1).1.1 0) } :=
      measurableSet_eq_fun htr2 htr1
    have hm5 : MeasurableSet { q : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) |
        norm2 ((toPeakEnd SL q.2).1.2.1 0 - (toPeakEnd SL q.1).1.2.1 0) ≤ ε₀ } :=
      measurableSet_le (hnorm2_m.comp (he2.sub he1)) measurable_const
    have hm6 : MeasurableSet { q : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) |
        norm2 ((F.phaseLift k ((toPeakEnd SL q.2).1.1 0) - F.phaseLift k ((toPeakEnd SL q.1).1.1 0),
          (F.sec k).energy ((toPeakEnd SL q.2).1.1 0) - (F.sec k).energy ((toPeakEnd SL q.1).1.1 0)) -
          (Real.exp (-(toPeakEnd SL q.1).2) * (τ₀ / det2 ((toPeakEnd SL q.1).1.2.1 0) (peakCoordAxis ((toPeakEnd SL q.1).1.2.1 0)))) •
            peakCoordAxis ((toPeakEnd SL q.1).1.2.1 0)) ≤ ε₀ * Real.exp (-(toPeakEnd SL q.1).2) } :=
      measurableSet_le hdisp_m (measurable_const.mul (Real.measurable_exp.comp (measurable_snd.comp hq1).neg))
    exact hm1.inter (hm2.inter (hm3.inter (hm4.inter (hm5.inter hm6))))
  have hEq : { p : (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ) |
      ∀ a : Fin N, PeakDispMatch SL (τ a) ε₀ ε₀ p.1 (p.2 a) } =
      ⋂ a : Fin N, (fun p : (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ) => (p.1, p.2 a)) ⁻¹'
        { q | PeakDispMatch SL (τ a) ε₀ ε₀ q.1 q.2 } := by ext p; simp
  rw [hEq]
  exact MeasurableSet.iInter fun a => (hq_m (τ a)).preimage (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd))

/-- `I1`-valued indicator of a proposition (`1` if true, `0` if false). -/
def indI1 (P : Prop) [Decidable P] : I1 :=
  if P then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩

lemma measurable_indI1 {α : Type*} [MeasurableSpace α] {S : Set α} (hS : MeasurableSet S) :
    Measurable (fun x : α => @indI1 (x ∈ S) (Classical.dec _)) := by
  classical
  have h1 : (fun x : α => @indI1 (x ∈ S) (Classical.dec _)) =
      fun x => if x ∈ S then (⟨1, by norm_num⟩ : I1) else ⟨0, by norm_num⟩ := rfl
  rw [h1]
  exact Measurable.ite hS measurable_const measurable_const

/-- Equality of two probability measures on a compact metric Borel space with identical continuous
integrals. -/
lemma measure_eq_of_integral_cont_eq {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ ν : Measure K}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ φ : K → ℝ, Continuous φ → (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν) :
    μ = ν :=
  le_antisymm
    (measure_le_of_integral_cont_le fun φ hφ _ => (h φ hφ).le)
    (measure_le_of_integral_cont_le fun φ hφ _ => (h φ hφ).ge)

/-- Choice of `SinglePeakGoodPair` regularity parameters and good sets `G_good k` at tolerance
`1 / (k + 2)` extracted from `SinglePeakArmHyp`. -/
structure SinglePeakGoodFamily {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    (H : SinglePeakArmHyp L sub' J_seq Sel) where
  C_B : ℕ → ℝ
  C_T : ℕ → ℝ
  W_const : ℕ → ℝ
  m_cut : ℕ → ℝ
  B_term : ℕ → ℝ
  M_end : ℕ → ℝ
  L_max : ℕ → ℕ
  G : ℕ → ℕ → Set (LiftState Torus × ℝ)
  hCB : ∀ k, 2 ≤ C_B k
  hCT : ∀ k, 2 ≤ C_T k
  hW1 : ∀ k, 1 ≤ W_const k
  hB2 : ∀ k, 2 ≤ B_term k
  hM_nn : ∀ k, 0 ≤ M_end k
  hL_ge : ∀ k, Nat.ceil ((C_B k * (armPropCutoff H.κ (C_B k) (C_T k) (1 / 2) (m_cut k) + C_B k)) ^ (5 / 4 : ℝ)) ≤ L_max k
  hM_ge : ∀ k, armPropCutoff H.κ (C_B k) (C_T k) (1 / 2) (m_cut k) ≤ M_end k
  hG_m : ∀ k n, MeasurableSet (G k n)
  hG_good : ∀ k n, ∀ p ∈ G k n,
    SinglePeakGoodPair (H.SD n) (L.SL (sub' n)) (H.B_torus n)
      (C_B k) (C_T k) H.κ (W_const k) (m_cut k) (L_max k) (B_term k) (M_end k) p
  hG_mass : ∀ k, ∀ᶠ n in atTop,
    normSelMeas (L.SL (sub' n)) (J_seq n) (Sel n) (G k n)ᶜ ≤ ENNReal.ofReal (1 / ((k + 2 : ℕ) : ℝ))

/-- Extract a countable `SinglePeakGoodFamily` from `SinglePeakArmHyp.tight_good`. -/
def SinglePeakArmHyp.toGoodFamily {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    (H : SinglePeakArmHyp L sub' J_seq Sel) : SinglePeakGoodFamily H := by
  have hhex : ∀ k : ℕ, ∃ (C_B C_T W_const m_cut B_term M_end : ℝ) (L_max : ℕ) (G : ℕ → Set (LiftState Torus × ℝ)),
      2 ≤ C_B ∧ 2 ≤ C_T ∧ 1 ≤ W_const ∧ 2 ≤ B_term ∧ 0 ≤ M_end ∧
      Nat.ceil ((C_B * (armPropCutoff H.κ C_B C_T (1 / 2) m_cut + C_B)) ^ (5 / 4 : ℝ)) ≤ L_max ∧
      armPropCutoff H.κ C_B C_T (1 / 2) m_cut ≤ M_end ∧
      (∀ n, MeasurableSet (G n)) ∧
      (∀ n, ∀ p ∈ G n, SinglePeakGoodPair (H.SD n) (L.SL (sub' n)) (H.B_torus n)
        C_B C_T H.κ W_const m_cut L_max B_term M_end p) ∧
      (∀ᶠ n in atTop, normSelMeas (L.SL (sub' n)) (J_seq n) (Sel n) (G n)ᶜ ≤ ENNReal.ofReal (1 / ((k + 2 : ℕ) : ℝ))) :=
    fun k => H.tight_good (1 / ((k + 2 : ℕ) : ℝ)) (by positivity)
  choose C_B C_T W_const m_cut B_term M_end L_max G hspec using hhex
  exact ⟨C_B, C_T, W_const, m_cut, B_term, M_end, L_max, G,
    fun k => (hspec k).1, fun k => (hspec k).2.1, fun k => (hspec k).2.2.1,
    fun k => (hspec k).2.2.2.1, fun k => (hspec k).2.2.2.2.1, fun k => (hspec k).2.2.2.2.2.1,
    fun k => (hspec k).2.2.2.2.2.2.1, fun k => (hspec k).2.2.2.2.2.2.2.1,
    fun k => (hspec k).2.2.2.2.2.2.2.2.1, fun k => (hspec k).2.2.2.2.2.2.2.2.2⟩

/-- Stage auxiliary record `(stageGerm, fun z => indI1 (p ∈ G z.toNat n))`. -/
def germIndAuxRec {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    {H : SinglePeakArmHyp L sub' J_seq Sel} (GF : SinglePeakGoodFamily H)
    (n : ℕ) (p : LiftState Torus × ℝ) : GermIndSpace :=
  (stageGerm (H.SD n) (L.SL (sub' n)) p,
    fun z : ℤ => if h : 0 ≤ z then @indI1 (p ∈ GF.G z.toNat n) (Classical.dec _) else ⟨0, by norm_num⟩)

lemma measurable_germIndAuxRec {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    {H : SinglePeakArmHyp L sub' J_seq Sel} (GF : SinglePeakGoodFamily H) (n : ℕ) :
    Measurable (germIndAuxRec GF n) := by
  have : BorelSpace GermCoeff := Pi.borelSpace
  have : BorelSpace (ℤ → GermCoeff) := Pi.borelSpace
  have : BorelSpace GermSpace := inferInstance
  have : BorelSpace (ℤ → I1) := Pi.borelSpace
  refine (measurable_stageGerm (H.SD n) (L.SL (sub' n))).prodMk (measurable_pi_iff.mpr fun z => ?_)
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceDIte]; exact measurable_indI1 (GF.hG_m z.toNat n)
  · simp only [hz, ↓reduceDIte]; exact measurable_const

/-- Full stage record map `LiftState Torus × ℝ → FullRecSpace` at stage `n`. -/
def stageFullRec {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    {H : SinglePeakArmHyp L sub' J_seq Sel} (GF : SinglePeakGoodFamily H)
    (n : ℕ) (p : LiftState Torus × ℝ) : FullRecSpace :=
  ((liftToKLim h_mult F (ks (L.sub (sub' n))) p.1, squashToI1 p.2),
   (liftToKLim h_mult F (ks (L.sub (sub' n))) (toRightEnd (L.SL (sub' n)) p).1,
     squashToI1 (toRightEnd (L.SL (sub' n)) p).2),
   germIndAuxRec GF n p)

/-- Endpoint-only stage record map `LiftState Torus × ℝ → EndRecSpace` at stage `n`. -/
def stageEndRec {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (sub' : ℕ → ℕ) (n : ℕ) (p : LiftState Torus × ℝ) : EndRecSpace :=
  ((liftToKLim h_mult F (ks (L.sub (sub' n))) p.1, squashToI1 p.2),
   (liftToKLim h_mult F (ks (L.sub (sub' n))) (toRightEnd (L.SL (sub' n)) p).1,
     squashToI1 (toRightEnd (L.SL (sub' n)) p).2))

lemma measurable_stageEndRec {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (sub' : ℕ → ℕ) (n : ℕ) : Measurable (stageEndRec L sub' n) :=
  (((measurable_liftToKLim h_mult F _).comp measurable_fst).prodMk
    (continuous_squashToI1.measurable.comp measurable_snd)).prodMk
  (((measurable_liftToKLim h_mult F _).comp (measurable_fst.comp (measurable_toRightEnd (L.SL (sub' n))))).prodMk
    (continuous_squashToI1.measurable.comp (measurable_snd.comp (measurable_toRightEnd (L.SL (sub' n))))))

lemma measurable_stageFullRec {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    {H : SinglePeakArmHyp L sub' J_seq Sel} (GF : SinglePeakGoodFamily H) (n : ℕ) :
    Measurable (stageFullRec GF n) := by
  have h1 := measurable_stageEndRec L sub' n
  exact h1.fst.prodMk (h1.snd.prodMk (measurable_germIndAuxRec GF n))

/-- Extract a `CoupledSelectionLimit` carrying `GermIndSpace`, together with the `Ω_good k`
indicator-`1` events covering `CS.Ω_s` a.s. -/
theorem exists_singlePeak_selectionLimit {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    (H : SinglePeakArmHyp L sub' J_seq Sel) (GF : SinglePeakGoodFamily H) :
    ∃ CS : CoupledSelectionLimit h_mult b C F ks D_plus D_minus ℓ hC L sub' J_seq Sel H.δ₀
        GermIndSpace (germIndAuxRec GF),
      let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
      (∀ k : ℕ, MeasurableSet { ω : CS.Ω_s | ((CS.z_aux ω).2 (k : ℤ) : ℝ) = 1 }) ∧
      (∀ k : ℕ, CS.ℙ_s { ω : CS.Ω_s | ((CS.z_aux ω).2 (k : ℤ) : ℝ) ≠ 1 } ≤
        ENNReal.ofReal (1 / ((k + 2 : ℕ) : ℝ))) ∧
      (∀ᵐ ω ∂CS.ℙ_s, ∃ k : ℕ, ((CS.z_aux ω).2 (k : ℤ) : ℝ) = 1) := by
  have : BorelSpace GermCoeff := Pi.borelSpace
  have : BorelSpace (ℤ → GermCoeff) := Pi.borelSpace
  have : BorelSpace GermSpace := inferInstance
  have : BorelSpace (ℤ → I1) := Pi.borelSpace
  have : BorelSpace GermIndSpace := inferInstance
  have : Nonempty GermIndSpace := ⟨((⟨0, by norm_num⟩, fun _ _ => ⟨0, by norm_num⟩), fun _ => ⟨0, by norm_num⟩)⟩
  obtain ⟨CS⟩ := exists_coupledSelectionLimit L H.strictMono_sub' H.hJ_pos H.hJ_top H.hwidth_L1 H.hδ₀ H.hSel_mass
    GermIndSpace (germIndAuxRec GF) (measurable_germIndAuxRec GF)
  let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
  have _ : IsProbabilityMeasure CS.ℙ_s := CS.isProb_s
  have hmeas_k : ∀ k : ℕ, Measurable (fun ω : CS.Ω_s => ((CS.z_aux ω).2 (k : ℤ) : ℝ)) := fun k =>
    measurable_subtypeVal.comp ((measurable_pi_apply (k : ℤ)).comp (measurable_snd.comp CS.measurable_z_aux))
  have hset_m : ∀ k : ℕ, MeasurableSet { ω : CS.Ω_s | ((CS.z_aux ω).2 (k : ℤ) : ℝ) = 1 } := fun k =>
    (hmeas_k k) (measurableSet_singleton 1)
  have hcompl_le : ∀ k : ℕ, CS.ℙ_s { ω : CS.Ω_s | ((CS.z_aux ω).2 (k : ℤ) : ℝ) ≠ 1 } ≤
      ENNReal.ofReal (1 / ((k + 2 : ℕ) : ℝ)) := fun k => by
    -- Continuous function `φ(t) = max 0 (1 - (t.2.2.2 k : ℝ))` equals `1_{p ∉ G k}` at finite stages
    let φ : FullRecSpace → ℝ := fun t => max 0 (1 - (t.2.2.2 (k : ℤ) : ℝ))
    have hφ_cont : Continuous φ :=
      continuous_const.max (continuous_const.sub
        (continuous_subtypeVal.comp ((continuous_apply (k : ℤ)).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
    have hweak := CS.weak_lim φ hφ_cont
    have hae_01 : ∀ᵐ ω ∂CS.ℙ_s, ((CS.z_aux ω).2 (k : ℤ) : ℝ) = 0 ∨ ((CS.z_aux ω).2 (k : ℤ) : ℝ) = 1 := by
      filter_upwards [CS.ae_tendsto] with ω hω
      have hlim : Tendsto (fun m => ((germIndAuxRec GF (CS.sub_s m) (CS.stg m ω)).2 (k : ℤ) : ℝ)) atTop
          (𝓝 (((CS.z_aux ω).2 (k : ℤ) : ℝ))) :=
        (continuous_subtypeVal.comp ((continuous_apply (k : ℤ) : Continuous fun s : ℤ → I1 => s (k : ℤ)).comp continuous_snd)).tendsto _ |>.comp hω.2.2.2.2.1
      have h01 : ∀ m, ((germIndAuxRec GF (CS.sub_s m) (CS.stg m ω)).2 (k : ℤ) : ℝ) ∈ ({(0 : ℝ), 1} : Set ℝ) := fun m => by
        dsimp only [germIndAuxRec]; simp only [Int.natCast_nonneg, ↓reduceDIte, Int.toNat_natCast, indI1]
        split_ifs <;> simp
      have hcl : IsClosed ({(0 : ℝ), 1} : Set ℝ) := (isClosed_singleton).union isClosed_singleton
      have hmem := hcl.mem_of_tendsto hlim (Eventually.of_forall h01)
      simpa using hmem
    have hlhs_eq : (∫ ω, φ ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)), CS.z_aux ω) ∂CS.ℙ_s) =
        (CS.ℙ_s { ω : CS.Ω_s | ((CS.z_aux ω).2 (k : ℤ) : ℝ) ≠ 1 }).toReal := by
      have hcongr : (fun ω => φ ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)), CS.z_aux ω)) =ᵐ[CS.ℙ_s]
          ({ ω : CS.Ω_s | ((CS.z_aux ω).2 (k : ℤ) : ℝ) ≠ 1 }).indicator (1 : CS.Ω_s → ℝ) := by
        filter_upwards [hae_01] with ω hω
        dsimp only [φ]
        rcases hω with h0 | h1
        · rw [h0, sub_zero, max_eq_right zero_le_one, Set.indicator_of_mem (by simp [h0]), Pi.one_apply]
        · rw [h1, sub_self, max_self, Set.indicator_of_notMem (by simp [h1])]
      rw [integral_congr_ae hcongr]
      change (∫ ω, { ω : CS.Ω_s | ((CS.z_aux ω).2 (k : ℤ) : ℝ) = 1 }ᶜ.indicator (1 : CS.Ω_s → ℝ) ω ∂CS.ℙ_s) = _
      rw [integral_indicator_one (hset_m k).compl]; rfl
    have hstage_eq : ∀ m,
        (∫ p, φ (stageFullRec GF (CS.sub_s m) p)
          ∂(normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m)))) =
        (normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m)) (GF.G k (CS.sub_s m))ᶜ).toReal := fun m => by
      have hpt : (fun p => φ (stageFullRec GF (CS.sub_s m) p)) =
          (GF.G k (CS.sub_s m))ᶜ.indicator (1 : LiftState Torus × ℝ → ℝ) := funext fun p => by
        dsimp only [φ, stageFullRec, germIndAuxRec]
        simp only [Int.natCast_nonneg, ↓reduceDIte, Int.toNat_natCast, indI1]
        by_cases hp : p ∈ GF.G k (CS.sub_s m)
        · simp only [hp, ↓reduceIte, sub_self, max_self, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp)]
        · simp only [hp, ↓reduceIte, sub_zero, max_eq_right zero_le_one, Set.indicator_of_mem (Set.mem_compl hp)]; rfl
      rw [hpt, integral_indicator_one (GF.hG_m k (CS.sub_s m)).compl]; rfl
    have hprob_sel : ∀ m, IsProbabilityMeasure (normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m))) := fun m =>
      ⟨by rw [← (CS.stg_mp m).map_eq, Measure.map_apply (CS.measurable_stg m) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hle_real : (CS.ℙ_s { ω : CS.Ω_s | ((CS.z_aux ω).2 (k : ℤ) : ℝ) ≠ 1 }).toReal ≤ 1 / ((k + 2 : ℕ) : ℝ) := by
      rw [← hlhs_eq]
      refine le_of_tendsto hweak ?_
      filter_upwards [CS.strictMono_sub_s.tendsto_atTop.eventually (GF.hG_mass k)] with m hm
      change (∫ p, φ (stageFullRec GF (CS.sub_s m) p)
        ∂(normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m)))) ≤ _
      rw [hstage_eq m]
      have hne_top : normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m)) (GF.G k (CS.sub_s m))ᶜ ≠ ⊤ :=
        measure_ne_top _ _
      exact (ENNReal.toReal_le_toReal hne_top ENNReal.ofReal_ne_top).mpr hm |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
    rw [← ENNReal.ofReal_toReal (measure_ne_top CS.ℙ_s _)]
    exact ENNReal.ofReal_le_ofReal hle_real
  have hae_ex : ∀ᵐ ω ∂CS.ℙ_s, ∃ k : ℕ, ((CS.z_aux ω).2 (k : ℤ) : ℝ) = 1 := by
    rw [ae_iff]
    have hsub : { ω : CS.Ω_s | ¬ ∃ k : ℕ, ((CS.z_aux ω).2 (k : ℤ) : ℝ) = 1 } =
        ⋂ k : ℕ, { ω : CS.Ω_s | ((CS.z_aux ω).2 (k : ℤ) : ℝ) ≠ 1 } := by ext ω; simp
    rw [hsub]
    refine le_antisymm ?_ zero_le
    have hle_all : ∀ k : ℕ, CS.ℙ_s (⋂ j : ℕ, { ω : CS.Ω_s | ((CS.z_aux ω).2 (j : ℤ) : ℝ) ≠ 1 }) ≤
        ENNReal.ofReal (1 / ((k + 2 : ℕ) : ℝ)) := fun k =>
      (measure_mono (iInter_subset _ k)).trans (hcompl_le k)
    have hlim0 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    exact ge_of_tendsto hlim0 (Eventually.of_forall hle_all)
  exact ⟨CS, hset_m, hcompl_le, hae_ex⟩

/-- Coupled multi-copy peak-displacement probability space matching `CS`'s full law on copy `0`
and endpoint law on all copies `a : Fin N`, with diagonalized displacement error `δ_seq m → 0`
and controlled `∃ᶠ m` good-set + `PeakDispMatch` probability for EVERY `k' : ℕ`. -/
theorem exists_coupled_multi_peak_limit {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    (H : SinglePeakArmHyp L sub' J_seq Sel) (GF : SinglePeakGoodFamily H)
    (CS : CoupledSelectionLimit h_mult b C F ks D_plus D_minus ℓ hC L sub' J_seq Sel H.δ₀
      GermIndSpace (germIndAuxRec GF))
    {N : ℕ} (τ : Fin N → ℝ) :
    let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
    ∃ (ψ : ℕ → ℕ) (δ_seq : ℕ → ℝ) (Ω_c : Type) (_ : MeasurableSpace Ω_c) (ℙ_c : Measure Ω_c)
      (stg_c : ℕ → Ω_c → (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ))
      (lim0 : Ω_c → FullRecSpace) (limN : Ω_c → Fin N → EndRecSpace),
      StrictMono ψ ∧
      (∀ m, 0 < δ_seq m ∧ δ_seq m ≤ 1 / 4) ∧
      Tendsto δ_seq atTop (𝓝 0) ∧
      IsProbabilityMeasure ℙ_c ∧
      (∀ m, Measurable (stg_c m)) ∧
      Measurable lim0 ∧ Measurable limN ∧
      Measure.map lim0 ℙ_c =
        Measure.map (fun ω => ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)), CS.z_aux ω)) CS.ℙ_s ∧
      (∀ a : Fin N, Measure.map (fun ω => limN ω a) ℙ_c =
        Measure.map (fun ω => ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)))) CS.ℙ_s) ∧
      (∀ᵐ ω ∂ℙ_c,
        Tendsto (fun m => stageFullRec GF (CS.sub_s (ψ m)) (stg_c m ω).1) atTop (𝓝 (lim0 ω)) ∧
        ∀ a : Fin N, Tendsto (fun m => stageEndRec L sub' (CS.sub_s (ψ m)) ((stg_c m ω).2 a)) atTop (𝓝 (limN ω a))) ∧
      (∀ k' : ℕ,
        ℙ_c { ω : Ω_c | ¬ (∃ᶠ m in atTop, ∀ a : Fin N,
          (stg_c m ω).2 a ∈ GF.G k' (CS.sub_s (ψ m)) ∧
          PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) (stg_c m ω).1 ((stg_c m ω).2 a)) } ≤
          ENNReal.ofReal ((N : ℝ) / ((k' + 2 : ℕ) : ℝ))) ∧
      (∀ k' : ℕ,
        ℙ_c { ω : Ω_c | ¬ (∃ᶠ m in atTop,
          (stg_c m ω).1 ∈ GF.G k' (CS.sub_s (ψ m)) ∧
          ∀ a : Fin N,
            (stg_c m ω).2 a ∈ GF.G k' (CS.sub_s (ψ m)) ∧
            PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) (stg_c m ω).1 ((stg_c m ω).2 a)) } ≤
          ENNReal.ofReal (((N + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ))) := by
  let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
  have _ : IsProbabilityMeasure CS.ℙ_s := CS.isProb_s
  have : BorelSpace KLimStep := inferInstance
  have : BorelSpace KLimPath := Pi.borelSpace
  have : BorelSpace GermCoeff := Pi.borelSpace
  have : BorelSpace (ℤ → GermCoeff) := Pi.borelSpace
  have : BorelSpace GermSpace := inferInstance
  have : BorelSpace (ℤ → I1) := Pi.borelSpace
  have : BorelSpace GermIndSpace := inferInstance
  have : BorelSpace EndRecSpace := inferInstance
  have : BorelSpace FullRecSpace := inferInstance
  have : BorelSpace (FullRecSpace × (Fin N → EndRecSpace)) := inferInstance
  -- Step 1: Diagonalize `exists_asymp_peak_displacement_coupling` along `CS.sub_s` with `ε_r = 1 / (r + 4)`
  have hSel_toReal : ∀ᶠ m in atTop, H.δ₀ ≤ (highPairMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m))).toReal :=
    Eventually.of_forall fun m => by
      have hne_top : highPairMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m)) ≠ ⊤ :=
        ne_top_of_le_ne_top (pairMeas_univ_lt_top (L.SL (sub' (CS.sub_s m)))).ne
          ((measure_mono (subset_univ _)).trans (highPairMeas_le_pairMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) univ))
      simpa only [ENNReal.toReal_ofReal H.hδ₀.le] using
        (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hne_top).mpr (H.hSel_mass (CS.sub_s m))
  have hasymp : ∀ r : ℕ, ∃ M_r : ℕ, ∀ m : ℕ, M_r ≤ m →
      ∃ μ_c : Measure ((LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ)),
        IsProbabilityMeasure μ_c ∧
        Measure.map Prod.fst μ_c = normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m)) ∧
        (∀ a : Fin N, Measure.map (fun p => p.2 a) μ_c = normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m))) ∧
        μ_c { p | ¬ ∀ a : Fin N, PeakDispMatch (L.SL (sub' (CS.sub_s m))) (τ a) (1 / ((r + 4 : ℕ) : ℝ))
          (1 / ((r + 4 : ℕ) : ℝ)) p.1 (p.2 a) } ≤ ENNReal.ofReal (1 / ((r + 4 : ℕ) : ℝ)) := fun r =>
    eventually_atTop.mp <| exists_asymp_peak_displacement_coupling
      (fun m => H.SD (CS.sub_s m)) (fun m => L.SL (sub' (CS.sub_s m)))
      (H.hJ_top.comp CS.strictMono_sub_s.tendsto_atTop) (fun m => H.hSel_m (CS.sub_s m))
      H.hδ₀ hSel_toReal (fun s => (H.hSel_peakVar s).comp CS.strictMono_sub_s.tendsto_atTop)
      τ (by positivity : (0 : ℝ) < 1 / ((r + 4 : ℕ) : ℝ))
  choose M_thr hM_thr using hasymp
  let φ : ℕ → ℕ := fun r => Nat.recOn r (M_thr 0) (fun k prev => max (prev + 1) (M_thr (k + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hφ_ge : ∀ r : ℕ, M_thr r ≤ φ r := fun r => by
    cases r with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hμ_ex : ∀ r : ℕ, ∃ μ_c : Measure ((LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ)),
      IsProbabilityMeasure μ_c ∧
      Measure.map Prod.fst μ_c = normSelMeas (L.SL (sub' (CS.sub_s (φ r)))) (J_seq (CS.sub_s (φ r))) (Sel (CS.sub_s (φ r))) ∧
      (∀ a : Fin N, Measure.map (fun p => p.2 a) μ_c = normSelMeas (L.SL (sub' (CS.sub_s (φ r)))) (J_seq (CS.sub_s (φ r))) (Sel (CS.sub_s (φ r)))) ∧
      μ_c { p | ¬ ∀ a : Fin N, PeakDispMatch (L.SL (sub' (CS.sub_s (φ r)))) (τ a) (1 / ((r + 4 : ℕ) : ℝ))
        (1 / ((r + 4 : ℕ) : ℝ)) p.1 (p.2 a) } ≤ ENNReal.ofReal (1 / ((r + 4 : ℕ) : ℝ)) :=
    fun r => hM_thr r (φ r) (hφ_ge r)
  choose μ_c hμ_prob hμ_fst hμ_snd hμ_mis using hμ_ex
  -- Step 2: Apply `NestedCoupling.exists_subseq_ae_coupled_restoration` on `FullRecSpace × (Fin N → EndRecSpace)`
  have hK_ne : Nonempty (FullRecSpace × (Fin N → EndRecSpace)) := by
    have hK0 : Nonempty KLimPath := ⟨fun _ => (((⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ((0 : ℝ) : RadianCircle), ((0 : ℝ) : RadianCircle)), (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)), ⟨0, by norm_num⟩)⟩
    have hI0 : Nonempty I1 := ⟨⟨0, by norm_num⟩⟩
    have hG0 : Nonempty GermIndSpace := ⟨((⟨0, by norm_num⟩, fun _ _ => ⟨0, by norm_num⟩), fun _ => ⟨0, by norm_num⟩)⟩
    exact ⟨(((Classical.choice hK0, Classical.choice hI0), (Classical.choice hK0, Classical.choice hI0), Classical.choice hG0),
      fun _ => ((Classical.choice hK0, Classical.choice hI0), (Classical.choice hK0, Classical.choice hI0)))⟩
  let recBig (r : ℕ) (p : (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ)) : FullRecSpace × (Fin N → EndRecSpace) :=
    (stageFullRec GF (CS.sub_s (φ r)) p.1, fun a => stageEndRec L sub' (CS.sub_s (φ r)) (p.2 a))
  have hrecBig_m : ∀ r, Measurable (recBig r) := fun r =>
    ((measurable_stageFullRec GF (CS.sub_s (φ r))).comp measurable_fst).prodMk
      ((@measurable_pi_iff _ (Fin N) (fun _ => EndRecSpace) _ (fun _ => inferInstance) _).mpr fun a =>
        (measurable_stageEndRec L sub' (CS.sub_s (φ r))).comp ((measurable_pi_apply a).comp measurable_snd))
  obtain ⟨α, Ω_c, mΩ_c, ℙ_c, hα_mono, hℙ_c_prob, stg_c, limBig, hstg_m, hlimBig_m, hstg_mp, hae_big, hweak_big⟩ :=
    exists_subseq_ae_coupled_restoration (FullRecSpace × (Fin N → EndRecSpace))
      (fun _ => (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ)) μ_c recBig hrecBig_m
  let ψ (m : ℕ) : ℕ := φ (α m)
  have hψ_mono : StrictMono ψ := hφ_mono.comp hα_mono
  let δ_seq (m : ℕ) : ℝ := 1 / ((α m + 4 : ℕ) : ℝ)
  have hδ_bds : ∀ m, 0 < δ_seq m ∧ δ_seq m ≤ 1 / 4 := fun m => by
    refine ⟨by positivity, ?_⟩
    dsimp only [δ_seq]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ ((α m + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 4 (α m)
    linarith
  have hδ_lim : Tendsto δ_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)).comp hα_mono.tendsto_atTop)
  let lim0 (ω : Ω_c) : FullRecSpace := (limBig ω).1
  let limN (ω : Ω_c) : Fin N → EndRecSpace := (limBig ω).2
  have hlim0_m : Measurable lim0 := measurable_fst.comp hlimBig_m
  have hlimN_m : Measurable limN := measurable_snd.comp hlimBig_m
  have hCS_full_m : Measurable (fun ω : CS.Ω_s => ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)), CS.z_aux ω)) :=
    (CS.measurable_w_L.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_L)).prodMk
      ((CS.measurable_w_R.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_R)).prodMk CS.measurable_z_aux)
  have hCS_end_m : Measurable (fun ω : CS.Ω_s => ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)))) :=
    (CS.measurable_w_L.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_L)).prodMk
      (CS.measurable_w_R.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_R))
  -- Step 3: Law identification on copy `0` and copies `a : Fin N` via `measure_eq_of_integral_cont_eq`
  have _ : IsProbabilityMeasure (Measure.map lim0 ℙ_c) :=
    ⟨by rw [Measure.map_apply hlim0_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (Measure.map (fun ω : CS.Ω_s => ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)), CS.z_aux ω)) CS.ℙ_s) :=
    ⟨by rw [Measure.map_apply hCS_full_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hlaw0 : Measure.map lim0 ℙ_c =
      Measure.map (fun ω => ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)), CS.z_aux ω)) CS.ℙ_s := by
    refine measure_eq_of_integral_cont_eq fun φ_f hφ_f => ?_
    rw [integral_map hlim0_m.aemeasurable hφ_f.aestronglyMeasurable,
      integral_map hCS_full_m.aemeasurable hφ_f.aestronglyMeasurable]
    have h1 := hweak_big (fun z => φ_f z.1) (hφ_f.comp continuous_fst)
    have h2 := (CS.weak_lim φ_f hφ_f).comp hψ_mono.tendsto_atTop
    have heq : (fun m => ∫ p, φ_f (recBig (α m) p).1 ∂(μ_c (α m))) =
        fun m => ∫ p, φ_f (stageFullRec GF (CS.sub_s (ψ m)) p)
          ∂(normSelMeas (L.SL (sub' (CS.sub_s (ψ m)))) (J_seq (CS.sub_s (ψ m))) (Sel (CS.sub_s (ψ m)))) := funext fun m => by
      dsimp only [ψ, recBig]
      rw [← hμ_fst (α m), integral_map (f := fun p : LiftState Torus × ℝ => φ_f (stageFullRec GF (CS.sub_s (φ (α m))) p))
        measurable_fst.aemeasurable (hφ_f.measurable.comp (measurable_stageFullRec GF _)).aestronglyMeasurable]
    exact tendsto_nhds_unique (h1.congr fun m => congrFun heq m) (h2.congr fun _ => rfl)
  have hlawN : ∀ a : Fin N, Measure.map (fun ω => limN ω a) ℙ_c =
      Measure.map (fun ω => ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)))) CS.ℙ_s := fun a => by
    have hlimNa_m : Measurable (fun ω => limN ω a) :=
      (@measurable_pi_apply (Fin N) (fun _ => EndRecSpace) (fun _ => inferInstance) a).comp hlimN_m
    have _ : IsProbabilityMeasure (Measure.map (fun ω => limN ω a) ℙ_c) :=
      ⟨by rw [Measure.map_apply hlimNa_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have _ : IsProbabilityMeasure (Measure.map (fun ω : CS.Ω_s => ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)))) CS.ℙ_s) :=
      ⟨by rw [Measure.map_apply hCS_end_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
    refine measure_eq_of_integral_cont_eq fun φ_e hφ_e => ?_
    rw [integral_map hlimNa_m.aemeasurable hφ_e.aestronglyMeasurable,
      integral_map hCS_end_m.aemeasurable hφ_e.aestronglyMeasurable]
    have h1 := hweak_big (fun z => φ_e (z.2 a))
      (hφ_e.comp ((@continuous_apply (Fin N) (fun _ => EndRecSpace) (fun _ => inferInstance) a).comp continuous_snd))
    have h2 := (CS.weak_lim (fun z : FullRecSpace => φ_e (z.1, z.2.1))
      (hφ_e.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).comp hψ_mono.tendsto_atTop
    have heq : (fun m => ∫ p, φ_e ((recBig (α m) p).2 a) ∂(μ_c (α m))) =
        fun m => ∫ p, φ_e (stageEndRec L sub' (CS.sub_s (ψ m)) p)
          ∂(normSelMeas (L.SL (sub' (CS.sub_s (ψ m)))) (J_seq (CS.sub_s (ψ m))) (Sel (CS.sub_s (ψ m)))) := funext fun m => by
      dsimp only [ψ, recBig]
      have hpa : Measurable (fun p : (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ) => p.2 a) :=
        (measurable_pi_apply a).comp measurable_snd
      rw [← hμ_snd (α m) a, integral_map (f := fun p : LiftState Torus × ℝ => φ_e (stageEndRec L sub' (CS.sub_s (φ (α m))) p))
        hpa.aemeasurable (hφ_e.measurable.comp (measurable_stageEndRec L sub' _)).aestronglyMeasurable]
    exact tendsto_nhds_unique (h1.congr fun m => congrFun heq m) (h2.congr fun _ => rfl)
  -- Step 4: Reverse-Fatou (`measure_iInter_eq_iInf`) bound on `¬ ∃ᶠ m, ...` for both copy-only and full good events
  have hliminf_bound : ∀ (E : ℕ → Set Ω_c) (b_lim : ℝ), 0 ≤ b_lim →
      (∀ m, MeasurableSet (E m)) →
      (∀ ε > 0, ∀ᶠ m in atTop, ℙ_c (E m)ᶜ ≤ ENNReal.ofReal (b_lim + ε)) →
      ℙ_c { ω : Ω_c | ¬ (∃ᶠ m in atTop, ω ∈ E m) } ≤ ENNReal.ofReal b_lim := fun E b_lim hb_nn hEm hbd => by
    have hset : { ω : Ω_c | ¬ (∃ᶠ m in atTop, ω ∈ E m) } = ⋃ k : ℕ, ⋂ m ≥ k, (E m)ᶜ := by
      ext ω; simp [Filter.frequently_atTop]
    rw [hset]
    have hmono : Monotone (fun k : ℕ => ⋂ m ≥ k, (E m)ᶜ) := fun k₁ k₂ hle ω hω => by
      simp only [mem_iInter] at hω ⊢; exact fun m hm => hω m (hle.trans hm)
    rw [hmono.measure_iUnion]
    refine iSup_le fun k => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : ∀ ε' : ℝ, 0 < ε' → ℙ_c (⋂ m ≥ k, (E m)ᶜ) ≤ ENNReal.ofReal (b_lim + ε') := fun ε' hε' => by
      obtain ⟨m, hm_ge, hm_bd⟩ := ((eventually_ge_atTop k).and (hbd ε' hε')).exists
      exact (measure_mono (iInter₂_subset m hm_ge)).trans hm_bd
    by_cases hε_top : ε = ⊤
    · rw [hε_top, add_top]; exact le_top
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      calc ℙ_c (⋂ m ≥ k, (E m)ᶜ) ≤ ENNReal.ofReal (b_lim + ε.toReal) := h1 ε.toReal hε_pos
        _ = ENNReal.ofReal b_lim + ENNReal.ofReal ε.toReal := ENNReal.ofReal_add hb_nn hε_pos.le
        _ = ENNReal.ofReal b_lim + ε := by rw [ENNReal.ofReal_toReal hε_top]
  have hmatch_set_m : ∀ (m : ℕ), MeasurableSet { p : (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ) |
      ∀ a : Fin N, PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) p.1 (p.2 a) } := fun m =>
    measurableSet_peakDispMatch_all (L.SL (sub' (CS.sub_s (ψ m)))) τ (δ_seq m)
  have hio_copies : ∀ k' : ℕ,
      ℙ_c { ω : Ω_c | ¬ (∃ᶠ m in atTop, ∀ a : Fin N,
        (stg_c m ω).2 a ∈ GF.G k' (CS.sub_s (ψ m)) ∧
        PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) (stg_c m ω).1 ((stg_c m ω).2 a)) } ≤
        ENNReal.ofReal ((N : ℝ) / ((k' + 2 : ℕ) : ℝ)) := fun k' => by
    let E (m : ℕ) : Set Ω_c := { ω | ∀ a : Fin N,
      (stg_c m ω).2 a ∈ GF.G k' (CS.sub_s (ψ m)) ∧
      PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) (stg_c m ω).1 ((stg_c m ω).2 a) }
    refine hliminf_bound E ((N : ℝ) / ((k' + 2 : ℕ) : ℝ)) (by positivity) (fun m => ?_) (fun ε hε => ?_)
    · have hEq : E m = (⋂ a : Fin N, (fun ω => (stg_c m ω).2 a) ⁻¹' GF.G k' (CS.sub_s (ψ m))) ∩
          stg_c m ⁻¹' { p | ∀ a : Fin N, PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) p.1 (p.2 a) } := by
        ext ω; simp [E, forall_and]
      rw [hEq]
      exact (MeasurableSet.iInter fun a => (GF.hG_m k' _).preimage ((measurable_pi_apply a).comp (measurable_snd.comp (hstg_m m)))).inter
        ((hmatch_set_m m).preimage (hstg_m m))
    · have hG_ev := (CS.strictMono_sub_s.comp hψ_mono).tendsto_atTop.eventually (GF.hG_mass k')
      have hδ_ev := hδ_lim.eventually (Iio_mem_nhds hε)
      filter_upwards [hG_ev, hδ_ev] with m hGm hδm
      have hsub : (E m)ᶜ ⊆ (⋃ a : Fin N, (fun ω => (stg_c m ω).2 a) ⁻¹' (GF.G k' (CS.sub_s (ψ m)))ᶜ) ∪
          stg_c m ⁻¹' { p | ¬ ∀ a : Fin N, PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) p.1 (p.2 a) } := by
        intro ω hω; by_contra hnot
        simp only [mem_union, mem_iUnion, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_or, not_exists, not_not] at hnot
        exact hω fun a => ⟨hnot.1 a, hnot.2 a⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      have h1 : ℙ_c (⋃ a : Fin N, (fun ω => (stg_c m ω).2 a) ⁻¹' (GF.G k' (CS.sub_s (ψ m)))ᶜ) ≤
          ENNReal.ofReal ((N : ℝ) / ((k' + 2 : ℕ) : ℝ)) := by
        refine (measure_iUnion_fintype_le _ _).trans ?_
        calc ∑ a : Fin N, ℙ_c ((fun ω => (stg_c m ω).2 a) ⁻¹' (GF.G k' (CS.sub_s (ψ m)))ᶜ)
            = ∑ a : Fin N, normSelMeas (L.SL (sub' (CS.sub_s (ψ m)))) (J_seq (CS.sub_s (ψ m))) (Sel (CS.sub_s (ψ m)))
                (GF.G k' (CS.sub_s (ψ m)))ᶜ := Finset.sum_congr rfl fun a _ => by
                dsimp only [ψ]
                have hpa : Measurable (fun p : (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ) => p.2 a) :=
                  (measurable_pi_apply a).comp measurable_snd
                rw [← hμ_snd (α m) a, Measure.map_apply hpa (GF.hG_m k' _).compl,
                  ← (hstg_mp m).measure_preimage (((GF.hG_m k' _).compl.preimage hpa).nullMeasurableSet)]; rfl
          _ ≤ ∑ _ : Fin N, ENNReal.ofReal (1 / ((k' + 2 : ℕ) : ℝ)) := Finset.sum_le_sum fun _ _ => hGm
          _ = ENNReal.ofReal ((N : ℝ) / ((k' + 2 : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_one_div]
      have h2 : ℙ_c (stg_c m ⁻¹' { p | ¬ ∀ a : Fin N, PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) p.1 (p.2 a) }) ≤
          ENNReal.ofReal ε := by
        change ℙ_c (stg_c m ⁻¹' { p | ∀ a : Fin N, PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) p.1 (p.2 a) }ᶜ) ≤ _
        rw [(hstg_mp m).measure_preimage (hmatch_set_m m).compl.nullMeasurableSet]
        exact (hμ_mis (α m)).trans (ENNReal.ofReal_le_ofReal hδm.le)
      exact (add_le_add h1 h2).trans_eq (ENNReal.ofReal_add (by positivity) hε.le).symm
  have hio_full : ∀ k' : ℕ,
      ℙ_c { ω : Ω_c | ¬ (∃ᶠ m in atTop,
        (stg_c m ω).1 ∈ GF.G k' (CS.sub_s (ψ m)) ∧
        ∀ a : Fin N,
          (stg_c m ω).2 a ∈ GF.G k' (CS.sub_s (ψ m)) ∧
          PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) (stg_c m ω).1 ((stg_c m ω).2 a)) } ≤
        ENNReal.ofReal (((N + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) := fun k' => by
    let E (m : ℕ) : Set Ω_c := { ω | (stg_c m ω).1 ∈ GF.G k' (CS.sub_s (ψ m)) ∧
      ∀ a : Fin N, (stg_c m ω).2 a ∈ GF.G k' (CS.sub_s (ψ m)) ∧
        PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) (stg_c m ω).1 ((stg_c m ω).2 a) }
    refine hliminf_bound E (((N + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) (by positivity) (fun m => ?_) (fun ε hε => ?_)
    · have hEq : E m = ((fun ω => (stg_c m ω).1) ⁻¹' GF.G k' (CS.sub_s (ψ m))) ∩
          ((⋂ a : Fin N, (fun ω => (stg_c m ω).2 a) ⁻¹' GF.G k' (CS.sub_s (ψ m))) ∩
            stg_c m ⁻¹' { p | ∀ a : Fin N, PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) p.1 (p.2 a) }) := by
        ext ω; simp [E, forall_and]
      rw [hEq]
      exact ((GF.hG_m k' _).preimage (measurable_fst.comp (hstg_m m))).inter <|
        (MeasurableSet.iInter fun a => (GF.hG_m k' _).preimage ((measurable_pi_apply a).comp (measurable_snd.comp (hstg_m m)))).inter
          ((hmatch_set_m m).preimage (hstg_m m))
    · have hG_ev := (CS.strictMono_sub_s.comp hψ_mono).tendsto_atTop.eventually (GF.hG_mass k')
      have hδ_ev := hδ_lim.eventually (Iio_mem_nhds hε)
      filter_upwards [hG_ev, hδ_ev] with m hGm hδm
      have hsub : (E m)ᶜ ⊆ ((fun ω => (stg_c m ω).1) ⁻¹' (GF.G k' (CS.sub_s (ψ m)))ᶜ) ∪
          ((⋃ a : Fin N, (fun ω => (stg_c m ω).2 a) ⁻¹' (GF.G k' (CS.sub_s (ψ m)))ᶜ) ∪
          stg_c m ⁻¹' { p | ¬ ∀ a : Fin N, PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) p.1 (p.2 a) }) := by
        intro ω hω; by_contra hnot
        simp only [mem_union, mem_iUnion, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_or, not_exists, not_not] at hnot
        exact hω ⟨hnot.1, fun a => ⟨hnot.2.1 a, hnot.2.2 a⟩⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      have h0 : ℙ_c ((fun ω => (stg_c m ω).1) ⁻¹' (GF.G k' (CS.sub_s (ψ m)))ᶜ) ≤ ENNReal.ofReal (1 / ((k' + 2 : ℕ) : ℝ)) := by
        have heq0 : ℙ_c ((fun ω => (stg_c m ω).1) ⁻¹' (GF.G k' (CS.sub_s (ψ m)))ᶜ) =
            normSelMeas (L.SL (sub' (CS.sub_s (ψ m)))) (J_seq (CS.sub_s (ψ m))) (Sel (CS.sub_s (ψ m))) (GF.G k' (CS.sub_s (ψ m)))ᶜ := by
          dsimp only [ψ]
          rw [← hμ_fst (α m), Measure.map_apply measurable_fst (GF.hG_m k' _).compl,
            ← (hstg_mp m).measure_preimage (((GF.hG_m k' _).compl.preimage measurable_fst).nullMeasurableSet)]; rfl
        rw [heq0]; exact hGm
      have h1 : ℙ_c (⋃ a : Fin N, (fun ω => (stg_c m ω).2 a) ⁻¹' (GF.G k' (CS.sub_s (ψ m)))ᶜ) ≤
          ENNReal.ofReal ((N : ℝ) / ((k' + 2 : ℕ) : ℝ)) := by
        refine (measure_iUnion_fintype_le _ _).trans ?_
        calc ∑ a : Fin N, ℙ_c ((fun ω => (stg_c m ω).2 a) ⁻¹' (GF.G k' (CS.sub_s (ψ m)))ᶜ)
            = ∑ a : Fin N, normSelMeas (L.SL (sub' (CS.sub_s (ψ m)))) (J_seq (CS.sub_s (ψ m))) (Sel (CS.sub_s (ψ m)))
                (GF.G k' (CS.sub_s (ψ m)))ᶜ := Finset.sum_congr rfl fun a _ => by
                dsimp only [ψ]
                have hpa : Measurable (fun p : (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ) => p.2 a) :=
                  (measurable_pi_apply a).comp measurable_snd
                rw [← hμ_snd (α m) a, Measure.map_apply hpa (GF.hG_m k' _).compl,
                  ← (hstg_mp m).measure_preimage (((GF.hG_m k' _).compl.preimage hpa).nullMeasurableSet)]; rfl
          _ ≤ ∑ _ : Fin N, ENNReal.ofReal (1 / ((k' + 2 : ℕ) : ℝ)) := Finset.sum_le_sum fun _ _ => hGm
          _ = ENNReal.ofReal ((N : ℝ) / ((k' + 2 : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_one_div]
      have h2 : ℙ_c (stg_c m ⁻¹' { p | ¬ ∀ a : Fin N, PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) p.1 (p.2 a) }) ≤
          ENNReal.ofReal ε := by
        change ℙ_c (stg_c m ⁻¹' { p | ∀ a : Fin N, PeakDispMatch (L.SL (sub' (CS.sub_s (ψ m)))) (τ a) (δ_seq m) (δ_seq m) p.1 (p.2 a) }ᶜ) ≤ _
        rw [(hstg_mp m).measure_preimage (hmatch_set_m m).compl.nullMeasurableSet]
        exact (hμ_mis (α m)).trans (ENNReal.ofReal_le_ofReal hδm.le)
      refine (add_le_add h0 ((measure_union_le _ _).trans (add_le_add h1 h2))).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) hε.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; push_cast; ring
  refine ⟨ψ, δ_seq, Ω_c, mΩ_c, ℙ_c, stg_c, lim0, limN, hψ_mono, hδ_bds, hδ_lim, hℙ_c_prob,
    hstg_m, hlim0_m, hlimN_m, hlaw0, hlawN, ?_, hio_copies, hio_full⟩
  filter_upwards [hae_big] with ω hω
  exact ⟨(continuous_fst.tendsto _).comp hω,
    fun a => ((@continuous_apply (Fin N) (fun _ => EndRecSpace) (fun _ => inferInstance) a).comp continuous_snd).tendsto _ |>.comp hω⟩

end

end SmallParameterStandardMap.TwoPeak.R18
