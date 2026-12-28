module

public import SmallParameterStandardMap.TwoPeak.R18.Step7a2b1b_SheetCoords
public import SmallParameterStandardMap.TwoPeak.R18.Step6e2b2b_SlowCutoffs
public import SmallParameterStandardMap.TwoPeak.R18.Step7a1c_DyadicTelescoping

@[expose] public section

/-!
# `R18` Step 7a2b1c: Peak-Rooted Selection Densities & Shift-Variation Contraction (`R05` L65–75)

Given a section stage `SD`, stationary lift `SL`, cutoff `J ≥ 1`, and measurable selection `Sel`:
1. `map_toPeakEnd_highPairMeas_restrict`: pushes `(highPairMeas SL J).restrict Sel` forward to
   `(SL.ν.prod volume).restrict (selPeakSet SL J Sel)`.
2. `exists_monotone_peak_densities`: builds everywhere-monotone densities `0 ≤ g_d j l ≤ f_d l ≤ 1`
   on `(Bool × ℝ × ℝ) × ℝ` with respect to `(sheetFibMeas SD s).prod volume` satisfying all
   hypotheses of `dyadic_refinement_finset_bounds`, exact `withDensity` representation of the
   sector-and-tag peak measures, and the exact `L¹` shift-variation contraction against
   `peakShiftVar SL J Sel r`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

/-- Peak-rooted image set of a selection `Sel ⊆ LiftState Torus × ℝ` at cutoff `J`. -/
def selPeakSet {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (J : ℝ)
    (Sel : Set (LiftState Torus × ℝ)) : Set (LiftState Torus × ℝ) :=
  { q | J ≤ q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 ∧ fromPeakEnd SL q ∈ Sel }

lemma measurableSet_selPeakSet {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (J : ℝ)
    {Sel : Set (LiftState Torus × ℝ)} (hSel : MeasurableSet Sel) :
    MeasurableSet (selPeakSet SL J Sel) :=
  (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      ((measurable_peakPersist SL).comp measurable_fst)).inter (hSel.preimage (measurable_fromPeakEnd SL)))

/-- Pushforward of `(highPairMeas SL J).restrict Sel` under `toPeakEnd SL` equals
`(SL.ν.prod volume).restrict (selPeakSet SL J Sel)`. -/
lemma map_toPeakEnd_highPairMeas_restrict {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {J : ℝ} (hJ : 0 < J)
    {Sel : Set (LiftState Torus × ℝ)} (hSel : MeasurableSet Sel) :
    Measure.map (toPeakEnd SL) ((highPairMeas SL J).restrict Sel) =
      (SL.ν.prod (volume : Measure ℝ)).restrict (selPeakSet SL J Sel) := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  obtain ⟨_, hmap_high, _⟩ := map_toPeakEnd_pairMeas_and_highPairMeas SL
  obtain ⟨_, hnull_inj, _, _⟩ := prod_null_tie_and_inj SL
  have hmapJ := hmap_high J hJ
  ext A hA
  rw [Measure.map_apply (measurable_toPeakEnd SL) hA,
    Measure.restrict_apply (hA.preimage (measurable_toPeakEnd SL)),
    Measure.restrict_apply hA]
  have h1 : highPairMeas SL J (toPeakEnd SL ⁻¹' A ∩ Sel) =
      highPairMeas SL J (toPeakEnd SL ⁻¹' (A ∩ fromPeakEnd SL ⁻¹' Sel)) := by
    have hae : ∀ᵐ p ∂highPairMeas SL J, fromPeakEnd SL (toPeakEnd SL p) = p := by
      have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } :=
        (measurableSet_le measurable_const (measurable_pairLag SL)).inter
          (measurableSet_le measurable_const (measurable_pairHeight SL))
      have hgood : ∀ᵐ p ∂highPairMeas SL J, Function.Injective p.1.2.2 ∧ 2 ≤ pairLag (SL.H p.1) p.2 := by
        rw [highPairMeas, ae_restrict_iff' hdom_m]
        exact (ae_iff.mpr hnull_inj).mono fun p hr hp => ⟨hr, hp.1⟩
      exact hgood.mono fun p ⟨hr, hlag⟩ => (toPeakEnd_spec SL hr hlag).2.2.2.2.2
    refine measure_congr (hae.mono fun p hp => ?_)
    simp only [mem_inter_iff, mem_preimage, hp]
  rw [h1, ← Measure.map_apply (measurable_toPeakEnd SL) (hA.inter (hSel.preimage (measurable_fromPeakEnd SL))),
    hmapJ, Measure.restrict_apply (hA.inter (hSel.preimage (measurable_fromPeakEnd SL)))]
  congr 1; ext q; dsimp only [selPeakSet]; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto

/-- `L¹` peak-height-shift variation of `Sel` at integer shift `r : ℕ`. -/
noncomputable def peakShiftVar {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (J : ℝ)
    (Sel : Set (LiftState Torus × ℝ)) (r : ℕ) : ℝ :=
  ((SL.ν.prod (volume : Measure ℝ))
    (symmDiff ((fun q : LiftState Torus × ℝ => (q.1, q.2 + (r : ℝ))) ⁻¹' selPeakSet SL J Sel)
      (selPeakSet SL J Sel))).toReal

private lemma rnDeriv_le_ae_of_le {α : Type*} [MeasurableSpace α] {μ₁ μ₂ ν : Measure α}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [SigmaFinite ν]
    (h12 : μ₁ ≤ μ₂) (h2ν : μ₂ ≤ ν) :
    ∀ᵐ p ∂ν, μ₁.rnDeriv ν p ≤ μ₂.rnDeriv ν p := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ₁.measurable_rnDeriv ν) fun A hA _ => ?_
  rw [← withDensity_apply _ hA, ← withDensity_apply _ hA,
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (h12.trans h2ν)),
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le h2ν)]
  exact h12 A

/-- Existence of monotone densities `0 ≤ g_d l ≤ f_d l ≤ 1` for each direction tag `(s, j)`
satisfying all hypotheses of `dyadic_refinement_finset_bounds`, plus exact `L¹` shift-variation
summation bound. -/
theorem exists_monotone_peak_densities {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {J : ℝ} (hJ : 1 ≤ J) {Sel : Set (LiftState Torus × ℝ)} (hSel : MeasurableSet Sel)
    (K : ℕ) (s : Fin 4) :
    let ν_s := (sheetFibMeas SD s).prod (volume : Measure ℝ)
    let π_l (l : ℕ) (q : LiftState Torus × ℝ) : (Bool × ℝ × ℝ) × ℝ :=
      (((F.sec k).sheet (q.1.1 0), q.2 - (l : ℝ), sheetTransCoord F k s (q.1.1 0)),
        sheetActiveCoord F k s (q.1.1 0))
    let μ_g (j : Fin (K + 1)) (l : ℕ) : Measure ((Bool × ℝ × ℝ) × ℝ) :=
      Measure.map (π_l l) ((SL.ν.prod volume).restrict
        (selPeakSet SL J Sel ∩ { q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 ∧ unitTag K (q.1.2.1 0) = (s, j) }))
    ∃ (f_d : ℕ → (Bool × ℝ × ℝ) × ℝ → ℝ) (g_d : Fin (K + 1) → ℕ → (Bool × ℝ × ℝ) × ℝ → ℝ),
      (∀ l, Measurable (f_d l)) ∧ (∀ j l, Measurable (g_d j l)) ∧
      (∀ j l p, 0 ≤ g_d j l p) ∧ (∀ j l p, g_d j l p ≤ f_d l p) ∧ (∀ l p, f_d l p ≤ 1) ∧
      (∀ l y x, sheetActiveRad SD s < |x| → f_d l (y, x) = 0) ∧
      (∀ l p, f_d (l + 1) p ≤ f_d l p) ∧
      (∀ l₀ N : ℕ, ∑ m ∈ Finset.range N, ∫ p, f_d (l₀ + m) p ∂ν_s ≤ 5 + 24 * C₂) ∧
      (∀ l : ℕ, 1 ≤ l → ∫ p, f_d l p ∂ν_s ≤ (5 + 24 * C₂) / (l : ℝ)) ∧
      (∀ j l, ν_s.withDensity (fun p => ENNReal.ofReal (g_d j l p)) = μ_g j l) ∧
      (∀ l₀ r N : ℕ, ∑ j : Fin (K + 1), ∑ m ∈ Finset.range N,
        ∫ p, |g_d j (l₀ + m + r) p - g_d j (l₀ + m) p| ∂ν_s ≤
          ((SL.ν.prod (volume : Measure ℝ))
            ({ q | unitSector (q.1.2.1 0) = s } ∩
              symmDiff ((fun q : LiftState Torus × ℝ => (q.1, q.2 + (r : ℝ))) ⁻¹' selPeakSet SL J Sel)
                (selPeakSet SL J Sel))).toReal) := by
  intro ν_s π_l μ_g
  have hprob := SL.isProb
  have hfib_fin := isFiniteMeasure_sheetFibMeas SD s
  let μP := SL.ν.prod (volume : Measure ℝ)
  have hbase0_m : Measurable fun ω : LiftState Torus => ω.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst
  have hq0_m : Measurable fun q : LiftState Torus × ℝ => q.1.1 0 := hbase0_m.comp measurable_fst
  have hπ_m : ∀ l, Measurable (π_l l) := fun l =>
    ((((F.sec k).measurable_sheet.comp hq0_m).prodMk
      ((measurable_snd.sub measurable_const).prodMk ((measurable_sheetTransCoord F k s).comp hq0_m))).prodMk
      ((measurable_sheetActiveCoord F k s).comp hq0_m))
  have hπs_m : Measurable (fun p : Torus × ℝ => (((F.sec k).sheet p.1, p.2, sheetTransCoord F k s p.1),
      sheetActiveCoord F k s p.1)) :=
    (((F.sec k).measurable_sheet.comp measurable_fst).prodMk
      (measurable_snd.prodMk ((measurable_sheetTransCoord F k s).comp measurable_fst))).prodMk
      ((measurable_sheetActiveCoord F k s).comp measurable_fst)
  let μ_f (l : ℕ) : Measure ((Bool × ℝ × ℝ) × ℝ) :=
    Measure.map (π_l l) (μP.restrict { q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 ∧
      ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 })
  have hbase_step : ∀ l : ℕ,
      Measure.map (π_l l) (μP.restrict { q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 }) =
        Measure.map (fun p : Torus × ℝ => (((F.sec k).sheet p.1, p.2, sheetTransCoord F k s p.1),
            sheetActiveCoord F k s p.1))
          ((F.sec k).prob.prod (volume.restrict (Ico (0 : ℝ) 1))) := fun l => by
    have hproj_m : Measurable (Prod.map (fun ω : LiftState Torus => ω.1 0) (fun x : ℝ => x - (l : ℝ))) :=
      hbase0_m.prodMap (measurable_sub_const (l : ℝ))
    have hfac : π_l l = (fun p : Torus × ℝ => (((F.sec k).sheet p.1, p.2, sheetTransCoord F k s p.1),
        sheetActiveCoord F k s p.1)) ∘ Prod.map (fun ω : LiftState Torus => ω.1 0) (fun x : ℝ => x - (l : ℝ)) := rfl
    rw [hfac, ← Measure.map_map hπs_m hproj_m]
    congr 1
    have hres : μP.restrict { q : LiftState Torus × ℝ | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 } =
        SL.ν.prod (volume.restrict (Ico (l : ℝ) ((l : ℝ) + 1))) := by
      rw [show { q : LiftState Torus × ℝ | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 } = univ ×ˢ Ico (l : ℝ) ((l : ℝ) + 1) by
        ext q; simp, ← Measure.restrict_univ (μ := SL.ν), Measure.prod_restrict]
    rw [hres, ← Measure.map_prod_map SL.ν (volume.restrict (Ico (l : ℝ) ((l : ℝ) + 1)))
      hbase0_m (measurable_sub_const (l : ℝ)), SL.marg_zero]
    congr 1
    ext A hA
    have hset : (fun x : ℝ => x - (l : ℝ)) ⁻¹' A ∩ Ico (l : ℝ) ((l : ℝ) + 1) =
        (fun x : ℝ => x - (l : ℝ)) ⁻¹' (A ∩ Ico (0 : ℝ) 1) := by
      ext x; simp only [mem_preimage, mem_inter_iff, mem_Ico]
      exact ⟨fun ⟨hxA, h1, h2⟩ => ⟨hxA, by linarith, by linarith⟩, fun ⟨hxA, h1, h2⟩ => ⟨hxA, by linarith, by linarith⟩⟩
    rw [Measure.map_apply (measurable_sub_const (l : ℝ)) hA,
      Measure.restrict_apply ((measurable_sub_const (l : ℝ)) hA), Measure.restrict_apply hA,
      hset, show (fun x : ℝ => x - (l : ℝ)) = fun x => x + -(l : ℝ) from funext fun _ => sub_eq_add_neg _ _,
      ← Measure.map_apply (measurable_add_const (-(l : ℝ))) (hA.inter measurableSet_Ico),
      map_add_right_eq_self]
  have hμf_le_ν : ∀ l, μ_f l ≤ ν_s := fun l => by
    have hsub : { q : LiftState Torus × ℝ | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 ∧
        ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } ⊆
        { q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 } := fun _ h => ⟨h.1, h.2.1⟩
    have h1 : μ_f l ≤ Measure.map (π_l l) (μP.restrict { q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 }) :=
      Measure.map_mono (Measure.restrict_mono hsub le_rfl) (hπ_m l)
    exact h1.trans (by rw [hbase_step l]; exact (prob_prod_Ico_map_sheetCoord_le SD s).1)
  have hμf_supp : ∀ l, μ_f l { p | sheetActiveRad SD s < |p.2| } = 0 := fun l => by
    have hsub : { q : LiftState Torus × ℝ | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 ∧
        ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } ⊆
        { q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 } := fun _ h => ⟨h.1, h.2.1⟩
    exact le_antisymm (((Measure.map_mono (Measure.restrict_mono hsub le_rfl) (hπ_m l)) _).trans
      (by rw [hbase_step l, (prob_prod_Ico_map_sheetCoord_le SD s).2])) zero_le
  have hμg_le_μf : ∀ j l, μ_g j l ≤ μ_f l := fun j l =>
    Measure.map_mono (Measure.restrict_mono (show selPeakSet SL J Sel ∩
        { q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 ∧ unitTag K (q.1.2.1 0) = (s, j) } ⊆
        { q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } from
      fun _ h => ⟨h.2.1, h.2.2.1, h.1.2.1⟩) le_rfl) (hπ_m l)
  have hμf_mono : ∀ l, μ_f (l + 1) ≤ μ_f l := fun l => Measure.le_iff.mpr fun A hA => by
    rw [Measure.map_apply (hπ_m (l + 1)) hA, Measure.map_apply (hπ_m l) hA,
      Measure.restrict_apply ((hπ_m (l + 1)) hA), Measure.restrict_apply ((hπ_m l) hA)]
    let sh1 : LiftState Torus × ℝ → LiftState Torus × ℝ := fun q => (q.1, q.2 + 1)
    have hsh1_mp : MeasurePreserving sh1 μP μP :=
      (MeasurePreserving.id SL.ν).prod ⟨measurable_add_const 1, map_add_right_eq_self volume 1⟩
    have hdom_m : MeasurableSet { q : LiftState Torus × ℝ | ((l + 1 : ℕ) : ℝ) ≤ q.2 ∧
        q.2 < ((l + 1 : ℕ) : ℝ) + 1 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } :=
      (measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_snd measurable_const).inter
          (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
            ((measurable_peakPersist SL).comp measurable_fst)))
    rw [← hsh1_mp.measure_preimage (((hπ_m (l + 1)) hA).inter hdom_m).nullMeasurableSet]
    refine measure_mono fun q ⟨hqA, h1, h2, h3⟩ => ?_
    have hπeq : π_l l q = π_l (l + 1) (sh1 q) := by
      dsimp only [π_l, sh1]; push_cast; congr 2; congr 1; ring
    refine ⟨by rwa [mem_preimage, hπeq], by push_cast at h1; linarith, by push_cast at h2; linarith,
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) h3⟩
  have hμf_fin : ∀ l, IsFiniteMeasure (μ_f l) := fun l => by
    have hsub : { q : LiftState Torus × ℝ | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 ∧
        ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } ⊆
        { q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 } := fun _ h => ⟨h.1, h.2.1⟩
    have hprob_sec : IsProbabilityMeasure (F.sec k).prob := isProbabilityMeasure_sec_prob (F.sec k)
    refine ⟨lt_of_le_of_lt ((Measure.map_mono (Measure.restrict_mono hsub le_rfl) (hπ_m l)) univ) ?_⟩
    rw [hbase_step l, Measure.map_apply hπs_m MeasurableSet.univ, preimage_univ,
      show (univ : Set (Torus × ℝ)) = univ ×ˢ univ by ext; simp,
      Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have hμg_fin : ∀ j l, IsFiniteMeasure (μ_g j l) := fun j l =>
    have := hμf_fin l; isFiniteMeasure_of_le (μ_f l) (hμg_le_μf j l)
  have hνs_sf : SigmaFinite ν_s := by dsimp only [ν_s]; infer_instance
  have hrad_m : MeasurableSet { p : (Bool × ℝ × ℝ) × ℝ | sheetActiveRad SD s < |p.2| } :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd)
  let f_raw (l : ℕ) (p : (Bool × ℝ × ℝ) × ℝ) : ℝ :=
    if |p.2| ≤ sheetActiveRad SD s then min 1 ((μ_f l).rnDeriv ν_s p).toReal else 0
  let f_d : ℕ → (Bool × ℝ × ℝ) × ℝ → ℝ := fun l =>
    Nat.rec (f_raw 0) (fun k prev p => min (prev p) (f_raw (k + 1) p)) l
  let g_d (j : Fin (K + 1)) (l : ℕ) (p : (Bool × ℝ × ℝ) × ℝ) : ℝ :=
    min (f_d l p) ((μ_g j l).rnDeriv ν_s p).toReal
  have hf_raw_m : ∀ l, Measurable (f_raw l) := fun l =>
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
      (measurable_const.min (((μ_f l).measurable_rnDeriv ν_s).ennreal_toReal)) measurable_const
  have hf_m : ∀ l, Measurable (f_d l) := fun l => by
    induction l with | zero => exact hf_raw_m 0 | succ k ih => exact ih.min (hf_raw_m (k + 1))
  have hg_m : ∀ j l, Measurable (g_d j l) := fun j l =>
    (hf_m l).min (((μ_g j l).measurable_rnDeriv ν_s).ennreal_toReal)
  have hf_raw_01 : ∀ l p, 0 ≤ f_raw l p ∧ f_raw l p ≤ 1 := fun l p => by
    dsimp only [f_raw]; split_ifs
    · exact ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hf_01 : ∀ l p, 0 ≤ f_d l p ∧ f_d l p ≤ 1 := fun l p => by
    induction l with
    | zero => exact hf_raw_01 0 p
    | succ k ih => exact ⟨le_min ih.1 (hf_raw_01 (k + 1) p).1, (min_le_left _ _).trans ih.2⟩
  have hf_mono : ∀ l p, f_d (l + 1) p ≤ f_d l p := fun l p => min_le_left _ _
  have hf_supp : ∀ l y x, sheetActiveRad SD s < |x| → f_d l (y, x) = 0 := fun l y x hx => by
    induction l with
    | zero => dsimp only [f_d, f_raw]; exact ite_eq_right_iff.mpr fun h => absurd hx (not_lt.mpr h)
    | succ k ih =>
      have h0 : f_raw (k + 1) (y, x) = 0 := ite_eq_right_iff.mpr fun h => absurd hx (not_lt.mpr h)
      change min (f_d k (y, x)) (f_raw (k + 1) (y, x)) = 0; rw [ih, h0, min_self]
  have hwd_raw : ∀ l, ν_s.withDensity (fun p => ENNReal.ofReal (f_raw l p)) = μ_f l := fun l => by
    have := hμf_fin l
    have hac : μ_f l ≪ ν_s := Measure.absolutelyContinuous_of_le (hμf_le_ν l)
    have hle1 : ∀ᵐ p ∂ν_s, (μ_f l).rnDeriv ν_s p ≤ 1 := Measure.rnDeriv_le_one_of_le (hμf_le_ν l)
    have hsupp_ae : ∀ᵐ p ∂ν_s, sheetActiveRad SD s < |p.2| → (μ_f l).rnDeriv ν_s p = 0 := by
      have h0 : (ν_s.withDensity ((μ_f l).rnDeriv ν_s)) { p | sheetActiveRad SD s < |p.2| } = 0 := by
        rw [Measure.withDensity_rnDeriv_eq _ _ hac]; exact hμf_supp l
      rw [withDensity_apply _ hrad_m, lintegral_eq_zero_iff ((μ_f l).measurable_rnDeriv ν_s)] at h0
      exact (ae_restrict_iff' hrad_m).mp h0
    rw [← Measure.withDensity_rnDeriv_eq (μ_f l) ν_s hac]
    refine withDensity_congr_ae ((hle1.and hsupp_ae).mono fun p ⟨h1, hsp⟩ => ?_)
    dsimp only [f_raw]; by_cases hx : |p.2| ≤ sheetActiveRad SD s
    · rw [ite_eq_left_iff.mpr fun h => absurd hx h,
        min_eq_right (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)),
        ENNReal.ofReal_toReal (lt_of_le_of_lt h1 ENNReal.one_lt_top).ne]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hx, hsp (not_le.mp hx), ENNReal.ofReal_zero]
  have hf_ae_raw : ∀ l, ∀ᵐ p ∂ν_s, f_d l p = f_raw l p := fun l => by
    induction l with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ k ih =>
      have := hμf_fin k; have := hμf_fin (k + 1)
      have hle_rn : ∀ᵐ p ∂ν_s, (μ_f (k + 1)).rnDeriv ν_s p ≤ (μ_f k).rnDeriv ν_s p :=
        rnDeriv_le_ae_of_le (hμf_mono k) (hμf_le_ν k)
      have hle1_k : ∀ᵐ p ∂ν_s, (μ_f k).rnDeriv ν_s p ≤ 1 := Measure.rnDeriv_le_one_of_le (hμf_le_ν k)
      filter_upwards [ih, hle_rn, hle1_k] with p hp hle h1
      change min (f_d k p) (f_raw (k + 1) p) = f_raw (k + 1) p
      rw [hp]; refine min_eq_right ?_
      dsimp only [f_raw]; split_ifs
      · exact min_le_min le_rfl (ENNReal.toReal_mono (lt_of_le_of_lt h1 ENNReal.one_lt_top).ne hle)
      · exact le_rfl
  have hwd_f : ∀ l, ν_s.withDensity (fun p => ENNReal.ofReal (f_d l p)) = μ_f l := fun l =>
    (withDensity_congr_ae ((hf_ae_raw l).mono fun _ h => congrArg ENNReal.ofReal h)).trans (hwd_raw l)
  have hwd_g : ∀ j l, ν_s.withDensity (fun p => ENNReal.ofReal (g_d j l p)) = μ_g j l := fun j l => by
    have := hμf_fin l; have := hμg_fin j l
    have hac : μ_g j l ≪ ν_s := Measure.absolutelyContinuous_of_le ((hμg_le_μf j l).trans (hμf_le_ν l))
    have hle_rn : ∀ᵐ p ∂ν_s, (μ_g j l).rnDeriv ν_s p ≤ (μ_f l).rnDeriv ν_s p :=
      rnDeriv_le_ae_of_le (hμg_le_μf j l) (hμf_le_ν l)
    have hle1_f : ∀ᵐ p ∂ν_s, (μ_f l).rnDeriv ν_s p ≤ 1 := Measure.rnDeriv_le_one_of_le (hμf_le_ν l)
    have hsupp_ae : ∀ᵐ p ∂ν_s, sheetActiveRad SD s < |p.2| → (μ_f l).rnDeriv ν_s p = 0 := by
      have h0 : (ν_s.withDensity ((μ_f l).rnDeriv ν_s)) { p | sheetActiveRad SD s < |p.2| } = 0 := by
        rw [Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (hμf_le_ν l))]; exact hμf_supp l
      rw [withDensity_apply _ hrad_m, lintegral_eq_zero_iff ((μ_f l).measurable_rnDeriv ν_s)] at h0
      exact (ae_restrict_iff' hrad_m).mp h0
    rw [← Measure.withDensity_rnDeriv_eq (μ_g j l) ν_s hac]
    refine withDensity_congr_ae (((hf_ae_raw l).and (hle_rn.and (hle1_f.and hsupp_ae))).mono fun p ⟨hfe, hle, h1, hsp⟩ => ?_)
    dsimp only [g_d]; rw [hfe]
    have hne : (μ_g j l).rnDeriv ν_s p ≠ ⊤ := (lt_of_le_of_lt (hle.trans h1) ENNReal.one_lt_top).ne
    have hle_fraw : ((μ_g j l).rnDeriv ν_s p).toReal ≤ f_raw l p := by
      dsimp only [f_raw]; by_cases hx : |p.2| ≤ sheetActiveRad SD s
      · rw [ite_eq_left_iff.mpr fun h => absurd hx h]
        exact le_min (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle.trans h1))
          (ENNReal.toReal_mono (lt_of_le_of_lt h1 ENNReal.one_lt_top).ne hle)
      · rw [ite_eq_right_iff.mpr fun h => absurd h hx]
        have h0 : (μ_g j l).rnDeriv ν_s p = 0 := le_antisymm (hle.trans_eq (hsp (not_le.mp hx))) zero_le
        rw [h0, ENNReal.toReal_zero]
    rw [min_eq_right hle_fraw, ENNReal.ofReal_toReal hne]
  have hint_f_eq : ∀ l, ∫ p, f_d l p ∂ν_s = (μ_f l univ).toReal := fun l => by
    have h1 := congrArg (fun ν : Measure _ => ν univ) (hwd_f l)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => (hf_01 l p).1) (hf_m l).aestronglyMeasurable, h1]
  have hsum_f : ∀ l₀ N : ℕ, ∑ m ∈ Finset.range N, ∫ p, f_d (l₀ + m) p ∂ν_s ≤ 5 + 24 * C₂ := fun l₀ N => by
    simp_rw [hint_f_eq]
    have htoReal : ∑ m ∈ Finset.range N, (μ_f (l₀ + m) univ).toReal =
        (∑ m ∈ Finset.range N, μ_f (l₀ + m) univ).toReal :=
      (ENNReal.toReal_sum fun m _ => by have := hμf_fin (l₀ + m); exact measure_ne_top _ _).symm
    rw [htoReal]
    have hμf_eval : ∀ l, μ_f l univ = μP { q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 ∧
        ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } := fun l => by
      dsimp only [μ_f]; rw [Measure.map_apply (hπ_m l) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    simp_rw [hμf_eval]
    have hdisj : PairwiseDisjoint (Finset.range N : Set ℕ) fun m =>
        { q : LiftState Torus × ℝ | ((l₀ + m : ℕ) : ℝ) ≤ q.2 ∧ q.2 < ((l₀ + m : ℕ) : ℝ) + 1 ∧
          ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } := fun a _ b _ hne =>
      disjoint_left.mpr fun q h1 h2 => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((l₀ + a : ℕ) : ℝ) + 1 ≤ ((l₀ + b : ℕ) : ℝ) := by exact_mod_cast (show l₀ + a + 1 ≤ l₀ + b by omega)
          linarith [h1.2.1, h2.1]
        · have : ((l₀ + b : ℕ) : ℝ) + 1 ≤ ((l₀ + a : ℕ) : ℝ) := by exact_mod_cast (show l₀ + b + 1 ≤ l₀ + a by omega)
          linarith [h2.2.1, h1.1]
    rw [← measure_biUnion_finset hdisj (fun m _ => (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
          ((measurable_peakPersist SL).comp measurable_fst))))]
    have hsub_pair : (⋃ m ∈ Finset.range N, { q : LiftState Torus × ℝ | ((l₀ + m : ℕ) : ℝ) ≤ q.2 ∧
        q.2 < ((l₀ + m : ℕ) : ℝ) + 1 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 }) ⊆
        { q | 0 ≤ q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } :=
      iUnion₂_subset fun m _ q hq => ⟨(Nat.cast_nonneg _).trans hq.1, hq.2.2⟩
    have hzero_null : μP { q : LiftState Torus × ℝ | q.2 = 0 } = 0 := by
      rw [Measure.prod_apply (measurableSet_eq_fun measurable_snd measurable_const)]
      have h0 : ∀ x : LiftState Torus, (volume : Measure ℝ) (Prod.mk x ⁻¹' { q : LiftState Torus × ℝ | q.2 = 0 }) = 0 :=
        fun x => by rw [show Prod.mk x ⁻¹' { q : LiftState Torus × ℝ | q.2 = 0 } = {0} by ext u; simp]; exact Real.volume_singleton
      simp_rw [h0]; simp
    have hle_pair : μP { q | 0 ≤ q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } ≤
        pairMeas SL univ := by
      obtain ⟨hmap1, _, _⟩ := map_toPeakEnd_pairMeas_and_highPairMeas SL
      have huniv : pairMeas SL univ = μP { q | 0 < q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } := by
        have h := congrArg (fun ν : Measure _ => ν univ) hmap1
        rwa [Measure.map_apply (measurable_toPeakEnd SL) MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ] at h
      rw [huniv]
      refine (measure_mono (show { q : LiftState Torus × ℝ | 0 ≤ q.2 ∧
          ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } ⊆
          { q | 0 < q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } ∪ { q | q.2 = 0 } by
        rintro q ⟨h0, hlt⟩; rcases eq_or_lt_of_le h0 with heq | hpos
        · exact Or.inr heq.symm
        · exact Or.inl ⟨hpos, hlt⟩)).trans ((measure_union_le _ _).trans (by rw [hzero_null, add_zero]))
    exact ENNReal.toReal_le_of_le_ofReal (by linarith [SD.hC₂_pos])
      (((measure_mono hsub_pair).trans hle_pair).trans (pairMeas_univ_le_five_add SL))
  refine ⟨f_d, g_d, hf_m, hg_m, fun j l p => le_min (hf_01 l p).1 ENNReal.toReal_nonneg,
    fun j l p => min_le_left _ _, fun l p => (hf_01 l p).2, hf_supp, hf_mono, hsum_f, ?_, hwd_g, ?_⟩
  · intro l hl
    have hle_m : ∀ m < l, ∫ p, f_d l p ∂ν_s ≤ ∫ p, f_d m p ∂ν_s := fun m hml => by
      have := hμf_fin m
      rw [hint_f_eq l, hint_f_eq m]
      have hmono_iter : ∀ d, μ_f (m + d) ≤ μ_f m := fun d => by
        induction d with | zero => exact le_rfl | succ k ih => exact (hμf_mono (m + k)).trans ih
      have hml_eq : m + (l - m) = l := Nat.add_sub_cancel' hml.le
      exact ENNReal.toReal_mono (measure_ne_top (μ_f m) univ) (hml_eq ▸ hmono_iter (l - m) univ)
    have hmul : (l : ℝ) * ∫ p, f_d l p ∂ν_s ≤ 5 + 24 * C₂ := by
      calc (l : ℝ) * ∫ p, f_d l p ∂ν_s
          = ∑ _ ∈ Finset.range l, ∫ p, f_d l p ∂ν_s := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range l, ∫ p, f_d m p ∂ν_s := Finset.sum_le_sum fun m hm => hle_m m (Finset.mem_range.mp hm)
        _ = ∑ m ∈ Finset.range l, ∫ p, f_d (0 + m) p ∂ν_s := Finset.sum_congr rfl fun m _ => by simp
        _ ≤ 5 + 24 * C₂ := hsum_f 0 l
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (l : ℝ))).mpr (by linarith)
  · intro l₀ r N
    let sh_r : LiftState Torus × ℝ → LiftState Torus × ℝ := fun q => (q.1, q.2 + (r : ℝ))
    have hsh_mp : MeasurePreserving sh_r μP μP :=
      (MeasurePreserving.id SL.ν).prod ⟨measurable_add_const _, map_add_right_eq_self volume _⟩
    let E₁ : Set (LiftState Torus × ℝ) := sh_r ⁻¹' selPeakSet SL J Sel
    let E₂ : Set (LiftState Torus × ℝ) := selPeakSet SL J Sel
    have hE₁_m : MeasurableSet E₁ := (measurableSet_selPeakSet SL J hSel).preimage hsh_mp.measurable
    have hE₂_m : MeasurableSet E₂ := measurableSet_selPeakSet SL J hSel
    have hcell_bound : ∀ (j : Fin (K + 1)) (l : ℕ),
        ∫ p, |g_d j (l + r) p - g_d j l p| ∂ν_s ≤
          (μP ({ q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 ∧ unitTag K (q.1.2.1 0) = (s, j) } ∩
            symmDiff E₁ E₂)).toReal := fun j l => by
      have hgi : ∀ l', Integrable (g_d j l') ν_s := fun l' => by
        have := hμg_fin j l'
        refine ⟨(hg_m j l').aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
        have h1 := congrArg (fun ν : Measure _ => ν univ) (hwd_g j l')
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
        have heq : ∀ p, ‖g_d j l' p‖ₑ = ENNReal.ofReal (g_d j l' p) := fun p =>
          Real.enorm_eq_ofReal (le_min (hf_01 l' p).1 ENNReal.toReal_nonneg)
        simp_rw [heq]; rw [h1]; exact measure_lt_top (μ_g j l') univ
      have hset_int : ∀ (l' : ℕ) (A : Set ((Bool × ℝ × ℝ) × ℝ)), MeasurableSet A →
          ∫ p in A, g_d j l' p ∂ν_s = (μ_g j l' A).toReal := fun l' A hA => by
        have h1 := congrArg (fun ν : Measure _ => ν A) (hwd_g j l')
        rw [withDensity_apply _ hA] at h1
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => le_min (hf_01 l' p).1 ENNReal.toReal_nonneg)
          (hg_m j l').aestronglyMeasurable.restrict, h1]
      let A : Set ((Bool × ℝ × ℝ) × ℝ) := { p | g_d j l p ≤ g_d j (l + r) p }
      have hAm : MeasurableSet A := measurableSet_le (hg_m j l) (hg_m j (l + r))
      have habs_int : Integrable (fun p => |g_d j (l + r) p - g_d j l p|) ν_s := ((hgi (l + r)).sub (hgi l)).abs
      have hsplit_int : ∫ p, |g_d j (l + r) p - g_d j l p| ∂ν_s =
          ((μ_g j (l + r) A).toReal - (μ_g j l A).toReal) +
          ((μ_g j l Aᶜ).toReal - (μ_g j (l + r) Aᶜ).toReal) := by
        rw [← integral_add_compl hAm habs_int]
        congr 1
        · rw [setIntegral_congr_fun hAm fun p hp => abs_of_nonneg (sub_nonneg.mpr hp),
            integral_sub (hgi (l + r)).integrableOn (hgi l).integrableOn,
            hset_int (l + r) A hAm, hset_int l A hAm]
        · rw [setIntegral_congr_fun hAm.compl fun p hp => abs_of_neg (sub_neg.mpr (not_le.mp (show ¬ g_d j l p ≤ g_d j (l + r) p from hp)))]
          simp_rw [neg_sub]
          rw [integral_sub (hgi l).integrableOn (hgi (l + r)).integrableOn,
            hset_int l Aᶜ hAm.compl, hset_int (l + r) Aᶜ hAm.compl]
      let B_cell : Set (LiftState Torus × ℝ) :=
        { q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 ∧ unitTag K (q.1.2.1 0) = (s, j) }
      have hBc_m : MeasurableSet B_cell :=
        (measurableSet_le measurable_const measurable_snd).inter
          ((measurableSet_lt measurable_snd measurable_const).inter
            (((measurable_unitTag K).comp ((measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) 0).comp
              (measurable_fst.comp (measurable_snd.comp measurable_fst)))) (measurableSet_singleton (s, j))))
      have hBc_fin : μP B_cell < ⊤ := by
        have hsub : B_cell ⊆ univ ×ˢ Ico (l : ℝ) ((l : ℝ) + 1) := fun q hq => ⟨mem_univ _, hq.1, hq.2.1⟩
        refine lt_of_le_of_lt (measure_mono hsub) ?_
        rw [Measure.prod_prod, measure_univ, one_mul, Real.volume_Ico]; exact ENNReal.ofReal_lt_top
      have hμ_eval : ∀ D : Set ((Bool × ℝ × ℝ) × ℝ), MeasurableSet D →
          μ_g j (l + r) D = μP (π_l l ⁻¹' D ∩ B_cell ∩ E₁) ∧
          μ_g j l D = μP (π_l l ⁻¹' D ∩ B_cell ∩ E₂) := fun D hD => by
        constructor
        · dsimp only [μ_g]
          rw [Measure.map_apply (hπ_m (l + r)) hD, Measure.restrict_apply ((hπ_m (l + r)) hD)]
          change μP (π_l (l + r) ⁻¹' D ∩ (E₂ ∩ { q | ((l + r : ℕ) : ℝ) ≤ q.2 ∧ q.2 < ((l + r : ℕ) : ℝ) + 1 ∧
            unitTag K (q.1.2.1 0) = (s, j) })) = μP (π_l l ⁻¹' D ∩ B_cell ∩ E₁)
          have hdom_m : MeasurableSet { q : LiftState Torus × ℝ | ((l + r : ℕ) : ℝ) ≤ q.2 ∧
              q.2 < ((l + r : ℕ) : ℝ) + 1 ∧ unitTag K (q.1.2.1 0) = (s, j) } :=
            (measurableSet_le measurable_const measurable_snd).inter
              ((measurableSet_lt measurable_snd measurable_const).inter
                (((measurable_unitTag K).comp ((measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) 0).comp
                  (measurable_fst.comp (measurable_snd.comp measurable_fst)))) (measurableSet_singleton (s, j))))
          rw [← hsh_mp.measure_preimage (((hπ_m (l + r)) hD).inter (hE₂_m.inter hdom_m)).nullMeasurableSet]
          congr 1; ext q
          have hπeq : π_l (l + r) (sh_r q) = π_l l q := by
            dsimp only [π_l, sh_r]; push_cast; congr 2; congr 1; ring
          simp only [mem_preimage, mem_inter_iff, hπeq, B_cell, E₁, sh_r, mem_ofPred_eq]
          push_cast; constructor
          · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, by linarith, by linarith, h5⟩, h2⟩
          · rintro ⟨⟨h1, h3, h4, h5⟩, h2⟩; exact ⟨h1, h2, by linarith, by linarith, h5⟩
        · dsimp only [μ_g]
          rw [Measure.map_apply (hπ_m l) hD, Measure.restrict_apply ((hπ_m l) hD)]
          congr 1; ext q; simp only [mem_inter_iff, mem_preimage, B_cell, E₂, mem_ofPred_eq]; tauto
      have hdiff_le : ∀ {X Y : Set (LiftState Torus × ℝ)},
          μP X ≠ ⊤ → μP Y ≠ ⊤ → (μP X).toReal - (μP Y).toReal ≤ (μP (X \ Y)).toReal := fun {X Y} hXf hYf => by
        have hsub : X ⊆ (X \ Y) ∪ Y := fun x hx => by by_cases hy : x ∈ Y; exact Or.inr hy; exact Or.inl ⟨hx, hy⟩
        have h1 : μP X ≤ μP (X \ Y) + μP Y := (measure_mono hsub).trans (measure_union_le _ _)
        have hXYf : μP (X \ Y) ≠ ⊤ := (lt_of_le_of_lt (measure_mono sdiff_subset) (lt_top_iff_ne_top.mpr hXf)).ne
        have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXYf, hYf⟩) h1
        rw [ENNReal.toReal_add hXYf hYf] at h2; linarith
      have h1 := hμ_eval A hAm
      have h2 := hμ_eval Aᶜ hAm.compl
      have hfin_sub : ∀ S : Set (LiftState Torus × ℝ), S ⊆ B_cell → μP S ≠ ⊤ := fun S hS =>
        (lt_of_le_of_lt (measure_mono hS) hBc_fin).ne
      have hd1 := hdiff_le (X := π_l l ⁻¹' A ∩ B_cell ∩ E₁) (Y := π_l l ⁻¹' A ∩ B_cell ∩ E₂)
        (hfin_sub _ fun _ h => h.1.2) (hfin_sub _ fun _ h => h.1.2)
      have hd2 := hdiff_le (X := π_l l ⁻¹' Aᶜ ∩ B_cell ∩ E₂) (Y := π_l l ⁻¹' Aᶜ ∩ B_cell ∩ E₁)
        (hfin_sub _ fun _ h => h.1.2) (hfin_sub _ fun _ h => h.1.2)
      have hsub1 : (π_l l ⁻¹' A ∩ B_cell ∩ E₁) \ (π_l l ⁻¹' A ∩ B_cell ∩ E₂) ⊆ B_cell ∩ (E₁ \ E₂) :=
        fun q ⟨⟨⟨hqA, hqB⟩, hq1⟩, hnot⟩ => ⟨hqB, hq1, fun hq2 => hnot ⟨⟨hqA, hqB⟩, hq2⟩⟩
      have hsub2 : (π_l l ⁻¹' Aᶜ ∩ B_cell ∩ E₂) \ (π_l l ⁻¹' Aᶜ ∩ B_cell ∩ E₁) ⊆ B_cell ∩ (E₂ \ E₁) :=
        fun q ⟨⟨⟨hqA, hqB⟩, hq2⟩, hnot⟩ => ⟨hqB, hq2, fun hq1 => hnot ⟨⟨hqA, hqB⟩, hq1⟩⟩
      have hdisj_sd : Disjoint (B_cell ∩ (E₁ \ E₂)) (B_cell ∩ (E₂ \ E₁)) :=
        disjoint_left.mpr fun _ h1 h2 => h1.2.2 h2.2.1
      have hunion_sd : (B_cell ∩ (E₁ \ E₂)) ∪ (B_cell ∩ (E₂ \ E₁)) = B_cell ∩ symmDiff E₁ E₂ := by
        ext q; simp only [mem_union, mem_inter_iff, Set.mem_sdiff, mem_symmDiff]; tauto
      rw [hsplit_int, h1.1, h1.2, h2.1, h2.2]
      calc ((μP (π_l l ⁻¹' A ∩ B_cell ∩ E₁)).toReal - (μP (π_l l ⁻¹' A ∩ B_cell ∩ E₂)).toReal) +
            ((μP (π_l l ⁻¹' Aᶜ ∩ B_cell ∩ E₂)).toReal - (μP (π_l l ⁻¹' Aᶜ ∩ B_cell ∩ E₁)).toReal)
          ≤ (μP (B_cell ∩ (E₁ \ E₂))).toReal + (μP (B_cell ∩ (E₂ \ E₁))).toReal :=
            add_le_add (hd1.trans (ENNReal.toReal_mono (hfin_sub _ fun _ h => h.1) (measure_mono hsub1)))
              (hd2.trans (ENNReal.toReal_mono (hfin_sub _ fun _ h => h.1) (measure_mono hsub2)))
        _ = (μP (B_cell ∩ symmDiff E₁ E₂)).toReal := by
            rw [← ENNReal.toReal_add (hfin_sub (B_cell ∩ (E₁ \ E₂)) inter_subset_left)
              (hfin_sub (B_cell ∩ (E₂ \ E₁)) inter_subset_left),
              ← measure_union hdisj_sd (hBc_m.inter (hE₂_m.diff hE₁_m)), hunion_sd]
    have hsum_le : ∑ j : Fin (K + 1), ∑ m ∈ Finset.range N, ∫ p, |g_d j (l₀ + m + r) p - g_d j (l₀ + m) p| ∂ν_s ≤
        ∑ j : Fin (K + 1), ∑ m ∈ Finset.range N,
          (μP ({ q | ((l₀ + m : ℕ) : ℝ) ≤ q.2 ∧ q.2 < ((l₀ + m : ℕ) : ℝ) + 1 ∧
            unitTag K (q.1.2.1 0) = (s, j) } ∩ symmDiff E₁ E₂)).toReal :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => hcell_bound j (l₀ + m)
    refine hsum_le.trans ?_
    let S_jm (p : Fin (K + 1) × ℕ) : Set (LiftState Torus × ℝ) :=
      { q | ((l₀ + p.2 : ℕ) : ℝ) ≤ q.2 ∧ q.2 < ((l₀ + p.2 : ℕ) : ℝ) + 1 ∧
        unitTag K (q.1.2.1 0) = (s, p.1) } ∩ symmDiff E₁ E₂
    have hS_fin : ∀ p : Fin (K + 1) × ℕ, μP (S_jm p) ≠ ⊤ := fun p => by
      have hsub : S_jm p ⊆ univ ×ˢ Ico ((l₀ + p.2 : ℕ) : ℝ) (((l₀ + p.2 : ℕ) : ℝ) + 1) :=
        fun q hq => ⟨mem_univ _, hq.1.1, hq.1.2.1⟩
      exact (lt_of_le_of_lt (measure_mono hsub) (by rw [Measure.prod_prod, measure_univ, one_mul, Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
    rw [← Finset.sum_product', ← ENNReal.toReal_sum fun p _ => hS_fin p]
    have hdisj_p : PairwiseDisjoint ((Finset.univ ×ˢ Finset.range N : Finset (Fin (K + 1) × ℕ)) : Set (Fin (K + 1) × ℕ)) S_jm :=
      fun p₁ _ p₂ _ hne => disjoint_left.mpr fun q h1 h2 => by
        by_cases hj : p₁.1 = p₂.1
        · have hm : p₁.2 ≠ p₂.2 := fun hm => hne (Prod.ext hj hm)
          rcases lt_or_gt_of_ne hm with hlt | hgt
          · have : ((l₀ + p₁.2 : ℕ) : ℝ) + 1 ≤ ((l₀ + p₂.2 : ℕ) : ℝ) := by exact_mod_cast (show l₀ + p₁.2 + 1 ≤ l₀ + p₂.2 by omega)
            linarith [h1.1.2.1, h2.1.1]
          · have : ((l₀ + p₂.2 : ℕ) : ℝ) + 1 ≤ ((l₀ + p₁.2 : ℕ) : ℝ) := by exact_mod_cast (show l₀ + p₂.2 + 1 ≤ l₀ + p₁.2 by omega)
            linarith [h2.1.2.1, h1.1.1]
        · exact hj (congrArg Prod.snd (h1.1.2.2.symm.trans h2.1.2.2))
    rw [← measure_biUnion_finset hdisj_p fun p _ =>
      ((measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_snd measurable_const).inter
          (((measurable_unitTag K).comp ((measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) 0).comp
            (measurable_fst.comp (measurable_snd.comp measurable_fst)))) (measurableSet_singleton (s, p.1))))).inter
        (hE₁_m.symmDiff hE₂_m)]
    have htot_fin : μP ({ q | unitSector (q.1.2.1 0) = s } ∩ symmDiff E₁ E₂) ≠ ⊤ := by
      have hsub : { q | unitSector (q.1.2.1 0) = s } ∩ symmDiff E₁ E₂ ⊆ E₁ ∪ E₂ :=
        fun _ h => by rcases h.2 with h1 | h2; exact Or.inl h1.1; exact Or.inr h2.1
      have hE₂_fin : μP E₂ < ⊤ := by
        obtain ⟨_, hmap_high, _⟩ := map_toPeakEnd_pairMeas_and_highPairMeas SL
        have hJ_pos : 0 < J := by linarith
        have h1 : highPairMeas SL J univ = μP { q | J ≤ q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } := by
          have h := congrArg (fun ν : Measure _ => ν univ) (hmap_high J hJ_pos)
          rwa [Measure.map_apply (measurable_toPeakEnd SL) MeasurableSet.univ, preimage_univ,
            Measure.restrict_apply_univ] at h
        have hsubE : E₂ ⊆ { q | J ≤ q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } :=
          fun _ h => ⟨h.1, h.2.1⟩
        refine lt_of_le_of_lt (measure_mono hsubE) ?_
        rw [← h1]
        refine lt_of_le_of_lt ?_ (pairMeas_univ_lt_top SL)
        rw [highPairMeas, pairMeas, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
        exact measure_mono fun _ h => h.1
      have hE₁_fin : μP E₁ < ⊤ := by
        dsimp only [E₁]; rwa [hsh_mp.measure_preimage hE₂_m.nullMeasurableSet]
      exact (lt_of_le_of_lt (measure_mono hsub) (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨hE₁_fin, hE₂_fin⟩))).ne
    refine ENNReal.toReal_mono htot_fin (measure_mono (iUnion₂_subset fun p _ q hq => ?_))
    exact ⟨congrArg Prod.fst hq.1.2.2, hq.2⟩

end SmallParameterStandardMap.TwoPeak.R18
