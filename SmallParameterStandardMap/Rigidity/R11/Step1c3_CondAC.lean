module

public import SmallParameterStandardMap.Rigidity.R11.Step1c2_RatShiftProductDescent
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Disintegration.Unique

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1c3): Conditional Absolute Continuity Given Both Labels

Proves the key conditioning theorem of `R11` (`R11` L45–47):
- `orientedBase_inv_of_dateStep_inv`: a `dateStepCoord`-invariant σ-finite measure concentrated on
  `scheduleRegSet` whose Radon–Nikodym derivative depends only on `(z, o)` has an
  `orientedBaseMap`-invariant base density.
- `cond_ac_of_dateLift_rat_inv`: conditioning a probability measure `ρ` on
  `fundDomCoord L × LabelCode` (with `ρ.fst ≪ crossingRef` and `toFundDom`-modulated rational
  height invariance) on the target label retains absolute continuity of the source crossing
  marginal with respect to `(crossingRef L.schedule).restrict (fundDomCoord L)`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical ProbabilityTheory
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

lemma orientedBase_inv_of_dateStep_inv {A : ℝ} {d : SineSchedule}
    {μ : Measure (CrossingCoord d)} [SigmaFinite μ]
    (hac : μ ≪ crossingRef d)
    (hreg_supp : μ { p | p.1.1 ∉ scheduleRegSet A d } = 0)
    (hstep : μ.map (dateStepCoord A d) = μ)
    {φ : (Fin d.period × RadianTorus) × Bool → ℝ≥0∞} (hφ_m : Measurable φ)
    (hφ_ae : μ.rnDeriv (crossingRef d) =ᵐ[crossingRef d] fun p => φ p.1) :
    (fun q => φ (orientedBaseMap A d q)) =ᵐ[orientedArea d] φ := by
  let reg_coord : Set (CrossingCoord d) := { p | p.1.1 ∈ scheduleRegSet A d }
  have hreg_m : MeasurableSet reg_coord :=
    (measurable_fst.comp measurable_fst) (measurableSet_scheduleRegSet A d)
  have hμ_eq : μ = (crossingRef d).withDensity (fun p => φ p.1) := by
    rw [← Measure.withDensity_rnDeriv_eq μ (crossingRef d) hac]
    exact withDensity_congr_ae hφ_ae
  have hpre_reg : dateStepCoord A d ⁻¹' reg_coord = reg_coord := by
    ext p
    change scheduleMap A d p.1.1 ∈ scheduleRegSet A d ↔ p.1.1 ∈ scheduleRegSet A d
    constructor
    · intro h; have := scheduleRegSet_orbitAt h (-1); simpa [orbitAt, R08.scheduleInvMap_scheduleMap] using this
    · intro h; have := scheduleRegSet_orbitAt h 1; simpa [orbitAt] using this
  have hprod_ae : (fun p : CrossingCoord d => φ (orientedBaseMap A d p.1)) =ᵐ[crossingRef d]
      fun p => φ p.1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (hφ_m.comp ((measurable_orientedBaseMap A d).comp measurable_fst))
      (hφ_m.comp measurable_fst) fun S hS _ => ?_
    have hsplit : ∀ f : CrossingCoord d → ℝ≥0∞, Measurable f →
        ∫⁻ p in S, f p ∂(crossingRef d) =
        ∫⁻ p in S ∩ reg_coord, f p ∂(crossingRef d) +
        ∫⁻ p in S ∩ reg_coordᶜ, f p ∂(crossingRef d) := fun f _ => by
      rw [← lintegral_union (A := S ∩ reg_coord) (hS.inter hreg_m.compl) (Set.disjoint_left.mpr fun p h1 h2 => h2.2 h1.2),
        inter_union_compl]
    rw [hsplit (fun p => φ (orientedBaseMap A d p.1))
          (hφ_m.comp ((measurable_orientedBaseMap A d).comp measurable_fst)),
      hsplit (fun p => φ p.1) (hφ_m.comp measurable_fst)]
    have hcompl1 : ∫⁻ p in S ∩ reg_coordᶜ, φ p.1 ∂(crossingRef d) = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ p in S ∩ reg_coordᶜ, φ p.1 ∂(crossingRef d)
          ≤ ∫⁻ p in reg_coordᶜ, φ p.1 ∂(crossingRef d) := lintegral_mono_set inter_subset_right
        _ = 0 := by rw [← withDensity_apply _ hreg_m.compl, ← hμ_eq]; exact hreg_supp
    have hcompl2 : ∫⁻ p in S ∩ reg_coordᶜ, φ (orientedBaseMap A d p.1) ∂(crossingRef d) = 0 := by
      refine le_antisymm ?_ bot_le
      have hmp := measurePreserving_dateStepCoord A d
      calc ∫⁻ p in S ∩ reg_coordᶜ, φ (orientedBaseMap A d p.1) ∂(crossingRef d)
          ≤ ∫⁻ p in dateStepCoord A d ⁻¹' reg_coordᶜ, φ (dateStepCoord A d p).1 ∂(crossingRef d) := by
            refine lintegral_mono_set ?_; intro p hp; simp only [mem_preimage, mem_compl_iff]
            rw [← hpre_reg] at hp; exact hp.2
        _ = ∫⁻ q in reg_coordᶜ, φ q.1 ∂((crossingRef d).map (dateStepCoord A d)) :=
            (setLIntegral_map hreg_m.compl (hφ_m.comp measurable_fst) hmp.measurable).symm
        _ = ∫⁻ q in reg_coordᶜ, φ q.1 ∂(crossingRef d) := by rw [hmp.map_eq]
        _ = 0 := by rw [← withDensity_apply _ hreg_m.compl, ← hμ_eq]; exact hreg_supp
    rw [hcompl1, hcompl2, add_zero, add_zero]
    set Aset := S ∩ reg_coord
    have hA_m : MeasurableSet Aset := hS.inter hreg_m
    let S' : Set (CrossingCoord d) := dateStepInvCoord A d ⁻¹' Aset ∩ reg_coord
    have hS'_m : MeasurableSet S' := (measurable_dateStepInvCoord A d hA_m).inter hreg_m
    have hpre_A : dateStepCoord A d ⁻¹' S' = Aset := by
      ext p; simp only [mem_preimage, mem_inter_iff, S']
      constructor
      · rintro ⟨h1, h2⟩
        have hp_reg : p ∈ reg_coord := by rwa [← hpre_reg]
        rwa [dateStepInvCoord_dateStepCoord hp_reg] at h1
      · intro hpA
        have hp_reg : p ∈ reg_coord := hpA.2
        refine ⟨?_, ?_⟩
        · rwa [dateStepInvCoord_dateStepCoord hp_reg]
        · rwa [← hpre_reg] at hp_reg
    have hmp := measurePreserving_dateStepCoord A d
    calc ∫⁻ p in Aset, φ (orientedBaseMap A d p.1) ∂(crossingRef d)
        = ∫⁻ p in dateStepCoord A d ⁻¹' S', φ (dateStepCoord A d p).1 ∂(crossingRef d) := by rw [hpre_A]; rfl
      _ = ∫⁻ q in S', φ q.1 ∂((crossingRef d).map (dateStepCoord A d)) :=
          (setLIntegral_map hS'_m (hφ_m.comp measurable_fst) hmp.measurable).symm
      _ = ∫⁻ q in S', φ q.1 ∂(crossingRef d) := by rw [hmp.map_eq]
      _ = μ S' := by rw [hμ_eq, withDensity_apply _ hS'_m]
      _ = μ (dateStepCoord A d ⁻¹' S') := by rw [← Measure.map_apply hmp.measurable hS'_m, hstep]
      _ = μ Aset := by rw [hpre_A]
      _ = ∫⁻ p in Aset, φ p.1 ∂(crossingRef d) := by rw [hμ_eq, withDensity_apply _ hA_m]
  have h2 := (Measure.ae_prod_iff_ae_ae (μ := orientedArea d) (ν := (volume : Measure ℝ))
    (measurableSet_eq_fun (hφ_m.comp ((measurable_orientedBaseMap A d).comp measurable_fst))
      (hφ_m.comp measurable_fst))).mp hprod_ae
  filter_upwards [h2] with q hq
  obtain ⟨_, hu⟩ := (hq.and (ae_of_all (volume : Measure ℝ) fun _ => trivial)).exists
  exact hu.1

/-- Conditioning a probability measure `ρ` on `fundDomCoord L × LabelCode` (with `ρ.fst ≪ crossingRef`
and rational `Φ_r` invariance modulo `toFundDom`) on the target label retains absolute continuity of
the source crossing marginal (`R11` L45–47). -/
theorem cond_ac_of_dateLift_rat_inv {γ : ℝ} (L : RigidityLabel γ)
    (ρ : Measure (CrossingCoord L.schedule × LabelCode)) [IsProbabilityMeasure ρ]
    (hsupp : ρ ((fundDomCoord L ×ˢ univ)ᶜ) = 0)
    (hac : ρ.fst ≪ crossingRef L.schedule)
    (hinv : ∀ r : ℚ,
      ρ.map (fun x : CrossingCoord L.schedule × LabelCode => (toFundDom L (heightShiftCoord (r : ℝ) x.1), x.2)) = ρ) :
    ∀ᵐ ℓ₂ ∂ρ.snd, (ρ.map Prod.swap).condKernel ℓ₂ ≪ (crossingRef L.schedule).restrict (fundDomCoord L) := by
  let ν := dateLift L ρ
  have : SigmaFinite ν.fst := sigmaFinite_dateLift_fst L hsupp
  have hν_ac : ν.fst ≪ crossingRef L.schedule := dateLift_fst_ac L hac
  have hν_step : ν.map (Prod.map (dateStepCoord L.scale L.schedule) id) = ν := dateLift_dateStep_inv L hsupp
  have hν_rat : ∀ r : ℚ, ν.map (fun x : CrossingCoord L.schedule × LabelCode =>
      ((x.1.1, x.1.2 + (r : ℝ)), x.2)) = ν := fun r => dateLift_heightShift_inv L hsupp (hinv r)
  have hν_reg : ν.fst { p | p.1.1 ∉ scheduleRegSet L.scale L.schedule } = 0 := by
    have hm : MeasurableSet { p : CrossingCoord L.schedule | p.1.1 ∉ scheduleRegSet L.scale L.schedule } :=
      ((measurable_fst.comp measurable_fst) (measurableSet_scheduleRegSet L.scale L.schedule)).compl
    rw [Measure.fst_apply hm, dateLift_apply L ρ (measurable_fst hm)]
    refine ENNReal.tsum_eq_zero.mpr fun n => ?_
    refine measure_mono_null (fun x hx => ?_) hsupp
    intro hfd
    exact hx (dateShiftCoord_reg hfd.1.1 n)
  have hinv_fst : ∀ r : ℚ, ν.fst.map (fun p : CrossingCoord L.schedule => (p.1, p.2 + (r : ℝ))) = ν.fst := fun r => by
    let T : CrossingCoord L.schedule → CrossingCoord L.schedule := fun p => (p.1, p.2 + (r : ℝ))
    have hT : Measurable T := measurable_fst.prodMk (measurable_snd.add measurable_const)
    have hTx : Measurable (fun x : CrossingCoord L.schedule × LabelCode => ((x.1.1, x.1.2 + (r : ℝ)), x.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add measurable_const)).prodMk
        measurable_snd
    ext E hE
    rw [Measure.map_apply hT hE, Measure.fst_apply (hT hE), Measure.fst_apply hE]
    have h1 := congrArg (fun m : Measure (CrossingCoord L.schedule × LabelCode) => m (Prod.fst ⁻¹' E)) (hν_rat r)
    rw [Measure.map_apply hTx (measurable_fst hE)] at h1
    exact h1
  have hstep_fst : ν.fst.map (dateStepCoord L.scale L.schedule) = ν.fst := by
    ext E hE
    rw [Measure.map_apply (measurable_dateStepCoord L.scale L.schedule) hE,
      Measure.fst_apply (measurable_dateStepCoord L.scale L.schedule hE), Measure.fst_apply hE]
    have h1 := congrArg (fun m : Measure (CrossingCoord L.schedule × LabelCode) => m (Prod.fst ⁻¹' E)) hν_step
    rw [Measure.map_apply ((measurable_dateStepCoord L.scale L.schedule).prodMap measurable_id) (measurable_fst hE)] at h1
    exact h1
  obtain ⟨φ, hφ_m, hφ_ae⟩ := ae_eq_of_rnDeriv_rat_inv (μ_base := orientedArea L.schedule) hν_ac hinv_fst
  have hφ_inv : (fun q => φ (orientedBaseMap L.scale L.schedule q)) =ᵐ[orientedArea L.schedule] φ :=
    orientedBase_inv_of_dateStep_inv hν_ac hν_reg hstep_fst hφ_m hφ_ae
  -- Countable π-system generating `MeasurableSpace LabelCode` via Borel isomorphism `e : LabelCode ≃ᵐ ℝ`
  have hnc_R : ¬ Countable ℝ := fun hc => Cardinal.not_countable_real (Set.countable_univ_iff.mpr hc)
  have hnc_L : ¬ Countable LabelCode := fun hc =>
    hnc_R (Function.Injective.countable (f := fun x : ℝ => (false, x, (0 : ℝ)))
      (fun _ _ heq => (Prod.mk.inj (Prod.mk.inj heq).2).1))
  let e : LabelCode ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable hnc_L hnc_R
  let eqRat : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let B : ℕ → Set LabelCode := fun k => e ⁻¹' Iic ((eqRat k : ℚ) : ℝ)
  have hB_m : ∀ k, MeasurableSet (B k) := fun k => e.measurable measurableSet_Iic
  have h_each_k : ∀ k : ℕ, ∃ φ_k : (Fin L.schedule.period × RadianTorus) × Bool → ℝ≥0∞,
      Measurable φ_k ∧
      (fun q => φ_k (orientedBaseMap L.scale L.schedule q)) =ᵐ[orientedArea L.schedule] φ_k ∧
      ((ν.restrict (univ ×ˢ B k)).fst).rnDeriv (crossingRef L.schedule) =ᵐ[crossingRef L.schedule]
        fun p => φ_k p.1 := fun k => by
    let μ_k := (ν.restrict (univ ×ˢ B k)).fst
    have hle : μ_k ≤ ν.fst := Measure.fst_mono Measure.restrict_le_self
    have : SigmaFinite μ_k := sigmaFinite_of_le_measure hle
    have hac_k : μ_k ≪ crossingRef L.schedule := (Measure.absolutelyContinuous_of_le hle).trans hν_ac
    have hreg_k : μ_k { p | p.1.1 ∉ scheduleRegSet L.scale L.schedule } = 0 :=
      le_antisymm ((hle _).trans hν_reg.le) bot_le
    have hrat_k : ∀ r : ℚ, μ_k.map (fun p : CrossingCoord L.schedule => (p.1, p.2 + (r : ℝ))) = μ_k := fun r => by
      let T : CrossingCoord L.schedule → CrossingCoord L.schedule := fun p => (p.1, p.2 + (r : ℝ))
      have hT : Measurable T := measurable_fst.prodMk (measurable_snd.add measurable_const)
      have hTx : Measurable (fun x : CrossingCoord L.schedule × LabelCode => ((x.1.1, x.1.2 + (r : ℝ)), x.2)) :=
        ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add measurable_const)).prodMk
          measurable_snd
      ext E hE
      rw [Measure.map_apply hT hE, Measure.fst_apply (hT hE), Measure.fst_apply hE,
        Measure.restrict_apply (measurable_fst (hT hE)), Measure.restrict_apply (measurable_fst hE)]
      have hpre : (Prod.fst ⁻¹' (T ⁻¹' E)) ∩ (univ ×ˢ B k) =
          (fun x : CrossingCoord L.schedule × LabelCode => ((x.1.1, x.1.2 + (r : ℝ)), x.2)) ⁻¹'
            ((Prod.fst ⁻¹' E) ∩ (univ ×ˢ B k)) := by ext ⟨⟨q, u⟩, ℓ⟩; simp [T]
      rw [hpre, ← Measure.map_apply hTx ((measurable_fst hE).inter (MeasurableSet.univ.prod (hB_m k))),
        hν_rat r]
    have hstep_k : μ_k.map (dateStepCoord L.scale L.schedule) = μ_k := by
      have hm := measurable_dateStepCoord L.scale L.schedule
      ext E hE
      rw [Measure.map_apply hm hE, Measure.fst_apply (hm hE), Measure.fst_apply hE,
        Measure.restrict_apply (measurable_fst (hm hE)), Measure.restrict_apply (measurable_fst hE)]
      have hpre : (Prod.fst ⁻¹' (dateStepCoord L.scale L.schedule ⁻¹' E)) ∩ (univ ×ˢ B k) =
          Prod.map (dateStepCoord L.scale L.schedule) id ⁻¹' ((Prod.fst ⁻¹' E) ∩ (univ ×ˢ B k)) := by
        ext ⟨p, ℓ⟩; simp
      rw [hpre, ← Measure.map_apply (hm.prodMap measurable_id) ((measurable_fst hE).inter (MeasurableSet.univ.prod (hB_m k))),
        hν_step]
    obtain ⟨φ_k, hφk_m, hφk_ae⟩ := ae_eq_of_rnDeriv_rat_inv (μ_base := orientedArea L.schedule) hac_k hrat_k
    exact ⟨φ_k, hφk_m, orientedBase_inv_of_dateStep_inv hac_k hreg_k hstep_k hφk_m hφk_ae, hφk_ae⟩
  choose φ_k hφk_m hφk_inv hφk_ae using h_each_k
  -- Step 2: apply `essential_countability_oriented_seq` to `h k q := (φ_k k q).toReal / (φ q).toReal`
  let h : ℕ → ((Fin L.schedule.period × RadianTorus) × Bool) → ℝ :=
    fun k q => (φ_k k q).toReal / (φ q).toReal
  have hh_m : ∀ k, Measurable (h k) := fun k => (hφk_m k).ennreal_toReal.div hφ_m.ennreal_toReal
  have hh_inv : ∀ k, (fun q => h k (orientedBaseMap L.scale L.schedule q)) =ᵐ[orientedArea L.schedule] h k := fun k => by
    filter_upwards [hφk_inv k, hφ_inv] with q h1 h2
    dsimp only [h]; rw [h1, h2]
  obtain ⟨S_seq, hS_cnt, hS_ae⟩ := essential_countability_oriented_seq L.scale_pos hh_m hh_inv
  -- Step 3: relate `h k p.1` to the disintegration kernel `τ := ρ.condKernel`
  let τ : Kernel (CrossingCoord L.schedule) LabelCode := ρ.condKernel
  have hρ_fst_eq : ρ.fst = ((crossingRef L.schedule).withDensity (fun p => φ p.1)).restrict (fundDomCoord L) := by
    ext E hE
    rw [Measure.fst_apply hE, ← dateLift_restrict_fundDom L hsupp,
      Measure.restrict_apply (measurable_fst hE),
      Measure.restrict_apply hE, withDensity_apply _ (hE.inter (measurableSet_fundDomCoord L))]
    have hset : ((Prod.fst : CrossingCoord L.schedule × LabelCode → CrossingCoord L.schedule) ⁻¹' E) ∩
          (fundDomCoord L ×ˢ (univ : Set LabelCode)) =
        (Prod.fst : CrossingCoord L.schedule × LabelCode → CrossingCoord L.schedule) ⁻¹' (E ∩ fundDomCoord L) := by
      ext ⟨p, ℓ⟩; simp
    rw [hset, ← Measure.fst_apply (hE.inter (measurableSet_fundDomCoord L)),
      ← Measure.withDensity_rnDeriv_eq ν.fst (crossingRef L.schedule) hν_ac,
      withDensity_apply _ (hE.inter (measurableSet_fundDomCoord L))]
    exact setLIntegral_congr_fun_ae (hE.inter (measurableSet_fundDomCoord L)) (hφ_ae.mono fun _ h _ => h)
  have hρ_le_ref : ρ.fst ≪ (crossingRef L.schedule).restrict (fundDomCoord L) := by
    intro E hE0
    obtain ⟨E', hEE', hE'_m, hE'_0⟩ := exists_measurable_superset_of_null hE0
    refine measure_mono_null hEE' ?_
    rw [Measure.restrict_apply hE'_m] at hE'_0
    rw [hρ_fst_eq, Measure.restrict_apply hE'_m, withDensity_apply _ (hE'_m.inter (measurableSet_fundDomCoord L)),
      Measure.restrict_eq_zero.mpr hE'_0, lintegral_zero_measure]
  have hτ_eq_h : ∀ᵐ p ∂ρ.fst, ∀ k : ℕ, (τ p (B k)).toReal = h k p.1 := by
    rw [ae_all_iff]
    intro k
    have hmul_ae : (fun p : CrossingCoord L.schedule => τ p (B k) * φ p.1) =ᵐ[(crossingRef L.schedule).restrict (fundDomCoord L)]
        fun p => φ_k k p.1 := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        ((Kernel.measurable_coe τ (hB_m k)).mul (hφ_m.comp measurable_fst))
        ((hφk_m k).comp measurable_fst) fun E hE _ => ?_
      have h1 : ∫⁻ p in E, τ p (B k) * φ p.1 ∂((crossingRef L.schedule).restrict (fundDomCoord L)) =
          ∫⁻ p in E, τ p (B k) ∂ρ.fst := by
        rw [hρ_fst_eq, Measure.restrict_restrict hE, Measure.restrict_restrict hE,
          restrict_withDensity (hE.inter (measurableSet_fundDomCoord L)),
          lintegral_withDensity_eq_lintegral_mul _
            (show Measurable (fun p : CrossingCoord L.schedule => φ p.1) from hφ_m.comp measurable_fst)
            (Kernel.measurable_coe τ (hB_m k))]
        congr 1; ext p; rw [mul_comm]; rfl
      rw [h1, Measure.setLIntegral_condKernel_eq_measure_prod hE (hB_m k)]
      have h2 : ρ (E ×ˢ B k) = (ν.restrict (univ ×ˢ B k)).fst (E ∩ fundDomCoord L) := by
        rw [Measure.fst_apply (hE.inter (measurableSet_fundDomCoord L)),
          Measure.restrict_apply (measurable_fst (hE.inter (measurableSet_fundDomCoord L))),
          ← dateLift_restrict_fundDom L hsupp, Measure.restrict_apply (hE.prod (hB_m k))]
        congr 1; ext ⟨p, ℓ⟩; simp; tauto
      have hle_k : (ν.restrict (univ ×ˢ B k)).fst ≤ ν.fst := Measure.fst_mono Measure.restrict_le_self
      have : SigmaFinite (ν.restrict (univ ×ˢ B k)).fst := sigmaFinite_of_le_measure hle_k
      rw [h2, ← Measure.withDensity_rnDeriv_eq (ν.restrict (univ ×ˢ B k)).fst (crossingRef L.schedule)
          ((Measure.absolutelyContinuous_of_le hle_k).trans hν_ac),
        withDensity_apply _ (hE.inter (measurableSet_fundDomCoord L)),
        Measure.restrict_restrict hE]
      exact setLIntegral_congr_fun_ae (hE.inter (measurableSet_fundDomCoord L))
        ((hφk_ae k).mono fun _ h _ => h)
    have hφ_pos_fin : ∀ᵐ p ∂ρ.fst, 0 < φ p.1 ∧ φ p.1 < ⊤ := by
      have hlt : ∀ᵐ p ∂crossingRef L.schedule, φ p.1 < ⊤ := by
        filter_upwards [Measure.rnDeriv_lt_top ν.fst (crossingRef L.schedule), hφ_ae] with p hp hEq
        rwa [← hEq]
      have hzero : ρ.fst { p | φ p.1 = 0 } = 0 := by
        have hm0 : MeasurableSet { p : CrossingCoord L.schedule | φ p.1 = 0 } :=
          measurableSet_eq_fun (hφ_m.comp measurable_fst) measurable_const
        rw [hρ_fst_eq, Measure.restrict_apply hm0, withDensity_apply _ (hm0.inter (measurableSet_fundDomCoord L))]
        refine (lintegral_eq_zero_iff (hφ_m.comp measurable_fst)).mpr ?_
        filter_upwards [ae_restrict_mem (hm0.inter (measurableSet_fundDomCoord L))] with p hp
        exact hp.1
      have hne0 : ∀ᵐ p ∂ρ.fst, φ p.1 ≠ 0 := by
        rw [ae_iff]; simpa using hzero
      filter_upwards [hac hlt, hne0] with p hlt_p hpne0
      exact ⟨pos_iff_ne_zero.mpr hpne0, hlt_p⟩
    filter_upwards [hρ_le_ref hmul_ae, hφ_pos_fin] with p hmul ⟨hpos, hlt⟩
    dsimp only [h]
    have htoR : (τ p (B k)).toReal * (φ p.1).toReal = (φ_k k p.1).toReal := by
      rw [← ENNReal.toReal_mul, hmul]
    have hφR_ne : (φ p.1).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', hlt.ne⟩
    exact (eq_div_iff hφR_ne).mpr htoR
  have hS_ae_ρ : ∀ᵐ p ∂ρ.fst, (fun k => (τ p (B k)).toReal) ∈ S_seq := by
    have h1 : ∀ᵐ p ∂crossingRef L.schedule, p.1.1 ∈ scheduleRegSet L.scale L.schedule → (fun k => h k p.1) ∈ S_seq := by
      have hnull : orientedArea L.schedule { q | q.1 ∈ scheduleRegSet L.scale L.schedule ∧ (fun k => h k q) ∉ S_seq } = 0 := by
        have h' := ae_iff.mp hS_ae
        simpa [not_imp] using h'
      rw [ae_iff]
      have hpre : { p : CrossingCoord L.schedule | ¬ (p.1.1 ∈ scheduleRegSet L.scale L.schedule → (fun k => h k p.1) ∈ S_seq) } =
          { q | q.1 ∈ scheduleRegSet L.scale L.schedule ∧ (fun k => h k q) ∉ S_seq } ×ˢ univ := by
        ext ⟨q, u⟩; simp [not_imp]
      rw [hpre, crossingRef, Measure.prod_prod, hnull, zero_mul]
    have hρ_reg : ∀ᵐ p ∂ρ.fst, p.1.1 ∈ scheduleRegSet L.scale L.schedule := by
      rw [ae_iff]
      refine measure_mono_null (fun p hp => ?_) (show ρ.fst (fundDomCoord L)ᶜ = 0 by
        rw [Measure.fst_apply (measurableSet_fundDomCoord L).compl]
        have heq : (Prod.fst : CrossingCoord L.schedule × LabelCode → CrossingCoord L.schedule) ⁻¹' (fundDomCoord L)ᶜ =
            (fundDomCoord L ×ˢ (univ : Set LabelCode))ᶜ := by
          ext ⟨p, ℓ⟩; simp
        rw [heq]; exact hsupp)
      intro hfd; exact hp hfd.1
    filter_upwards [hac h1, hρ_reg, hτ_eq_h] with p hp hreg hEq
    have : (fun k => (τ p (B k)).toReal) = fun k => h k p.1 := funext hEq
    rw [this]; exact hp hreg
  -- Step 4: enumerate `S_seq`, partition `CrossingCoord L.schedule` into pairwise-disjoint `A n`
  -- on which `τ p` is constant `= lam_n n`, and build the explicit AC disintegration kernel (`R11` L47)
  have hS_ne : S_seq.Nonempty := by
    obtain ⟨p, hp⟩ := hS_ae_ρ.exists
    exact ⟨_, hp⟩
  obtain ⟨v, hv_surj⟩ := hS_cnt.exists_eq_range hS_ne
  let Praw : ℕ → Set (CrossingCoord L.schedule) := fun n =>
    { p | ∀ k : ℕ, (τ p (B k)).toReal = v n k }
  have hPraw_m : ∀ n, MeasurableSet (Praw n) := fun n => by
    have heq : Praw n = ⋂ k : ℕ, { p | (τ p (B k)).toReal = v n k } := by ext p; simp [Praw]
    rw [heq]
    exact MeasurableSet.iInter fun k =>
      measurableSet_eq_fun (Kernel.measurable_coe τ (hB_m k)).ennreal_toReal measurable_const
  let A : ℕ → Set (CrossingCoord L.schedule) := fun n => Praw n \ ⋃ j < n, Praw j
  have hA_m : ∀ n, MeasurableSet (A n) := fun n =>
    (hPraw_m n).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ => hPraw_m j)
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij => Set.disjoint_left.mpr fun p hi hj => by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hj.2 (mem_iUnion₂.mpr ⟨i, hlt, hi.1⟩)
    · exact hi.2 (mem_iUnion₂.mpr ⟨j, hgt, hj.1⟩)
  have hA_full : ρ.fst (⋃ n : ℕ, A n)ᶜ = 0 := by
    change ρ.fst { p | ¬ p ∈ ⋃ n : ℕ, A n } = 0
    rw [← ae_iff]
    filter_upwards [hS_ae_ρ] with p hp
    rw [hv_surj] at hp
    obtain ⟨n, hn⟩ := hp
    have hex : ∃ m : ℕ, p ∈ Praw m := ⟨n, fun k => congrFun hn.symm k⟩
    let m₀ := Nat.find hex
    exact mem_iUnion.mpr ⟨m₀, Nat.find_spec hex, by
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      exact fun j hj => Nat.find_min hex hj⟩
  have h_prob_ext : ∀ (μ₁ μ₂ : Measure LabelCode), [IsProbabilityMeasure μ₁] → [IsProbabilityMeasure μ₂] →
      (∀ k : ℕ, (μ₁ (B k)).toReal = (μ₂ (B k)).toReal) → μ₁ = μ₂ := fun μ₁ μ₂ _ _ heq => by
    have hgen : (inferInstance : MeasurableSpace LabelCode) =
        MeasurableSpace.generateFrom (Set.range B) := by
      have h1 : (inferInstance : MeasurableSpace LabelCode) = MeasurableSpace.comap e inferInstance := by
        ext s; simp only [MeasurableSpace.measurableSet_comap]
        exact ⟨fun hs => ⟨e.symm ⁻¹' s, e.symm.measurable hs, by ext x; simp⟩,
          fun ⟨t, ht, hts⟩ => hts ▸ e.measurable ht⟩
      rw [h1, show (inferInstance : MeasurableSpace ℝ) = borel ℝ from BorelSpace.measurable_eq,
        Real.borel_eq_generateFrom_Iic_rat, MeasurableSpace.comap_generateFrom]
      congr 1; ext S; simp only [mem_image, mem_iUnion, mem_singleton_iff, mem_range, B]
      constructor
      · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨eqRat.symm q, by simp⟩
      · rintro ⟨k, rfl⟩; exact ⟨Iic ((eqRat k : ℚ) : ℝ), ⟨eqRat k, rfl⟩, rfl⟩
    have hpi : IsPiSystem (Set.range B) := by
      rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ _
      refine ⟨eqRat.symm (min (eqRat k₁) (eqRat k₂)), ?_⟩
      ext ℓ; simp [B, eqRat.apply_symm_apply]
    refine ext_of_generate_finite (Set.range B) hgen hpi ?_ (by simp)
    rintro _ ⟨k, rfl⟩
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp (heq k)
  have : IsProbabilityMeasure ρ.snd := ⟨by rw [Measure.snd_apply MeasurableSet.univ]; simp⟩
  have : SigmaFinite ρ.snd := inferInstance
  let lam_n : ℕ → Measure LabelCode := fun n =>
    if hne : (A n).Nonempty then τ hne.some else ρ.snd
  have hlam_prob : ∀ n, IsProbabilityMeasure (lam_n n) := fun n => by
    dsimp only [lam_n]; split_ifs <;> infer_instance
  have hlam_sf : ∀ n, SigmaFinite (lam_n n) := fun n => by
    have : IsProbabilityMeasure (lam_n n) := hlam_prob n
    infer_instance
  have hlam_eq : ∀ (n : ℕ) (p : CrossingCoord L.schedule), p ∈ A n → τ p = lam_n n := fun n p hp => by
    have hne : (A n).Nonempty := ⟨p, hp⟩
    dsimp only [lam_n]; split_ifs
    refine h_prob_ext (τ p) (τ hne.some) fun k => ?_
    rw [hp.1 k, (hne.some_mem).1 k]
  have hρ_decomp : ∀ (E : Set (CrossingCoord L.schedule)) (F : Set LabelCode),
      MeasurableSet E → MeasurableSet F →
      ρ (E ×ˢ F) = ∑' n : ℕ, ρ.fst (E ∩ A n) * lam_n n F := fun E F hE hF => by
    rw [← Measure.setLIntegral_condKernel_eq_measure_prod hE hF]
    have hA_ae : ∀ᵐ p ∂ρ.fst, p ∈ ⋃ n : ℕ, A n := by
      rw [ae_iff]; exact hA_full
    have hE_ae : (E : Set (CrossingCoord L.schedule)) =ᵐ[ρ.fst] ⋃ n : ℕ, E ∩ A n := by
      filter_upwards [hA_ae] with p hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      exact ⟨fun hpE => mem_iUnion.mpr ⟨n, hpE, hn⟩, fun h => by
        obtain ⟨_, hpE, _⟩ := mem_iUnion.mp h; exact hpE⟩
    rw [setLIntegral_congr hE_ae,
      lintegral_iUnion (fun n => hE.inter (hA_m n)) (fun i j hij => (hA_disj hij).mono inter_subset_right inter_subset_right)]
    congr 1; ext n
    have hconst : Set.EqOn (fun p => τ p F) (fun _ => lam_n n F) (E ∩ A n) := fun p hp => by
      dsimp only; rw [hlam_eq n p hp.2]
    rw [setLIntegral_congr_fun (hE.inter (hA_m n)) hconst, setLIntegral_const, mul_comm]
  have hρ_snd_decomp : ∀ F : Set LabelCode, MeasurableSet F →
      ρ.snd F = ∑' n : ℕ, ρ.fst (A n) * lam_n n F := fun F hF => by
    rw [Measure.snd_apply hF, show Prod.snd ⁻¹' F = univ ×ˢ F by ext ⟨_, _⟩; simp,
      hρ_decomp univ F MeasurableSet.univ hF]
    simp
  have hlam_ac : ∀ n : ℕ, ρ.fst (A n) ≠ 0 → lam_n n ≪ ρ.snd := fun n hw F hF0 => by
    obtain ⟨F', hFF', hF'_m, hF'_0⟩ := exists_measurable_superset_of_null hF0
    refine measure_mono_null hFF' ?_
    have hsum0 := hρ_snd_decomp F' hF'_m
    rw [hF'_0] at hsum0
    have hterm0 : ρ.fst (A n) * lam_n n F' = 0 := (ENNReal.tsum_eq_zero.mp hsum0.symm) n
    exact (mul_eq_zero.mp hterm0).resolve_left hw
  let f_n : ℕ → LabelCode → ℝ≥0∞ := fun n ℓ =>
    if ρ.fst (A n) = 0 then 0 else (lam_n n).rnDeriv ρ.snd ℓ
  have hf_m : ∀ n, Measurable (f_n n) := fun n => by
    dsimp only [f_n]; split_ifs
    · exact measurable_const
    · exact Measure.measurable_rnDeriv _ _
  let S_tot : LabelCode → ℝ≥0∞ := fun ℓ => ∑' n : ℕ, f_n n ℓ * ρ.fst (A n)
  have hStot_m : Measurable S_tot :=
    Measurable.tsum fun n => (hf_m n).mul measurable_const
  have hStot_ae : ∀ᵐ ℓ ∂ρ.snd, S_tot ℓ = 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hStot_m measurable_const fun F hF _ => ?_
    dsimp only [S_tot]
    rw [setLIntegral_const, one_mul,
      lintegral_tsum (f := fun n ℓ => f_n n ℓ * ρ.fst (A n)) (fun n => ((hf_m n).mul measurable_const).aemeasurable)]
    rw [hρ_snd_decomp F hF]
    congr 1; ext n
    rw [lintegral_mul_const _ (hf_m n), mul_comm]
    by_cases hw : ρ.fst (A n) = 0
    · simp [f_n, hw]
    · simp only [f_n, hw, ↓reduceIte]
      have : SigmaFinite (lam_n n) := hlam_sf n
      rw [← withDensity_apply _ hF, Measure.withDensity_rnDeriv_eq _ _ (hlam_ac n hw)]
  let g_n : ℕ → LabelCode → ℝ≥0∞ := fun n ℓ => if S_tot ℓ ≤ 1 then f_n n ℓ else 0
  have hg_m : ∀ n, Measurable (g_n n) := fun n =>
    Measurable.ite (measurableSet_le hStot_m measurable_const) (hf_m n) measurable_const
  let κ_exp : Kernel LabelCode (CrossingCoord L.schedule) :=
    { toFun := fun ℓ => Measure.sum fun n => (g_n n ℓ) • (ρ.fst.restrict (A n))
      measurable' := Measure.measurable_of_measurable_coe _ fun E hE => by
        have heq : (fun ℓ => (Measure.sum fun n => (g_n n ℓ) • (ρ.fst.restrict (A n))) E) =
            fun ℓ => ∑' n : ℕ, g_n n ℓ * ρ.fst (E ∩ A n) := by
          funext ℓ; rw [Measure.sum_apply _ hE]; congr 1; ext n
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hE]
        rw [heq]
        exact Measurable.tsum fun n => (hg_m n).mul measurable_const }
  have hκ_fin : IsFiniteKernel κ_exp := ⟨1, ENNReal.one_lt_top, fun ℓ => by
    change (Measure.sum fun n => (g_n n ℓ) • (ρ.fst.restrict (A n))) univ ≤ 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ n, ((g_n n ℓ) • (ρ.fst.restrict (A n))) univ = g_n n ℓ * ρ.fst (A n) := fun n => by
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    simp_rw [hterm]
    by_cases hle : S_tot ℓ ≤ 1
    · simp [g_n, hle, S_tot] at hle ⊢
    · simp [g_n, hle]⟩
  have hfst_swap : (ρ.map Prod.swap).fst = ρ.snd := Measure.fst_map_swap
  have hκ_comp : ρ.map Prod.swap = (ρ.map Prod.swap).fst ⊗ₘ κ_exp := by
    refine Measure.ext_prod fun {F E} hF hE => ?_
    rw [Measure.compProd_apply_prod hF hE, hfst_swap, Measure.map_apply measurable_swap (hF.prod hE)]
    have hpre : Prod.swap ⁻¹' (F ×ˢ E) = E ×ˢ F := by ext ⟨_, _⟩; simp
    rw [hpre, hρ_decomp E F hE hF]
    have hval : ∀ ℓ, κ_exp ℓ E = ∑' n : ℕ, g_n n ℓ * ρ.fst (E ∩ A n) := fun ℓ => by
      change (Measure.sum fun n => (g_n n ℓ) • (ρ.fst.restrict (A n))) E = _
      rw [Measure.sum_apply _ hE]; congr 1; ext n
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hE]
    simp_rw [hval]
    rw [lintegral_tsum (f := fun n ℓ => g_n n ℓ * ρ.fst (E ∩ A n)) (fun n => ((hg_m n).mul measurable_const).aemeasurable)]
    congr 1; ext n
    rw [lintegral_mul_const _ (hg_m n), mul_comm]
    have hcongr : ∫⁻ ℓ in F, g_n n ℓ ∂ρ.snd = ∫⁻ ℓ in F, f_n n ℓ ∂ρ.snd := by
      refine setLIntegral_congr_fun_ae hF ?_
      filter_upwards [hStot_ae] with ℓ h1 _
      simp [g_n, h1]
    rw [hcongr]
    by_cases hw : ρ.fst (A n) = 0
    · have hE0 : ρ.fst (E ∩ A n) = 0 := le_antisymm ((measure_mono inter_subset_right).trans hw.le) bot_le
      simp [f_n, hw, hE0]
    · simp only [f_n, hw, ↓reduceIte]
      have : SigmaFinite (lam_n n) := hlam_sf n
      rw [← withDensity_apply _ hF, Measure.withDensity_rnDeriv_eq _ _ (hlam_ac n hw)]
  have huniq := eq_condKernel_of_measure_eq_compProd (ρ := ρ.map Prod.swap) κ_exp hκ_comp
  rw [hfst_swap] at huniq
  filter_upwards [huniq] with ℓ₂ hEq
  rw [← hEq]
  intro E hE0
  obtain ⟨E', hEE', hE'_m, hE'_0⟩ := exists_measurable_superset_of_null hE0
  refine measure_mono_null hEE' ?_
  change (Measure.sum fun n => (g_n n ℓ₂) • (ρ.fst.restrict (A n))) E' = 0
  rw [Measure.sum_apply _ hE'_m]
  refine ENNReal.tsum_eq_zero.mpr fun n => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hE'_m]
  have h0 : ρ.fst (E' ∩ A n) = 0 :=
    le_antisymm ((measure_mono inter_subset_left).trans (hρ_le_ref hE'_0).le) bot_le
  rw [h0, mul_zero]

end SmallParameterStandardMap.Rigidity.R11
