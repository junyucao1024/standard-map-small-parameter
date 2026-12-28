module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c3a1_AxisAvg

@[expose] public section

/-!
# `R18` Step 8c3a3: Exact Conditional Sub-Cell Entropy Deficiency Identity (`R14` L64)

Connects the analytic entropy functional `axisEnt lam (n + d) g - axisEnt lam n g` directly to the
information-theoretic conditional entropy deficiency `d * log 2 - condFinEnt`:
1. `unifFin γ` and `klDiv_prod_unif_eq`: for any probability measure `ρ` on `X × γ` (`[Fintype γ]`),
   `InformationTheory.klDiv ρ (ρ.fst.prod (unifFin γ)) = ENNReal.ofReal (log |γ| - condFinEnt ρ)`.
2. `axisEnt_diff_eq_condFinEnt` (`R14` L64): for `0 ≤ g ≤ 1` of mass `M = ∫ g dλ > 0` and normalized
   law `μ_g = M⁻¹ • (g · λ)`,
   `axisEnt lam (n + d) g - axisEnt lam n g = M * (d * log 2 - condFinEnt ρ)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- Uniform probability measure on a nonempty finite measurable space `γ`. -/
def unifFin (γ : Type*) [Fintype γ] [MeasurableSpace γ] : Measure γ :=
  ∑ a : γ, (Fintype.card γ : ℝ≥0∞)⁻¹ • Measure.dirac a

instance isProbabilityMeasure_unifFin (γ : Type*) [Fintype γ] [Nonempty γ]
    [MeasurableSpace γ] : IsProbabilityMeasure (unifFin γ) := ⟨by
  unfold unifFin
  simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)⟩

lemma unifFin_singleton {γ : Type*} [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ] (a : γ) :
    unifFin γ {a} = (Fintype.card γ : ℝ≥0∞)⁻¹ := by
  classical
  unfold unifFin
  simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton a), Set.indicator_singleton]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Ne.symm hba]
  · intro h; exact (h (Finset.mem_univ a)).elim

lemma klDiv_unifFin_eq {γ : Type*} [Fintype γ] [Nonempty γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (ν : Measure γ) [IsProbabilityMeasure ν] :
    InformationTheory.klDiv ν (unifFin γ) =
      ENNReal.ofReal (Real.log (Fintype.card γ : ℝ) - finEnt ν) := by
  classical
  have hcard_ne0 : (Fintype.card γ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_pos : (0 : ℝ) < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hac : ν ≪ unifFin γ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    have hemp : s = ∅ := by
      ext a; simp only [mem_empty_iff_false, iff_false]; intro ha
      have hpos : (0 : ℝ≥0∞) < unifFin γ {a} := by
        rw [unifFin_singleton]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
      have hle : unifFin γ {a} ≤ unifFin γ s := measure_mono (singleton_subset_iff.mpr ha)
      rw [h0] at hle; exact absurd hle (not_le.mpr hpos)
    rw [hemp, measure_empty]
  have hrn : ∀ a : γ, ν.rnDeriv (unifFin γ) a = ν {a} * (Fintype.card γ : ℝ≥0∞) := fun a => by
    have hset := Measure.setLIntegral_rnDeriv hac {a}
    rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      unifFin_singleton] at hset
    have h1 := congrArg (fun x => x * (Fintype.card γ : ℝ≥0∞)) hset
    rw [mul_comm (Fintype.card γ : ℝ≥0∞)⁻¹, mul_assoc,
      ENNReal.inv_mul_cancel hcard_ne0 (ENNReal.natCast_ne_top _), mul_one] at h1
    exact h1
  have hdecomp : ν = ∑ a : γ, ν {a} • Measure.dirac a := by
    ext s hs
    simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    have hsum : ν s = ∑ a ∈ Finset.univ.filter (· ∈ s), ν {a} := by
      rw [← measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
        (fun x _ => measurableSet_singleton x)]
      congr 1; ext y; simp
    rw [hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ s <;> simp [Set.indicator, ha]
  have hint : Integrable (llr ν (unifFin γ)) ν := by
    rw [hdecomp]
    refine integrable_finsetSum_measure.mpr fun a _ => ?_
    exact Integrable.smul_measure (integrable_dirac (by simp)) (measure_ne_top _ _)
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  congr 1
  have hrew : ∫ x, llr ν (unifFin γ) x ∂ν =
      ∫ x, llr ν (unifFin γ) x ∂(∑ a : γ, ν {a} • Measure.dirac a) :=
    congrArg (fun μ => ∫ x, llr ν (unifFin γ) x ∂μ) hdecomp
  rw [hrew, integral_finsetSum_measure (fun a _ => Integrable.smul_measure (integrable_dirac (by simp)) (measure_ne_top _ _))]
  have hterm : ∀ a : γ, ∫ x, llr ν (unifFin γ) x ∂(ν {a} • Measure.dirac a) =
      (ν {a}).toReal * Real.log ((ν {a}).toReal / (Fintype.card γ : ℝ)⁻¹) := fun a => by
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, llr, hrn a,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, div_inv_eq_mul]
  simp_rw [hterm]
  exact (finEnt_deficiency_eq_finKL ν).symm

/-- **Exact KL divergence to `(ρ.fst × unifFin γ)` (`R14` L64)**:
for any probability measure `ρ` on `X × γ` (`[Fintype γ] [Nonempty γ]`),
`klDiv ρ (ρ.fst.prod (unifFin γ)) = ENNReal.ofReal (log |γ| - condFinEnt ρ)`. -/
lemma klDiv_prod_unif_eq {X γ : Type*} [MeasurableSpace X] [Fintype γ] [Nonempty γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (ρ : Measure (X × γ)) [IsProbabilityMeasure ρ] :
    InformationTheory.klDiv ρ (ρ.fst.prod (unifFin γ)) =
      ENNReal.ofReal (Real.log (Fintype.card γ : ℝ) - condFinEnt ρ) := by
  classical
  have _hCA : ∀ a : γ, IsProbabilityMeasure (condAtom ρ a) := isProbabilityMeasure_condAtom ρ
  let κ : Kernel γ X := Kernel.ofFunOfCountable (fun a => condAtom ρ a)
  have _hκM : IsMarkovKernel κ := ⟨fun a => by change IsProbabilityMeasure (condAtom ρ a); infer_instance⟩
  have hsw_eq : measSwap ρ = ρ.snd ⊗ₘ κ := by
    ext s hs
    rw [Measure.compProd_apply hs]
    have hdecomp : ρ.snd = ∑ a : γ, ρ.snd {a} • Measure.dirac a := by
      ext t ht
      simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ ht]
      have hsum : ρ.snd t = ∑ a ∈ Finset.univ.filter (· ∈ t), ρ.snd {a} := by
        rw [← measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
          (fun x _ => measurableSet_singleton x)]
        congr 1; ext y; simp
      rw [hsum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ t <;> simp [Set.indicator, ha]
    rw [hdecomp, lintegral_finsetSum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have hterm : ∀ a : γ, ρ.snd {a} * κ a (Prod.mk a ⁻¹' s) = measSwap ρ (({a} ×ˢ univ) ∩ s) := fun a => by
      change ρ.snd {a} * condAtom ρ a (Prod.mk a ⁻¹' s) = _
      by_cases ha : ρ.snd {a} = 0
      · rw [ha, zero_mul]
        refine (le_antisymm ?_ zero_le).symm
        calc measSwap ρ (({a} ×ˢ univ) ∩ s) ≤ measSwap ρ ({a} ×ˢ univ) := measure_mono inter_subset_left
          _ = ρ.snd {a} := by
              rw [measSwap, Measure.map_apply measurable_swap ((measurableSet_singleton a).prod MeasurableSet.univ),
                Measure.snd_apply (measurableSet_singleton a)]
              congr 1; ext ⟨x, y⟩; simp
          _ = 0 := ha
      · unfold condAtom; rw [ite_eq_right_iff.mpr (fun h => (ha h).elim), Measure.smul_apply, smul_eq_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel ha (measure_ne_top _ _), one_mul,
          Measure.fst_apply (measurable_prodMk_left hs),
          Measure.restrict_apply (measurable_fst (measurable_prodMk_left hs)),
          measSwap, Measure.map_apply measurable_swap (((measurableSet_singleton a).prod MeasurableSet.univ).inter hs)]
        congr 1; ext ⟨x, y⟩
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff, mem_univ, true_and, and_true,
          Prod.swap_prod_mk]
        constructor
        · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1⟩
        · rintro ⟨rfl, h1⟩; exact ⟨h1, rfl⟩
    simp_rw [hterm]
    rw [← measure_biUnion_finset (f := fun a => (({a} : Set γ) ×ˢ univ) ∩ s)
      (fun a _ b _ hab => Set.disjoint_left.mpr fun p hp1 hp2 => hab (hp1.1.1.symm.trans hp2.1.1))
      (fun a _ => ((measurableSet_singleton a).prod MeasurableSet.univ).inter hs)]
    congr 1; ext ⟨a, x⟩; simp
  have hkl_sw : InformationTheory.klDiv ρ (ρ.fst.prod (unifFin γ)) =
      InformationTheory.klDiv (measSwap ρ) ((unifFin γ).prod ρ.fst) := by
    have h1 := (klDiv_map_measurableEquiv ρ (ρ.fst.prod (unifFin γ)) MeasurableEquiv.prodComm).symm
    change InformationTheory.klDiv ρ (ρ.fst.prod (unifFin γ)) =
      InformationTheory.klDiv (measSwap ρ) (measSwap (ρ.fst.prod (unifFin γ))) at h1
    rwa [measSwap_prod] at h1
  have hkl_mut : InformationTheory.klDiv (measSwap ρ) (measSwap (ρ.fst.prod ρ.snd)) = mutInfo ρ :=
    klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) MeasurableEquiv.prodComm
  rw [hkl_sw, hsw_eq, ← Measure.compProd_const, klDiv_compProd_eq_add,
    klDiv_unifFin_eq ρ.snd, ← hsw_eq, Measure.compProd_const, ← measSwap_prod, hkl_mut]
  have hmut_fin : mutInfo ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mutInfo_le_finEnt ρ)
  have hdef_nn : 0 ≤ Real.log (Fintype.card γ : ℝ) - finEnt ρ.snd := sub_nonneg.mpr (finEnt_le_log_card ρ.snd)
  rw [← ENNReal.ofReal_toReal hmut_fin, ← ENNReal.ofReal_add hdef_nn ENNReal.toReal_nonneg]
  congr 1; unfold condFinEnt; ring

/-- **Exact conditional sub-cell entropy deficiency identity (`R14` L64)**:
for `0 ≤ g ≤ 1` measurable on `lam = rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens` with positive mass
`M = ∫ p, g p ∂lam > 0`, the normalized law `μ_g = M⁻¹ • (g · lam)` satisfies
`axisEnt lam (n + d) g - axisEnt lam n g = M * (d * log 2 - condFinEnt ρ)`
where `ρ = μ_g.map (fun p => ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1))`. -/
theorem axisEnt_diff_eq_condFinEnt {Y_lo Y_hi W_lo W_hi : ℤ} {c_dens : ℝ} (hc : 0 < c_dens)
    (n d : ℕ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1)
    (hM_pos : 0 < ∫ p, g p ∂(rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens)) :
    let lam := rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens
    let M := ∫ p, g p ∂lam
    let μ_g : Measure (ℝ × ℝ) := (ENNReal.ofReal M)⁻¹ • lam.withDensity (fun p => ENNReal.ofReal (g p))
    let ρ : Measure ((ℤ × ℝ) × Fin (2 ^ d)) :=
      μ_g.map (fun p => ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1))
    axisEnt lam (n + d) g - axisEnt lam n g = M * ((d : ℝ) * Real.log 2 - condFinEnt ρ) := by
  intro lam M μ_g ρ
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2nd : (0 : ℝ) < (2 : ℝ) ^ (n + d) := by positivity
  have hint_g : Integrable g lam :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 p)]; exact hg1 p)
  have hwd_univ : lam.withDensity (fun p => ENNReal.ofReal (g p)) univ = ENNReal.ofReal M := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hg0)]
  have _hμgP : IsProbabilityMeasure μ_g := ⟨by
    dsimp only [μ_g]
    rw [Measure.smul_apply, smul_eq_mul, hwd_univ,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top]⟩
  have hm_map : Measurable fun p : ℝ × ℝ => ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1) :=
    (((measurable_dyadicFloor n).comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_dyadicFloorSub n d).comp measurable_fst)
  have _hρP : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hm_map MeasurableSet.univ]; exact measure_univ⟩
  -- Define explicit cell average functions `A_n(k, w)` and `A_{n+d}(k, w, j)`
  let A_coarse : ℤ → ℝ → ℝ := fun k w => (2 : ℝ) ^ n * ∫ t in axisDyadicIco n k, g (t, w)
  let A_fine : ℤ → ℝ → Fin (2 ^ d) → ℝ := fun k w j =>
    (2 : ℝ) ^ (n + d) * ∫ t in axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)), g (t, w)
  have hAc_m : ∀ k, Measurable (A_coarse k) := fun k =>
    measurable_const.mul
      ((hg.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (axisDyadicIco n k))).measurable
  have hAf_m : ∀ k j, Measurable (fun w => A_fine k w j) := fun k j =>
    measurable_const.mul
      ((hg.comp measurable_swap).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ))))).measurable
  have hAc_bd : ∀ k w, 0 ≤ A_coarse k w ∧ A_coarse k w ≤ 1 := fun k w => by
    have _hFk : IsFiniteMeasure (volume.restrict (axisDyadicIco n k)) :=
      ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
    have hint : Integrable (fun t => g (t, w)) (volume.restrict (axisDyadicIco n k)) :=
      Integrable.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)
    refine ⟨mul_nonneg h2n.le (integral_nonneg fun t => hg0 _), ?_⟩
    calc A_coarse k w ≤ (2 : ℝ) ^ n * ∫ _t in axisDyadicIco n k, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (integral_mono hint (integrable_const 1) fun t => hg1 _) h2n.le
      _ = 1 := by simp [Measure.real, axisDyadicIco_vol]
  have hAf_bd : ∀ k w j, 0 ≤ A_fine k w j ∧ A_fine k w j ≤ 1 := fun k w j => by
    have _hFk : IsFiniteMeasure (volume.restrict (axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)))) :=
      ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
    have hint : Integrable (fun t => g (t, w)) (volume.restrict (axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)))) :=
      Integrable.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)
    refine ⟨mul_nonneg h2nd.le (integral_nonneg fun t => hg0 _), ?_⟩
    calc A_fine k w j ≤ (2 : ℝ) ^ (n + d) * ∫ _t in axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (integral_mono hint (integrable_const 1) fun t => hg1 _) h2nd.le
      _ = 1 := by simp [Measure.real, axisDyadicIco_vol]
  have hAf_le_Ac : ∀ k w j, A_fine k w j ≤ (2 : ℝ) ^ d * A_coarse k w := fun k w j => by
    have havg := axisAvg_eq_subcell_avg (n := n) (d := d) hg hg0 hg1 k w
    have hsum : ∑ i : Fin (2 ^ d), A_fine k w i = (2 : ℝ) ^ d * A_coarse k w := by
      dsimp only [A_fine, A_coarse]
      rw [havg, ← mul_assoc, mul_inv_cancel₀ h2d.ne', one_mul]
    rw [← hsum]
    exact Finset.single_le_sum (f := fun i => A_fine k w i) (fun i _ => (hAf_bd k w i).1) (Finset.mem_univ j)
  -- Explicit Radon-Nikodym density `f_rn ((k, w), j) = ENNReal.ofReal (A_fine k w j / A_coarse k w)`
  let f_real : (ℤ × ℝ) × Fin (2 ^ d) → ℝ := fun x => A_fine x.1.1 x.1.2 x.2 / A_coarse x.1.1 x.1.2
  have hf_real_m : Measurable f_real := by
    have hm_num : Measurable fun x : (ℤ × ℝ) × Fin (2 ^ d) => A_fine x.1.1 x.1.2 x.2 := by
      intro s hs
      have heq : (fun x : (ℤ × ℝ) × Fin (2 ^ d) => A_fine x.1.1 x.1.2 x.2) ⁻¹' s =
          ⋃ k : ℤ, ⋃ j : Fin (2 ^ d), (({k} : Set ℤ) ×ˢ ((fun w => A_fine k w j) ⁻¹' s)) ×ˢ ({j} : Set (Fin (2 ^ d))) := by
        ext ⟨⟨k, w⟩, j⟩; simp
      rw [heq]
      exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j =>
        ((measurableSet_singleton k).prod (hAf_m k j hs)).prod (measurableSet_singleton j)
    have hm_den : Measurable fun x : (ℤ × ℝ) × Fin (2 ^ d) => A_coarse x.1.1 x.1.2 := by
      intro s hs
      have heq : (fun x : (ℤ × ℝ) × Fin (2 ^ d) => A_coarse x.1.1 x.1.2) ⁻¹' s =
          (⋃ k : ℤ, ({k} : Set ℤ) ×ˢ (A_coarse k ⁻¹' s)) ×ˢ (univ : Set (Fin (2 ^ d))) := by
        ext ⟨⟨k, w⟩, j⟩; simp
      rw [heq]
      exact (MeasurableSet.iUnion fun k => (measurableSet_singleton k).prod (hAc_m k hs)).prod MeasurableSet.univ
    exact hm_num.div hm_den
  let f_rn : (ℤ × ℝ) × Fin (2 ^ d) → ℝ≥0∞ := fun x => ENNReal.ofReal (f_real x)
  have hf_rn_m : Measurable f_rn := ENNReal.measurable_ofReal.comp hf_real_m
  -- Compute `ρ` and `ρ.fst` on measurable sets via Fubini on `rectAreaMeas`
  have hρ_apply : ∀ s : Set ((ℤ × ℝ) × Fin (2 ^ d)), MeasurableSet s →
      ρ s = (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal c_dens * ENNReal.ofReal (((2 : ℝ) ^ (n + d))⁻¹) *
        ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)), ∑ j : Fin (2 ^ d),
          ∫⁻ w in Ico (W_lo : ℝ) (W_hi : ℝ),
            s.indicator (fun x => ENNReal.ofReal (A_fine x.1.1 x.1.2 x.2)) ((k, w), j) := fun s hs => by
    rw [Measure.map_apply hm_map hs]
    dsimp only [μ_g]
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ (hm_map hs),
      ← lintegral_indicator (hm_map hs)]
    unfold lam rectAreaMeas
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
    have hprod_ind : ∫⁻ p, (((fun p : ℝ × ℝ => ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1)) ⁻¹' s).indicator
        (fun p => ENNReal.ofReal (g p)) p) ∂((volume.restrict (Ico (Y_lo : ℝ) (Y_hi : ℝ))).prod
          (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ)))) =
        ENNReal.ofReal (((2 : ℝ) ^ (n + d))⁻¹) *
          ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)), ∑ j : Fin (2 ^ d),
            ∫⁻ w in Ico (W_lo : ℝ) (W_hi : ℝ),
              s.indicator (fun x => ENNReal.ofReal (A_fine x.1.1 x.1.2 x.2)) ((k, w), j) := by
      have hm_ind : Measurable (((fun p : ℝ × ℝ => ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1)) ⁻¹' s).indicator
          (fun p => ENNReal.ofReal (g p))) := (ENNReal.measurable_ofReal.comp hg).indicator (hm_map hs)
      rw [lintegral_prod_symm _ hm_ind.aemeasurable]
      have hpart : Ico (Y_lo : ℝ) (Y_hi : ℝ) =
          ⋃ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
            ⋃ j ∈ (Finset.univ : Finset (Fin (2 ^ d))),
              axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)) := by
        ext y; simp only [mem_Ico, mem_iUnion, Finset.mem_Ico, Finset.mem_univ, iUnion_true, ← dyadicFloor_eq_iff]
        constructor
        · rintro ⟨hy1, hy2⟩
          refine ⟨dyadicFloor n y, ⟨Int.le_floor.mpr (by push_cast; nlinarith), Int.floor_lt.mpr (by push_cast; nlinarith)⟩,
            dyadicFloorSub n d y, dyadicFloor_add_eq n d y⟩
        · rintro ⟨k, ⟨hk1, hk2⟩, j, hj⟩
          have hlo : (((2 ^ d : ℤ) * k : ℤ) : ℝ) ≤ (2 : ℝ) ^ (n + d) * y := by
            have h1 : (((2 ^ d : ℤ) * k + (j.val : ℤ) : ℤ) : ℝ) ≤ (2 : ℝ) ^ (n + d) * y := by
              rw [← hj]; exact Int.floor_le _
            push_cast at h1 ⊢; linarith [Nat.cast_nonneg (α := ℝ) j.val]
          have hhi : (2 : ℝ) ^ (n + d) * y < (((2 ^ d : ℤ) * k + (2 ^ d : ℤ) : ℤ) : ℝ) := by
            have h1 : (2 : ℝ) ^ (n + d) * y < (((2 ^ d : ℤ) * k + (j.val : ℤ) : ℤ) : ℝ) + 1 := by
              rw [← hj]; exact Int.lt_floor_add_one _
            have hjlt : (j.val : ℝ) + 1 ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.succ_le_of_lt j.isLt
            push_cast at h1 ⊢; linarith
          have hk1R : (Y_lo : ℝ) * (2 : ℝ) ^ n ≤ (k : ℝ) := by exact_mod_cast hk1
          have hk2R : (k : ℝ) + 1 ≤ (Y_hi : ℝ) * (2 : ℝ) ^ n := by exact_mod_cast Int.add_one_le_of_lt hk2
          push_cast at hlo hhi; rw [pow_add] at hlo hhi
          have h1 := mul_le_mul_of_nonneg_left hk1R h2d.le
          have h2 := mul_le_mul_of_nonneg_left hk2R h2d.le
          have hprod : 0 < (2 : ℝ) ^ n * (2 : ℝ) ^ d := mul_pos h2n h2d
          constructor <;> nlinarith
      have hslice : ∀ w : ℝ, ∫⁻ y in Ico (Y_lo : ℝ) (Y_hi : ℝ),
          (((fun p : ℝ × ℝ => ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1)) ⁻¹' s).indicator
            (fun p => ENNReal.ofReal (g p)) (y, w)) =
          ENNReal.ofReal (((2 : ℝ) ^ (n + d))⁻¹) *
            ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)), ∑ j : Fin (2 ^ d),
              s.indicator (fun x => ENNReal.ofReal (A_fine x.1.1 x.1.2 x.2)) ((k, w), j) := fun w => by
        rw [hpart, lintegral_biUnion_finset _ (fun k _ => Finset.measurableSet_biUnion _ fun j _ =>
            measurableSet_axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)))]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [lintegral_biUnion_finset _ (fun j _ => measurableSet_axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ))),
            Finset.mul_sum]
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hcell_val : ∀ y ∈ axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)),
                dyadicFloor n y = k ∧ dyadicFloorSub n d y = j := fun y hy => by
              rw [← dyadicFloor_eq_iff] at hy
              have hlo : (((2 ^ d : ℤ) * k : ℤ) : ℝ) ≤ (2 : ℝ) ^ (n + d) * y := by
                have h1 : (((2 ^ d : ℤ) * k + (j.val : ℤ) : ℤ) : ℝ) ≤ (2 : ℝ) ^ (n + d) * y := by
                  rw [← hy]; exact Int.floor_le _
                push_cast at h1 ⊢; linarith [Nat.cast_nonneg (α := ℝ) j.val]
              have hhi : (2 : ℝ) ^ (n + d) * y < (((2 ^ d : ℤ) * k + (2 ^ d : ℤ) : ℤ) : ℝ) := by
                have h1 : (2 : ℝ) ^ (n + d) * y < (((2 ^ d : ℤ) * k + (j.val : ℤ) : ℤ) : ℝ) + 1 := by
                  rw [← hy]; exact Int.lt_floor_add_one _
                have hjlt : (j.val : ℝ) + 1 ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.succ_le_of_lt j.isLt
                push_cast at h1 ⊢; linarith
              have hk_eq : dyadicFloor n y = k := by
                rw [dyadicFloor, Int.floor_eq_iff]; push_cast at hlo hhi; rw [pow_add] at hlo hhi
                constructor <;> nlinarith
              refine ⟨hk_eq, ?_⟩
              have hadd := dyadicFloor_add_eq n d y
              rw [hy, hk_eq] at hadd
              have hj_eq : (j.val : ℤ) = ((dyadicFloorSub n d y).val : ℤ) := by linarith
              exact (Fin.ext (Int.ofNat.inj hj_eq)).symm
            by_cases hmem : ((k, w), j) ∈ s
            · rw [Set.indicator_of_mem hmem]
              have hcongr : ∫⁻ y in axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)),
                  (((fun p : ℝ × ℝ => ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1)) ⁻¹' s).indicator
                    (fun p => ENNReal.ofReal (g p)) (y, w)) =
                  ∫⁻ y in axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)), ENNReal.ofReal (g (y, w)) := by
                refine setLIntegral_congr_fun (measurableSet_axisDyadicIco _ _) fun y hy => ?_
                have ⟨h1, h2⟩ := hcell_val y hy
                exact Set.indicator_of_mem (show (y, w) ∈ (fun p : ℝ × ℝ =>
                  ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1)) ⁻¹' s by simp [h1, h2, hmem]) _
              rw [hcongr]
              have _hFk : IsFiniteMeasure (volume.restrict (axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)))) :=
                ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
              have hint_g' : Integrable (fun y => g (y, w)) (volume.restrict (axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)))) :=
                Integrable.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
                  (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)
              rw [← ofReal_integral_eq_lintegral_ofReal hint_g' (ae_of_all _ fun t => hg0 _),
                ← ENNReal.ofReal_mul (inv_nonneg.mpr h2nd.le)]
              congr 1; dsimp only [A_fine]; field_simp [h2nd.ne']
            · rw [Set.indicator_of_notMem hmem, mul_zero]
              refine (setLIntegral_eq_zero (measurableSet_axisDyadicIco _ _) (fun y hy => ?_))
              have ⟨h1, h2⟩ := hcell_val y hy
              exact Set.indicator_of_notMem (show (y, w) ∉ (fun p : ℝ × ℝ =>
                ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1)) ⁻¹' s by simp [h1, h2, hmem]) _
          · intro j₁ _ j₂ _ hne
            refine Set.disjoint_left.mpr fun t ht1 ht2 => hne ?_
            rw [← dyadicFloor_eq_iff] at ht1 ht2
            have heq : (2 ^ d : ℤ) * k + (j₁.val : ℤ) = (2 ^ d : ℤ) * k + (j₂.val : ℤ) := ht1.symm.trans ht2
            have hj_eq : (j₁.val : ℤ) = (j₂.val : ℤ) := by linarith
            exact Fin.ext (Int.ofNat.inj hj_eq)
        · intro k₁ _ k₂ _ hne
          refine Set.disjoint_left.mpr fun t ht1 ht2 => hne ?_
          simp only [mem_iUnion, Finset.mem_univ, iUnion_true, ← dyadicFloor_eq_iff] at ht1 ht2
          rcases ht1 with ⟨j₁, h1⟩; rcases ht2 with ⟨j₂, h2⟩
          have heq : (2 ^ d : ℤ) * k₁ + (j₁.val : ℤ) = (2 ^ d : ℤ) * k₂ + (j₂.val : ℤ) := h1.symm.trans h2
          have h2d_pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
          have hj1 : (j₁.val : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast j₁.isLt
          have hj2 : (j₂.val : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast j₂.isLt
          nlinarith
      simp_rw [hslice]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      rw [lintegral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => lintegral_finsetSum _ fun j _ => ?_
        have hm_j : Measurable fun w : ℝ => ((k, w), j) := (measurable_const.prodMk measurable_id).prodMk measurable_const
        exact (ENNReal.measurable_ofReal.comp (hAf_m k j)).indicator (hm_j hs)
      · intro k _
        refine Finset.measurable_sum _ fun j _ => ?_
        have hm_j : Measurable fun w : ℝ => ((k, w), j) := (measurable_const.prodMk measurable_id).prodMk measurable_const
        exact (ENNReal.measurable_ofReal.comp (hAf_m k j)).indicator (hm_j hs)
    rw [hprod_ind, ← mul_assoc]
  -- Explicit representation of `ρ.fst` as a finite sum over dyadic cells `k`
  let ν_fst : Measure (ℤ × ℝ) :=
    ((ENNReal.ofReal M)⁻¹ * ENNReal.ofReal c_dens * ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹)) •
      ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
        (Measure.dirac k).prod ((volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))).withDensity
          (fun w => ENNReal.ofReal (A_coarse k w)))
  have hρfst_eq : ρ.fst = ν_fst := by
    have hfst_apply : ∀ t : Set (ℤ × ℝ), MeasurableSet t →
        ρ.fst t = (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal c_dens * ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) *
          ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
            ∫⁻ w in Ico (W_lo : ℝ) (W_hi : ℝ), t.indicator (fun z => ENNReal.ofReal (A_coarse z.1 z.2)) (k, w) := fun t ht => by
      rw [Measure.fst_apply ht, hρ_apply _ (measurable_fst ht)]
      have hsum_j : ∀ k w, ∑ j : Fin (2 ^ d),
          (Prod.fst ⁻¹' t).indicator (fun x : (ℤ × ℝ) × Fin (2 ^ d) => ENNReal.ofReal (A_fine x.1.1 x.1.2 x.2)) ((k, w), j) =
          ENNReal.ofReal ((2 : ℝ) ^ d) * t.indicator (fun z => ENNReal.ofReal (A_coarse z.1 z.2)) (k, w) := fun k w => by
        by_cases hkw : (k, w) ∈ t
        · simp only [Set.indicator_of_mem (show ((k, w), _) ∈ Prod.fst ⁻¹' t from hkw), Set.indicator_of_mem hkw]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (hAf_bd k w j).1), ← ENNReal.ofReal_mul h2d.le]
          congr 1
          have havg := axisAvg_eq_subcell_avg (n := n) (d := d) hg hg0 hg1 k w
          dsimp only [A_fine, A_coarse]
          rw [havg, ← mul_assoc, mul_inv_cancel₀ h2d.ne', one_mul]
        · simp only [Set.indicator_of_notMem (show ((k, w), _) ∉ Prod.fst ⁻¹' t from hkw),
            Set.indicator_of_notMem hkw, Finset.sum_const_zero, mul_zero]
      have hswap : ∀ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
          ∑ j : Fin (2 ^ d), ∫⁻ w in Ico (W_lo : ℝ) (W_hi : ℝ),
            (Prod.fst ⁻¹' t).indicator (fun x : (ℤ × ℝ) × Fin (2 ^ d) => ENNReal.ofReal (A_fine x.1.1 x.1.2 x.2)) ((k, w), j) =
          ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ w in Ico (W_lo : ℝ) (W_hi : ℝ),
            t.indicator (fun z => ENNReal.ofReal (A_coarse z.1 z.2)) (k, w) := fun k _ => by
        rw [← lintegral_finsetSum _ fun j _ => by
          have hm_j : Measurable fun w : ℝ => ((k, w), j) := (measurable_const.prodMk measurable_id).prodMk measurable_const
          exact (ENNReal.measurable_ofReal.comp (hAf_m k j)).indicator (hm_j (measurable_fst ht))]
        simp_rw [hsum_j, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum, ← mul_assoc]
      congr 1
      rw [mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h2nd.le)]
      congr 2; rw [pow_add, mul_inv]; field_simp [h2d.ne']
    ext t ht; rw [hfst_apply t ht]
    dsimp only [ν_fst]
    rw [Measure.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Measure.prod_apply ht, lintegral_dirac, withDensity_apply _ (measurable_prodMk_left ht),
      ← lintegral_indicator (measurable_prodMk_left ht)]
    refine lintegral_congr fun w => ?_
    by_cases hkw : (k, w) ∈ t <;> simp [Set.indicator, hkw]
  -- Check `(ρ.fst.prod (unifFin (Fin (2^d)))).withDensity f_rn = ρ`!
  have hwd_eq : (ρ.fst.prod (unifFin (Fin (2 ^ d)))).withDensity f_rn = ρ := by
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, hρ_apply s hs]
    have hprod_sum : ∀ F : (ℤ × ℝ) × Fin (2 ^ d) → ℝ≥0∞, Measurable F →
        ∫⁻ x, F x ∂(ρ.fst.prod (unifFin (Fin (2 ^ d)))) =
          ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : Fin (2 ^ d), ∫⁻ z, F (z, j) ∂ρ.fst := fun F hF => by
      rw [lintegral_prod _ hF.aemeasurable]
      have hunif : ∀ z : ℤ × ℝ, ∫⁻ j, F (z, j) ∂(unifFin (Fin (2 ^ d))) =
          ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : Fin (2 ^ d), F (z, j) := fun z => by
        unfold unifFin
        rw [lintegral_finsetSum_measure]
        simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Fintype.card_fin, ← Finset.mul_sum]
      simp_rw [hunif]
      have hm_j : ∀ j : Fin (2 ^ d), Measurable fun z : ℤ × ℝ => F (z, j) := fun j =>
        hF.comp (measurable_id.prodMk measurable_const)
      have hm_sum : Measurable fun z : ℤ × ℝ => ∑ j : Fin (2 ^ d), F (z, j) :=
        Finset.measurable_sum _ fun j _ => hm_j j
      rw [lintegral_const_mul _ hm_sum, lintegral_finsetSum _ fun j _ => hm_j j]
    rw [hprod_sum _ (hf_rn_m.indicator hs)]
    have hfst_lint : ∀ G : ℤ × ℝ → ℝ≥0∞, Measurable G →
        ∫⁻ z, G z ∂ρ.fst = (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal c_dens * ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) *
          ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
            ∫⁻ w in Ico (W_lo : ℝ) (W_hi : ℝ), G (k, w) * ENNReal.ofReal (A_coarse k w) := fun G hG => by
      rw [hρfst_eq]; dsimp only [ν_fst]
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [lintegral_prod _ hG.aemeasurable, lintegral_dirac,
        lintegral_withDensity_eq_lintegral_mul _ (f := fun w => ENNReal.ofReal (A_coarse k w))
          (g := fun w => G (k, w)) (ENNReal.measurable_ofReal.comp (hAc_m k))
          (hG.comp (measurable_const.prodMk measurable_id))]
      exact lintegral_congr fun w => mul_comm _ _
    simp_rw [fun j => hfst_lint (fun z => s.indicator f_rn (z, j))
      ((hf_rn_m.indicator hs).comp (measurable_id.prodMk measurable_const))]
    rw [← Finset.mul_sum, ← mul_assoc, Finset.sum_comm]
    have hcoeff : ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹ * ((ENNReal.ofReal M)⁻¹ * ENNReal.ofReal c_dens * ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹)) =
        (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal c_dens * ENNReal.ofReal (((2 : ℝ) ^ (n + d))⁻¹) := by
      have h1 : ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ d)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos h2d]; simp
      rw [h1, mul_comm (ENNReal.ofReal (((2 : ℝ) ^ d)⁻¹)), mul_assoc, mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr h2n.le), pow_add, mul_inv, ← mul_assoc]
    rw [hcoeff]; congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => lintegral_congr fun w => ?_
    by_cases hmem : ((k, w), j) ∈ s
    · simp only [Set.indicator_of_mem hmem, f_rn, f_real]
      rw [← ENNReal.ofReal_mul (div_nonneg (hAf_bd k w j).1 (hAc_bd k w).1)]
      congr 1
      rcases eq_or_lt_of_le (hAc_bd k w).1 with h0 | hpos
      · have hle := hAf_le_Ac k w j; rw [← h0, mul_zero] at hle
        have hAf0 : A_fine k w j = 0 := le_antisymm hle (hAf_bd k w j).1
        rw [← h0, hAf0]; simp
      · exact div_mul_cancel₀ _ hpos.ne'
    · simp [Set.indicator_of_notMem hmem]
  -- Compute `klDiv ρ (ρ.fst.prod (unifFin (Fin (2^d))))` using `hwd_eq` and equate with `klDiv_prod_unif_eq`
  set π := ρ.fst.prod (unifFin (Fin (2 ^ d)))
  have hac : ρ ≪ π := by rw [← hwd_eq]; exact withDensity_absolutelyContinuous π f_rn
  have hrn_ae : ρ.rnDeriv π =ᵐ[π] f_rn := by rw [← hwd_eq]; exact Measure.rnDeriv_withDensity π hf_rn_m
  have hρ_rn_ae : ρ.rnDeriv π =ᵐ[ρ] f_rn := hac hrn_ae
  have hf_real_nn : ∀ x, 0 ≤ f_real x := fun x => div_nonneg (hAf_bd x.1.1 x.1.2 x.2).1 (hAc_bd x.1.1 x.1.2).1
  have hf_le_2d : ∀ x, f_real x ≤ (2 : ℝ) ^ d := fun x => by
    dsimp only [f_real]
    rcases eq_or_lt_of_le (hAc_bd x.1.1 x.1.2).1 with h0 | hpos
    · rw [← h0, div_zero]; exact h2d.le
    · rw [div_le_iff₀ hpos]; exact hAf_le_Ac x.1.1 x.1.2 x.2
  have hfl_bdd : ∀ x, |f_real x * Real.log (f_real x)| ≤ max 1 ((2 : ℝ) ^ d * Real.log ((2 : ℝ) ^ d)) := fun x => by
    by_cases h1 : f_real x ≤ 1
    · exact (mul_log_abs_le_one (hf_real_nn x) h1).trans (le_max_left _ _)
    · push Not at h1
      have hlog_nn : 0 ≤ Real.log (f_real x) := Real.log_nonneg h1.le
      rw [abs_of_nonneg (mul_nonneg (hf_real_nn x) hlog_nn)]
      exact (mul_le_mul (hf_le_2d x) (Real.log_le_log (by linarith) (hf_le_2d x)) hlog_nn h2d.le).trans
        (le_max_right _ _)
  have hkl_int : Integrable (llr ρ π) ρ := by
    have hfl_int : Integrable (fun x => Real.log (f_real x)) (π.withDensity f_rn) := by
      refine ⟨(Real.measurable_log.comp hf_real_m).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul _ (g := fun x => ‖Real.log (f_real x)‖ₑ) hf_rn_m
        (Real.measurable_log.comp hf_real_m).enorm]
      calc ∫⁻ x, f_rn x * ‖Real.log (f_real x)‖ₑ ∂π
          ≤ ∫⁻ _x, ENNReal.ofReal (max 1 ((2 : ℝ) ^ d * Real.log ((2 : ℝ) ^ d))) ∂π := by
            refine lintegral_mono fun x => ?_
            rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (hf_real_nn x),
              ← abs_of_nonneg (hf_real_nn x), ← abs_mul, abs_of_nonneg (hf_real_nn x)]
            exact ENNReal.ofReal_le_ofReal (hfl_bdd x)
        _ = ENNReal.ofReal (max 1 ((2 : ℝ) ^ d * Real.log ((2 : ℝ) ^ d))) := by simp
        _ < ⊤ := ENNReal.ofReal_lt_top
    rw [hwd_eq] at hfl_int
    exact hfl_int.congr (hρ_rn_ae.mono fun x hx => by
      dsimp only [llr]; rw [hx, ENNReal.toReal_ofReal (hf_real_nn x)])
  have h1 := klDiv_prod_unif_eq ρ
  have hcard_log : Real.log (Fintype.card (Fin (2 ^ d)) : ℝ) = (d : ℝ) * Real.log 2 := by
    simp [Real.log_pow]
  rw [hcard_log] at h1
  -- Evaluate `∫ x, llr ρ π x ∂ρ = M⁻¹ * (axisEnt lam (n + d) g - axisEnt lam n g)`
  have hkl_val : InformationTheory.klDiv ρ π =
      ENNReal.ofReal (M⁻¹ * (axisEnt lam (n + d) g - axisEnt lam n g)) := by
    rw [InformationTheory.klDiv_of_ac_of_integrable hac hkl_int]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
    congr 1
    rw [integral_congr_ae (hρ_rn_ae.mono fun x hx => by unfold llr; rw [hx])]
    rw [← hwd_eq, integral_withDensity_eq_integral_toReal_smul hf_rn_m
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    have hrew_int : (fun x => (f_rn x).toReal • Real.log (f_rn x).toReal) =
        fun x => f_real x * Real.log (f_real x) := by
      funext x; simp only [f_rn, smul_eq_mul, ENNReal.toReal_ofReal (hf_real_nn x)]
    rw [hrew_int]
    let B : ℝ := max 1 ((2 : ℝ) ^ d * Real.log ((2 : ℝ) ^ d))
    let F : (ℤ × ℝ) × Fin (2 ^ d) → ℝ := fun x => f_real x * Real.log (f_real x)
    have hF_m : Measurable F := hf_real_m.mul (Real.measurable_log.comp hf_real_m)
    have hF_int : Integrable F π :=
      Integrable.of_bound hF_m.aestronglyMeasurable B (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hfl_bdd x)
    rw [MeasureTheory.integral_prod F hF_int]
    have hin_j : ∀ z : ℤ × ℝ, ∫ j, F (z, j) ∂(unifFin (Fin (2 ^ d))) =
        ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (2 ^ d), F (z, j) := fun z => by
      unfold unifFin
      have hinv_ne : ((Fintype.card (Fin (2 ^ d)) : ℝ≥0∞))⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (by rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (by positivity))
      rw [integral_finsetSum_measure fun j _ =>
        (integrable_dirac (by simp)).smul_measure hinv_ne]
      simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    simp_rw [hin_j]
    rw [integral_const_mul, hρfst_eq]
    dsimp only [ν_fst]
    have hcoeff_toReal :
        (((ENNReal.ofReal M)⁻¹ * ENNReal.ofReal c_dens * ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹))).toReal =
          M⁻¹ * c_dens * ((2 : ℝ) ^ n)⁻¹ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal hM_pos.le, ENNReal.toReal_ofReal hc.le,
        ENNReal.toReal_ofReal (inv_nonneg.mpr h2n.le)]
    rw [integral_smul_measure, smul_eq_mul, hcoeff_toReal]
    have _hFw : IsFiniteMeasure (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
    have hFsum_m : Measurable (fun z : ℤ × ℝ => ∑ j : Fin (2 ^ d), F (z, j)) :=
      Finset.measurable_sum _ fun j _ => hF_m.comp (measurable_id.prodMk measurable_const)
    have hFsum_bdd : ∀ z : ℤ × ℝ, ‖∑ j : Fin (2 ^ d), F (z, j)‖ ≤ (2 : ℝ) ^ d * B := fun z =>
      (norm_sum_le _ _).trans <| by
        calc ∑ j : Fin (2 ^ d), ‖F (z, j)‖ ≤ ∑ _j : Fin (2 ^ d), B :=
              Finset.sum_le_sum fun j _ => by rw [Real.norm_eq_abs]; exact hfl_bdd (z, j)
          _ = (2 : ℝ) ^ d * B := by simp
    have h_k_int : ∀ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
        Integrable (fun z : ℤ × ℝ => ∑ j : Fin (2 ^ d), F (z, j))
          ((Measure.dirac k).prod ((volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))).withDensity
            (fun w => ENNReal.ofReal (A_coarse k w)))) := fun k _ => by
      have _hFwk : IsFiniteMeasure ((volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))).withDensity
          (fun w => ENNReal.ofReal (A_coarse k w))) := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        calc ∫⁻ w in Ico (W_lo : ℝ) (W_hi : ℝ), ENNReal.ofReal (A_coarse k w)
            ≤ ∫⁻ _w in Ico (W_lo : ℝ) (W_hi : ℝ), 1 :=
              lintegral_mono fun w => by simpa using ENNReal.ofReal_le_ofReal (hAc_bd k w).2
          _ < ⊤ := by simp
      exact Integrable.of_bound hFsum_m.aestronglyMeasurable ((2 : ℝ) ^ d * B) (ae_of_all _ hFsum_bdd)
    rw [integral_finsetSum_measure h_k_int]
    have hterm_k : ∀ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
        ∫ z, (∑ j : Fin (2 ^ d), F (z, j)) ∂((Measure.dirac k).prod
          ((volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))).withDensity (fun w => ENNReal.ofReal (A_coarse k w)))) =
        (∑ j : Fin (2 ^ d), ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), A_fine k w j * Real.log (A_fine k w j)) -
          (2 : ℝ) ^ d * ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), A_coarse k w * Real.log (A_coarse k w) := fun k hk => by
      have _hFwk : IsFiniteMeasure ((volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))).withDensity
          (fun w => ENNReal.ofReal (A_coarse k w))) := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        calc ∫⁻ w in Ico (W_lo : ℝ) (W_hi : ℝ), ENNReal.ofReal (A_coarse k w)
            ≤ ∫⁻ _w in Ico (W_lo : ℝ) (W_hi : ℝ), 1 :=
              lintegral_mono fun w => by simpa using ENNReal.ofReal_le_ofReal (hAc_bd k w).2
          _ < ⊤ := by simp
      rw [MeasureTheory.integral_prod _ (h_k_int k hk), integral_dirac,
        integral_withDensity_eq_integral_toReal_smul (f := fun w => ENNReal.ofReal (A_coarse k w))
          (ENNReal.measurable_ofReal.comp (hAc_m k)) (ae_of_all _ fun w => ENNReal.ofReal_lt_top)]
      have hpt : ∀ w, (ENNReal.ofReal (A_coarse k w)).toReal • (∑ j : Fin (2 ^ d), F ((k, w), j)) =
          (∑ j : Fin (2 ^ d), A_fine k w j * Real.log (A_fine k w j)) -
            (2 : ℝ) ^ d * (A_coarse k w * Real.log (A_coarse k w)) := fun w => by
        rw [ENNReal.toReal_ofReal (hAc_bd k w).1, smul_eq_mul]
        rcases eq_or_lt_of_le (hAc_bd k w).1 with h0 | hpos
        · have hAf0 : ∀ j, A_fine k w j = 0 := fun j => by
            have hle := hAf_le_Ac k w j; rw [← h0, mul_zero] at hle
            exact le_antisymm hle (hAf_bd k w j).1
          simp [← h0, hAf0]
        · rw [Finset.mul_sum]
          have hterm : ∀ j : Fin (2 ^ d), A_coarse k w * F ((k, w), j) =
              A_fine k w j * Real.log (A_fine k w j) - A_fine k w j * Real.log (A_coarse k w) := fun j => by
            dsimp only [F, f_real]
            rcases eq_or_lt_of_le (hAf_bd k w j).1 with h0' | hpos'
            · simp [← h0']
            · rw [Real.log_div hpos'.ne' hpos.ne']; field_simp [hpos.ne']
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
          have havg := axisAvg_eq_subcell_avg (n := n) (d := d) hg hg0 hg1 k w
          have hsum : ∑ j : Fin (2 ^ d), A_fine k w j = (2 : ℝ) ^ d * A_coarse k w := by
            dsimp only [A_fine, A_coarse]
            rw [havg, ← mul_assoc, mul_inv_cancel₀ h2d.ne', one_mul]
          rw [hsum]; ring
      simp_rw [hpt]
      have hint_Af : ∀ j : Fin (2 ^ d),
          Integrable (fun w => A_fine k w j * Real.log (A_fine k w j)) (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))) :=
        fun j => Integrable.of_bound ((hAf_m k j).mul (Real.measurable_log.comp (hAf_m k j))).aestronglyMeasurable 1
          (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact mul_log_abs_le_one (hAf_bd k w j).1 (hAf_bd k w j).2)
      have hint_Ac : Integrable (fun w => A_coarse k w * Real.log (A_coarse k w))
          (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))) :=
        Integrable.of_bound ((hAc_m k).mul (Real.measurable_log.comp (hAc_m k))).aestronglyMeasurable 1
          (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact mul_log_abs_le_one (hAc_bd k w).1 (hAc_bd k w).2)
      rw [integral_sub (integrable_finsetSum _ fun j _ => hint_Af j) (hint_Ac.const_mul _),
        integral_finsetSum _ fun j _ => hint_Af j, integral_const_mul]
    rw [Finset.sum_congr rfl hterm_k, Finset.sum_sub_distrib, ← Finset.mul_sum]
    -- Match the two sums with `axisEnt lam (n + d) g` and `axisEnt lam n g` via `integral_rectAreaMeas_dyadicCells`
    have hE_coarse : axisEnt lam n g = c_dens * ((2 : ℝ) ^ n)⁻¹ *
        ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
          ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), A_coarse k w * Real.log (A_coarse k w) := by
      have hΦ := integral_rectAreaMeas_dyadicCells (Y_lo := Y_lo) (Y_hi := Y_hi) (W_lo := W_lo) (W_hi := W_hi)
        hc n (fun k w => A_coarse k w * Real.log (A_coarse k w))
        (fun k => (hAc_m k).mul (Real.measurable_log.comp (hAc_m k)))
        ⟨1, fun k w => mul_log_abs_le_one (hAc_bd k w).1 (hAc_bd k w).2⟩
      exact hΦ
    have hE_fine : axisEnt lam (n + d) g = c_dens * ((2 : ℝ) ^ (n + d))⁻¹ *
        ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
          ∑ j : Fin (2 ^ d), ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), A_fine k w j * Real.log (A_fine k w j) := by
      let A_nd : ℤ → ℝ → ℝ := fun k' w => (2 : ℝ) ^ (n + d) * ∫ t in axisDyadicIco (n + d) k', g (t, w)
      have hAnd_m : ∀ k', Measurable (A_nd k') := fun k' =>
        measurable_const.mul
          ((hg.comp measurable_swap).stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict (axisDyadicIco (n + d) k'))).measurable
      have hAnd_bd : ∀ k' w, 0 ≤ A_nd k' w ∧ A_nd k' w ≤ 1 := fun k' w => by
        have _hFk : IsFiniteMeasure (volume.restrict (axisDyadicIco (n + d) k')) :=
          ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
        have hint : Integrable (fun t => g (t, w)) (volume.restrict (axisDyadicIco (n + d) k')) :=
          Integrable.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
            (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)
        refine ⟨mul_nonneg h2nd.le (integral_nonneg fun t => hg0 _), ?_⟩
        calc A_nd k' w ≤ (2 : ℝ) ^ (n + d) * ∫ _t in axisDyadicIco (n + d) k', (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (integral_mono hint (integrable_const 1) fun t => hg1 _) h2nd.le
          _ = 1 := by simp [Measure.real, axisDyadicIco_vol]
      have hΦ := integral_rectAreaMeas_dyadicCells (Y_lo := Y_lo) (Y_hi := Y_hi) (W_lo := W_lo) (W_hi := W_hi)
        hc (n + d) (fun k' w => A_nd k' w * Real.log (A_nd k' w))
        (fun k' => (hAnd_m k').mul (Real.measurable_log.comp (hAnd_m k')))
        ⟨1, fun k' w => mul_log_abs_le_one (hAnd_bd k' w).1 (hAnd_bd k' w).2⟩
      change ∫ p, A_nd (dyadicFloor (n + d) p.1) p.2 * Real.log (A_nd (dyadicFloor (n + d) p.1) p.2) ∂lam = _
      rw [hΦ]; congr 1
      -- Reindex `k' ∈ Ico (Y_lo * 2^(n+d)) (Y_hi * 2^(n+d))` as `k' = 2^d * k + j`
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun (kj : ℤ × Fin (2 ^ d)) _ => (2 ^ d : ℤ) * kj.1 + (kj.2.val : ℤ)) ?_ ?_ ?_ ?_
      · intro ⟨k, j⟩ hkj
        rw [Finset.mem_product, Finset.mem_Ico] at hkj
        rw [Finset.mem_Ico]
        have hj0 : (0 : ℤ) ≤ (j.val : ℤ) := Int.natCast_nonneg j.val
        have hjlt : (j.val : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast j.isLt
        have h2dZ : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
        have hpow : (2 : ℤ) ^ (n + d) = (2 ^ d : ℤ) * (2 ^ n : ℤ) := by rw [pow_add, mul_comm]
        rw [hpow]
        constructor <;> nlinarith
      · intro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ heq
        have hj1 : (j₁.val : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast j₁.isLt
        have hj2 : (j₂.val : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast j₂.isLt
        have h2dZ : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
        have hk : k₁ = k₂ := by nlinarith
        subst hk
        have hj_eq : (j₁.val : ℤ) = (j₂.val : ℤ) := by dsimp only at heq; linarith
        have hj : j₁ = j₂ := Fin.ext (Int.ofNat.inj hj_eq)
        rw [hj]
      · intro k' hk'
        rw [Finset.mem_Ico] at hk'
        have h2dZ : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
        have hmod0 : 0 ≤ k' % (2 ^ d : ℤ) := Int.emod_nonneg k' h2dZ.ne'
        have hmodlt : k' % (2 ^ d : ℤ) < (2 ^ d : ℤ) := Int.emod_lt_of_pos k' h2dZ
        have hmod_nat : (k' % (2 ^ d : ℤ)).toNat < 2 ^ d :=
          (Int.toNat_lt hmod0).mpr (by exact_mod_cast hmodlt)
        refine ⟨(k' / (2 ^ d : ℤ), ⟨(k' % (2 ^ d : ℤ)).toNat, hmod_nat⟩), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_Ico]
          have hpow : (2 : ℤ) ^ (n + d) = (2 ^ d : ℤ) * (2 ^ n : ℤ) := by rw [pow_add, mul_comm]
          rw [hpow] at hk'
          have hdm := Int.mul_ediv_add_emod k' (2 ^ d : ℤ)
          refine ⟨⟨by nlinarith, by nlinarith⟩, Finset.mem_univ _⟩
        · have hcast : (((k' % (2 ^ d : ℤ)).toNat : ℕ) : ℤ) = k' % (2 ^ d : ℤ) := Int.toNat_of_nonneg hmod0
          rw [hcast]
          exact Int.mul_ediv_add_emod k' (2 ^ d : ℤ)
      · intro ⟨k, j⟩ _; rfl
    rw [hE_fine, hE_coarse]
    rw [pow_add, mul_inv]
    field_simp [h2d.ne', h2n.ne', hM_pos.ne']
  have hnn1 : 0 ≤ (d : ℝ) * Real.log 2 - condFinEnt ρ := by
    have := (condFinEnt_le_finEnt ρ).trans (finEnt_le_log_card ρ.snd)
    rw [hcard_log] at this; linarith
  have hnn2 : 0 ≤ M⁻¹ * (axisEnt lam (n + d) g - axisEnt lam n g) :=
    mul_nonneg (inv_nonneg.mpr hM_pos.le) (sub_nonneg.mpr (axisEnt_mono hc (Nat.le_add_right n d) hg hg0 hg1))
  have heq_real := ENNReal.ofReal_eq_ofReal_iff hnn2 hnn1 |>.mp (hkl_val.symm.trans h1)
  have hmul := congrArg (fun x => M * x) heq_real
  rwa [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at hmul

end

end SmallParameterStandardMap.TwoPeak.R18
