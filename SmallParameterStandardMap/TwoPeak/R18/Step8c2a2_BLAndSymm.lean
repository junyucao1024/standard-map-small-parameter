module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c2a_DyadicEntTools
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-!
# `R18` Step 8c2a2: Bounded-Lipschitz Digit-Pinsker Bound & Array Symmetrization

Proves:
1. `IsBLTest`, `unifCube`, and `blTest_diff_le_of_digit_deficiency` (`R13` L76, L98, `R14` L116):
   `|∫ φ dν - ∫ φ d(unifCube k)| ≤ 2 k 2^{-r} + 2 √((k r log 2 - H(ν_r)) / 2)`.
2. `permPair`, `symmArrayCoupling`, `measPow_map_perm`, and `symmArrayCoupling_props` (`R13` L65):
   row/column permutation averaging produces a separately exchangeable `m × m` coupling with
   identical pair marginals and no larger KL cost.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### 1. Bounded-Lipschitz (`d_BL`) distance on `[0, 1]^k` and digit-Pinsker bound -/

/-- Bounded-Lipschitz test function on `Fin k → ℝ` (`|φ z| ≤ 1`, `1`-Lipschitz in `ℓ¹` / `sup` norm). -/
def IsBLTest {k : ℕ} (φ : (Fin k → ℝ) → ℝ) : Prop :=
  Measurable φ ∧ (∀ z, |φ z| ≤ 1) ∧ ∀ z z', |φ z - φ z'| ≤ ∑ i : Fin k, |z i - z' i|

/-- Uniform measure on `[0, 1]^k` (`measPow (volume.restrict (Icc 0 1)) k`). -/
def unifCube (k : ℕ) : Measure (Fin k → ℝ) :=
  measPow (volume.restrict (Icc (0 : ℝ) 1)) k

instance isProbabilityMeasure_unifCube (k : ℕ) : IsProbabilityMeasure (unifCube k) := by
  have _h1 : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  unfold unifCube; infer_instance

/-- **Digit-deficiency to Bounded-Lipschitz (`d_BL`) bound (`R13` L76, L98, `R14` L116)**:
For any probability law `ν` supported on `[0, 1]^k` and any `r ≥ 1`,
every `1`-bounded, `1`-Lipschitz test function `φ` satisfies
`|∫ φ dν - ∫ φ d(unifCube k)| ≤ 2 * k * 2^{-r} + 2 * √((k * r * log 2 - H(ν_r)) / 2)`. -/
lemma blTest_diff_le_of_digit_deficiency {k r : ℕ}
    (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ z ∂ν, ∀ i : Fin k, z i ∈ Icc (0 : ℝ) 1)
    {φ : (Fin k → ℝ) → ℝ} (hφ : IsBLTest φ) :
    let νr : Measure (Fin k → Fin (2 ^ r)) := ν.map (fun z i => dyadicCell r (z i))
    |∫ z, φ z ∂ν - ∫ z, φ z ∂(unifCube k)| ≤
      2 * (k : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) +
        2 * Real.sqrt (((k : ℝ) * (r : ℝ) * Real.log 2 - finEnt νr) / 2) := by
  classical
  intro νr
  let corner : (Fin k → Fin (2 ^ r)) → (Fin k → ℝ) := fun c i => ((c i).val : ℝ) * (2 : ℝ) ^ (-(r : ℤ))
  let ψ : (Fin k → ℝ) → ℝ := fun z => φ (corner (fun i => dyadicCell r (z i)))
  have hcell_dist : ∀ z : Fin k → ℝ, (∀ i, z i ∈ Icc (0 : ℝ) 1) →
      |φ z - ψ z| ≤ (k : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := fun z hz => by
    refine (hφ.2.2 z (corner (fun i => dyadicCell r (z i)))).trans ?_
    have hcoord : ∀ i : Fin k, |z i - ((dyadicCell r (z i)).val : ℝ) * (2 : ℝ) ^ (-(r : ℤ))| ≤ (2 : ℝ) ^ (-(r : ℤ)) := fun i => by
      have hres := dyadicRescale_mem_Icc (n := r) (hz i)
      unfold dyadicRescale at hres
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have hpow_inv : (2 : ℝ) ^ (-(r : ℤ)) = ((2 : ℝ) ^ r)⁻¹ := by rw [zpow_neg, zpow_natCast]
      rw [hpow_inv, abs_le]
      have hmul : (2 : ℝ) ^ r * (z i - ((dyadicCell r (z i)).val : ℝ) * ((2 : ℝ) ^ r)⁻¹) =
          (2 : ℝ) ^ r * z i - ((dyadicCell r (z i)).val : ℝ) := by
        field_simp [h2pos.ne']
      constructor
      · have hnn : 0 ≤ z i - ((dyadicCell r (z i)).val : ℝ) * ((2 : ℝ) ^ r)⁻¹ := by
          have h1 : 0 ≤ ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ r * z i - ((dyadicCell r (z i)).val : ℝ)) :=
            mul_nonneg (inv_nonneg.mpr h2pos.le) hres.1
          rwa [← hmul, inv_mul_cancel_left₀ h2pos.ne'] at h1
        linarith [inv_nonneg.mpr h2pos.le]
      · have hle : z i - ((dyadicCell r (z i)).val : ℝ) * ((2 : ℝ) ^ r)⁻¹ ≤ ((2 : ℝ) ^ r)⁻¹ := by
          have h1 := mul_le_mul_of_nonneg_left hres.2 (inv_nonneg.mpr h2pos.le)
          rwa [mul_one, ← hmul, inv_mul_cancel_left₀ h2pos.ne'] at h1
        exact hle
    calc ∑ i : Fin k, |z i - corner (fun i => dyadicCell r (z i)) i|
        ≤ ∑ _i : Fin k, (2 : ℝ) ^ (-(r : ℤ)) := Finset.sum_le_sum fun i _ => hcoord i
      _ = (k : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by simp
  have hψ_meas : Measurable ψ :=
    hφ.1.comp ((measurable_of_countable corner).comp
      (measurable_pi_iff.mpr fun i => (measurable_dyadicCell r).comp (measurable_pi_apply i)))
  have hφ_int : ∀ μ : Measure (Fin k → ℝ), IsProbabilityMeasure μ → Integrable φ μ := fun μ _ =>
    Integrable.of_bound hφ.1.aestronglyMeasurable 1 (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hφ.2.1 z)
  have hψ_int : ∀ μ : Measure (Fin k → ℝ), IsProbabilityMeasure μ → Integrable ψ μ := fun μ _ =>
    Integrable.of_bound hψ_meas.aestronglyMeasurable 1 (ae_of_all _ fun z => by simpa [Real.norm_eq_abs, ψ] using hφ.2.1 _)
  have hsupp_u : ∀ᵐ z ∂(unifCube k), ∀ i : Fin k, z i ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro i
    have h1 : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have hmap : (unifCube k).map (fun z => z i) = volume.restrict (Icc (0 : ℝ) 1) := by
      have _h1 : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
      exact map_eval_kernelPow (Kernel.const Unit (volume.restrict (Icc (0 : ℝ) 1))) k i ()
    rw [← hmap] at h1
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h1
  have happrox : ∀ (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ],
      (∀ᵐ z ∂μ, ∀ i : Fin k, z i ∈ Icc (0 : ℝ) 1) →
      |∫ z, φ z ∂μ - ∫ z, ψ z ∂μ| ≤ (k : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := fun μ _ hsu => by
    rw [← integral_sub (hφ_int μ inferInstance) (hψ_int μ inferInstance)]
    calc |∫ z, (φ z - ψ z) ∂μ|
        ≤ ∫ z, |φ z - ψ z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, (k : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) ∂μ :=
          integral_mono_ae ((hφ_int μ inferInstance).sub (hψ_int μ inferInstance)).abs (integrable_const _)
            (by filter_upwards [hsu] with z hz using hcell_dist z hz)
      _ = (k : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by simp
  have hunif_cell : ∀ (μ_u : Measure ℝ), μ_u = volume.restrict (Icc (0 : ℝ) 1) →
      ∀ c : Fin (2 ^ r), μ_u.map (dyadicCell r) {c} = ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ := by
    intro μ_u hμ c
    rw [hμ, Measure.map_apply (measurable_dyadicCell r) (measurableSet_singleton c),
      Measure.restrict_apply ((measurable_dyadicCell r) (measurableSet_singleton c))]
    have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hae_eq : (dyadicCell r ⁻¹' {c} ∩ Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
        Ioo ((c.val : ℝ) / (2 : ℝ) ^ r) (((c.val : ℝ) + 1) / (2 : ℝ) ^ r) := by
      have hsub1 : Ioo ((c.val : ℝ) / (2 : ℝ) ^ r) (((c.val : ℝ) + 1) / (2 : ℝ) ^ r) ⊆
          dyadicCell r ⁻¹' {c} ∩ Icc (0 : ℝ) 1 := by
        intro x ⟨hx1, hx2⟩
        have hc_lt : c.val < 2 ^ r := c.isLt
        have hx_nn : 0 ≤ x := le_of_lt (lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) h2r.le) hx1)
        have hx_le1 : x ≤ 1 := by
          have : ((c.val : ℝ) + 1) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.succ_le_of_lt hc_lt
          exact (hx2.trans_le ((div_le_one h2r).mpr this)).le
        refine ⟨?_, hx_nn, hx_le1⟩
        simp only [mem_preimage, mem_singleton_iff]
        ext; simp only [dyadicCell]
        have hfl_eq : ⌊(2 : ℝ) ^ r * x⌋ = (c.val : ℤ) := by
          rw [Int.floor_eq_iff]; constructor
          · have h1 := (div_lt_iff₀ h2r).mp hx1
            push_cast; linarith
          · have h1 := (lt_div_iff₀ h2r).mp hx2
            push_cast; linarith
        rw [hfl_eq, Int.toNat_natCast, min_eq_right (by omega : c.val ≤ 2 ^ r - 1)]
      have hsub2 : dyadicCell r ⁻¹' {c} ∩ Icc (0 : ℝ) 1 ⊆
          Icc ((c.val : ℝ) / (2 : ℝ) ^ r) (((c.val : ℝ) + 1) / (2 : ℝ) ^ r) := by
        intro x ⟨hcx, hx⟩
        have hres := dyadicRescale_mem_Icc (n := r) hx
        simp only [mem_preimage, mem_singleton_iff] at hcx
        unfold dyadicRescale at hres; rw [hcx] at hres
        constructor
        · rw [div_le_iff₀ h2r]; linarith [hres.1]
        · rw [le_div_iff₀ h2r]; linarith [hres.2]
      exact (Ioo_ae_eq_Icc (μ := volume)).symm.mono fun x hx =>
        ⟨fun h => hx.mp (hsub2 h), fun h => hsub1 h⟩
    rw [measure_congr hae_eq, Real.volume_Ioo]
    have hdiff : ((c.val : ℝ) + 1) / (2 : ℝ) ^ r - (c.val : ℝ) / (2 : ℝ) ^ r = ((2 ^ r : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp [h2r.ne']; ring
    rw [hdiff, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.two_pow_pos r), ENNReal.ofReal_natCast]
  have hunif_cube_cell : ∀ c : Fin k → Fin (2 ^ r),
      (unifCube k).map (fun z i => dyadicCell r (z i)) {c} = ((Fintype.card (Fin k → Fin (2 ^ r)) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro c
    have hm_c : Measurable fun z : Fin k → ℝ => fun i : Fin k => dyadicCell r (z i) :=
      measurable_pi_iff.mpr fun i => (measurable_dyadicCell r).comp (measurable_pi_apply i)
    rw [Measure.map_apply hm_c (measurableSet_singleton c)]
    have hpre : (fun z : Fin k → ℝ => fun i => dyadicCell r (z i)) ⁻¹' {c} =
        Set.univ.pi (fun i => dyadicCell r ⁻¹' {c i}) := by
      ext z; simp [funext_iff]
    rw [hpre]
    have hpow_pi : ∀ (m : ℕ) (q : Measure ℝ) [IsProbabilityMeasure q] (S : Fin m → Set ℝ),
        (∀ i, MeasurableSet (S i)) → measPow q m (Set.univ.pi S) = ∏ i : Fin m, q (S i) := by
      intro m q _ S hS
      induction m with
      | zero =>
          simp only [Finset.univ_eq_empty, Finset.prod_empty]
          have : Set.univ.pi S = univ := by ext f; simp
          rw [this, measure_univ]
      | succ m ih =>
          rw [measPow_succ, Measure.map_apply (finConsEquiv ℝ m).measurable (MeasurableSet.univ_pi hS)]
          have hpre2 : (finConsEquiv ℝ m ⁻¹' Set.univ.pi S) = S 0 ×ˢ Set.univ.pi (fun j : Fin m => S j.succ) := by
            ext ⟨a, f⟩; simp only [mem_preimage, mem_univ_pi, mem_prod, finConsEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
            exact ⟨fun h => ⟨h 0, fun j => h j.succ⟩, fun ⟨h0, h1⟩ i => Fin.cases h0 h1 i⟩
          rw [hpre2, Measure.prod_prod, ih (fun j => S j.succ) (fun j => hS j.succ), Fin.prod_univ_succ]
    have _h1 : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
    rw [unifCube, hpow_pi k _ _ (fun i => (measurable_dyadicCell r) (measurableSet_singleton (c i)))]
    have hterm : ∀ i : Fin k, volume.restrict (Icc (0 : ℝ) 1) (dyadicCell r ⁻¹' {c i}) = ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ := fun i => by
      have := hunif_cell _ rfl (c i)
      rwa [Measure.map_apply (measurable_dyadicCell r) (measurableSet_singleton (c i))] at this
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
    congr 1; simp [Fintype.card_pi, Finset.prod_const]
  have hdisc_diff : |∫ z, ψ z ∂ν - ∫ z, ψ z ∂(unifCube k)| ≤
      2 * Real.sqrt (((k : ℝ) * (r : ℝ) * Real.log 2 - finEnt νr) / 2) := by
    let hm_c : Measurable fun z : Fin k → ℝ => fun i : Fin k => dyadicCell r (z i) :=
      measurable_pi_iff.mpr fun i => (measurable_dyadicCell r).comp (measurable_pi_apply i)
    have h_int_map : ∀ (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ],
        ∫ z, ψ z ∂μ = ∑ c : Fin k → Fin (2 ^ r), (μ.map (fun z i => dyadicCell r (z i)) {c}).toReal * φ (corner c) := by
      intro μ _
      have h1 := integral_map (μ := μ) hm_c.aemeasurable (measurable_of_countable (fun c => φ (corner c))).aestronglyMeasurable
      rw [← h1]
      set μc := μ.map (fun z i => dyadicCell r (z i))
      have _hμcP : IsProbabilityMeasure μc := ⟨by rw [Measure.map_apply hm_c MeasurableSet.univ]; exact measure_univ⟩
      have hdecomp : μc = ∑ c : Fin k → Fin (2 ^ r), (μc {c}) • Measure.dirac c := by
        ext s hs
        simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hs]
        have hsum : μc s = ∑ c ∈ Finset.univ.filter (· ∈ s), μc {c} := by
          rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
            (fun a _ => measurableSet_singleton a)]
          congr 1; ext y; simp
        rw [hsum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => by by_cases hc : c ∈ s <;> simp [Set.indicator, hc]
      conv_lhs => rw [hdecomp]
      rw [integral_finsetSum_measure (fun c _ => by
        have hint_d : Integrable (fun y => φ (corner y)) (Measure.dirac c) := integrable_dirac (by simp)
        exact Integrable.smul_measure hint_d (measure_ne_top _ _))]
      refine Finset.sum_congr rfl fun c _ => by rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    rw [h_int_map ν, h_int_map (unifCube k), ← Finset.sum_sub_distrib]
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin k → Fin (2 ^ r)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_log : Real.log (Fintype.card (Fin k → Fin (2 ^ r)) : ℝ) = (k : ℝ) * (r : ℝ) * Real.log 2 := by
      have hc : (Fintype.card (Fin k → Fin (2 ^ r)) : ℝ) = (2 : ℝ) ^ (r * k) := by
        simp [Fintype.card_pi, Finset.prod_const, pow_mul]
      rw [hc, Real.log_pow]; push_cast; ring
    have _hνrP : IsProbabilityMeasure νr := ⟨by rw [Measure.map_apply hm_c MeasurableSet.univ]; exact measure_univ⟩
    have h_p_sum : ∑ c : Fin k → Fin (2 ^ r), (νr {c}).toReal = 1 := by
      have h1 : ∑ c : Fin k → Fin (2 ^ r), νr {c} = 1 := by
        rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
          (fun a _ => measurableSet_singleton a)]
        have hu : (⋃ c ∈ (Finset.univ : Finset (Fin k → Fin (2 ^ r))), ({c} : Set _)) = univ := by ext y; simp
        rw [hu, measure_univ]
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
    have hpinsk := finite_pinsker_ineq (fun c => (νr {c}).toReal)
      (fun _ => (Fintype.card (Fin k → Fin (2 ^ r)) : ℝ)⁻¹)
      (fun _ => ENNReal.toReal_nonneg) (fun _ => inv_pos.mpr hcard_pos) h_p_sum (by simp)
    rw [← finEnt_deficiency_eq_finKL νr, hcard_log] at hpinsk
    have hunif_toR : ∀ c : Fin k → Fin (2 ^ r),
        ((unifCube k).map (fun z i => dyadicCell r (z i)) {c}).toReal = (Fintype.card (Fin k → Fin (2 ^ r)) : ℝ)⁻¹ := fun c => by
      rw [hunif_cube_cell c, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    calc |∑ c, ((νr {c}).toReal * φ (corner c) - ((unifCube k).map (fun z i => dyadicCell r (z i)) {c}).toReal * φ (corner c))|
        ≤ ∑ c, |((νr {c}).toReal - (Fintype.card (Fin k → Fin (2 ^ r)) : ℝ)⁻¹) * φ (corner c)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun c _ => by rw [hunif_toR c, ← sub_mul]
      _ ≤ ∑ c, |(νr {c}).toReal - (Fintype.card (Fin k → Fin (2 ^ r)) : ℝ)⁻¹| := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hφ.2.1 _) (abs_nonneg _)).trans (by rw [mul_one])
      _ ≤ 2 * Real.sqrt (((k : ℝ) * (r : ℝ) * Real.log 2 - finEnt νr) / 2) := by linarith
  have htri : |∫ z, φ z ∂ν - ∫ z, φ z ∂(unifCube k)| ≤
      |∫ z, φ z ∂ν - ∫ z, ψ z ∂ν| + |∫ z, ψ z ∂ν - ∫ z, ψ z ∂(unifCube k)| +
        |∫ z, ψ z ∂(unifCube k) - ∫ z, φ z ∂(unifCube k)| := by
    have h1 := abs_add_le (∫ z, φ z ∂ν - ∫ z, ψ z ∂ν)
      ((∫ z, ψ z ∂ν - ∫ z, ψ z ∂(unifCube k)) + (∫ z, ψ z ∂(unifCube k) - ∫ z, φ z ∂(unifCube k)))
    have h2 := abs_add_le (∫ z, ψ z ∂ν - ∫ z, ψ z ∂(unifCube k))
      (∫ z, ψ z ∂(unifCube k) - ∫ z, φ z ∂(unifCube k))
    have hrew : (∫ z, φ z ∂ν - ∫ z, ψ z ∂ν) +
        ((∫ z, ψ z ∂ν - ∫ z, ψ z ∂(unifCube k)) + (∫ z, ψ z ∂(unifCube k) - ∫ z, φ z ∂(unifCube k))) =
        ∫ z, φ z ∂ν - ∫ z, φ z ∂(unifCube k) := by ring
    rw [hrew] at h1; linarith
  have ha1 := happrox ν hsupp
  have ha2 := happrox (unifCube k) hsupp_u
  rw [abs_sub_comm] at ha2
  linarith

/-! ### 2. Array symmetrization (`R13` L65) -/

/-- Separate row/column permutation action on `(Fin m → R) × (Fin m → C)`. -/
def permPair {R C : Type*} {m : ℕ} (στ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
    (rc : (Fin m → R) × (Fin m → C)) : (Fin m → R) × (Fin m → C) :=
  (rc.1 ∘ στ.1, rc.2 ∘ στ.2)

/-- Uniform average of an `m × m` coupling over all independent row and column permutations. -/
def symmArrayCoupling {R C : Type*} [MeasurableSpace R] [MeasurableSpace C] {m : ℕ}
    (μ_arr : Measure ((Fin m → R) × (Fin m → C))) : Measure ((Fin m → R) × (Fin m → C)) :=
  let G := Equiv.Perm (Fin m) × Equiv.Perm (Fin m)
  ∑ στ : G, ((Fintype.card G : ℝ≥0∞)⁻¹) • μ_arr.map (permPair στ)

lemma measPow_map_perm {β : Type*} [MeasurableSpace β] (q : Measure β) [IsProbabilityMeasure q]
    {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (measPow q m).map (fun f : Fin m → β => f ∘ σ) = measPow q m := by
  have hpow_pi : ∀ (k : ℕ) (S : Fin k → Set β),
      (∀ i, MeasurableSet (S i)) → measPow q k (Set.univ.pi S) = ∏ i : Fin k, q (S i) := by
    intro k S hS
    induction k with
    | zero =>
        simp only [Finset.univ_eq_empty, Finset.prod_empty]
        have : Set.univ.pi S = univ := by ext f; simp
        rw [this, measure_univ]
    | succ k ih =>
        rw [measPow_succ, Measure.map_apply (finConsEquiv β k).measurable (MeasurableSet.univ_pi hS)]
        have hpre2 : (finConsEquiv β k ⁻¹' Set.univ.pi S) = S 0 ×ˢ Set.univ.pi (fun j : Fin k => S j.succ) := by
          ext ⟨a, f⟩; simp only [mem_preimage, mem_univ_pi, mem_prod, finConsEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          exact ⟨fun h => ⟨h 0, fun j => h j.succ⟩, fun ⟨h0, h1⟩ i => Fin.cases h0 h1 i⟩
        rw [hpre2, Measure.prod_prod, ih (fun j => S j.succ) (fun j => hS j.succ), Fin.prod_univ_succ]
  have hmσ : Measurable fun f : Fin m → β => f ∘ σ :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
  have _hP : IsProbabilityMeasure ((measPow q m).map (fun f => f ∘ σ)) :=
    ⟨by rw [Measure.map_apply hmσ MeasurableSet.univ]; exact measure_univ⟩
  refine Measure.ext_of_generateFrom_of_iUnion
    (C := { s | ∃ S : Fin m → Set β, (∀ i, MeasurableSet (S i)) ∧ s = Set.univ.pi S })
    (B := fun _ : ℕ => univ) ?_ ?_ (Set.iUnion_const univ)
    (fun _ => ⟨fun _ => univ, fun _ => MeasurableSet.univ, by ext f; simp⟩)
    (fun _ => measure_ne_top _ _) ?_
  · rw [← generateFrom_pi]; congr 1; ext s; simp [Set.mem_image, eq_comm]
  · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ _
    exact ⟨fun i => S i ∩ T i, fun i => (hS i).inter (hT i), by ext f; simp [forall_and]⟩
  · rintro _ ⟨S, hS, rfl⟩
    rw [Measure.map_apply hmσ (MeasurableSet.univ_pi hS), hpow_pi m S hS]
    have hpre : (fun f : Fin m → β => f ∘ σ) ⁻¹' Set.univ.pi S = Set.univ.pi (fun j => S (σ.symm j)) := by
      ext f; simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
      exact ⟨fun h j => by simpa using h (σ.symm j), fun h i => by simpa using h (σ i)⟩
    rw [hpre, hpow_pi m (fun j => S (σ.symm j)) (fun j => hS (σ.symm j))]
    exact Fintype.prod_equiv σ.symm (fun j => q (S (σ.symm j))) (fun i => q (S i)) (fun _ => rfl)

lemma symmArrayCoupling_props {R C : Type*} [MeasurableSpace R] [MeasurableSpace C] {m : ℕ}
    (μ_arr : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure μ_arr]
    (μ : Measure (R × C)) [IsProbabilityMeasure μ]
    (hmarg : ∀ i j : Fin m, μ_arr.map (fun rc => (rc.1 i, rc.2 j)) = μ) :
    IsProbabilityMeasure (symmArrayCoupling μ_arr) ∧
    (∀ στ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
      (symmArrayCoupling μ_arr).map (permPair στ) = symmArrayCoupling μ_arr) ∧
    (∀ i j : Fin m, (symmArrayCoupling μ_arr).map (fun rc => (rc.1 i, rc.2 j)) = μ) ∧
    InformationTheory.klDiv (symmArrayCoupling μ_arr) ((measPow μ.fst m).prod (measPow μ.snd m)) ≤
      InformationTheory.klDiv μ_arr ((measPow μ.fst m).prod (measPow μ.snd m)) := by
  let G := Equiv.Perm (Fin m) × Equiv.Perm (Fin m)
  have hG_pos : 0 < Fintype.card G := Fintype.card_pos
  have hG_ne0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
  have hG_ntop : (Fintype.card G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hm_perm : ∀ στ : G, Measurable (permPair (R := R) (C := C) στ) := fun στ =>
    ((measurable_pi_iff.mpr fun i => measurable_pi_apply (στ.1 i)).comp measurable_fst).prodMk
      ((measurable_pi_iff.mpr fun j => measurable_pi_apply (στ.2 j)).comp measurable_snd)
  have hP_each : ∀ στ : G, IsProbabilityMeasure (μ_arr.map (permPair στ)) := fun στ =>
    ⟨by rw [Measure.map_apply (hm_perm στ) MeasurableSet.univ]; exact measure_univ⟩
  have hsum_w : ∑ _στ : G, (Fintype.card G : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel hG_ne0 hG_ntop]
  have hProb : IsProbabilityMeasure (symmArrayCoupling μ_arr) := ⟨by
    simp only [symmArrayCoupling, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    exact hsum_w⟩
  refine ⟨hProb, ?_, ?_, ?_⟩
  · intro στ
    ext s hs
    rw [Measure.map_apply (hm_perm στ) hs]
    simp only [symmArrayCoupling, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    have heq : ∀ g : G, (μ_arr.map (permPair g)) (permPair στ ⁻¹' s) = (μ_arr.map (permPair (g.1 * στ.1, g.2 * στ.2))) s := fun g => by
      rw [Measure.map_apply (hm_perm g) (hm_perm στ hs), Measure.map_apply (hm_perm (g.1 * στ.1, g.2 * στ.2)) hs]; rfl
    simp_rw [heq]
    let e : G ≃ G := (Equiv.mulRight στ.1).prodCongr (Equiv.mulRight στ.2)
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · intro i j
    have hm_ij : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.1 i, rc.2 j) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
    ext s hs
    rw [Measure.map_apply hm_ij hs]
    simp only [symmArrayCoupling, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    have hterm : ∀ στ : G, (μ_arr.map (permPair στ)) ((fun rc => (rc.1 i, rc.2 j)) ⁻¹' s) = μ s := fun στ => by
      rw [← Measure.map_apply hm_ij hs, Measure.map_map hm_ij (hm_perm στ)]
      exact congrArg (fun M => M s) (hmarg (στ.1 i) (στ.2 j))
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    change (∑ _στ : G, (Fintype.card G : ℝ≥0∞)⁻¹) * μ s = μ s
    rw [hsum_w, one_mul]
  · let w : G → ℝ≥0 := fun _ => ((Fintype.card G : ℝ≥0))⁻¹
    have hw_coe : ∀ στ : G, (w στ : ℝ≥0∞) = (Fintype.card G : ℝ≥0∞)⁻¹ := fun _ => by
      simp [w, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hG_pos.ne')]
    have hw_sum : ∑ στ : G, (w στ : ℝ≥0∞) = 1 := by simp_rw [hw_coe]; exact hsum_w
    have hcvx := klDiv_finMixture_le w hw_sum (fun στ => μ_arr.map (permPair στ))
      ((measPow μ.fst m).prod (measPow μ.snd m))
    have hsym_eq : symmArrayCoupling μ_arr = ∑ στ : G, (w στ : ℝ≥0∞) • μ_arr.map (permPair στ) := by
      unfold symmArrayCoupling; simp_rw [hw_coe]; rfl
    rw [hsym_eq]
    refine hcvx.trans ?_
    have hkl_eq : ∀ στ : G, InformationTheory.klDiv (μ_arr.map (permPair στ)) ((measPow μ.fst m).prod (measPow μ.snd m)) =
        InformationTheory.klDiv μ_arr ((measPow μ.fst m).prod (measPow μ.snd m)) := fun στ => by
      let e : ((Fin m → R) × (Fin m → C)) ≃ᵐ ((Fin m → R) × (Fin m → C)) :=
        { toFun := permPair στ
          invFun := permPair (στ.1⁻¹, στ.2⁻¹)
          left_inv := fun ⟨r, c⟩ => Prod.ext (funext fun i => by simp [permPair]) (funext fun j => by simp [permPair])
          right_inv := fun ⟨r, c⟩ => Prod.ext (funext fun i => by simp [permPair]) (funext fun j => by simp [permPair])
          measurable_toFun := hm_perm στ
          measurable_invFun := hm_perm (στ.1⁻¹, στ.2⁻¹) }
      have hprod_inv : ((measPow μ.fst m).prod (measPow μ.snd m)).map e =
          (measPow μ.fst m).prod (measPow μ.snd m) := by
        have hm1 : Measurable fun f : Fin m → R => f ∘ στ.1 :=
          measurable_pi_iff.mpr fun i => measurable_pi_apply (στ.1 i)
        have hm2 : Measurable fun f : Fin m → C => f ∘ στ.2 :=
          measurable_pi_iff.mpr fun j => measurable_pi_apply (στ.2 j)
        have heq_f : (⇑e : (Fin m → R) × (Fin m → C) → (Fin m → R) × (Fin m → C)) =
            Prod.map (fun f => f ∘ στ.1) (fun f => f ∘ στ.2) := by ext ⟨r, c⟩ <;> rfl
        rw [heq_f, ← Measure.map_prod_map (measPow μ.fst m) (measPow μ.snd m) hm1 hm2,
          measPow_map_perm μ.fst στ.1, measPow_map_perm μ.snd στ.2]
      conv_lhs => rw [← hprod_inv]
      exact klDiv_map_measurableEquiv μ_arr ((measPow μ.fst m).prod (measPow μ.snd m)) e
    simp_rw [hkl_eq, ← Finset.sum_mul, hw_sum, one_mul]; exact le_rfl

end

end SmallParameterStandardMap.TwoPeak.R18
