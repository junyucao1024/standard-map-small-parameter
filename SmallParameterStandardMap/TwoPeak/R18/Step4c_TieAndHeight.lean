module

public import SmallParameterStandardMap.TwoPeak.R18.Step4b_ZeroChiLift

@[expose] public section

/-! # `R18` Step 4c: Independent Tie-Mark Process, Birkhoff `L¹` Convergence & Height Cocycle -/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators Matrix

/-- Two-sided stationary lifted path state `(x_t, e_t, r_t)` carrying base orbit `x : ℤ → X`,
unit tangent chain `e : ℤ → ℝ × ℝ`, and independent `(0, 1)` tie marks `r : ℤ → ℝ`. -/
abbrev LiftState (X : Type*) := (ℤ → X) × (ℤ → ℝ × ℝ) × (ℤ → ℝ)

def liftShift {X : Type*} (ω : LiftState X) : LiftState X :=
  (fun t => ω.1 (t + 1), fun t => ω.2.1 (t + 1), fun t => ω.2.2 (t + 1))

def liftNeg {X : Type*} (ω : LiftState X) : LiftState X :=
  (ω.1, fun t => -ω.2.1 t, ω.2.2)

lemma measurable_liftShift {X : Type*} [MeasurableSpace X] :
    Measurable (liftShift (X := X)) :=
  (measurable_pi_iff.mpr fun t =>
      (measurable_pi_apply (X := fun _ : ℤ => X) (t + 1)).comp measurable_fst).prodMk
    ((measurable_pi_iff.mpr fun t =>
        (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) (t + 1)).comp
          (measurable_fst.comp measurable_snd)).prodMk
      (measurable_pi_iff.mpr fun t =>
        (measurable_pi_apply (X := fun _ : ℤ => ℝ) (t + 1)).comp
          (measurable_snd.comp measurable_snd)))

lemma measurable_liftNeg {X : Type*} [MeasurableSpace X] :
    Measurable (liftNeg (X := X)) :=
  measurable_fst.prodMk
    ((measurable_pi_iff.mpr fun t =>
        ((measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) t).comp
          (measurable_fst.comp measurable_snd)).neg).prodMk
      (measurable_snd.comp measurable_snd))

lemma liftShift_iterate {X : Type*} (ω : LiftState X) (n : ℕ) :
    liftShift^[n] ω =
      (fun t => ω.1 (t + (n : ℤ)), fun t => ω.2.1 (t + (n : ℤ)), fun t => ω.2.2 (t + (n : ℤ))) := by
  induction n with
  | zero => ext t <;> simp
  | succ k ih =>
    have hidx : ∀ t : ℤ, (t + 1) + (k : ℤ) = t + ((k + 1 : ℕ) : ℤ) := fun t => by omega
    rw [Function.iterate_succ_apply', ih]; dsimp only [liftShift]; simp only [hidx]

/-! ### 1. Independent two-sided `(0, 1)` tie-mark process -/

noncomputable def tieStepMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance isProb_tieStepMeasure : IsProbabilityMeasure tieStepMeasure :=
  ⟨by rw [tieStepMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

noncomputable def tiePathMeasure : Measure (ℤ → ℝ) :=
  Measure.infinitePi (fun _ : ℤ => tieStepMeasure)

lemma measurePreserving_shift_tiePathMeasure :
    MeasurePreserving (fun (r : ℤ → ℝ) (t : ℤ) => r (t + 1)) tiePathMeasure tiePathMeasure := by
  let e : ℤ ≃ ℤ := Equiv.addRight (-1 : ℤ)
  have heq : (fun (r : ℤ → ℝ) (t : ℤ) => r (t + 1)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ => ℝ) e) := by
    funext r t; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  refine ⟨by rw [heq]; exact MeasurableEquiv.measurable _, ?_⟩
  rw [heq]; exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => tieStepMeasure) e

lemma ae_tiePathMeasure_mem_and_injective :
    ∀ᵐ r ∂tiePathMeasure, (∀ t : ℤ, r t ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective r := by
  have hmem_t : ∀ t : ℤ, tiePathMeasure {r | r t ∉ Ioo (0 : ℝ) 1} = 0 := fun t => by
    have hset : {r : ℤ → ℝ | r t ∉ Ioo (0 : ℝ) 1} =
        Set.pi ({t} : Finset ℤ) (fun _ => (Ioo (0 : ℝ) 1)ᶜ) := by ext r; simp
    rw [hset, tiePathMeasure, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ioo.compl)]
    simp [tieStepMeasure, Measure.restrict_apply measurableSet_Ioo.compl]
  have hae_mem : ∀ᵐ r ∂tiePathMeasure, ∀ t : ℤ, r t ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    have : {r : ℤ → ℝ | ¬ ∀ t : ℤ, r t ∈ Ioo (0 : ℝ) 1} =
        ⋃ t : ℤ, {r | r t ∉ Ioo (0 : ℝ) 1} := by ext r; simp
    rw [this]; exact measure_iUnion_null hmem_t
  have hpair_null : ∀ p : ℤ × ℤ,
      tiePathMeasure {r | p.1 ≠ p.2 ∧ r p.1 = r p.2} = 0 := fun ⟨t₁, t₂⟩ => by
    by_cases hne : t₁ = t₂
    · simp [hne]
    · simp only [hne, Ne, not_false_eq_true, true_and]
      have hproj : Measurable fun r : ℤ → ℝ => (r t₁, r t₂) :=
        (measurable_pi_apply (X := fun _ : ℤ => ℝ) t₁).prodMk
          (measurable_pi_apply (X := fun _ : ℤ => ℝ) t₂)
      have hmap : Measure.map (fun r : ℤ → ℝ => (r t₁, r t₂)) tiePathMeasure =
          tieStepMeasure.prod tieStepMeasure := by
        symm
        refine Measure.prod_eq fun A B hA hB => ?_
        rw [Measure.map_apply hproj (hA.prod hB)]
        have hpre : (fun r : ℤ → ℝ => (r t₁, r t₂)) ⁻¹' (A ×ˢ B) =
            Set.pi ({t₁, t₂} : Finset ℤ) (fun i => if i = t₁ then A else B) := by
          ext r; simp only [mem_preimage, mem_prod, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_pi]
          exact ⟨fun ⟨h1, h2⟩ i hi => by
              rcases hi with rfl | rfl
              · simp [h1]
              · simp [Ne.symm hne, h2],
            fun h => ⟨by simpa using h t₁ (Or.inl rfl),
              by simpa [Ne.symm hne] using h t₂ (Or.inr rfl)⟩⟩
        rw [hpre, tiePathMeasure, Measure.infinitePi_pi _ (fun i _ => by split_ifs <;> assumption),
          Finset.prod_pair hne]
        simp [Ne.symm hne]
      have hdiag : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      have hpre_d : {r : ℤ → ℝ | r t₁ = r t₂} =
          (fun r : ℤ → ℝ => (r t₁, r t₂)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2} := rfl
      rw [hpre_d, ← Measure.map_apply hproj hdiag, hmap, Measure.prod_apply hdiag]
      have hslice : ∀ a : ℝ, tieStepMeasure (Prod.mk a ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := fun a => by
        have hsing : Prod.mk a ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = ({a} : Set ℝ) := by
          ext b; simp [eq_comm]
        rw [hsing]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
      simp_rw [hslice]; simp
  have hae_inj : ∀ᵐ r ∂tiePathMeasure, Function.Injective r := by
    rw [ae_iff]
    have : {r : ℤ → ℝ | ¬ Function.Injective r} =
        ⋃ p : ℤ × ℤ, {r | p.1 ≠ p.2 ∧ r p.1 = r p.2} := by
      ext r; simp [Function.Injective, not_forall, and_comm]
    rw [this]; exact measure_iUnion_null hpair_null
  filter_upwards [hae_mem, hae_inj] with r h1 h2 using ⟨h1, h2⟩

/-! ### 2. Matrix action algebra, unit-step injectivity, and Birkhoff `L¹` convergence -/

lemma sl2MatApp_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    sl2MatApp A (-v) = -sl2MatApp A v := by
  ext <;> dsimp only [sl2MatApp, Prod.fst_neg, Prod.snd_neg] <;> ring

lemma sl2MatApp_detInv_cancel {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ^ 2 = 1) (v : ℝ × ℝ) :
    sl2MatApp (sl2DetInv A) (sl2MatApp A v) = v := by
  have hd : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hd2 : A.det * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 1 := by rw [← hd, ← sq]; exact hA
  ext <;> dsimp only [sl2MatApp, sl2DetInv] <;> simp only [Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  · linear_combination v.1 * hd2
  · linear_combination v.2 * hd2

lemma sl2UnitStep_inj_of_unit {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ^ 2 = 1)
    {u v : ℝ × ℝ} (hu : sl2NormSq2 u = 1) (hv : sl2NormSq2 v = 1)
    (h : sl2UnitStep A u = sl2UnitStep A v) : u = v := by
  set c₁ := sl2Norm2 (sl2MatApp A u)
  set c₂ := sl2Norm2 (sl2MatApp A v)
  set w := sl2UnitStep A v
  have hc₁ : 0 < c₁ := lt_of_lt_of_le
    (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hA)))
    (sl2Norm2_matApp_ge_inv_of_unit hA hu)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le
    (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hA)))
    (sl2Norm2_matApp_ge_inv_of_unit hA hv)
  have hu_eq : u = c₁ • sl2MatApp (sl2DetInv A) w := by
    have h1 := sl2MatApp_eq_norm_smul_unitStep hA hu
    rw [h] at h1
    have h2 := congr_arg (sl2MatApp (sl2DetInv A)) h1
    rwa [sl2MatApp_detInv_cancel hA, sl2MatApp_smul] at h2
  have hv_eq : v = c₂ • sl2MatApp (sl2DetInv A) w := by
    have h2 := congr_arg (sl2MatApp (sl2DetInv A)) (sl2MatApp_eq_norm_smul_unitStep hA hv)
    rwa [sl2MatApp_detInv_cancel hA, sl2MatApp_smul] at h2
  have hnu : sl2Norm2 u = 1 := by simp [sl2Norm2, hu]
  have hnv : sl2Norm2 v = 1 := by simp [sl2Norm2, hv]
  rw [hu_eq, sl2Norm2_smul, abs_of_pos hc₁] at hnu
  rw [hv_eq, sl2Norm2_smul, abs_of_pos hc₂] at hnv
  have hz_ne : sl2Norm2 (sl2MatApp (sl2DetInv A) w) ≠ 0 :=
    fun h0 => by rw [h0, mul_zero] at hnu; norm_num at hnu
  have hc_eq : c₁ = c₂ := mul_right_cancel₀ hz_ne (hnu.trans hnv.symm)
  rw [hu_eq, hv_eq, hc_eq]

lemma twoSided_unit_chain_unique {A : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ t, (A t).det ^ 2 = 1) {u v : ℤ → ℝ × ℝ}
    (hu_unit : ∀ t, sl2NormSq2 (u t) = 1) (hv_unit : ∀ t, sl2NormSq2 (v t) = 1)
    (hu_step : ∀ t, u (t + 1) = sl2UnitStep (A t) (u t))
    (hv_step : ∀ t, v (t + 1) = sl2UnitStep (A t) (v t))
    (h0 : u 0 = v 0) : ∀ t : ℤ, u t = v t := fun t => by
  induction t using Int.induction_on with
  | zero => exact h0
  | succ k ih =>
    rw [hu_step (k : ℤ), hv_step (k : ℤ), ih]
  | pred k ih =>
    refine sl2UnitStep_inj_of_unit (hA (-(k : ℤ) - 1)) (hu_unit _) (hv_unit _) ?_
    rw [← hu_step (-(k : ℤ) - 1), ← hv_step (-(k : ℤ) - 1)]
    simpa only [sub_add_cancel] using ih

/-- Generalized `L¹` convergence under Birkhoff-average domination on a probability space. -/
theorem tendsto_integral_of_birkhoff_dom {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {φ : Ω → ℝ} (hφ_nn : ∀ ω, 0 ≤ φ ω) (hφ_int : Integrable φ μ)
    {gseq : ℕ → Ω → ℝ} (hgseq_meas : ∀ K, 1 ≤ K → AEStronglyMeasurable (gseq K) μ)
    {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hdom : ∀ K, 1 ≤ K → ∀ ω, |gseq K ω| ≤ (∑ j ∈ Finset.range K, φ (T^[j] ω)) / (K : ℝ))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun K => gseq K ω) atTop (𝓝 (g ω))) :
    Tendsto (fun K => ∫ ω, gseq K ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  have hBirk : ∀ (ψ : Ω → ℝ), Integrable ψ μ → ∀ K : ℕ, 1 ≤ K →
      Integrable (fun ω => (∑ j ∈ Finset.range K, ψ (T^[j] ω)) / (K : ℝ)) μ ∧
      (∫ ω, (∑ j ∈ Finset.range K, ψ (T^[j] ω)) / (K : ℝ) ∂μ) = ∫ ω, ψ ω ∂μ := by
    intro ψ hψ K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hterm : ∀ j ∈ Finset.range K, Integrable (fun ω => ψ (T^[j] ω)) μ :=
      fun j _ => (hT.iterate j).integrable_comp_of_integrable hψ
    refine ⟨(integrable_finsetSum _ hterm).div_const (K : ℝ), ?_⟩
    rw [integral_div, integral_finsetSum _ hterm]
    have heq : ∀ j ∈ Finset.range K, (∫ ω, ψ (T^[j] ω) ∂μ) = ∫ ω, ψ ω ∂μ := fun j _ =>
      integral_comp_measurePreserving (hT.iterate j) hψ.aestronglyMeasurable
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hKpos.ne']
  have hgseq_int : ∀ K, 1 ≤ K → Integrable (gseq K) μ := fun K hK =>
    (hBirk φ hφ_int K hK).1.mono' (hgseq_meas K hK)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hdom K hK ω)
  let clamp (R : ℝ) (z : ℝ) : ℝ := max (-R) (min R z)
  have hclamp_cont : ∀ R : ℝ, Continuous (clamp R) := fun R =>
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_res : ∀ {R z : ℝ}, 0 ≤ R → |z - clamp R z| ≤ max 0 (|z| - R) := by
    intro R z hR; dsimp only [clamp]
    rcases le_total z (-R) with h1 | h1
    · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      exact le_trans (by linarith) (le_max_right 0 (-z - R))
    · rcases le_total z R with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact le_max_left 0 _
      · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        exact le_max_right 0 (z - R)
  let tail (m : ℕ) (ω : Ω) : ℝ := max 0 (φ ω - (m : ℝ))
  have htail_int : ∀ m, Integrable (tail m) μ := fun m =>
    (integrable_const 0).sup (hφ_int.sub (integrable_const _))
  have htail_zero : Tendsto (fun m : ℕ => ∫ ω, tail m ω ∂μ) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (F := tail) (f := fun _ : Ω => (0 : ℝ)) φ
      (fun m => (htail_int m).aestronglyMeasurable) hφ_int
      (fun m => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le (hφ_nn ω) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
      (Eventually.of_forall fun ω => tendsto_const_nhds.congr' <| by
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt (φ ω)
        filter_upwards [eventually_ge_atTop m₀] with m hm
        exact (max_eq_left (by linarith [hm₀.trans_le (by exact_mod_cast hm : (m₀ : ℝ) ≤ m)])).symm)
    simpa only [integral_zero] using h0
  have hg_tail_zero : Tendsto (fun m : ℕ => ∫ ω, |g ω - clamp (m : ℝ) (g ω)| ∂μ) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence
      (F := fun m ω => |g ω - clamp (m : ℝ) (g ω)|) (f := fun _ : Ω => (0 : ℝ))
      (fun ω => |g ω|)
      (fun m => (hg_int.aestronglyMeasurable.sub
        ((hclamp_cont _).comp_aestronglyMeasurable hg_int.aestronglyMeasurable)).norm)
      hg_int.norm
      (fun m => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_abs]
        exact (hclamp_res (Nat.cast_nonneg m)).trans
          (max_le (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) m])))
      (Eventually.of_forall fun ω => tendsto_const_nhds.congr' <| by
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt |g ω|
        filter_upwards [eventually_ge_atTop m₀] with m hm
        have hle : |g ω| ≤ (m : ℝ) := hm₀.le.trans (by exact_mod_cast hm)
        rw [abs_le] at hle
        dsimp only [clamp]; rw [min_eq_right hle.2, max_eq_right hle.1, sub_self, abs_zero])
    simpa only [integral_zero] using h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htail_zero (ε / 3) (by linarith)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hg_tail_zero (ε / 3) (by linarith)
  let m := max (max M₁ M₂) 1
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hcl_lim : Tendsto (fun K : ℕ => ∫ ω, clamp (m : ℝ) (gseq (K + 1) ω) ∂μ) atTop
      (𝓝 (∫ ω, clamp (m : ℝ) (g ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (m : ℝ))
      (fun K => (hclamp_cont _).comp_aestronglyMeasurable (hgseq_meas (K + 1) (by omega)))
      (integrable_const (m : ℝ))
      (fun K => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
      (hlim.mono fun ω hω =>
        (((hclamp_cont _).tendsto (g ω)).comp hω).comp (tendsto_add_atTop_nat 1))
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hcl_lim (ε / 3) (by linarith)
  refine ⟨K₀ + 1, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := by omega
  have hclK_int : Integrable (fun ω => clamp (m : ℝ) (gseq K ω)) μ :=
    (integrable_const (m : ℝ)).mono' ((hclamp_cont _).comp_aestronglyMeasurable (hgseq_meas K hK1))
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hclg_int : Integrable (fun ω => clamp (m : ℝ) (g ω)) μ :=
    (integrable_const (m : ℝ)).mono' ((hclamp_cont _).comp_aestronglyMeasurable hg_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hresK : |(∫ ω, gseq K ω ∂μ) - (∫ ω, clamp (m : ℝ) (gseq K ω) ∂μ)| < ε / 3 := by
    rw [← integral_sub (hgseq_int K hK1) hclK_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hpt : ∀ ω, ‖gseq K ω - clamp (m : ℝ) (gseq K ω)‖ ≤
        (∑ j ∈ Finset.range K, tail m (T^[j] ω)) / (K : ℝ) := fun ω => by
      rw [Real.norm_eq_abs]
      refine (hclamp_res hm_nn).trans (max_le ?_ ?_)
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _) (Nat.cast_nonneg K)
      · have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
        have h1 : |gseq K ω| ≤ (m : ℝ) + (∑ j ∈ Finset.range K, tail m (T^[j] ω)) / (K : ℝ) := by
          refine (hdom K hK1 ω).trans ?_
          have hsum : ∑ j ∈ Finset.range K, φ (T^[j] ω) ≤
              ∑ j ∈ Finset.range K, ((m : ℝ) + tail m (T^[j] ω)) :=
            Finset.sum_le_sum fun j _ => by
              dsimp only [tail]; linarith [le_max_right (0 : ℝ) (φ (T^[j] ω) - (m : ℝ))]
          refine (div_le_div_of_nonneg_right hsum hKpos.le).trans_eq ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            add_div, mul_div_cancel_left₀ _ hKpos.ne']
        linarith
    have hle := integral_mono ((hgseq_int K hK1).sub hclK_int).norm
      (hBirk (tail m) (htail_int m) K hK1).1 hpt
    rw [(hBirk (tail m) (htail_int m) K hK1).2] at hle
    have hm1 := hM₁ m (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => le_max_left 0 _)] at hm1
    exact hle.trans_lt hm1
  have hresg : |(∫ ω, clamp (m : ℝ) (g ω) ∂μ) - (∫ ω, g ω ∂μ)| < ε / 3 := by
    rw [abs_sub_comm, ← integral_sub hg_int hclg_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hm2 := hM₂ m (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hm2
    simpa only [Real.norm_eq_abs] using hm2
  have hmid : |(∫ ω, clamp (m : ℝ) (gseq K ω) ∂μ) - (∫ ω, clamp (m : ℝ) (g ω) ∂μ)| < ε / 3 := by
    have hk := hK₀ (K - 1) (by omega)
    rwa [Nat.sub_add_cancel hK1, Real.dist_eq] at hk
  rw [Real.dist_eq]
  calc |(∫ ω, gseq K ω ∂μ) - (∫ ω, g ω ∂μ)|
      = |((∫ ω, gseq K ω ∂μ) - (∫ ω, clamp (m : ℝ) (gseq K ω) ∂μ)) +
          ((∫ ω, clamp (m : ℝ) (gseq K ω) ∂μ) - (∫ ω, clamp (m : ℝ) (g ω) ∂μ)) +
          ((∫ ω, clamp (m : ℝ) (g ω) ∂μ) - (∫ ω, g ω ∂μ))| := congr_arg abs (by ring)
    _ ≤ |(∫ ω, gseq K ω ∂μ) - (∫ ω, clamp (m : ℝ) (gseq K ω) ∂μ)| +
          |(∫ ω, clamp (m : ℝ) (gseq K ω) ∂μ) - (∫ ω, clamp (m : ℝ) (g ω) ∂μ)| +
          |(∫ ω, clamp (m : ℝ) (g ω) ∂μ) - (∫ ω, g ω ∂μ)| := abs_add_three _ _ _
    _ < ε := by linarith

/-! ### 3. Pointwise height cocycle `S.liftH` on `LiftState X` -/

namespace InvertibleSL2System

variable {X : Type*} [MeasurableSpace X] (S : InvertibleSL2System X)

noncomputable def liftStepLog (ω : LiftState X) (t : ℤ) : ℝ :=
  Real.log (sl2Norm2 (sl2MatApp (S.M_clean (ω.1 t)) (unitizeFallback (ω.2.1 t))))

noncomputable def liftH (ω : LiftState X) (t : ℤ) : ℝ :=
  if 0 ≤ t then ∑ j ∈ Finset.range t.toNat, S.liftStepLog ω (j : ℤ)
  else - ∑ j ∈ Finset.range (-t).toNat, S.liftStepLog ω (-((j + 1 : ℕ) : ℤ))

lemma measurable_liftStepLog (t : ℤ) : Measurable fun ω : LiftState X => S.liftStepLog ω t := by
  have hxt : Measurable fun ω : LiftState X => ω.1 t :=
    (measurable_pi_apply (X := fun _ : ℤ => X) t).comp measurable_fst
  have het : Measurable fun ω : LiftState X => ω.2.1 t :=
    (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) t).comp (measurable_fst.comp measurable_snd)
  have hM := S.measurable_M_clean.comp hxt
  rw [measurable_matrix_iff] at hM
  have hu := measurable_unitizeFallback.comp het
  have happ : Measurable fun ω : LiftState X =>
      sl2MatApp (S.M_clean (ω.1 t)) (unitizeFallback (ω.2.1 t)) :=
    (((hM 0 0).mul hu.fst).add ((hM 0 1).mul hu.snd)).prodMk
      (((hM 1 0).mul hu.fst).add ((hM 1 1).mul hu.snd))
  exact Real.measurable_log.comp
    ((by unfold sl2Norm2 sl2NormSq2; fun_prop : Continuous sl2Norm2).measurable.comp happ)

lemma measurable_liftH (t : ℤ) : Measurable fun ω : LiftState X => S.liftH ω t := by
  dsimp only [liftH]; split_ifs
  · exact Finset.measurable_sum _ fun j _ => S.measurable_liftStepLog (j : ℤ)
  · exact (Finset.measurable_sum _ fun j _ => S.measurable_liftStepLog _).neg

lemma liftH_zero (ω : LiftState X) : S.liftH ω 0 = 0 := by simp [liftH]

lemma liftH_step (ω : LiftState X) (t : ℤ) :
    S.liftH ω (t + 1) - S.liftH ω t = S.liftStepLog ω t := by
  rcases le_or_gt 0 t with ht | ht
  · have ht1 : 0 ≤ t + 1 := by omega
    have hnat : (t + 1).toNat = t.toNat + 1 := by omega
    have hcast : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht
    simp only [liftH, ht, ht1, ↓reduceIte, hnat, Finset.sum_range_succ, hcast, add_sub_cancel_left]
  · rcases eq_or_lt_of_le (by omega : t ≤ -1) with rfl | hlt
    · simp [liftH]
    · have ht1 : ¬ (0 ≤ t + 1) := by omega
      have ht0 : ¬ (0 ≤ t) := by omega
      have hnat : (-t).toNat = (-(t + 1)).toNat + 1 := by omega
      have hcast : -(((-(t + 1)).toNat + 1 : ℕ) : ℤ) = t := by omega
      simp only [liftH, ht1, ht0, ↓reduceIte, hnat, Finset.sum_range_succ, hcast]; ring

lemma liftH_shift_one (ω : LiftState X) (i : ℤ) :
    S.liftH (liftShift ω) i = S.liftH ω (i + 1) - S.liftH ω 1 := by
  induction i using Int.induction_on with
  | zero => simp [liftH_zero]
  | succ k ih =>
    have hs1 := S.liftH_step (liftShift ω) (k : ℤ)
    have hs2 := S.liftH_step ω ((k : ℤ) + 1)
    change S.liftH (liftShift ω) ((k : ℤ) + 1) - S.liftH (liftShift ω) (k : ℤ) =
      S.liftStepLog ω ((k : ℤ) + 1) at hs1
    linarith
  | pred k ih =>
    have hs1 := S.liftH_step (liftShift ω) (-(k : ℤ) - 1)
    have hs2 := S.liftH_step ω (-(k : ℤ))
    change S.liftH (liftShift ω) (-(k : ℤ) - 1 + 1) - S.liftH (liftShift ω) (-(k : ℤ) - 1) =
      S.liftStepLog ω (-(k : ℤ) - 1 + 1) at hs1
    rw [sub_add_cancel] at hs1
    rw [show (-(k : ℤ) - 1 : ℤ) + 1 = -(k : ℤ) by omega]
    linarith

lemma liftH_iterate (ω : LiftState X) (n : ℕ) (i : ℤ) :
    S.liftH (liftShift^[n] ω) i = S.liftH ω (i + (n : ℤ)) - S.liftH ω (n : ℤ) := by
  induction n generalizing i with
  | zero => simp [liftH_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', S.liftH_shift_one (liftShift^[k] ω) i,
      ih (i + 1), ih 1, show i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) by omega,
      show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by omega]
    ring

lemma abs_liftH_step_le (ω : LiftState X) (t : ℤ) :
    |S.liftH ω (t + 1) - S.liftH ω t| ≤ Real.log (sl2OpNorm (S.M_clean (ω.1 t))) := by
  rw [S.liftH_step]
  dsimp only [liftStepLog]
  set A := S.M_clean (ω.1 t)
  set u := unitizeFallback (ω.2.1 t)
  have hd : A.det ^ 2 = 1 := S.det_sq_M_clean _
  have hu : sl2NormSq2 u = 1 := sl2NormSq2_unitizeFallback _
  have hA1 : 1 ≤ sl2OpNorm A := sl2OpNorm_ge_one_of_det_sq_one hd
  have hApos : 0 < sl2OpNorm A := lt_of_lt_of_le zero_lt_one hA1
  have hlo : (sl2OpNorm A)⁻¹ ≤ sl2Norm2 (sl2MatApp A u) := sl2Norm2_matApp_ge_inv_of_unit hd hu
  have hhi : sl2Norm2 (sl2MatApp A u) ≤ sl2OpNorm A := by
    simpa [sl2Norm2, hu] using sl2Norm2_matApp_le A u
  rw [abs_le]
  exact ⟨by rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr hApos) hlo,
    Real.log_le_log (lt_of_lt_of_le (inv_pos.mpr hApos) hlo) hhi⟩

end InvertibleSL2System

end SmallParameterStandardMap.TwoPeak.R18
