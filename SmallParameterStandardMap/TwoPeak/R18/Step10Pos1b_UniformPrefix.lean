module

public import SmallParameterStandardMap.TwoPeak.R18.Step10Pos1_AnchorLimits

@[expose] public section

/-!
# R18 Step 10. Uniformity of all finite prefixes

We pass the bounded Lipschitz test estimate to the joint law of the scale, column
coordinates and row coordinates in any almost surely convergent coupling. Unpacking
the product cube separates both zeroth coordinates from the remaining fresh lists.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology

noncomputable section

namespace AnchorPosLimit

/-! ## Identification of two limiting laws by bounded Lipschitz tests -/

private lemma ext_bounded_lipschitz {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : Y → ℝ, LipschitzWith 1 f → (∀ y, |f y| ≤ 1) →
      ∫ y, f y ∂μ = ∫ y, f y ∂ν) : μ = ν := by
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed ?_ (by simp)
  · rw [BorelSpace.measurable_eq (α := Y), borel_eq_generateFrom_isClosed]
  intro F hF
  let δ : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hd (n : ℕ) : 0 < δ n := Nat.one_div_pos_of_nat
  have hl : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ F) (measure_ne_top ν F)).mp
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_integral_thickenedIndicator_of_isClosed μ hF hd hl)
    (tendsto_integral_thickenedIndicator_of_isClosed ν hF hd hl) ?_
  filter_upwards with n
  let g := thickenedIndicator (hd n) F
  have hLip : LipschitzWith 1 (fun y => δ n * (g y : ℝ)) := by
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (hd n), ← NNReal.dist_eq]
    have hxy := (lipschitzWith_thickenedIndicator (hd n) F).dist_le_mul x y
    rw [NNReal.coe_inv, Real.coe_toNNReal _ (hd n).le] at hxy
    exact (mul_le_mul_of_nonneg_left hxy (hd n).le).trans_eq (mul_inv_cancel_left₀ (hd n).ne' _)
  have hb (y : Y) : |δ n * (g y : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (hd n).le (g y).coe_nonneg)]
    have hδ : δ n ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr (by simp)
    have hy : (g y : ℝ) ≤ 1 := by exact_mod_cast thickenedIndicator_le_one (hd n) F y
    exact (mul_le_mul_of_nonneg_left hy (hd n).le).trans (by rw [mul_one]; exact hδ)
  have he := h _ hLip hb
  rw [integral_const_mul, integral_const_mul] at he
  exact mul_left_cancel₀ (hd n).ne' he

/-- Two almost surely converging families have the same limit law if each bounded
Lipschitz test has asymptotically equal expectations. The two coupling spaces may differ. -/
lemma map_eq_of_tests {X X' Y : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure X'} [IsProbabilityMeasure ν]
    {f : X → Y} {g : X' → Y} (hf : Measurable f) (hg : Measurable g)
    {F : ℕ → X → Y} {G : ℕ → X' → Y}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (lf : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (lg : ∀ᵐ x ∂ν, Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (ht : ∀ φ : Y → ℝ, LipschitzWith 1 φ → (∀ y, |φ y| ≤ 1) →
      ∀ᶠ n in atTop, |(∫ x, φ (F n x) ∂μ) - ∫ x, φ (G n x) ∂ν| ≤ ε n) :
    μ.map f = ν.map g := by
  apply ext_bounded_lipschitz
  intro φ hφ hb
  have hm := hφ.continuous.measurable
  rw [integral_map hf.aemeasurable hm.aestronglyMeasurable,
    integral_map hg.aemeasurable hm.aestronglyMeasurable]
  have h₁ : Tendsto (fun n => ∫ x, φ (F n x) ∂μ) atTop (𝓝 (∫ x, φ (f x) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hm.comp (hF n)).aestronglyMeasurable) (integrable_const _)
      (fun _ => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hb _)
      (lf.mono fun _ hx => (hφ.continuous.tendsto _).comp hx)
  have h₂ : Tendsto (fun n => ∫ x, φ (G n x) ∂ν) atTop (𝓝 (∫ x, φ (g x) ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hm.comp (hG n)).aestronglyMeasurable) (integrable_const _)
      (fun _ => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hb _)
      (lg.mono fun _ hx => (hφ.continuous.tendsto _).comp hx)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto (h₁.sub h₂).abs hε (ht φ hφ hb)))

/-! ## Splitting the uniform cube -/

abbrev unitLaw : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

local instance : IsProbabilityMeasure unitLaw :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩

lemma cube_pi (m : ℕ) : unifCube m = Measure.pi (fun _ : Fin m => unitLaw) := by
  unfold unifCube
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact (Measure.pi_eq fun s hs => measPow_univ_pi unitLaw m s hs).symm

private def splitCoord (m : ℕ) (z : Fin (2 * m) → ℝ) : (Fin m → ℝ) × (Fin m → ℝ) :=
  (fun j => z ⟨j.val, by omega⟩, fun i => z ⟨m + i.val, by omega⟩)

private lemma splitCoord_mp (m : ℕ) :
    MeasurePreserving (splitCoord m) (unifCube (2 * m)) ((unifCube m).prod (unifCube m)) := by
  rw [cube_pi, cube_pi]
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)
  have h := (measurePreserving_piCongrLeft (α := fun _ => ℝ)
    (fun _ : Fin (2 * m) => unitLaw) e).symm
  exact (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin m ⊕ Fin m => ℝ)
    (fun _ => unitLaw)).comp h


private lemma splitCoord_test {m : ℕ}
    {φ : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ} (hl : LipschitzWith 1 φ)
    (hb : ∀ x, |φ x| ≤ 1) (a : ℝ) : IsBLTest (fun z => φ (a, splitCoord m z)) := by
  refine ⟨hl.continuous.measurable.comp (measurable_const.prodMk (splitCoord_mp m).measurable),
    fun _ => hb _, fun z w => ?_⟩
  have h := hl.dist_le_mul (a, splitCoord m z) (a, splitCoord m w)
  rw [Real.dist_eq, NNReal.coe_one, one_mul, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
    Prod.dist_eq] at h
  have hnn : 0 ≤ ∑ i, |z i - w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he (j : Fin (2 * m)) : dist (z j) (w j) ≤ ∑ i, |z i - w i| := by
    rw [Real.dist_eq]
    exact Finset.single_le_sum (f := fun i => |z i - w i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact h.trans (max_le ((dist_pi_le_iff hnn).mpr fun _ => he _)
    ((dist_pi_le_iff hnn).mpr fun _ => he _))

/-- Integrals of measurable observations pull back along a realization of the law. -/
lemma integral_of_mp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (h : MeasurePreserving f μ ν)
    {ψ : Y → ℝ} (hψ : Measurable ψ) :
    (∫ x, ψ (f x) ∂μ) = ∫ y, ψ y ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hψ.aestronglyMeasurable]

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
  {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
  {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
  {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
  {Ω : Type*} [MeasurableSpace Ω] {A : AsymptoticMainArraySeq L SD_all S}
  {π : Measure Ω} [IsProbabilityMeasure π] {sub : ℕ → ℕ}
  {M : ∀ n, Ω → MainOmega (sub n)} {c : Ω → ℝ} {u v : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure π] in
/-- The scale remains in the closed dyadic range after taking limits. -/
lemma scale_mem (H : AnchorPosLimit A π sub M c u v)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C) :
    ∀ᵐ ω ∂π, c ω ∈ Icc (1 : ℝ) 2 := by
  have hs (n : ℕ) : ∀ᵐ w ∂A.mainLaw n, r15MainC w ∈ Icc (1 : ℝ) 2 := by
    filter_upwards [(A.mainLaw_props hℓ_nn hℓ_lt n).2.2.2.2.1] with w hw
    obtain ⟨idx, hi, hd, ht, _⟩ := hw
    have h := A.hI_spec n idx hi
    have hx := h.2.2.2.2.1 ht
    have hd' := r15OffsetDepth_spec h.2.2.1 hx.1 hx.2
    unfold r15MainC
    rw [hd]
    exact ⟨hd'.2.1, hd'.2.2.1.le⟩
  filter_upwards [H.lim_c, ae_all_iff.mpr fun n =>
    (H.law n).quasiMeasurePreserving.ae (hs (sub n))] with ω hc hω
  exact isClosed_Icc.mem_of_tendsto hc (Eventually.of_forall hω)

private abbrev Prefix (m : ℕ) := ℝ × (Fin m → ℝ) × (Fin m → ℝ)

private def stagePrefix (A : AsymptoticMainArraySeq L SD_all S) (m n : ℕ)
    (w : MainOmega n) : Prefix m :=
  (r15MainC w, (fun i => A.posU n i.val w), fun i => A.posV n i.val w)

private lemma stagePrefix_meas (A : AsymptoticMainArraySeq L SD_all S) (m n : ℕ) :
    Measurable (stagePrefix A m n) :=
  (measurable_r15MainC n).prodMk ((measurable_pi_iff.mpr fun i : Fin m => A.measurable_posU n i.val).prodMk
    (measurable_pi_iff.mpr fun i : Fin m => A.measurable_posV n i.val))

private lemma stagePrefix_bound (A : AsymptoticMainArraySeq L SD_all S)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {m n : ℕ} (hm : m ≤ n + 2) {φ : Prefix m → ℝ}
    (hl : LipschitzWith 1 φ) (hb : ∀ x, |φ x| ≤ 1) :
    |(∫ w, φ (stagePrefix A m n w) ∂A.mainLaw n) -
      ∫ p, φ (r15MainC p.1, p.2) ∂(A.mainLaw n).prod ((unifCube m).prod (unifCube m))|
        ≤ (1 / 2 : ℝ) ^ n := by
  let Z := splitCoord m ∘ restrictArrayZ m (n+2) hm
  have hZ : MeasurePreserving Z (unifCube (2 * (n + 2))) ((unifCube m).prod (unifCube m)) :=
    (splitCoord_mp m).comp ⟨measurable_restrictArrayZ _ _ hm, unifCube_map_restrictArrayZ hm⟩
  have hφ := hl.continuous.measurable
  have hs := (A.mainLaw_props hℓ_nn hℓ_lt n).2.2.2.2.2 (fun a z => φ (a, Z z))
    (hφ.comp (measurable_fst.prodMk (hZ.measurable.comp measurable_snd)))
    (fun a => isBLTest_comp_restrictArrayZ hm (splitCoord_test hl hb a))
  have hL (w : MainOmega n) : stagePrefix A m n w = (r15MainC w, Z (A.posZ n w)) := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · simp only [stagePrefix, Z, splitCoord, Function.comp_apply, restrictArrayZ,
        AsymptoticMainArraySeq.posU, i.isLt, i.isLt.trans_le hm, ↓reduceDIte]
    · simp only [stagePrefix, Z, splitCoord, Function.comp_apply, restrictArrayZ,
        AsymptoticMainArraySeq.posV, i.isLt.trans_le hm, Nat.not_lt.mpr (Nat.le_add_right m i.val),
        Nat.add_sub_cancel_left, ↓reduceDIte]
  have hR (w : MainOmega n) :
      (∫ z, φ (r15MainC w, z) ∂(unifCube m).prod (unifCube m)) =
      ∫ z, φ (r15MainC w, Z z) ∂unifCube (2 * (n + 2)) :=
    (integral_of_mp hZ (hφ.comp (measurable_const.prodMk measurable_id))).symm
  have : IsProbabilityMeasure (A.mainLaw n) := (A.mainLaw_props hℓ_nn hℓ_lt n).1
  rw [integral_prod (μ := A.mainLaw n) (ν := (unifCube m).prod (unifCube m))
    (fun p => φ (r15MainC p.1, p.2)) (Integrable.of_bound
    (hφ.comp (((measurable_r15MainC n).comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    1 (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hb _))]
  simp_rw [hL, hR]
  exact hs

/-- Every finite prefix, including the anchors, is uniform independently of the scale. -/
theorem prefix_law (H : AnchorPosLimit A π sub M c u v)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (m : ℕ) : MeasurePreserving
      (fun ω => (c ω, (fun i : Fin m => u i.val ω), fun j : Fin m => v j.val ω))
      π ((π.map c).prod ((unifCube m).prod (unifCube m))) := by
  let ρ := (unifCube m).prod (unifCube m)
  have hm : Measurable fun ω => (c ω, (fun i : Fin m => u i.val ω), fun j : Fin m => v j.val ω) :=
    H.meas_c.prodMk ((measurable_pi_iff.mpr fun i : Fin m => H.meas_u i.val).prodMk
      (measurable_pi_iff.mpr fun j : Fin m => H.meas_v j.val))
  refine ⟨hm, ?_⟩
  have hprod : MeasurePreserving (Prod.map c id) (π.prod ρ) ((π.map c).prod ρ) :=
    (show MeasurePreserving c π (π.map c) from ⟨H.meas_c, rfl⟩).prod (MeasurePreserving.id ρ)
  have herr : Tendsto (fun n => (1 / 2 : ℝ) ^ sub n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp H.mono.tendsto_atTop
  let Cn (n : ℕ) := r15MainC ∘ M n
  have hCn (n : ℕ) : Measurable (Cn n) := (measurable_r15MainC _).comp (H.law n).measurable
  refine Eq.trans (map_eq_of_tests hm hprod.measurable
    (fun n => (stagePrefix_meas A m (sub n)).comp (H.law n).measurable)
    (fun n => (hCn n).prodMap measurable_id) ?_ ?_ herr ?_) hprod.map_eq
  · filter_upwards [H.lim_c, ae_all_iff.mpr H.lim_u, ae_all_iff.mpr H.lim_v] with ω hc hu hv
    exact hc.prodMk_nhds ((tendsto_pi_nhds.mpr fun i : Fin m => hu i.val).prodMk_nhds
      (tendsto_pi_nhds.mpr fun j : Fin m => hv j.val))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae H.lim_c] with p hc
    exact hc.prodMk_nhds tendsto_const_nhds
  · intro φ hl hb
    filter_upwards [H.mono.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn
    have h₁ := integral_of_mp (H.law n) (hl.continuous.measurable.comp (stagePrefix_meas A m (sub n)))
    have h₂ := integral_of_mp ((H.law n).prod (MeasurePreserving.id ρ))
      (hl.continuous.measurable.comp ((measurable_r15MainC _).prodMap measurable_id))
    exact (congrArg abs (congrArg₂ (· - ·) h₁ h₂)).trans_le
      (stagePrefix_bound A hℓ_nn hℓ_lt (by omega : m ≤ sub n + 2) hl hb)


/-! ## Separating the base point in each list -/

private lemma splitZero (m : ℕ) :
    MeasurePreserving (fun z : Fin (m+1) → ℝ => (z 0, fun i : Fin m => z i.succ))
      (unifCube (m+1)) (unitLaw.prod (unifCube m)) := by
  refine MeasurePreserving.symm (finConsEquiv ℝ m) ⟨(finConsEquiv ℝ m).measurable, ?_⟩
  unfold unifCube
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact (measPow_succ unitLaw m).symm

private lemma regroup (m : ℕ) :
    MeasurePreserving (fun p => ((p.1.1, p.2.1), p.1.2, p.2.2))
      ((unitLaw.prod (unifCube m)).prod (unitLaw.prod (unifCube m)))
      ((unitLaw.prod unitLaw).prod ((unifCube m).prod (unifCube m))) := by
  let ρ := unifCube m
  have hs : MeasurePreserving (fun p => (p.2.1, p.1, p.2.2))
      (ρ.prod (unitLaw.prod ρ)) (unitLaw.prod (ρ.prod ρ)) :=
    (measurePreserving_prodAssoc unitLaw ρ ρ).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp
        (measurePreserving_prodAssoc ρ unitLaw ρ).symm)
  exact (measurePreserving_prodAssoc unitLaw unitLaw (ρ.prod ρ)).symm.comp
    (((MeasurePreserving.id unitLaw).prod hs).comp
      (measurePreserving_prodAssoc unitLaw ρ (unitLaw.prod ρ)))

/-- The fresh row and column lists are mutually independent and independent of the scale
and both zeroth coordinates. The lists are given in row, column order. -/
theorem fresh_law (H : AnchorPosLimit A π sub M c u v)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (m : ℕ) : MeasurePreserving
      (fun ω => ((c ω, v 0 ω, u 0 ω), (fun i : Fin m => v (i.val + 1) ω),
        fun j : Fin m => u (j.val + 1) ω)) π
      ((π.map (fun ω => (c ω, v 0 ω, u 0 ω))).prod ((unifCube m).prod (unifCube m))) := by
  have h₀ := (regroup m).comp (((splitZero m).prod (splitZero m)).comp Measure.measurePreserving_swap)
  have h₁ := (measurePreserving_prodAssoc (π.map c) (unitLaw.prod unitLaw)
    ((unifCube m).prod (unifCube m))).symm.comp
      (((MeasurePreserving.id (π.map c)).prod h₀).comp (H.prefix_law hℓ_nn hℓ_lt (m + 1)))
  have hbase : π.map (fun ω => (c ω, v 0 ω, u 0 ω)) = (π.map c).prod (unitLaw.prod unitLaw) :=
    (measurePreserving_fst.comp h₁).map_eq
  rw [hbase]
  exact h₁

private lemma cube_away {m : ℕ} (i : Fin m) :
    ∀ᵐ z ∂unifCube (m + 1), z 0 ∈ Ioo (0 : ℝ) 1 ∧ z i.succ ∈ Ioo (0 : ℝ) 1 ∧ z i.succ ≠ z 0 := by
  have h : ∀ᵐ p ∂unitLaw.prod (unifCube m),
      p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 i ∈ Ioo (0 : ℝ) 1 ∧ p.2 i ≠ p.1 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · have he : Measurable fun p : ℝ × (Fin m → ℝ) => p.2 i := measurable_snd.eval
      exact (measurable_fst (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))).inter
        ((he (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))).inter
          (measurableSet_eq_fun he measurable_fst).compl)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [cube_pi]
    filter_upwards [(measurePreserving_eval (fun _ : Fin m => unitLaw) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioo), Measure.ae_eval_ne (fun _ : Fin m => unitLaw) i x]
      with z hz hn
    exact ⟨hx, hz, hn⟩
  exact (splitZero m).quasiMeasurePreserving.ae h

private lemma paired_ae {m : ℕ} (ν : Measure ℝ) {p : (Fin m → ℝ) → Prop}
    (h : ∀ᵐ z ∂unifCube m, p z) :
    ∀ᵐ z ∂ν.prod ((unifCube m).prod (unifCube m)), p z.2.1 ∧ p z.2.2 :=
  Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h))

lemma regular_coords (H : AnchorPosLimit A π sub M c u v)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C) :
    ∀ᵐ ω ∂π, ∀ i, (u 0 ω ∈ Ioo (0 : ℝ) 1 ∧ u (i+1) ω ∈ Ioo (0 : ℝ) 1 ∧ u (i+1) ω ≠ u 0 ω) ∧
      (v 0 ω ∈ Ioo (0 : ℝ) 1 ∧ v (i+1) ω ∈ Ioo (0 : ℝ) 1 ∧ v (i+1) ω ≠ v 0 ω) := by
  refine ae_all_iff.mpr fun i => ?_
  have h := cube_away (⟨i, Nat.lt_succ_self i⟩ : Fin (i+1))
  exact (H.prefix_law hℓ_nn hℓ_lt (i+1+1)).quasiMeasurePreserving.ae (paired_ae (π.map c) h)


/-- Open interval support of all fresh positions, simultaneously. -/
theorem intervals_sub (H : AnchorPosLimit A π sub M c u v)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C) :
    ∀ᵐ ω ∂π, -3 ≤ -c ω * v 0 ω ∧ -c ω * v 0 ω < c ω * (1 - v 0 ω) ∧ c ω * (1 - v 0 ω) ≤ 3 ∧
      -3 ≤ -c ω * u 0 ω ∧ -c ω * u 0 ω < c ω * (1 - u 0 ω) ∧ c ω * (1 - u 0 ω) ≤ 3 ∧
      (∀ i, c ω * (v (i+1) ω - v 0 ω) ∈ Ioo (-c ω * v 0 ω) (c ω * (1 - v 0 ω))) ∧
      (∀ j, c ω * (u (j+1) ω - u 0 ω) ∈ Ioo (-c ω * u 0 ω) (c ω * (1 - u 0 ω))) := by
  filter_upwards [H.scale_mem hℓ_nn hℓ_lt, H.regular_coords hℓ_nn hℓ_lt] with ω hc hx
  have h {a d : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1 ∧ d ∈ Ioo (0 : ℝ) 1 ∧ d ≠ a) :=
    (anchor_rescaled_interval_and_collision_bound (a := 0) (b := 0)
      hc.1 hc.2 ha.1 ha.2.1 (le_refl 1)).1
  obtain ⟨ha, hb, hd, he, _⟩ := h (hx 0).2
  obtain ⟨ha', hb', hd', he', _⟩ := h (hx 0).1
  exact ⟨ha, hb.trans hd, he, ha', hb'.trans hd', he',
    fun i => (h (hx i).2).2.2.2.2.2, fun j => (h (hx j).1).2.2.2.2.2⟩

/-- Neither fresh list hits the anchor, even after rescaling. -/
theorem positions_ne_zero (H : AnchorPosLimit A π sub M c u v)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C) :
    ∀ᵐ ω ∂π, (∀ i, c ω * (v (i+1) ω - v 0 ω) ≠ 0) ∧
      (∀ j, c ω * (u (j+1) ω - u 0 ω) ≠ 0) := by
  filter_upwards [H.scale_mem hℓ_nn hℓ_lt, H.regular_coords hℓ_nn hℓ_lt] with ω hc hx
  have h0 := (zero_lt_one.trans_le hc.1).ne'
  exact ⟨fun i => mul_ne_zero h0 (sub_ne_zero.mpr (hx i).2.2.2),
    fun j => mul_ne_zero h0 (sub_ne_zero.mpr (hx j).1.2.2)⟩

end AnchorPosLimit

end

end SmallParameterStandardMap.TwoPeak.R18
