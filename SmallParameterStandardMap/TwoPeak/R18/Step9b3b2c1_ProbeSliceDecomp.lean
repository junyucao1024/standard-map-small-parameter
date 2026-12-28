module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2b_StageProbeGeometry

@[expose] public section

/-!
# `R18` Step 9b3b2c1: Probe Slice Decompositions & Windowed Entropy Helpers (`R14` L111–125)

Provides the reusable infrastructure for the `X`-probe strip separation bound and tiny `P`-probe
band convergence bound in `Step9b3b2c2_ProbeSeparationBounds`:
1. `condCopyListKernel_map_pair`: projects any `m`-copy conditional list onto any distinct pair
   `i ≠ j` with exact law `(μ.map Φ) ⊗ₘ condCopyListKernel μ Φ 2` (`k = 1`, universal constant!).
2. `sum_axisSubLaw_deficiency_window_le`: lifts `sum_axisEnt_window_diff_le` directly to
   `axisSubLaw` conditional entropy deficiencies for any `sheetRectMeas`-dominated slice `S`.
3. `sum_weighted_sqrt_le`, `volume_preimage_ceil_linear_le`, and `tendsto_linear_div_two_pow_zero`:
   finite-sum Jensen inequality, Lebesgue measure bound `≤ log 2 / c` for level sets of
   `t ↦ ⌈(a + c t) / log 2⌉`, and geometric tail convergence.
4. `r15ActBTheta`, `r15SliceBTheta`, `r15ActBJTheta`, `r15SliceBJTheta`, `r15_domAct_bθ_decomp`,
   and `r15_domAct_bjθ_decomp`: exact finite disjoint slice-product decompositions of
   `A.trimLaw n` and `A.Zact n` matching `sliceMixture_condCopyList_lintegral`.
5. `r15_band_tag_log_card_div_le` and `r15_band_sel_isR14`: uniform `O((1 + b) / 2^b + β)` tag
   entropy rate bound and `IsR14BandSelection` witness for the active band slices.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Pair Projection, Windowed `axisSubLaw` Deficiency, and Analytic Helpers -/

/-- Projecting the `m`-copy conditional list `(μ.map Φ) ⊗ₘ condCopyListKernel μ Φ m` onto any
distinct coordinate pair `i ≠ j` yields the exact `2`-copy law `(μ.map Φ) ⊗ₘ condCopyListKernel μ Φ 2`. -/
lemma condCopyListKernel_map_pair {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {Φ : X → Y} (hΦ : Measurable Φ) (m : ℕ) {i j : Fin m} (hij : i ≠ j) :
    ((μ.map Φ) ⊗ₘ condCopyListKernel μ Φ m).map (fun p => (p.1, ![p.2 i, p.2 j])) =
      (μ.map Φ) ⊗ₘ condCopyListKernel μ Φ 2 := by
  have _hPΦ : IsProbabilityMeasure (μ.map Φ) :=
    ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ]; exact measure_univ⟩
  have hm_pair : Measurable fun v : Fin m → X => ![v i, v j] :=
    measurable_pi_iff.mpr fun l => by
      fin_cases l
      · simpa using measurable_pi_apply i
      · simpa using measurable_pi_apply j
  have hm_proj : Measurable fun p : Y × (Fin m → X) => (p.1, ![p.2 i, p.2 j]) :=
    measurable_fst.prodMk (hm_pair.comp measurable_snd)
  have _hP1 : IsProbabilityMeasure (((μ.map Φ) ⊗ₘ condCopyListKernel μ Φ m).map
      (fun p => (p.1, ![p.2 i, p.2 j]))) :=
    ⟨by rw [Measure.map_apply hm_proj MeasurableSet.univ]; exact measure_univ⟩
  -- First prove fiberwise equality `(condCopyListKernel μ Φ m y).map pair = condCopyListKernel μ Φ 2 y`
  have hfib : ∀ y : Y,
      (condCopyListKernel μ Φ m y).map (fun v : Fin m → X => ![v i, v j]) =
        condCopyListKernel μ Φ 2 y := fun y => by
    have _hPf : IsProbabilityMeasure ((condCopyListKernel μ Φ m y).map (fun v : Fin m → X => ![v i, v j])) :=
      ⟨by rw [Measure.map_apply hm_pair MeasurableSet.univ]; exact measure_univ⟩
    refine Measure.ext_of_generateFrom_of_iUnion
      (C := { t | ∃ T : Fin 2 → Set X, (∀ l, MeasurableSet (T l)) ∧ t = Set.univ.pi T })
      (B := fun _ : ℕ => univ) ?_ ?_ (Set.iUnion_const univ)
      (fun _ => ⟨fun _ => univ, fun _ => MeasurableSet.univ, by ext; simp⟩)
      (fun _ => measure_ne_top _ _) ?_
    · rw [← generateFrom_pi]; congr 1; ext t; simp [eq_comm]
    · rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩ _
      exact ⟨fun l => T₁ l ∩ T₂ l, fun l => (hT₁ l).inter (hT₂ l), by ext v; simp [forall_and]⟩
    · rintro _ ⟨T, hT, rfl⟩
      rw [Measure.map_apply hm_pair (MeasurableSet.univ_pi hT)]
      have hpre : (fun v : Fin m → X => ![v i, v j]) ⁻¹' Set.univ.pi T =
          Set.univ.pi (fun k : Fin m => if k = i then T 0 else if k = j then T 1 else univ) := by
        ext v
        simp only [mem_preimage, mem_univ_pi]
        constructor
        · intro hv k
          by_cases hki : k = i
          · subst hki; simpa using hv 0
          · by_cases hkj : k = j
            · subst hkj; simpa [hki] using hv 1
            · simp [hki, hkj]
        · intro hv l
          fin_cases l
          · simpa using hv i
          · simpa [Ne.symm hij] using hv j
      have hS_m : ∀ k : Fin m, MeasurableSet (if k = i then T 0 else if k = j then T 1 else univ) := fun k => by
        split_ifs
        · exact hT 0
        · exact hT 1
        · exact MeasurableSet.univ
      rw [hpre, condCopyListKernel, condCopyListKernel,
        kernelFinProd_univ_pi _ y _ hS_m, kernelFinProd_univ_pi _ y T hT, Fin.prod_univ_two]
      have hprod : ∏ k : Fin m, condCopyKernel μ Φ y (if k = i then T 0 else if k = j then T 1 else univ) =
          ∏ k ∈ ({i, j} : Finset (Fin m)),
            condCopyKernel μ Φ y (if k = i then T 0 else if k = j then T 1 else univ) := by
        refine (Finset.prod_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]
      rw [hprod, Finset.prod_pair hij]
      simp [hij.symm]
  -- Now compare the two measures on `Y × (Fin 2 → X)` on product rectangles `A ×ˢ B`
  refine Measure.ext_of_generateFrom_of_iUnion
    (C := { s | ∃ (A : Set Y) (B : Set (Fin 2 → X)), MeasurableSet A ∧ MeasurableSet B ∧ s = A ×ˢ B })
    (B := fun _ : ℕ => univ) ?_ ?_ (Set.iUnion_const univ)
    (fun _ => ⟨univ, univ, MeasurableSet.univ, MeasurableSet.univ, by simp⟩)
    (fun _ => measure_ne_top _ _) ?_
  · rw [← generateFrom_prod]; congr 1; ext s; simp [Set.mem_image2, eq_comm]
  · rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by ext p; simp; tauto⟩
  · rintro _ ⟨A, B, hA, hB, rfl⟩
    rw [Measure.map_apply hm_proj (hA.prod hB), Measure.compProd_apply (hm_proj (hA.prod hB)),
      Measure.compProd_apply (hA.prod hB)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ A
    · have h1 : Prod.mk y ⁻¹' ((fun p : Y × (Fin m → X) => (p.1, ![p.2 i, p.2 j])) ⁻¹' (A ×ˢ B)) =
          (fun v : Fin m → X => ![v i, v j]) ⁻¹' B := by ext v; simp [hy]
      have h2 : Prod.mk y ⁻¹' (A ×ˢ B) = B := by ext v; simp [hy]
      rw [h1, h2, ← Measure.map_apply hm_pair hB, hfib y]
    · have h1 : Prod.mk y ⁻¹' ((fun p : Y × (Fin m → X) => (p.1, ![p.2 i, p.2 j])) ⁻¹' (A ×ˢ B)) = ∅ := by
        ext v; simp [hy]
      have h2 : Prod.mk y ⁻¹' (A ×ˢ B) = ∅ := by ext v; simp [hy]
      rw [h1, h2, measure_empty, measure_empty]

/-- Windowed sum of `axisSubLaw` conditional entropy deficiencies for a `sheetRectMeas`-dominated
slice `S` (`R14` L111–116):
`∑ m ∈ Icc n₀ (n₁ - r), M * (r * log 2 - H(sub_{m,r})) ≤ r * M * ((n₁ - n₀) * log 2 - H(sub_{n₀, n₁ - n₀}))`. -/
lemma sum_axisSubLaw_deficiency_window_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {τ : LiftState Torus → ℤ} (hτ : Measurable τ) (s : Fin 4)
    {S : Set (LiftState Torus)} (hS : MeasurableSet S) (hpos : 0 < (SL.ν S).toReal)
    (hmap_le : Measure.map (fun x : LiftState Torus => signedAxisCoord F k s ((liftShiftZ (τ x) x).1 0))
      (SL.ν.restrict S) ≤ sheetRectMeas SD s)
    {n₀ n₁ r : ℕ} (hle : n₀ + r ≤ n₁) :
    ∑ m ∈ Finset.Icc n₀ (n₁ - r),
      (SL.ν S).toReal * ((r : ℝ) * Real.log 2 - condFinEnt (axisSubLaw SL τ s m r S)) ≤
      (r : ℝ) * ((SL.ν S).toReal *
        (((n₁ - n₀ : ℕ) : ℝ) * Real.log 2 - condFinEnt (axisSubLaw SL τ s n₀ (n₁ - n₀) S))) := by
  let lam := sheetRectMeas SD s
  have _hlam_fin : IsFiniteMeasure lam := by dsimp only [lam, sheetRectMeas]; infer_instance
  let ν_one : Unit → Measure (ℝ × ℝ) := fun _ =>
    Measure.map (fun x : LiftState Torus => signedAxisCoord F k s ((liftShiftZ (τ x) x).1 0))
      (SL.ν.restrict S)
  have hsum_le : ∑ u ∈ ({()} : Finset Unit), ν_one u ≤ lam := by simpa only [Finset.sum_singleton] using hmap_le
  obtain ⟨g_fam, hg_m, hg0, hsum1, hwd⟩ := exists_dominated_densities ({()} : Finset Unit) ν_one hsum_le
  let g := g_fam ()
  have hg_meas : Measurable g := hg_m () (Finset.mem_singleton_self ())
  have hg_nn : ∀ p, 0 ≤ g p := hg0 () (Finset.mem_singleton_self ())
  have hg_le1 : ∀ p, g p ≤ 1 := fun p => by simpa only [Finset.sum_singleton] using hsum1 p
  have hwd0 : Measure.map (fun x : LiftState Torus => signedAxisCoord F k s ((liftShiftZ (τ x) x).1 0))
      (SL.ν.restrict S) = lam.withDensity (fun p => ENNReal.ofReal (g p)) := (hwd () (Finset.mem_singleton_self ())).symm
  have hc_pos : 0 < sheetAreaCoeff SD := (sheetAreaCoeff_bounds SD).1
  have hdiff : ∀ m d : ℕ,
      (SL.ν S).toReal * ((d : ℝ) * Real.log 2 - condFinEnt (axisSubLaw SL τ s m d S)) =
        axisEnt lam (m + d) g - axisEnt lam m g := fun m d =>
    condFinEnt_axisSubLaw_eq_axisEnt_diff SL hc_pos hτ s m d hS hg_meas hg_nn hg_le1 hwd0 hpos
  have hmono : ∀ m : ℕ, axisEnt lam m g ≤ axisEnt lam (m + 1) g := fun m => by
    have h1 := hdiff m 1
    have hP_sub : IsProbabilityMeasure (axisSubLaw SL τ s m 1 S) := by
      have := SL.isProb
      have hS_ne0 : SL.ν S ≠ 0 := by intro h0; rw [h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
      have hm_sh : Measurable fun x : LiftState Torus => liftShiftZ (τ x) x := by
        intro A hA
        have heq : (fun x : LiftState Torus => liftShiftZ (τ x) x) ⁻¹' A =
            ⋃ z : ℤ, τ ⁻¹' {z} ∩ liftShiftZ z ⁻¹' A := by
          ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
          exact ⟨fun h => ⟨τ x, rfl, h⟩, fun ⟨z, hz, h⟩ => hz ▸ h⟩
        rw [heq]; exact MeasurableSet.iUnion fun z => (hτ (measurableSet_singleton z)).inter (hA.preimage (measurable_liftShiftZ z))
      have hm_c : Measurable fun x : LiftState Torus => signedAxisCoord F k s ((liftShiftZ (τ x) x).1 0) :=
        (measurable_signedAxisCoord F k s).comp (((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst).comp hm_sh)
      have hm_ax : Measurable fun x : LiftState Torus =>
          let p := signedAxisCoord F k s ((liftShiftZ (τ x) x).1 0)
          ((dyadicFloor m p.1, p.2), dyadicFloorSub m 1 p.1) :=
        (((measurable_dyadicFloor m).comp (measurable_fst.comp hm_c)).prodMk (measurable_snd.comp hm_c)).prodMk
          ((measurable_dyadicFloorSub m 1).comp (measurable_fst.comp hm_c))
      exact ⟨by
        unfold axisSubLaw
        rw [Measure.map_apply hm_ax MeasurableSet.univ, preimage_univ,
          Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
        exact ENNReal.inv_mul_cancel hS_ne0 (measure_ne_top SL.ν S)⟩
    have hle_log : condFinEnt (axisSubLaw SL τ s m 1 S) ≤ Real.log 2 := by
      have hle1 := (condFinEnt_le_finEnt (axisSubLaw SL τ s m 1 S)).trans (finEnt_le_log_card _)
      simpa [Fintype.card_fin] using hle1
    have hnn : 0 ≤ (SL.ν S).toReal * (((1 : ℕ) : ℝ) * Real.log 2 - condFinEnt (axisSubLaw SL τ s m 1 S)) :=
      mul_nonneg hpos.le (by simpa using sub_nonneg.mpr hle_log)
    linarith
  simp_rw [hdiff _ r, hdiff n₀ (n₁ - n₀), show n₀ + (n₁ - n₀) = n₁ by omega]
  exact sum_axisEnt_window_diff_le (fun m => axisEnt lam m g) hmono hle

/-- Finite-sum Jensen inequality `∑ w a * √(f a) ≤ √(∑ w a * f a)` for weights `w ≥ 0`, `∑ w ≤ 1`. -/
lemma sum_weighted_sqrt_le {ι : Type*} (s : Finset ι) {w f : ι → ℝ}
    (hw : ∀ a ∈ s, 0 ≤ w a) (hf : ∀ a ∈ s, 0 ≤ f a) (hw1 : ∑ a ∈ s, w a ≤ 1) :
    ∑ a ∈ s, w a * Real.sqrt (f a) ≤ Real.sqrt (∑ a ∈ s, w a * f a) := by
  set M := ∑ a ∈ s, w a * f a
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun a ha => mul_nonneg (hw a ha) (hf a ha)
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hzero : ∀ a ∈ s, w a * Real.sqrt (f a) = 0 := fun a ha => by
      have hterm0 : w a * f a = 0 := le_antisymm
        ((Finset.single_le_sum (fun b hb => mul_nonneg (hw b hb) (hf b hb)) ha).trans hM0.symm.le)
        (mul_nonneg (hw a ha) (hf a ha))
      rcases mul_eq_zero.mp hterm0 with hwa | hfa
      · simp [hwa]
      · simp [hfa]
    rw [Finset.sum_eq_zero hzero, ← hM0, Real.sqrt_zero]
  · have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hpt : ∀ a ∈ s, w a * Real.sqrt (f a) ≤ w a * (Real.sqrt M / 2) + w a * f a / (2 * Real.sqrt M) :=
      fun a ha => by
        have hsq : 0 ≤ (Real.sqrt (f a) - Real.sqrt M) ^ 2 := sq_nonneg _
        have hexp : (Real.sqrt (f a) - Real.sqrt M) ^ 2 = f a - 2 * Real.sqrt M * Real.sqrt (f a) + M := by
          ring_nf; rw [Real.sq_sqrt (hf a ha), Real.sq_sqrt hM_nn]
        have hle : Real.sqrt (f a) ≤ Real.sqrt M / 2 + f a / (2 * Real.sqrt M) := by
          have h2 : 2 * Real.sqrt M * Real.sqrt (f a) ≤ M + f a := by linarith
          have h3 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt M)
          have hL : 2 * Real.sqrt M * Real.sqrt (f a) / (2 * Real.sqrt M) = Real.sqrt (f a) := by
            field_simp [hsM.ne']
          have hR : (M + f a) / (2 * Real.sqrt M) = Real.sqrt M / 2 + f a / (2 * Real.sqrt M) := by
            have hM_div : M / (2 * Real.sqrt M) = Real.sqrt M / 2 := by
              have hsqM := Real.mul_self_sqrt hM_nn; field_simp [hsM.ne']; nlinarith
            rw [add_div, hM_div]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hle (hw a ha)
        linarith [show w a * (Real.sqrt M / 2 + f a / (2 * Real.sqrt M)) =
          w a * (Real.sqrt M / 2) + w a * f a / (2 * Real.sqrt M) by ring]
    calc ∑ a ∈ s, w a * Real.sqrt (f a)
        ≤ ∑ a ∈ s, (w a * (Real.sqrt M / 2) + w a * f a / (2 * Real.sqrt M)) := Finset.sum_le_sum hpt
      _ = (∑ a ∈ s, w a) * (Real.sqrt M / 2) + M / (2 * Real.sqrt M) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ 1 * (Real.sqrt M / 2) + M / (2 * Real.sqrt M) := by gcongr
      _ = Real.sqrt M := by
          have hM_div : M / (2 * Real.sqrt M) = Real.sqrt M / 2 := by
            have hsqM := Real.mul_self_sqrt hM_nn; field_simp [hsM.ne']; nlinarith
          rw [one_mul, hM_div]; ring

/-- Each level set `{ t ∈ I | ⌈(a + c t) / log 2⌉ = m }` (when `a + c t > 0` on `I`) has Lebesgue
measure `≤ log 2 / c`. -/
lemma volume_preimage_ceil_linear_le {a c : ℝ} (hc : 0 < c) {I : Set ℝ}
    (hpos : ∀ t ∈ I, 0 < a + c * t) (m : ℕ) :
    (volume (I ∩ { t : ℝ | Nat.ceil ((a + c * t) / Real.log 2) = m })).toReal ≤ Real.log 2 / c := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hm0 : m = 0
  · subst hm0
    have hemp : I ∩ { t : ℝ | Nat.ceil ((a + c * t) / Real.log 2) = 0 } = ∅ := by
      ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro ht hceil
      have hle0 : (a + c * t) / Real.log 2 ≤ 0 := Nat.ceil_eq_zero.mp hceil
      exact not_lt.mpr hle0 (div_pos (hpos t ht) hlog2)
    rw [hemp, measure_empty, ENNReal.toReal_zero]; exact div_nonneg hlog2.le hc.le
  · have hsub : I ∩ { t : ℝ | Nat.ceil ((a + c * t) / Real.log 2) = m } ⊆
        Ioc ((((m : ℝ) - 1) * Real.log 2 - a) / c) (((m : ℝ) * Real.log 2 - a) / c) := by
      rintro t ⟨ht, hceil⟩
      have hle_m : (a + c * t) / Real.log 2 ≤ (m : ℝ) := hceil ▸ Nat.le_ceil _
      have hm_lt : (m : ℝ) - 1 < (a + c * t) / Real.log 2 := by
        have h1 : (m - 1 : ℕ) < Nat.ceil ((a + c * t) / Real.log 2) := by rw [hceil]; omega
        have h2 := Nat.lt_ceil.mp h1
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm0), Nat.cast_one]
        rwa [hcast] at h2
      have h1 : ((m : ℝ) - 1) * Real.log 2 < a + c * t := (lt_div_iff₀ hlog2).mp hm_lt
      have h2 : a + c * t ≤ (m : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hle_m
      exact ⟨(div_lt_iff₀ hc).mpr (by linarith), (le_div_iff₀ hc).mpr (by linarith)⟩
    have hvol : volume (Ioc ((((m : ℝ) - 1) * Real.log 2 - a) / c) (((m : ℝ) * Real.log 2 - a) / c)) =
        ENNReal.ofReal (Real.log 2 / c) := by
      rw [Real.volume_Ioc]
      congr 1; field_simp [hc.ne']; ring
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans_eq hvol)
    rwa [ENNReal.toReal_ofReal (div_nonneg hlog2.le hc.le)] at hle

/-- Elementary convergence `(2 + b_min n) / 2^{b_min n} → 0` when `2^{n + 40} ≤ 2^{b_min n}`. -/
lemma tendsto_linear_div_two_pow_zero {b_min : ℕ → ℕ}
    (hb_grow : ∀ n, (2 : ℝ) ^ (n + 40) ≤ (2 : ℝ) ^ b_min n) :
    Tendsto (fun n => (2 + (b_min n : ℝ)) / (2 : ℝ) ^ b_min n) atTop (𝓝 0) := by
  have hb_ge : ∀ n, n + 40 ≤ b_min n := fun n => by
    by_contra hlt; push Not at hlt
    have hlt' : (2 : ℝ) ^ b_min n < (2 : ℝ) ^ (n + 40) :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
    linarith [hb_grow n]
  have hsq_le_pow : ∀ m : ℕ, 40 ≤ m → (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := fun m hm40 => by
    induction m, hm40 using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h2m : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
      push_cast
      have hmR : (40 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
  have hbound : ∀ n, (2 + (b_min n : ℝ)) / (2 : ℝ) ^ b_min n ≤ 4 / ((n : ℝ) + 1) := fun n => by
    set k := b_min n
    have hk_ge : n + 1 ≤ k := by have := hb_ge n; omega
    have h2k : (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := hsq_le_pow k (by have := hb_ge n; omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := hb_ge n; omega)
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h1 : (2 + (k : ℝ)) / (2 : ℝ) ^ k ≤ 4 / (k : ℝ) := by
      rw [div_le_div_iff₀ h2_pos hk_pos]
      have hk40 : (40 : ℝ) ≤ (k : ℝ) := by have := hb_ge n; exact_mod_cast (by omega : 40 ≤ k)
      nlinarith
    have h2 : 4 / (k : ℝ) ≤ 4 / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hk_ge)
    exact h1.trans h2
  refine squeeze_zero (fun n => by positivity) hbound ?_
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv] using h1.const_mul (4 : ℝ)

/-! ## 2. Exact Active Slice Decompositions of `A.trimLaw n` and `A.Zact n` -/

/-- Active `(b, θ)` pairs of `A` at stage `n`. -/
def r15ActBTheta {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) : Finset (ℕ × R15Tag) :=
  (A.I_act n).image fun idx => (idx.1, idx.2.1)

/-- Union of active tile slices at `(b, θ)`. -/
def r15SliceBTheta {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) (a : ℕ × R15Tag) : Set (LiftState Torus) :=
  ⋃ idx ∈ (A.I_act n).filter (fun idx => idx.1 = a.1 ∧ idx.2.1 = a.2),
    r15BandTileSlice (L.SL (S.sub' (A.sub₀ n))) (A.β_seq (A.sub₀ n)) (A.valSel n) (A.J n) idx

/-- Active `(b, j, θ)` triples with strictly positive `SL.ν`-measure. -/
def r15ActBJTheta {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) : Finset (ℕ × ℕ × R15Tag) :=
  ((r15ActBTheta A n).biUnion fun p => (Finset.Ico 8 (A.J n)).image fun j => (p.1, j, p.2)).filter
    fun a => 0 < (L.SL (S.sub' (A.sub₀ n))).ν
      (r15SliceBTheta A n (a.1, a.2.2) ∩ { x | r15JOf (L.SL (S.sub' (A.sub₀ n))) x = a.2.1 })

/-- Slice `r15SliceBTheta A n (b, θ) ∩ { x | r15JOf SL x = j }`. -/
def r15SliceBJTheta {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) (a : ℕ × ℕ × R15Tag) : Set (LiftState Torus) :=
  r15SliceBTheta A n (a.1, a.2.2) ∩ { x | r15JOf (L.SL (S.sub' (A.sub₀ n))) x = a.2.1 }

/-- Volume bounds `(7 / 8) * 2^b ≤ (volume (r15TagTrimIoo (2^b) θ)).toReal ≤ 2 * 2^b` for every
active `(b, θ) ∈ r15ActBTheta A n`. -/
lemma r15TagTrimIoo_vol_bounds {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) {a : ℕ × R15Tag} (ha : a ∈ r15ActBTheta A n) :
    let D_b : ℝ := (2 : ℝ) ^ a.1
    (7 / 8 : ℝ) * D_b ≤ (volume (r15TagTrimIoo D_b a.2)).toReal ∧
    (volume (r15TagTrimIoo D_b a.2)).toReal ≤ 2 * D_b ∧
    0 < volume (r15TagTrimIoo D_b a.2) ∧
    volume (r15TagTrimIoo D_b a.2) < ⊤ ∧
    r15TagTrimIoo D_b a.2 ⊆ Ioo ((1 / 32 : ℝ) * D_b) (2 * D_b) ∧
    D_b - 1 / D_b ≤ a.2.bHat D_b ∧ a.2.bHat D_b < 2 * D_b := by
  intro D_b
  set SL := L.SL (S.sub' (A.sub₀ n)); set β := A.β_seq (A.sub₀ n)
  rcases Finset.mem_image.mp ha with ⟨idx, hi, hidx_eq⟩
  have hsp := A.hI_spec n idx hi
  have hb_eq : idx.1 = a.1 := congrArg Prod.fst hidx_eq
  have hθ_eq : idx.2.1 = a.2 := congrArg Prod.snd hidx_eq
  have hne : (r15BandTileSlice SL β (A.valSel n) (A.J n) idx).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : 0 < SL.ν (r15BandTileSlice SL β (A.valSel n) (A.J n) idx) := hsp.2.2.2.1
    rw [hemp, measure_empty] at h0; exact lt_irrefl 0 h0
  rw [hb_eq, hθ_eq] at hsp
  have hDb128 : (128 : ℝ) ≤ D_b := hsp.2.2.1
  have hDb_pos : (0 : ℝ) < D_b := by linarith
  rcases hne with ⟨x, hx⟩
  have hDb_x : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_b := by
    dsimp only [D_b]; rw [← hb_eq]; exact hx.1.1.2.1
  have hθ_x : r15TagOf SL β x = a.2 := hθ_eq ▸ hx.1.2
  have hb1 : 1 ≤ (valleySmallerRise (SL.H x) x.2.2).toReal := by
    have h1 := ENNReal.toReal_strict_mono hx.1.1.1.1.2.2.1.ne
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_right _ 100)) hx.1.1.1.1.2.1)
    rw [ENNReal.toReal_ofReal (by norm_num)] at h1; linarith
  have hdb_sp := dyadicBand_spec hb1
  rw [hDb_x] at hdb_sp
  have hbin : Int.floor ((valleySmallerRise (SL.H x) x.2.2).toReal * D_b) = a.2.b_bin := by
    have := congrArg R15Tag.b_bin hθ_x; dsimp only [r15TagOf] at this; rwa [hDb_x] at this
  have hbHat_lo : D_b - 1 / D_b ≤ a.2.bHat D_b := by
    unfold R15Tag.bHat
    have hfl := Int.sub_one_lt_floor ((valleySmallerRise (SL.H x) x.2.2).toReal * D_b)
    rw [hbin] at hfl
    have hdiv := div_le_div_of_nonneg_right hfl.le hDb_pos.le
    have hrew : ((valleySmallerRise (SL.H x) x.2.2).toReal * D_b - 1) / D_b =
        (valleySmallerRise (SL.H x) x.2.2).toReal - 1 / D_b := by field_simp [hDb_pos.ne']
    linarith [hdb_sp.2.1]
  have hbHat_hi : a.2.bHat D_b < 2 * D_b := by
    unfold R15Tag.bHat
    have hfl := Int.floor_le ((valleySmallerRise (SL.H x) x.2.2).toReal * D_b)
    rw [hbin] at hfl
    have hdiv := (div_le_iff₀ hDb_pos).mpr hfl
    linarith [hdb_sp.2.2.1]
  have hlen_lo : (7 / 8 : ℝ) * D_b ≤ (a.2.bHat D_b - (1 / 32 : ℝ) * D_b) - (1 / 32 : ℝ) * D_b := by
    have hinv : 1 / D_b ≤ 1 / 128 := one_div_le_one_div_of_le (by norm_num) hDb128
    linarith
  have hvol_eq : volume (r15TagTrimIoo D_b a.2) =
      ENNReal.ofReal ((a.2.bHat D_b - (1 / 32 : ℝ) * D_b) - (1 / 32 : ℝ) * D_b) := by
    unfold r15TagTrimIoo; exact Real.volume_Ioo
  have htoR : (volume (r15TagTrimIoo D_b a.2)).toReal =
      (a.2.bHat D_b - (1 / 32 : ℝ) * D_b) - (1 / 32 : ℝ) * D_b := by
    rw [hvol_eq, ENNReal.toReal_ofReal (by linarith)]
  refine ⟨by linarith, by linarith, ?_, ?_, hsp.2.2.2.2.1, hbHat_lo, hbHat_hi⟩
  · rw [hvol_eq]; exact ENNReal.ofReal_pos.mpr (by linarith)
  · rw [hvol_eq]; exact ENNReal.ofReal_lt_top

/-- Exact `(b, θ)` finite disjoint slice-product decomposition of `A.domAct n`, `A.trimLaw n`,
and `A.Zact n` matching `sliceMixture_condCopyList_lintegral`. -/
theorem r15_domAct_bθ_decomp {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) :
    let SL := L.SL (S.sub' (A.sub₀ n))
    let β := A.β_seq (A.sub₀ n)
    (∀ a ∈ r15ActBTheta A n,
      MeasurableSet (r15SliceBTheta A n a) ∧
      0 < SL.ν (r15SliceBTheta A n a) ∧ SL.ν (r15SliceBTheta A n a) < ⊤ ∧
      a.1 ∈ Finset.Ico (A.b_min n) (A.B_max n) ∧ (128 : ℝ) ≤ (2 : ℝ) ^ a.1 ∧
      (∀ x ∈ r15SliceBTheta A n a, x ∈ A.valSel n ∧
        dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = (2 : ℝ) ^ a.1 ∧
        r15BandOf SL x = a.1 ∧ r15TagOf SL β x = a.2 ∧ r15JOf SL x ∈ Finset.Ico 8 (A.J n))) ∧
    (∀ a₁ ∈ r15ActBTheta A n, ∀ a₂ ∈ r15ActBTheta A n, a₁ ≠ a₂ →
      Disjoint (r15SliceBTheta A n a₁) (r15SliceBTheta A n a₂)) ∧
    A.domAct n = ⋃ a ∈ r15ActBTheta A n, r15SliceBTheta A n a ×ˢ r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2 ∧
    A.Zact n = ∑ a ∈ r15ActBTheta A n,
      SL.ν (r15SliceBTheta A n a) * volume (r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2) := by
  intro SL β
  have := SL.isProb
  let k_s := ks (L.sub (S.sub' (A.sub₀ n)))
  have hSel_m : MeasurableSet (A.valSel n) :=
    measurableSet_r15ValleySelection (SD_all (S.sub' (A.sub₀ n))) SL (D := S.D_seq (A.sub₀ n))
      (A.hBm n) (A.hGDm n) A.C_B0 A.C₃0 A.C₄0 A.m₀0 A.a_ref (A.d_shape : ℝ) (A.ρ_n n) β
  have hslice_m : ∀ idx ∈ A.I_act n, MeasurableSet (r15BandTileSlice SL β (A.valSel n) (A.J n) idx) :=
    fun idx _ => (measurableSet_r15TagSlice SL β hSel_m ((2 : ℝ) ^ idx.1) (A.J n) idx.2.1).inter
      ((measurable_r15TileIdx F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1) (measurableSet_singleton idx.2.2))
  have ha_props : ∀ a ∈ r15ActBTheta A n,
      MeasurableSet (r15SliceBTheta A n a) ∧
      0 < SL.ν (r15SliceBTheta A n a) ∧ SL.ν (r15SliceBTheta A n a) < ⊤ ∧
      a.1 ∈ Finset.Ico (A.b_min n) (A.B_max n) ∧ (128 : ℝ) ≤ (2 : ℝ) ^ a.1 ∧
      (∀ x ∈ r15SliceBTheta A n a, x ∈ A.valSel n ∧
        dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = (2 : ℝ) ^ a.1 ∧
        r15BandOf SL x = a.1 ∧ r15TagOf SL β x = a.2 ∧ r15JOf SL x ∈ Finset.Ico 8 (A.J n)) := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨idx₀, hi₀, hidx₀⟩
    have hb0 : idx₀.1 = a.1 := congrArg Prod.fst hidx₀
    have hθ0 : idx₀.2.1 = a.2 := congrArg Prod.snd hidx₀
    have hsp0 := A.hI_spec n idx₀ hi₀
    have hm_a : MeasurableSet (r15SliceBTheta A n a) :=
      Finset.measurableSet_biUnion _ fun idx hi => hslice_m idx (Finset.mem_filter.mp hi).1
    have hpos_a : 0 < SL.ν (r15SliceBTheta A n a) :=
      lt_of_lt_of_le hsp0.2.2.2.1 (measure_mono (subset_biUnion_of_mem
        (Finset.mem_filter.mpr ⟨hi₀, hb0, hθ0⟩)))
    refine ⟨hm_a, hpos_a, measure_lt_top _ _, hb0 ▸ hsp0.1, hb0 ▸ hsp0.2.2.1, fun x hx => ?_⟩
    rcases mem_iUnion₂.mp hx with ⟨idx, hi, hx_sl⟩
    have hf := Finset.mem_filter.mp hi
    have hDb : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = (2 : ℝ) ^ a.1 := hf.2.1 ▸ hx_sl.1.1.2.1
    have hb_eq : r15BandOf SL x = a.1 := by
      have hb1 : 1 ≤ (valleySmallerRise (SL.H x) x.2.2).toReal := by
        have h1 := ENNReal.toReal_strict_mono hx_sl.1.1.1.1.2.2.1.ne
          (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_right _ 100)) hx_sl.1.1.1.1.2.1)
        rw [ENNReal.toReal_ofReal (by norm_num)] at h1; linarith
      have hsp := dyadicBand_spec hb1
      rw [hDb] at hsp
      have hpow : (2 : ℝ) ^ a.1 = (2 : ℝ) ^ r15BandOf SL x := hsp.2.2.2
      exact (StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) hpow).symm
    have hθ_eq : r15TagOf SL β x = a.2 := hf.2.2 ▸ hx_sl.1.2
    have hj_mem : r15JOf SL x ∈ Finset.Ico 8 (A.J n) := by
      unfold r15JOf
      rw [hb_eq, ← hf.2.1]
      exact hx_sl.1.1.2.2
    exact ⟨hx_sl.1.1.1, hDb, hb_eq, hθ_eq, hj_mem⟩
  refine ⟨ha_props, ?_, ?_, ?_⟩
  · intro a₁ ha₁ a₂ ha₂ hne
    refine disjoint_left.mpr fun x h1 h2 => hne ?_
    have p1 := (ha_props a₁ ha₁).2.2.2.2.2 x h1
    have p2 := (ha_props a₂ ha₂).2.2.2.2.2 x h2
    exact Prod.ext (p1.2.2.1.symm.trans p2.2.2.1) (p1.2.2.2.1.symm.trans p2.2.2.2.1)
  · ext ⟨x, t⟩
    simp only [AsymptoticMainArraySeq.domAct, r15SliceBTheta, r15ActBTheta, mem_iUnion, mem_prod,
      Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨idx, hi, hx, ht⟩
      exact ⟨(idx.1, idx.2.1), ⟨idx, hi, rfl⟩, ⟨idx, ⟨hi, rfl, rfl⟩, hx⟩, ht⟩
    · rintro ⟨a, _, ⟨idx, ⟨hi, hb, hθ⟩, hx⟩, ht⟩
      exact ⟨idx, hi, hx, hb ▸ hθ ▸ ht⟩
  · unfold AsymptoticMainArraySeq.Zact
    have hsum_a : ∀ a ∈ r15ActBTheta A n,
        SL.ν (r15SliceBTheta A n a) =
          ∑ idx ∈ (A.I_act n).filter (fun idx => idx.1 = a.1 ∧ idx.2.1 = a.2),
            SL.ν (r15BandTileSlice SL β (A.valSel n) (A.J n) idx) := fun a _ =>
      measure_biUnion_finset
        (fun idx₁ h₁ idx₂ h₂ hne => A.hI_disj n idx₁ (Finset.mem_filter.mp h₁).1 idx₂ (Finset.mem_filter.mp h₂).1 hne)
        (fun idx h => hslice_m idx (Finset.mem_filter.mp h).1)
    symm
    rw [Finset.sum_congr rfl fun a ha => by rw [hsum_a a ha, Finset.sum_mul]]
    have hinner : ∀ a ∈ r15ActBTheta A n,
        ∑ idx ∈ (A.I_act n).filter (fun idx => idx.1 = a.1 ∧ idx.2.1 = a.2),
          SL.ν (r15BandTileSlice SL β (A.valSel n) (A.J n) idx) * volume (r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2) =
        ∑ idx ∈ (A.I_act n).filter (fun idx => (idx.1, idx.2.1) = a),
          SL.ν (r15BandTileSlice SL β (A.valSel n) (A.J n) idx) * volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1) := by
      intro a _
      have hfilt : (A.I_act n).filter (fun idx => idx.1 = a.1 ∧ idx.2.1 = a.2) =
          (A.I_act n).filter (fun idx => (idx.1, idx.2.1) = a) := by
        ext idx; simp [Prod.ext_iff]
      rw [hfilt]
      refine Finset.sum_congr rfl fun idx hi => ?_
      have heq := (Finset.mem_filter.mp hi).2
      rw [← heq]
    rw [Finset.sum_congr rfl hinner]
    exact Finset.sum_fiberwise_of_maps_to (fun idx hi => Finset.mem_image_of_mem _ hi) _

/-- Exact `(b, j, θ)` finite disjoint slice-product decomposition of `A.trimLaw n` and `A.Zact n`
(dropping zero-measure `j`-slices preserves `A.trimLaw n` identically!). -/
theorem r15_domAct_bjθ_decomp {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) :
    let SL := L.SL (S.sub' (A.sub₀ n))
    let β := A.β_seq (A.sub₀ n)
    (∀ a ∈ r15ActBJTheta A n,
      MeasurableSet (r15SliceBJTheta A n a) ∧
      0 < SL.ν (r15SliceBJTheta A n a) ∧ SL.ν (r15SliceBJTheta A n a) < ⊤ ∧
      (a.1, a.2.2) ∈ r15ActBTheta A n ∧ a.2.1 ∈ Finset.Ico 8 (A.J n) ∧
      (∀ x ∈ r15SliceBJTheta A n a, x ∈ A.valSel n ∧
        dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = (2 : ℝ) ^ a.1 ∧
        r15BandOf SL x = a.1 ∧ r15JOf SL x = a.2.1 ∧ r15TagOf SL β x = a.2.2)) ∧
    (∀ a₁ ∈ r15ActBJTheta A n, ∀ a₂ ∈ r15ActBJTheta A n, a₁ ≠ a₂ →
      Disjoint (r15SliceBJTheta A n a₁) (r15SliceBJTheta A n a₂)) ∧
    A.trimLaw n = (A.Zact n)⁻¹ • (SL.ν.prod volume).restrict
      (⋃ a ∈ r15ActBJTheta A n, r15SliceBJTheta A n a ×ˢ r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2.2) ∧
    A.Zact n = ∑ a ∈ r15ActBJTheta A n,
      SL.ν (r15SliceBJTheta A n a) * volume (r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2.2) := by
  intro SL β
  have := SL.isProb
  have hd := r15_domAct_bθ_decomp A n
  have hJ_m : ∀ j : ℕ, MeasurableSet { x : LiftState Torus | r15JOf SL x = j } := fun j =>
    (measurable_r15JOf SL) (measurableSet_singleton j)
  have ha_props : ∀ a ∈ r15ActBJTheta A n,
      MeasurableSet (r15SliceBJTheta A n a) ∧
      0 < SL.ν (r15SliceBJTheta A n a) ∧ SL.ν (r15SliceBJTheta A n a) < ⊤ ∧
      (a.1, a.2.2) ∈ r15ActBTheta A n ∧ a.2.1 ∈ Finset.Ico 8 (A.J n) ∧
      (∀ x ∈ r15SliceBJTheta A n a, x ∈ A.valSel n ∧
        dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = (2 : ℝ) ^ a.1 ∧
        r15BandOf SL x = a.1 ∧ r15JOf SL x = a.2.1 ∧ r15TagOf SL β x = a.2.2) := fun a ha => by
    have hf := Finset.mem_filter.mp ha
    rcases Finset.mem_biUnion.mp hf.1 with ⟨p, hp, hj_im⟩
    rcases Finset.mem_image.mp hj_im with ⟨j, hj, hja⟩
    have hp_eq : (a.1, a.2.2) = p := by rw [← hja]
    have hj_eq : a.2.1 = j := by rw [← hja]
    have hp_pr := hd.1 (a.1, a.2.2) (hp_eq ▸ hp)
    refine ⟨hp_pr.1.inter (hJ_m a.2.1), hf.2, measure_lt_top _ _, hp_eq ▸ hp, hj_eq ▸ hj, fun x hx => ?_⟩
    have hx1 := hp_pr.2.2.2.2.2 x hx.1
    exact ⟨hx1.1, hx1.2.1, hx1.2.2.1, hx.2, hx1.2.2.2.1⟩
  have hdisj : ∀ a₁ ∈ r15ActBJTheta A n, ∀ a₂ ∈ r15ActBJTheta A n, a₁ ≠ a₂ →
      Disjoint (r15SliceBJTheta A n a₁) (r15SliceBJTheta A n a₂) := fun a₁ ha₁ a₂ ha₂ hne =>
    disjoint_left.mpr fun x h1 h2 => hne <| by
      have p1 := (ha_props a₁ ha₁).2.2.2.2.2 x h1
      have p2 := (ha_props a₂ ha₂).2.2.2.2.2 x h2
      exact Prod.ext (p1.2.2.1.symm.trans p2.2.2.1)
        (Prod.ext (p1.2.2.2.1.symm.trans p2.2.2.2.1) (p1.2.2.2.2.symm.trans p2.2.2.2.2))
  -- For each `(b, θ)`, `S_{b,θ}` is the disjoint union of `S_{b,j,θ}` over `j ∈ Ico 8 (A.J n)`
  have hpart_j : ∀ p ∈ r15ActBTheta A n,
      r15SliceBTheta A n p = ⋃ j ∈ Finset.Ico 8 (A.J n), r15SliceBJTheta A n (p.1, j, p.2) := fun p hp => by
    ext x; simp only [r15SliceBJTheta, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hx => ⟨r15JOf SL x, (hd.1 p hp).2.2.2.2.2 x hx |>.2.2.2.2, hx, rfl⟩,
      fun ⟨_, _, hx, _⟩ => hx⟩
  set DomJ := ⋃ a ∈ r15ActBJTheta A n, r15SliceBJTheta A n a ×ˢ r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2.2
  have hsub : DomJ ⊆ A.domAct n := by
    rw [hd.2.2.1]
    intro q hq
    rcases mem_iUnion₂.mp hq with ⟨a, ha, hx, ht⟩
    exact mem_iUnion₂.mpr ⟨(a.1, a.2.2), (ha_props a ha).2.2.2.1, hx.1, ht⟩
  have hdiff_zero : (SL.ν.prod volume) (A.domAct n \ DomJ) = 0 := by
    let ZeroSet : Set (LiftState Torus × ℝ) :=
      ⋃ p ∈ r15ActBTheta A n, ⋃ j ∈ (Finset.Ico 8 (A.J n)).filter
        (fun j => SL.ν (r15SliceBJTheta A n (p.1, j, p.2)) = 0),
        r15SliceBJTheta A n (p.1, j, p.2) ×ˢ r15TagTrimIoo ((2 : ℝ) ^ p.1) p.2
    have hsub_z : A.domAct n \ DomJ ⊆ ZeroSet := by
      rintro ⟨x, t⟩ ⟨hdom, hnot⟩
      rw [hd.2.2.1] at hdom
      rcases mem_iUnion₂.mp hdom with ⟨p, hp, hx, ht⟩
      have hj := (hd.1 p hp).2.2.2.2.2 x hx |>.2.2.2.2
      have h0 : SL.ν (r15SliceBJTheta A n (p.1, r15JOf SL x, p.2)) = 0 := by
        by_contra hne0
        have hpos : 0 < SL.ν (r15SliceBJTheta A n (p.1, r15JOf SL x, p.2)) := pos_iff_ne_zero.mpr hne0
        have hmem_a : (p.1, r15JOf SL x, p.2) ∈ r15ActBJTheta A n :=
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨r15JOf SL x, hj, rfl⟩⟩, hpos⟩
        exact hnot (mem_iUnion₂.mpr ⟨(p.1, r15JOf SL x, p.2), hmem_a, ⟨hx, rfl⟩, ht⟩)
      exact mem_iUnion₂.mpr ⟨p, hp, mem_iUnion₂.mpr ⟨r15JOf SL x, Finset.mem_filter.mpr ⟨hj, h0⟩, ⟨hx, rfl⟩, ht⟩⟩
    refine le_antisymm ((measure_mono hsub_z).trans ?_) bot_le
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine le_of_eq (Finset.sum_eq_zero fun p hp => ?_)
    refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) bot_le
    refine le_of_eq (Finset.sum_eq_zero fun j hj => ?_)
    rw [Measure.prod_prod, (Finset.mem_filter.mp hj).2, zero_mul]
  have hrest_eq : (SL.ν.prod volume).restrict (A.domAct n) = (SL.ν.prod volume).restrict DomJ := by
    classical
    ext E hE
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE]
    have hsplit : E ∩ A.domAct n = (E ∩ DomJ) ∪ (E ∩ (A.domAct n \ DomJ)) := by
      ext q; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
      exact ⟨fun ⟨h1, h2⟩ => if h3 : q ∈ DomJ then Or.inl ⟨h1, h3⟩ else Or.inr ⟨h1, h2, h3⟩,
        fun h => h.elim (fun ⟨h1, h3⟩ => ⟨h1, hsub h3⟩) (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩)⟩
    have h0 : (SL.ν.prod volume) (E ∩ (A.domAct n \ DomJ)) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans hdiff_zero.le) bot_le
    rw [hsplit]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [h0, add_zero])) (measure_mono subset_union_left)
  refine ⟨ha_props, hdisj, ?_, ?_⟩
  · unfold AsymptoticMainArraySeq.trimLaw; rw [hrest_eq]
  · have hZ_dom : A.Zact n = (SL.ν.prod volume) (A.domAct n) := by
      rw [hd.2.2.1, hd.2.2.2, measure_biUnion_finset (f := fun a => r15SliceBTheta A n a ×ˢ r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2)
        (fun a₁ ha₁ a₂ ha₂ hne => disjoint_left.mpr fun q h1 h2 =>
          disjoint_left.mp (hd.2.1 a₁ ha₁ a₂ ha₂ hne) h1.1 h2.1)
        (fun a ha => (hd.1 a ha).1.prod (measurableSet_r15TagTrimIoo _ _))]
      exact Finset.sum_congr rfl fun a _ => (Measure.prod_prod _ _).symm
    have hZ_J : (SL.ν.prod volume) DomJ = ∑ a ∈ r15ActBJTheta A n,
        SL.ν (r15SliceBJTheta A n a) * volume (r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2.2) := by
      rw [measure_biUnion_finset (f := fun a => r15SliceBJTheta A n a ×ˢ r15TagTrimIoo ((2 : ℝ) ^ a.1) a.2.2)
        (fun a₁ ha₁ a₂ ha₂ hne => disjoint_left.mpr fun q h1 h2 =>
          disjoint_left.mp (hdisj a₁ ha₁ a₂ ha₂ hne) h1.1 h2.1)
        (fun a ha => (ha_props a ha).1.prod (measurableSet_r15TagTrimIoo _ _))]
      exact Finset.sum_congr rfl fun a _ => Measure.prod_prod _ _
    rw [hZ_dom, ← hZ_J]
    have h1 := congrArg (fun μ => μ univ) hrest_eq
    simpa only [Measure.restrict_apply_univ] using h1

/-! ## 3. Active Band Tag Rate Bound and `IsR14BandSelection` Witness -/

/-- For every active band `b ∈ Ico (A.b_min n) (A.B_max n)`, `r15TagFinset A.C_T0 (2^b) β` covers
all tags in `A.valSel n` at band `2^b` and satisfies
`(1 + log |Θ_b| + log (2^b)) / 2^b ≤ (50 + 6 * A.C_T0) * (Real.log (2 + A.C_T0) + 1 + b) / 2^b + 6 * (1 / √(2^b) + β)`. -/
lemma r15_band_tag_log_card_div_le {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) {k_b : ℕ}
    (hk_b : k_b ∈ Finset.Ico (A.b_min n) (A.B_max n)) :
    let SL := L.SL (S.sub' (A.sub₀ n))
    let β := A.β_seq (A.sub₀ n)
    let D_b : ℝ := (2 : ℝ) ^ k_b
    let Θ := r15TagFinset A.C_T0 D_b β
    (∀ x ∈ A.valSel n, dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_b →
      r15TagOf SL β x ∈ Θ) ∧
    1 ≤ Θ.card ∧
    (1 + Real.log (Θ.card : ℝ) + Real.log D_b) / D_b ≤
      (42 + 4 * A.C_T0) * (Real.log (2 + A.C_T0) + 2) * ((1 + (k_b : ℝ)) / D_b) +
        6 * (1 / Real.sqrt D_b + β) := by
  intro SL β D_b Θ
  have hkb_ge : A.b_min n ≤ k_b := (Finset.mem_Ico.mp hk_b).1
  have hDb_ge_bmin : (2 : ℝ) ^ A.b_min n ≤ D_b :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkb_ge
  have hDb_col : r15ColDepthThresh A.C_B0 A.C_T0 (A.d_shape : ℝ) A.a_ref A.L_cut0 ≤ D_b :=
    (A.hb_thresh n).trans hDb_ge_bmin
  have hDb_big : max (max (blockWinThreshold A.C_B0) ((A.d_shape : ℝ) + 10)) 100 ≤ D_b := by
    have h1 : r15RowDepthThresh A.C_B0 A.C_T0 (A.d_shape : ℝ) A.a_ref A.L_cut0 ≤
        r15ColDepthThresh A.C_B0 A.C_T0 (A.d_shape : ℝ) A.a_ref A.L_cut0 := by
      unfold r15ColDepthThresh; exact le_max_left _ _
    have h2 : r15FrameDepthThresh A.C_B0 A.C_T0 (A.d_shape : ℝ) ≤
        r15RowDepthThresh A.C_B0 A.C_T0 (A.d_shape : ℝ) A.a_ref A.L_cut0 := by
      unfold r15RowDepthThresh; dsimp only
      exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have h3 : max (max (blockWinThreshold A.C_B0) ((A.d_shape : ℝ) + 10)) 100 ≤
        r15FrameDepthThresh A.C_B0 A.C_T0 (A.d_shape : ℝ) := by
      unfold r15FrameDepthThresh
      have h100 : (100 : ℝ) ≤ (10 ^ (12 : ℕ) : ℝ) := by norm_num
      exact (max_le_max_left _ h100).trans (le_max_left _ _)
    linarith
  have hcov := r15Tag_finset_cover_and_card (SD := SD_all (S.sub' (A.sub₀ n))) (SL := SL)
    (B_torus := A.B_torus n) (C₃ := A.C₃0) (C₄ := A.C₄0) (m₀ := A.m₀0)
    (A.hD1 n) A.hCB6 A.hCT2 A.hL2 A.ha (Nat.cast_nonneg _) (A.hds_le n) (A.hρ n)
    (A.hβ_pos _) ((A.hβ_sm n).trans (by norm_num)) le_rfl (A.hGD n) (A.htri_all n) hDb_big
  refine ⟨hcov.1, hcov.2.1, ?_⟩
  have hDb100 : (100 : ℝ) ≤ D_b := (le_max_right _ _).trans hDb_big
  have hDb_pos : (0 : ℝ) < D_b := by linarith
  have hlog2_lt1 : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
  have hlogD : Real.log D_b ≤ (k_b : ℝ) := by
    dsimp only [D_b]; rw [Real.log_pow]; nlinarith [Nat.cast_nonneg (α := ℝ) k_b, hlog2_lt1]
  have hlog2D : Real.log (2 + D_b) ≤ 1 + (k_b : ℝ) := by
    have h1 : 2 + D_b ≤ 2 * D_b := by linarith
    calc Real.log (2 + D_b) ≤ Real.log (2 * D_b) := Real.log_le_log (by linarith) h1
      _ = Real.log 2 + Real.log D_b := Real.log_mul (by norm_num) hDb_pos.ne'
      _ ≤ 1 + (k_b : ℝ) := by linarith
  have hLD_div : r15LD β D_b / D_b = 1 / Real.sqrt D_b + β := by
    unfold r15LD
    have hrt : Real.sqrt D_b ≠ 0 := (Real.sqrt_pos.mpr hDb_pos).ne'
    have hsq : Real.sqrt D_b * Real.sqrt D_b = D_b := Real.mul_self_sqrt hDb_pos.le
    field_simp [hDb_pos.ne', hrt]; nlinarith
  have hCT_nn : 0 ≤ Real.log (2 + A.C_T0) := Real.log_nonneg (by linarith [A.hCT2])
  have hnum : 1 + Real.log (Θ.card : ℝ) + Real.log D_b ≤
      (42 + 4 * A.C_T0) * (Real.log (2 + A.C_T0) + 2) * (1 + (k_b : ℝ)) + 6 * r15LD β D_b := by
    have h1 : Real.log (Θ.card : ℝ) ≤
        (40 + 4 * A.C_T0) * (Real.log (2 + A.C_T0) + Real.log (2 + D_b)) + 6 * r15LD β D_b := hcov.2.2
    have hCT2 := A.hCT2
    have hk_nn : (0 : ℝ) ≤ (k_b : ℝ) := Nat.cast_nonneg _
    have h2 : Real.log (2 + A.C_T0) + Real.log (2 + D_b) ≤ (Real.log (2 + A.C_T0) + 2) * (1 + (k_b : ℝ)) := by
      nlinarith
    have h3 : (40 + 4 * A.C_T0) * (Real.log (2 + A.C_T0) + Real.log (2 + D_b)) ≤
        (40 + 4 * A.C_T0) * ((Real.log (2 + A.C_T0) + 2) * (1 + (k_b : ℝ))) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith
  calc (1 + Real.log (Θ.card : ℝ) + Real.log D_b) / D_b
      ≤ ((42 + 4 * A.C_T0) * (Real.log (2 + A.C_T0) + 2) * (1 + (k_b : ℝ)) + 6 * r15LD β D_b) / D_b :=
        div_le_div_of_nonneg_right hnum hDb_pos.le
    _ = (42 + 4 * A.C_T0) * (Real.log (2 + A.C_T0) + 2) * ((1 + (k_b : ℝ)) / D_b) +
          6 * (r15LD β D_b / D_b) := by ring
    _ = (42 + 4 * A.C_T0) * (Real.log (2 + A.C_T0) + 2) * ((1 + (k_b : ℝ)) / D_b) +
          6 * (1 / Real.sqrt D_b + β) := by rw [hLD_div]

/-- Any measurable subset `Sel_bj ⊆ A.valSel n ∩ { dyadicBand = 2^k_b, r15JOf = j }` satisfies
`IsR14BandSelection SL (S.D_seq (A.sub₀ n)) (2^k_b) j Sel_bj`. -/
lemma r15_band_sel_isR14 {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n k_b j : ℕ)
    {Sel_bj : Set (LiftState Torus)} (hm : MeasurableSet Sel_bj)
    (hsub : ∀ x ∈ Sel_bj, x ∈ A.valSel n ∧
      dyadicBand (valleySmallerRise ((L.SL (S.sub' (A.sub₀ n))).H x) x.2.2).toReal = (2 : ℝ) ^ k_b ∧
      r15JOf (L.SL (S.sub' (A.sub₀ n))) x = j) :
    IsR14BandSelection (L.SL (S.sub' (A.sub₀ n))) (S.D_seq (A.sub₀ n)) ((2 : ℝ) ^ k_b) j Sel_bj := by
  set SL := L.SL (S.sub' (A.sub₀ n)); set D := S.D_seq (A.sub₀ n); set D_b : ℝ := (2 : ℝ) ^ k_b
  refine ⟨hm, fun x hx => ?_⟩
  rcases hsub x hx with ⟨hx_sel, hDb, hj⟩
  have hb_fin : valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := hx_sel.1.2.2.1.ne
  have h100_le : 100 ≤ (valleySmallerRise (SL.H x) x.2.2).toReal := by
    have h1 := ENNReal.toReal_mono hb_fin hx_sel.1.2.1.le
    rw [ENNReal.toReal_ofReal (by linarith only [le_max_right D 100])] at h1
    linarith only [h1, le_max_right D 100]
  have hDb_sp := dyadicBand_spec (by linarith only [h100_le])
  rw [hDb] at hDb_sp
  have hB_nn : 0 ≤ SL.H x (valleyPDate (SL.H x) x.2.2) :=
    (valley_H_Q_eq_and_nonneg_H_P SL hx_sel.1.1 (lt_of_le_of_lt bot_le hx_sel.1.2.1) hx_sel.1.2.2.1).2
  have hDb_pos : 0 < D_b := by positivity
  have hj_fl : Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_b / 8)) = j := by
    have hDb_eq : (2 : ℝ) ^ r15BandOf SL x = D_b := hDb_sp.2.2.2.symm
    unfold r15JOf at hj; rwa [hDb_eq] at hj
  refine ⟨hx_sel.1.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left D 100)) hx_sel.1.2.1,
    ?_, ?_, ?_, ?_, hx_sel.1.2.2.2.2.2.2.2.2⟩
  · rw [← ENNReal.ofReal_toReal hb_fin]; exact ENNReal.ofReal_le_ofReal hDb_sp.2.1
  · rw [← ENNReal.ofReal_toReal hb_fin]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hDb_sp.2.2.1
  · have := Nat.floor_le (div_nonneg hB_nn (by positivity : (0 : ℝ) ≤ D_b / 8))
    rw [hj_fl] at this; exact (le_div_iff₀ (by positivity)).mp this
  · have := Nat.lt_floor_add_one (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_b / 8))
    rw [hj_fl] at this; push_cast; exact (div_lt_iff₀ (by positivity)).mp this

end

end SmallParameterStandardMap.TwoPeak.R18
