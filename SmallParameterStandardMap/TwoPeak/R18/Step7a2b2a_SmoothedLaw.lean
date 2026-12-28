module

public import SmallParameterStandardMap.TwoPeak.R18.Step7a1a_DyadicAvg
public import SmallParameterStandardMap.TwoPeak.R18.Step7a2a_MaximalCoupling

@[expose] public section

/-!
# `R18` Step 7a2b2a: Dyadic-Cell Uniform Smoothing Law & Fiber-Translation Invariance (`R05` L92–96)

General measure-theoretic lemmas for `Step7a2b2b_PeakDispCoupling`:
1. `map_dyadicSmooth_withDensity`: pushing `(μ_fib × volume).withDensity (ofReal ∘ g) × Unif[0, 1)`
   forward by `((y, x), u) ↦ (y, ((dyadicIdx k_m x : ℝ) + u) * 2^{-k_m})` yields
   `(μ_fib × volume).withDensity (ofReal ∘ P_{k_m} g)` with deterministic error `|x_sm - x| ≤ 2^{-k_m}`.
2. `measurePreserving_sum_fiberTranslate`: on a countable sum `ρ = Measure.sum (fun idx => map (Prod.mk idx) (μ_fib idx × volume))`,
   the measurable equivalence `(idx, y, x) ↦ (idx, y, x + δ (idx, y))` is `ρ`-preserving.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology

/-- Dyadic-cell uniform smoothing map at resolution `k_m`: replaces `x` by `(⌊2^{k_m} x⌋ + u) * 2^{-k_m}`. -/
noncomputable def dyadicSmooth (k_m : ℕ) (x u : ℝ) : ℝ :=
  ((dyadicIdx k_m x : ℝ) + u) * (2 : ℝ)⁻¹ ^ k_m

lemma measurable_dyadicSmooth (k_m : ℕ) :
    Measurable fun p : ℝ × ℝ => dyadicSmooth k_m p.1 p.2 := by
  unfold dyadicSmooth dyadicIdx
  have hfl : Measurable fun x : ℝ => (Int.floor (x * (2 : ℝ) ^ k_m) : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  exact ((hfl.comp measurable_fst).add measurable_snd).mul_const _

lemma abs_dyadicSmooth_sub_le (k_m : ℕ) (x : ℝ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    |dyadicSmooth k_m x u - x| ≤ (2 : ℝ)⁻¹ ^ k_m := by
  have hmem := mem_dyadicIco_self k_m x
  have hpow : (2 : ℝ) ^ (-(k_m : ℤ)) = (2 : ℝ)⁻¹ ^ k_m := by rw [zpow_neg, zpow_natCast, inv_pow]
  rcases mem_Ico.mp hmem with ⟨hx1, hx2⟩
  rw [hpow] at hx1 hx2
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k_m := by positivity
  have hlo : (dyadicIdx k_m x : ℝ) * (2 : ℝ)⁻¹ ^ k_m ≤ dyadicSmooth k_m x u := by
    dsimp only [dyadicSmooth]; nlinarith [hu.1, hpos]
  have hhi : dyadicSmooth k_m x u ≤ ((dyadicIdx k_m x : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k_m := by
    dsimp only [dyadicSmooth]; nlinarith [hu.2, hpos]
  rw [abs_le]; constructor <;> linarith

/-- 1D dyadic-cell uniform smoothing pushforward identity (`R05` L92). -/
lemma map_dyadicSmooth_withDensity_real (k_m : ℕ) {h : ℝ → ℝ}
    (_hh_m : Measurable h) (hh_nn : ∀ x, 0 ≤ h x) (hh_int : Integrable h volume) :
    Measure.map (fun p : ℝ × ℝ => dyadicSmooth k_m p.1 p.2)
      ((volume.withDensity (fun x => ENNReal.ofReal (h x))).prod (volume.restrict (Ico (0 : ℝ) 1))) =
    volume.withDensity (fun x => ENNReal.ofReal (dyadicAvg k_m h x)) := by
  have hI01_fin : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hwd_fin : IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (h x))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hh_int (Eventually.of_forall hh_nn)]
        exact ENNReal.ofReal_lt_top⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k_m := by positivity
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k_m := by positivity
  have hpow : (2 : ℝ) ^ (-(k_m : ℤ)) = (2 : ℝ)⁻¹ ^ k_m := by rw [zpow_neg, zpow_natCast, inv_pow]
  have hmul_inv : (2 : ℝ) ^ k_m * (2 : ℝ)⁻¹ ^ k_m = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  ext B hB
  rw [Measure.map_apply (measurable_dyadicSmooth k_m) hB, Measure.prod_apply ((measurable_dyadicSmooth k_m) hB),
    withDensity_apply _ hB]
  have hinner : ∀ x : ℝ, (volume.restrict (Ico (0 : ℝ) 1))
      (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => dyadicSmooth k_m p.1 p.2) ⁻¹' B)) =
      ENNReal.ofReal ((2 : ℝ) ^ k_m) * volume (B ∩ dyadicIco k_m (dyadicIdx k_m x)) := fun x => by
    set n : ℤ := dyadicIdx k_m x
    let aff : ℝ → ℝ := fun u => ((n : ℝ) + u) * (2 : ℝ)⁻¹ ^ k_m
    have haff_m : Measurable aff := (measurable_const.add measurable_id).mul_const _
    have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => dyadicSmooth k_m p.1 p.2) ⁻¹' B) = aff ⁻¹' B := rfl
    rw [hpre, Measure.restrict_apply (haff_m hB)]
    have hpre_eq : aff ⁻¹' B ∩ Ico (0 : ℝ) 1 =
        (fun u : ℝ => (2 : ℝ)⁻¹ ^ k_m * u) ⁻¹' ((fun y : ℝ => y + (n : ℝ) * (2 : ℝ)⁻¹ ^ k_m) ⁻¹' (B ∩ dyadicIco k_m n)) := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Ico, dyadicIco, hpow]
      have haff_u : aff u = (2 : ℝ)⁻¹ ^ k_m * u + (n : ℝ) * (2 : ℝ)⁻¹ ^ k_m := by dsimp [aff]; ring
      rw [haff_u]; constructor
      · rintro ⟨huB, hu0, hu1⟩; exact ⟨huB, by nlinarith, by nlinarith⟩
      · rintro ⟨huB, hu0, hu1⟩; exact ⟨huB, by nlinarith, by nlinarith⟩
    rw [hpre_eq, Real.volume_preimage_mul_left hinv_pos.ne', measure_preimage_add_right]
    rw [abs_of_pos (inv_pos.mpr hinv_pos), ← inv_pow, inv_inv]
  simp_rw [hinner]
  have hcell_meas : ∀ n : ℤ, MeasurableSet (dyadicIco k_m n) := fun _ => measurableSet_Ico
  have hcell_disj : Pairwise fun n₁ n₂ : ℤ => Disjoint (dyadicIco k_m n₁) (dyadicIco k_m n₂) :=
    dyadicIco_disjoint k_m
  have hcell_union : (⋃ n : ℤ, dyadicIco k_m n) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨dyadicIdx k_m x, mem_dyadicIco_self k_m x⟩
  have hL_split : (∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ k_m) * volume (B ∩ dyadicIco k_m (dyadicIdx k_m x))
      ∂volume.withDensity (fun x => ENNReal.ofReal (h x))) =
      ∑' n : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ k_m) * volume (B ∩ dyadicIco k_m n)) *
        ENNReal.ofReal (∫ x in dyadicIco k_m n, h x) := by
    rw [← setLIntegral_univ, ← hcell_union, lintegral_iUnion hcell_meas hcell_disj]
    refine tsum_congr fun n => ?_
    have hcongr : ∀ x ∈ dyadicIco k_m n, ENNReal.ofReal ((2 : ℝ) ^ k_m) * volume (B ∩ dyadicIco k_m (dyadicIdx k_m x)) =
        ENNReal.ofReal ((2 : ℝ) ^ k_m) * volume (B ∩ dyadicIco k_m n) := fun x hx => by
      rw [(mem_dyadicIco_iff k_m n x).mp hx]
    rw [setLIntegral_congr_fun (hcell_meas n) hcongr, setLIntegral_const,
      withDensity_apply _ (hcell_meas n),
      ← ofReal_integral_eq_lintegral_ofReal hh_int.integrableOn (Eventually.of_forall hh_nn)]
  have hR_split : (∫⁻ x in B, ENNReal.ofReal (dyadicAvg k_m h x)) =
      ∑' n : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ k_m) * volume (B ∩ dyadicIco k_m n)) *
        ENNReal.ofReal (∫ x in dyadicIco k_m n, h x) := by
    have hB_union : B = ⋃ n : ℤ, (B ∩ dyadicIco k_m n) := by rw [← inter_iUnion, hcell_union, inter_univ]
    have hB_disj : Pairwise fun n₁ n₂ : ℤ => Disjoint (B ∩ dyadicIco k_m n₁) (B ∩ dyadicIco k_m n₂) :=
      fun n₁ n₂ hne => (hcell_disj hne).mono inter_subset_right inter_subset_right
    conv_lhs => rw [hB_union]
    rw [lintegral_iUnion (fun n => hB.inter (hcell_meas n)) hB_disj]
    refine tsum_congr fun n => ?_
    have hcongr : ∀ x ∈ B ∩ dyadicIco k_m n, ENNReal.ofReal (dyadicAvg k_m h x) =
        ENNReal.ofReal ((2 : ℝ) ^ k_m * ∫ t in dyadicIco k_m n, h t) := fun x hx => by
      dsimp only [dyadicAvg]; rw [(mem_dyadicIco_iff k_m n x).mp hx.2]
    rw [setLIntegral_congr_fun (hB.inter (hcell_meas n)) hcongr, setLIntegral_const,
      ENNReal.ofReal_mul h2pos.le]
    ring
  exact hL_split.trans hR_split.symm

private lemma measurable_measure_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure β) [SFinite μ] {S : Set (α × β)} (hS : MeasurableSet S) :
    Measurable fun a : α => μ (Prod.mk a ⁻¹' S) := by
  have heq : (fun a : α => μ (Prod.mk a ⁻¹' S)) = fun a => ∫⁻ b, S.indicator 1 (a, b) ∂μ := funext fun a => by
    rw [show (fun b => S.indicator (1 : α × β → ℝ≥0∞) (a, b)) = (Prod.mk a ⁻¹' S).indicator 1 from rfl,
      lintegral_indicator_one (hS.preimage measurable_prodMk_left)]
  rw [heq]; exact Measurable.lintegral_prod_right' (measurable_const.indicator hS)

/-- Product-space dyadic-cell uniform smoothing pushforward identity on `(Y, μ_fib) × ℝ`. -/
lemma map_dyadicSmooth_withDensity_prod {Y : Type*} [MeasurableSpace Y]
    (μ_fib : Measure Y) [IsFiniteMeasure μ_fib] (k_m : ℕ) {g : Y × ℝ → ℝ}
    (hg_m : Measurable g) (hg_nn : ∀ p, 0 ≤ g p)
    (hg_slice : ∀ y, Integrable (fun x => g (y, x)) volume) :
    Measure.map (fun p : (Y × ℝ) × ℝ => (p.1.1, dyadicSmooth k_m p.1.2 p.2))
      (((μ_fib.prod (volume : Measure ℝ)).withDensity (fun p => ENNReal.ofReal (g p))).prod
        (volume.restrict (Ico (0 : ℝ) 1))) =
    (μ_fib.prod (volume : Measure ℝ)).withDensity
      (fun p => ENNReal.ofReal (dyadicAvg k_m (fun x => g (p.1, x)) p.2)) := by
  have h1 : Measurable fun p : (Y × ℝ) × ℝ => p.1.1 := measurable_fst.fst
  have h23 : Measurable fun p : (Y × ℝ) × ℝ => (p.1.2, p.2) := measurable_fst.snd.prodMk measurable_snd
  have hsm : Measurable ((fun q : ℝ × ℝ => dyadicSmooth k_m q.1 q.2) ∘ fun p : (Y × ℝ) × ℝ => (p.1.2, p.2)) :=
    (measurable_dyadicSmooth k_m).comp h23
  have hmap_m : Measurable fun p : (Y × ℝ) × ℝ => (p.1.1, dyadicSmooth k_m p.1.2 p.2) :=
    h1.prodMk hsm
  have hg_of_m : Measurable fun p : Y × ℝ => ENNReal.ofReal (g p) := ENNReal.measurable_ofReal.comp hg_m
  have hPg_m : Measurable fun p : Y × ℝ => ENNReal.ofReal (dyadicAvg k_m (fun x => g (p.1, x)) p.2) :=
    ENNReal.measurable_ofReal.comp (measurable_dyadicAvg_prod k_m hg_m)
  refine Measure.ext fun A hA => ?_
  have hfA_m : Measurable fun p : Y × ℝ => (volume.restrict (Ico (0 : ℝ) 1))
      (Prod.mk p ⁻¹' ((fun q : (Y × ℝ) × ℝ => (q.1.1, dyadicSmooth k_m q.1.2 q.2)) ⁻¹' A)) :=
    measurable_measure_slice (volume.restrict (Ico (0 : ℝ) 1)) (hmap_m hA)
  rw [Measure.map_apply hmap_m hA, Measure.prod_apply (hmap_m hA),
    lintegral_withDensity_eq_lintegral_mul _ hg_of_m hfA_m,
    lintegral_prod _ (hg_of_m.mul hfA_m).aemeasurable,
    withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_prod _ (hPg_m.indicator hA).aemeasurable]
  refine lintegral_congr fun y => ?_
  have hAy : MeasurableSet (Prod.mk y ⁻¹' A) := hA.preimage measurable_prodMk_left
  have hgy_m : Measurable fun x : ℝ => ENNReal.ofReal (g (y, x)) :=
    ENNReal.measurable_ofReal.comp (hg_m.comp measurable_prodMk_left)
  have h1d := congrArg (fun m : Measure ℝ => m (Prod.mk y ⁻¹' A))
    (map_dyadicSmooth_withDensity_real k_m (h := fun t => g (y, t))
      (hg_m.comp measurable_prodMk_left) (fun x => hg_nn (y, x)) (hg_slice y))
  rw [Measure.map_apply (measurable_dyadicSmooth k_m) hAy,
    Measure.prod_apply ((measurable_dyadicSmooth k_m) hAy),
    lintegral_withDensity_eq_lintegral_mul _ hgy_m
      (measurable_measure_slice (volume.restrict (Ico (0 : ℝ) 1)) ((measurable_dyadicSmooth k_m) hAy)),
    withDensity_apply _ hAy, ← lintegral_indicator hAy] at h1d
  refine (lintegral_congr fun x => ?_).trans (h1d.trans (lintegral_congr fun x => ?_))
  · simp only [Pi.mul_apply]; rfl
  · by_cases hx : (y, x) ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ Prod.mk y ⁻¹' A from hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ Prod.mk y ⁻¹' A from hx)]

/-- Fiberwise translation measurable equivalence on `Idx × (Y × ℝ)` shifting only the last `ℝ`
coordinate by `δ (idx, y)` preserves any countable sum of product measures `μ_fib idx × volume`. -/
noncomputable def sumFiberTranslateEquiv {Idx Y : Type*} [MeasurableSpace Idx] [MeasurableSpace Y]
    (δ : Idx × Y → ℝ) (hδ : Measurable δ) :
    (Idx × (Y × ℝ)) ≃ᵐ (Idx × (Y × ℝ)) where
  toFun z := (z.1, (z.2.1, z.2.2 + δ (z.1, z.2.1)))
  invFun z := (z.1, (z.2.1, z.2.2 - δ (z.1, z.2.1)))
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  measurable_toFun := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).add (hδ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))))
  measurable_invFun := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).sub (hδ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))))

lemma measurePreserving_sumFiberTranslate {Idx Y : Type*} [MeasurableSpace Idx] [Countable Idx]
    [DiscreteMeasurableSpace Idx] [MeasurableSpace Y]
    (μ_fib : Idx → Measure Y) [∀ i, IsFiniteMeasure (μ_fib i)]
    (δ : Idx × Y → ℝ) (hδ : Measurable δ) :
    let ρ : Measure (Idx × (Y × ℝ)) :=
      Measure.sum fun i => Measure.map (Prod.mk i) ((μ_fib i).prod (volume : Measure ℝ))
    MeasurePreserving (sumFiberTranslateEquiv δ hδ) ρ ρ := by
  intro ρ
  refine ⟨(sumFiberTranslateEquiv δ hδ).measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply (sumFiberTranslateEquiv δ hδ).measurable hA]
  dsimp only [ρ]
  rw [Measure.sum_apply _ ((sumFiberTranslateEquiv δ hδ).measurable hA), Measure.sum_apply _ hA]
  refine tsum_congr fun i => ?_
  rw [Measure.map_apply measurable_prodMk_left ((sumFiberTranslateEquiv δ hδ).measurable hA),
    Measure.map_apply measurable_prodMk_left hA,
    Measure.prod_apply (measurable_prodMk_left ((sumFiberTranslateEquiv δ hδ).measurable hA)),
    Measure.prod_apply (measurable_prodMk_left hA)]
  refine lintegral_congr fun y => ?_
  have hslice_m : MeasurableSet (Prod.mk y ⁻¹' (Prod.mk i ⁻¹' A)) :=
    (hA.preimage measurable_prodMk_left).preimage measurable_prodMk_left
  have hpre : Prod.mk y ⁻¹' (Prod.mk i ⁻¹' ((sumFiberTranslateEquiv δ hδ) ⁻¹' A)) =
      (fun x : ℝ => x + δ (i, y)) ⁻¹' (Prod.mk y ⁻¹' (Prod.mk i ⁻¹' A)) := rfl
  rw [hpre, ← Measure.map_apply (measurable_add_const (δ (i, y))) hslice_m, map_add_right_eq_self]

end SmallParameterStandardMap.TwoPeak.R18
