module

public import SmallParameterStandardMap.TwoPeak.R18.Step9a3b2b2_R15DyadicFamily

@[expose] public section

/-!
# `R18` Step 9b1: Tag-Trimmed Offset Mixture & Separately Exchangeable Prelimit Main Array (`R15` L197, `R16` Part 1 & Part 3)

Constructs the finite-stage separately exchangeable `m × m` main orbit-array law `r15StageMainArrayLaw`
by mixing `DyadicLawData.cellFullArray` (`Step8c2b2b`) over active dyadic bands `D_band = 2^b`,
tags `θ` with fixed temporal side `θ.pOnLeft = pOnLeft`, active tiles `T`, and trimmed offsets
`x_off ∈ r15TagTrimIoo D_band θ` at the unique dyadic depth `r15OffsetDepth D_band x_off` (`R15` L197):

1. `r15TagTrimIoo` & `r15TagTrimIoo_iff_trimmedOffsetDom`: proves that `TrimmedOffsetDom SL`
   depends ONLY on `(D_band, θ)` (zero mass loss when conditioning on the tag-only interval!).
2. `r15OffsetDepth`, `r15OffsetC`, `r15OffsetDepth_spec`, and `volume_r15OffsetDepth_fiber_le`:
   packages `R15.unique_dyadic_offset_depth` at `δ = 1/32, a₀ = 1/128` (`1 ≤ c_x < 2`, `0 ≤ n_x < K`,
   each depth fiber has Lebesgue measure `≤ log 2`).
3. `DyadicLawData.depthArrayLaw` & `depthArrayLaw_props`: cell-averaged `m × m` array law
   `∑_a cellProb n a • cellFullArray m n a` with exact marginal `L.μE`, separate exchangeability,
   a.e. shared row/column labels and `≤ 2 ζ` rescaled coordinate spread, and `BL` bound
   `≤ ∑_a (cellProb n a).toReal * cellBLDist m n a`.
4. `r15StageMainArrayLaw` & `r15StageMainArrayLaw_props`: finite-sum product mixture over active
   `(b, θ, T, n)` preserving exact separate exchangeability, exact normalized `valleyMeas` entry
   marginals on every `(r, c)`, a.e. `R15` tag/tile/row/col structure, and the `c_x`-parametrized
   bounded-Lipschitz uniformity bound `≤ (log 2 / Z_act) * ∑ w_i * totalBLSum`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Tag-Only Trimmed Offset Interval & Unique Dyadic Depth -/

/-- Deterministic tag-only trimmed offset interval `((1/32) D_band, θ.bHat D_band - (1/32) D_band)`. -/
def r15TagTrimIoo (D_band : ℝ) (θ : R15Tag) : Set ℝ :=
  Ioo ((1 / 32 : ℝ) * D_band) (θ.bHat D_band - (1 / 32 : ℝ) * D_band)

lemma measurableSet_r15TagTrimIoo (D_band : ℝ) (θ : R15Tag) :
    MeasurableSet (r15TagTrimIoo D_band θ) := measurableSet_Ioo

/-- On `{ x | dyadicBand b₀(x) = D_band ∧ r15TagOf SL β x = θ }`, `TrimmedOffsetDom SL` matches
`r15TagTrimIoo D_band θ` identically (zero lost mass). -/
lemma r15TagTrimIoo_iff_trimmedOffsetDom {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {β D_band : ℝ} {θ : R15Tag}
    {x : LiftState Torus} (hDb : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band)
    (hθ : r15TagOf SL β x = θ) (x_off : ℝ) :
    (x, x_off) ∈ TrimmedOffsetDom SL ↔ x_off ∈ r15TagTrimIoo D_band θ := by
  have hb_eq : lowerBinEdge (valleySmallerRise (SL.H x) x.2.2).toReal = θ.bHat D_band := by
    have hbin : Int.floor ((valleySmallerRise (SL.H x) x.2.2).toReal * D_band) = θ.b_bin := by
      have := congrArg R15Tag.b_bin hθ
      dsimp only [r15TagOf] at this
      rwa [hDb] at this
    unfold lowerBinEdge R15Tag.bHat
    rw [hDb, hbin]
  unfold TrimmedOffsetDom r15TagTrimIoo
  simp only [mem_ofPred_eq, mem_Ioo, hDb, hb_eq]

/-- Every `x_off ∈ r15TagTrimIoo D_band θ` for a tag hit at `D_band` satisfies
`(1/32) D_band < x_off < 2 D_band`. -/
lemma r15TagTrimIoo_sub_Ioo {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {β D_band : ℝ} {θ : R15Tag}
    {x : LiftState Torus} (hb1 : 1 ≤ (valleySmallerRise (SL.H x) x.2.2).toReal)
    (hDb : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band)
    (hθ : r15TagOf SL β x = θ) :
    r15TagTrimIoo D_band θ ⊆ Ioo ((1 / 32 : ℝ) * D_band) (2 * D_band) := by
  have hsp := dyadicBand_spec hb1
  rw [hDb] at hsp
  have hb_le : θ.bHat D_band ≤ (valleySmallerRise (SL.H x) x.2.2).toReal := by
    have hbin : Int.floor ((valleySmallerRise (SL.H x) x.2.2).toReal * D_band) = θ.b_bin := by
      have := congrArg R15Tag.b_bin hθ; dsimp only [r15TagOf] at this; rwa [hDb] at this
    unfold R15Tag.bHat
    rw [div_le_iff₀ (by linarith : 0 < D_band), ← hbin]
    exact Int.floor_le _
  intro t ht
  exact ⟨ht.1, by linarith [ht.2, hb_le, hsp.2.2.1, hsp.1]⟩

/-- Unique dyadic offset scale depth `n_x ∈ ℕ` at `a₀ = 1/128` (`R15` L197). -/
def r15OffsetDepth (D_band x_off : ℝ) : ℕ :=
  (Int.floor ((Real.log (r15TileScale (1 / 128) D_band) + x_off) / Real.log 2)).toNat

/-- Rescaling factor `c_x = d_tile * 2^{-n_x} * exp x_off ∈ [1, 2)` (`R15` L197). -/
def r15OffsetC (D_band x_off : ℝ) : ℝ :=
  r15TileScale (1 / 128) D_band * (2 : ℝ) ^ (-(r15OffsetDepth D_band x_off : ℤ)) * Real.exp x_off

lemma measurable_r15OffsetDepth (D_band : ℝ) : Measurable (r15OffsetDepth D_band) := by
  unfold r15OffsetDepth
  exact (measurable_of_countable Int.toNat).comp
    (Int.measurable_floor.comp ((measurable_const.add measurable_id).div_const _))

lemma measurable_r15OffsetC (D_band : ℝ) : Measurable (r15OffsetC D_band) := by
  unfold r15OffsetC
  have hz : Measurable fun x_off : ℝ => (2 : ℝ) ^ (-(r15OffsetDepth D_band x_off : ℤ)) :=
    (measurable_of_countable fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))).comp (measurable_r15OffsetDepth D_band)
  exact (measurable_const.mul hz).mul Real.measurable_exp

/-- Specification of `r15OffsetDepth` and `r15OffsetC` via `R15.unique_dyadic_offset_depth`
at `δ = 1/32, a₀ = 1/128`. -/
lemma r15OffsetDepth_spec {D_band x_off : ℝ} (hD : 128 ≤ D_band)
    (hx_lo : (1 / 32 : ℝ) * D_band < x_off) (hx_hi : x_off < 2 * D_band) :
    r15OffsetDepth D_band x_off < r15TileDepth D_band ∧
    1 ≤ r15OffsetC D_band x_off ∧ r15OffsetC D_band x_off < 2 ∧
    0 ≤ Int.floor ((Real.log (r15TileScale (1 / 128) D_band) + x_off) / Real.log 2) := by
  have hu := unique_dyadic_offset_depth (δ := 1 / 32) (D := D_band) (x := x_off)
    (by norm_num) (by norm_num) (by linarith) hx_lo hx_hi
  dsimp only at hu
  have h128 : (1 / 32 : ℝ) / 4 = 1 / 128 := by norm_num
  rw [h128] at hu
  have hts : (2 : ℝ) ^ (-(Nat.ceil ((1 / 128 : ℝ) * D_band / Real.log 2) : ℤ)) =
      r15TileScale (1 / 128) D_band := rfl
  have htd : Nat.ceil (3 * D_band / Real.log 2) = r15TileDepth D_band := rfl
  rw [hts, htd] at hu
  set n_int : ℤ := Int.floor ((Real.log (r15TileScale (1 / 128) D_band) + x_off) / Real.log 2)
  have hcast : ((r15OffsetDepth D_band x_off : ℕ) : ℤ) = n_int := Int.toNat_of_nonneg hu.1
  refine ⟨?_, ?_, ?_, hu.1⟩
  · exact_mod_cast (hcast.symm ▸ hu.2.1 : ((r15OffsetDepth D_band x_off : ℕ) : ℤ) < (r15TileDepth D_band : ℤ))
  · simpa only [r15OffsetC, hcast] using hu.2.2.1
  · simpa only [r15OffsetC, hcast] using hu.2.2.2.1

/-- Every depth-`n` fiber inside `((1/32) D_band, 2 D_band)` has Lebesgue measure `≤ log 2`. -/
lemma volume_r15OffsetDepth_fiber_le {D_band : ℝ} (hD : 128 ≤ D_band) (n : ℕ) :
    (volume : Measure ℝ)
      { x_off : ℝ | (1 / 32 : ℝ) * D_band < x_off ∧ x_off < 2 * D_band ∧
        r15OffsetDepth D_band x_off = n } ≤ ENNReal.ofReal (Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a : ℝ := (n : ℝ) * Real.log 2 - Real.log (r15TileScale (1 / 128) D_band)
  let b : ℝ := ((n : ℝ) + 1) * Real.log 2 - Real.log (r15TileScale (1 / 128) D_band)
  have hsub : { x_off : ℝ | (1 / 32 : ℝ) * D_band < x_off ∧ x_off < 2 * D_band ∧
      r15OffsetDepth D_band x_off = n } ⊆ Ico a b := by
    intro x_off ⟨hxlo, hxhi, hn⟩
    have hnn := (r15OffsetDepth_spec hD hxlo hxhi).2.2.2
    have hfl_eq : Int.floor ((Real.log (r15TileScale (1 / 128) D_band) + x_off) / Real.log 2) = (n : ℤ) := by
      have h1 : ((r15OffsetDepth D_band x_off : ℕ) : ℤ) =
          Int.floor ((Real.log (r15TileScale (1 / 128) D_band) + x_off) / Real.log 2) :=
        Int.toNat_of_nonneg hnn
      rw [← h1, hn]
    have h1 := Int.floor_le ((Real.log (r15TileScale (1 / 128) D_band) + x_off) / Real.log 2)
    have h2 := Int.lt_floor_add_one ((Real.log (r15TileScale (1 / 128) D_band) + x_off) / Real.log 2)
    rw [hfl_eq] at h1 h2
    have h1' := (le_div_iff₀ hlog2).mp (by exact_mod_cast h1)
    have h2' : Real.log (r15TileScale (1 / 128) D_band) + x_off < ((n : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp (by push_cast at h2; exact h2)
    exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_le_ofReal (by dsimp only [a, b]; linarith)

/-! ## 2. Cell-Averaged Depth-`n` Array Law `DyadicLawData.depthArrayLaw` -/

/-- Cell-averaged separately exchangeable `m × m` array law at dyadic depth `n`:
`∑_{a : Fin (2^n) × Fin (2^n)} P(A_n = a) • cellFullArray m n a`. -/
def DyadicLawData.depthArrayLaw {E R C : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace R] [StandardBorelSpace R] [Nonempty R]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n : ℕ) : Measure (Fin m → Fin m → E) :=
  ∑ a : Fin (2 ^ n) × Fin (2 ^ n), L.cellProb n a • L.cellFullArray m n a

/-- Complete properties of `L.depthArrayLaw m n`: probability measure, separate exchangeability,
exact entry marginal `L.μE`, a.e. shared row/col labels + common depth-`n` square + `≤ 2 ζ` spread,
and bounded-Lipschitz distance bound to `unifCube (2 * m)`. -/
theorem DyadicLawData.depthArrayLaw_props {E R C : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace R] [StandardBorelSpace R] [Nonempty R]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) {m n : ℕ} (hm : 0 < m) (hnK : n ≤ L.K) :
    IsProbabilityMeasure (L.depthArrayLaw m n) ∧
    (∀ στ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
      (L.depthArrayLaw m n).map (fun M i j => M (στ.1 i) (στ.2 j)) = L.depthArrayLaw m n) ∧
    (∀ i j : Fin m, (L.depthArrayLaw m n).map (fun M => M i j) = L.μE) ∧
    (∀ᵐ M ∂(L.depthArrayLaw m n),
      (∀ i j j' : Fin m, L.R_of (M i j) = L.R_of (M i j')) ∧
      (∀ i i' j : Fin m, L.C_of (M i j) = L.C_of (M i' j)) ∧
      (∀ i j : Fin m, M i j ∈ L.Sfull) ∧
      (∀ i j i' j' : Fin m, L.sqMap n (M i j) = L.sqMap n (M i' j')) ∧
      (∀ i j : Fin m,
        |dyadicRescale n (L.u (M i j)) - arrayCoordAvg L.u L.v n m M ⟨j.val, by omega⟩| ≤ 2 * L.ζ ∧
        |dyadicRescale n (L.v (M i j)) - arrayCoordAvg L.u L.v n m M ⟨m + i.val, by omega⟩| ≤ 2 * L.ζ) ∧
      (∀ k : Fin (2 * m), arrayCoordAvg L.u L.v n m M k ∈ Icc (0 : ℝ) 1)) ∧
    (∀ φ : (Fin (2 * m) → ℝ) → ℝ, IsBLTest φ →
      |∫ M, φ (arrayCoordAvg L.u L.v n m M) ∂(L.depthArrayLaw m n) -
        ∫ z, φ z ∂(unifCube (2 * m))| ≤
        ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (L.cellProb n a).toReal * L.cellBLDist m n a) := by
  have hsum_one : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), L.cellProb n a = 1 := by
    unfold DyadicLawData.cellProb
    rw [← measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
      (fun x _ => measurableSet_singleton x)]
    have hu : (⋃ a ∈ (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n))), ({a} : Set _)) = univ := by ext y; simp
    rw [hu, measure_univ]
  have hProb_each : ∀ a : Fin (2 ^ n) × Fin (2 ^ n), IsProbabilityMeasure (L.cellFullArray m n a) := fun a =>
    ⟨by rw [DyadicLawData.cellFullArray, Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  have hProb : IsProbabilityMeasure (L.depthArrayLaw m n) := by
    refine ⟨?_⟩
    rw [DyadicLawData.depthArrayLaw, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact hsum_one
  refine ⟨hProb, ?_, ?_, ?_, ?_⟩
  · -- Separate exchangeability
    intro στ
    have hm_p : Measurable fun M : Fin m → Fin m → E => fun i j => M (στ.1 i) (στ.2 j) := by fun_prop
    rw [DyadicLawData.depthArrayLaw, Measure.map_finset_sum hm_p.aemeasurable]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Measure.map_smul _ hm_p.aemeasurable]
    by_cases ha : L.cellProb n a = 0
    · simp [ha]
    · rw [(L.cellFullArray_props hm hnK a ha).2.1 στ]
  · -- Exact entry marginal `L.μE`
    intro i j
    have hm_ev : Measurable fun M : Fin m → Fin m → E => M i j := by fun_prop
    rw [DyadicLawData.depthArrayLaw, Measure.map_finset_sum hm_ev.aemeasurable]
    ext s hs
    rw [FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ a : Fin (2 ^ n) × Fin (2 ^ n),
        ((L.cellProb n a • L.cellFullArray m n a).map (fun M => M i j)) s =
          L.μE (s ∩ L.sqMap n ⁻¹' {a}) := fun a => by
      rw [Measure.map_smul _ hm_ev.aemeasurable, Measure.smul_apply, smul_eq_mul]
      by_cases ha : L.cellProb n a = 0
      · rw [ha, zero_mul]
        have h0 : L.μE (L.sqMap n ⁻¹' {a}) = 0 := by rwa [← L.cellProb_eq n a]
        exact (le_antisymm ((measure_mono inter_subset_right).trans_eq h0) zero_le).symm
      · rw [(L.cellFullArray_props hm hnK a ha).2.2.1 i j, L.cellLaw_apply n a ha hs,
          ← mul_assoc, ENNReal.mul_inv_cancel ha (measure_ne_top _ _), one_mul]
    simp_rw [hterm]
    rw [← measure_biUnion_finset (f := fun a => s ∩ L.sqMap n ⁻¹' {a})
      (fun a₁ _ a₂ _ hne => disjoint_left.mpr fun e h1 h2 => hne (h1.2.symm.trans h2.2))
      (fun a _ => hs.inter ((L.measurable_sqMap n) (measurableSet_singleton a)))]
    congr 1; ext e; simp
  · -- A.e. row/col labels, `Sfull`, common square, spread, and `[0, 1]`
    rw [DyadicLawData.depthArrayLaw, ae_iff]
    rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_zero_iff]
    intro a _
    rw [Measure.smul_apply, smul_eq_mul]
    by_cases ha : L.cellProb n a = 0
    · simp [ha]
    · have hae := (L.cellFullArray_props hm hnK a ha).2.2.2
      rw [mul_eq_zero]; right; rw [← ae_iff]
      exact hae.mono fun M hM => ⟨hM.1, hM.2.1, fun i j => (hM.2.2.1 i j).1,
        fun i j i' j' => (hM.2.2.1 i j).2.trans (hM.2.2.1 i' j').2.symm, hM.2.2.2.1, hM.2.2.2.2⟩
  · -- BL bound via finite-sum integral decomposition
    intro φ hφ
    have hφ_m : Measurable φ := hφ.1
    have havg_m : Measurable (arrayCoordAvg L.u L.v n m) := measurable_arrayCoordAvg L.hu L.hv n m
    have hbd_each : ∀ a : Fin (2 ^ n) × Fin (2 ^ n),
        Integrable (fun M => φ (arrayCoordAvg L.u L.v n m M)) (L.cellProb n a • L.cellFullArray m n a) := fun a => by
      have : IsFiniteMeasure (L.cellProb n a • L.cellFullArray m n a) :=
        ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact measure_lt_top _ _⟩
      exact Integrable.of_bound (hφ_m.comp havg_m).aestronglyMeasurable 1 (ae_of_all _ fun M => hφ.2.1 _)
    have hint_sum : ∫ M, φ (arrayCoordAvg L.u L.v n m M) ∂(L.depthArrayLaw m n) =
        ∑ a : Fin (2 ^ n) × Fin (2 ^ n),
          (L.cellProb n a).toReal * ∫ z, φ z ∂(L.cellZLaw m n a) := by
      rw [DyadicLawData.depthArrayLaw, integral_finsetSum_measure (fun a _ => hbd_each a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_smul_measure, smul_eq_mul]
      congr 1
      rw [DyadicLawData.cellZLaw, integral_map havg_m.aemeasurable hφ_m.aestronglyMeasurable]
    have hsum_real : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (L.cellProb n a).toReal = 1 := L.sum_cellProb_toReal n
    have hdiff : ∫ M, φ (arrayCoordAvg L.u L.v n m M) ∂(L.depthArrayLaw m n) -
        ∫ z, φ z ∂(unifCube (2 * m)) =
        ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (L.cellProb n a).toReal *
          (∫ z, φ z ∂(L.cellZLaw m n a) - ∫ z, φ z ∂(unifCube (2 * m))) := by
      rw [hint_sum]
      calc _ = (∑ a, (L.cellProb n a).toReal * ∫ z, φ z ∂(L.cellZLaw m n a)) -
              (∑ a, (L.cellProb n a).toReal) * ∫ z, φ z ∂(unifCube (2 * m)) := by rw [hsum_real, one_mul]
        _ = _ := by rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine le_csSup ?_ ⟨φ, hφ, rfl⟩
    refine ⟨2, ?_⟩
    rintro d ⟨ψ, hψ, rfl⟩
    have _ : IsProbabilityMeasure (L.cellZLaw m n a) := L.isProbabilityMeasure_cellZLaw m n a
    have _ : IsProbabilityMeasure (unifCube (2 * m)) := inferInstance
    have h1 : |∫ z, ψ z ∂(L.cellZLaw m n a)| ≤ 1 := by
      calc |∫ z, ψ z ∂(L.cellZLaw m n a)|
          ≤ ∫ z, |ψ z| ∂(L.cellZLaw m n a) := abs_integral_le_integral_abs
        _ ≤ ∫ _z, (1 : ℝ) ∂(L.cellZLaw m n a) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const 1)
              (ae_of_all _ fun z => hψ.2.1 z)
        _ = 1 := by simp
    have h2 : |∫ z, ψ z ∂(unifCube (2 * m))| ≤ 1 := by
      calc |∫ z, ψ z ∂(unifCube (2 * m))|
          ≤ ∫ z, |ψ z| ∂(unifCube (2 * m)) := abs_integral_le_integral_abs
        _ ≤ ∫ _z, (1 : ℝ) ∂(unifCube (2 * m)) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const 1)
              (ae_of_all _ fun z => hψ.2.1 z)
        _ = 1 := by simp
    linarith [abs_sub (∫ z, ψ z ∂(L.cellZLaw m n a)) (∫ z, ψ z ∂(unifCube (2 * m)))]

/-! ## 3. Multi-Band Stage Main Array Mixture (`R15` L197, `R16` Part 1 & Part 3) -/

/-- Index type `(b, θ, T)` for active dyadic band `2^b`, tag `θ`, and tile `T`. -/
abbrev R15BandTileIdx := Σ _b : ℕ, Σ _θ : R15Tag, ℤ × ℤ

/-- Slice `S_pair` of `LiftState Torus` for index `idx = ⟨b, θ, T⟩` at height cutoff `J`. -/
def r15BandTileSlice {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ)
    (Sel : Set (LiftState Torus)) (J : ℕ) (idx : R15BandTileIdx) : Set (LiftState Torus) :=
  r15TagSlice SL β Sel ((2 : ℝ) ^ idx.1) J idx.2.1 ∩
    r15TileIdx F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 ⁻¹' {idx.2.2}

/-- Offset depth slice `r15TagTrimIoo (2^b) θ ∩ r15OffsetDepth (2^b) ⁻¹' {n}` on `ℝ`. -/
def r15OffsetDepthSlice (idx : R15BandTileIdx) (n : ℕ) : Set ℝ :=
  r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 ∩ r15OffsetDepth ((2 : ℝ) ^ idx.1) ⁻¹' {n}

lemma measurableSet_r15OffsetDepthSlice (idx : R15BandTileIdx) (n : ℕ) :
    MeasurableSet (r15OffsetDepthSlice idx n) :=
  (measurableSet_r15TagTrimIoo _ _).inter
    ((measurable_r15OffsetDepth _) (measurableSet_singleton n))

/-- Multi-band finite-stage main array law `Λ_main` on `ℝ × ℝ × (Fin m → Fin m → LiftState Torus)`
carrying `(D_band, x_off, M)` as a finite weighted sum of product measures over active
`(b, θ, T) ∈ I_act` and dyadic offset depths `n ∈ Finset.range (r15TileDepth (2^b))`. -/
def r15StageMainArrayLaw {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ)
    (Sel : Set (LiftState Torus)) (J m : ℕ)
    (I_act : Finset R15BandTileIdx)
    (L_fam : R15BandTileIdx → DyadicLawData (LiftState Torus) R15RowLabel ℤ) :
    Measure (ℝ × ℝ × (Fin m → Fin m → LiftState Torus)) :=
  let _ : StandardBorelSpace (LiftState Torus) := standardBorelSpace_liftStateTorus
  let Z_act : ℝ≥0∞ := ∑ idx ∈ I_act,
    SL.ν (r15BandTileSlice SL β Sel J idx) * volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)
  Z_act⁻¹ • ∑ idx ∈ I_act,
    SL.ν (r15BandTileSlice SL β Sel J idx) •
      ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
        (Measure.dirac ((2 : ℝ) ^ idx.1)).prod
          ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n))

/-- Rescaled `2 m`-coordinate average of a main-array outcome `(D_band, x_off, M)` computed at the
unique dyadic depth `r15OffsetDepth D_band x_off` using the tag `r15TagOf SL β (M 0 0)`. -/
def r15MainArrayZ {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ) {m : ℕ} (hm : 0 < m)
    (ω : ℝ × ℝ × (Fin m → Fin m → LiftState Torus)) : Fin (2 * m) → ℝ :=
  let D_band := ω.1
  let x_off := ω.2.1
  let M := ω.2.2
  let θ := r15TagOf SL β (M ⟨0, hm⟩ ⟨0, hm⟩)
  let n := r15OffsetDepth D_band x_off
  arrayCoordAvg
    (fun x => (r15TileUnitCoord F k_s β (1 / 128) D_band θ x).1)
    (fun x => (r15TileUnitCoord F k_s β (1 / 128) D_band θ x).2) n m M

/-- Master finite-stage properties of `r15StageMainArrayLaw`:
1. `IsProbabilityMeasure Λ_main`.
2. Separate exchangeability in rows and columns fixing `(D_band, x_off)`.
3. Exact entry marginal `(r, c) ↦ (M r c, x_off)` equals normalized `SL.ν.prod volume` restricted
   to the exact union `⋃ idx ∈ I_act, S_pair idx ×ˢ r15TagTrimIoo (2^idx.1) idx.2.1`.
4. Almost surely `idx ∈ I_act`, `x_off ∈ r15TagTrimIoo`, shared `θ`, shared `T`, shared row `R_of`,
   shared col `C_of`, common depth-`n_x` square, `≤ 2 ζ` rescaled spread around `r15MainArrayZ`,
   and `r15MainArrayZ ∈ [0, 1]^{2m}`.
5. For every `c_x`-parametrized bounded-Lipschitz test `Φ : ℝ → (Fin (2 * m) → ℝ) → ℝ`,
   `|∫ ω, Φ (r15OffsetC ω.1 ω.2.1) (r15MainArrayZ SL β hm ω) ∂Λ_main -
      ∫ ω, (∫ z, Φ (r15OffsetC ω.1 ω.2.1) z ∂unifCube (2 * m)) ∂Λ_main| ≤
      (Real.log 2 / Z_act.toReal) * ∑ idx ∈ I_act, (SL.ν (S_pair idx)).toReal * (L_fam idx).totalBLSum m`. -/
theorem r15StageMainArrayLaw_props {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) {β : ℝ}
    {Sel : Set (LiftState Torus)} (hSel_m : MeasurableSet Sel)
    {J m : ℕ} (hm : 0 < m)
    (I_act : Finset R15BandTileIdx)
    (L_fam : R15BandTileIdx → DyadicLawData (LiftState Torus) R15RowLabel ℤ)
    (hI_disj : ∀ idx₁ ∈ I_act, ∀ idx₂ ∈ I_act, idx₁ ≠ idx₂ →
      Disjoint (r15BandTileSlice SL β Sel J idx₁) (r15BandTileSlice SL β Sel J idx₂))
    (hI_spec : ∀ idx ∈ I_act,
      (128 : ℝ) ≤ (2 : ℝ) ^ idx.1 ∧
      0 < SL.ν (r15BandTileSlice SL β Sel J idx) ∧
      r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 ⊆ Ioo ((1 / 32 : ℝ) * (2 : ℝ) ^ idx.1) (2 * (2 : ℝ) ^ idx.1) ∧
      (L_fam idx).μE = (SL.ν (r15BandTileSlice SL β Sel J idx))⁻¹ • SL.ν.restrict (r15BandTileSlice SL β Sel J idx) ∧
      (L_fam idx).K = r15TileDepth ((2 : ℝ) ^ idx.1) ∧
      (L_fam idx).R_of = r15RowLabelOf SL (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 ∧
      (L_fam idx).C_of = (L_fam idx).C_of ∧
      (L_fam idx).u = (fun x => (r15TileUnitCoord F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 x).1) ∧
      (L_fam idx).v = (fun x => (r15TileUnitCoord F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1 x).2) ∧
      (L_fam idx).Sfull = r15BandTileSlice SL β Sel J idx)
    (hZ_pos : 0 < ∑ idx ∈ I_act,
      SL.ν (r15BandTileSlice SL β Sel J idx) * volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)) :
    let _ : StandardBorelSpace (LiftState Torus) := standardBorelSpace_liftStateTorus
    let Z_act : ℝ≥0∞ := ∑ idx ∈ I_act,
      SL.ν (r15BandTileSlice SL β Sel J idx) * volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)
    let Λ := r15StageMainArrayLaw SL β Sel J m I_act L_fam
    let Dom : Set (LiftState Torus × ℝ) :=
      ⋃ idx ∈ I_act, r15BandTileSlice SL β Sel J idx ×ˢ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1
    IsProbabilityMeasure Λ ∧
    (∀ στ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
      Λ.map (fun ω => (ω.1, ω.2.1, fun i j => ω.2.2 (στ.1 i) (στ.2 j))) = Λ) ∧
    (∀ i j : Fin m,
      Λ.map (fun ω => (ω.2.2 i j, ω.2.1)) = Z_act⁻¹ • (SL.ν.prod volume).restrict Dom) ∧
    (∀ᵐ ω ∂Λ,
      ∃ idx ∈ I_act,
        ω.1 = (2 : ℝ) ^ idx.1 ∧
        ω.2.1 ∈ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 ∧
        (∀ i j : Fin m, ω.2.2 i j ∈ r15BandTileSlice SL β Sel J idx) ∧
        (∀ i j j' : Fin m, (L_fam idx).R_of (ω.2.2 i j) = (L_fam idx).R_of (ω.2.2 i j')) ∧
        (∀ i i' j : Fin m, (L_fam idx).C_of (ω.2.2 i j) = (L_fam idx).C_of (ω.2.2 i' j)) ∧
        (∀ i j : Fin m,
          |dyadicRescale (r15OffsetDepth ω.1 ω.2.1) ((L_fam idx).u (ω.2.2 i j)) -
            r15MainArrayZ SL β hm ω ⟨j.val, by omega⟩| ≤ 2 * (L_fam idx).ζ ∧
          |dyadicRescale (r15OffsetDepth ω.1 ω.2.1) ((L_fam idx).v (ω.2.2 i j)) -
            r15MainArrayZ SL β hm ω ⟨m + i.val, by omega⟩| ≤ 2 * (L_fam idx).ζ) ∧
        (∀ k : Fin (2 * m), r15MainArrayZ SL β hm ω k ∈ Icc (0 : ℝ) 1)) ∧
    (∀ (Φ : ℝ → (Fin (2 * m) → ℝ) → ℝ),
      Measurable (Function.uncurry Φ) →
      (∀ c : ℝ, IsBLTest (Φ c)) →
      |∫ ω, Φ (r15OffsetC ω.1 ω.2.1) (r15MainArrayZ SL β hm ω) ∂Λ -
        ∫ ω, (∫ z, Φ (r15OffsetC ω.1 ω.2.1) z ∂(unifCube (2 * m))) ∂Λ| ≤
        (Real.log 2 / Z_act.toReal) *
          ∑ idx ∈ I_act, (SL.ν (r15BandTileSlice SL β Sel J idx)).toReal * (L_fam idx).totalBLSum m) := by
  intro _ Z_act Λ Dom
  have := SL.isProb
  have hS_m : ∀ idx : R15BandTileIdx, MeasurableSet (r15BandTileSlice SL β Sel J idx) := fun idx =>
    (measurableSet_r15TagSlice SL β hSel_m _ J idx.2.1).inter
      ((measurable_r15TileIdx F k_s β (1 / 128) _ idx.2.1) (measurableSet_singleton idx.2.2))
  have hvol_lt : ∀ idx ∈ I_act, volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1) < ⊤ := fun idx hi => by
    refine lt_of_le_of_lt (measure_mono (hI_spec idx hi).2.2.1) ?_
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hZ_lt : Z_act < ⊤ := by
    dsimp only [Z_act]
    exact ENNReal.sum_lt_top.mpr fun idx hi => ENNReal.mul_lt_top (measure_lt_top _ _) (hvol_lt idx hi)
  have hZ_ne0 : Z_act ≠ 0 := hZ_pos.ne'
  have hZ_neT : Z_act ≠ ⊤ := hZ_lt.ne
  have hZ_real_pos : 0 < Z_act.toReal := ENNReal.toReal_pos hZ_ne0 hZ_neT
  -- Depth partition of `r15TagTrimIoo` for every `idx ∈ I_act`
  have hdepth_part : ∀ idx ∈ I_act,
      (⋃ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)), r15OffsetDepthSlice idx n) =
        r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 := fun idx hi => by
    ext t; simp only [mem_iUnion, Finset.mem_range, r15OffsetDepthSlice, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, ht, _⟩; exact ht
    · intro ht
      have hsub := (hI_spec idx hi).2.2.1 ht
      exact ⟨r15OffsetDepth ((2 : ℝ) ^ idx.1) t,
        (r15OffsetDepth_spec (hI_spec idx hi).1 hsub.1 hsub.2).1, ht, rfl⟩
  have hdepth_disj : ∀ idx : R15BandTileIdx, ∀ n₁ ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
      ∀ n₂ ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)), n₁ ≠ n₂ →
        Disjoint (r15OffsetDepthSlice idx n₁) (r15OffsetDepthSlice idx n₂) := fun idx _ _ _ _ hne =>
    disjoint_left.mpr fun t h1 h2 => hne (h1.2.symm.trans h2.2)
  have hvol_sum : ∀ idx ∈ I_act,
      ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)), volume (r15OffsetDepthSlice idx n) =
        volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1) := fun idx hi => by
    rw [← measure_biUnion_finset (hdepth_disj idx) (fun n _ => measurableSet_r15OffsetDepthSlice idx n),
      hdepth_part idx hi]
  have hvol_slice_lt : ∀ idx ∈ I_act, ∀ n : ℕ, volume (r15OffsetDepthSlice idx n) < ⊤ := fun idx hi n =>
    lt_of_le_of_lt (measure_mono inter_subset_left) (hvol_lt idx hi)
  have hdepth_prob : ∀ idx ∈ I_act, ∀ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
      IsProbabilityMeasure ((L_fam idx).depthArrayLaw m n) := fun idx hi n hn =>
    ((L_fam idx).depthArrayLaw_props hm (by rw [(hI_spec idx hi).2.2.2.2.1]; exact (Finset.mem_range.mp hn).le)).1
  have hslice_fin : ∀ idx ∈ I_act, ∀ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
      IsFiniteMeasure (volume.restrict (r15OffsetDepthSlice idx n)) := fun idx hi n _ =>
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_slice_lt idx hi n⟩
  -- 1. Probability measure
  have hProb : IsProbabilityMeasure Λ := by
    refine ⟨?_⟩
    dsimp only [Λ, r15StageMainArrayLaw]
    rw [Measure.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ idx ∈ I_act,
        (SL.ν (r15BandTileSlice SL β Sel J idx) •
          ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
            (Measure.dirac ((2 : ℝ) ^ idx.1)).prod
              ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n))) univ =
          SL.ν (r15BandTileSlice SL β Sel J idx) * volume (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1) := fun idx hi => by
      rw [Measure.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
      congr 1
      rw [← hvol_sum idx hi]
      refine Finset.sum_congr rfl fun n hn => ?_
      have _ := hdepth_prob idx hi n hn
      have _ := hslice_fin idx hi n hn
      rw [← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod,
        Measure.dirac_apply_of_mem (mem_univ _), one_mul, Measure.restrict_apply_univ, measure_univ, mul_one]
    rw [Finset.sum_congr rfl hterm]
    exact ENNReal.inv_mul_cancel hZ_ne0 hZ_neT
  refine ⟨hProb, ?_, ?_, ?_, ?_⟩
  · -- 2. Separate exchangeability
    intro στ
    have hm_p : Measurable fun ω : ℝ × ℝ × (Fin m → Fin m → LiftState Torus) =>
        (ω.1, ω.2.1, fun i j => ω.2.2 (στ.1 i) (στ.2 j)) := by fun_prop
    have hm_arr : Measurable fun M : Fin m → Fin m → LiftState Torus => fun i j => M (στ.1 i) (στ.2 j) := by fun_prop
    dsimp only [Λ, r15StageMainArrayLaw]
    rw [Measure.map_smul _ hm_p.aemeasurable, Measure.map_finset_sum hm_p.aemeasurable]
    congr 1
    refine Finset.sum_congr rfl fun idx hi => ?_
    rw [Measure.map_smul _ hm_p.aemeasurable, Measure.map_finset_sum hm_p.aemeasurable]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have _ := hdepth_prob idx hi n hn
    have _ := hslice_fin idx hi n hn
    have hmap_inner : ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n)).map
        (Prod.map id (fun M i j => M (στ.1 i) (στ.2 j))) =
        (volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n) := by
      rw [← Measure.map_prod_map _ _ measurable_id hm_arr, Measure.map_id,
        ((L_fam idx).depthArrayLaw_props hm (by rw [(hI_spec idx hi).2.2.2.2.1]; exact (Finset.mem_range.mp hn).le)).2.1 στ]
    have hmap_outer : ((Measure.dirac ((2 : ℝ) ^ idx.1)).prod
        ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n))).map
        (Prod.map id (Prod.map id (fun M i j => M (στ.1 i) (στ.2 j)))) =
        (Measure.dirac ((2 : ℝ) ^ idx.1)).prod
          ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hm_arr), Measure.map_id, hmap_inner]
    exact hmap_outer
  · -- 3. Exact entry marginal `(M i j, x_off)`
    intro i j
    have hm_ev : Measurable fun ω : ℝ × ℝ × (Fin m → Fin m → LiftState Torus) => (ω.2.2 i j, ω.2.1) := by fun_prop
    dsimp only [Λ, r15StageMainArrayLaw]
    rw [Measure.map_smul _ hm_ev.aemeasurable, Measure.map_finset_sum hm_ev.aemeasurable]
    congr 1
    have hterm : ∀ idx ∈ I_act,
        (SL.ν (r15BandTileSlice SL β Sel J idx) •
          ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
            (Measure.dirac ((2 : ℝ) ^ idx.1)).prod
              ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n))).map
            (fun ω => (ω.2.2 i j, ω.2.1)) =
          (SL.ν.prod volume).restrict (r15BandTileSlice SL β Sel J idx ×ˢ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1) := fun idx hi => by
      rw [Measure.map_smul _ hm_ev.aemeasurable, Measure.map_finset_sum hm_ev.aemeasurable]
      have hinner : ∀ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
          ((Measure.dirac ((2 : ℝ) ^ idx.1)).prod
            ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n))).map
              (fun ω => (ω.2.2 i j, ω.2.1)) =
            (L_fam idx).μE.prod (volume.restrict (r15OffsetDepthSlice idx n)) := fun n hn => by
        have _ := hdepth_prob idx hi n hn
        have _ := hslice_fin idx hi n hn
        have hm_p2 : Measurable fun p : ℝ × (Fin m → Fin m → LiftState Torus) => (p.2 i j, p.1) := by fun_prop
        have hcomp : (fun ω : ℝ × ℝ × (Fin m → Fin m → LiftState Torus) => (ω.2.2 i j, ω.2.1)) =
            (fun p : ℝ × (Fin m → Fin m → LiftState Torus) => (p.2 i j, p.1)) ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map hm_p2 measurable_snd, Measure.map_snd_prod,
          Measure.dirac_apply_of_mem (mem_univ _), one_smul]
        have hcomp2 : (fun p : ℝ × (Fin m → Fin m → LiftState Torus) => (p.2 i j, p.1)) =
            Prod.swap ∘ Prod.map id (fun M => M i j) := rfl
        rw [hcomp2, ← Measure.map_map measurable_swap (measurable_id.prodMap (by fun_prop)),
          ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
          ((L_fam idx).depthArrayLaw_props hm (by rw [(hI_spec idx hi).2.2.2.2.1]; exact (Finset.mem_range.mp hn).le)).2.2.1 i j,
          Measure.prod_swap]
      rw [Finset.sum_congr rfl hinner]
      ext s hs
      rw [Measure.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
        Measure.restrict_apply hs]
      have hprod_sum : ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
          ((L_fam idx).μE.prod (volume.restrict (r15OffsetDepthSlice idx n))) s =
          ((L_fam idx).μE.prod (volume.restrict (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1))) s := by
        have _ : IsFiniteMeasure (volume.restrict (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt idx hi⟩
        have hLHS : ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
            ((L_fam idx).μE.prod (volume.restrict (r15OffsetDepthSlice idx n))) s =
            ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
              ∫⁻ e, (volume.restrict (r15OffsetDepthSlice idx n)) (Prod.mk e ⁻¹' s) ∂(L_fam idx).μE :=
          Finset.sum_congr rfl fun n hn => by have _ := hslice_fin idx hi n hn; exact Measure.prod_apply hs
        rw [hLHS, Measure.prod_apply hs, ← lintegral_finsetSum _ fun n _ => measurable_measure_prodMk_left hs]
        refine lintegral_congr fun e => ?_
        have hpe : MeasurableSet (Prod.mk e ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
        rw [Measure.restrict_apply hpe]
        simp_rw [Measure.restrict_apply hpe]
        rw [← measure_biUnion_finset
          (fun n₁ hn₁ n₂ hn₂ hne => (hdepth_disj idx n₁ hn₁ n₂ hn₂ hne).mono inter_subset_right inter_subset_right)
          (fun n _ => hpe.inter (measurableSet_r15OffsetDepthSlice idx n)), ← Set.inter_iUnion₂, hdepth_part idx hi]
      have _ : IsFiniteMeasure (volume.restrict (r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt idx hi⟩
      rw [hprod_sum, (hI_spec idx hi).2.2.2.1, Measure.prod_apply hs, lintegral_smul_measure,
        smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (hI_spec idx hi).2.1.ne' (measure_ne_top _ _),
        one_mul, ← Measure.prod_apply hs, Measure.prod_restrict, Measure.restrict_apply hs]
    rw [Finset.sum_congr rfl hterm]
    ext s hs
    rw [FunLike.coe_sum, Finset.sum_apply, Measure.restrict_apply hs]
    simp_rw [Measure.restrict_apply hs]
    rw [← measure_biUnion_finset
      (f := fun idx => s ∩ (r15BandTileSlice SL β Sel J idx ×ˢ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1))
      (fun idx₁ h₁ idx₂ h₂ hne => disjoint_left.mpr fun p h1 h2 =>
        disjoint_left.mp (hI_disj idx₁ h₁ idx₂ h₂ hne) h1.2.1 h2.2.1)
      (fun idx _ => hs.inter ((hS_m idx).prod (measurableSet_r15TagTrimIoo _ _))), ← Set.inter_iUnion₂]
  · -- 4. A.e. structure
    dsimp only [Λ, r15StageMainArrayLaw]
    rw [ae_iff, Measure.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun idx hi => ?_
    rw [Measure.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun n hn => ?_
    have _ := hdepth_prob idx hi n hn
    have _ := hslice_fin idx hi n hn
    rw [← ae_iff]
    have hae_dir : ∀ᵐ d ∂(Measure.dirac ((2 : ℝ) ^ idx.1)), d = (2 : ℝ) ^ idx.1 :=
      ae_iff.mpr (by
        rw [show { d : ℝ | ¬ d = (2 : ℝ) ^ idx.1 } = {(2 : ℝ) ^ idx.1}ᶜ from rfl,
          Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp)
    have hae_off : ∀ᵐ t ∂(volume.restrict (r15OffsetDepthSlice idx n)), t ∈ r15OffsetDepthSlice idx n :=
      ae_restrict_mem (measurableSet_r15OffsetDepthSlice idx n)
    have hae_arr := ((L_fam idx).depthArrayLaw_props hm (n := n)
      (by rw [(hI_spec idx hi).2.2.2.2.1]; exact (Finset.mem_range.mp hn).le)).2.2.2.1
    have h1 : ∀ᵐ ω ∂((Measure.dirac ((2 : ℝ) ^ idx.1)).prod
        ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n))),
        ω.1 = (2 : ℝ) ^ idx.1 := Measure.quasiMeasurePreserving_fst.ae hae_dir
    have h2 : ∀ᵐ ω ∂((Measure.dirac ((2 : ℝ) ^ idx.1)).prod
        ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n))),
        ω.2.1 ∈ r15OffsetDepthSlice idx n :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hae_off)
    have h3 : ∀ᵐ ω ∂((Measure.dirac ((2 : ℝ) ^ idx.1)).prod
        ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n))),
        (∀ i j j' : Fin m, (L_fam idx).R_of (ω.2.2 i j) = (L_fam idx).R_of (ω.2.2 i j')) ∧
        (∀ i i' j : Fin m, (L_fam idx).C_of (ω.2.2 i j) = (L_fam idx).C_of (ω.2.2 i' j)) ∧
        (∀ i j : Fin m, ω.2.2 i j ∈ (L_fam idx).Sfull) ∧
        (∀ i j i' j' : Fin m, (L_fam idx).sqMap n (ω.2.2 i j) = (L_fam idx).sqMap n (ω.2.2 i' j')) ∧
        (∀ i j : Fin m,
          |dyadicRescale n ((L_fam idx).u (ω.2.2 i j)) -
            arrayCoordAvg (L_fam idx).u (L_fam idx).v n m ω.2.2 ⟨j.val, by omega⟩| ≤ 2 * (L_fam idx).ζ ∧
          |dyadicRescale n ((L_fam idx).v (ω.2.2 i j)) -
            arrayCoordAvg (L_fam idx).u (L_fam idx).v n m ω.2.2 ⟨m + i.val, by omega⟩| ≤ 2 * (L_fam idx).ζ) ∧
        (∀ k : Fin (2 * m), arrayCoordAvg (L_fam idx).u (L_fam idx).v n m ω.2.2 k ∈ Icc (0 : ℝ) 1) :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hae_arr)
    filter_upwards [h1, h2, h3] with ω hd ht hM
    have hS_eq := (hI_spec idx hi).2.2.2.2.2.2.2.2.2
    have hmem_all : ∀ i j : Fin m, ω.2.2 i j ∈ r15BandTileSlice SL β Sel J idx := fun i j =>
      hS_eq ▸ hM.2.2.1 i j
    have hθ0 : r15TagOf SL β (ω.2.2 ⟨0, hm⟩ ⟨0, hm⟩) = idx.2.1 := (hmem_all ⟨0, hm⟩ ⟨0, hm⟩).1.2
    have hn_eq : r15OffsetDepth ω.1 ω.2.1 = n := by rw [hd]; exact ht.2
    have hZ_eq : r15MainArrayZ SL β hm ω = arrayCoordAvg (L_fam idx).u (L_fam idx).v n m ω.2.2 := by
      unfold r15MainArrayZ; dsimp only
      rw [hd, hθ0, show r15OffsetDepth ((2 : ℝ) ^ idx.1) ω.2.1 = n from ht.2,
        (hI_spec idx hi).2.2.2.2.2.2.2.1, (hI_spec idx hi).2.2.2.2.2.2.2.2.1]
    refine ⟨idx, hi, hd, ht.1, hmem_all, hM.1, hM.2.1, ?_, ?_⟩
    · intro i j; rw [hn_eq, hZ_eq]; exact hM.2.2.2.2.1 i j
    · intro k; rw [hZ_eq]; exact hM.2.2.2.2.2 k
  · -- 5. `c_x`-parametrized bounded-Lipschitz uniformity bound
    intro Φ hΦ_m hΦ_bl
    let μ_term (idx : R15BandTileIdx) (n : ℕ) : Measure (ℝ × ℝ × (Fin m → Fin m → LiftState Torus)) :=
      (Measure.dirac ((2 : ℝ) ^ idx.1)).prod
        ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n))
    let fL (ω : ℝ × ℝ × (Fin m → Fin m → LiftState Torus)) : ℝ :=
      Φ (r15OffsetC ω.1 ω.2.1) (r15MainArrayZ SL β hm ω)
    let fR (ω : ℝ × ℝ × (Fin m → Fin m → LiftState Torus)) : ℝ :=
      ∫ z, Φ (r15OffsetC ω.1 ω.2.1) z ∂(unifCube (2 * m))
    have hZ_m_on : ∀ idx ∈ I_act, ∀ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
        fL =ᵐ[μ_term idx n] fun ω =>
          Φ (r15OffsetC ((2 : ℝ) ^ idx.1) ω.2.1) (arrayCoordAvg (L_fam idx).u (L_fam idx).v n m ω.2.2) := fun idx hi n hn => by
      have _ := hdepth_prob idx hi n hn; have _ := hslice_fin idx hi n hn
      have hae_dir : ∀ᵐ d ∂(Measure.dirac ((2 : ℝ) ^ idx.1)), d = (2 : ℝ) ^ idx.1 :=
        ae_iff.mpr (by
        rw [show { d : ℝ | ¬ d = (2 : ℝ) ^ idx.1 } = {(2 : ℝ) ^ idx.1}ᶜ from rfl,
          Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp)
      have h1 : ∀ᵐ ω ∂(μ_term idx n), ω.1 = (2 : ℝ) ^ idx.1 := Measure.quasiMeasurePreserving_fst.ae hae_dir
      have h2 : ∀ᵐ ω ∂(μ_term idx n), ω.2.1 ∈ r15OffsetDepthSlice idx n :=
        Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem (measurableSet_r15OffsetDepthSlice idx n)))
      have h3 : ∀ᵐ ω ∂(μ_term idx n), ω.2.2 ⟨0, hm⟩ ⟨0, hm⟩ ∈ (L_fam idx).Sfull :=
        Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
          (((L_fam idx).depthArrayLaw_props hm (by rw [(hI_spec idx hi).2.2.2.2.1]; exact (Finset.mem_range.mp hn).le)).2.2.2.1.mono
            fun M hM => hM.2.2.1 ⟨0, hm⟩ ⟨0, hm⟩))
      filter_upwards [h1, h2, h3] with ω hd ht hS0
      have hθ0 : r15TagOf SL β (ω.2.2 ⟨0, hm⟩ ⟨0, hm⟩) = idx.2.1 :=
        (((hI_spec idx hi).2.2.2.2.2.2.2.2.2 ▸ hS0) : ω.2.2 ⟨0, hm⟩ ⟨0, hm⟩ ∈ r15BandTileSlice SL β Sel J idx).1.2
      dsimp only [fL, r15MainArrayZ]
      rw [hd, hθ0, show r15OffsetDepth ((2 : ℝ) ^ idx.1) ω.2.1 = n from ht.2,
        (hI_spec idx hi).2.2.2.2.2.2.2.1, (hI_spec idx hi).2.2.2.2.2.2.2.2.1]
    have hR_m_on : ∀ idx ∈ I_act, ∀ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
        fR =ᵐ[μ_term idx n] fun ω =>
          ∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) ω.2.1) z ∂(unifCube (2 * m)) := fun idx hi n hn => by
      have _ := hdepth_prob idx hi n hn; have _ := hslice_fin idx hi n hn
      have hae_dir : ∀ᵐ d ∂(Measure.dirac ((2 : ℝ) ^ idx.1)), d = (2 : ℝ) ^ idx.1 :=
        ae_iff.mpr (by
        rw [show { d : ℝ | ¬ d = (2 : ℝ) ^ idx.1 } = {(2 : ℝ) ^ idx.1}ᶜ from rfl,
          Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_dir] with ω hd
      dsimp only [fR]; rw [hd]
    have hdiff_term : ∀ idx ∈ I_act, ∀ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
        Integrable fL (μ_term idx n) ∧ Integrable fR (μ_term idx n) ∧
        |∫ ω, fL ω ∂(μ_term idx n) - ∫ ω, fR ω ∂(μ_term idx n)| ≤
          Real.log 2 * ∑ a : Fin (2 ^ n) × Fin (2 ^ n),
            ((L_fam idx).cellProb n a).toReal * (L_fam idx).cellBLDist m n a := fun idx hi n hn => by
      have _ := hdepth_prob idx hi n hn; have _ := hslice_fin idx hi n hn
      have hm_avg : Measurable (arrayCoordAvg (L_fam idx).u (L_fam idx).v n m) :=
        measurable_arrayCoordAvg (L_fam idx).hu (L_fam idx).hv n m
      have hm_c : Measurable (r15OffsetC ((2 : ℝ) ^ idx.1)) := measurable_r15OffsetC _
      have hm_gL : Measurable fun ω : ℝ × ℝ × (Fin m → Fin m → LiftState Torus) =>
          Φ (r15OffsetC ((2 : ℝ) ^ idx.1) ω.2.1) (arrayCoordAvg (L_fam idx).u (L_fam idx).v n m ω.2.2) :=
        hΦ_m.comp ((hm_c.comp (measurable_fst.comp measurable_snd)).prodMk
          (hm_avg.comp (measurable_snd.comp measurable_snd)))
      have hm_gR_t : Measurable fun t : ℝ => ∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) t) z ∂(unifCube (2 * m)) :=
        (show StronglyMeasurable (Function.uncurry fun t z => Φ (r15OffsetC ((2 : ℝ) ^ idx.1) t) z) from
          (hΦ_m.comp ((hm_c.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable).integral_prod_right.measurable
      have hm_gR : Measurable fun ω : ℝ × ℝ × (Fin m → Fin m → LiftState Torus) =>
          ∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) ω.2.1) z ∂(unifCube (2 * m)) :=
        hm_gR_t.comp (measurable_fst.comp measurable_snd)
      have _ : IsFiniteMeasure (μ_term idx n) := by dsimp only [μ_term]; infer_instance
      have hint_gL : Integrable (fun ω => Φ (r15OffsetC ((2 : ℝ) ^ idx.1) ω.2.1)
          (arrayCoordAvg (L_fam idx).u (L_fam idx).v n m ω.2.2)) (μ_term idx n) :=
        Integrable.of_bound hm_gL.aestronglyMeasurable 1 (ae_of_all _ fun ω => (hΦ_bl _).2.1 _)
      have hint_gR : Integrable (fun ω => ∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) ω.2.1) z ∂(unifCube (2 * m)))
          (μ_term idx n) :=
        Integrable.of_bound hm_gR.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
          calc |∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) ω.2.1) z ∂(unifCube (2 * m))|
              ≤ ∫ z, |Φ (r15OffsetC ((2 : ℝ) ^ idx.1) ω.2.1) z| ∂(unifCube (2 * m)) := abs_integral_le_integral_abs
            _ ≤ ∫ _z, (1 : ℝ) ∂(unifCube (2 * m)) := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (integrable_const 1) (ae_of_all _ fun z => (hΦ_bl _).2.1 z)
            _ = 1 := by simp)
      refine ⟨hint_gL.congr (hZ_m_on idx hi n hn).symm, hint_gR.congr (hR_m_on idx hi n hn).symm, ?_⟩
      rw [integral_congr_ae (hZ_m_on idx hi n hn), integral_congr_ae (hR_m_on idx hi n hn)]
      have hL_fub : ∫ ω, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) ω.2.1)
          (arrayCoordAvg (L_fam idx).u (L_fam idx).v n m ω.2.2) ∂(μ_term idx n) =
          ∫ t, (∫ M, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) t)
            (arrayCoordAvg (L_fam idx).u (L_fam idx).v n m M) ∂((L_fam idx).depthArrayLaw m n))
            ∂(volume.restrict (r15OffsetDepthSlice idx n)) := by
        dsimp only [μ_term]
        rw [integral_prod _ hint_gL, integral_dirac]
        have hint_in : Integrable (fun p : ℝ × (Fin m → Fin m → LiftState Torus) =>
            Φ (r15OffsetC ((2 : ℝ) ^ idx.1) p.1) (arrayCoordAvg (L_fam idx).u (L_fam idx).v n m p.2))
            ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n)) :=
          Integrable.of_bound (hΦ_m.comp ((hm_c.comp measurable_fst).prodMk (hm_avg.comp measurable_snd))).aestronglyMeasurable
            1 (ae_of_all _ fun p => (hΦ_bl _).2.1 _)
        exact integral_prod _ hint_in
      have hR_fub : ∫ ω, (∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) ω.2.1) z ∂(unifCube (2 * m))) ∂(μ_term idx n) =
          ∫ t, (∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) t) z ∂(unifCube (2 * m)))
            ∂(volume.restrict (r15OffsetDepthSlice idx n)) := by
        dsimp only [μ_term]
        rw [integral_prod _ hint_gR, integral_dirac]
        have hint_in : Integrable (fun p : ℝ × (Fin m → Fin m → LiftState Torus) =>
            ∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) p.1) z ∂(unifCube (2 * m)))
            ((volume.restrict (r15OffsetDepthSlice idx n)).prod ((L_fam idx).depthArrayLaw m n)) :=
          Integrable.of_bound (hm_gR_t.comp measurable_fst).aestronglyMeasurable 1 (ae_of_all _ fun p => by
            calc |∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) p.1) z ∂(unifCube (2 * m))|
                ≤ ∫ z, |Φ (r15OffsetC ((2 : ℝ) ^ idx.1) p.1) z| ∂(unifCube (2 * m)) := abs_integral_le_integral_abs
              _ ≤ ∫ _z, (1 : ℝ) ∂(unifCube (2 * m)) := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                  (integrable_const 1) (ae_of_all _ fun z => (hΦ_bl _).2.1 z)
              _ = 1 := by simp)
        rw [integral_prod _ hint_in]
        simp
      rw [hL_fub, hR_fub]
      have hint_tL : Integrable (fun t => ∫ M, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) t)
          (arrayCoordAvg (L_fam idx).u (L_fam idx).v n m M) ∂((L_fam idx).depthArrayLaw m n))
          (volume.restrict (r15OffsetDepthSlice idx n)) :=
        (Integrable.of_bound (hΦ_m.comp ((hm_c.comp measurable_fst).prodMk (hm_avg.comp measurable_snd))).aestronglyMeasurable
          1 (ae_of_all _ fun p => (hΦ_bl _).2.1 _)).integral_prod_left
      have hint_tR : Integrable (fun t => ∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) t) z ∂(unifCube (2 * m)))
          (volume.restrict (r15OffsetDepthSlice idx n)) :=
        Integrable.of_bound hm_gR_t.aestronglyMeasurable 1 (ae_of_all _ fun t => by
          calc |∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) t) z ∂(unifCube (2 * m))|
              ≤ ∫ z, |Φ (r15OffsetC ((2 : ℝ) ^ idx.1) t) z| ∂(unifCube (2 * m)) := abs_integral_le_integral_abs
            _ ≤ ∫ _z, (1 : ℝ) ∂(unifCube (2 * m)) := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (integrable_const 1) (ae_of_all _ fun z => (hΦ_bl _).2.1 z)
            _ = 1 := by simp)
      rw [← integral_sub hint_tL hint_tR]
      set B_n : ℝ := ∑ a : Fin (2 ^ n) × Fin (2 ^ n), ((L_fam idx).cellProb n a).toReal * (L_fam idx).cellBLDist m n a
      have hB_nn : 0 ≤ B_n := Finset.sum_nonneg fun a _ => by
        by_cases ha : (L_fam idx).cellProb n a = 0
        · simp [ha]
        · exact mul_nonneg ENNReal.toReal_nonneg
            (((L_fam idx).cellBLDist_bounds hm (by rw [(hI_spec idx hi).2.2.2.2.1]; exact (Finset.mem_range.mp hn).le) a ha 1).1)
      have hvol_le : (volume (r15OffsetDepthSlice idx n)).toReal ≤ Real.log 2 := by
        have hsub : r15OffsetDepthSlice idx n ⊆
            { x_off : ℝ | (1 / 32 : ℝ) * (2 : ℝ) ^ idx.1 < x_off ∧ x_off < 2 * (2 : ℝ) ^ idx.1 ∧
              r15OffsetDepth ((2 : ℝ) ^ idx.1) x_off = n } := fun t ht => by
          have h1 := (hI_spec idx hi).2.2.1 ht.1
          exact ⟨h1.1, h1.2, ht.2⟩
        have hle := (measure_mono hsub).trans (volume_r15OffsetDepth_fiber_le (hI_spec idx hi).1 n)
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rwa [ENNReal.toReal_ofReal (Real.log_pos (by norm_num)).le] at htr
      calc |∫ t, ((∫ M, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) t)
              (arrayCoordAvg (L_fam idx).u (L_fam idx).v n m M) ∂((L_fam idx).depthArrayLaw m n)) -
              ∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) t) z ∂(unifCube (2 * m)))
              ∂(volume.restrict (r15OffsetDepthSlice idx n))|
          ≤ ∫ t, |(∫ M, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) t)
              (arrayCoordAvg (L_fam idx).u (L_fam idx).v n m M) ∂((L_fam idx).depthArrayLaw m n)) -
              ∫ z, Φ (r15OffsetC ((2 : ℝ) ^ idx.1) t) z ∂(unifCube (2 * m))|
              ∂(volume.restrict (r15OffsetDepthSlice idx n)) := abs_integral_le_integral_abs
        _ ≤ ∫ _t, B_n ∂(volume.restrict (r15OffsetDepthSlice idx n)) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const B_n)
              (ae_of_all _ fun t => ((L_fam idx).depthArrayLaw_props hm
                (by rw [(hI_spec idx hi).2.2.2.2.1]; exact (Finset.mem_range.mp hn).le)).2.2.2.2 _ (hΦ_bl _))
        _ = (volume (r15OffsetDepthSlice idx n)).toReal * B_n := by
            rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
        _ ≤ Real.log 2 * B_n := mul_le_mul_of_nonneg_right hvol_le hB_nn
    -- Combine over all `idx ∈ I_act` and `n < K`
    have hint_idx : ∀ idx ∈ I_act,
        Integrable fL (SL.ν (r15BandTileSlice SL β Sel J idx) •
          ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)), μ_term idx n) ∧
        Integrable fR (SL.ν (r15BandTileSlice SL β Sel J idx) •
          ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)), μ_term idx n) := fun idx hi => by
      refine ⟨(integrable_finsetSum_measure.mpr fun n hn => (hdiff_term idx hi n hn).1).smul_measure (measure_ne_top _ _),
        (integrable_finsetSum_measure.mpr fun n hn => (hdiff_term idx hi n hn).2.1).smul_measure (measure_ne_top _ _)⟩
    have hL_tot : ∫ ω, fL ω ∂Λ = Z_act.toReal⁻¹ * ∑ idx ∈ I_act,
        (SL.ν (r15BandTileSlice SL β Sel J idx)).toReal *
          ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)), ∫ ω, fL ω ∂(μ_term idx n) := by
      dsimp only [Λ, r15StageMainArrayLaw]
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        integral_finsetSum_measure fun idx hi => (hint_idx idx hi).1]
      congr 1; refine Finset.sum_congr rfl fun idx hi => ?_
      rw [integral_smul_measure, smul_eq_mul,
        integral_finsetSum_measure fun n hn => (hdiff_term idx hi n hn).1]
    have hR_tot : ∫ ω, fR ω ∂Λ = Z_act.toReal⁻¹ * ∑ idx ∈ I_act,
        (SL.ν (r15BandTileSlice SL β Sel J idx)).toReal *
          ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)), ∫ ω, fR ω ∂(μ_term idx n) := by
      dsimp only [Λ, r15StageMainArrayLaw]
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        integral_finsetSum_measure fun idx hi => (hint_idx idx hi).2]
      congr 1; refine Finset.sum_congr rfl fun idx hi => ?_
      rw [integral_smul_measure, smul_eq_mul,
        integral_finsetSum_measure fun n hn => (hdiff_term idx hi n hn).2.1]
    rw [hL_tot, hR_tot, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hZ_real_pos.le),
      div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZ_real_pos.le)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx hi => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← Finset.sum_sub_distrib]
    calc (SL.ν (r15BandTileSlice SL β Sel J idx)).toReal *
          |∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)), (∫ ω, fL ω ∂(μ_term idx n) - ∫ ω, fR ω ∂(μ_term idx n))|
        ≤ (SL.ν (r15BandTileSlice SL β Sel J idx)).toReal *
          ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)), |∫ ω, fL ω ∂(μ_term idx n) - ∫ ω, fR ω ∂(μ_term idx n)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ENNReal.toReal_nonneg
      _ ≤ (SL.ν (r15BandTileSlice SL β Sel J idx)).toReal *
          ∑ n ∈ Finset.range (r15TileDepth ((2 : ℝ) ^ idx.1)),
            (Real.log 2 * ∑ a : Fin (2 ^ n) × Fin (2 ^ n), ((L_fam idx).cellProb n a).toReal * (L_fam idx).cellBLDist m n a) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => (hdiff_term idx hi n hn).2.2) ENNReal.toReal_nonneg
      _ = Real.log 2 * ((SL.ν (r15BandTileSlice SL β Sel J idx)).toReal * (L_fam idx).totalBLSum m) := by
          rw [← Finset.mul_sum]; unfold DyadicLawData.totalBLSum; rw [(hI_spec idx hi).2.2.2.2.1]; ring

end

end SmallParameterStandardMap.TwoPeak.R18
