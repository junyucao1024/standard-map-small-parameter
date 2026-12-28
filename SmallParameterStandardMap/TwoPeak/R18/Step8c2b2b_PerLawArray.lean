module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c2b2a_CellFanoAndStep

@[expose] public section

/-!
# `R18` Step 8c2b2b: Per-Law Separately Exchangeable Cell Arrays & Depth-`n` Cost Bounds

Constructs the `r`-independent family of separately exchangeable `m × m` full-entry arrays inside
every depth-`n` dyadic square (`R13` L35–36, L57–65):
1. `DyadicLawData E R C`: packages a law `μE` with labels `(R_of, C_of)`, coordinates `(u, v)`,
   depth `K > 0`, slope `ζ ≥ 0`, and full-measure fiber-Lipschitz set `Sfull`.
2. `cellLaw`, `cellPairLaw`, `cellLabelCoupling`, and `cellFullArray` (`r`-independent!).
3. `cellFullArray_props`: probability measure, separate exchangeability, exact conditional entry
   marginals, a.e. constant `R` on rows & `C` on columns, a.e. `≤ 2 ζ` rescaled coordinate spread,
   and a.e. `Z ∈ [0, 1]^{2m}`.
4. `cellDepthCost` (`J_n`), `cellDepthCost_le_sq_mutInfo` (`J_n ≤ m² (I(R; C) + 2 n log 2)`),
   and `cellDepthCost_refine_eq` (`∑_a P(A_n=a) ∑_t P(T=t | A_n=a) J_m(L(R,C | A_n=a, T=t)) = J_{n+r}`).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- Data of a single probability law of full entries `E` in `R13` (`e15894a278915635`, L25–29). -/
structure DyadicLawData (E R C : Type*) [MeasurableSpace E] [MeasurableSpace R] [MeasurableSpace C] where
  μE : Measure E
  hProb : IsProbabilityMeasure μE
  R_of : E → R
  C_of : E → C
  u : E → ℝ
  v : E → ℝ
  hR : Measurable R_of
  hC : Measurable C_of
  hu : Measurable u
  hv : Measurable v
  K : ℕ
  hK : 0 < K
  ζ : ℝ
  hζ : 0 ≤ ζ
  Sfull : Set E
  hSfull_meas : MeasurableSet Sfull
  hSfull_ae : ∀ᵐ e ∂μE, e ∈ Sfull
  huv_mem : ∀ e ∈ Sfull, u e ∈ Icc (0 : ℝ) 1 ∧ v e ∈ Icc (0 : ℝ) 1
  hrow_lip : ∀ e ∈ Sfull, ∀ e' ∈ Sfull,
    R_of e = R_of e' → |v e - v e'| ≤ ζ * (|u e - u e'| + (2 : ℝ) ^ (-(K : ℤ)))
  hcol_lip : ∀ e ∈ Sfull, ∀ e' ∈ Sfull,
    C_of e = C_of e' → |u e - u e'| ≤ ζ * (|v e - v e'| + (2 : ℝ) ^ (-(K : ℤ)))

attribute [instance] DyadicLawData.hProb

variable {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R] [MeasurableSpace C]

/-- Depth-`n` dyadic square map `A_n(e) = dyadicSq n (u e, v e)`. -/
def DyadicLawData.sqMap (L : DyadicLawData E R C) (n : ℕ) (e : E) : Fin (2 ^ n) × Fin (2 ^ n) :=
  dyadicSq n (L.u e, L.v e)

lemma DyadicLawData.measurable_sqMap (L : DyadicLawData E R C) (n : ℕ) :
    Measurable (L.sqMap n) :=
  ((measurable_dyadicCell n).comp L.hu).prodMk ((measurable_dyadicCell n).comp L.hv)

/-- Joint law of `(E, A_n)`. -/
def DyadicLawData.jointCellLaw (L : DyadicLawData E R C) (n : ℕ) :
    Measure (E × (Fin (2 ^ n) × Fin (2 ^ n))) :=
  L.μE.map (fun e => (e, L.sqMap n e))

instance DyadicLawData.isProbabilityMeasure_jointCellLaw (L : DyadicLawData E R C) (n : ℕ) :
    IsProbabilityMeasure (L.jointCellLaw n) :=
  ⟨by
    have hm : Measurable fun e : E => (e, L.sqMap n e) := measurable_id.prodMk (L.measurable_sqMap n)
    rw [DyadicLawData.jointCellLaw, Measure.map_apply hm MeasurableSet.univ]; exact measure_univ⟩

/-- Cell probability `P(A_n = a)`. -/
def DyadicLawData.cellProb (L : DyadicLawData E R C) (n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) : ℝ≥0∞ :=
  (L.jointCellLaw n).snd {a}

lemma DyadicLawData.cellProb_eq (L : DyadicLawData E R C) (n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) :
    L.cellProb n a = L.μE (L.sqMap n ⁻¹' {a}) := by
  have hm : Measurable fun e : E => (e, L.sqMap n e) := measurable_id.prodMk (L.measurable_sqMap n)
  rw [DyadicLawData.cellProb, DyadicLawData.jointCellLaw, Measure.snd, Measure.map_map measurable_snd hm]
  change (L.μE.map (L.sqMap n)) {a} = L.μE (L.sqMap n ⁻¹' {a})
  exact Measure.map_apply (L.measurable_sqMap n) (measurableSet_singleton a)

lemma DyadicLawData.sum_cellProb_toReal (L : DyadicLawData E R C) (n : ℕ) :
    ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (L.cellProb n a).toReal = 1 := by
  have h1 : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), L.cellProb n a = 1 := by
    unfold DyadicLawData.cellProb
    rw [← measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
      (fun x _ => measurableSet_singleton x)]
    have hu : (⋃ a ∈ (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n))), ({a} : Set _)) = univ := by ext y; simp
    rw [hu, measure_univ]
  have hne : ∀ a : Fin (2 ^ n) × Fin (2 ^ n), L.cellProb n a ≠ ⊤ := fun a => measure_ne_top _ _
  rw [← ENNReal.toReal_sum (fun a _ => hne a), h1, ENNReal.toReal_one]

/-- Conditional law of the full entry `E` given `A_n = a`. -/
def DyadicLawData.cellLaw (L : DyadicLawData E R C) (n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) : Measure E :=
  condAtom (L.jointCellLaw n) a

instance DyadicLawData.isProbabilityMeasure_cellLaw (L : DyadicLawData E R C) (n : ℕ)
    (a : Fin (2 ^ n) × Fin (2 ^ n)) : IsProbabilityMeasure (L.cellLaw n a) :=
  isProbabilityMeasure_condAtom (L.jointCellLaw n) a

/-- Conditional law of the label pair `(R, C)` given `A_n = a`. -/
def DyadicLawData.cellPairLaw (L : DyadicLawData E R C) (n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) : Measure (R × C) :=
  (L.cellLaw n a).map (fun e => (L.R_of e, L.C_of e))

instance DyadicLawData.isProbabilityMeasure_cellPairLaw (L : DyadicLawData E R C) (n : ℕ)
    (a : Fin (2 ^ n) × Fin (2 ^ n)) : IsProbabilityMeasure (L.cellPairLaw n a) :=
  ⟨by rw [DyadicLawData.cellPairLaw, Measure.map_apply (L.hR.prodMk L.hC) MeasurableSet.univ]; exact measure_univ⟩

lemma DyadicLawData.cellLaw_apply (L : DyadicLawData E R C) (n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n))
    (ha : L.cellProb n a ≠ 0) {s : Set E} (hs : MeasurableSet s) :
    L.cellLaw n a s = (L.cellProb n a)⁻¹ * L.μE (s ∩ L.sqMap n ⁻¹' {a}) := by
  have hm : Measurable fun e : E => (e, L.sqMap n e) := measurable_id.prodMk (L.measurable_sqMap n)
  unfold DyadicLawData.cellLaw condAtom
  change (if L.cellProb n a = 0 then (L.jointCellLaw n).fst
    else (L.cellProb n a)⁻¹ • ((L.jointCellLaw n).restrict (univ ×ˢ {a})).fst) s = _
  rw [ite_eq_right_iff.mpr (fun h => (ha h).elim), Measure.smul_apply, smul_eq_mul,
    Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
    DyadicLawData.jointCellLaw, Measure.map_apply hm ((measurable_fst hs).inter
      (MeasurableSet.univ.prod (measurableSet_singleton a)))]
  congr 2; ext e; simp

lemma DyadicLawData.cellLaw_ae_mem_cell (L : DyadicLawData E R C) (n : ℕ)
    (a : Fin (2 ^ n) × Fin (2 ^ n)) (ha : L.cellProb n a ≠ 0) :
    ∀ᵐ e ∂(L.cellLaw n a), e ∈ L.Sfull ∧ L.sqMap n e = a := by
  have hS : MeasurableSet { e : E | e ∈ L.Sfull ∧ L.sqMap n e = a } :=
    L.hSfull_meas.inter ((L.measurable_sqMap n) (measurableSet_singleton a))
  rw [ae_iff]
  have hcompl : { e : E | ¬ (e ∈ L.Sfull ∧ L.sqMap n e = a) } = { e : E | e ∈ L.Sfull ∧ L.sqMap n e = a }ᶜ := rfl
  rw [hcompl, L.cellLaw_apply n a ha hS.compl]
  have hsub : { e : E | e ∈ L.Sfull ∧ L.sqMap n e = a }ᶜ ∩ L.sqMap n ⁻¹' {a} ⊆ L.Sfullᶜ := by
    intro e ⟨h1, h2⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_and] at h1
    simp only [mem_preimage, mem_singleton_iff] at h2
    exact fun hmem => h1 hmem h2
  have h0 : L.μE ({ e : E | e ∈ L.Sfull ∧ L.sqMap n e = a }ᶜ ∩ L.sqMap n ⁻¹' {a}) = 0 :=
    measure_mono_null hsub (mem_ae_iff.mp L.hSfull_ae)
  rw [h0, mul_zero]

lemma DyadicLawData.law_of_total_prob (L : DyadicLawData E R C) (n : ℕ) {s : Set E} (hs : MeasurableSet s) :
    L.μE s = ∑ a : Fin (2 ^ n) × Fin (2 ^ n), L.cellProb n a * L.cellLaw n a s := by
  have hterm : ∀ a : Fin (2 ^ n) × Fin (2 ^ n),
      L.cellProb n a * L.cellLaw n a s = L.μE (s ∩ L.sqMap n ⁻¹' {a}) := fun a => by
    by_cases ha : L.cellProb n a = 0
    · rw [ha, zero_mul]
      refine (le_antisymm ?_ zero_le).symm
      calc L.μE (s ∩ L.sqMap n ⁻¹' {a}) ≤ L.μE (L.sqMap n ⁻¹' {a}) := measure_mono inter_subset_right
        _ = L.cellProb n a := (L.cellProb_eq n a).symm
        _ = 0 := ha
    · rw [L.cellLaw_apply n a ha hs, ← mul_assoc,
        ENNReal.mul_inv_cancel ha (measure_ne_top _ _), one_mul]
  simp_rw [hterm]
  rw [← measure_biUnion_finset (f := fun a => s ∩ L.sqMap n ⁻¹' {a})
    (fun a _ b _ hab => Set.disjoint_left.mpr fun e he1 he2 => hab (he1.2.symm.trans he2.2))
    (fun a _ => hs.inter ((L.measurable_sqMap n) (measurableSet_singleton a)))]
  congr 1; ext e; simp

/-! ### 1. Near-optimal symmetrized label coupling and completed full-entry array (`R13` L65) -/

/-- Existence of a symmetrized `m × m` label coupling of `L.cellPairLaw n a` whose KL cost is
within `1 / L.K` of `pairCouplingCost m (L.cellPairLaw n a)` whenever the infimum is finite. -/
lemma exists_symm_cellLabelCoupling [StandardBorelSpace R] [Nonempty R]
    [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) :
    ∃ μ_arr : Measure ((Fin m → R) × (Fin m → C)),
      IsProbabilityMeasure μ_arr ∧
      (∀ στ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), μ_arr.map (permPair στ) = μ_arr) ∧
      (∀ i j : Fin m, μ_arr.map (fun rc => (rc.1 i, rc.2 j)) = L.cellPairLaw n a) ∧
      (pairCouplingCost m (L.cellPairLaw n a) ≠ ⊤ →
        InformationTheory.klDiv μ_arr
          ((measPow (L.cellPairLaw n a).fst m).prod (measPow (L.cellPairLaw n a).snd m)) ≤
          pairCouplingCost m (L.cellPairLaw n a) + ENNReal.ofReal ((L.K : ℝ)⁻¹)) := by
  by_cases hfin : pairCouplingCost m (L.cellPairLaw n a) = ⊤
  · obtain ⟨μ0, hP0, hmarg0, _⟩ := exists_pairCoupling_le_sq_mutInfo m (L.cellPairLaw n a)
    have hprops := symmArrayCoupling_props μ0 (L.cellPairLaw n a) hmarg0
    exact ⟨symmArrayCoupling μ0, hprops.1, hprops.2.1, hprops.2.2.1, fun hne => (hne hfin).elim⟩
  · have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((L.K : ℝ)⁻¹) :=
      ENNReal.ofReal_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr L.hK))
    have hlt : pairCouplingCost m (L.cellPairLaw n a) <
        pairCouplingCost m (L.cellPairLaw n a) + ENNReal.ofReal ((L.K : ℝ)⁻¹) :=
      ENNReal.lt_add_right hfin hpos.ne'
    unfold pairCouplingCost at hlt
    rw [iInf_lt_iff] at hlt; rcases hlt with ⟨μ0, hlt⟩
    rw [iInf_lt_iff] at hlt; rcases hlt with ⟨hP0, hlt⟩
    rw [iInf_lt_iff] at hlt; rcases hlt with ⟨hmarg0, hkl0⟩
    have hprops := symmArrayCoupling_props μ0 (L.cellPairLaw n a) hmarg0
    exact ⟨symmArrayCoupling μ0, hprops.1, hprops.2.1, hprops.2.2.1,
      fun _ => hprops.2.2.2.trans hkl0.le⟩

/-- Chosen `r`-independent symmetrized `m × m` label coupling inside cell `(n, a)`. -/
def DyadicLawData.cellLabelCoupling [StandardBorelSpace R] [Nonempty R]
    [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) :
    Measure ((Fin m → R) × (Fin m → C)) :=
  (exists_symm_cellLabelCoupling L m n a).choose

lemma DyadicLawData.cellLabelCoupling_spec [StandardBorelSpace R] [Nonempty R]
    [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) :
    IsProbabilityMeasure (L.cellLabelCoupling m n a) ∧
    (∀ στ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
      (L.cellLabelCoupling m n a).map (permPair στ) = L.cellLabelCoupling m n a) ∧
    (∀ i j : Fin m, (L.cellLabelCoupling m n a).map (fun rc => (rc.1 i, rc.2 j)) = L.cellPairLaw n a) ∧
    (pairCouplingCost m (L.cellPairLaw n a) ≠ ⊤ →
      InformationTheory.klDiv (L.cellLabelCoupling m n a)
        ((measPow (L.cellPairLaw n a).fst m).prod (measPow (L.cellPairLaw n a).snd m)) ≤
        pairCouplingCost m (L.cellPairLaw n a) + ENNReal.ofReal ((L.K : ℝ)⁻¹)) :=
  (exists_symm_cellLabelCoupling L m n a).choose_spec

instance DyadicLawData.isProbabilityMeasure_cellLabelCoupling [StandardBorelSpace R] [Nonempty R]
    [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) :
    IsProbabilityMeasure (L.cellLabelCoupling m n a) :=
  (L.cellLabelCoupling_spec m n a).1

/-- Chosen `r`-independent separately exchangeable `m × m` array of full entries inside cell `(n, a)`. -/
def DyadicLawData.cellFullArray [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) :
    Measure (Fin m → Fin m → E) :=
  (fullEntryArray (L.cellLaw n a) L.hR L.hC (L.cellLabelCoupling m n a)).map Prod.snd

/-- **All structural properties of `L.cellFullArray m n a` (`R13` L35–36, L65)**:
probability measure, separate exchangeability, exact conditional entry marginal `L.cellLaw n a`,
a.e. constant `R` on rows & `C` on columns, a.e. `≤ 2 ζ` rescaled coordinate spread from
`Z = arrayCoordAvg`, and a.e. `Z ∈ [0, 1]^{2m}`. -/
theorem DyadicLawData.cellFullArray_props [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) {m n : ℕ} (hm : 0 < m) (hnK : n ≤ L.K)
    (a : Fin (2 ^ n) × Fin (2 ^ n)) (ha : L.cellProb n a ≠ 0) :
    IsProbabilityMeasure (L.cellFullArray m n a) ∧
    (∀ στ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
      (L.cellFullArray m n a).map (fun M i j => M (στ.1 i) (στ.2 j)) = L.cellFullArray m n a) ∧
    (∀ i j : Fin m, (L.cellFullArray m n a).map (fun M => M i j) = L.cellLaw n a) ∧
    (∀ᵐ M ∂(L.cellFullArray m n a),
      (∀ i j j' : Fin m, L.R_of (M i j) = L.R_of (M i j')) ∧
      (∀ i i' j : Fin m, L.C_of (M i j) = L.C_of (M i' j)) ∧
      (∀ i j : Fin m, M i j ∈ L.Sfull ∧ L.sqMap n (M i j) = a) ∧
      (∀ i j : Fin m,
        |dyadicRescale n (L.u (M i j)) - arrayCoordAvg L.u L.v n m M ⟨j.val, by omega⟩| ≤ 2 * L.ζ ∧
        |dyadicRescale n (L.v (M i j)) - arrayCoordAvg L.u L.v n m M ⟨m + i.val, by omega⟩| ≤ 2 * L.ζ) ∧
      (∀ k : Fin (2 * m), arrayCoordAvg L.u L.v n m M k ∈ Icc (0 : ℝ) 1)) := by
  have hspec := L.cellLabelCoupling_spec m n a
  set Λ := fullEntryArray (L.cellLaw n a) L.hR L.hC (L.cellLabelCoupling m n a)
  have hProb : IsProbabilityMeasure (L.cellFullArray m n a) :=
    ⟨by rw [DyadicLawData.cellFullArray, Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  refine ⟨hProb, fullEntryArray_sepExch (L.cellLaw n a) L.hR L.hC (L.cellLabelCoupling m n a) hspec.2.1, ?_, ?_⟩
  · intro i j
    rw [DyadicLawData.cellFullArray, Measure.map_map (by fun_prop) measurable_snd]
    exact fullEntryArray_entry_marginal (L.cellLaw n a) L.hR L.hC (L.cellLabelCoupling m n a) hspec.2.2.1 i j
  · have hlab := fullEntryArray_ae_labels (L.cellLaw n a) L.hR L.hC (L.cellLabelCoupling m n a) hspec.2.2.1
    have hmem := fullEntryArray_ae_mem (S := {e | e ∈ L.Sfull ∧ L.sqMap n e = a}) (L.cellLaw n a) L.hR L.hC (L.cellLabelCoupling m n a) hspec.2.2.1
      (L.cellLaw_ae_mem_cell n a ha)
    have hgood : ∀ᵐ x ∂Λ,
        (∀ i j j' : Fin m, L.R_of (x.2 i j) = L.R_of (x.2 i j')) ∧
        (∀ i i' j : Fin m, L.C_of (x.2 i j) = L.C_of (x.2 i' j)) ∧
        (∀ i j : Fin m, x.2 i j ∈ L.Sfull ∧ L.sqMap n (x.2 i j) = a) ∧
        (∀ i j : Fin m,
          |dyadicRescale n (L.u (x.2 i j)) - arrayCoordAvg L.u L.v n m x.2 ⟨j.val, by omega⟩| ≤ 2 * L.ζ ∧
          |dyadicRescale n (L.v (x.2 i j)) - arrayCoordAvg L.u L.v n m x.2 ⟨m + i.val, by omega⟩| ≤ 2 * L.ζ) ∧
        (∀ k : Fin (2 * m), arrayCoordAvg L.u L.v n m x.2 k ∈ Icc (0 : ℝ) 1) := by
      filter_upwards [hlab, hmem] with x h1 h2
      have hR_const : ∀ i j j', L.R_of (x.2 i j) = L.R_of (x.2 i j') := fun i j j' =>
        (h1 i j).1.trans (h1 i j').1.symm
      have hC_const : ∀ i i' j, L.C_of (x.2 i j) = L.C_of (x.2 i' j) := fun i i' j =>
        (h1 i j).2.trans (h1 i' j).2.symm
      have hspread := dyadic_cell_spread_bound hm
        (fun i j => dyadicRescale n (L.u (x.2 i j))) (fun i j => dyadicRescale n (L.v (x.2 i j)))
        L.hζ hnK
        (fun i j => dyadicRescale_mem_Icc (L.huv_mem _ (h2 i j).1).1)
        (fun i j => dyadicRescale_mem_Icc (L.huv_mem _ (h2 i j).1).2)
        (fun i j j' => (dyadicRescale_diff_le_of_fiber L.hζ hnK
          (L.huv_mem _ (h2 i j).1).1 (L.huv_mem _ (h2 i j').1).1
          (L.huv_mem _ (h2 i j).1).2 (L.huv_mem _ (h2 i j').1).2
          (Prod.mk.inj ((h2 i j).2.trans (h2 i j').2.symm)).1
          (Prod.mk.inj ((h2 i j).2.trans (h2 i j').2.symm)).2
          (L.hrow_lip _ (h2 i j).1 _ (h2 i j').1 (hR_const i j j'))).1)
        (fun i i' j => (dyadicRescale_diff_le_of_fiber L.hζ hnK
          (L.huv_mem _ (h2 i j).1).2 (L.huv_mem _ (h2 i' j).1).2
          (L.huv_mem _ (h2 i j).1).1 (L.huv_mem _ (h2 i' j).1).1
          (Prod.mk.inj ((h2 i j).2.trans (h2 i' j).2.symm)).2
          (Prod.mk.inj ((h2 i j).2.trans (h2 i' j).2.symm)).1
          (L.hcol_lip _ (h2 i j).1 _ (h2 i' j).1 (hC_const i i' j))).1)
      refine ⟨hR_const, hC_const, h2, fun i j => ?_,
        arrayCoordAvg_mem_Icc hm fun i j => L.huv_mem _ (h2 i j).1⟩
      have hU : arrayCoordAvg L.u L.v n m x.2 ⟨j.val, by omega⟩ =
          (∑ i' : Fin m, dyadicRescale n (L.u (x.2 i' j))) / (m : ℝ) := by
        unfold arrayCoordAvg; simp [j.isLt]
      have hnotlt : ¬ (m + i.val < m) := by omega
      have hV : arrayCoordAvg L.u L.v n m x.2 ⟨m + i.val, by omega⟩ =
          (∑ j' : Fin m, dyadicRescale n (L.v (x.2 i j'))) / (m : ℝ) := by
        unfold arrayCoordAvg; simp [hnotlt]
      rw [hU, hV]; exact hspread i j
    rw [DyadicLawData.cellFullArray, ae_map_iff measurable_snd.aemeasurable]
    · exact hgood
    · -- Measurability of the event `{M | ...}` via Standard Borel diagonal & finite intersections
      have hm_R : MeasurableSet { M : Fin m → Fin m → E | ∀ i j j' : Fin m, L.R_of (M i j) = L.R_of (M i j') } := by
        simp only [ofPred_forall]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun j' =>
          measurableSet_eq_standardBorel (L.hR.comp (by fun_prop)) (L.hR.comp (by fun_prop))
      have hm_C : MeasurableSet { M : Fin m → Fin m → E | ∀ i i' j : Fin m, L.C_of (M i j) = L.C_of (M i' j) } := by
        simp only [ofPred_forall]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun i' => MeasurableSet.iInter fun j =>
          measurableSet_eq_standardBorel (L.hC.comp (by fun_prop)) (L.hC.comp (by fun_prop))
      have hm_mem : MeasurableSet { M : Fin m → Fin m → E | ∀ i j : Fin m, M i j ∈ L.Sfull ∧ L.sqMap n (M i j) = a } := by
        simp only [ofPred_forall]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          ((by fun_prop : Measurable fun M : Fin m → Fin m → E => M i j) L.hSfull_meas).inter
            (((L.measurable_sqMap n).comp (by fun_prop)) (measurableSet_singleton a))
      have hm_sp : MeasurableSet { M : Fin m → Fin m → E | ∀ i j : Fin m,
          |dyadicRescale n (L.u (M i j)) - arrayCoordAvg L.u L.v n m M ⟨j.val, by omega⟩| ≤ 2 * L.ζ ∧
          |dyadicRescale n (L.v (M i j)) - arrayCoordAvg L.u L.v n m M ⟨m + i.val, by omega⟩| ≤ 2 * L.ζ } := by
        simp only [ofPred_forall, Set.ofPred_and]
        refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.inter ?_ ?_
        · exact measurableSet_le ((((measurable_dyadicRescale n).comp (L.hu.comp (by fun_prop))).sub
            ((measurable_pi_apply _).comp (measurable_arrayCoordAvg L.hu L.hv n m))).abs) measurable_const
        · exact measurableSet_le ((((measurable_dyadicRescale n).comp (L.hv.comp (by fun_prop))).sub
            ((measurable_pi_apply _).comp (measurable_arrayCoordAvg L.hu L.hv n m))).abs) measurable_const
      have hm_icc : MeasurableSet { M : Fin m → Fin m → E | ∀ k : Fin (2 * m),
          arrayCoordAvg L.u L.v n m M k ∈ Icc (0 : ℝ) 1 } := by
        simp only [ofPred_forall]
        exact MeasurableSet.iInter fun k =>
          ((measurable_pi_apply k).comp (measurable_arrayCoordAvg L.hu L.hv n m)) measurableSet_Icc
      exact hm_R.inter (hm_C.inter (hm_mem.inter (hm_sp.inter hm_icc)))

/-! ### 2. Depth-`n` average coupling cost `J_n`, upper bound, and refinement identity (`R13` L58–63, L90) -/

/-- Average infimal coupling cost at depth `n`: `J_n = ∑_a P(A_n = a) J_m(L(R, C | A_n = a))`. -/
def DyadicLawData.cellDepthCost (L : DyadicLawData E R C) (m n : ℕ) : ℝ≥0∞ :=
  ∑ a : Fin (2 ^ n) × Fin (2 ^ n), L.cellProb n a * pairCouplingCost m (L.cellPairLaw n a)

/-- **`R13` L61 upper bound**: `J_n ≤ m² (I(R; C) + 2 n log 2)` (in `ℝ≥0∞`, hence finite whenever
`I(R; C) < ∞`). -/
lemma DyadicLawData.cellDepthCost_le [StandardBorelSpace R] [Nonempty R]
    [StandardBorelSpace C] [Nonempty C] (L : DyadicLawData E R C) (m n : ℕ) :
    L.cellDepthCost m n ≤
      (m : ℝ≥0∞) ^ 2 * (mutInfo (L.μE.map (fun e => (L.R_of e, L.C_of e))) +
        ENNReal.ofReal (2 * (n : ℝ) * Real.log 2)) := by
  let ρRCA : Measure ((R × C) × (Fin (2 ^ n) × Fin (2 ^ n))) :=
    L.μE.map (fun e => ((L.R_of e, L.C_of e), L.sqMap n e))
  have hmRCA : Measurable fun e : E => ((L.R_of e, L.C_of e), L.sqMap n e) :=
    (L.hR.prodMk L.hC).prodMk (L.measurable_sqMap n)
  have _hρP : IsProbabilityMeasure ρRCA :=
    ⟨by rw [Measure.map_apply hmRCA MeasurableSet.univ]; exact measure_univ⟩
  have hρ_snd : ρRCA.snd = (L.jointCellLaw n).snd := by
    have hm1 : Measurable fun e : E => (e, L.sqMap n e) := measurable_id.prodMk (L.measurable_sqMap n)
    rw [Measure.snd, Measure.snd, DyadicLawData.jointCellLaw,
      Measure.map_map measurable_snd hmRCA, Measure.map_map measurable_snd hm1]; rfl
  have hρ_fst : ρRCA.fst = L.μE.map (fun e => (L.R_of e, L.C_of e)) := by
    rw [Measure.fst, Measure.map_map measurable_fst hmRCA]; rfl
  have hcond_eq : ∀ a : Fin (2 ^ n) × Fin (2 ^ n), condAtom ρRCA a = L.cellPairLaw n a := fun a => by
    unfold condAtom DyadicLawData.cellPairLaw DyadicLawData.cellLaw condAtom
    rw [hρ_snd]
    split_ifs with h0
    · rw [hρ_fst]
      have hm1 : Measurable fun e : E => (e, L.sqMap n e) := measurable_id.prodMk (L.measurable_sqMap n)
      have hfst : (L.jointCellLaw n).fst = L.μE := by
        rw [Measure.fst, DyadicLawData.jointCellLaw, Measure.map_map measurable_fst hm1]
        exact Measure.map_id
      rw [hfst]
    · ext s hs
      rw [Measure.map_apply (L.hR.prodMk L.hC) hs, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.fst_apply hs, Measure.fst_apply ((L.hR.prodMk L.hC) hs),
        Measure.restrict_apply (measurable_fst hs), Measure.restrict_apply (measurable_fst ((L.hR.prodMk L.hC) hs))]
      have hm1 : Measurable fun e : E => (e, L.sqMap n e) := measurable_id.prodMk (L.measurable_sqMap n)
      rw [Measure.map_apply hmRCA ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton a))),
        DyadicLawData.jointCellLaw, Measure.map_apply hm1
          ((measurable_fst ((L.hR.prodMk L.hC) hs)).inter (MeasurableSet.univ.prod (measurableSet_singleton a)))]
      rfl
  let p := (L.μE.map (fun e => (L.R_of e, L.C_of e))).fst
  let q := (L.μE.map (fun e => (L.R_of e, L.C_of e))).snd
  have hmut_le_kl : ∀ a : Fin (2 ^ n) × Fin (2 ^ n),
      mutInfo (L.cellPairLaw n a) ≤ InformationTheory.klDiv (L.cellPairLaw n a) (p.prod q) := fun a => by
    let μa := L.cellPairLaw n a
    let e1 : (R × C) ≃ᵐ ((Fin 1 → R) × (Fin 1 → C)) :=
      { toFun := fun rc => (fun _ => rc.1, fun _ => rc.2)
        invFun := fun f => (f.1 0, f.2 0)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨r, c⟩ => Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun j => by fin_cases j; rfl)
        measurable_toFun := (measurable_pi_iff.mpr fun _ => measurable_fst).prodMk
          (measurable_pi_iff.mpr fun _ => measurable_snd)
        measurable_invFun := ((measurable_pi_apply 0).comp measurable_fst).prodMk
          ((measurable_pi_apply 0).comp measurable_snd) }
    have hm1 : ∀ (π₁ : Measure R) [IsProbabilityMeasure π₁] (π₂ : Measure C) [IsProbabilityMeasure π₂],
        (π₁.prod π₂).map e1 = (measPow π₁ 1).prod (measPow π₂ 1) := fun π₁ _ π₂ _ => by
      have h1 : π₁.map (fun x : R => fun _ : Fin 1 => x) = measPow π₁ 1 := by
        rw [measPow_succ]
        have h0 : measPow π₁ 0 = Measure.dirac Fin.elim0 := rfl
        have hm_c : Measurable fun x : R => (x, (Fin.elim0 : Fin 0 → R)) := measurable_id.prodMk measurable_const
        rw [h0, Measure.prod_dirac, Measure.map_map (finConsEquiv R 0).measurable hm_c]
        congr 1; funext x; funext i; fin_cases i; rfl
      have h2 : π₂.map (fun y : C => fun _ : Fin 1 => y) = measPow π₂ 1 := by
        rw [measPow_succ]
        have h0 : measPow π₂ 0 = Measure.dirac Fin.elim0 := rfl
        have hm_c : Measurable fun y : C => (y, (Fin.elim0 : Fin 0 → C)) := measurable_id.prodMk measurable_const
        rw [h0, Measure.prod_dirac, Measure.map_map (finConsEquiv C 0).measurable hm_c]
        congr 1; funext y; funext i; fin_cases i; rfl
      have hm_c1 : Measurable fun x : R => fun _ : Fin 1 => x := measurable_pi_iff.mpr fun _ => measurable_id
      have hm_c2 : Measurable fun y : C => fun _ : Fin 1 => y := measurable_pi_iff.mpr fun _ => measurable_id
      have heq_f : (⇑e1 : (R × C) → (Fin 1 → R) × (Fin 1 → C)) =
          Prod.map (fun x : R => fun _ : Fin 1 => x) (fun y : C => fun _ : Fin 1 => y) := by ext ⟨x, y⟩ <;> rfl
      rw [heq_f, ← Measure.map_prod_map π₁ π₂ hm_c1 hm_c2, h1, h2]
    have hR : ∀ i : Fin 1, (μa.map e1).map (fun rc => rc.1 i) = μa.fst := fun i => by
      rw [Measure.map_map (by fun_prop) e1.measurable]; rfl
    have hC : ∀ j : Fin 1, (μa.map e1).map (fun rc => rc.2 j) = μa.snd := fun j => by
      rw [Measure.map_map (by fun_prop) e1.measurable]; rfl
    have hchg := klDiv_change_ref_measPow_prod (μa.map e1) μa.fst p μa.snd q hR hC
    have hL : InformationTheory.klDiv (μa.map e1) ((measPow p 1).prod (measPow q 1)) =
        InformationTheory.klDiv μa (p.prod q) := by
      rw [← hm1 p q]; exact klDiv_map_measurableEquiv μa (p.prod q) e1
    have hR' : InformationTheory.klDiv (μa.map e1) ((measPow μa.fst 1).prod (measPow μa.snd 1)) =
        mutInfo μa := by
      rw [← hm1 μa.fst μa.snd]; exact klDiv_map_measurableEquiv μa (μa.fst.prod μa.snd) e1
    rw [hL, hR'] at hchg
    rw [hchg]; exact le_add_of_le_left (le_add_of_le_left le_rfl)
  have hsum_kl : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), L.cellProb n a * InformationTheory.klDiv (L.cellPairLaw n a) (p.prod q) =
      mutInfo (L.μE.map (fun e => (L.R_of e, L.C_of e))) + mutInfo ρRCA := by
    have h1 := klDiv_condAtom_sum ρRCA (p.prod q)
    rw [hρ_fst, hρ_snd] at h1
    simpa only [hcond_eq, DyadicLawData.cellProb, mutInfo] using h1
  have hmut_le_ent : mutInfo ρRCA ≤ ENNReal.ofReal (2 * (n : ℝ) * Real.log 2) := by
    refine (mutInfo_le_finEnt ρRCA).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (finEnt_le_log_card ρRCA.snd).trans (le_of_eq ?_)
    have hc : (Fintype.card (Fin (2 ^ n) × Fin (2 ^ n)) : ℝ) = (2 : ℝ) ^ (2 * n) := by
      simp [Fintype.card_prod, ← pow_add, two_mul]
    rw [hc, Real.log_pow]; push_cast; ring
  calc L.cellDepthCost m n
      ≤ ∑ a : Fin (2 ^ n) × Fin (2 ^ n), L.cellProb n a * ((m : ℝ≥0∞) ^ 2 * mutInfo (L.cellPairLaw n a)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (pairCouplingCost_le_sq_mutInfo m _) zero_le
    _ = (m : ℝ≥0∞) ^ 2 * ∑ a : Fin (2 ^ n) × Fin (2 ^ n), L.cellProb n a * mutInfo (L.cellPairLaw n a) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (m : ℝ≥0∞) ^ 2 * ∑ a : Fin (2 ^ n) × Fin (2 ^ n), L.cellProb n a * InformationTheory.klDiv (L.cellPairLaw n a) (p.prod q) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hmut_le_kl a) zero_le) zero_le
    _ = (m : ℝ≥0∞) ^ 2 * (mutInfo (L.μE.map (fun e => (L.R_of e, L.C_of e))) + mutInfo ρRCA) := by rw [hsum_kl]
    _ ≤ (m : ℝ≥0∞) ^ 2 * (mutInfo (L.μE.map (fun e => (L.R_of e, L.C_of e))) +
          ENNReal.ofReal (2 * (n : ℝ) * Real.log 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hmut_le_ent) zero_le

/-- **Refinement identity (`R13` L90)**: conditioning `L.cellLaw n a` further on the depth-`r`
sub-digit pair `T_{n,r}` and averaging over `(a, t)` reproduces `L.cellDepthCost m (n + r)`. -/
lemma DyadicLawData.cellDepthCost_refine_eq (L : DyadicLawData E R C) (m n r : ℕ) :
    let T_of : E → Fin (2 ^ r) × Fin (2 ^ r) := fun e => (dyadicSubDigits n r (L.u e), dyadicSubDigits n r (L.v e))
    ∑ a : Fin (2 ^ n) × Fin (2 ^ n), L.cellProb n a *
      ∑ t : Fin (2 ^ r) × Fin (2 ^ r),
        ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))).snd {t} *
          pairCouplingCost m (condAtom ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))) t) =
      L.cellDepthCost m (n + r) := by
  intro T_of
  have hmT : Measurable T_of :=
    ((measurable_dyadicCell r).comp ((measurable_dyadicRescale n).comp L.hu)).prodMk
      ((measurable_dyadicCell r).comp ((measurable_dyadicRescale n).comp L.hv))
  let e_pair : ((Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ r) × Fin (2 ^ r))) ≃
      (Fin (2 ^ (n + r)) × Fin (2 ^ (n + r))) :=
    { toFun := fun p => (dyadicCellAddEquiv n r (p.1.1, p.2.1), dyadicCellAddEquiv n r (p.1.2, p.2.2))
      invFun := fun q => ((((dyadicCellAddEquiv n r).symm q.1).1, ((dyadicCellAddEquiv n r).symm q.2).1),
                          (((dyadicCellAddEquiv n r).symm q.1).2, ((dyadicCellAddEquiv n r).symm q.2).2))
      left_inv := fun ⟨⟨a, b⟩, ⟨c, g⟩⟩ => by simp
      right_inv := fun ⟨p, q⟩ => by simp }
  have hpre_ae : ∀ (a : Fin (2 ^ n) × Fin (2 ^ n)) (t : Fin (2 ^ r) × Fin (2 ^ r)),
      (L.sqMap n ⁻¹' {a} ∩ T_of ⁻¹' {t}) =ᵐ[L.μE] L.sqMap (n + r) ⁻¹' {e_pair (a, t)} := fun a t => by
    filter_upwards [L.hSfull_ae] with e he
    have ⟨hu, hv⟩ := L.huv_mem e he
    have heq : e_pair (L.sqMap n e, T_of e) = L.sqMap (n + r) e :=
      Prod.ext (dyadicCell_add_eq (n := n) (r := r) hu) (dyadicCell_add_eq (n := n) (r := r) hv)
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩; rw [← heq, h1, h2]
    · intro h3; rw [← heq] at h3
      have := e_pair.injective h3
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hterm_eq : ∀ (a : Fin (2 ^ n) × Fin (2 ^ n)) (t : Fin (2 ^ r) × Fin (2 ^ r)),
      L.cellProb n a * (((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))).snd {t} *
        pairCouplingCost m (condAtom ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))) t)) =
        L.cellProb (n + r) (e_pair (a, t)) * pairCouplingCost m (L.cellPairLaw (n + r) (e_pair (a, t))) := fun a t => by
    set ρt := (L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))
    have hm_rct : Measurable fun e : E => ((L.R_of e, L.C_of e), T_of e) := (L.hR.prodMk L.hC).prodMk hmT
    have hρt_snd : ρt.snd {t} = (L.cellLaw n a) (T_of ⁻¹' {t}) := by
      rw [Measure.snd, Measure.map_map measurable_snd hm_rct]
      change ((L.cellLaw n a).map T_of) {t} = _
      exact Measure.map_apply hmT (measurableSet_singleton t)
    have hprob_eq : L.cellProb n a * ρt.snd {t} = L.cellProb (n + r) (e_pair (a, t)) := by
      rw [hρt_snd, L.cellProb_eq (n + r)]
      by_cases ha : L.cellProb n a = 0
      · rw [ha, zero_mul]
        refine (le_antisymm ?_ zero_le).symm
        calc L.μE (L.sqMap (n + r) ⁻¹' {e_pair (a, t)})
            = L.μE (L.sqMap n ⁻¹' {a} ∩ T_of ⁻¹' {t}) := (measure_congr (hpre_ae a t)).symm
          _ ≤ L.μE (L.sqMap n ⁻¹' {a}) := measure_mono inter_subset_left
          _ = L.cellProb n a := (L.cellProb_eq n a).symm
          _ = 0 := ha
      · rw [L.cellLaw_apply n a ha (hmT (measurableSet_singleton t)), ← mul_assoc,
          ENNReal.mul_inv_cancel ha (measure_ne_top _ _), one_mul, inter_comm]
        exact measure_congr (hpre_ae a t)
    rw [← mul_assoc, hprob_eq]
    by_cases hpat : L.cellProb (n + r) (e_pair (a, t)) = 0
    · simp [hpat]
    · have ha : L.cellProb n a ≠ 0 := fun h0 => hpat (by rw [← hprob_eq, h0, zero_mul])
      have ht : ρt.snd {t} ≠ 0 := fun h0 => hpat (by rw [← hprob_eq, h0, mul_zero])
      congr 2
      ext s hs
      unfold condAtom; rw [ite_eq_right_iff.mpr (fun h => (ht h).elim), Measure.smul_apply, smul_eq_mul,
        Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
        Measure.map_apply hm_rct ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton t)))]
      have hpre1 : (fun e : E => ((L.R_of e, L.C_of e), T_of e)) ⁻¹' (Prod.fst ⁻¹' s ∩ univ ×ˢ {t}) =
          (fun e => (L.R_of e, L.C_of e)) ⁻¹' s ∩ T_of ⁻¹' {t} := by ext e; simp
      rw [hpre1, L.cellLaw_apply n a ha (((L.hR.prodMk L.hC) hs).inter (hmT (measurableSet_singleton t))),
        ← mul_assoc, ← ENNReal.mul_inv (Or.inl ht) (Or.inl (measure_ne_top _ _)), mul_comm (ρt.snd {t}),
        hprob_eq, DyadicLawData.cellPairLaw, Measure.map_apply (L.hR.prodMk L.hC) hs,
        L.cellLaw_apply (n + r) (e_pair (a, t)) hpat ((L.hR.prodMk L.hC) hs)]
      congr 1
      refine measure_congr ?_
      filter_upwards [hpre_ae a t] with e he
      simp only [mem_inter_iff] at he ⊢
      exact ⟨fun ⟨⟨hs1, ht1⟩, ha1⟩ => ⟨hs1, he.mp ⟨ha1, ht1⟩⟩,
        fun ⟨hs1, hnr⟩ => let ⟨ha1, ht1⟩ := he.mpr hnr; ⟨⟨hs1, ht1⟩, ha1⟩⟩
  calc ∑ a : Fin (2 ^ n) × Fin (2 ^ n), L.cellProb n a *
        ∑ t : Fin (2 ^ r) × Fin (2 ^ r),
          ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))).snd {t} *
            pairCouplingCost m (condAtom ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))) t)
      = ∑ p : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ r) × Fin (2 ^ r)),
          L.cellProb (n + r) (e_pair p) * pairCouplingCost m (L.cellPairLaw (n + r) (e_pair p)) := by
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => hterm_eq a t
    _ = L.cellDepthCost m (n + r) :=
        Fintype.sum_equiv e_pair _ (fun q => L.cellProb (n + r) q * pairCouplingCost m (L.cellPairLaw (n + r) q))
          (fun _ => rfl)

end

end SmallParameterStandardMap.TwoPeak.R18
