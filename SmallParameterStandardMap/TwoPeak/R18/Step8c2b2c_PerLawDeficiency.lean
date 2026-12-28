module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c2b2b_PerLawArray

@[expose] public section

/-!
# `R18` Step 8c2b2c: Per-Law Digit-Deficiency Telescoping & `d_BL` / TV Cell Bounds

Proves the per-law quantitative bounds for `R13` Part 2 (`e15894a278915635`, L67–98):
1. `cellZLaw`, `cellSLaw`, `cellDigitDef`, `depthDigitDef`, `cellDigitTV`, `cellBLDist`, `nearGridProb`.
2. `cellDigitDef_nonneg`, `cellDigitTV_bounds`, and `cellBLDist_bounds`.
3. `perLaw_digit_deficiency_sum_le`: telescoped per-law bound on `∑_{n + r ≤ K} depthDigitDef`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

variable {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R] [MeasurableSpace C]

/-- Law of the rescaled `2 m`-tuple `Z = (U_1..U_m, V_1..V_m)` inside cell `(n, a)`. -/
def DyadicLawData.cellZLaw [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) : Measure (Fin (2 * m) → ℝ) :=
  (L.cellFullArray m n a).map (arrayCoordAvg L.u L.v n m)

/-- Law of the first `r` dyadic digits `S` of `Z` inside cell `(n, a)`. -/
def DyadicLawData.cellSLaw [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n r : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) :
    Measure (Fin (2 * m) → Fin (2 ^ r)) :=
  (L.cellZLaw m n a).map (fun z k => dyadicCell r (z k))

/-- Conditional digit-entropy deficiency `2 m r log 2 - H(S | A_n = a)` inside cell `(n, a)`. -/
def DyadicLawData.cellDigitDef [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n r : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) : ℝ :=
  2 * (m : ℝ) * (r : ℝ) * Real.log 2 - finEnt (L.cellSLaw m n r a)

/-- Depth-`n` expected digit-entropy deficiency `E_{A_n}[2 m r log 2 - H(S | A_n)]`. -/
def DyadicLawData.depthDigitDef [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n r : ℕ) : ℝ :=
  ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (L.cellProb n a).toReal * L.cellDigitDef m n r a

/-- Total variation distance between `S | A_n = a` and uniform on `(Fin (2^r))^{2m}`. -/
def DyadicLawData.cellDigitTV [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n r : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) : ℝ :=
  (∑ s : Fin (2 * m) → Fin (2 ^ r),
    |(L.cellSLaw m n r a {s}).toReal - (Fintype.card (Fin (2 * m) → Fin (2 ^ r)) : ℝ)⁻¹|) / 2

/-- Bounded-Lipschitz distance `d_BL(L(Z | A_n = a), Unif([0,1]^{2m}))`. -/
def DyadicLawData.cellBLDist [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) : ℝ :=
  sSup { d : ℝ | ∃ φ : (Fin (2 * m) → ℝ) → ℝ, IsBLTest φ ∧
    d = |∫ z, φ z ∂(L.cellZLaw m n a) - ∫ z, φ z ∂(unifCube (2 * m))| }

/-- Original depth-`n` near-grid probability `p_n` (`R13` L78). -/
def DyadicLawData.nearGridProb (L : DyadicLawData E R C) (n r : ℕ) : ℝ :=
  (L.μE { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) ∨
    nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) }).toReal

lemma DyadicLawData.isProbabilityMeasure_cellZLaw [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) :
    IsProbabilityMeasure (L.cellZLaw m n a) := by
  have _h1 : IsProbabilityMeasure (L.cellFullArray m n a) :=
    ⟨by rw [DyadicLawData.cellFullArray, Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  exact ⟨by rw [DyadicLawData.cellZLaw, Measure.map_apply (measurable_arrayCoordAvg L.hu L.hv n m) MeasurableSet.univ]; exact measure_univ⟩

lemma DyadicLawData.isProbabilityMeasure_cellSLaw [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n r : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) :
    IsProbabilityMeasure (L.cellSLaw m n r a) := by
  have _h1 := L.isProbabilityMeasure_cellZLaw m n a
  have hm : Measurable fun z : Fin (2 * m) → ℝ => fun k : Fin (2 * m) => dyadicCell r (z k) :=
    measurable_pi_iff.mpr fun k => (measurable_dyadicCell r).comp (measurable_pi_apply k)
  exact ⟨by rw [DyadicLawData.cellSLaw, Measure.map_apply hm MeasurableSet.univ]; exact measure_univ⟩

lemma DyadicLawData.cellDigitDef_nonneg [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n r : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) :
    0 ≤ L.cellDigitDef m n r a := by
  have _hP := L.isProbabilityMeasure_cellSLaw m n r a
  have hle := finEnt_le_log_card (L.cellSLaw m n r a)
  have hcard : Real.log (Fintype.card (Fin (2 * m) → Fin (2 ^ r)) : ℝ) = 2 * (m : ℝ) * (r : ℝ) * Real.log 2 := by
    have hc : (Fintype.card (Fin (2 * m) → Fin (2 ^ r)) : ℝ) = (2 : ℝ) ^ (r * (2 * m)) := by
      simp [Fintype.card_pi, Finset.prod_const, pow_mul]
    rw [hc, Real.log_pow]; push_cast; ring
  rw [hcard] at hle; unfold DyadicLawData.cellDigitDef; linarith

lemma DyadicLawData.cellDigitTV_bounds [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m n r : ℕ) (a : Fin (2 ^ n) × Fin (2 ^ n)) :
    0 ≤ L.cellDigitTV m n r a ∧ L.cellDigitTV m n r a ≤ 1 ∧
    L.cellDigitTV m n r a ≤ Real.sqrt (L.cellDigitDef m n r a / 2) := by
  have _hP := L.isProbabilityMeasure_cellSLaw m n r a
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin (2 * m) → Fin (2 ^ r)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_log : Real.log (Fintype.card (Fin (2 * m) → Fin (2 ^ r)) : ℝ) = 2 * (m : ℝ) * (r : ℝ) * Real.log 2 := by
    have hc : (Fintype.card (Fin (2 * m) → Fin (2 ^ r)) : ℝ) = (2 : ℝ) ^ (r * (2 * m)) := by
      simp [Fintype.card_pi, Finset.prod_const, pow_mul]
    rw [hc, Real.log_pow]; push_cast; ring
  have h_p_sum : ∑ s : Fin (2 * m) → Fin (2 ^ r), (L.cellSLaw m n r a {s}).toReal = 1 := by
    have h1 : ∑ s : Fin (2 * m) → Fin (2 ^ r), L.cellSLaw m n r a {s} = 1 := by
      rw [← measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
        (fun x _ => measurableSet_singleton x)]
      have hu : (⋃ s ∈ (Finset.univ : Finset (Fin (2 * m) → Fin (2 ^ r))), ({s} : Set _)) = univ := by ext y; simp
      rw [hu, measure_univ]
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
  have h_q_sum : ∑ _s : Fin (2 * m) → Fin (2 ^ r), (Fintype.card (Fin (2 * m) → Fin (2 ^ r)) : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  refine ⟨?_, ?_, ?_⟩
  · unfold DyadicLawData.cellDigitTV; exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  · unfold DyadicLawData.cellDigitTV
    have hle : ∑ s : Fin (2 * m) → Fin (2 ^ r),
        |(L.cellSLaw m n r a {s}).toReal - (Fintype.card (Fin (2 * m) → Fin (2 ^ r)) : ℝ)⁻¹| ≤ 2 := by
      calc ∑ s, |(L.cellSLaw m n r a {s}).toReal - (Fintype.card (Fin (2 * m) → Fin (2 ^ r)) : ℝ)⁻¹|
          ≤ ∑ s, ((L.cellSLaw m n r a {s}).toReal + (Fintype.card (Fin (2 * m) → Fin (2 ^ r)) : ℝ)⁻¹) :=
            Finset.sum_le_sum fun s _ => (abs_sub _ _).trans (by
              rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_pos (inv_pos.mpr hcard_pos)])
        _ = 2 := by rw [Finset.sum_add_distrib, h_p_sum, h_q_sum]; norm_num
    linarith
  · have hpinsk := finite_pinsker_ineq (fun s => (L.cellSLaw m n r a {s}).toReal)
      (fun _ => (Fintype.card (Fin (2 * m) → Fin (2 ^ r)) : ℝ)⁻¹)
      (fun _ => ENNReal.toReal_nonneg) (fun _ => inv_pos.mpr hcard_pos) h_p_sum h_q_sum
    rw [← finEnt_deficiency_eq_finKL (L.cellSLaw m n r a), hcard_log] at hpinsk
    exact hpinsk

lemma DyadicLawData.cellBLDist_bounds [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) {m n : ℕ} (hm : 0 < m) (hnK : n ≤ L.K)
    (a : Fin (2 ^ n) × Fin (2 ^ n)) (ha : L.cellProb n a ≠ 0) (r : ℕ) :
    0 ≤ L.cellBLDist m n a ∧ L.cellBLDist m n a ≤ 2 ∧
    L.cellBLDist m n a ≤
      4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) + 2 * Real.sqrt (L.cellDigitDef m n r a / 2) := by
  have _hP := L.isProbabilityMeasure_cellZLaw m n a
  have hzero_mem : (0 : ℝ) ∈ { d : ℝ | ∃ φ : (Fin (2 * m) → ℝ) → ℝ, IsBLTest φ ∧
      d = |∫ z, φ z ∂(L.cellZLaw m n a) - ∫ z, φ z ∂(unifCube (2 * m))| } :=
    ⟨fun _ => 0, ⟨measurable_const, fun _ => by norm_num, fun z z' => by
      simp only [sub_self, abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _⟩, by simp⟩
  have hne : { d : ℝ | ∃ φ : (Fin (2 * m) → ℝ) → ℝ, IsBLTest φ ∧
      d = |∫ z, φ z ∂(L.cellZLaw m n a) - ∫ z, φ z ∂(unifCube (2 * m))| }.Nonempty := ⟨0, hzero_mem⟩
  have hbdd : ∀ d ∈ { d : ℝ | ∃ φ : (Fin (2 * m) → ℝ) → ℝ, IsBLTest φ ∧
      d = |∫ z, φ z ∂(L.cellZLaw m n a) - ∫ z, φ z ∂(unifCube (2 * m))| }, d ≤ 2 := by
    rintro d ⟨φ, hφ, rfl⟩
    have hbound : ∀ (μ : Measure (Fin (2 * m) → ℝ)) [IsProbabilityMeasure μ], |∫ z, φ z ∂μ| ≤ 1 := fun μ _ => by
      have hint : Integrable φ μ := Integrable.of_bound hφ.1.aestronglyMeasurable 1
        (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hφ.2.1 z)
      calc |∫ z, φ z ∂μ| ≤ ∫ z, |φ z| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono_ae hint.abs (integrable_const 1) (ae_of_all _ fun z => hφ.2.1 z)
        _ = 1 := by simp
    exact (abs_sub _ _).trans (by linarith [hbound (L.cellZLaw m n a), hbound (unifCube (2 * m))])
  have hsupp : ∀ᵐ z ∂(L.cellZLaw m n a), ∀ k : Fin (2 * m), z k ∈ Icc (0 : ℝ) 1 := by
    have hprops := (L.cellFullArray_props hm hnK a ha).2.2.2
    have hm_icc : MeasurableSet { z : Fin (2 * m) → ℝ | ∀ k : Fin (2 * m), z k ∈ Icc (0 : ℝ) 1 } := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun k => (measurable_pi_apply k) measurableSet_Icc
    rw [DyadicLawData.cellZLaw, ae_map_iff (measurable_arrayCoordAvg L.hu L.hv n m).aemeasurable hm_icc]
    exact hprops.mono fun M hM => hM.2.2.2.2
  refine ⟨le_csSup ⟨2, hbdd⟩ hzero_mem, csSup_le hne hbdd, ?_⟩
  refine csSup_le hne ?_
  rintro d ⟨φ, hφ, rfl⟩
  have hbl := blTest_diff_le_of_digit_deficiency (r := r) (L.cellZLaw m n a) hsupp hφ
  dsimp only at hbl
  have hrew : (2 * ((2 * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) = 4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by
    push_cast; ring
  have hrew2 : (((2 * m : ℕ) : ℝ) * (r : ℝ) * Real.log 2 -
      finEnt ((L.cellZLaw m n a).map (fun z i => dyadicCell r (z i)))) = L.cellDigitDef m n r a := by
    unfold DyadicLawData.cellDigitDef DyadicLawData.cellSLaw; push_cast; ring
  rw [hrew, hrew2] at hbl; exact hbl

/-- **Per-law telescoped digit-deficiency bound (`R13` L95–98)**:
For any law `L` with `mutInfo(R; C) ≠ ⊤`, `m > 0`, and `r ≥ 1`,
`∑_{n + r ≤ K} depthDigitDef L m n r` is bounded explicitly by the initial `r` cost terms,
`1`, `2 m r (2 K log 2 - H(A_K))`, and `C(m, r) ∑_{n + r ≤ K} √(p_n)`. -/
theorem DyadicLawData.perLaw_digit_deficiency_sum_le [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) {m r : ℕ} (hm : 0 < m) (hr : 1 ≤ r)
    (hmut_fin : mutInfo (L.μE.map (fun e => (L.R_of e, L.C_of e))) ≠ ⊤) :
    ∑ n ∈ Finset.range (L.K + 1 - r), L.depthDigitDef m n r ≤
      (r : ℝ) * (m : ℝ) ^ 2 * ((mutInfo (L.μE.map (fun e => (L.R_of e, L.C_of e)))).toReal +
        2 * (r : ℝ) * Real.log 2) + 1 +
      2 * (m : ℝ) * (r : ℝ) * (2 * (L.K : ℝ) * Real.log 2 - finEnt (L.μE.map (L.sqMap L.K))) +
      (2 * (m : ℝ) * (3 + (r : ℝ) * Real.log 2) +
        (3 + 2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) * (m : ℝ)) *
        ∑ n ∈ Finset.range (L.K + 1 - r), Real.sqrt (L.nearGridProb n r) := by
  have hJ_fin : ∀ n : ℕ, L.cellDepthCost m n ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m))
      (ENNReal.add_ne_top.mpr ⟨hmut_fin, ENNReal.ofReal_ne_top⟩)) (L.cellDepthCost_le m n)
  let J : ℕ → ℝ := fun n => (L.cellDepthCost m n).toReal
  have hJ_nn : ∀ n, 0 ≤ J n := fun _ => ENNReal.toReal_nonneg
  have hstep : ∀ n ∈ Finset.range (L.K + 1 - r),
      L.depthDigitDef m n r ≤
        (J n - J (n + r)) + (L.K : ℝ)⁻¹ +
        2 * (m : ℝ) * (2 * (r : ℝ) * Real.log 2 -
          condFinEnt (L.μE.map (fun e => (L.sqMap n e,
            (dyadicSubDigits n r (L.u e), dyadicSubDigits n r (L.v e)))))) +
        (2 * (m : ℝ) * (3 + (r : ℝ) * Real.log 2) +
          (3 + 2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) * (m : ℝ)) *
          Real.sqrt (L.nearGridProb n r) := fun n hn => by
    have hnK : n ≤ L.K := by have := Finset.mem_range.mp hn; omega
    let T_of : E → Fin (2 ^ r) × Fin (2 ^ r) := fun e => (dyadicSubDigits n r (L.u e), dyadicSubDigits n r (L.v e))
    have hmT : Measurable T_of :=
      ((measurable_dyadicCell r).comp ((measurable_dyadicRescale n).comp L.hu)).prodMk
        ((measurable_dyadicCell r).comp ((measurable_dyadicRescale n).comp L.hv))
    have hbad_meas : MeasurableSet { e : E | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) ∨
        nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) } :=
      (((measurable_dyadicRescale n).comp L.hu) (measurableSet_nearGrid r (3 * L.ζ))).union
        (((measurable_dyadicRescale n).comp L.hv) (measurableSet_nearGrid r (3 * L.ζ)))
    have hcell_bound : ∀ a : Fin (2 ^ n) × Fin (2 ^ n),
        (L.cellProb n a).toReal * L.cellDigitDef m n r a ≤
          (L.cellProb n a).toReal * ((pairCouplingCost m (L.cellPairLaw n a)).toReal + (L.K : ℝ)⁻¹) -
          (L.cellProb n a).toReal *
            ∑ t : Fin (2 ^ r) × Fin (2 ^ r),
              (((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))).snd {t}).toReal *
                (pairCouplingCost m (condAtom ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))) t)).toReal +
          2 * (m : ℝ) * ((L.cellProb n a).toReal * (2 * (r : ℝ) * Real.log 2 - finEnt ((L.cellLaw n a).map T_of))) +
          (2 * (m : ℝ) * (3 + (r : ℝ) * Real.log 2) +
            (3 + 2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) * (m : ℝ)) *
            ((L.cellProb n a).toReal * Real.sqrt ((L.cellLaw n a) { e |
              nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) ∨
              nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) }).toReal) := fun a => by
      by_cases ha : L.cellProb n a = 0
      · simp [ha]
      · have hJ_a_fin : pairCouplingCost m (L.cellPairLaw n a) ≠ ⊤ := by
          have hle : L.cellProb n a * pairCouplingCost m (L.cellPairLaw n a) ≤ L.cellDepthCost m n :=
            Finset.single_le_sum (f := fun b => L.cellProb n b * pairCouplingCost m (L.cellPairLaw n b))
              (fun _ _ => zero_le) (Finset.mem_univ a)
          have hnt := ne_top_of_le_ne_top (hJ_fin n) hle
          exact fun htop => hnt (by rw [htop, ENNReal.mul_top ha])
        have hspec := L.cellLabelCoupling_spec m n a
        have hkl_le := hspec.2.2.2 hJ_a_fin
        have hfst_eq : (L.cellPairLaw n a).fst = (L.cellLaw n a).map L.R_of := by
          rw [Measure.fst, DyadicLawData.cellPairLaw, Measure.map_map measurable_fst (L.hR.prodMk L.hC)]; rfl
        have hsnd_eq : (L.cellPairLaw n a).snd = (L.cellLaw n a).map L.C_of := by
          rw [Measure.snd, DyadicLawData.cellPairLaw, Measure.map_map measurable_snd (L.hR.prodMk L.hC)]; rfl
        rw [hfst_eq, hsnd_eq] at hkl_le
        have hkl_fin : InformationTheory.klDiv (L.cellLabelCoupling m n a)
            ((measPow ((L.cellLaw n a).map L.R_of) m).prod (measPow ((L.cellLaw n a).map L.C_of) m)) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hJ_a_fin, ENNReal.ofReal_ne_top⟩) hkl_le
        have hkl_toR : (InformationTheory.klDiv (L.cellLabelCoupling m n a)
            ((measPow ((L.cellLaw n a).map L.R_of) m).prod (measPow ((L.cellLaw n a).map L.C_of) m))).toReal ≤
            (pairCouplingCost m (L.cellPairLaw n a)).toReal + (L.K : ℝ)⁻¹ := by
          have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hJ_a_fin, ENNReal.ofReal_ne_top⟩) hkl_le
          rwa [ENNReal.toReal_add hJ_a_fin ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg L.K))] at h1
        have hstep_a := cell_replication_digit_deficiency_le (L.cellLaw n a) L.hR L.hC L.hu L.hv (n := n) (r := r) hm
          (L.cellLabelCoupling m n a) hspec.2.2.1 hkl_fin
        dsimp only at hstep_a
        have hS_eq : (fullEntryArray (L.cellLaw n a) L.hR L.hC (L.cellLabelCoupling m n a)).map
            (fun x k => dyadicCell r (arrayCoordAvg L.u L.v n m x.2 k)) = L.cellSLaw m n r a := by
          have hmS : Measurable fun z : Fin (2 * m) → ℝ => fun k : Fin (2 * m) => dyadicCell r (z k) :=
            measurable_pi_iff.mpr fun k => (measurable_dyadicCell r).comp (measurable_pi_apply k)
          rw [DyadicLawData.cellSLaw, DyadicLawData.cellZLaw, DyadicLawData.cellFullArray,
            Measure.map_map hmS (measurable_arrayCoordAvg L.hu L.hv n m),
            Measure.map_map (hmS.comp (measurable_arrayCoordAvg L.hu L.hv n m)) measurable_snd]; rfl
        rw [hS_eq] at hstep_a
        let Sa : Set E := { e | e ∈ L.Sfull ∧ L.sqMap n e = a }
        have hSa_meas : MeasurableSet Sa := L.hSfull_meas.inter ((L.measurable_sqMap n) (measurableSet_singleton a))
        have hSa_ae : ∀ᵐ e ∂(L.cellLaw n a), e ∈ Sa := L.cellLaw_ae_mem_cell n a ha
        have hY_fano : condFinEnt ((L.cellLaw n a).map (fun e => (L.R_of e, dyadicSubDigits n r (L.v e)))) ≤
            (3 + (r : ℝ) * Real.log 2) *
              Real.sqrt ((L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) }).toReal :=
          condFinEnt_subDigit_given_label_le (L.cellLaw n a) L.hR ((measurable_dyadicRescale n).comp L.hv)
            hSa_meas hSa_ae L.hζ r (fun e he => dyadicRescale_mem_Icc (L.huv_mem e he.1).2)
            (fun e he e' he' hReq => (dyadicRescale_diff_le_of_fiber L.hζ hnK
              (L.huv_mem e he.1).1 (L.huv_mem e' he'.1).1 (L.huv_mem e he.1).2 (L.huv_mem e' he'.1).2
              (Prod.mk.inj (he.2.trans he'.2.symm)).1 (Prod.mk.inj (he.2.trans he'.2.symm)).2
              (L.hrow_lip e he.1 e' he'.1 hReq)).2)
        have hX_fano : condFinEnt ((L.cellLaw n a).map (fun e => (L.C_of e, dyadicSubDigits n r (L.u e)))) ≤
            (3 + (r : ℝ) * Real.log 2) *
              Real.sqrt ((L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) }).toReal :=
          condFinEnt_subDigit_given_label_le (L.cellLaw n a) L.hC ((measurable_dyadicRescale n).comp L.hu)
            hSa_meas hSa_ae L.hζ r (fun e he => dyadicRescale_mem_Icc (L.huv_mem e he.1).1)
            (fun e he e' he' hCeq => (dyadicRescale_diff_le_of_fiber L.hζ hnK
              (L.huv_mem e he.1).2 (L.huv_mem e' he'.1).2 (L.huv_mem e he.1).1 (L.huv_mem e' he'.1).1
              (Prod.mk.inj (he.2.trans he'.2.symm)).2 (Prod.mk.inj (he.2.trans he'.2.symm)).1
              (L.hcol_lip e he.1 e' he'.1 hCeq)).2)
        have hM_fano := condFinEnt_Tmat_given_S_le (L.cellLaw n a) L.hR L.hC L.hu L.hv hSa_ae (n := n) (K := L.K)
          (r := r) hm hnK L.hζ (fun e he => L.huv_mem e he.1) (fun e he e' he' => he.2.trans he'.2.symm)
          (fun e he e' he' => L.hrow_lip e he.1 e' he'.1) (fun e he e' he' => L.hcol_lip e he.1 e' he'.1)
          (L.cellLabelCoupling m n a) hspec.2.2.1
        dsimp only at hM_fano
        have hmono_v : Real.sqrt ((L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) }).toReal ≤
            Real.sqrt ((L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) ∨
              nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) }).toReal :=
          Real.sqrt_le_sqrt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ h => Or.inr h))
        have hmono_u : Real.sqrt ((L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) }).toReal ≤
            Real.sqrt ((L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) ∨
              nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) }).toReal :=
          Real.sqrt_le_sqrt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ h => Or.inl h))
        have hcell_ineq : L.cellDigitDef m n r a ≤
            ((pairCouplingCost m (L.cellPairLaw n a)).toReal + (L.K : ℝ)⁻¹) -
            ∑ t : Fin (2 ^ r) × Fin (2 ^ r),
              (((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))).snd {t}).toReal *
                (pairCouplingCost m (condAtom ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))) t)).toReal +
            2 * (m : ℝ) * (2 * (r : ℝ) * Real.log 2 - finEnt ((L.cellLaw n a).map T_of)) +
            (2 * (m : ℝ) * (3 + (r : ℝ) * Real.log 2) +
              (3 + 2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) * (m : ℝ)) *
              Real.sqrt ((L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) ∨
                nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) }).toReal := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hc_nn : (0 : ℝ) ≤ 3 + (r : ℝ) * Real.log 2 := by positivity
          have hY' := hY_fano.trans (mul_le_mul_of_nonneg_left hmono_v hc_nn)
          have hX' := hX_fano.trans (mul_le_mul_of_nonneg_left hmono_u hc_nn)
          have hYm := mul_le_mul_of_nonneg_left hY' hm_nn
          have hXm := mul_le_mul_of_nonneg_left hX' hm_nn
          unfold DyadicLawData.cellDigitDef; linarith
        have hmul := mul_le_mul_of_nonneg_left hcell_ineq (ENNReal.toReal_nonneg : 0 ≤ (L.cellProb n a).toReal)
        linarith
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n))))
      fun a _ => hcell_bound a
    have hsum_J : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (L.cellProb n a).toReal *
        ((pairCouplingCost m (L.cellPairLaw n a)).toReal + (L.K : ℝ)⁻¹) = J n + (L.K : ℝ)⁻¹ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, L.sum_cellProb_toReal, one_mul]
      congr 1
      dsimp only [J, DyadicLawData.cellDepthCost]
      rw [ENNReal.toReal_sum (fun a _ => ne_top_of_le_ne_top (hJ_fin n)
        (Finset.single_le_sum (f := fun b => L.cellProb n b * pairCouplingCost m (L.cellPairLaw n b))
          (fun _ _ => zero_le) (Finset.mem_univ a)))]
      exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul.symm
    have hsum_Jnr : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (L.cellProb n a).toReal *
        ∑ t : Fin (2 ^ r) × Fin (2 ^ r),
          (((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))).snd {t}).toReal *
            (pairCouplingCost m (condAtom ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))) t)).toReal =
        J (n + r) := by
      have href := L.cellDepthCost_refine_eq m n r
      dsimp only at href
      have hnt := hJ_fin (n + r)
      have hterm_nt : ∀ a : Fin (2 ^ n) × Fin (2 ^ n),
          L.cellProb n a * ∑ t : Fin (2 ^ r) × Fin (2 ^ r),
            ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))).snd {t} *
              pairCouplingCost m (condAtom ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))) t) ≠ ⊤ :=
        fun a => ne_top_of_le_ne_top (by rwa [href])
          (Finset.single_le_sum (f := fun b => L.cellProb n b * ∑ t : Fin (2 ^ r) × Fin (2 ^ r),
            ((L.cellLaw n b).map (fun e => ((L.R_of e, L.C_of e), T_of e))).snd {t} *
              pairCouplingCost m (condAtom ((L.cellLaw n b).map (fun e => ((L.R_of e, L.C_of e), T_of e))) t))
            (fun _ _ => zero_le) (Finset.mem_univ a))
      dsimp only [J]; rw [← href, ENNReal.toReal_sum (fun a _ => hterm_nt a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha_nt := hterm_nt a
      by_cases ha0 : L.cellProb n a = 0
      · simp [ha0]
      · have hs_nt : ∑ t : Fin (2 ^ r) × Fin (2 ^ r),
            ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))).snd {t} *
              pairCouplingCost m (condAtom ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))) t) ≠ ⊤ :=
          fun htop => ha_nt (by rw [htop, ENNReal.mul_top ha0])
        have ht_nt : ∀ t : Fin (2 ^ r) × Fin (2 ^ r),
            ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))).snd {t} *
              pairCouplingCost m (condAtom ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))) t) ≠ ⊤ :=
          fun t => ne_top_of_le_ne_top hs_nt
            (Finset.single_le_sum (f := fun s =>
              ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))).snd {s} *
                pairCouplingCost m (condAtom ((L.cellLaw n a).map (fun e => ((L.R_of e, L.C_of e), T_of e))) s))
              (fun _ _ => zero_le) (Finset.mem_univ t))
        rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun t _ => ht_nt t)]
        congr 1; exact Finset.sum_congr rfl fun t _ => ENNReal.toReal_mul.symm
    have hsum_def : ∑ a : Fin (2 ^ n) × Fin (2 ^ n),
        (L.cellProb n a).toReal * (2 * (r : ℝ) * Real.log 2 - finEnt ((L.cellLaw n a).map T_of)) =
        2 * (r : ℝ) * Real.log 2 - condFinEnt (L.μE.map (fun e => (L.sqMap n e, T_of e))) := by
      let ρAT := L.μE.map (fun e => (L.sqMap n e, T_of e))
      have _hP : IsProbabilityMeasure ρAT :=
        ⟨by rw [Measure.map_apply ((L.measurable_sqMap n).prodMk hmT) MeasurableSet.univ]; exact measure_univ⟩
      have hfst : ∀ a, ρAT.fst {a} = L.cellProb n a := fun a => by
        rw [Measure.fst, Measure.map_map measurable_fst ((L.measurable_sqMap n).prodMk hmT),
          L.cellProb_eq n a]
        change (L.μE.map (L.sqMap n)) {a} = _
        exact Measure.map_apply (L.measurable_sqMap n) (measurableSet_singleton a)
      have hca : ∀ a, L.cellProb n a ≠ 0 → condAtom (measSwap ρAT) a = (L.cellLaw n a).map T_of := fun a ha => by
        have hsw : (measSwap ρAT).snd {a} = L.cellProb n a := by rw [snd_measSwap, hfst a]
        ext s hs
        unfold condAtom; rw [hsw, ite_eq_right_iff.mpr (fun h => (ha h).elim), Measure.smul_apply, smul_eq_mul,
          Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs), measSwap,
          Measure.map_apply measurable_swap ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton a))),
          Measure.map_apply ((L.measurable_sqMap n).prodMk hmT)
            (measurable_swap ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton a)))),
          Measure.map_apply hmT hs, L.cellLaw_apply n a ha (hmT hs)]
        congr 2; ext e; simp [and_comm]
      rw [condFinEnt_eq_sum_condAtom]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, L.sum_cellProb_toReal, one_mul]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [hfst a]
      by_cases ha : L.cellProb n a = 0
      · simp [ha]
      · rw [hca a ha]
    have hsum_sqrt : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (L.cellProb n a).toReal *
        Real.sqrt ((L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) ∨
          nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) }).toReal ≤
        Real.sqrt (L.nearGridProb n r) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
        (fun a => Real.sqrt (L.cellProb n a).toReal)
        (fun a => Real.sqrt (L.cellProb n a).toReal *
          Real.sqrt ((L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) ∨
            nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) }).toReal)
      have hlhs : ∑ a, Real.sqrt (L.cellProb n a).toReal *
          (Real.sqrt (L.cellProb n a).toReal *
            Real.sqrt ((L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) ∨
              nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) }).toReal) =
          ∑ a, (L.cellProb n a).toReal *
            Real.sqrt ((L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) ∨
              nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) }).toReal :=
        Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
      have hr1 : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (Real.sqrt (L.cellProb n a).toReal) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact L.sum_cellProb_toReal n
      have hr2 : ∑ a : Fin (2 ^ n) × Fin (2 ^ n),
          (Real.sqrt (L.cellProb n a).toReal *
            Real.sqrt ((L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) ∨
              nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) }).toReal) ^ 2 = L.nearGridProb n r := by
        simp_rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
        have hne_mul : ∀ a : Fin (2 ^ n) × Fin (2 ^ n),
            L.cellProb n a * (L.cellLaw n a) { e | nearGrid r (3 * L.ζ) (dyadicRescale n (L.u e)) ∨
              nearGrid r (3 * L.ζ) (dyadicRescale n (L.v e)) } ≠ ⊤ :=
          fun _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        dsimp only [DyadicLawData.nearGridProb]
        rw [L.law_of_total_prob n hbad_meas, ENNReal.toReal_sum (fun a _ => hne_mul a)]
        exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul.symm
      rw [hlhs, hr1, hr2, Real.sqrt_one, one_mul] at hcs; exact hcs
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    rw [hsum_J, hsum_Jnr, hsum_def] at hsum
    have hcoeff_nn : 0 ≤ 2 * (m : ℝ) * (3 + (r : ℝ) * Real.log 2) +
        (3 + 2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) * (m : ℝ) := by positivity
    have hsq_m := mul_le_mul_of_nonneg_left hsum_sqrt hcoeff_nn
    unfold DyadicLawData.depthDigitDef; linarith
  have htot := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
  have htel : ∑ n ∈ Finset.range (L.K + 1 - r), (J n - J (n + r)) ≤
      (r : ℝ) * (m : ℝ) ^ 2 * ((mutInfo (L.μE.map (fun e => (L.R_of e, L.C_of e)))).toReal +
        2 * (r : ℝ) * Real.log 2) := by
    refine (telescope_step_lag_le hJ_nn r (L.K + 1 - r)).trans ?_
    have hJ_le : ∀ n < r, J n ≤ (m : ℝ) ^ 2 * ((mutInfo (L.μE.map (fun e => (L.R_of e, L.C_of e)))).toReal +
        2 * (r : ℝ) * Real.log 2) := fun n hnr => by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m))
        (ENNReal.add_ne_top.mpr ⟨hmut_fin, ENNReal.ofReal_ne_top⟩)) (L.cellDepthCost_le m n)
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
        ENNReal.toReal_add hmut_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have hnrR : (n : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hnr.le
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    calc ∑ n ∈ Finset.range (min r (L.K + 1 - r)), J n
        ≤ ∑ _n ∈ Finset.range (min r (L.K + 1 - r)),
            (m : ℝ) ^ 2 * ((mutInfo (L.μE.map (fun e => (L.R_of e, L.C_of e)))).toReal +
              2 * (r : ℝ) * Real.log 2) :=
          Finset.sum_le_sum fun n hn => hJ_le n (lt_of_lt_of_le (Finset.mem_range.mp hn) (min_le_left _ _))
      _ = ((min r (L.K + 1 - r) : ℕ) : ℝ) * ((m : ℝ) ^ 2 *
            ((mutInfo (L.μE.map (fun e => (L.R_of e, L.C_of e)))).toReal + 2 * (r : ℝ) * Real.log 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (r : ℝ) * ((m : ℝ) ^ 2 *
            ((mutInfo (L.μE.map (fun e => (L.R_of e, L.C_of e)))).toReal + 2 * (r : ℝ) * Real.log 2)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)
      _ = (r : ℝ) * (m : ℝ) ^ 2 * ((mutInfo (L.μE.map (fun e => (L.R_of e, L.C_of e)))).toReal +
            2 * (r : ℝ) * Real.log 2) := by ring
  have hKinv : ∑ _n ∈ Finset.range (L.K + 1 - r), (L.K : ℝ)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hle : ((L.K + 1 - r : ℕ) : ℝ) ≤ (L.K : ℝ) := Nat.cast_le.mpr (by omega)
    have hKpos : (0 : ℝ) < (L.K : ℝ) := Nat.cast_pos.mpr L.hK
    calc ((L.K + 1 - r : ℕ) : ℝ) * (L.K : ℝ)⁻¹ ≤ (L.K : ℝ) * (L.K : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hKpos.le)
      _ = 1 := mul_inv_cancel₀ hKpos.ne'
  have huv_ae : ∀ᵐ e ∂L.μE, L.u e ∈ Icc (0 : ℝ) 1 ∧ L.v e ∈ Icc (0 : ℝ) 1 :=
    L.hSfull_ae.mono fun e he => L.huv_mem e he
  have hsub : ∑ n ∈ Finset.range (L.K + 1 - r),
      (2 * (r : ℝ) * Real.log 2 -
        condFinEnt (L.μE.map (fun e => (L.sqMap n e,
          (dyadicSubDigits n r (L.u e), dyadicSubDigits n r (L.v e)))))) ≤
      (r : ℝ) * (2 * (L.K : ℝ) * Real.log 2 - finEnt (L.μE.map (L.sqMap L.K))) :=
    sum_subDigitDeficiency_le L.μE L.hu L.hv huv_ae r L.K
  have hsub_m := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
  linarith

end

end SmallParameterStandardMap.TwoPeak.R18
