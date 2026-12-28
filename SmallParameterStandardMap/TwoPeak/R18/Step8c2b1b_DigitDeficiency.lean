module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c2a2_BLAndSymm
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

/-!
# `R18` Step 8c2b1b: Finite Entropy Chain Rule, Sub-Digit Deficiency & Near-Grid Bounds

Proves the per-law digit-entropy and grid-endpoint estimates for `R13` Part 2 (`e15894a278915635`, L69–86):
1. `finEnt_prod_eq_add_condFinEnt`: `H(X, Y) = H(X) + H(Y | X)` for finite `(α, γ)`.
2. `sum_subDigitDeficiency_le`: `∑_{n + r ≤ K} Δ_{n, r} ≤ r * (2 K log 2 - H(A_K))`.
3. `nearGrid`, `measurableSet_nearGrid`, `dyadicCell_eq_of_not_nearGrid`: perturbations of size
   `≤ 2 ζ` outside `nearGrid r (3 ζ)` preserve depth-`r` dyadic cells.
4. `nearGrid_prob_le_of_subDigitDeficiency`: for `3 ζ < 2^{-(r+s)}`, the grid-endpoint probability
   `p_n` satisfies `p_n ≤ 4 (2^r + 1) 2^{-(r+s)} + √(Δ_{n, r+s} / 2)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- **Finite entropy chain rule**: for any joint probability law `ρ` on finite `α × γ`,
`H(X, Y) = H(X) + H(Y | X)`. -/
lemma finEnt_prod_eq_add_condFinEnt {α γ : Type*} [Fintype α] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass γ]
    (ρ : Measure (α × γ)) [IsProbabilityMeasure ρ] :
    finEnt ρ = finEnt ρ.fst + condFinEnt ρ := by
  rw [condFinEnt_eq_sum_condAtom]
  unfold finEnt
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : α,
      ∑ y : γ, -(ρ {(x, y)}).toReal * Real.log (ρ {(x, y)}).toReal =
        -(ρ.fst {x}).toReal * Real.log (ρ.fst {x}).toReal +
          (ρ.fst {x}).toReal * (∑ y : γ, -(condAtom (measSwap ρ) x {y}).toReal *
            Real.log (condAtom (measSwap ρ) x {y}).toReal) := fun x => by
    by_cases hx : ρ.fst {x} = 0
    · have h0 : ∀ y : γ, ρ {(x, y)} = 0 := fun y => by
        refine le_antisymm ?_ zero_le
        calc ρ {(x, y)} ≤ ρ (Prod.fst ⁻¹' {x}) := measure_mono (fun p hp => by
              simp only [mem_singleton_iff] at hp; subst hp; rfl)
          _ = ρ.fst {x} := (Measure.fst_apply (measurableSet_singleton x)).symm
          _ = 0 := hx
      simp [hx, h0]
    · have hpx_pos : 0 < (ρ.fst {x}).toReal := ENNReal.toReal_pos hx (measure_ne_top _ _)
      have hcond_eq : ∀ y : γ, (ρ {(x, y)}).toReal =
          (ρ.fst {x}).toReal * (condAtom (measSwap ρ) x {y}).toReal := fun y => by
        have hsw : (measSwap ρ).snd {x} = ρ.fst {x} := by rw [snd_measSwap]
        unfold condAtom; rw [hsw, ite_eq_right_iff.mpr (fun h => (hx h).elim), Measure.smul_apply, smul_eq_mul,
          Measure.fst_apply (measurableSet_singleton y), Measure.restrict_apply (measurable_fst (measurableSet_singleton y))]
        have hset : (measSwap ρ) (Prod.fst ⁻¹' {y} ∩ univ ×ˢ {x}) = ρ {(x, y)} := by
          rw [measSwap, Measure.map_apply measurable_swap ((measurable_fst (measurableSet_singleton y)).inter
            (MeasurableSet.univ.prod (measurableSet_singleton x)))]
          congr 1; ext ⟨a, b⟩; simp [and_comm]
        rw [hset, ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
          mul_inv_cancel₀ hpx_pos.ne', one_mul]
      have hsum_c : ∑ y : γ, (condAtom (measSwap ρ) x {y}).toReal = 1 := by
        have _hP := isProbabilityMeasure_condAtom (measSwap ρ) x
        have h1 : ∑ y : γ, condAtom (measSwap ρ) x {y} = 1 := by
          rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
            (fun a _ => measurableSet_singleton a)]
          have hu : (⋃ y ∈ (Finset.univ : Finset γ), ({y} : Set γ)) = univ := by ext b; simp
          rw [hu, measure_univ]
        rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
      have hlog_split : ∀ y : γ, -(ρ {(x, y)}).toReal * Real.log (ρ {(x, y)}).toReal =
          -(ρ.fst {x}).toReal * (condAtom (measSwap ρ) x {y}).toReal * Real.log (ρ.fst {x}).toReal +
            (ρ.fst {x}).toReal * (-(condAtom (measSwap ρ) x {y}).toReal *
              Real.log (condAtom (measSwap ρ) x {y}).toReal) := fun y => by
        rw [hcond_eq y]
        by_cases hc0 : (condAtom (measSwap ρ) x {y}).toReal = 0
        · simp [hc0]
        · have hcpos : 0 < (condAtom (measSwap ρ) x {y}).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc0)
          rw [Real.log_mul hpx_pos.ne' hcpos.ne']; ring
      simp_rw [hlog_split, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hfirst : ∑ y : γ, -(ρ.fst {x}).toReal * (condAtom (measSwap ρ) x {y}).toReal *
          Real.log (ρ.fst {x}).toReal = -(ρ.fst {x}).toReal * Real.log (ρ.fst {x}).toReal := by
        have hrew : ∀ y : γ, -(ρ.fst {x}).toReal * (condAtom (measSwap ρ) x {y}).toReal *
            Real.log (ρ.fst {x}).toReal = (condAtom (measSwap ρ) x {y}).toReal *
              (-(ρ.fst {x}).toReal * Real.log (ρ.fst {x}).toReal) := fun y => by ring
        simp_rw [hrew, ← Finset.sum_mul, hsum_c, one_mul]
      rw [hfirst]
  simp_rw [hterm, Finset.sum_add_distrib]

/-- **Depth-`r` sub-digit deficiency sum bound (`R13` L73–74)**:
`∑_{n + r ≤ K} (2 r log 2 - H(T_{n,r} | A_n)) ≤ r * (2 K log 2 - H(A_K))`. -/
lemma sum_subDigitDeficiency_le {E : Type*} [MeasurableSpace E] (μE : Measure E)
    [IsProbabilityMeasure μE] {u v : E → ℝ} (hu : Measurable u) (hv : Measurable v)
    (huv_mem : ∀ᵐ e ∂μE, u e ∈ Icc (0 : ℝ) 1 ∧ v e ∈ Icc (0 : ℝ) 1) (r K : ℕ) :
    ∑ n ∈ Finset.range (K + 1 - r),
      (2 * (r : ℝ) * Real.log 2 -
        condFinEnt (μE.map (fun e => (dyadicSq n (u e, v e),
          (dyadicSubDigits n r (u e), dyadicSubDigits n r (v e)))))) ≤
      (r : ℝ) * (2 * (K : ℝ) * Real.log 2 - finEnt (μE.map (fun e => dyadicSq K (u e, v e)))) := by
  let A : ∀ k : ℕ, E → Fin (2 ^ k) × Fin (2 ^ k) := fun k e => dyadicSq k (u e, v e)
  have hmA : ∀ k, Measurable (A k) := fun k =>
    ((measurable_dyadicCell k).comp hu).prodMk ((measurable_dyadicCell k).comp hv)
  let D : ℕ → ℝ := fun k => 2 * (k : ℝ) * Real.log 2 - finEnt (μE.map (A k))
  have hcond_eq : ∀ n d : ℕ,
      condFinEnt (μE.map (fun e => (A n e, (dyadicSubDigits n d (u e), dyadicSubDigits n d (v e))))) =
        finEnt (μE.map (A (n + d))) - finEnt (μE.map (A n)) := fun n d => by
    have hmT : Measurable fun e => (dyadicSubDigits n d (u e), dyadicSubDigits n d (v e)) :=
      ((measurable_dyadicCell d).comp ((measurable_dyadicRescale n).comp hu)).prodMk
        ((measurable_dyadicCell d).comp ((measurable_dyadicRescale n).comp hv))
    let ρ := μE.map (fun e => (A n e, (dyadicSubDigits n d (u e), dyadicSubDigits n d (v e))))
    have _hρP : IsProbabilityMeasure ρ :=
      ⟨by rw [Measure.map_apply ((hmA n).prodMk hmT) MeasurableSet.univ]; exact measure_univ⟩
    have hchain := finEnt_prod_eq_add_condFinEnt ρ
    have hfst : ρ.fst = μE.map (A n) := by
      rw [Measure.fst, Measure.map_map measurable_fst ((hmA n).prodMk hmT)]; rfl
    let e_pair : ((Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ d) × Fin (2 ^ d))) ≃
        (Fin (2 ^ (n + d)) × Fin (2 ^ (n + d))) :=
      { toFun := fun p => (dyadicCellAddEquiv n d (p.1.1, p.2.1), dyadicCellAddEquiv n d (p.1.2, p.2.2))
        invFun := fun q => ((((dyadicCellAddEquiv n d).symm q.1).1, ((dyadicCellAddEquiv n d).symm q.2).1),
                            (((dyadicCellAddEquiv n d).symm q.1).2, ((dyadicCellAddEquiv n d).symm q.2).2))
        left_inv := fun ⟨⟨a, b⟩, ⟨c, g⟩⟩ => by simp
        right_inv := fun ⟨p, q⟩ => by simp }
    have hmap_eq : ρ.map e_pair = μE.map (A (n + d)) := by
      rw [Measure.map_map (measurable_of_countable e_pair) ((hmA n).prodMk hmT)]
      refine Measure.map_congr ?_
      filter_upwards [huv_mem] with x ⟨hux, hvx⟩
      exact Prod.ext (dyadicCell_add_eq (n := n) (r := d) hux) (dyadicCell_add_eq (n := n) (r := d) hvx)
    have hent_eq : finEnt ρ = finEnt (μE.map (A (n + d))) := by
      rw [← hmap_eq]; exact (finEnt_map_equiv ρ e_pair).symm
    rw [hent_eq, hfst] at hchain; linarith
  have hD_step : ∀ k : ℕ, 0 ≤ D (k + 1) - D k := fun k => by
    have h1 := hcond_eq k 1
    have h2 : condFinEnt (μE.map (fun e => (A k e, (dyadicSubDigits k 1 (u e), dyadicSubDigits k 1 (v e))))) ≤
        2 * Real.log 2 := by
      let ρ := μE.map (fun e => (A k e, (dyadicSubDigits k 1 (u e), dyadicSubDigits k 1 (v e))))
      have hmT : Measurable fun e => (dyadicSubDigits k 1 (u e), dyadicSubDigits k 1 (v e)) :=
        ((measurable_dyadicCell 1).comp ((measurable_dyadicRescale k).comp hu)).prodMk
          ((measurable_dyadicCell 1).comp ((measurable_dyadicRescale k).comp hv))
      have _hρP : IsProbabilityMeasure ρ :=
        ⟨by rw [Measure.map_apply ((hmA k).prodMk hmT) MeasurableSet.univ]; exact measure_univ⟩
      refine (condFinEnt_le_finEnt ρ).trans ((finEnt_le_log_card ρ.snd).trans (le_of_eq ?_))
      have hcard : (Fintype.card (Fin (2 ^ 1) × Fin (2 ^ 1)) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hcard, Real.log_pow]; norm_num
    dsimp only [D]; push_cast; linarith
  have hD0 : D 0 = 0 := by
    have hle : finEnt (μE.map (A 0)) ≤ Real.log (Fintype.card (Fin (2 ^ 0) × Fin (2 ^ 0)) : ℝ) := by
      have _hP : IsProbabilityMeasure (μE.map (A 0)) :=
        ⟨by rw [Measure.map_apply (hmA 0) MeasurableSet.univ]; exact measure_univ⟩
      exact finEnt_le_log_card _
    have hnn : 0 ≤ finEnt (μE.map (A 0)) := finEnt_nonneg _
    have hlog1 : Real.log (Fintype.card (Fin (2 ^ 0) × Fin (2 ^ 0)) : ℝ) = 0 := by simp
    dsimp only [D]; push_cast; linarith
  have hterm_eq : ∀ n : ℕ, 2 * (r : ℝ) * Real.log 2 -
      condFinEnt (μE.map (fun e => (A n e, (dyadicSubDigits n r (u e), dyadicSubDigits n r (v e))))) =
      ∑ j ∈ Finset.range r, (D (n + j + 1) - D (n + j)) := fun n => by
    rw [hcond_eq n r]
    have htel : ∑ j ∈ Finset.range r, (D (n + j + 1) - D (n + j)) = D (n + r) - D n := by
      have h1 := Finset.sum_range_sub (fun j => D (n + j)) r
      rw [add_zero] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_assoc]
    rw [htel]; dsimp only [D]; push_cast; ring
  have hsum_eq : ∑ n ∈ Finset.range (K + 1 - r),
      (2 * (r : ℝ) * Real.log 2 -
        condFinEnt (μE.map (fun e => (dyadicSq n (u e, v e),
          (dyadicSubDigits n r (u e), dyadicSubDigits n r (v e)))))) =
      ∑ n ∈ Finset.range (K + 1 - r), ∑ j ∈ Finset.range r, (D (n + j + 1) - D (n + j)) :=
    Finset.sum_congr rfl fun n _ => hterm_eq n
  rw [hsum_eq, Finset.sum_comm]
  calc ∑ j ∈ Finset.range r, ∑ n ∈ Finset.range (K + 1 - r), (D (n + j + 1) - D (n + j))
      ≤ ∑ _j ∈ Finset.range r, ∑ t ∈ Finset.range K, (D (t + 1) - D t) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_lt : j < r := Finset.mem_range.mp hj
        let S : Finset ℕ := (Finset.range (K + 1 - r)).image (fun n => n + j)
        have hsub : S ⊆ Finset.range K := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨n, hn, rfl⟩
          rw [Finset.mem_range] at hn ⊢; omega
        have heq : ∑ n ∈ Finset.range (K + 1 - r), (D (n + j + 1) - D (n + j)) =
            ∑ t ∈ S, (D (t + 1) - D t) := by
          rw [Finset.sum_image (fun a _ b _ hab => by omega)]
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hD_step t)
    _ = (r : ℝ) * D K := by
        have htel : ∑ t ∈ Finset.range K, (D (t + 1) - D t) = D K - D 0 :=
          Finset.sum_range_sub D K
        rw [htel, hD0, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Distance-`δ` neighborhood of the depth-`r` dyadic grid endpoints `{k / 2^r : 0 ≤ k ≤ 2^r}`
(`R13` L78). -/
def nearGrid (r : ℕ) (δ x : ℝ) : Prop :=
  ∃ k ∈ Finset.range (2 ^ r + 1), |x - (k : ℝ) / (2 : ℝ) ^ r| ≤ δ

lemma measurableSet_nearGrid (r : ℕ) (δ : ℝ) : MeasurableSet { x : ℝ | nearGrid r δ x } := by
  have heq : { x : ℝ | nearGrid r δ x } =
      ⋃ k ∈ Finset.range (2 ^ r + 1), { x : ℝ | |x - (k : ℝ) / (2 : ℝ) ^ r| ≤ δ } := by
    ext x; simp [nearGrid]
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k _ => ?_
  exact measurableSet_le ((measurable_id.sub measurable_const).abs) measurable_const

/-- Outside `nearGrid r (3 * ζ)`, any perturbation of size `≤ 2 * ζ` preserves `dyadicCell r`
(`R13` L85). Works for all `ζ ≥ 0`, including `ζ = 0`. -/
lemma dyadicCell_eq_of_not_nearGrid {r : ℕ} {ζ x y : ℝ} (hζ : 0 ≤ ζ)
    (hx : x ∈ Icc (0 : ℝ) 1) (hnot : ¬ nearGrid r (3 * ζ) x) (hxy : |x - y| ≤ 2 * ζ) :
    dyadicCell r y = dyadicCell r x := by
  rcases eq_or_lt_of_le hζ with rfl | hζ_pos
  · have hxy0 : x = y := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using hxy) (abs_nonneg _)))
    rw [hxy0]
  · set c := dyadicCell r x
    have hres := dyadicRescale_mem_Icc (n := r) hx
    unfold dyadicRescale at hres
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hx_lo : (c.val : ℝ) / (2 : ℝ) ^ r ≤ x := by rw [div_le_iff₀ h2pos]; linarith [hres.1]
    have hx_hi : x ≤ ((c.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r := by
      rw [le_div_iff₀ h2pos]; push_cast; linarith [hres.2]
    have hc_mem : c.val ∈ Finset.range (2 ^ r + 1) := Finset.mem_range.mpr (by omega)
    have hc1_mem : c.val + 1 ∈ Finset.range (2 ^ r + 1) := Finset.mem_range.mpr (by omega)
    have hgt1 : 3 * ζ < |x - (c.val : ℝ) / (2 : ℝ) ^ r| :=
      lt_of_not_ge fun hle => hnot ⟨c.val, hc_mem, hle⟩
    have hgt2 : 3 * ζ < |x - ((c.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r| :=
      lt_of_not_ge fun hle => hnot ⟨c.val + 1, hc1_mem, hle⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hx_lo)] at hgt1
    rw [abs_of_nonpos (sub_nonpos.mpr hx_hi), neg_sub] at hgt2
    have hy_lo : (c.val : ℝ) / (2 : ℝ) ^ r < y := by
      have := (abs_le.mp hxy).2; linarith
    have hy_hi : y < ((c.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r := by
      have := (abs_le.mp hxy).1; linarith
    ext; simp only [dyadicCell]
    have hfl : ⌊(2 : ℝ) ^ r * y⌋ = (c.val : ℤ) := by
      rw [Int.floor_eq_iff]; constructor
      · have := (div_lt_iff₀ h2pos).mp hy_lo; push_cast; linarith
      · have := (lt_div_iff₀ h2pos).mp hy_hi; push_cast at this ⊢; linarith
    rw [hfl, Int.toNat_natCast, min_eq_right (by omega : c.val ≤ 2 ^ r - 1)]

/-- **Grid-endpoint probability bound (`R13` L78)**:
Whenever `3 * ζ < 2^{-(r + s)}`, the probability that either depth-`n` rescaled coordinate lies in
`nearGrid r (3 * ζ)` is bounded by `4 * (2^r + 1) * 2^{-(r+s)} + √(Δ_{n, r+s} / 2)`. -/
lemma nearGrid_prob_le_of_subDigitDeficiency {E : Type*} [MeasurableSpace E] (μE : Measure E)
    [IsProbabilityMeasure μE] {u v : E → ℝ} (hu : Measurable u) (hv : Measurable v)
    (huv_mem : ∀ᵐ e ∂μE, u e ∈ Icc (0 : ℝ) 1 ∧ v e ∈ Icc (0 : ℝ) 1)
    {n r s : ℕ} {ζ : ℝ} (h3ζ : 3 * ζ < (2 : ℝ) ^ (-((r + s : ℕ) : ℤ))) :
    (μE { e | nearGrid r (3 * ζ) (dyadicRescale n (u e)) ∨
        nearGrid r (3 * ζ) (dyadicRescale n (v e)) }).toReal ≤
      4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) +
        Real.sqrt ((2 * ((r + s : ℕ) : ℝ) * Real.log 2 -
          condFinEnt (μE.map (fun e => (dyadicSq n (u e, v e),
            (dyadicSubDigits n (r + s) (u e), dyadicSubDigits n (r + s) (v e)))))) / 2) := by
  let d := r + s
  let B1 : Finset (Fin (2 ^ d)) :=
    (Finset.range (2 ^ r + 1)).biUnion fun k =>
      (Finset.univ.filter fun c : Fin (2 ^ d) => c.val = k * 2 ^ s) ∪
      (Finset.univ.filter fun c : Fin (2 ^ d) => c.val + 1 = k * 2 ^ s)
  have hB1_card : B1.card ≤ 2 * (2 ^ r + 1) := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ k ∈ Finset.range (2 ^ r + 1),
          ((Finset.univ.filter fun c : Fin (2 ^ d) => c.val = k * 2 ^ s) ∪
            (Finset.univ.filter fun c : Fin (2 ^ d) => c.val + 1 = k * 2 ^ s)).card
        ≤ ∑ _k ∈ Finset.range (2 ^ r + 1), 2 := by
          refine Finset.sum_le_sum fun k _ => (Finset.card_union_le _ _).trans ?_
          have h1 : (Finset.univ.filter fun c : Fin (2 ^ d) => c.val = k * 2 ^ s).card ≤ 1 :=
            Finset.card_le_one.mpr fun a ha b hb => Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          have h2 : (Finset.univ.filter fun c : Fin (2 ^ d) => c.val + 1 = k * 2 ^ s).card ≤ 1 :=
            Finset.card_le_one.mpr fun a ha b hb => Fin.ext (by
              have := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm; omega)
          omega
      _ = 2 * (2 ^ r + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  have h1d : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → nearGrid r (3 * ζ) x → dyadicCell d x ∈ B1 := fun x hx ⟨k, hk, hdist⟩ => by
    refine Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
    have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have h3ζ' : 3 * ζ < ((2 : ℝ) ^ d)⁻¹ := by rw [← zpow_natCast, ← zpow_neg]; exact h3ζ
    let m := k * 2 ^ s
    have hmul : |(2 : ℝ) ^ d * x - (m : ℝ)| < 1 := by
      have heq : (2 : ℝ) ^ d * x - (m : ℝ) = (2 : ℝ) ^ d * (x - (k : ℝ) / (2 : ℝ) ^ r) := by
        simp only [m, d, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
        field_simp [h2r.ne']
      rw [heq, abs_mul, abs_of_pos h2d]
      calc (2 : ℝ) ^ d * |x - (k : ℝ) / (2 : ℝ) ^ r| ≤ (2 : ℝ) ^ d * (3 * ζ) :=
            mul_le_mul_of_nonneg_left hdist h2d.le
        _ < (2 : ℝ) ^ d * ((2 : ℝ) ^ d)⁻¹ := mul_lt_mul_of_pos_left h3ζ' h2d
        _ = 1 := mul_inv_cancel₀ h2d.ne'
    have hlo : (m : ℝ) - 1 < (2 : ℝ) ^ d * x := by linarith [(abs_lt.mp hmul).1]
    have hhi : (2 : ℝ) ^ d * x < (m : ℝ) + 1 := by linarith [(abs_lt.mp hmul).2]
    have hfl_ge : (m : ℤ) - 1 ≤ ⌊(2 : ℝ) ^ d * x⌋ := by
      refine Int.le_floor.mpr ?_; push_cast; linarith
    have hfl_lt : ⌊(2 : ℝ) ^ d * x⌋ < (m : ℤ) + 1 := by
      refine Int.floor_lt.mpr ?_; push_cast; linarith
    have hfl_nn : 0 ≤ ⌊(2 : ℝ) ^ d * x⌋ := Int.floor_nonneg.mpr (mul_nonneg h2d.le hx.1)
    have hk_le : k ≤ 2 ^ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmd : m ≤ 2 ^ d := by
      change k * 2 ^ s ≤ 2 ^ (r + s); rw [pow_add]; exact Nat.mul_le_mul_right _ hk_le
    have hval : (dyadicCell d x).val = min (2 ^ d - 1) ⌊(2 : ℝ) ^ d * x⌋.toNat := rfl
    have hfl_cases : ⌊(2 : ℝ) ^ d * x⌋.toNat = m ∨ ⌊(2 : ℝ) ^ d * x⌋.toNat + 1 = m := by omega
    rcases hfl_cases with hEq | hPred
    · by_cases htop : m = 2 ^ d
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hval, hEq, htop, min_eq_left (by omega)]; have := Nat.two_pow_pos d; omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hval, hEq, min_eq_right (by omega)]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hval, min_eq_right (by omega)]; exact hPred⟩)
  let B2 : Finset (Fin (2 ^ d) × Fin (2 ^ d)) := Finset.univ.filter fun p => p.1 ∈ B1 ∨ p.2 ∈ B1
  have hB2_card : (B2.card : ℝ) / ((2 ^ d : ℝ) * (2 ^ d : ℝ)) ≤ 4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℤ)) := by
    have hsub : B2 ⊆ B1 ×ˢ (Finset.univ : Finset (Fin (2 ^ d))) ∪ (Finset.univ : Finset (Fin (2 ^ d))) ×ˢ B1 := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, h2⟩)
    have hc : B2.card ≤ 4 * (2 ^ r + 1) * 2 ^ d := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      calc B1.card * 2 ^ d + 2 ^ d * B1.card = 2 * B1.card * 2 ^ d := by ring
        _ ≤ 2 * (2 * (2 ^ r + 1)) * 2 ^ d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB1_card)
        _ = 4 * (2 ^ r + 1) * 2 ^ d := by ring
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    rw [zpow_neg, zpow_natCast, div_le_iff₀ (mul_pos h2d h2d)]
    have hcR : (B2.card : ℝ) ≤ 4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ d := by exact_mod_cast hc
    have hrew : 4 * ((2 ^ r : ℝ) + 1) * ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ d * (2 : ℝ) ^ d) =
        4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ d := by field_simp [h2d.ne']
    linarith
  let A_of : E → Fin (2 ^ n) × Fin (2 ^ n) := fun e => dyadicSq n (u e, v e)
  let T_of : E → Fin (2 ^ d) × Fin (2 ^ d) := fun e => (dyadicSubDigits n d (u e), dyadicSubDigits n d (v e))
  have hmA : Measurable A_of := ((measurable_dyadicCell n).comp hu).prodMk ((measurable_dyadicCell n).comp hv)
  have hmT : Measurable T_of :=
    ((measurable_dyadicCell d).comp ((measurable_dyadicRescale n).comp hu)).prodMk
      ((measurable_dyadicCell d).comp ((measurable_dyadicRescale n).comp hv))
  let ρ := μE.map (fun e => (A_of e, T_of e))
  have _hρP : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply (hmA.prodMk hmT) MeasurableSet.univ]; exact measure_univ⟩
  have _hCA : ∀ a, IsProbabilityMeasure (condAtom (measSwap ρ) a) := isProbabilityMeasure_condAtom (measSwap ρ)
  have hprob_le : (μE { e | nearGrid r (3 * ζ) (dyadicRescale n (u e)) ∨
      nearGrid r (3 * ζ) (dyadicRescale n (v e)) }).toReal ≤ (ρ.snd (B2 : Set _)).toReal := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have hρ_snd : ρ.snd = μE.map T_of := by
      rw [Measure.snd, Measure.map_map measurable_snd (hmA.prodMk hmT)]; rfl
    rw [hρ_snd, Measure.map_apply hmT (Finset.measurableSet B2)]
    refine measure_mono_ae ?_
    filter_upwards [huv_mem] with e ⟨hue, hve⟩ hng
    simp only [mem_preimage, Finset.mem_coe, B2, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hng with h1 | h2
    · exact Or.inl (h1d _ (dyadicRescale_mem_Icc hue) h1)
    · exact Or.inr (h1d _ (dyadicRescale_mem_Icc hve) h2)
  have hcard_T : (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ) = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
    simp [Fintype.card_prod]
  have hcard_log : Real.log (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ) = 2 * (d : ℝ) * Real.log 2 := by
    rw [hcard_T, ← sq, Real.log_pow, Real.log_pow]; ring
  have hcond_bound : ∀ a : Fin (2 ^ n) × Fin (2 ^ n),
      (condAtom (measSwap ρ) a (B2 : Set _)).toReal ≤
        (B2.card : ℝ) / ((2 ^ d : ℝ) * (2 ^ d : ℝ)) +
          Real.sqrt ((2 * (d : ℝ) * Real.log 2 - finEnt (condAtom (measSwap ρ) a)) / 2) := fun a => by
    set μa := condAtom (measSwap ρ) a
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h_p_sum : ∑ t : Fin (2 ^ d) × Fin (2 ^ d), (μa {t}).toReal = 1 := by
      have h1 : ∑ t : Fin (2 ^ d) × Fin (2 ^ d), μa {t} = 1 := by
        rw [← measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
          (fun x _ => measurableSet_singleton x)]
        have hu' : (⋃ t ∈ (Finset.univ : Finset (Fin (2 ^ d) × Fin (2 ^ d))), ({t} : Set _)) = univ := by ext y; simp
        rw [hu', measure_univ]
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
    have h_q_sum : ∑ _t : Fin (2 ^ d) × Fin (2 ^ d),
        (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    have hpinsk := finite_pinsker_ineq (fun t => (μa {t}).toReal)
      (fun _ => (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ)⁻¹)
      (fun _ => ENNReal.toReal_nonneg) (fun _ => inv_pos.mpr hcard_pos) h_p_sum h_q_sum
    rw [← finEnt_deficiency_eq_finKL μa, hcard_log] at hpinsk
    have hB2_eq : (μa (B2 : Set _)).toReal = ∑ t ∈ B2, (μa {t}).toReal := by
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
        ← measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
          (fun x _ => measurableSet_singleton x)]
      congr 2; ext t; simp
    have hdiff_le : (μa (B2 : Set _)).toReal - (B2.card : ℝ) / ((2 ^ d : ℝ) * (2 ^ d : ℝ)) ≤
        (∑ t : Fin (2 ^ d) × Fin (2 ^ d), |(μa {t}).toReal - (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ)⁻¹|) / 2 := by
      have h1 : (μa (B2 : Set _)).toReal - (B2.card : ℝ) / ((2 ^ d : ℝ) * (2 ^ d : ℝ)) =
          ∑ t ∈ B2, ((μa {t}).toReal - (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ)⁻¹) := by
        rw [hB2_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_T, div_eq_mul_inv]
      have h2 : -((μa (B2 : Set _)).toReal - (B2.card : ℝ) / ((2 ^ d : ℝ) * (2 ^ d : ℝ))) =
          ∑ t ∈ B2ᶜ, ((μa {t}).toReal - (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ)⁻¹) := by
        have htot : ∑ t : Fin (2 ^ d) × Fin (2 ^ d),
            ((μa {t}).toReal - (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ)⁻¹) = 0 := by
          rw [Finset.sum_sub_distrib, h_p_sum, h_q_sum, sub_self]
        have hsp := Finset.sum_add_sum_compl B2 (fun t => (μa {t}).toReal - (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ)⁻¹)
        linarith
      have ha1 : (μa (B2 : Set _)).toReal - (B2.card : ℝ) / ((2 ^ d : ℝ) * (2 ^ d : ℝ)) ≤
          ∑ t ∈ B2, |(μa {t}).toReal - (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ)⁻¹| := by
        rw [h1]; exact Finset.sum_le_sum fun t _ => le_abs_self _
      have ha2 : (μa (B2 : Set _)).toReal - (B2.card : ℝ) / ((2 ^ d : ℝ) * (2 ^ d : ℝ)) ≤
          ∑ t ∈ B2ᶜ, |(μa {t}).toReal - (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ)⁻¹| := by
        have : (μa (B2 : Set _)).toReal - (B2.card : ℝ) / ((2 ^ d : ℝ) * (2 ^ d : ℝ)) =
            ∑ t ∈ B2ᶜ, -((μa {t}).toReal - (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ)⁻¹) := by
          rw [Finset.sum_neg_distrib, ← h2, neg_neg]
        rw [this]; exact Finset.sum_le_sum fun t _ => neg_le_abs _
      have hsp_abs := Finset.sum_add_sum_compl B2 (fun t => |(μa {t}).toReal - (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ)⁻¹|)
      linarith
    linarith
  have hlaw_tot : (ρ.snd (B2 : Set _)).toReal =
      ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (ρ.fst {a}).toReal * (condAtom (measSwap ρ) a (B2 : Set _)).toReal := by
    have hsum : ρ.snd (B2 : Set _) = ∑ a : Fin (2 ^ n) × Fin (2 ^ n), ρ.fst {a} * condAtom (measSwap ρ) a (B2 : Set _) := by
      have h1 : ∀ a, ρ.fst {a} * condAtom (measSwap ρ) a (B2 : Set _) = ρ ({a} ×ˢ (B2 : Set _)) := fun a => by
        have hsw : (measSwap ρ).snd {a} = ρ.fst {a} := by rw [snd_measSwap]
        by_cases ha : ρ.fst {a} = 0
        · rw [ha, zero_mul]
          refine (le_antisymm ?_ zero_le).symm
          calc ρ ({a} ×ˢ (B2 : Set _)) ≤ ρ (Prod.fst ⁻¹' {a}) := measure_mono (fun p hp => hp.1)
            _ = ρ.fst {a} := (Measure.fst_apply (measurableSet_singleton a)).symm
            _ = 0 := ha
        · unfold condAtom; rw [hsw, ite_eq_right_iff.mpr (fun h => (ha h).elim), Measure.smul_apply, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel ha (measure_ne_top _ _), one_mul,
            Measure.fst_apply (Finset.measurableSet B2),
            Measure.restrict_apply (measurable_fst (Finset.measurableSet B2)),
            measSwap, Measure.map_apply measurable_swap ((measurable_fst (Finset.measurableSet B2)).inter
              (MeasurableSet.univ.prod (measurableSet_singleton a)))]
          congr 1; ext ⟨x, y⟩; simp [and_comm]
      simp_rw [h1]
      rw [← measure_biUnion_finset (f := fun a => ({a} : Set (Fin (2 ^ n) × Fin (2 ^ n))) ×ˢ (B2 : Set (Fin (2 ^ d) × Fin (2 ^ d))))
        (fun a _ b _ hab => Set.disjoint_left.mpr fun p hp1 hp2 => hab (hp1.1.symm.trans hp2.1))
        (fun a _ => (measurableSet_singleton a).prod (Finset.measurableSet B2))]
      rw [Measure.snd_apply (Finset.measurableSet B2)]
      congr 1; ext ⟨x, y⟩; simp
    rw [hsum, ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
  have hp_sum : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (ρ.fst {a}).toReal = 1 := by
    have h1 : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), ρ.fst {a} = 1 := by
      rw [← measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
        (fun x _ => measurableSet_singleton x)]
      have hu' : (⋃ a ∈ (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n))), ({a} : Set _)) = univ := by ext y; simp
      rw [hu', measure_univ]
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
  have hcs : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (ρ.fst {a}).toReal *
      Real.sqrt ((2 * (d : ℝ) * Real.log 2 - finEnt (condAtom (measSwap ρ) a)) / 2) ≤
      Real.sqrt ((2 * (d : ℝ) * Real.log 2 - condFinEnt ρ) / 2) := by
    have hdef_nn : ∀ a, 0 ≤ (2 * (d : ℝ) * Real.log 2 - finEnt (condAtom (measSwap ρ) a)) / 2 := fun a => by
      have := finEnt_le_log_card (condAtom (measSwap ρ) a)
      rw [hcard_log] at this; linarith
    have hcs1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
      (fun a => Real.sqrt (ρ.fst {a}).toReal)
      (fun a => Real.sqrt (ρ.fst {a}).toReal *
        Real.sqrt ((2 * (d : ℝ) * Real.log 2 - finEnt (condAtom (measSwap ρ) a)) / 2))
    have hlhs : ∑ a, Real.sqrt (ρ.fst {a}).toReal *
        (Real.sqrt (ρ.fst {a}).toReal *
          Real.sqrt ((2 * (d : ℝ) * Real.log 2 - finEnt (condAtom (measSwap ρ) a)) / 2)) =
        ∑ a, (ρ.fst {a}).toReal *
          Real.sqrt ((2 * (d : ℝ) * Real.log 2 - finEnt (condAtom (measSwap ρ) a)) / 2) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hrhs1 : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (Real.sqrt (ρ.fst {a}).toReal) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact hp_sum
    have hrhs2 : ∑ a : Fin (2 ^ n) × Fin (2 ^ n),
        (Real.sqrt (ρ.fst {a}).toReal *
          Real.sqrt ((2 * (d : ℝ) * Real.log 2 - finEnt (condAtom (measSwap ρ) a)) / 2)) ^ 2 =
        (2 * (d : ℝ) * Real.log 2 - condFinEnt ρ) / 2 := by
      simp_rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, fun a => Real.sq_sqrt (hdef_nn a)]
      rw [condFinEnt_eq_sum_condAtom]
      have hrew : ∀ a : Fin (2 ^ n) × Fin (2 ^ n),
          (ρ.fst {a}).toReal * ((2 * (d : ℝ) * Real.log 2 - finEnt (condAtom (measSwap ρ) a)) / 2) =
            ((ρ.fst {a}).toReal * (2 * (d : ℝ) * Real.log 2) -
              (ρ.fst {a}).toReal * finEnt (condAtom (measSwap ρ) a)) / 2 := fun a => by ring
      simp_rw [hrew, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    rw [hlhs, hrhs1, hrhs2, Real.sqrt_one, one_mul] at hcs1
    exact hcs1
  calc (μE { e | nearGrid r (3 * ζ) (dyadicRescale n (u e)) ∨
        nearGrid r (3 * ζ) (dyadicRescale n (v e)) }).toReal
      ≤ ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (ρ.fst {a}).toReal * (condAtom (measSwap ρ) a (B2 : Set _)).toReal :=
        hprob_le.trans (le_of_eq hlaw_tot)
    _ ≤ ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (ρ.fst {a}).toReal *
          ((B2.card : ℝ) / ((2 ^ d : ℝ) * (2 ^ d : ℝ)) +
            Real.sqrt ((2 * (d : ℝ) * Real.log 2 - finEnt (condAtom (measSwap ρ) a)) / 2)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hcond_bound a) ENNReal.toReal_nonneg
    _ = (B2.card : ℝ) / ((2 ^ d : ℝ) * (2 ^ d : ℝ)) +
          ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (ρ.fst {a}).toReal *
            Real.sqrt ((2 * (d : ℝ) * Real.log 2 - finEnt (condAtom (measSwap ρ) a)) / 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    _ ≤ 4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℤ)) +
          Real.sqrt ((2 * (d : ℝ) * Real.log 2 - condFinEnt ρ) / 2) :=
        add_le_add hB2_card hcs

end

end SmallParameterStandardMap.TwoPeak.R18
