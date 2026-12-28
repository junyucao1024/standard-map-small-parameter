module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c2b2c_PerLawDeficiency

@[expose] public section

/-!
# `R18` Step 8c2b2d: Complete Proof of `R13` (`e15894a278915635`) — Shared-Label Dyadic Rectangles

Completes `R13` Part 2 (`e15894a278915635`, L25–40):
1. `totalBLSum`, `totalDigitTVSum`.
2. `finset_weighted_digitTV_and_BL_le`: explicit finite-family quantitative bound in terms of
   `∑ w K`, `∑ w`, and `∑ w (I(R; C) + 2 K log 2 - H(A_K))`.
3. `r13_shared_label_dyadic_rectangles`: full asymptotic convergence theorem (`R13` L30–40)
   yielding simultaneous convergence in `d_BL` and in fixed-`r` digit total variation for all `r ≥ 1`
   with a single `r`-independent separately exchangeable array family.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology

noncomputable section

variable {E R C : Type*} [MeasurableSpace E] [MeasurableSpace R] [MeasurableSpace C]

/-- Weighted depth-`n` expected `d_BL` sum over `n < L.K`. -/
def DyadicLawData.totalBLSum [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range L.K, ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (L.cellProb n a).toReal * L.cellBLDist m n a

/-- Weighted depth-`n` expected depth-`r` digit TV sum over `n < L.K`. -/
def DyadicLawData.totalDigitTVSum [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (L : DyadicLawData E R C) (m r : ℕ) : ℝ :=
  ∑ n ∈ Finset.range L.K, ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (L.cellProb n a).toReal * L.cellDigitTV m n r a

/-- **Finite-family quantitative bound (`R13` L76–98)** in terms of `W_K = ∑ w K`, `W_tot = ∑ w`,
and `W_def = ∑ w (I(R; C) + 2 K log 2 - H(A_K))`. -/
lemma finset_weighted_digitTV_and_BL_le {ι : Type*} [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (F : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ F, 0 ≤ w i) (L : ι → DyadicLawData E R C)
    {m r s : ℕ} (hm : 0 < m) (hr : 1 ≤ r)
    (hζ : ∀ i ∈ F, 3 * (L i).ζ < (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)))
    (hmut : ∀ i ∈ F, mutInfo ((L i).μE.map (fun e => ((L i).R_of e, (L i).C_of e))) ≠ ⊤) :
    let W_K := ∑ i ∈ F, w i * ((L i).K : ℝ)
    let W_tot := ∑ i ∈ F, w i
    let W_def := ∑ i ∈ F, w i *
      ((mutInfo ((L i).μE.map (fun e => ((L i).R_of e, (L i).C_of e)))).toReal +
        (2 * ((L i).K : ℝ) * Real.log 2 - finEnt ((L i).μE.map ((L i).sqMap (L i).K))))
    let C_mr := 2 * (m : ℝ) * (3 + (r : ℝ) * Real.log 2) +
      (3 + 2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) * (m : ℝ)
    let P_bound := 4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) * W_K +
      Real.sqrt (((r + s : ℕ) : ℝ) * W_def / 2) * Real.sqrt W_K + ((r + s : ℕ) : ℝ) * W_tot
    let D_bound := ((r : ℝ) * (m : ℝ) ^ 2 + 2 * (m : ℝ) * (r : ℝ)) * W_def +
      (2 * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 * Real.log 2 + 1) * W_tot +
      C_mr * Real.sqrt P_bound * Real.sqrt W_K
    (∑ i ∈ F, w i * (L i).totalDigitTVSum m r ≤
      Real.sqrt (D_bound / 2) * Real.sqrt W_K + (r : ℝ) * W_tot) ∧
    (∑ i ∈ F, w i * (L i).totalBLSum m ≤
      4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * W_K +
        2 * Real.sqrt (D_bound / 2) * Real.sqrt W_K + 2 * (r : ℝ) * W_tot) := by
  intro W_K W_tot W_def C_mr P_bound D_bound
  have hDef_each_nn : ∀ i ∈ F, 0 ≤ 2 * ((L i).K : ℝ) * Real.log 2 - finEnt ((L i).μE.map ((L i).sqMap (L i).K)) := fun i _ => by
    have _hP : IsProbabilityMeasure ((L i).μE.map ((L i).sqMap (L i).K)) :=
      ⟨by rw [Measure.map_apply ((L i).measurable_sqMap _) MeasurableSet.univ]; exact measure_univ⟩
    have hle := finEnt_le_log_card ((L i).μE.map ((L i).sqMap (L i).K))
    have hc : Real.log (Fintype.card (Fin (2 ^ (L i).K) × Fin (2 ^ (L i).K)) : ℝ) = 2 * ((L i).K : ℝ) * Real.log 2 := by
      have h1 : (Fintype.card (Fin (2 ^ (L i).K) × Fin (2 ^ (L i).K)) : ℝ) = (2 : ℝ) ^ (2 * (L i).K) := by
        simp [Fintype.card_prod, ← pow_add, two_mul]
      rw [h1, Real.log_pow]; push_cast; ring
    rw [hc] at hle; linarith
  -- Weighted Cauchy-Schwarz on `{(i, n) : i ∈ F, n < M i}` with `M i ≤ (L i).K`
  have hcs_w : ∀ (M : ι → ℕ) (_hM : ∀ i ∈ F, M i ≤ (L i).K) (f : ι → ℕ → ℝ)
      (_hf : ∀ i ∈ F, ∀ n ∈ Finset.range (M i), 0 ≤ f i n),
      ∑ i ∈ F, w i * ∑ n ∈ Finset.range (M i), Real.sqrt (f i n) ≤
        Real.sqrt (∑ i ∈ F, w i * ∑ n ∈ Finset.range (M i), f i n) * Real.sqrt W_K := fun M hM f hf => by
    have hinner : ∀ i ∈ F, ∑ n ∈ Finset.range (M i), Real.sqrt (f i n) ≤
        Real.sqrt (∑ n ∈ Finset.range (M i), f i n) * Real.sqrt ((L i).K : ℝ) := fun i hi => by
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (M i)) (fun n => Real.sqrt (f i n)) (fun _ => 1)
      have hl : ∑ n ∈ Finset.range (M i), Real.sqrt (f i n) * 1 = ∑ n ∈ Finset.range (M i), Real.sqrt (f i n) := by simp
      have hr1 : ∑ n ∈ Finset.range (M i), (Real.sqrt (f i n)) ^ 2 = ∑ n ∈ Finset.range (M i), f i n :=
        Finset.sum_congr rfl fun n hn => Real.sq_sqrt (hf i hi n hn)
      have hr2 : ∑ _n ∈ Finset.range (M i), (1 : ℝ) ^ 2 = (M i : ℝ) := by simp
      rw [hl, hr1, hr2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hM i hi))) (Real.sqrt_nonneg _))
    have houter := Real.sum_mul_le_sqrt_mul_sqrt F
      (fun i => Real.sqrt (w i) * Real.sqrt (∑ n ∈ Finset.range (M i), f i n))
      (fun i => Real.sqrt (w i) * Real.sqrt ((L i).K : ℝ))
    have hl2 : ∑ i ∈ F, (Real.sqrt (w i) * Real.sqrt (∑ n ∈ Finset.range (M i), f i n)) *
        (Real.sqrt (w i) * Real.sqrt ((L i).K : ℝ)) =
        ∑ i ∈ F, w i * (Real.sqrt (∑ n ∈ Finset.range (M i), f i n) * Real.sqrt ((L i).K : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        calc (Real.sqrt (w i) * Real.sqrt (∑ n ∈ Finset.range (M i), f i n)) *
              (Real.sqrt (w i) * Real.sqrt ((L i).K : ℝ))
            = (Real.sqrt (w i) * Real.sqrt (w i)) *
              (Real.sqrt (∑ n ∈ Finset.range (M i), f i n) * Real.sqrt ((L i).K : ℝ)) := by ring
          _ = w i * (Real.sqrt (∑ n ∈ Finset.range (M i), f i n) * Real.sqrt ((L i).K : ℝ)) := by
              rw [Real.mul_self_sqrt (hw i hi)]
    have hr1 : ∑ i ∈ F, (Real.sqrt (w i) * Real.sqrt (∑ n ∈ Finset.range (M i), f i n)) ^ 2 =
        ∑ i ∈ F, w i * ∑ n ∈ Finset.range (M i), f i n :=
      Finset.sum_congr rfl fun i hi => by
        rw [mul_pow, Real.sq_sqrt (hw i hi), Real.sq_sqrt (Finset.sum_nonneg fun n hn => hf i hi n hn)]
    have hr2 : ∑ i ∈ F, (Real.sqrt (w i) * Real.sqrt ((L i).K : ℝ)) ^ 2 = W_K :=
      Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi), Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hl2, hr1, hr2] at houter
    exact (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hinner i hi) (hw i hi)).trans houter
  -- Step 1: Bound `∑ i ∈ F, w i * ∑ n < K + 1 - r, nearGridProb (L i) n r ≤ P_bound`
  have hP_le : ∑ i ∈ F, w i * ∑ n ∈ Finset.range ((L i).K + 1 - r), (L i).nearGridProb n r ≤ P_bound := by
    let d := r + s
    have hsplit : ∀ i ∈ F, ∑ n ∈ Finset.range ((L i).K + 1 - r), (L i).nearGridProb n r ≤
        ∑ n ∈ Finset.range ((L i).K + 1 - d), (L i).nearGridProb n r + (d : ℝ) := fun i _ => by
      have hsub : (L i).K + 1 - d ≤ (L i).K + 1 - r := by omega
      have hcard : ((L i).K + 1 - r) - ((L i).K + 1 - d) ≤ d := by omega
      have hdecomp : ∑ n ∈ Finset.range ((L i).K + 1 - r), (L i).nearGridProb n r =
          (∑ n ∈ Finset.range ((L i).K + 1 - d), (L i).nearGridProb n r) +
          ∑ k ∈ Finset.range (((L i).K + 1 - r) - ((L i).K + 1 - d)),
            (L i).nearGridProb (((L i).K + 1 - d) + k) r := by
        have heq : ((L i).K + 1 - d) + (((L i).K + 1 - r) - ((L i).K + 1 - d)) = (L i).K + 1 - r :=
          Nat.add_sub_of_le hsub
        conv_lhs => rw [← heq, Finset.sum_range_add]
      rw [hdecomp]; refine add_le_add le_rfl ?_
      calc ∑ k ∈ Finset.range (((L i).K + 1 - r) - ((L i).K + 1 - d)),
              (L i).nearGridProb (((L i).K + 1 - d) + k) r
          ≤ ∑ _k ∈ Finset.range (((L i).K + 1 - r) - ((L i).K + 1 - d)), (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => by
              let S_ng : Set E := { e | nearGrid r (3 * (L i).ζ) (dyadicRescale (((L i).K + 1 - d) + k) ((L i).u e)) ∨
                nearGrid r (3 * (L i).ζ) (dyadicRescale (((L i).K + 1 - d) + k) ((L i).v e)) }
              have hle1 : (L i).μE S_ng ≤ 1 := (measure_mono (subset_univ S_ng)).trans (le_of_eq measure_univ)
              simpa [DyadicLawData.nearGridProb, S_ng] using ENNReal.toReal_mono ENNReal.one_ne_top hle1
        _ = ((((L i).K + 1 - r) - ((L i).K + 1 - d) : ℕ) : ℝ) := by simp
        _ ≤ (d : ℝ) := Nat.cast_le.mpr hcard
    have hmain_i : ∀ i ∈ F, ∑ n ∈ Finset.range ((L i).K + 1 - d), (L i).nearGridProb n r ≤
        4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℤ)) * ((L i).K : ℝ) +
        ∑ n ∈ Finset.range ((L i).K + 1 - d),
          Real.sqrt ((2 * (d : ℝ) * Real.log 2 -
            condFinEnt ((L i).μE.map (fun e => ((L i).sqMap n e,
              (dyadicSubDigits n d ((L i).u e), dyadicSubDigits n d ((L i).v e)))))) / 2) := fun i hi => by
      have huv_ae : ∀ᵐ e ∂(L i).μE, (L i).u e ∈ Icc (0 : ℝ) 1 ∧ (L i).v e ∈ Icc (0 : ℝ) 1 :=
        (L i).hSfull_ae.mono fun e he => (L i).huv_mem e he
      calc ∑ n ∈ Finset.range ((L i).K + 1 - d), (L i).nearGridProb n r
          ≤ ∑ n ∈ Finset.range ((L i).K + 1 - d),
              (4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℤ)) +
                Real.sqrt ((2 * (d : ℝ) * Real.log 2 -
                  condFinEnt ((L i).μE.map (fun e => ((L i).sqMap n e,
                    (dyadicSubDigits n d ((L i).u e), dyadicSubDigits n d ((L i).v e)))))) / 2)) :=
            Finset.sum_le_sum fun n _ => nearGrid_prob_le_of_subDigitDeficiency (L i).μE (L i).hu (L i).hv huv_ae (hζ i hi)
        _ = (((L i).K + 1 - d : ℕ) : ℝ) * (4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℤ))) +
              ∑ n ∈ Finset.range ((L i).K + 1 - d),
                Real.sqrt ((2 * (d : ℝ) * Real.log 2 -
                  condFinEnt ((L i).μE.map (fun e => ((L i).sqMap n e,
                    (dyadicSubDigits n d ((L i).u e), dyadicSubDigits n d ((L i).v e)))))) / 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ 4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℤ)) * ((L i).K : ℝ) + _ := by
            refine add_le_add ?_ le_rfl
            have hle : (((L i).K + 1 - d : ℕ) : ℝ) ≤ ((L i).K : ℝ) := Nat.cast_le.mpr (by omega)
            rw [mul_comm (4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℤ)))]
            exact mul_le_mul_of_nonneg_right hle (by positivity)
    have hΔ_nn : ∀ i ∈ F, ∀ n ∈ Finset.range ((L i).K + 1 - d),
        0 ≤ (2 * (d : ℝ) * Real.log 2 -
          condFinEnt ((L i).μE.map (fun e => ((L i).sqMap n e,
            (dyadicSubDigits n d ((L i).u e), dyadicSubDigits n d ((L i).v e)))))) / 2 := fun i _ n _ => by
      let ρ_in := (L i).μE.map (fun e => ((L i).sqMap n e,
          (dyadicSubDigits n d ((L i).u e), dyadicSubDigits n d ((L i).v e))))
      have hmT : Measurable fun e => (dyadicSubDigits n d ((L i).u e), dyadicSubDigits n d ((L i).v e)) :=
        ((measurable_dyadicCell d).comp ((measurable_dyadicRescale n).comp (L i).hu)).prodMk
          ((measurable_dyadicCell d).comp ((measurable_dyadicRescale n).comp (L i).hv))
      have _hP : IsProbabilityMeasure ρ_in :=
        ⟨by rw [Measure.map_apply (((L i).measurable_sqMap n).prodMk hmT) MeasurableSet.univ]; exact measure_univ⟩
      have hle : condFinEnt ρ_in ≤ Real.log (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ) :=
        (condFinEnt_le_finEnt ρ_in).trans (finEnt_le_log_card ρ_in.snd)
      have hc : Real.log (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ) = 2 * (d : ℝ) * Real.log 2 := by
        have h1 : (Fintype.card (Fin (2 ^ d) × Fin (2 ^ d)) : ℝ) = (2 : ℝ) ^ (2 * d) := by
          simp [Fintype.card_prod, ← pow_add, two_mul]
        rw [h1, Real.log_pow]; push_cast; ring
      rw [hc] at hle; linarith
    have hcs_Δ := hcs_w (fun i => (L i).K + 1 - d) (fun i _ => by omega)
      (fun i n => (2 * (d : ℝ) * Real.log 2 -
        condFinEnt ((L i).μE.map (fun e => ((L i).sqMap n e,
          (dyadicSubDigits n d ((L i).u e), dyadicSubDigits n d ((L i).v e)))))) / 2) hΔ_nn
    have hsum_Δ_le : ∑ i ∈ F, w i * ∑ n ∈ Finset.range ((L i).K + 1 - d),
        (2 * (d : ℝ) * Real.log 2 -
          condFinEnt ((L i).μE.map (fun e => ((L i).sqMap n e,
            (dyadicSubDigits n d ((L i).u e), dyadicSubDigits n d ((L i).v e)))))) / 2 ≤
        (d : ℝ) * W_def / 2 := by
      have heach : ∀ i ∈ F, ∑ n ∈ Finset.range ((L i).K + 1 - d),
          (2 * (d : ℝ) * Real.log 2 -
            condFinEnt ((L i).μE.map (fun e => ((L i).sqMap n e,
              (dyadicSubDigits n d ((L i).u e), dyadicSubDigits n d ((L i).v e)))))) / 2 ≤
          (d : ℝ) * ((mutInfo ((L i).μE.map (fun e => ((L i).R_of e, (L i).C_of e)))).toReal +
            (2 * ((L i).K : ℝ) * Real.log 2 - finEnt ((L i).μE.map ((L i).sqMap (L i).K)))) / 2 := fun i _ => by
        rw [← Finset.sum_div]
        have huv_ae : ∀ᵐ e ∂(L i).μE, (L i).u e ∈ Icc (0 : ℝ) 1 ∧ (L i).v e ∈ Icc (0 : ℝ) 1 :=
          (L i).hSfull_ae.mono fun e he => (L i).huv_mem e he
        have h1 : ∑ n ∈ Finset.range ((L i).K + 1 - d),
            (2 * (d : ℝ) * Real.log 2 -
              condFinEnt ((L i).μE.map (fun e => ((L i).sqMap n e,
                (dyadicSubDigits n d ((L i).u e), dyadicSubDigits n d ((L i).v e)))))) ≤
            (d : ℝ) * (2 * ((L i).K : ℝ) * Real.log 2 - finEnt ((L i).μE.map ((L i).sqMap (L i).K))) :=
          sum_subDigitDeficiency_le (L i).μE (L i).hu (L i).hv huv_ae d (L i).K
        have hmut_nn : 0 ≤ (mutInfo ((L i).μE.map (fun e => ((L i).R_of e, (L i).C_of e)))).toReal :=
          ENNReal.toReal_nonneg
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      calc ∑ i ∈ F, w i * _
          ≤ ∑ i ∈ F, w i * ((d : ℝ) * ((mutInfo ((L i).μE.map (fun e => ((L i).R_of e, (L i).C_of e)))).toReal +
              (2 * ((L i).K : ℝ) * Real.log 2 - finEnt ((L i).μE.map ((L i).sqMap (L i).K)))) / 2) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (heach i hi) (hw i hi)
        _ = (d : ℝ) * W_def / 2 := by
            dsimp only [W_def]; rw [Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ => by ring
    have hcs_Δ' := hcs_Δ.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum_Δ_le) (Real.sqrt_nonneg _))
    calc ∑ i ∈ F, w i * ∑ n ∈ Finset.range ((L i).K + 1 - r), (L i).nearGridProb n r
        ≤ ∑ i ∈ F, w i * ((4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℤ)) * ((L i).K : ℝ) +
            ∑ n ∈ Finset.range ((L i).K + 1 - d),
              Real.sqrt ((2 * (d : ℝ) * Real.log 2 -
                condFinEnt ((L i).μE.map (fun e => ((L i).sqMap n e,
                  (dyadicSubDigits n d ((L i).u e), dyadicSubDigits n d ((L i).v e)))))) / 2)) + (d : ℝ)) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ((hsplit i hi).trans (add_le_add (hmain_i i hi) le_rfl)) (hw i hi)
      _ = 4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℤ)) * W_K +
            (∑ i ∈ F, w i * ∑ n ∈ Finset.range ((L i).K + 1 - d),
              Real.sqrt ((2 * (d : ℝ) * Real.log 2 -
                condFinEnt ((L i).μE.map (fun e => ((L i).sqMap n e,
                  (dyadicSubDigits n d ((L i).u e), dyadicSubDigits n d ((L i).v e)))))) / 2)) +
            (d : ℝ) * W_tot := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · congr 1
            · dsimp only [W_K]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          · dsimp only [W_tot]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ P_bound := by dsimp only [P_bound, d]; linarith
  -- Step 2: Bound `∑ i ∈ F, w i * ∑ n < K + 1 - r, depthDigitDef (L i) m n r ≤ D_bound`
  have hD_le : ∑ i ∈ F, w i * ∑ n ∈ Finset.range ((L i).K + 1 - r), (L i).depthDigitDef m n r ≤ D_bound := by
    have hcs_P := hcs_w (fun i => (L i).K + 1 - r) (fun i _ => by omega)
      (fun i n => (L i).nearGridProb n r) (fun _ _ _ _ => ENNReal.toReal_nonneg)
    have hcs_P' := hcs_P.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hP_le) (Real.sqrt_nonneg _))
    let A1 : ℝ := (r : ℝ) * (m : ℝ) ^ 2 + 2 * (m : ℝ) * (r : ℝ)
    let A2 : ℝ := 2 * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 * Real.log 2 + 1
    have heach_D : ∀ i ∈ F, ∑ n ∈ Finset.range ((L i).K + 1 - r), (L i).depthDigitDef m n r ≤
        A1 * ((mutInfo ((L i).μE.map (fun e => ((L i).R_of e, (L i).C_of e)))).toReal +
            (2 * ((L i).K : ℝ) * Real.log 2 - finEnt ((L i).μE.map ((L i).sqMap (L i).K)))) +
        A2 + C_mr * ∑ n ∈ Finset.range ((L i).K + 1 - r), Real.sqrt ((L i).nearGridProb n r) := fun i hi => by
      have h1 := (L i).perLaw_digit_deficiency_sum_le hm hr (hmut i hi)
      have hmut_nn : 0 ≤ (mutInfo ((L i).μE.map (fun e => ((L i).R_of e, (L i).C_of e)))).toReal := ENNReal.toReal_nonneg
      have hdef_nn := hDef_each_nn i hi
      have hrm2 : (0 : ℝ) ≤ (r : ℝ) * (m : ℝ) ^ 2 := by positivity
      have h2mr : (0 : ℝ) ≤ 2 * (m : ℝ) * (r : ℝ) := by positivity
      dsimp only [A1, A2, C_mr]
      nlinarith
    calc ∑ i ∈ F, w i * ∑ n ∈ Finset.range ((L i).K + 1 - r), (L i).depthDigitDef m n r
        ≤ ∑ i ∈ F, (w i * (A1 * ((mutInfo ((L i).μE.map (fun e => ((L i).R_of e, (L i).C_of e)))).toReal +
              (2 * ((L i).K : ℝ) * Real.log 2 - finEnt ((L i).μE.map ((L i).sqMap (L i).K))))) +
            w i * A2 +
            w i * (C_mr * ∑ n ∈ Finset.range ((L i).K + 1 - r), Real.sqrt ((L i).nearGridProb n r))) :=
          Finset.sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (heach_D i hi) (hw i hi)).trans (le_of_eq (by ring))
      _ = A1 * W_def + A2 * W_tot +
            C_mr * ∑ i ∈ F, w i * ∑ n ∈ Finset.range ((L i).K + 1 - r), Real.sqrt ((L i).nearGridProb n r) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1
          · congr 1
            · dsimp only [W_def]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
            · dsimp only [W_tot]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ D_bound := by
          dsimp only [D_bound, A1, A2]
          have hC_nn : 0 ≤ C_mr := by dsimp only [C_mr]; positivity
          linarith [mul_le_mul_of_nonneg_left hcs_P' hC_nn]
  -- Step 3: Bound `∑ w * totalDigitTVSum` and `∑ w * totalBLSum` from `hD_le`
  have hcs_D_sqrt : ∑ i ∈ F, w i * ∑ n ∈ Finset.range ((L i).K + 1 - r),
      Real.sqrt ((L i).depthDigitDef m n r / 2) ≤ Real.sqrt (D_bound / 2) * Real.sqrt W_K := by
    have h1 := hcs_w (fun i => (L i).K + 1 - r) (fun i _ => by omega)
      (fun i n => (L i).depthDigitDef m n r / 2)
      (fun i _ n _ => div_nonneg (Finset.sum_nonneg fun a _ =>
        mul_nonneg ENNReal.toReal_nonneg ((L i).cellDigitDef_nonneg m n r a)) (by norm_num))
    have hsum_div : ∑ i ∈ F, w i * ∑ n ∈ Finset.range ((L i).K + 1 - r), (L i).depthDigitDef m n r / 2 =
        (∑ i ∈ F, w i * ∑ n ∈ Finset.range ((L i).K + 1 - r), (L i).depthDigitDef m n r) / 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_div, mul_div_assoc]
    rw [hsum_div] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hD_le (by norm_num)))
      (Real.sqrt_nonneg _))
  have hcs_a : ∀ (i : ι) (n : ℕ),
      ∑ a : Fin (2 ^ n) × Fin (2 ^ n), ((L i).cellProb n a).toReal * Real.sqrt ((L i).cellDigitDef m n r a / 2) ≤
        Real.sqrt ((L i).depthDigitDef m n r / 2) := fun i n => by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
      (fun a => Real.sqrt ((L i).cellProb n a).toReal)
      (fun a => Real.sqrt ((L i).cellProb n a).toReal * Real.sqrt ((L i).cellDigitDef m n r a / 2))
    have hl : ∑ a, Real.sqrt ((L i).cellProb n a).toReal *
        (Real.sqrt ((L i).cellProb n a).toReal * Real.sqrt ((L i).cellDigitDef m n r a / 2)) =
        ∑ a, ((L i).cellProb n a).toReal * Real.sqrt ((L i).cellDigitDef m n r a / 2) :=
      Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hr1 : ∑ a : Fin (2 ^ n) × Fin (2 ^ n), (Real.sqrt ((L i).cellProb n a).toReal) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact (L i).sum_cellProb_toReal n
    have hr2 : ∑ a : Fin (2 ^ n) × Fin (2 ^ n),
        (Real.sqrt ((L i).cellProb n a).toReal * Real.sqrt ((L i).cellDigitDef m n r a / 2)) ^ 2 =
        (L i).depthDigitDef m n r / 2 := by
      rw [DyadicLawData.depthDigitDef, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sq_sqrt (div_nonneg ((L i).cellDigitDef_nonneg m n r a) (by norm_num))]
      ring
    rw [hl, hr1, hr2, Real.sqrt_one, one_mul] at h1; exact h1
  constructor
  · have htv_i : ∀ i ∈ F, (L i).totalDigitTVSum m r ≤
        ∑ n ∈ Finset.range ((L i).K + 1 - r), Real.sqrt ((L i).depthDigitDef m n r / 2) + (r : ℝ) := fun i _ => by
      have hsub : (L i).K + 1 - r ≤ (L i).K := by omega
      have htail_card : (L i).K - ((L i).K + 1 - r) ≤ r := by omega
      have hdecomp : (L i).totalDigitTVSum m r =
          (∑ n ∈ Finset.range ((L i).K + 1 - r), ∑ a, ((L i).cellProb n a).toReal * (L i).cellDigitTV m n r a) +
          ∑ k ∈ Finset.range ((L i).K - ((L i).K + 1 - r)),
            ∑ a, ((L i).cellProb (((L i).K + 1 - r) + k) a).toReal * (L i).cellDigitTV m (((L i).K + 1 - r) + k) r a := by
        unfold DyadicLawData.totalDigitTVSum
        have heq : ((L i).K + 1 - r) + ((L i).K - ((L i).K + 1 - r)) = (L i).K := Nat.add_sub_of_le hsub
        conv_lhs => rw [← heq, Finset.sum_range_add]
      rw [hdecomp]; refine add_le_add ?_ ?_
      · exact Finset.sum_le_sum fun n _ =>
          (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ((L i).cellDigitTV_bounds m n r a).2.2
            ENNReal.toReal_nonneg).trans (hcs_a i n)
      · calc ∑ k ∈ Finset.range ((L i).K - ((L i).K + 1 - r)), _
            ≤ ∑ _k ∈ Finset.range ((L i).K - ((L i).K + 1 - r)), (1 : ℝ) :=
              Finset.sum_le_sum fun k _ => by
                calc ∑ a, ((L i).cellProb _ a).toReal * (L i).cellDigitTV m _ r a
                    ≤ ∑ a, ((L i).cellProb _ a).toReal * 1 :=
                      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ((L i).cellDigitTV_bounds m _ r a).2.1
                        ENNReal.toReal_nonneg
                  _ = 1 := by simp [(L i).sum_cellProb_toReal]
          _ = (((L i).K - ((L i).K + 1 - r) : ℕ) : ℝ) := by simp
          _ ≤ (r : ℝ) := Nat.cast_le.mpr htail_card
    calc ∑ i ∈ F, w i * (L i).totalDigitTVSum m r
        ≤ ∑ i ∈ F, w i * (∑ n ∈ Finset.range ((L i).K + 1 - r), Real.sqrt ((L i).depthDigitDef m n r / 2) + (r : ℝ)) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (htv_i i hi) (hw i hi)
      _ = (∑ i ∈ F, w i * ∑ n ∈ Finset.range ((L i).K + 1 - r), Real.sqrt ((L i).depthDigitDef m n r / 2)) +
            (r : ℝ) * W_tot := by
          simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
          dsimp only [W_tot]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ Real.sqrt (D_bound / 2) * Real.sqrt W_K + (r : ℝ) * W_tot := add_le_add hcs_D_sqrt le_rfl
  · have hbl_i : ∀ i ∈ F, (L i).totalBLSum m ≤
        4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * ((L i).K : ℝ) +
          2 * ∑ n ∈ Finset.range ((L i).K + 1 - r), Real.sqrt ((L i).depthDigitDef m n r / 2) + 2 * (r : ℝ) := fun i _ => by
      have hsub : (L i).K + 1 - r ≤ (L i).K := by omega
      have htail_card : (L i).K - ((L i).K + 1 - r) ≤ r := by omega
      have hdecomp : (L i).totalBLSum m =
          (∑ n ∈ Finset.range ((L i).K + 1 - r), ∑ a, ((L i).cellProb n a).toReal * (L i).cellBLDist m n a) +
          ∑ k ∈ Finset.range ((L i).K - ((L i).K + 1 - r)),
            ∑ a, ((L i).cellProb (((L i).K + 1 - r) + k) a).toReal * (L i).cellBLDist m (((L i).K + 1 - r) + k) a := by
        unfold DyadicLawData.totalBLSum
        have heq : ((L i).K + 1 - r) + ((L i).K - ((L i).K + 1 - r)) = (L i).K := Nat.add_sub_of_le hsub
        conv_lhs => rw [← heq, Finset.sum_range_add]
      rw [hdecomp]
      have hhead : ∑ n ∈ Finset.range ((L i).K + 1 - r), ∑ a, ((L i).cellProb n a).toReal * (L i).cellBLDist m n a ≤
          4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * ((L i).K : ℝ) +
            2 * ∑ n ∈ Finset.range ((L i).K + 1 - r), Real.sqrt ((L i).depthDigitDef m n r / 2) := by
        have hdepth : ∀ n ∈ Finset.range ((L i).K + 1 - r),
            ∑ a, ((L i).cellProb n a).toReal * (L i).cellBLDist m n a ≤
              4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) + 2 * Real.sqrt ((L i).depthDigitDef m n r / 2) := fun n hn => by
          have hnK : n ≤ (L i).K := by have := Finset.mem_range.mp hn; omega
          calc ∑ a, ((L i).cellProb n a).toReal * (L i).cellBLDist m n a
              ≤ ∑ a, ((L i).cellProb n a).toReal * (4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) +
                  2 * Real.sqrt ((L i).cellDigitDef m n r a / 2)) := by
                refine Finset.sum_le_sum fun a _ => ?_
                by_cases ha : (L i).cellProb n a = 0
                · simp [ha]
                · exact mul_le_mul_of_nonneg_left ((L i).cellBLDist_bounds hm hnK a ha r).2.2 ENNReal.toReal_nonneg
            _ = 4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) +
                  2 * ∑ a, ((L i).cellProb n a).toReal * Real.sqrt ((L i).cellDigitDef m n r a / 2) := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (L i).sum_cellProb_toReal n, one_mul]
                congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
            _ ≤ 4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) + 2 * Real.sqrt ((L i).depthDigitDef m n r / 2) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcs_a i n) (by norm_num))
        calc ∑ n ∈ Finset.range ((L i).K + 1 - r), _
            ≤ ∑ n ∈ Finset.range ((L i).K + 1 - r),
                (4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) + 2 * Real.sqrt ((L i).depthDigitDef m n r / 2)) :=
              Finset.sum_le_sum hdepth
          _ = (((L i).K + 1 - r : ℕ) : ℝ) * (4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) +
                2 * ∑ n ∈ Finset.range ((L i).K + 1 - r), Real.sqrt ((L i).depthDigitDef m n r / 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
          _ ≤ 4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * ((L i).K : ℝ) + _ := by
              refine add_le_add ?_ le_rfl
              rw [mul_comm (4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)))]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) (by positivity)
      have htail : ∑ k ∈ Finset.range ((L i).K - ((L i).K + 1 - r)),
          ∑ a, ((L i).cellProb (((L i).K + 1 - r) + k) a).toReal * (L i).cellBLDist m (((L i).K + 1 - r) + k) a ≤
          2 * (r : ℝ) := by
        calc ∑ k ∈ Finset.range ((L i).K - ((L i).K + 1 - r)), _
            ≤ ∑ _k ∈ Finset.range ((L i).K - ((L i).K + 1 - r)), (2 : ℝ) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hnK : ((L i).K + 1 - r) + k ≤ (L i).K := by have := Finset.mem_range.mp hk; omega
              calc ∑ a, ((L i).cellProb _ a).toReal * (L i).cellBLDist m _ a
                  ≤ ∑ a, ((L i).cellProb _ a).toReal * 2 := by
                    refine Finset.sum_le_sum fun a _ => ?_
                    by_cases ha : (L i).cellProb _ a = 0
                    · simp [ha]
                    · exact mul_le_mul_of_nonneg_left ((L i).cellBLDist_bounds hm hnK a ha r).2.1 ENNReal.toReal_nonneg
                _ = 2 := by rw [← Finset.sum_mul, (L i).sum_cellProb_toReal, one_mul]
          _ = (((L i).K - ((L i).K + 1 - r) : ℕ) : ℝ) * 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ 2 * (r : ℝ) := by linarith [show (((L i).K - ((L i).K + 1 - r) : ℕ) : ℝ) ≤ (r : ℝ) from Nat.cast_le.mpr htail_card]
      linarith
    calc ∑ i ∈ F, w i * (L i).totalBLSum m
        ≤ ∑ i ∈ F, w i * (4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * ((L i).K : ℝ) +
            2 * ∑ n ∈ Finset.range ((L i).K + 1 - r), Real.sqrt ((L i).depthDigitDef m n r / 2) + 2 * (r : ℝ)) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hbl_i i hi) (hw i hi)
      _ = 4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * W_K +
            2 * (∑ i ∈ F, w i * ∑ n ∈ Finset.range ((L i).K + 1 - r), Real.sqrt ((L i).depthDigitDef m n r / 2)) +
            2 * (r : ℝ) * W_tot := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · congr 1
            · dsimp only [W_K]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          · dsimp only [W_tot]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * W_K +
            2 * Real.sqrt (D_bound / 2) * Real.sqrt W_K + 2 * (r : ℝ) * W_tot := by
          linarith [mul_le_mul_of_nonneg_left hcs_D_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **`R13` Part 2 Main Convergence Theorem (`e15894a278915635`, L30–40)**:
For any sequence of finite weighted families of laws `L q i` (`i ∈ F q`, weights `w q i > 0`)
with `min_{i ∈ F q} K → ∞`, `max_{i ∈ F q} ζ → 0`, `∑ w K ≤ M_K`, and
`∑ w (I(R; C) + 2 K log 2 - H(A_K)) → 0` (eventually finite `I(R; C)`), the `r`-independent
separately exchangeable arrays `(L q i).cellFullArray m n a` satisfy simultaneously:
1. `∑_{i ∈ F q} w q i * totalBLSum (L q i) m → 0` as `q → ∞`;
2. for EVERY fixed `r ≥ 1`, `∑_{i ∈ F q} w q i * totalDigitTVSum (L q i) m r → 0` as `q → ∞`. -/
theorem r13_shared_label_dyadic_rectangles {ι : ℕ → Type*} [StandardBorelSpace E] [Nonempty E]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    {m : ℕ} (hm : 0 < m)
    (F : ∀ q, Finset (ι q)) (w : ∀ q, ι q → ℝ) (L : ∀ q, ι q → DyadicLawData E R C)
    (hw : ∀ q, ∀ i ∈ F q, 0 < w q i)
    (M_K : ℝ) (hM_K_nn : 0 ≤ M_K)
    (hWK : ∀ q, ∑ i ∈ F q, w q i * ((L q i).K : ℝ) ≤ M_K)
    (hK_inf : ∀ N : ℕ, ∀ᶠ q in atTop, ∀ i ∈ F q, N ≤ (L q i).K)
    (hζ_sup : ∀ ε > 0, ∀ᶠ q in atTop, ∀ i ∈ F q, (L q i).ζ < ε)
    (hmut_fin_ev : ∀ᶠ q in atTop, ∀ i ∈ F q,
      mutInfo ((L q i).μE.map (fun e => ((L q i).R_of e, (L q i).C_of e))) ≠ ⊤)
    (hdef_tendsto : Tendsto (fun q => ∑ i ∈ F q, w q i *
      ((mutInfo ((L q i).μE.map (fun e => ((L q i).R_of e, (L q i).C_of e)))).toReal +
        (2 * ((L q i).K : ℝ) * Real.log 2 - finEnt ((L q i).μE.map ((L q i).sqMap (L q i).K)))))
      atTop (𝓝 0)) :
    Tendsto (fun q => ∑ i ∈ F q, w q i * (L q i).totalBLSum m) atTop (𝓝 0) ∧
    (∀ r : ℕ, 1 ≤ r → Tendsto (fun q => ∑ i ∈ F q, w q i * (L q i).totalDigitTVSum m r) atTop (𝓝 0)) := by
  have hWtot_tendsto : Tendsto (fun q => ∑ i ∈ F q, w q i) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (M_K / ε)
    have hN_pos : 0 < N := by
      have : 0 ≤ M_K / ε := div_nonneg hM_K_nn hε.le
      exact_mod_cast (lt_of_le_of_lt this hN)
    rcases eventually_atTop.mp (hK_inf N) with ⟨Q, hQ⟩
    refine ⟨Q, fun q hq => ?_⟩
    have hsum_nn : 0 ≤ ∑ i ∈ F q, w q i := Finset.sum_nonneg fun i hi => (hw q i hi).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
    have h1 : (N : ℝ) * ∑ i ∈ F q, w q i ≤ M_K := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ F q, (N : ℝ) * w q i
          ≤ ∑ i ∈ F q, w q i * ((L q i).K : ℝ) :=
            Finset.sum_le_sum fun i hi => by
              rw [mul_comm (N : ℝ)]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hQ q hq i hi)) (hw q i hi).le
        _ ≤ M_K := hWK q
    have hN_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have h2 : M_K < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith
  have hD_ev : ∀ (r : ℕ), 1 ≤ r → ∀ δ > 0,
      ∀ᶠ q in atTop,
        ∑ i ∈ F q, w q i * (L q i).totalDigitTVSum m r ≤ Real.sqrt (δ / 2) * Real.sqrt M_K + δ ∧
        ∑ i ∈ F q, w q i * (L q i).totalBLSum m ≤
          4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * M_K + 2 * Real.sqrt (δ / 2) * Real.sqrt M_K + 2 * δ := by
    intro r hr δ hδ
    let C_mr := 2 * (m : ℝ) * (3 + (r : ℝ) * Real.log 2) +
      (3 + 2 * (m : ℝ) ^ 2 * (r : ℝ) * Real.log 2) * (m : ℝ)
    have hC_pos : 0 < C_mr := by dsimp only [C_mr]; positivity
    let η_P : ℝ := (δ / (3 * C_mr * (Real.sqrt M_K + 1))) ^ 2
    have hη_P_pos : 0 < η_P := by positivity
    have h2pow_tend : Tendsto (fun s : ℕ => 4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) * M_K)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun s : ℕ => ((1 / 2 : ℝ) ^ s)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hrew : ∀ s : ℕ, 4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) * M_K =
          (4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-(r : ℤ)) * M_K) * (1 / 2 : ℝ) ^ s := fun s => by
        rw [Nat.cast_add, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, one_div, inv_pow]; ring
      simp_rw [hrew]
      simpa using h0.const_mul (4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-(r : ℤ)) * M_K)
    obtain ⟨s, hs⟩ := (eventually_atTop.mp (h2pow_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η_P / 3))))
    have hs_bd : 4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) * M_K < η_P / 3 := hs s le_rfl
    have hζ_ev := hζ_sup ((2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) / 3) (by positivity)
    have hdef_nn : ∀ q, 0 ≤ ∑ i ∈ F q, w q i *
        ((mutInfo ((L q i).μE.map (fun e => ((L q i).R_of e, (L q i).C_of e)))).toReal +
          (2 * ((L q i).K : ℝ) * Real.log 2 - finEnt ((L q i).μE.map ((L q i).sqMap (L q i).K)))) := fun q =>
      Finset.sum_nonneg fun i hi => mul_nonneg (hw q i hi).le (add_nonneg ENNReal.toReal_nonneg (by
        have _hP : IsProbabilityMeasure ((L q i).μE.map ((L q i).sqMap (L q i).K)) :=
          ⟨by rw [Measure.map_apply ((L q i).measurable_sqMap _) MeasurableSet.univ]; exact measure_univ⟩
        have hle := finEnt_le_log_card ((L q i).μE.map ((L q i).sqMap (L q i).K))
        have hc : Real.log (Fintype.card (Fin (2 ^ (L q i).K) × Fin (2 ^ (L q i).K)) : ℝ) =
            2 * ((L q i).K : ℝ) * Real.log 2 := by
          have h1 : (Fintype.card (Fin (2 ^ (L q i).K) × Fin (2 ^ (L q i).K)) : ℝ) = (2 : ℝ) ^ (2 * (L q i).K) := by
            simp [Fintype.card_prod, ← pow_add, two_mul]
          rw [h1, Real.log_pow]; push_cast; ring
        rw [hc] at hle; linarith))
    let A1 : ℝ := (r : ℝ) * (m : ℝ) ^ 2 + 2 * (m : ℝ) * (r : ℝ)
    let A2 : ℝ := 2 * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 * Real.log 2 + 1
    have hA1_pos : 0 < A1 := by dsimp only [A1]; positivity
    have hA2_pos : 0 < A2 := by dsimp only [A2]; positivity
    have hWdef_ev1 := hdef_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / (3 * A1)))
    have hWdef_ev2 := hdef_tendsto.eventually (gt_mem_nhds (by
      positivity : (0 : ℝ) < 2 * (η_P / (3 * (Real.sqrt M_K + 1))) ^ 2 / (((r + s : ℕ) : ℝ) + 1)))
    have hWtot_ev1 := hWtot_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / (3 * A2)))
    have hWtot_ev2 := hWtot_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η_P / (3 * (((r + s : ℕ) : ℝ) + 1))))
    have hWtot_ev3 := hWtot_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / (r : ℝ)))
    filter_upwards [hζ_ev, hmut_fin_ev, hWdef_ev1, hWdef_ev2, hWtot_ev1, hWtot_ev2, hWtot_ev3] with
      q hζq hmutq hd1 hd2 ht1 ht2 ht3
    have h3ζ : ∀ i ∈ F q, 3 * (L q i).ζ < (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) := fun i hi => by
      have := hζq i hi; linarith
    have hfin := finset_weighted_digitTV_and_BL_le (F q) (w q) (fun i hi => (hw q i hi).le) (L q) hm hr h3ζ hmutq
    set W_K := ∑ i ∈ F q, w q i * ((L q i).K : ℝ)
    set W_tot := ∑ i ∈ F q, w q i
    set W_def := ∑ i ∈ F q, w q i *
      ((mutInfo ((L q i).μE.map (fun e => ((L q i).R_of e, (L q i).C_of e)))).toReal +
        (2 * ((L q i).K : ℝ) * Real.log 2 - finEnt ((L q i).μE.map ((L q i).sqMap (L q i).K))))
    have hWK_le : W_K ≤ M_K := hWK q
    have hsqWK_le : Real.sqrt W_K ≤ Real.sqrt M_K := Real.sqrt_le_sqrt hWK_le
    have hP_bd : 4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) * W_K +
        Real.sqrt (((r + s : ℕ) : ℝ) * W_def / 2) * Real.sqrt W_K + ((r + s : ℕ) : ℝ) * W_tot ≤ η_P := by
      have h1 : 4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) * W_K ≤ η_P / 3 :=
        (mul_le_mul_of_nonneg_left hWK_le (by positivity)).trans hs_bd.le
      have h2 : Real.sqrt (((r + s : ℕ) : ℝ) * W_def / 2) * Real.sqrt W_K ≤ η_P / 3 := by
        have harg : ((r + s : ℕ) : ℝ) * W_def / 2 ≤ (η_P / (3 * (Real.sqrt M_K + 1))) ^ 2 := by
          have hd2' : (((r + s : ℕ) : ℝ) + 1) * W_def ≤ 2 * (η_P / (3 * (Real.sqrt M_K + 1))) ^ 2 := by
            have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (((r + s : ℕ) : ℝ) + 1))).mp hd2; linarith
          have hle_rs : ((r + s : ℕ) : ℝ) * W_def ≤ (((r + s : ℕ) : ℝ) + 1) * W_def :=
            mul_le_mul_of_nonneg_right (by linarith) (hdef_nn q)
          linarith
        have hsq := (Real.sqrt_le_sqrt harg).trans (le_of_eq (Real.sqrt_sq (by positivity)))
        have hmul := mul_le_mul hsq (hsqWK_le.trans (by linarith : Real.sqrt M_K ≤ Real.sqrt M_K + 1))
          (Real.sqrt_nonneg _) (by positivity)
        have hrew : η_P / (3 * (Real.sqrt M_K + 1)) * (Real.sqrt M_K + 1) = η_P / 3 := by
          field_simp [(by positivity : (0 : ℝ) < Real.sqrt M_K + 1).ne']
        linarith
      have h3 : ((r + s : ℕ) : ℝ) * W_tot ≤ η_P / 3 := by
        have ht2' : (((r + s : ℕ) : ℝ) + 1) * W_tot ≤ η_P / 3 := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (((r + s : ℕ) : ℝ) + 1))).mp ht2; linarith
        have hWtot_nn : 0 ≤ W_tot := Finset.sum_nonneg fun i hi => (hw q i hi).le
        have hle_rs : ((r + s : ℕ) : ℝ) * W_tot ≤ (((r + s : ℕ) : ℝ) + 1) * W_tot :=
          mul_le_mul_of_nonneg_right (by linarith) hWtot_nn
        linarith
      linarith
    have hD_bd : A1 * W_def + A2 * W_tot + C_mr * Real.sqrt (4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) * W_K +
        Real.sqrt (((r + s : ℕ) : ℝ) * W_def / 2) * Real.sqrt W_K + ((r + s : ℕ) : ℝ) * W_tot) * Real.sqrt W_K ≤ δ := by
      have h1 : A1 * W_def ≤ δ / 3 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * A1)).mp hd1; linarith
      have h2 : A2 * W_tot ≤ δ / 3 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * A2)).mp ht1; linarith
      have h3 : C_mr * Real.sqrt (4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) * W_K +
          Real.sqrt (((r + s : ℕ) : ℝ) * W_def / 2) * Real.sqrt W_K + ((r + s : ℕ) : ℝ) * W_tot) *
          Real.sqrt W_K ≤ δ / 3 := by
        have hsqP : Real.sqrt (4 * ((2 ^ r : ℝ) + 1) * (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) * W_K +
            Real.sqrt (((r + s : ℕ) : ℝ) * W_def / 2) * Real.sqrt W_K + ((r + s : ℕ) : ℝ) * W_tot) ≤
            δ / (3 * C_mr * (Real.sqrt M_K + 1)) :=
          (Real.sqrt_le_sqrt hP_bd).trans (le_of_eq (Real.sqrt_sq (by positivity)))
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsqP hC_pos.le)
          (hsqWK_le.trans (by linarith : Real.sqrt M_K ≤ Real.sqrt M_K + 1))
          (Real.sqrt_nonneg _) (by positivity)
        have hrew : C_mr * (δ / (3 * C_mr * (Real.sqrt M_K + 1))) * (Real.sqrt M_K + 1) = δ / 3 := by
          field_simp [hC_pos.ne', (by positivity : (0 : ℝ) < Real.sqrt M_K + 1).ne']
        linarith
      linarith
    have hrW : (r : ℝ) * W_tot ≤ δ := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (r : ℝ))).mp ht3; linarith
    have hsqD : Real.sqrt ((A1 * W_def + A2 * W_tot + C_mr * Real.sqrt (4 * ((2 ^ r : ℝ) + 1) *
        (2 : ℝ) ^ (-((r + s : ℕ) : ℤ)) * W_K + Real.sqrt (((r + s : ℕ) : ℝ) * W_def / 2) * Real.sqrt W_K +
        ((r + s : ℕ) : ℝ) * W_tot) * Real.sqrt W_K) / 2) * Real.sqrt W_K ≤
        Real.sqrt (δ / 2) * Real.sqrt M_K :=
      mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hD_bd (by norm_num))) hsqWK_le
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    constructor
    · exact hfin.1.trans (by linarith)
    · have h4m : 4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * W_K ≤ 4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * M_K :=
        mul_le_mul_of_nonneg_left hWK_le (by positivity)
      exact hfin.2.trans (by linarith)
  constructor
  · rw [Metric.tendsto_atTop]; intro ε hε
    have h2pow_tend : Tendsto (fun r : ℕ => 4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * M_K) atTop (𝓝 0) := by
      have h0 : Tendsto (fun r : ℕ => ((1 / 2 : ℝ) ^ r)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hrew : ∀ r : ℕ, 4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * M_K = (4 * (m : ℝ) * M_K) * (1 / 2 : ℝ) ^ r := fun r => by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]; ring
      simp_rw [hrew]; simpa using h0.const_mul (4 * (m : ℝ) * M_K)
    obtain ⟨r0, hr0⟩ := eventually_atTop.mp (h2pow_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
    let r := max r0 1
    have hr_bd : 4 * (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * M_K < ε / 3 := hr0 r (le_max_left _ _)
    let δ := min (ε / 6) (2 * (ε / (6 * (Real.sqrt M_K + 1))) ^ 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    rcases eventually_atTop.mp (hD_ev r (le_max_right _ _) δ hδ_pos) with ⟨Q, hQ⟩
    refine ⟨Q, fun q hq => ?_⟩
    have hnn : 0 ≤ ∑ i ∈ F q, w q i * (L q i).totalBLSum m :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw q i hi).le
        (Finset.sum_nonneg fun n hn => Finset.sum_nonneg fun a _ => by
          by_cases ha : (L q i).cellProb n a = 0
          · simp [ha]
          · exact mul_nonneg ENNReal.toReal_nonneg ((L q i).cellBLDist_bounds hm (Finset.mem_range.mp hn).le a ha r).1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have h1 := (hQ q hq).2
    have h2 : 2 * Real.sqrt (δ / 2) * Real.sqrt M_K ≤ ε / 3 := by
      have hsq : Real.sqrt (δ / 2) ≤ ε / (6 * (Real.sqrt M_K + 1)) := by
        have hle : δ / 2 ≤ (ε / (6 * (Real.sqrt M_K + 1))) ^ 2 := by
          have := min_le_right (ε / 6) (2 * (ε / (6 * (Real.sqrt M_K + 1))) ^ 2); linarith
        exact (Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.sqrt_sq (by positivity)))
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2))
        (by linarith : Real.sqrt M_K ≤ Real.sqrt M_K + 1) (Real.sqrt_nonneg _) (by positivity)
      have hrew : 2 * (ε / (6 * (Real.sqrt M_K + 1))) * (Real.sqrt M_K + 1) = ε / 3 := by
        field_simp [(by positivity : (0 : ℝ) < Real.sqrt M_K + 1).ne']; ring
      linarith
    have h3 : 2 * δ ≤ ε / 3 := by linarith [min_le_left (ε / 6) (2 * (ε / (6 * (Real.sqrt M_K + 1))) ^ 2)]
    linarith
  · intro r hr
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ := min (ε / 3) (2 * (ε / (3 * (Real.sqrt M_K + 1))) ^ 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    rcases eventually_atTop.mp (hD_ev r hr δ hδ_pos) with ⟨Q, hQ⟩
    refine ⟨Q, fun q hq => ?_⟩
    have hnn : 0 ≤ ∑ i ∈ F q, w q i * (L q i).totalDigitTVSum m r :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw q i hi).le
        (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun a _ =>
          mul_nonneg ENNReal.toReal_nonneg ((L q i).cellDigitTV_bounds m n r a).1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have h1 := (hQ q hq).1
    have h2 : Real.sqrt (δ / 2) * Real.sqrt M_K ≤ ε / 3 := by
      have hsq : Real.sqrt (δ / 2) ≤ ε / (3 * (Real.sqrt M_K + 1)) := by
        have hle : δ / 2 ≤ (ε / (3 * (Real.sqrt M_K + 1))) ^ 2 := by
          have := min_le_right (ε / 3) (2 * (ε / (3 * (Real.sqrt M_K + 1))) ^ 2); linarith
        exact (Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.sqrt_sq (by positivity)))
      have hmul := mul_le_mul hsq (by linarith : Real.sqrt M_K ≤ Real.sqrt M_K + 1)
        (Real.sqrt_nonneg _) (by positivity)
      have hrew : ε / (3 * (Real.sqrt M_K + 1)) * (Real.sqrt M_K + 1) = ε / 3 := by
        field_simp [(by positivity : (0 : ℝ) < Real.sqrt M_K + 1).ne']
      linarith
    have h3 : δ ≤ ε / 3 := min_le_left _ _
    linarith

end

end SmallParameterStandardMap.TwoPeak.R18
