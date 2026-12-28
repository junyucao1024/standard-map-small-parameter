module

public import SmallParameterStandardMap.Convergence.R27.Step2b_Disintegration

@[expose] public section

/-!
# `R27` / `R25` Stage 2c: Conditional Uniform Position Marginals & Cross-Null Avoidance

Completes `R25` (*Disintegration*, Proof L74–76 & L83–87) on top of `Step2b_Disintegration`
(pure targeted `Mathlib.*` imports, no `SmallParameterStandardMap.Defs`): `ae_fst_μ_H_eq_unif`,
`ae_fst_kernel_eq_unif`, `ae_avoid_cross_null_L`, `ae_avoid_cross_null_R`, `ae_distinct_positions`.
-/

set_option autoImplicit false

namespace SmallParameterStandardMap.R27.Step2

open Filter Finset MeasureTheory ProbabilityTheory Set SmallParameterStandardMap.R27.Step1
open scoped BigOperators Topology ENNReal ProbabilityTheory

private lemma volume_Iic_inter_Ioo {a b : ℝ} (_h : a < b) (x : ℝ) :
    volume (Set.Iic x ∩ Set.Ioo a b) = ENNReal.ofReal (min x b - a) := by
  by_cases hxa : x ≤ a
  · have hemp : Set.Iic x ∩ Set.Ioo a b = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hyx hay _; linarith
    rw [hemp, measure_empty, ENNReal.ofReal_of_nonpos (by linarith [min_le_left x b])]
  · push Not at hxa
    by_cases hxb : x < b
    · have heq : Set.Iic x ∩ Set.Ioo a b = Set.Ioc a x := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, lt_of_le_of_lt h2 hxb⟩⟩
      rw [heq, Real.volume_Ioc, min_eq_left hxb.le]
    · push Not at hxb
      have heq : Set.Iic x ∩ Set.Ioo a b = Set.Ioo a b := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
        exact ⟨fun ⟨_, h2, h3⟩ => ⟨h2, h3⟩, fun ⟨h1, h2⟩ => ⟨le_trans h2.le hxb, h1, h2⟩⟩
      rw [heq, Real.volume_Ioo, min_eq_right hxb]

namespace TwoListExchangeableData

variable {α_L α_R : Type*}
  [MeasurableSpace α_L] [StandardBorelSpace α_L] [Nonempty α_L]
  [MeasurableSpace α_R] [StandardBorelSpace α_R] [Nonempty α_R]
  (D : TwoListExchangeableData α_L α_R)

/-- Almost surely under `D.π.map D.tailMap`, `(D.μ_H h).map Prod.fst = unifIooMeasure h.1.1 h.1.2.1`. -/
theorem ae_fst_μ_H_eq_unif :
    ∀ᵐ h ∂(D.π.map D.tailMap),
      h.1.1 < h.1.2.1 ∧ (D.μ_H h).map Prod.fst = unifIooMeasure h.1.1 h.1.2.1 := by
  let uL (q : ℚ) (w : ℝ × ℝ × ℝ × ℝ) : ℝ :=
    if w.1 < w.2.1 then (w.2.1 - w.1)⁻¹ * max 0 (min (q : ℝ) w.2.1 - w.1) else 0
  have huL_meas : ∀ q, Measurable (uL q) := fun _ =>
    Measurable.ite (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))
      (by fun_prop) measurable_const
  have huL_Icc : ∀ q w, uL q w ∈ Set.Icc (0 : ℝ) 1 := fun q w => by
    dsimp [uL]; split_ifs with h
    · have hpos : 0 < w.2.1 - w.1 := sub_pos.mpr h
      refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (le_max_left _ _), ?_⟩
      have hle : max 0 (min (q : ℝ) w.2.1 - w.1) ≤ w.2.1 - w.1 :=
        max_le hpos.le (sub_le_sub_right (min_le_right _ _) _)
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)).trans_eq (inv_mul_cancel₀ hpos.ne')
    · exact ⟨le_rfl, zero_le_one⟩
  have huL_vol : ∀ (q : ℚ) {a b : ℝ} (h : a < b),
      (b - a)⁻¹ * (volume (Set.Iic (q : ℝ) ∩ Set.Ioo a b)).toReal =
        (b - a)⁻¹ * max 0 (min (q : ℝ) b - a) := by
    intro q a b h; rw [volume_Iic_inter_Ioo h]; congr 1
    by_cases h0 : 0 ≤ min (q : ℝ) b - a
    · rw [ENNReal.toReal_ofReal h0, max_eq_right h0]
    · rw [ENNReal.ofReal_of_nonpos (le_of_lt (not_le.mp h0)), ENNReal.toReal_zero,
        max_eq_left (le_of_lt (not_le.mp h0))]
  have hae_emp : ∀ q : ℚ, ∀ᵐ ω ∂D.π, empLim (D.indL (some q, none)) ω = uL q (D.iv ω) := by
    intro q
    let X : ℕ → D.Ω → ℝ := D.indL (some q, none)
    have hX_pos : ∀ i ω, X i ω = (Set.Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) (D.s_pos i ω) := by
      intro i ω; unfold X indL; rw [markCutSet_pos_only]
      by_cases h : D.s_pos i ω ≤ (q : ℝ) <;> simp [Set.indicator, row, h]
    have hcross_u : ∀ i : ℕ, ∫ ω, uL q (D.iv ω) * X i ω ∂D.π = ∫ ω, (uL q (D.iv ω)) ^ 2 ∂D.π := by
      intro i
      have h0_eq : ∫ ω, uL q (D.iv ω) * X i ω ∂D.π = ∫ ω, uL q (D.iv ω) * X 0 ω ∂D.π := by
        let N := i + 1; let i_fin : Fin N := ⟨i, Nat.lt_succ_self i⟩; let z_fin : Fin N := ⟨0, Nat.succ_pos i⟩
        have hlaw := D.map_tail_perm_eq N (Equiv.swap z_fin i_fin) (Equiv.refl _)
        let f : TailSpace × (Fin N → ℝ × α_L) × (Fin N → ℝ × α_R) → ℝ :=
          fun w => uL q w.1.1 * (markCutSet (some q, none)).indicator (fun _ => (1 : ℝ)) (w.2.1 z_fin)
        have hf : Measurable f :=
          ((huL_meas q).comp (measurable_fst.comp measurable_fst)).mul
            ((measurable_const.indicator (measurableSet_markCutSet _)).comp
              ((measurable_pi_apply z_fin).comp (measurable_fst.comp measurable_snd)))
        have h1 := congrArg (fun μ => ∫ w, f w ∂μ) hlaw
        rw [integral_map (D.measurable_tailMap.prodMk ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk (measurable_pi_iff.mpr fun _ => D.measurable_col _))).aemeasurable hf.aestronglyMeasurable,
          integral_map (D.measurable_tailMap.prodMk ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk (measurable_pi_iff.mpr fun _ => D.measurable_col _))).aemeasurable hf.aestronglyMeasurable] at h1
        simpa [f, X, indL, tailMap, Equiv.swap_apply_left, z_fin, i_fin] using h1
      rw [h0_eq]
      let ψ_s : (Fin 1 → ℝ) → ℝ := fun xs => (Set.Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) (xs 0)
      have hψ_s : Measurable ψ_s := (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply 0)
      have hcu := D.positions_cond_uniform 1 (uL q) ψ_s (fun _ => 1) (huL_meas q) hψ_s measurable_const
        ⟨1, fun w => by rw [abs_of_nonneg (huL_Icc q w).1]; exact (huL_Icc q w).2⟩
        ⟨1, fun xs => ⟨by dsimp [ψ_s]; by_cases h : xs 0 ≤ (q : ℝ) <;> simp [h], by norm_num⟩⟩
      have hl : (fun ω => uL q (D.iv ω) * X 0 ω) =
          fun ω => uL q (D.aL ω, D.bL ω, D.aR ω, D.bR ω) * ψ_s (fun k : Fin 1 => D.s_pos k.val ω) * (1 : ℝ) := by
        funext ω; rw [mul_one, hX_pos 0 ω]; rfl
      rw [hl, hcu]
      refine integral_congr_ae (D.intervals_lt.mono fun ω ⟨hL, hR⟩ => ?_)
      dsimp only
      have hR_pos : 0 < D.bR ω - D.aR ω := sub_pos.mpr hR
      have hvolR : ((D.bR ω - D.aR ω) ^ (-((1 : ℕ) : ℤ))) *
          (∫ _xt in Set.pi Set.univ (fun _ : Fin 1 => Set.Ioo (D.aR ω) (D.bR ω)), (1 : ℝ)) = 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
          volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
          Real.volume_Ioo, ENNReal.toReal_ofReal hR_pos.le]
        change (D.bR ω - D.aR ω) ^ (-(1 : ℤ)) * (D.bR ω - D.aR ω) = 1
        rw [zpow_neg_one, inv_mul_cancel₀ hR_pos.ne']
      have hvolL : ((D.bL ω - D.aL ω) ^ (-((1 : ℕ) : ℤ))) *
          (∫ xs in Set.pi Set.univ (fun _ : Fin 1 => Set.Ioo (D.aL ω) (D.bL ω)), ψ_s xs) =
          uL q (D.iv ω) := by
        have hset : ψ_s = (Set.pi Set.univ (fun _ : Fin 1 => Set.Iic (q : ℝ))).indicator (fun _ => (1 : ℝ)) := by
          funext xs; dsimp [ψ_s]
          by_cases hx : xs 0 ≤ (q : ℝ)
          · have hm : xs ∈ Set.pi Set.univ (fun _ : Fin 1 => Set.Iic (q : ℝ)) :=
              fun k _ => by fin_cases k; exact hx
            rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx), Set.indicator_of_mem hm]
          · have hnm : xs ∉ Set.pi Set.univ (fun _ : Fin 1 => Set.Iic (q : ℝ)) :=
              fun h => hx (h 0 trivial)
            rw [Set.indicator_of_notMem (show xs 0 ∉ Set.Iic (q : ℝ) from hx),
              Set.indicator_of_notMem hnm]
        rw [hset, setIntegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Iic),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, Set.inter_comm,
          ← Set.pi_inter_distrib, volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
        change (D.bL ω - D.aL ω) ^ (-(1 : ℤ)) * (volume (Set.Iic (q : ℝ) ∩ Set.Ioo (D.aL ω) (D.bL ω))).toReal = _
        rw [zpow_neg_one, huL_vol q hL]; dsimp [uL, iv]; simp [hL]
      rw [hvolR, mul_one, hvolL]; dsimp [iv]; ring
    have hcross_XX : ∀ i j : ℕ, i ≠ j → ∫ ω, X i ω * X j ω ∂D.π = ∫ ω, (uL q (D.iv ω)) ^ 2 ∂D.π := by
      intro i j hij
      have h01 : ∫ ω, X i ω * X j ω ∂D.π = ∫ ω, X 0 ω * X 1 ω ∂D.π := by
        let N := max i j + 2; let z0 : Fin N := ⟨0, by omega⟩; let z1 : Fin N := ⟨1, by omega⟩
        obtain ⟨σ, hσ⟩ := extendInjToPerm (K := 2) (n := N) (by omega) (![⟨i, by omega⟩, ⟨j, by omega⟩]) (by
          intro a b hab; fin_cases a <;> fin_cases b
          · rfl
          · exact False.elim (hij (congrArg Fin.val hab))
          · exact False.elim (hij (congrArg Fin.val hab).symm)
          · rfl)
        have hσ0 : (σ z0).val = i := congrArg Fin.val (hσ 0)
        have hσ1 : (σ z1).val = j := congrArg Fin.val (hσ 1)
        have hlaw := D.map_tail_perm_eq N σ (Equiv.refl _)
        let f : TailSpace × (Fin N → ℝ × α_L) × (Fin N → ℝ × α_R) → ℝ :=
          fun w => (markCutSet (some q, none)).indicator (fun _ => (1 : ℝ)) (w.2.1 z0) *
            (markCutSet (some q, none)).indicator (fun _ => (1 : ℝ)) (w.2.1 z1)
        have hf : Measurable f :=
          ((measurable_const.indicator (measurableSet_markCutSet _)).comp ((measurable_pi_apply z0).comp (measurable_fst.comp measurable_snd))).mul
          ((measurable_const.indicator (measurableSet_markCutSet _)).comp ((measurable_pi_apply z1).comp (measurable_fst.comp measurable_snd)))
        have h1 := congrArg (fun μ => ∫ w, f w ∂μ) hlaw
        rw [integral_map (D.measurable_tailMap.prodMk ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk (measurable_pi_iff.mpr fun _ => D.measurable_col _))).aemeasurable hf.aestronglyMeasurable,
          integral_map (D.measurable_tailMap.prodMk ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk (measurable_pi_iff.mpr fun _ => D.measurable_col _))).aemeasurable hf.aestronglyMeasurable] at h1
        dsimp only [f] at h1
        change ∫ ω, X (σ z0).val ω * X (σ z1).val ω ∂D.π = ∫ ω, X z0.val ω * X z1.val ω ∂D.π at h1
        rwa [hσ0, hσ1] at h1
      rw [h01]
      let B2 : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 => Set.Iic (q : ℝ))
      let ψ_s : (Fin 2 → ℝ) → ℝ := B2.indicator (fun _ => (1 : ℝ))
      have hψ_s : Measurable ψ_s := measurable_const.indicator (MeasurableSet.univ_pi fun _ => measurableSet_Iic)
      have hcu := D.positions_cond_uniform 2 (fun _ => 1) ψ_s (fun _ => 1) measurable_const hψ_s measurable_const
        ⟨1, fun _ => by norm_num⟩ ⟨1, fun xs => ⟨by dsimp [ψ_s]; by_cases h : xs ∈ B2 <;> simp [h], by norm_num⟩⟩
      have hl : (fun ω => X 0 ω * X 1 ω) = fun ω => (1 : ℝ) * ψ_s (fun k : Fin 2 => D.s_pos k.val ω) * (1 : ℝ) := by
        funext ω; rw [one_mul, mul_one, hX_pos 0 ω, hX_pos 1 ω]; dsimp [ψ_s, B2]
        by_cases h0 : D.s_pos 0 ω ≤ (q : ℝ)
        · by_cases h1 : D.s_pos 1 ω ≤ (q : ℝ)
          · have hm : (fun k : Fin 2 => D.s_pos k.val ω) ∈ Set.pi Set.univ (fun _ : Fin 2 => Set.Iic (q : ℝ)) :=
              fun k _ => by fin_cases k; exacts [h0, h1]
            rw [Set.indicator_of_mem (Set.mem_Iic.mpr h0), Set.indicator_of_mem (Set.mem_Iic.mpr h1), Set.indicator_of_mem hm]; ring
          · have hnm : (fun k : Fin 2 => D.s_pos k.val ω) ∉ Set.pi Set.univ (fun _ : Fin 2 => Set.Iic (q : ℝ)) := fun h => h1 (h 1 trivial)
            rw [Set.indicator_of_notMem (show D.s_pos 1 ω ∉ Set.Iic (q : ℝ) from h1), Set.indicator_of_notMem hnm]; ring
        · have hnm : (fun k : Fin 2 => D.s_pos k.val ω) ∉ Set.pi Set.univ (fun _ : Fin 2 => Set.Iic (q : ℝ)) := fun h => h0 (h 0 trivial)
          rw [Set.indicator_of_notMem (show D.s_pos 0 ω ∉ Set.Iic (q : ℝ) from h0), Set.indicator_of_notMem hnm]; ring
      rw [hl, hcu]
      refine integral_congr_ae (D.intervals_lt.mono fun ω ⟨hL, hR⟩ => ?_)
      dsimp only
      have hR_pos : 0 < D.bR ω - D.aR ω := sub_pos.mpr hR
      have hvolR : ((D.bR ω - D.aR ω) ^ (-((2 : ℕ) : ℤ))) *
          (∫ _xt in Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (D.aR ω) (D.bR ω)), (1 : ℝ)) = 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_pi_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Real.volume_Ioo, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR_pos.le,
          zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero 2 hR_pos.ne')]
      have hvolL : ((D.bL ω - D.aL ω) ^ (-((2 : ℕ) : ℤ))) *
          (∫ xs in Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (D.aL ω) (D.bL ω)), ψ_s xs) = (uL q (D.iv ω)) ^ 2 := by
        rw [setIntegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Iic),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, Set.inter_comm,
          ← Set.pi_inter_distrib, volume_pi_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ENNReal.toReal_pow, zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, huL_vol q hL]
        dsimp [uL, iv]; simp [hL]
      rw [one_mul, hvolR, mul_one, hvolL]
    have hsq_le : ∀ n : ℕ, 1 ≤ n →
        ∫ ω, (empAvg X n ω - uL q (D.iv ω)) ^ 2 ∂D.π ≤ 1 / (n : ℝ) := by
      intro n hn
      have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
      have hint_XX : ∀ i j, Integrable (fun ω => X i ω * X j ω) D.π := fun i j =>
        integrable_of_abs_le D.π ((D.measurable_indL _ i).mul (D.measurable_indL _ j)) 1 fun ω => by
          rw [abs_of_nonneg (mul_nonneg (D.indL_nonneg _ _ _) (D.indL_nonneg _ _ _))]
          exact (mul_le_mul (D.indL_le_one _ _ _) (D.indL_le_one _ _ _)
            (D.indL_nonneg _ _ _) zero_le_one).trans_eq (mul_one 1)
      have hint_uX : ∀ i, Integrable (fun ω => uL q (D.iv ω) * X i ω) D.π := fun i =>
        integrable_of_abs_le D.π (((huL_meas q).comp D.measurable_iv).mul (D.measurable_indL _ i)) 1
          fun ω => by
            rw [abs_of_nonneg (mul_nonneg (huL_Icc q _).1 (D.indL_nonneg _ _ _))]
            exact (mul_le_mul (huL_Icc q _).2 (D.indL_le_one _ _ _)
              (D.indL_nonneg _ _ _) zero_le_one).trans_eq (mul_one 1)
      have hint_uu : Integrable (fun ω => (uL q (D.iv ω)) ^ 2) D.π :=
        integrable_of_abs_le D.π (((huL_meas q).comp D.measurable_iv).pow_const 2) 1 fun ω => by
          rw [abs_of_nonneg (sq_nonneg _), sq]
          exact (mul_le_mul (huL_Icc q _).2 (huL_Icc q _).2 (huL_Icc q _).1 zero_le_one).trans_eq (mul_one 1)
      have hint_avg_sq : Integrable (fun ω => (empAvg X n ω) ^ 2) D.π :=
        integrable_of_abs_le D.π ((measurable_empAvg (D.measurable_indL (some q, none)) n).pow_const 2) 1 fun ω => by
          have hm := empAvg_mem_Icc (D.indL_nonneg (some q, none)) (D.indL_le_one (some q, none)) hn ω
          rw [abs_of_nonneg (sq_nonneg _), sq]
          exact (mul_le_mul hm.2 hm.2 hm.1 zero_le_one).trans_eq (mul_one 1)
      have hint_avg_u : Integrable (fun ω => uL q (D.iv ω) * empAvg X n ω) D.π :=
        integrable_of_abs_le D.π
          (((huL_meas q).comp D.measurable_iv).mul (measurable_empAvg (D.measurable_indL (some q, none)) n)) 1
          fun ω => by
            have hm := empAvg_mem_Icc (D.indL_nonneg (some q, none)) (D.indL_le_one (some q, none)) hn ω
            rw [abs_of_nonneg (mul_nonneg (huL_Icc q (D.iv ω)).1 hm.1)]
            exact (mul_le_mul (huL_Icc q (D.iv ω)).2 hm.2 hm.1 zero_le_one).trans_eq (mul_one 1)
      have h_avg_u_eq : ∫ ω, (uL q (D.iv ω) * empAvg X n ω) ∂D.π =
          ∫ ω, (uL q (D.iv ω)) ^ 2 ∂D.π := by
        have hexp : (fun ω => uL q (D.iv ω) * empAvg X n ω) =
            fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, uL q (D.iv ω) * X i ω := by
          funext ω; simp only [empAvg, hn0, ↓reduceIte]; rw [mul_left_comm, Finset.mul_sum]
        rw [hexp, integral_const_mul, integral_finsetSum _ fun i _ => hint_uX i]
        simp_rw [hcross_u, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      have h_avg_sq_le : ∫ ω, (empAvg X n ω) ^ 2 ∂D.π ≤
          1 / (n : ℝ) + ∫ ω, (uL q (D.iv ω)) ^ 2 ∂D.π := by
        have hexp : (fun ω => (empAvg X n ω) ^ 2) =
            fun ω => ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) *
              ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X i ω * X j ω := by
          funext ω; simp only [empAvg, hn0, ↓reduceIte, sq]
          have hmul : ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) *
              ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, X j ω) =
              ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) *
                ((∑ i ∈ Finset.range n, X i ω) * ∑ j ∈ Finset.range n, X j ω) := by ring
          rw [hmul, Finset.sum_mul]; congr 1
          exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        rw [hexp, integral_const_mul, integral_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => hint_XX i j]
        let c₂ := ∫ ω, (uL q (D.iv ω)) ^ 2 ∂D.π
        have hc2_nn : 0 ≤ c₂ := integral_nonneg fun _ => sq_nonneg _
        have hrow : ∀ i ∈ Finset.range n,
            (∫ ω, (∑ j ∈ Finset.range n, X i ω * X j ω) ∂D.π) ≤ 1 + ((n : ℝ) - 1) * c₂ := by
          intro i hi
          rw [integral_finsetSum _ fun j _ => hint_XX i j, ← Finset.add_sum_erase _ _ hi]
          have hdiag_le : ∫ ω, X i ω * X i ω ∂D.π ≤ 1 :=
            (integral_mono (hint_XX i i) (integrable_const 1) fun ω =>
              (mul_le_mul (D.indL_le_one _ _ _) (D.indL_le_one _ _ _)
                (D.indL_nonneg _ _ _) zero_le_one).trans_eq (mul_one 1)).trans_eq (by simp)
          have hoff : ∑ j ∈ (Finset.range n).erase i, (∫ ω, X i ω * X j ω ∂D.π) = ((n : ℝ) - 1) * c₂ := by
            have hc : ∑ j ∈ (Finset.range n).erase i, (∫ ω, X i ω * X j ω ∂D.π) =
                ∑ _j ∈ (Finset.range n).erase i, c₂ :=
              Finset.sum_congr rfl fun j hj => hcross_XX i j (Finset.ne_of_mem_erase hj).symm
            rw [hc, Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_range,
              nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
          rw [hoff]; linarith
        have hsum_le : (∑ i ∈ Finset.range n, ∫ ω, (∑ j ∈ Finset.range n, X i ω * X j ω) ∂D.π) ≤
            (n : ℝ) * (1 + ((n : ℝ) - 1) * c₂) :=
          (Finset.sum_le_sum hrow).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
        calc ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) *
              ∑ i ∈ Finset.range n, ∫ ω, (∑ j ∈ Finset.range n, X i ω * X j ω) ∂D.π
            ≤ ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ((n : ℝ) * (1 + ((n : ℝ) - 1) * c₂)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 1 / (n : ℝ) + c₂ - c₂ / (n : ℝ) := by have := hn_pos.ne'; field_simp; ring
          _ ≤ 1 / (n : ℝ) + c₂ := by linarith [div_nonneg hc2_nn hn_pos.le]
      have hint_sub2 : Integrable
          (fun ω => (empAvg X n ω) ^ 2 - 2 * (uL q (D.iv ω) * empAvg X n ω)) D.π :=
        Integrable.sub hint_avg_sq (hint_avg_u.const_mul 2)
      have hexp2 : (fun ω => (empAvg X n ω - uL q (D.iv ω)) ^ 2) =
          fun ω => ((empAvg X n ω) ^ 2 - 2 * (uL q (D.iv ω) * empAvg X n ω)) +
            (uL q (D.iv ω)) ^ 2 := by funext ω; ring
      rw [hexp2, integral_add hint_sub2 hint_uu,
        integral_sub hint_avg_sq (hint_avg_u.const_mul 2), integral_const_mul, h_avg_u_eq]
      linarith
    have hm_diff : Measurable (fun ω => |empLim X ω - uL q (D.iv ω)|) :=
      continuous_abs.measurable.comp
        ((measurable_empLim (D.measurable_indL (some q, none))).sub ((huL_meas q).comp D.measurable_iv))
    have hint_diff : Integrable (fun ω => |empLim X ω - uL q (D.iv ω)|) D.π :=
      integrable_of_abs_le D.π hm_diff 2 fun ω => by
        have h1 := empLim_mem_Icc X ω; have h2 := huL_Icc q (D.iv ω)
        rw [abs_abs]; exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1]; linarith [h1.2, h2.2])
    have hint0 : ∫ ω, |empLim X ω - uL q (D.iv ω)| ∂D.π = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (integral_nonneg fun _ => abs_nonneg _)
      rw [zero_add]
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (D.tendsto_L1_indL (some q, none)) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / ε ^ 2 + 1)
      let n := max N₁ N₂ + 1
      have hn1 : 1 ≤ n := by omega
      have h1 : ∫ ω, |empAvg X n ω - empLim X ω| ∂D.π ≤ ε / 2 := by
        have hd := hN₁ n (by dsimp [n]; omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hd
        exact hd.le
      have hint_e1 : Integrable (fun ω => |empAvg X n ω - empLim X ω|) D.π :=
        integrable_of_abs_le D.π
          (continuous_abs.measurable.comp
            ((measurable_empAvg (D.measurable_indL (some q, none)) n).sub
              (measurable_empLim (D.measurable_indL (some q, none))))) 2
          fun ω => by
            have hm := empAvg_mem_Icc (D.indL_nonneg (some q, none)) (D.indL_le_one (some q, none)) hn1 ω
            have hl_m := empLim_mem_Icc X ω
            rw [abs_abs]; exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg hm.1, abs_of_nonneg hl_m.1]; linarith [hm.2, hl_m.2])
      have hint_e2 : Integrable (fun ω => |empAvg X n ω - uL q (D.iv ω)|) D.π :=
        integrable_of_abs_le D.π
          (continuous_abs.measurable.comp
            ((measurable_empAvg (D.measurable_indL (some q, none)) n).sub ((huL_meas q).comp D.measurable_iv))) 2
          fun ω => by
            have hm := empAvg_mem_Icc (D.indL_nonneg (some q, none)) (D.indL_le_one (some q, none)) hn1 ω
            have hu_m := huL_Icc q (D.iv ω)
            rw [abs_abs]; exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg hm.1, abs_of_nonneg hu_m.1]; linarith [hm.2, hu_m.2])
      have h2 : ∫ ω, |empAvg X n ω - uL q (D.iv ω)| ∂D.π ≤ ε / 2 := by
        have h_amgm : ∀ x : ℝ, |x| ≤ ε / 4 + x ^ 2 / ε := fun x => by
          have hsq : 2 * (ε / 2) * |x| ≤ (ε / 2) ^ 2 + x ^ 2 := by
            have : |x| ^ 2 = x ^ 2 := sq_abs x; linarith [sq_nonneg (|x| - ε / 2)]
          calc |x| = (ε * |x|) / ε := (mul_div_cancel_left₀ _ hε.ne').symm
            _ ≤ ((ε / 2) ^ 2 + x ^ 2) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
            _ = ε / 4 + x ^ 2 / ε := by field_simp; ring
        have hint_s : Integrable (fun ω => (empAvg X n ω - uL q (D.iv ω)) ^ 2) D.π :=
          integrable_of_abs_le D.π
            (((measurable_empAvg (D.measurable_indL (some q, none)) n).sub ((huL_meas q).comp D.measurable_iv)).pow_const 2) 4
            fun ω => by
              have hm := empAvg_mem_Icc (D.indL_nonneg (some q, none)) (D.indL_le_one (some q, none)) hn1 ω
              have hu_m := huL_Icc q (D.iv ω)
              have hb : |empAvg X n ω - uL q (D.iv ω)| ≤ 2 :=
                (abs_sub _ _).trans (by
                  rw [abs_of_nonneg hm.1, abs_of_nonneg hu_m.1]; linarith [hm.2, hu_m.2])
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
              calc |empAvg X n ω - uL q (D.iv ω)| ^ 2 ≤ 2 ^ 2 := by
                    rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) hb
                _ = 4 := by norm_num
        calc ∫ ω, |empAvg X n ω - uL q (D.iv ω)| ∂D.π
            ≤ ∫ ω, (ε / 4 + (empAvg X n ω - uL q (D.iv ω)) ^ 2 / ε) ∂D.π :=
              integral_mono hint_e2 ((integrable_const _).add (hint_s.div_const _)) fun _ => h_amgm _
          _ = ε / 4 + (∫ ω, (empAvg X n ω - uL q (D.iv ω)) ^ 2 ∂D.π) / ε := by
              rw [integral_add (integrable_const _) (hint_s.div_const _), integral_const,
                probReal_univ, one_smul, integral_div]
          _ ≤ ε / 4 + (1 / (n : ℝ)) / ε :=
              add_le_add le_rfl (div_le_div_of_nonneg_right (hsq_le n hn1) hε.le)
          _ ≤ ε / 2 := by
              have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
              have hn_gt : 4 / ε ^ 2 < (n : ℝ) := by
                have : (N₂ : ℝ) < (n : ℝ) := by exact_mod_cast (by dsimp [n]; omega : N₂ < n)
                linarith
              have hdiv : 1 / ((n : ℝ) * ε) ≤ ε / 4 := by
                rw [div_le_div_iff₀ (mul_pos hn_pos hε) (by norm_num : (0 : ℝ) < 4)]
                have h3 : 4 < (n : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn_gt
                nlinarith
              rw [div_div]; linarith
      calc ∫ ω, |empLim X ω - uL q (D.iv ω)| ∂D.π
          ≤ ∫ ω, (|empAvg X n ω - empLim X ω| + |empAvg X n ω - uL q (D.iv ω)|) ∂D.π :=
            integral_mono hint_diff (hint_e1.add hint_e2) fun ω => by
              rw [abs_sub_comm (empAvg X n ω) (empLim X ω)]; exact abs_sub_le _ _ _
        _ = (∫ ω, |empAvg X n ω - empLim X ω| ∂D.π) + ∫ ω, |empAvg X n ω - uL q (D.iv ω)| ∂D.π :=
            integral_add hint_e1 hint_e2
        _ ≤ ε := by linarith
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => abs_nonneg _) hint_diff).mp hint0] with ω hω
    exact sub_eq_zero.mp (abs_eq_zero.mp hω)
  have hae_push : ∀ᵐ h ∂(D.π.map D.tailMap),
      h.1.1 < h.1.2.1 ∧ ∀ q : ℚ, h.2.1 (some q, none) = uL q h.1 := by
    rw [ae_map_iff D.measurable_tailMap.aemeasurable]
    · filter_upwards [D.intervals_lt, ae_all_iff.mpr hae_emp] with ω hlt hq
      exact ⟨hlt.1, hq⟩
    · have hset : { x : TailSpace | x.1.1 < x.1.2.1 ∧ ∀ q : ℚ, x.2.1 (some q, none) = uL q x.1 } =
          { x : TailSpace | x.1.1 < x.1.2.1 } ∩
            ⋂ q : ℚ, { x : TailSpace | x.2.1 (some q, none) = uL q x.1 } := by
        ext x; simp
      rw [hset]
      exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (MeasurableSet.iInter fun q =>
          measurableSet_eq_fun (by fun_prop) ((huL_meas q).comp measurable_fst))
  filter_upwards [hae_push, D.ae_kernel_apply_markCutSet] with h ⟨hlt, hq_eq⟩ ⟨hkerL, _⟩
  refine ⟨hlt, ?_⟩
  have : IsProbabilityMeasure ((D.μ_H h).map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
  refine ext_of_generate_finite (Set.range ratCutSet) generateFrom_range_ratCutSet.symm
    isPiSystem_range_ratCutSet (fun s hs => ?_) (by simp)
  rcases hs with ⟨o, rfl⟩
  cases o with
  | none => simp [ratCutSet]
  | some q =>
      rw [ratCutSet_some, Measure.map_apply measurable_fst measurableSet_Iic]
      have hpre : Prod.fst ⁻¹' Set.Iic (q : ℝ) = markCutSet (α := α_L) (some q, none) :=
        (markCutSet_pos_only q).symm
      rw [hpre, hkerL (some q, none), hq_eq q, unifIooMeasure_Iic_of_lt hlt (q : ℝ), huL_vol q hlt]
      dsimp [uL]; simp [hlt]

/-- Almost surely under `D.π.map D.tailMap`, both position marginals are uniform on `(aL, bL)` and
`(aR, bR)`. -/
theorem ae_fst_kernel_eq_unif :
    ∀ᵐ h ∂(D.π.map D.tailMap),
      h.1.1 < h.1.2.1 ∧ h.1.2.2.1 < h.1.2.2.2 ∧
      (D.μ_H h).map Prod.fst = unifIooMeasure h.1.1 h.1.2.1 ∧
      (D.ν_H h).map Prod.fst = unifIooMeasure h.1.2.2.1 h.1.2.2.2 := by
  let sw : TailSpace → TailSpace := fun h => ((h.1.2.2.1, h.1.2.2.2, h.1.1, h.1.2.1), h.2.2, h.2.1)
  have hsw : Measurable sw := by fun_prop
  have htail_symm : D.symm.tailMap = sw ∘ D.tailMap := rfl
  have haeR : ∀ᵐ h ∂(D.π.map D.tailMap),
      h.1.2.2.1 < h.1.2.2.2 ∧ (D.symm.μ_H (sw h)).map Prod.fst = unifIooMeasure h.1.2.2.1 h.1.2.2.2 := by
    have h : ∀ᵐ h ∂(D.π.map (sw ∘ D.tailMap)),
        h.1.1 < h.1.2.1 ∧ (D.symm.μ_H h).map Prod.fst = unifIooMeasure h.1.1 h.1.2.1 :=
      D.symm.ae_fst_μ_H_eq_unif
    rw [← Measure.map_map hsw D.measurable_tailMap] at h
    exact ae_of_ae_map hsw.aemeasurable h
  have hν_eq : D.ν_H =ᵐ[D.π.map D.tailMap] D.symm.μ_H.comap sw hsw := by
    refine condDistrib_ae_eq_of_measure_eq_compProd D.measurable_tailMap.aemeasurable
      (D.measurable_col 0).aemeasurable ?_
    ext S hS
    have hcomp := compProd_map_condDistrib (μ := D.π) (X := D.symm.tailMap) (Y := D.symm.row 0)
      D.symm.measurable_tailMap.aemeasurable (D.symm.measurable_row 0).aemeasurable
    have hmap_sw : D.π.map D.symm.tailMap = (D.π.map D.tailMap).map sw := by
      rw [htail_symm, ← Measure.map_map hsw D.measurable_tailMap]
    let swP : TailSpace × (ℝ × α_R) → TailSpace × (ℝ × α_R) := fun w => (sw w.1, w.2)
    have hswP : Measurable swP := by fun_prop
    have h1 := congrArg (fun μ => (μ.map swP) S) hcomp.symm
    rw [Measure.map_map hswP (D.symm.measurable_tailMap.prodMk (D.symm.measurable_row 0))] at h1
    have hfun : swP ∘ (fun a => (D.symm.tailMap a, D.symm.row 0 a)) =
        fun a => (D.tailMap a, D.col 0 a) := rfl
    rw [hfun] at h1
    rw [h1, Measure.map_apply hswP hS, Measure.compProd_apply (hswP hS), hmap_sw,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hswP hS)) hsw, Measure.compProd_apply hS]
    rfl
  filter_upwards [D.ae_fst_μ_H_eq_unif, haeR, hν_eq] with h ⟨hL_lt, hL_eq⟩ ⟨hR_lt, hR_eq⟩ hν
  refine ⟨hL_lt, hR_lt, hL_eq, ?_⟩
  rw [hν, Kernel.comap_apply, hR_eq]

/-- **Cross-Null Avoidance (Row Mark × Column Position)**:
For any measurable bad set `Bad : Set (α_L × ℝ)` whose `t`-fibers at `markL 0 ω` are Lebesgue-null
`D.π`-almost surely, `(D.markL i ω, D.t_pos j ω) ∉ Bad` holds `D.π`-almost surely at EVERY `(i, j)`. -/
theorem ae_avoid_cross_null_L {Bad : Set (α_L × ℝ)} (hBad : MeasurableSet Bad)
    (hnull : ∀ᵐ ω ∂D.π, volume { t : ℝ | (D.markL 0 ω, t) ∈ Bad } = 0) (i j : ℕ) :
    ∀ᵐ ω ∂D.π, (D.markL i ω, D.t_pos j ω) ∉ Bad := by
  have hcomp0 := compProd_map_condDistrib (μ := D.π) (X := D.tailMap) (Y := D.row 0)
    D.measurable_tailMap.aemeasurable (D.measurable_row 0).aemeasurable
  let N_fib : Set (ℝ × α_L) := { r | volume { t : ℝ | (r.2, t) ∈ Bad } ≠ 0 }
  have hN_meas : MeasurableSet N_fib :=
    (((measurable_measure_prodMk_left hBad).comp measurable_snd) (measurableSet_singleton 0)).compl
  have hzero_prod : ((D.π.map D.tailMap) ⊗ₘ D.μ_H) (Set.univ ×ˢ N_fib) = 0 := by
    unfold μ_H
    rw [hcomp0, Measure.map_apply (D.measurable_tailMap.prodMk (D.measurable_row 0))
      (MeasurableSet.univ.prod hN_meas)]
    have hsub : (fun a => (D.tailMap a, D.row 0 a)) ⁻¹' (Set.univ ×ˢ N_fib) =
        { ω | volume { t : ℝ | (D.markL 0 ω, t) ∈ Bad } ≠ 0 } := by ext ω; simp [N_fib, row]
    rw [hsub]; exact ae_iff.mp hnull
  rw [Measure.compProd_apply_prod MeasurableSet.univ hN_meas, setLIntegral_univ,
    lintegral_eq_zero_iff (D.μ_H.measurable_coe hN_meas)] at hzero_prod
  let K_L := i + 1; let K_R := j + 1
  let i_f : Fin K_L := ⟨i, Nat.lt_succ_self i⟩; let j_f : Fin K_R := ⟨j, Nat.lt_succ_self j⟩
  let Ev : Set (TailSpace × (Fin K_L → ℝ × α_L) × (Fin K_R → ℝ × α_R)) :=
    { w | ((w.2.1 i_f).2, (w.2.2 j_f).1) ∈ Bad }
  have hEv_meas : MeasurableSet Ev :=
    ((measurable_snd.comp ((measurable_pi_apply i_f).comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_fst.comp ((measurable_pi_apply j_f).comp (measurable_snd.comp measurable_snd)))) hBad
  have hΦ_meas : Measurable (fun ω => (D.tailMap ω,
      (fun k : Fin K_L => D.row k.val ω), (fun k : Fin K_R => D.col k.val ω))) :=
    D.measurable_tailMap.prodMk
      ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk
        (measurable_pi_iff.mpr fun _ => D.measurable_col _))
  rw [ae_iff]
  have hpre : { ω | ¬ (D.markL i ω, D.t_pos j ω) ∉ Bad } =
      (fun ω => (D.tailMap ω,
        (fun k : Fin K_L => D.row k.val ω), (fun k : Fin K_R => D.col k.val ω))) ⁻¹' Ev := by
    ext ω; simp [Ev, i_f, j_f, row, col]
  rw [hpre, ← Measure.map_apply hΦ_meas hEv_meas, D.disintegrate_fin K_L K_R,
    Measure.compProd_apply hEv_meas, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hEv_meas)]
  filter_upwards [hzero_prod, D.ae_fst_kernel_eq_unif] with h hfib ⟨_, hR_lt, _, hν_unif⟩
  let πL : (Fin K_L → ℝ × α_L) → α_L := fun u => (u i_f).2
  let πR : (Fin K_R → ℝ × α_R) → ℝ := fun v => (v j_f).1
  have hπL : Measurable πL := measurable_snd.comp (measurable_pi_apply i_f)
  have hπR : Measurable πR := measurable_fst.comp (measurable_pi_apply j_f)
  have hsec : Prod.mk h ⁻¹' Ev = (Prod.map πL πR) ⁻¹' Bad := rfl
  rw [hsec, Kernel.prod_apply, ← Measure.map_apply (hπL.prodMap hπR) hBad,
    ← Measure.map_prod_map _ _ hπL hπR]
  have hmapL : (kernelPiFin D.μ_H K_L h).map πL = (D.μ_H h).map Prod.snd := by
    change (kernelPiFin D.μ_H K_L h).map (Prod.snd ∘ Function.eval i_f) = _
    rw [← Measure.map_map measurable_snd (measurable_pi_apply i_f), kernelPiFin_apply,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin K_L => D.μ_H h) i_f).map_eq]
  have hmapR : (kernelPiFin D.ν_H K_R h).map πR = unifIooMeasure h.1.2.2.1 h.1.2.2.2 := by
    change (kernelPiFin D.ν_H K_R h).map (Prod.fst ∘ Function.eval j_f) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply j_f), kernelPiFin_apply,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin K_R => D.ν_H h) j_f).map_eq, hν_unif]
  rw [hmapL, hmapR]
  have : IsProbabilityMeasure ((D.μ_H h).map Prod.snd) := ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; simp⟩
  change (((D.μ_H h).map Prod.snd).prod (unifIooMeasure h.1.2.2.1 h.1.2.2.2)) Bad = 0
  rw [Measure.prod_apply hBad, lintegral_eq_zero_iff (measurable_measure_prodMk_left hBad)]
  change ∀ᵐ x ∂((D.μ_H h).map Prod.snd), unifIooMeasure h.1.2.2.1 h.1.2.2.2 (Prod.mk x ⁻¹' Bad) = 0
  rw [ae_map_iff measurable_snd.aemeasurable]
  · filter_upwards [ae_iff.mpr (by simpa using hfib : D.μ_H h { r | ¬ r ∉ N_fib } = 0)] with r hr
    exact unifIooMeasure_null_of_volume_null hR_lt (not_not.mp hr)
  · exact (measurable_measure_prodMk_left hBad) (measurableSet_singleton 0)

/-- **Cross-Null Avoidance (Column Mark × Row Position)**:
Symmetric counterpart of `ae_avoid_cross_null_L`. -/
theorem ae_avoid_cross_null_R {Bad : Set (α_R × ℝ)} (hBad : MeasurableSet Bad)
    (hnull : ∀ᵐ ω ∂D.π, volume { s : ℝ | (D.markR 0 ω, s) ∈ Bad } = 0) (i j : ℕ) :
    ∀ᵐ ω ∂D.π, (D.markR j ω, D.s_pos i ω) ∉ Bad :=
  D.symm.ae_avoid_cross_null_L hBad hnull j i

lemma ae_s_pos_ne {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) : ∀ᵐ ω ∂D.π, D.s_pos i₁ ω ≠ D.s_pos i₂ ω := by
  let K := max i₁ i₂ + 1
  let k₁ : Fin K := ⟨i₁, by omega⟩; let k₂ : Fin K := ⟨i₂, by omega⟩
  have hk_ne : k₁ ≠ k₂ := fun h => hne (congrArg Fin.val h)
  let Diag : Set (TailSpace × (Fin K → ℝ × α_L) × (Fin 0 → ℝ × α_R)) := { w | (w.2.1 k₁).1 = (w.2.1 k₂).1 }
  have hDiag : MeasurableSet Diag := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hΦ : Measurable (fun ω => (D.tailMap ω, (fun k : Fin K => D.row k.val ω), (fun k : Fin 0 => D.col k.val ω))) :=
    D.measurable_tailMap.prodMk ((measurable_pi_iff.mpr fun _ => D.measurable_row _).prodMk (measurable_pi_iff.mpr fun _ => D.measurable_col _))
  rw [ae_iff]
  have hpre : { ω | ¬ D.s_pos i₁ ω ≠ D.s_pos i₂ ω } = (fun ω => (D.tailMap ω, (fun k : Fin K => D.row k.val ω), (fun k : Fin 0 => D.col k.val ω))) ⁻¹' Diag := by
    ext ω; simp [Diag, k₁, k₂, row]
  rw [hpre, ← Measure.map_apply hΦ hDiag, D.disintegrate_fin K 0, Measure.compProd_apply hDiag,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hDiag)]
  filter_upwards [D.ae_fst_μ_H_eq_unif] with h ⟨hlt, hμ_unif⟩
  rw [Kernel.prod_apply]
  have hsec : Prod.mk h ⁻¹' Diag = { u : Fin K → ℝ × α_L | (u k₁).1 = (u k₂).1 } ×ˢ Set.univ := by
    ext ⟨u, _⟩; simp [Diag]
  rw [hsec, Measure.prod_prod, measure_univ, mul_one, kernelPiFin_apply]
  let e2 : (Fin K → ℝ × α_L) → ℝ × ℝ := fun u => ((u k₁).1, (u k₂).1)
  have he2 : Measurable e2 := by fun_prop
  have hm_d2 : MeasurableSet { p : ℝ × ℝ | p.1 = p.2 } := measurableSet_eq_fun measurable_fst measurable_snd
  change ((Measure.pi fun _ : Fin K => D.μ_H h)) (e2 ⁻¹' { p : ℝ × ℝ | p.1 = p.2 }) = 0
  rw [← Measure.map_apply he2 hm_d2]
  have hmap_e2 : (Measure.pi fun _ : Fin K => D.μ_H h).map e2 =
      (unifIooMeasure h.1.1 h.1.2.1).prod (unifIooMeasure h.1.1 h.1.2.1) := by
    have : IsProbabilityMeasure ((Measure.pi fun _ : Fin K => D.μ_H h).map e2) :=
      ⟨by rw [Measure.map_apply he2 MeasurableSet.univ]; simp⟩
    let Box2 := Set.image2 (· ×ˢ ·) (Set.range ratCutSet) (Set.range ratCutSet)
    have hB2_pi : IsPiSystem Box2 := by
      rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ ⟨⟨x, y⟩, h1, h2⟩
      rw [Set.prod_inter_prod]
      exact ⟨_, isPiSystem_range_ratCutSet _ ha₁ _ ha₂ ⟨x, h1.1, h2.1⟩,
        _, isPiSystem_range_ratCutSet _ hb₁ _ hb₂ ⟨y, h1.2, h2.2⟩, rfl⟩
    have hB2_gen : (Prod.instMeasurableSpace : MeasurableSpace (ℝ × ℝ)) =
        MeasurableSpace.generateFrom Box2 :=
      (generateFrom_eq_prod generateFrom_range_ratCutSet generateFrom_range_ratCutSet
        isCountablySpanning_range_ratCutSet isCountablySpanning_range_ratCutSet).symm
    refine ext_of_generate_finite Box2 hB2_gen hB2_pi (fun S hS => ?_) (by simp)
    rcases hS with ⟨_, ⟨o₁, rfl⟩, _, ⟨o₂, rfl⟩, rfl⟩
    rw [Measure.map_apply he2 ((measurableSet_ratCutSet o₁).prod (measurableSet_ratCutSet o₂)),
      Measure.prod_prod]
    let t : Fin K → Set (ℝ × α_L) := fun k =>
      if k = k₁ then Prod.fst ⁻¹' ratCutSet o₁
      else if k = k₂ then Prod.fst ⁻¹' ratCutSet o₂ else Set.univ
    have hpre_pi : e2 ⁻¹' (ratCutSet o₁ ×ˢ ratCutSet o₂) = Set.univ.pi t := by
      ext u; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, e2, t]
      refine ⟨fun ⟨h1, h2⟩ k => ?_, fun hk => ?_⟩
      · split_ifs with hc1 hc2
        · subst hc1; exact h1
        · subst hc2; exact h2
        · trivial
      · have h1 := hk k₁; have h2 := hk k₂
        simp only [↓reduceIte, hk_ne.symm] at h1 h2; exact ⟨h1, h2⟩
    rw [hpre_pi, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁),
      ← Finset.mul_prod_erase (Finset.univ.erase k₁) _
        (Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ k₂⟩)]
    have hrest : ∏ k ∈ ((Finset.univ.erase k₁).erase k₂), D.μ_H h (t k) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hk2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [t, hk1, hk2]
    rw [hrest, mul_one]
    have ht1 : D.μ_H h (t k₁) = unifIooMeasure h.1.1 h.1.2.1 (ratCutSet o₁) := by
      simp only [t, ↓reduceIte]
      rw [← Measure.map_apply measurable_fst (measurableSet_ratCutSet o₁), hμ_unif]
    have ht2 : D.μ_H h (t k₂) = unifIooMeasure h.1.1 h.1.2.1 (ratCutSet o₂) := by
      simp only [t, hk_ne.symm, ↓reduceIte]
      rw [← Measure.map_apply measurable_fst (measurableSet_ratCutSet o₂), hμ_unif]
    rw [ht1, ht2]
  rw [hmap_e2, Measure.prod_apply hm_d2]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm_d2)).mpr
    (Eventually.of_forall fun x => ?_)
  dsimp only
  have hsing : Prod.mk x ⁻¹' { p : ℝ × ℝ | p.1 = p.2 } = {x} := by ext y; simp [eq_comm]
  rw [hsing]; exact unifIooMeasure_null_of_volume_null hlt Real.volume_singleton

/-- Almost surely under `D.π`, all row positions `(s_pos i)` are pairwise distinct and all column
positions `(t_pos j)` are pairwise distinct (`R25` Proof L87). -/
theorem ae_distinct_positions :
    ∀ᵐ ω ∂D.π,
      (∀ i₁ i₂ : ℕ, i₁ ≠ i₂ → D.s_pos i₁ ω ≠ D.s_pos i₂ ω) ∧
      (∀ j₁ j₂ : ℕ, j₁ ≠ j₂ → D.t_pos j₁ ω ≠ D.t_pos j₂ ω) := by
  rw [eventually_and]
  exact ⟨ae_all_iff.mpr fun i₁ => ae_all_iff.mpr fun i₂ => by
      by_cases h : i₁ = i₂
      · exact Eventually.of_forall fun _ hne => False.elim (hne h)
      · exact (D.ae_s_pos_ne h).mono fun _ h1 _ => h1,
    ae_all_iff.mpr fun j₁ => ae_all_iff.mpr fun j₂ => by
      by_cases h : j₁ = j₂
      · exact Eventually.of_forall fun _ hne => False.elim (hne h)
      · exact (D.symm.ae_s_pos_ne h).mono fun _ h1 _ => h1⟩

end TwoListExchangeableData

end SmallParameterStandardMap.R27.Step2
