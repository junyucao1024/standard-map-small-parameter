module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c1b_KLPowRef

@[expose] public section

/-!
# `R18` Step 8c1: `R13` Part 1 (`J_m(μ) ≤ m² I(R; C)` & Replication Inequality)

Proves Part 1 of `R13` (`e15894a278915635`):
1. `pairCouplingCost m μ`: infimal KL cost `J_m(μ)` of an `m × m` coupling with every `(R_i, C_j)`
   having law `μ`.
2. `exists_pairCoupling_le_sq_mutInfo` & `pairCouplingCost_le_sq_mutInfo`:
   `J_m(μ) ≤ m² I(R; C)` (available even when `I(R; C) = ⊤`).
3. `pairCouplingCost_replication_ineq` (`R13` L19–22):
   `∑_a P(A = a) J_m(L(R, C | A = a)) + m (I(R; A) + I(C; A)) ≤ J_0 + H(A_mat)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- Infimal KL cost `J_m(μ)` of an `m × m` shared-label coupling of `(R_1..R_m, C_1..C_m)` whose
every pair `(R_i, C_j)` has law `μ` (`R13` L15–17). -/
def pairCouplingCost {R C : Type*} [MeasurableSpace R] [MeasurableSpace C]
    (m : ℕ) (μ : Measure (R × C)) : ℝ≥0∞ :=
  ⨅ (μ_arr : Measure ((Fin m → R) × (Fin m → C))) (_ : IsProbabilityMeasure μ_arr)
    (_ : ∀ i j : Fin m, μ_arr.map (fun rc => (rc.1 i, rc.2 j)) = μ),
    klDiv μ_arr ((measPow μ.fst m).prod (measPow μ.snd m))

/-- **Existence of an `m × m` coupling with KL cost `≤ m² I(R; C)`** (`R13` L17 & L49),
valid even when `I(R; C) = ⊤`. -/
theorem exists_pairCoupling_le_sq_mutInfo {R C : Type*} [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (m : ℕ) (μ : Measure (R × C)) [IsProbabilityMeasure μ] :
    ∃ μ_arr : Measure ((Fin m → R) × (Fin m → C)),
      IsProbabilityMeasure μ_arr ∧
      (∀ i j : Fin m, μ_arr.map (fun rc => (rc.1 i, rc.2 j)) = μ) ∧
      klDiv μ_arr ((measPow μ.fst m).prod (measPow μ.snd m)) ≤ (m : ℝ≥0∞) ^ 2 * mutInfo μ := by
  let p := μ.fst
  let q := μ.snd
  let ν₁ : Measure (R × (Fin m → C)) := p ⊗ₘ kernelPow μ.condKernel m
  have _hν₁P : IsProbabilityMeasure ν₁ := by dsimp [ν₁]; infer_instance
  let ν₁s : Measure ((Fin m → C) × R) := measSwap ν₁
  have _hν₁sP : IsProbabilityMeasure ν₁s := by dsimp [ν₁s]; infer_instance
  let ν₂ : Measure ((Fin m → C) × (Fin m → R)) := ν₁s.fst ⊗ₘ kernelPow ν₁s.condKernel m
  have _hν₂P : IsProbabilityMeasure ν₂ := by dsimp [ν₂]; infer_instance
  let μ_arr : Measure ((Fin m → R) × (Fin m → C)) := measSwap ν₂
  have _hμP : IsProbabilityMeasure μ_arr := by dsimp [μ_arr]; infer_instance
  refine ⟨μ_arr, inferInstance, ?_, ?_⟩
  · intro i j
    have hm_ij : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.1 i, rc.2 j) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
    have hstep1 : μ_arr.map (fun rc => (rc.1 i, rc.2 j)) =
        (ν₂.map (fun cr => (cr.1, cr.2 i))).map (fun cr => (cr.2, cr.1 j)) := by
      have hm1 : Measurable fun cr : (Fin m → C) × (Fin m → R) => (cr.1, cr.2 i) := by fun_prop
      have hm2 : Measurable fun cr : (Fin m → C) × R => (cr.2, cr.1 j) := by fun_prop
      rw [Measure.map_map hm2 hm1]
      dsimp only [μ_arr, measSwap]
      rw [Measure.map_map hm_ij measurable_swap]; rfl
    rw [hstep1, map_eval_compProd_kernelPow ν₁s.fst ν₁s.condKernel m i,
      Measure.disintegrate ν₁s ν₁s.condKernel]
    have hstep2 : ν₁s.map (fun cr => (cr.2, cr.1 j)) = ν₁.map (fun rc => (rc.1, rc.2 j)) := by
      have hm2 : Measurable fun cr : (Fin m → C) × R => (cr.2, cr.1 j) := by fun_prop
      dsimp only [ν₁s, measSwap]
      rw [Measure.map_map hm2 measurable_swap]; rfl
    rw [hstep2, map_eval_compProd_kernelPow p μ.condKernel m j, Measure.disintegrate μ μ.condKernel]
  · have hkl1 : klDiv ν₁ (p.prod (measPow q m)) = (m : ℝ≥0∞) * mutInfo μ := by
      have h1 := klDiv_compProd_kernelPow p μ.condKernel q m
      rw [Measure.compProd_const, Measure.compProd_const, Measure.disintegrate μ μ.condKernel] at h1
      exact h1
    have hkl1s : klDiv ν₁s ((measPow q m).prod p) = (m : ℝ≥0∞) * mutInfo μ := by
      rw [← hkl1, ← measSwap_prod]
      exact klDiv_map_measurableEquiv ν₁ (p.prod (measPow q m)) MeasurableEquiv.prodComm
    have hchain1 : klDiv ν₁s ((measPow q m).prod p) =
        klDiv ν₁s.fst (measPow q m) + klDiv ν₁s (ν₁s.fst.prod p) := by
      conv_lhs => rw [← Measure.disintegrate ν₁s ν₁s.condKernel, ← Measure.compProd_const]
      rw [klDiv_compProd_eq_add, Measure.disintegrate ν₁s ν₁s.condKernel, Measure.compProd_const]
    have hkl2 : klDiv ν₂ ((measPow q m).prod (measPow p m)) =
        klDiv ν₁s.fst (measPow q m) + (m : ℝ≥0∞) * klDiv ν₁s (ν₁s.fst.prod p) := by
      rw [← Measure.compProd_const, klDiv_compProd_eq_add,
        klDiv_compProd_kernelPow ν₁s.fst ν₁s.condKernel p m,
        Measure.disintegrate ν₁s ν₁s.condKernel, Measure.compProd_const]
    have hkl_μ : klDiv μ_arr ((measPow p m).prod (measPow q m)) =
        klDiv ν₂ ((measPow q m).prod (measPow p m)) := by
      rw [← measSwap_prod]
      exact klDiv_map_measurableEquiv ν₂ ((measPow q m).prod (measPow p m)) MeasurableEquiv.prodComm
    rw [hkl_μ, hkl2]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have h0 : klDiv ν₁s.fst (measPow q 0) = 0 := by
        have heq : ν₁s.fst = measPow q 0 := by
          ext s _
          rcases eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
          · simp
          · have : s = univ := eq_univ_of_forall fun y => (Subsingleton.elim y x) ▸ hx
            rw [this, measure_univ, measure_univ]
        rw [heq, klDiv_self]
      simp [h0]
    · have hm1 : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hm_pos
      calc klDiv ν₁s.fst (measPow q m) + (m : ℝ≥0∞) * klDiv ν₁s (ν₁s.fst.prod p)
          ≤ (m : ℝ≥0∞) * klDiv ν₁s.fst (measPow q m) + (m : ℝ≥0∞) * klDiv ν₁s (ν₁s.fst.prod p) := by
            refine add_le_add ?_ le_rfl
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1 zero_le
        _ = (m : ℝ≥0∞) * (klDiv ν₁s.fst (measPow q m) + klDiv ν₁s (ν₁s.fst.prod p)) := (mul_add _ _ _).symm
        _ = (m : ℝ≥0∞) * ((m : ℝ≥0∞) * mutInfo μ) := by rw [← hchain1, hkl1s]
        _ = (m : ℝ≥0∞) ^ 2 * mutInfo μ := by rw [sq, mul_assoc]

/-- `J_m(μ) ≤ m² I(R; C)` (`R13` L17). -/
theorem pairCouplingCost_le_sq_mutInfo {R C : Type*} [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    (m : ℕ) (μ : Measure (R × C)) [IsProbabilityMeasure μ] :
    pairCouplingCost m μ ≤ (m : ℝ≥0∞) ^ 2 * mutInfo μ := by
  obtain ⟨μ_arr, hP, hmarg, hle⟩ := exists_pairCoupling_le_sq_mutInfo m μ
  exact (iInf_le_of_le μ_arr (iInf_le_of_le hP (iInf_le _ hmarg))).trans hle

/-- Single-step row replication: keep columns `C` and replace rows by `m` conditionally i.i.d.
copies of row `i` given `C`. -/
private def repRow {R C : Type*} [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace R] [Nonempty R] {m : ℕ}
    (ν : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure ν] (i : Fin m) :
    Measure ((Fin m → R) × (Fin m → C)) :=
  let ν_i : Measure ((Fin m → C) × R) := ν.map (fun rc => (rc.2, rc.1 i))
  haveI : IsProbabilityMeasure ν_i :=
    ⟨by rw [Measure.map_apply (by fun_prop : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.2, rc.1 i)) MeasurableSet.univ]; exact measure_univ⟩
  measSwap (ν_i.fst ⊗ₘ kernelPow ν_i.condKernel m)

private lemma isProbabilityMeasure_repRow {R C : Type*} [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace R] [Nonempty R] {m : ℕ}
    (ν : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure ν] (i : Fin m) :
    IsProbabilityMeasure (repRow ν i) := by
  unfold repRow
  have _h1 : IsProbabilityMeasure (ν.map (fun rc => (rc.2, rc.1 i))) :=
    ⟨by rw [Measure.map_apply (by fun_prop : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.2, rc.1 i)) MeasurableSet.univ]; exact measure_univ⟩
  infer_instance

private lemma repRow_pair_marginal {R C : Type*} [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace R] [Nonempty R] {m : ℕ}
    (ν : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure ν] (i u j : Fin m) :
    (repRow ν i).map (fun rc => (rc.1 u, rc.2 j)) = ν.map (fun rc => (rc.1 i, rc.2 j)) := by
  unfold repRow
  set ν_i : Measure ((Fin m → C) × R) := ν.map (fun rc => (rc.2, rc.1 i))
  have _h1 : IsProbabilityMeasure ν_i :=
    ⟨by rw [Measure.map_apply (by fun_prop : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.2, rc.1 i)) MeasurableSet.univ]; exact measure_univ⟩
  have hm1 : Measurable fun cr : (Fin m → C) × (Fin m → R) => (cr.1, cr.2 u) := by fun_prop
  have hm2 : Measurable fun cr : (Fin m → C) × R => (cr.2, cr.1 j) := by fun_prop
  have hm3 : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.1 u, rc.2 j) := by fun_prop
  have hm4 : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.2, rc.1 i) := by fun_prop
  have h1 : (measSwap (ν_i.fst ⊗ₘ kernelPow ν_i.condKernel m)).map (fun rc => (rc.1 u, rc.2 j)) =
      ((ν_i.fst ⊗ₘ kernelPow ν_i.condKernel m).map (fun cr => (cr.1, cr.2 u))).map (fun cr => (cr.2, cr.1 j)) := by
    rw [Measure.map_map hm2 hm1, measSwap, Measure.map_map hm3 measurable_swap]
    rfl
  rw [h1, map_eval_compProd_kernelPow ν_i.fst ν_i.condKernel m u, Measure.disintegrate ν_i ν_i.condKernel,
    Measure.map_map hm2 hm4]
  rfl

private lemma repRow_avg_klDiv_le {R C : Type*} [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace R] [Nonempty R] {m : ℕ} (hm : 0 < m)
    (ν : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure ν]
    (p : Measure R) [IsProbabilityMeasure p] (q : Measure C) [IsProbabilityMeasure q] :
    (m : ℝ≥0∞)⁻¹ * ∑ i : Fin m, klDiv (repRow ν i) ((measPow p m).prod (measPow q m)) ≤
      klDiv ν ((measPow p m).prod (measPow q m)) := by
  have hm_ne0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_ntop : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hterm : ∀ i : Fin m, klDiv (repRow ν i) ((measPow p m).prod (measPow q m)) =
      klDiv ν.snd (measPow q m) +
      (m : ℝ≥0∞) * klDiv ((measSwap ν).map (fun cr => (cr.1, cr.2 i))) ((measSwap ν).fst.prod p) := fun i => by
    unfold repRow
    set ν_i : Measure ((Fin m → C) × R) := ν.map (fun rc => (rc.2, rc.1 i))
    have _h1 : IsProbabilityMeasure ν_i :=
      ⟨by rw [Measure.map_apply (by fun_prop : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.2, rc.1 i)) MeasurableSet.univ]; exact measure_univ⟩
    have hm_cr : Measurable fun cr : (Fin m → C) × (Fin m → R) => (cr.1, cr.2 i) := by fun_prop
    have hm_rc : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.2, rc.1 i) := by fun_prop
    have hν_i_eq : ν_i = (measSwap ν).map (fun cr => (cr.1, cr.2 i)) := by
      rw [measSwap, Measure.map_map hm_cr measurable_swap]; rfl
    have hfst_eq : ν_i.fst = ν.snd := by
      rw [Measure.fst, Measure.map_map measurable_fst hm_rc]; rfl
    dsimp only
    rw [← measSwap_prod]
    change klDiv (Measure.map MeasurableEquiv.prodComm (ν_i.fst ⊗ₘ kernelPow ν_i.condKernel m))
      (Measure.map MeasurableEquiv.prodComm ((measPow q m).prod (measPow p m))) = _
    rw [klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodComm,
      ← Measure.compProd_const, klDiv_compProd_eq_add,
      klDiv_compProd_kernelPow ν_i.fst ν_i.condKernel p m,
      Measure.disintegrate ν_i ν_i.condKernel, Measure.compProd_const, hfst_eq, fst_measSwap, hν_i_eq]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hm_ne0 hm_ntop, one_mul]
  have hsub := sum_klDiv_coord_le_measPow p m (measSwap ν)
  have hchain : klDiv ν.snd (measPow q m) + klDiv (measSwap ν) ((measSwap ν).fst.prod (measPow p m)) =
      klDiv ν ((measPow p m).prod (measPow q m)) := by
    have h1 : klDiv (measSwap ν) ((measPow q m).prod (measPow p m)) =
        klDiv (measSwap ν).fst (measPow q m) + klDiv (measSwap ν) ((measSwap ν).fst.prod (measPow p m)) := by
      conv_lhs => rw [← Measure.disintegrate (measSwap ν) (measSwap ν).condKernel, ← Measure.compProd_const]
      rw [klDiv_compProd_eq_add, Measure.disintegrate (measSwap ν) (measSwap ν).condKernel, Measure.compProd_const]
    rw [← fst_measSwap (μ := ν), ← h1, ← measSwap_prod]
    exact klDiv_map_measurableEquiv ν ((measPow p m).prod (measPow q m)) MeasurableEquiv.prodComm
  rw [← hchain]
  exact add_le_add le_rfl hsub

/-- Two-step replication at `(i, j)`: replicate row `i` given columns, then replicate col `j` given
the new rows (`R13` L51–52). -/
private def repBoth {R C : Type*} [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C] {m : ℕ}
    (ν : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure ν] (i j : Fin m) :
    Measure ((Fin m → R) × (Fin m → C)) :=
  haveI := isProbabilityMeasure_repRow ν i
  measSwap (repRow (measSwap (repRow ν i)) j)

private lemma isProbabilityMeasure_repBoth {R C : Type*} [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C] {m : ℕ}
    (ν : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure ν] (i j : Fin m) :
    IsProbabilityMeasure (repBoth ν i j) := by
  unfold repBoth
  have _h1 := isProbabilityMeasure_repRow ν i
  have _h2 := isProbabilityMeasure_repRow (measSwap (repRow ν i)) j
  infer_instance

private lemma repBoth_pair_marginal {R C : Type*} [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C] {m : ℕ}
    (ν : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure ν] (i j u v : Fin m) :
    (repBoth ν i j).map (fun rc => (rc.1 u, rc.2 v)) = ν.map (fun rc => (rc.1 i, rc.2 j)) := by
  unfold repBoth
  have _h1 := isProbabilityMeasure_repRow ν i
  have hm_uv : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.1 u, rc.2 v) := by fun_prop
  have hm_vu : Measurable fun cr : (Fin m → C) × (Fin m → R) => (cr.1 v, cr.2 u) := by fun_prop
  have hm_ju : Measurable fun cr : (Fin m → C) × (Fin m → R) => (cr.1 j, cr.2 u) := by fun_prop
  have h1 : (measSwap (repRow (measSwap (repRow ν i)) j)).map (fun rc => (rc.1 u, rc.2 v)) =
      measSwap ((repRow (measSwap (repRow ν i)) j).map (fun cr => (cr.1 v, cr.2 u))) := by
    simp only [measSwap]
    rw [Measure.map_map measurable_swap hm_vu, Measure.map_map hm_uv measurable_swap]
    rfl
  rw [h1, repRow_pair_marginal (measSwap (repRow ν i)) j v u]
  have h2 : measSwap ((measSwap (repRow ν i)).map (fun cr => (cr.1 j, cr.2 u))) =
      (repRow ν i).map (fun rc => (rc.1 u, rc.2 j)) := by
    change Measure.map Prod.swap (Measure.map (fun cr => (cr.1 j, cr.2 u)) (Measure.map Prod.swap (repRow ν i))) = _
    rw [Measure.map_map measurable_swap hm_ju, Measure.map_map (by fun_prop) measurable_swap]
    rfl
  rw [h2, repRow_pair_marginal ν i u j]

private lemma repBoth_avg_klDiv_le {R C : Type*} [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C] {m : ℕ} (hm : 0 < m)
    (ν : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure ν]
    (p : Measure R) [IsProbabilityMeasure p] (q : Measure C) [IsProbabilityMeasure q] :
    ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ *
        ∑ i : Fin m, ∑ j : Fin m, klDiv (repBoth ν i j) ((measPow p m).prod (measPow q m)) ≤
      klDiv ν ((measPow p m).prod (measPow q m)) := by
  have hcol : ∀ i : Fin m,
      (m : ℝ≥0∞)⁻¹ * ∑ j : Fin m, klDiv (repBoth ν i j) ((measPow p m).prod (measPow q m)) ≤
        klDiv (repRow ν i) ((measPow p m).prod (measPow q m)) := fun i => by
    have _h1 := isProbabilityMeasure_repRow ν i
    have hsw : ∀ j : Fin m, klDiv (repBoth ν i j) ((measPow p m).prod (measPow q m)) =
        klDiv (repRow (measSwap (repRow ν i)) j) ((measPow q m).prod (measPow p m)) := fun j => by
      have _h2 := isProbabilityMeasure_repRow (measSwap (repRow ν i)) j
      unfold repBoth
      rw [← measSwap_prod]
      exact klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodComm
    simp_rw [hsw]
    have h1 := repRow_avg_klDiv_le hm (measSwap (repRow ν i)) q p
    have h2 : klDiv (measSwap (repRow ν i)) ((measPow q m).prod (measPow p m)) =
        klDiv (repRow ν i) ((measPow p m).prod (measPow q m)) := by
      rw [← measSwap_prod]
      exact klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodComm
    rwa [h2] at h1
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hm.ne')) (Or.inl (ENNReal.natCast_ne_top m)),
    mul_assoc, Finset.mul_sum]
  calc (m : ℝ≥0∞)⁻¹ * ∑ i : Fin m, (m : ℝ≥0∞)⁻¹ * ∑ j : Fin m, klDiv (repBoth ν i j) ((measPow p m).prod (measPow q m))
      ≤ (m : ℝ≥0∞)⁻¹ * ∑ i : Fin m, klDiv (repRow ν i) ((measPow p m).prod (measPow q m)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcol i) zero_le
    _ ≤ klDiv ν ((measPow p m).prod (measPow q m)) := repRow_avg_klDiv_le hm ν p q

/-- **`R13` Part 1 Replication Inequality (`e15894a278915635`, L19–22)**:
If `Λ` is a coupling of `(R_1..R_m, C_1..C_m)` with finite observations `A = (A_{ij})` such that
every triple `(R_i, C_j, A_{ij})` has law `ρ = L(R, C, A)` (`μ = ρ.fst`), then
`∑_a P(A = a) J_m(L(R, C | A = a)) + m (I(R; A) + I(C; A)) ≤ J_0 + H(A_mat)`. -/
theorem pairCouplingCost_replication_ineq {R C γ : Type*} [MeasurableSpace R] [MeasurableSpace C]
    [StandardBorelSpace R] [Nonempty R] [StandardBorelSpace C] [Nonempty C]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {m : ℕ} (hm : 0 < m)
    (ρ : Measure ((R × C) × γ)) [IsProbabilityMeasure ρ]
    (Λ : Measure (((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → γ))) [IsProbabilityMeasure Λ]
    (hΛ : ∀ i j : Fin m, Λ.map (fun x => ((x.1.1 i, x.1.2 j), x.2 i j)) = ρ) :
    ∑ a : γ, ρ.snd {a} * pairCouplingCost m (condAtom ρ a) +
      (m : ℝ≥0∞) * (mutInfo (ρ.map (fun x => (x.1.1, x.2))) +
        mutInfo (ρ.map (fun x => (x.1.2, x.2)))) ≤
      klDiv Λ.fst ((measPow ρ.fst.fst m).prod (measPow ρ.fst.snd m)) +
        ENNReal.ofReal (finEnt Λ.snd) := by
  classical
  let p := ρ.fst.fst
  let q := ρ.fst.snd
  let π := (measPow p m).prod (measPow q m)
  have _hCA1 : ∀ a : γ, IsProbabilityMeasure (condAtom ρ a) := isProbabilityMeasure_condAtom ρ
  have _hCA2 : ∀ A : Fin m → Fin m → γ, IsProbabilityMeasure (condAtom Λ A) := isProbabilityMeasure_condAtom Λ
  have _hRB : ∀ A i j, IsProbabilityMeasure (repBoth (condAtom Λ A) i j) :=
    fun A i j => isProbabilityMeasure_repBoth (condAtom Λ A) i j
  have hcond_Λ : ∑ A : Fin m → Fin m → γ, Λ.snd {A} * klDiv (condAtom Λ A) π ≤
      klDiv Λ.fst π + ENNReal.ofReal (finEnt Λ.snd) := by
    rw [klDiv_condAtom_sum Λ π]
    exact add_le_add le_rfl (mutInfo_le_finEnt Λ)
  let ι := (Fin m → Fin m → γ) × Fin m × Fin m
  let wa : γ → ι → ℝ≥0 := fun a x =>
    if x.1 x.2.1 x.2.2 = a then
      (((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * (ρ.snd {a})⁻¹ * Λ.snd {x.1}).toNNReal
    else 0
  have hsum_atom : ∀ (a : γ) (i j : Fin m),
      ∑ A ∈ Finset.univ.filter (fun A : Fin m → Fin m → γ => A i j = a), Λ.snd {A} = ρ.snd {a} := by
    intro a i j
    have hm_A : Measurable fun A : Fin m → Fin m → γ => A i j := by fun_prop
    have hmap : Λ.snd.map (fun A : Fin m → Fin m → γ => A i j) = ρ.snd := by
      rw [Measure.snd, Measure.map_map hm_A measurable_snd,
        ← hΛ i j, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; rfl
    rw [← hmap, Measure.map_apply hm_A (measurableSet_singleton a)]
    rw [← measure_biUnion_finset (fun A _ B _ hAB => Set.disjoint_singleton.mpr hAB)
      (fun A _ => measurableSet_singleton A)]
    congr 1; ext A; simp
  have hwa_coe : ∀ (a : γ) (x : ι), ρ.snd {a} ≠ 0 →
      (wa a x : ℝ≥0∞) = if x.1 x.2.1 x.2.2 = a then
        ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * (ρ.snd {a})⁻¹ * Λ.snd {x.1} else 0 := by
    intro a x ha
    dsimp only [wa]; split_ifs
    · exact ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hm.ne')))
        (ENNReal.inv_ne_top.mpr ha)) (measure_ne_top _ _))
    · simp
  have hwa_sum : ∀ a : γ, ρ.snd {a} ≠ 0 → ∑ x : ι, (wa a x : ℝ≥0∞) = 1 := by
    intro a ha
    simp_rw [hwa_coe a _ ha]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hswap : (∑ A : Fin m → Fin m → γ, ∑ i : Fin m, ∑ j : Fin m,
          if A i j = a then ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * (ρ.snd {a})⁻¹ * Λ.snd {A} else 0) =
        ∑ i : Fin m, ∑ j : Fin m, ∑ A ∈ Finset.univ.filter (fun A : Fin m → Fin m → γ => A i j = a),
          ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * (ρ.snd {a})⁻¹ * Λ.snd {A} := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
    rw [hswap]
    have hinner : ∀ i j : Fin m,
        ∑ A ∈ Finset.univ.filter (fun A : Fin m → Fin m → γ => A i j = a),
          ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * (ρ.snd {a})⁻¹ * Λ.snd {A} = ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ := by
      intro i j
      rw [← Finset.mul_sum, hsum_atom a i j, mul_assoc, ENNReal.inv_mul_cancel ha (measure_ne_top _ _), mul_one]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    exact ENNReal.mul_inv_cancel (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hm.ne'))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (ENNReal.natCast_ne_top m))
  let μa : γ → Measure ((Fin m → R) × (Fin m → C)) := fun a =>
    ∑ x : ι, (wa a x : ℝ≥0∞) • repBoth (condAtom Λ x.1) x.2.1 x.2.2
  have hμa_prob : ∀ a : γ, ρ.snd {a} ≠ 0 → IsProbabilityMeasure (μa a) := fun a ha => ⟨by
    simp only [μa, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one, hwa_sum a ha]⟩
  have hμa_marg : ∀ (a : γ), ρ.snd {a} ≠ 0 → ∀ u v : Fin m,
      (μa a).map (fun rc => (rc.1 u, rc.2 v)) = condAtom ρ a := by
    intro a ha u v
    have hm_uv : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.1 u, rc.2 v) :=
      ((measurable_pi_apply u).comp measurable_fst).prodMk ((measurable_pi_apply v).comp measurable_snd)
    ext s hs
    rw [Measure.map_apply hm_uv hs]
    simp only [μa, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      hwa_coe a _ ha]
    have hrep : ∀ x : ι, repBoth (condAtom Λ x.1) x.2.1 x.2.2 ((fun rc => (rc.1 u, rc.2 v)) ⁻¹' s) =
        (condAtom Λ x.1).map (fun rc => (rc.1 x.2.1, rc.2 x.2.2)) s := fun x => by
      rw [← Measure.map_apply hm_uv hs, repBoth_pair_marginal]
    simp_rw [hrep]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hswap : (∑ A : Fin m → Fin m → γ, ∑ i : Fin m, ∑ j : Fin m,
          (if A i j = a then ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * (ρ.snd {a})⁻¹ * Λ.snd {A} else 0) *
            (condAtom Λ A).map (fun rc => (rc.1 i, rc.2 j)) s) =
        ∑ i : Fin m, ∑ j : Fin m, ∑ A ∈ Finset.univ.filter (fun A : Fin m → Fin m → γ => A i j = a),
          ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * (ρ.snd {a})⁻¹ *
            (Λ.snd {A} * (condAtom Λ A).map (fun rc => (rc.1 i, rc.2 j)) s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ => ?_
      split_ifs <;> simp [mul_assoc]
    rw [hswap]
    have hinner : ∀ i j : Fin m,
        ∑ A ∈ Finset.univ.filter (fun A : Fin m → Fin m → γ => A i j = a),
          Λ.snd {A} * (condAtom Λ A).map (fun rc => (rc.1 i, rc.2 j)) s =
        ρ.snd {a} * condAtom ρ a s := by
      intro i j
      have hm_ij : Measurable fun rc : (Fin m → R) × (Fin m → C) => (rc.1 i, rc.2 j) := by fun_prop
      have hterm : ∀ A : Fin m → Fin m → γ,
          Λ.snd {A} * (condAtom Λ A).map (fun rc => (rc.1 i, rc.2 j)) s =
            Λ { x | (x.1.1 i, x.1.2 j) ∈ s ∧ x.2 = A } := fun A => by
        rw [Measure.map_apply hm_ij hs]
        unfold condAtom
        split_ifs with h0
        · rw [h0, zero_mul]
          exact (measure_mono_null (μ := Λ) (s := { x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → γ) | (x.1.1 i, x.1.2 j) ∈ s ∧ x.2 = A }) (t := Prod.snd ⁻¹' {A}) (fun x hx => hx.2)
            (by rwa [← Measure.snd_apply (measurableSet_singleton A)])).symm
        · rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul,
            Measure.fst_apply (hm_ij hs),
            Measure.restrict_apply (measurable_fst (hm_ij hs))]
          congr 1; ext x; simp
      simp_rw [hterm]
      have hm_sA : ∀ A : Fin m → Fin m → γ,
          MeasurableSet { x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → γ) | (x.1.1 i, x.1.2 j) ∈ s ∧ x.2 = A } := fun A =>
        ((hm_ij.comp measurable_fst) hs).inter ((measurableSet_singleton A).preimage measurable_snd)
      rw [← measure_biUnion_finset (μ := Λ) (f := fun A : Fin m → Fin m → γ => { x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → γ) | (x.1.1 i, x.1.2 j) ∈ s ∧ x.2 = A }) (fun A _ B _ hAB => Set.disjoint_left.mpr fun x h1 h2 => hAB (h1.2.symm.trans h2.2))
        (fun A _ => hm_sA A)]
      have hpre : (⋃ A ∈ Finset.univ.filter (fun A : Fin m → Fin m → γ => A i j = a),
            { x : ((Fin m → R) × (Fin m → C)) × (Fin m → Fin m → γ) | (x.1.1 i, x.1.2 j) ∈ s ∧ x.2 = A }) =
          (fun x => ((x.1.1 i, x.1.2 j), x.2 i j)) ⁻¹' (s ×ˢ {a}) := by
        ext x; simp
      rw [hpre, ← Measure.map_apply (by fun_prop) (hs.prod (measurableSet_singleton a)), hΛ i j]
      simp only [condAtom, ha, ↓reduceIte, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel ha (measure_ne_top _ _), one_mul, Measure.fst_apply hs,
        Measure.restrict_apply (measurable_fst hs)]
      congr 1; ext ⟨rc, b⟩; simp
    have hterm2 : ∀ i j : Fin m,
        ∑ A ∈ Finset.univ.filter (fun A : Fin m → Fin m → γ => A i j = a),
          ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * (ρ.snd {a})⁻¹ *
            (Λ.snd {A} * (condAtom Λ A).map (fun rc => (rc.1 i, rc.2 j)) s) =
        ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * condAtom ρ a s := fun i j => by
      rw [← Finset.mul_sum, hinner i j, mul_assoc, ← mul_assoc (ρ.snd {a})⁻¹,
        ENNReal.inv_mul_cancel ha (measure_ne_top _ _), one_mul]
    simp_rw [hterm2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    rw [ENNReal.mul_inv_cancel (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hm.ne'))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (ENNReal.natCast_ne_top m)), one_mul]
  have hmix_sum : ∑ a : γ, ρ.snd {a} * klDiv (μa a) π ≤
      klDiv Λ.fst π + ENNReal.ofReal (finEnt Λ.snd) := by
    have hstep_a : ∀ a : γ, ρ.snd {a} * klDiv (μa a) π ≤
        ∑ x : ι, (if x.1 x.2.1 x.2.2 = a then ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * Λ.snd {x.1} else 0) *
          klDiv (repBoth (condAtom Λ x.1) x.2.1 x.2.2) π := fun a => by
      by_cases ha : ρ.snd {a} = 0
      · simp [ha]
      · have hcvx := klDiv_finMixture_le (wa a) (hwa_sum a ha) (fun x => repBoth (condAtom Λ x.1) x.2.1 x.2.2) π
        calc ρ.snd {a} * klDiv (μa a) π
            ≤ ρ.snd {a} * ∑ x : ι, (wa a x : ℝ≥0∞) * klDiv (repBoth (condAtom Λ x.1) x.2.1 x.2.2) π :=
              mul_le_mul_of_nonneg_left hcvx zero_le
          _ = ∑ x : ι, (ρ.snd {a} * (wa a x : ℝ≥0∞)) * klDiv (repBoth (condAtom Λ x.1) x.2.1 x.2.2) π := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
          _ = _ := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hwa_coe a x ha]; split_ifs
              · congr 1
                rw [← mul_assoc, mul_left_comm (ρ.snd {a}), mul_assoc ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹,
                  ENNReal.mul_inv_cancel ha (measure_ne_top _ _), one_mul]
              · simp
    calc ∑ a : γ, ρ.snd {a} * klDiv (μa a) π
        ≤ ∑ a : γ, ∑ x : ι, (if x.1 x.2.1 x.2.2 = a then ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * Λ.snd {x.1} else 0) *
            klDiv (repBoth (condAtom Λ x.1) x.2.1 x.2.2) π := Finset.sum_le_sum fun a _ => hstep_a a
      _ = ∑ x : ι, ((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * Λ.snd {x.1} *
            klDiv (repBoth (condAtom Λ x.1) x.2.1 x.2.2) π := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (x.1 x.2.1 x.2.2)]
          · simp
          · intro b _ hba; simp [hba.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ A : Fin m → Fin m → γ, Λ.snd {A} *
            (((m : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * ∑ i : Fin m, ∑ j : Fin m, klDiv (repBoth (condAtom Λ A) i j) π) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ A : Fin m → Fin m → γ, Λ.snd {A} * klDiv (condAtom Λ A) π :=
          Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (repBoth_avg_klDiv_le hm (condAtom Λ A) p q) zero_le
      _ ≤ klDiv Λ.fst π + ENNReal.ofReal (finEnt Λ.snd) := hcond_Λ
  have hchg : ∀ a : γ, ρ.snd {a} * pairCouplingCost m (condAtom ρ a) +
      (m : ℝ≥0∞) * (ρ.snd {a} * klDiv (condAtom ρ a).fst p) +
      (m : ℝ≥0∞) * (ρ.snd {a} * klDiv (condAtom ρ a).snd q) ≤
      ρ.snd {a} * klDiv (μa a) π := fun a => by
    by_cases ha : ρ.snd {a} = 0
    · simp [ha]
    · have _hμaP := hμa_prob a ha
      have hR : ∀ i : Fin m, (μa a).map (fun rc => rc.1 i) = (condAtom ρ a).fst := fun i => by
        rw [← hμa_marg a ha i ⟨0, hm⟩, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]; rfl
      have hC : ∀ j : Fin m, (μa a).map (fun rc => rc.2 j) = (condAtom ρ a).snd := fun j => by
        rw [← hμa_marg a ha ⟨0, hm⟩ j, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; rfl
      have heq := klDiv_change_ref_measPow_prod (μa a) (condAtom ρ a).fst p (condAtom ρ a).snd q hR hC
      have hJ : pairCouplingCost m (condAtom ρ a) ≤
          klDiv (μa a) ((measPow (condAtom ρ a).fst m).prod (measPow (condAtom ρ a).snd m)) :=
        iInf_le_of_le (μa a) (iInf_le_of_le (hμa_prob a ha) (iInf_le _ (hμa_marg a ha)))
      calc ρ.snd {a} * pairCouplingCost m (condAtom ρ a) +
            (m : ℝ≥0∞) * (ρ.snd {a} * klDiv (condAtom ρ a).fst p) +
            (m : ℝ≥0∞) * (ρ.snd {a} * klDiv (condAtom ρ a).snd q)
          = ρ.snd {a} * (pairCouplingCost m (condAtom ρ a) +
              (m : ℝ≥0∞) * klDiv (condAtom ρ a).fst p +
              (m : ℝ≥0∞) * klDiv (condAtom ρ a).snd q) := by ring
        _ ≤ ρ.snd {a} * (klDiv (μa a) ((measPow (condAtom ρ a).fst m).prod (measPow (condAtom ρ a).snd m)) +
              (m : ℝ≥0∞) * klDiv (condAtom ρ a).fst p +
              (m : ℝ≥0∞) * klDiv (condAtom ρ a).snd q) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add hJ le_rfl) le_rfl) zero_le
        _ = ρ.snd {a} * klDiv (μa a) π := by rw [← heq]
  let ρR : Measure (R × γ) := ρ.map (fun x => (x.1.1, x.2))
  let ρC : Measure (C × γ) := ρ.map (fun x => (x.1.2, x.2))
  have _hρRP : IsProbabilityMeasure ρR := ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; exact measure_univ⟩
  have _hρCP : IsProbabilityMeasure ρC := ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; exact measure_univ⟩
  have hρR_snd : ρR.snd = ρ.snd := by rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; rfl
  have hρC_snd : ρC.snd = ρ.snd := by rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; rfl
  have hρR_fst : ρR.fst = p := by
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    dsimp only [p, Measure.fst]; rw [Measure.map_map measurable_fst measurable_fst]; rfl
  have hρC_fst : ρC.fst = q := by
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    dsimp only [q, Measure.snd, Measure.fst]; rw [Measure.map_map measurable_snd measurable_fst]; rfl
  have hcondR : ∀ a : γ, condAtom ρR a = (condAtom ρ a).fst := fun a => by
    unfold condAtom; rw [hρR_snd]; split_ifs with h0
    · exact hρR_fst
    · ext s hs
      rw [Measure.fst_apply hs, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.fst_apply (measurable_fst hs), Measure.fst_apply hs,
        Measure.restrict_apply (measurable_fst hs), Measure.restrict_apply (measurable_fst (measurable_fst hs)),
        Measure.map_apply (by fun_prop) ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton a)))]
      rfl
  have hcondC : ∀ a : γ, condAtom ρC a = (condAtom ρ a).snd := fun a => by
    unfold condAtom; rw [hρC_snd]; split_ifs with h0
    · exact hρC_fst
    · ext s hs
      rw [Measure.snd_apply hs, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.fst_apply (measurable_snd hs), Measure.fst_apply hs,
        Measure.restrict_apply (measurable_fst hs), Measure.restrict_apply (measurable_fst (measurable_snd hs)),
        Measure.map_apply (by fun_prop) ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton a)))]
      rfl
  have hmutR : ∑ a : γ, ρ.snd {a} * klDiv (condAtom ρ a).fst p = mutInfo ρR := by
    have h1 := klDiv_condAtom_sum ρR p
    rw [hρR_fst, klDiv_self, zero_add, hρR_snd] at h1
    simpa only [hcondR] using h1
  have hmutC : ∑ a : γ, ρ.snd {a} * klDiv (condAtom ρ a).snd q = mutInfo ρC := by
    have h1 := klDiv_condAtom_sum ρC q
    rw [hρC_fst, klDiv_self, zero_add, hρC_snd] at h1
    simpa only [hcondC] using h1
  calc ∑ a : γ, ρ.snd {a} * pairCouplingCost m (condAtom ρ a) +
        (m : ℝ≥0∞) * (mutInfo ρR + mutInfo ρC)
      = ∑ a : γ, (ρ.snd {a} * pairCouplingCost m (condAtom ρ a) +
          (m : ℝ≥0∞) * (ρ.snd {a} * klDiv (condAtom ρ a).fst p) +
          (m : ℝ≥0∞) * (ρ.snd {a} * klDiv (condAtom ρ a).snd q)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hmutR, hmutC, mul_add, add_assoc]
    _ ≤ ∑ a : γ, ρ.snd {a} * klDiv (μa a) π := Finset.sum_le_sum fun a _ => hchg a
    _ ≤ klDiv Λ.fst π + ENNReal.ofReal (finEnt Λ.snd) := hmix_sum

end

end SmallParameterStandardMap.TwoPeak.R18
