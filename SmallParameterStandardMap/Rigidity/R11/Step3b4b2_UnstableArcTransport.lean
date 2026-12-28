/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.Step3b4a4b_UnstableFlowInvariance
public import SmallParameterStandardMap.Rigidity.R11.Step3b4b1_UnstableShiftAlgebra

@[expose] public section

/-!
# R11 Stage 3b4b2: Transported-Atom Invariance Along Canonical Unstable Arcs

Closes ALL of Stage 3 by mirroring `Step2c2b3_StableArcTransport.lean` for the unstable flow `R_t`:
1. `GraphDecomp.α_F_unstableShiftFund_ae`: for every `t : ℝ`, the conditional atom weight `D.α_F`
   is invariant `F.μ`-a.e. under `p ↦ (unstableShiftFund γ t p.1, unstableShiftFund γ t p.2)`.
2. `GraphDecomp.unstable_arc_transported_atom_ae`: for `C.σ_fin`-a.e. `x` and Lebesgue-a.e. `t : ℝ`,
   both canonical unstable arcs through `(normCrossingCode L₁ x.1, x.2)` are regular at `t`, and
   `unstableArcStep γ L₁ t x ∈ ⋃ n, D.G n` with the exact same conditional atom weight
   `D.α (unstableArcStep γ L₁ t x) = D.α x`.
3. `GraphDecomp.unstable_arc_transported_atom_ae_of_hnorm`: convenience wrapper discharging `heq6`
   directly from `D.L_mat_eq6_ae hnorm`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

private lemma measurable_unstableShiftFund_comp {α : Type*} [MeasurableSpace α] (γ : ℝ)
    {f : α → ℝ} {g : α → CrossingCode} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => unstableShiftFund γ (f a) (g a)) :=
  (measurable_codeToFund γ).comp (measurable_unstableShiftRaw_comp_3b γ hf hg)

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F}

/-! ### 1. `R_t`-invariance of the conditional atom weight `D.α_F` on `F.μ` -/

/-- For every fixed `t : ℝ`, `D.α_F` is invariant `F.μ`-a.e. under `R_t`. -/
theorem α_F_unstableShiftFund_ae (D : GraphDecomp C) (hγ : 0 ≤ γ)
    (heq6 : ∀ᵐ x ∂C.σ_fin,
      matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 ∧
      matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 ∧
      (D.L_mat x).det = L₁.multiplier / L₂.multiplier)
    (t : ℝ) :
    ∀ᵐ p ∂F.μ, D.α_F (unstableShiftFund γ t p.1, unstableShiftFund γ t p.2) = D.α_F p := by
  have : IsProbabilityMeasure F.μ := F.isProb
  have : IsFiniteMeasure F.μ := inferInstance
  have : IsFiniteMeasure F.μ.fst := Measure.isFiniteMeasure_map F.μ Prod.fst
  obtain ⟨hreg_t, hinv_t⟩ := D.F_unstableShiftFund_inv hγ heq6 t
  let SuppF : Set (CrossingCode × CrossingCode) :=
    { p | labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
      labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧ p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ }
  have hSuppF_m : MeasurableSet SuppF := by
    have heq : SuppF =
        ((labelCodeOf ∘ Prod.fst) ⁻¹' {(L₁.schedule.isAlternating, L₁.scale, L₁.multiplier)}) ∩
        ((labelCodeOf ∘ Prod.snd) ⁻¹' {(L₂.schedule.isAlternating, L₂.scale, L₂.multiplier)}) ∩
        (Prod.fst ⁻¹' { c | IsRegCode γ c }) ∩ (Prod.snd ⁻¹' { c | IsRegCode γ c }) ∩
        (Prod.fst ⁻¹' fundDomCode γ) ∩ (Prod.snd ⁻¹' fundDomCode γ) := by
      ext p; simp only [SuppF, mem_ofPred_eq, mem_inter_iff, mem_preimage, comp_apply, mem_singleton_iff, and_assoc]
    rw [heq]
    exact (((((measurable_labelCodeOf.comp measurable_fst) (measurableSet_singleton _)).inter
      ((measurable_labelCodeOf.comp measurable_snd) (measurableSet_singleton _))).inter
      (measurable_fst (measurableSet_isRegCode γ))).inter
      (measurable_snd (measurableSet_isRegCode γ))).inter
      (measurable_fst (measurableSet_fundDomCode γ)) |>.inter
      (measurable_snd (measurableSet_fundDomCode γ))
  have hSuppF_ae : ∀ᵐ p ∂F.μ, p ∈ SuppF := ae_iff.mpr F.supp
  let GoodSupp2 : Set CrossingCode :=
    { c | labelCodeOf c = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ c ∧ c ∈ fundDomCode γ }
  have hGS2_m : MeasurableSet GoodSupp2 := by
    have heq : GoodSupp2 = (labelCodeOf ⁻¹' {(L₂.schedule.isAlternating, L₂.scale, L₂.multiplier)}) ∩
        { c | IsRegCode γ c } ∩ fundDomCode γ := by
      ext c; simp only [GoodSupp2, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, and_assoc]
    rw [heq]
    exact ((measurable_labelCodeOf (measurableSet_singleton _)).inter (measurableSet_isRegCode γ)).inter
      (measurableSet_fundDomCode γ)
  have : T2Space CrossingCode := by
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    have : T2Space RadianCircle := inferInstance
    have : T2Space RadianTorus := inferInstance
    have : T2Space ((ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : T2Space (RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : T2Space (ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : T2Space (ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : T2Space (ℝ × ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    exact inferInstance
  have : SecondCountableTopology CrossingCode := by
    have : PolishSpace CrossingCode := polishSpace_crossingCode
    exact inferInstance
  let T := unstableShiftFund γ t
  let T_inv := unstableShiftFund γ (-t)
  let R_pair : CrossingCode × CrossingCode → CrossingCode × CrossingCode := fun p => (T p.1, T p.2)
  have hT_m : Measurable T := measurable_unstableShiftFund_comp γ measurable_const measurable_id
  have hTi_m : Measurable T_inv := measurable_unstableShiftFund_comp γ measurable_const measurable_id
  have hRp_m : Measurable R_pair := (hT_m.comp measurable_fst).prodMk (hT_m.comp measurable_snd)
  have hfst_inv : F.μ.fst.map T = F.μ.fst := by
    change (F.μ.map Prod.fst).map T = F.μ.map Prod.fst
    rw [Measure.map_map hT_m measurable_fst]
    have hcomm : T ∘ Prod.fst = Prod.fst ∘ R_pair := rfl
    rw [hcomm, ← Measure.map_map measurable_fst hRp_m, hinv_t]
  let Good_t : Set (CrossingCode × CrossingCode) :=
    SuppF ∩ { p | IsRegCode γ (unstableShiftRaw γ t p.1) } ∩ { p | IsRegCode γ (unstableShiftRaw γ t p.2) }
  have hGt_m : MeasurableSet Good_t :=
    (hSuppF_m.inter (measurable_unstableShiftRaw_comp_3b γ measurable_const measurable_fst (measurableSet_isRegCode γ))).inter
      (measurable_unstableShiftRaw_comp_3b γ measurable_const measurable_snd (measurableSet_isRegCode γ))
  have hGt_ae : ∀ᵐ p ∂F.μ, p ∈ Good_t := by
    filter_upwards [hSuppF_ae, hreg_t] with p hp hr; exact ⟨⟨hp, hr.1⟩, hr.2⟩
  have hR_cancel : ∀ p ∈ Good_t, (T_inv (T p.1), T_inv (T p.2)) = p := fun p hp =>
    Prod.ext (unstableShiftFund_neg_cancel L₁ hp.1.1.1 hp.1.1.2.2.1 hp.1.1.2.2.2.2.1 hp.1.2).2.2.2
      (unstableShiftFund_neg_cancel L₂ hp.1.1.2.1 hp.1.1.2.2.2.1 hp.1.1.2.2.2.2.2 hp.2).2.2.2
  have hpair : ∀ m n : ℕ, ∀ᵐ c₁ ∂F.μ.fst,
      ((codeToCoord L₁ c₁).1 ∈ D.S m ∧ (codeToCoord L₁ (T c₁)).1 ∈ D.S n ∧
        T (D.Θ_F m c₁) = D.Θ_F n (T c₁) ∧ (c₁, D.Θ_F m c₁) ∈ Good_t ∧
        D.Θ m (codeToCoord L₁ c₁).1 ∈ GoodSupp2 ∧ D.Θ n (codeToCoord L₁ (T c₁)).1 ∈ GoodSupp2) →
      D.w m (codeToCoord L₁ c₁).1 = D.w n (codeToCoord L₁ (T c₁)).1 := fun m n => by
    let qOf : CrossingCode → (Fin L₁.schedule.period × RadianTorus) × Bool := fun c => (codeToCoord L₁ c).1
    have hqOf_m : Measurable qOf := measurable_fst.comp (measurable_codeToCoord L₁)
    let B : Set CrossingCode :=
      (qOf ⁻¹' D.S m) ∩ ((qOf ∘ T) ⁻¹' D.S n) ∩ { c₁ | T (D.Θ_F m c₁) = D.Θ_F n (T c₁) } ∩
      ((fun c₁ => (c₁, D.Θ_F m c₁)) ⁻¹' Good_t) ∩ ((D.Θ m ∘ qOf) ⁻¹' GoodSupp2) ∩
      ((D.Θ n ∘ qOf ∘ T) ⁻¹' GoodSupp2)
    have hB_m : MeasurableSet B :=
      (((((hqOf_m (D.measurableSet_S m)).inter ((hqOf_m.comp hT_m) (D.measurableSet_S n))).inter
        (measurableSet_eq_fun (hT_m.comp (D.measurable_Θ_F m)) ((D.measurable_Θ_F n).comp hT_m))).inter
        ((measurable_id.prodMk (D.measurable_Θ_F m)) hGt_m)).inter
        (((D.Θ_meas m).comp hqOf_m) hGS2_m)).inter
        (((D.Θ_meas n).comp (hqOf_m.comp hT_m)) hGS2_m)
    have hwm_fin : ∀ᵐ c₁ ∂F.μ.fst, D.w m (qOf c₁) ≠ ⊤ := by
      have h0 : C.σ_fin.fst (D.w m ⁻¹' {⊤}) = 0 := by
        convert ae_iff.mp ((D.w_le_one_ae m).mono fun _ h => ne_top_of_le_ne_top ENNReal.one_ne_top h) using 2
        ext q; simp
      have hF0 := compCode_ac_σ_fin C (measurable_fst ((D.measurable_w m) (measurableSet_singleton ⊤)))
        (by rw [← Measure.map_apply measurable_fst ((D.measurable_w m) (measurableSet_singleton ⊤))]; exact h0)
      rw [ae_iff]
      have hm_top : MeasurableSet (qOf ⁻¹' (D.w m ⁻¹' {⊤})) := hqOf_m ((D.measurable_w m) (measurableSet_singleton ⊤))
      rw [show {a | ¬ D.w m (qOf a) ≠ ⊤} = qOf ⁻¹' (D.w m ⁻¹' {⊤}) by ext a; simp, Measure.fst_apply hm_top]
      exact hF0
    have hwn_fin : ∀ᵐ c₁ ∂F.μ.fst, D.w n (qOf (T c₁)) ≠ ⊤ := by
      have h0 : C.σ_fin.fst (D.w n ⁻¹' {⊤}) = 0 := by
        convert ae_iff.mp ((D.w_le_one_ae n).mono fun _ h => ne_top_of_le_ne_top ENNReal.one_ne_top h) using 2
        ext q; simp
      have hF0 := compCode_ac_σ_fin C (measurable_fst ((D.measurable_w n) (measurableSet_singleton ⊤)))
        (by rw [← Measure.map_apply measurable_fst ((D.measurable_w n) (measurableSet_singleton ⊤))]; exact h0)
      have hFfst0 : F.μ.fst (qOf ⁻¹' (D.w n ⁻¹' {⊤})) = 0 := by
        rw [Measure.fst_apply (hqOf_m ((D.measurable_w n) (measurableSet_singleton ⊤)))]
        exact hF0
      have hT0 : F.μ.fst (T ⁻¹' (qOf ⁻¹' (D.w n ⁻¹' {⊤}))) = 0 := by
        rw [← Measure.map_apply hT_m (hqOf_m ((D.measurable_w n) (measurableSet_singleton ⊤))), hfst_inv]
        exact hFfst0
      rw [ae_iff]; convert hT0 using 2; ext c₁; simp
    have hgoal := ae_eq_on_of_setLIntegral_eq (μ := F.μ.fst) hB_m ((D.measurable_w m).comp hqOf_m)
      ((D.measurable_w n).comp (hqOf_m.comp hT_m)) hwm_fin hwn_fin fun U hU hUB => ?_
    · filter_upwards [hgoal] with c₁ hc₁ hcond
      exact hc₁ ⟨⟨⟨⟨⟨hcond.1, hcond.2.1⟩, hcond.2.2.1⟩, hcond.2.2.2.1⟩, hcond.2.2.2.2.1⟩, hcond.2.2.2.2.2⟩
    let A_U := D.G_F m ∩ Prod.fst ⁻¹' U
    let A'_U := D.G_F n ∩ Prod.fst ⁻¹' (T_inv ⁻¹' U)
    have hA'U_m : MeasurableSet A'_U := (D.measurableSet_G_F n).inter (measurable_fst (hTi_m hU))
    have hGF_iff : ∀ (k : ℕ) (p : CrossingCode × CrossingCode), p ∈ SuppF → D.Θ k (qOf p.1) ∈ GoodSupp2 →
        (p ∈ D.G_F k ↔ qOf p.1 ∈ D.S k ∧ p.2 = D.Θ_F k p.1) := fun k p hp hΘ => by
      let u₁ := (codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (qOf p.1)
      constructor
      · intro hpG
        refine ⟨hpG.1, ?_⟩
        have h2 : codeToFund γ (codeHeightShift (-u₁) p.2) = D.Θ k (qOf p.1) := hpG.2
        unfold Θ_F; change p.2 = codeToFund γ (codeHeightShift u₁ (D.Θ k (qOf p.1)))
        rw [← h2, codeToFund_heightShift_comp_2b L₂ hp.2.1 hp.2.2.2.1 u₁ (-u₁), add_neg_cancel]
        have h0 : codeHeightShift 0 p.2 = p.2 := by rcases p.2 with ⟨b, A, a, k', z, E, Y⟩; simp [codeHeightShift]
        rw [h0]; exact (codeToFund_eq_self_of_fundDom L₂ hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2).symm
      · rintro ⟨hSk, hp2⟩
        refine ⟨hSk, ?_⟩
        change codeToFund γ (codeHeightShift (-u₁) p.2) = D.Θ k (qOf p.1)
        rw [hp2]; unfold Θ_F; dsimp only
        rw [codeToFund_heightShift_comp_2b L₂ hΘ.1 hΘ.2.1 (-u₁) u₁, neg_add_cancel]
        have h0 : codeHeightShift 0 (D.Θ k (qOf p.1)) = D.Θ k (qOf p.1) := by
          rcases D.Θ k (qOf p.1) with ⟨b, A, a, k', z, E, Y⟩; simp [codeHeightShift]
        rw [h0]; exact codeToFund_eq_self_of_fundDom L₂ hΘ.1 hΘ.2.1 hΘ.2.2
    have hpre_eq : ∀ p ∈ Good_t, (R_pair p ∈ A'_U ↔ p ∈ A_U) := fun p hpG => by
      have hpR_supp : R_pair p ∈ SuppF := by
        have h1 := unstableShiftFund_neg_cancel L₁ hpG.1.1.1 hpG.1.1.2.2.1 hpG.1.1.2.2.2.2.1 hpG.1.2
        have h2 := unstableShiftFund_neg_cancel L₂ hpG.1.1.2.1 hpG.1.1.2.2.2.1 hpG.1.1.2.2.2.2.2 hpG.2
        exact ⟨h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1⟩
      constructor
      · rintro ⟨hp'G, hp'U⟩
        have hcU : p.1 ∈ U := by
          have h1 : T_inv (T p.1) ∈ U := hp'U
          have hR1 : T_inv (T p.1) = p.1 := congrArg Prod.fst (hR_cancel p hpG)
          rwa [hR1] at h1
        have hcB := hUB hcU
        have hp'2 : T p.2 = D.Θ_F n (T p.1) := ((hGF_iff n (R_pair p) hpR_supp hcB.2).mp hp'G).2
        have hRp_eq : R_pair p = R_pair (p.1, D.Θ_F m p.1) :=
          Prod.ext rfl (hp'2.trans hcB.1.1.1.2.symm)
        have hp_eq : p = (p.1, D.Θ_F m p.1) := by
          have h1 := hR_cancel p hpG
          have h2 := hR_cancel (p.1, D.Θ_F m p.1) hcB.1.1.2
          calc p = (T_inv (R_pair p).1, T_inv (R_pair p).2) := h1.symm
            _ = (T_inv (R_pair (p.1, D.Θ_F m p.1)).1, T_inv (R_pair (p.1, D.Θ_F m p.1)).2) := by rw [hRp_eq]
            _ = (p.1, D.Θ_F m p.1) := h2
        refine ⟨(hGF_iff m p hpG.1.1 hcB.1.2).mpr ⟨hcB.1.1.1.1.1, congrArg Prod.snd hp_eq⟩, hcU⟩
      · rintro ⟨hpG_m, hcU⟩
        have hcB := hUB hcU
        have hp2 : p.2 = D.Θ_F m p.1 := ((hGF_iff m p hpG.1.1 hcB.1.2).mp hpG_m).2
        refine ⟨(hGF_iff n (R_pair p) hpR_supp hcB.2).mpr ⟨hcB.1.1.1.1.2, ?_⟩, ?_⟩
        · change T p.2 = D.Θ_F n (T p.1); rw [hp2]; exact hcB.1.1.1.2
        · change T_inv (T p.1) ∈ U
          have hR1 : T_inv (T p.1) = p.1 := congrArg Prod.fst (hR_cancel p hpG)
          rwa [hR1]
    have hmeas_eq : F.μ A_U = F.μ A'_U := by
      have h1 : F.μ A'_U = F.μ (R_pair ⁻¹' A'_U) := by rw [← Measure.map_apply hRp_m hA'U_m, hinv_t]
      rw [h1]; refine measure_congr ?_
      filter_upwards [hGt_ae] with p hpG
      exact (hpre_eq p hpG).symm
    have hLHS : F.μ A_U = ∫⁻ c₁ in U, D.w m (qOf c₁) ∂F.μ.fst := by
      let indU : CrossingCode × CrossingCode → ℝ≥0∞ := (Prod.fst ⁻¹' U).indicator (fun _ => (1 : ℝ≥0∞))
      have h1 := D.lintegral_F_restrict_G_F m (f := indU) (measurable_const.indicator (measurable_fst hU))
      have hlhs : ∫⁻ p in D.G_F m, indU p ∂F.μ = F.μ A_U := by
        change ∫⁻ p in D.G_F m, (Prod.fst ⁻¹' U).indicator 1 p ∂F.μ = F.μ A_U
        rw [lintegral_indicator_one (measurable_fst hU), Measure.restrict_apply (measurable_fst hU), inter_comm]
      rw [hlhs] at h1; rw [h1, ← lintegral_indicator hU]
      congr 1; funext c₁
      by_cases hc : c₁ ∈ U
      · have hSm : (codeToCoord L₁ c₁).1 ∈ D.S m := (hUB hc).1.1.1.1.1
        simp only [hSm, ↓reduceIte, indU, indicator_of_mem hc,
          indicator_of_mem (show (c₁, D.Θ_F m c₁) ∈ Prod.fst ⁻¹' U from hc), mul_one, qOf]
      · simp only [indicator_of_notMem hc]
        by_cases hs : (codeToCoord L₁ c₁).1 ∈ D.S m
        · simp only [hs, ↓reduceIte, indU, indicator_of_notMem (show (c₁, D.Θ_F m c₁) ∉ Prod.fst ⁻¹' U from hc), mul_zero]
        · simp only [hs, ↓reduceIte]
    have hRHS : F.μ A'_U = ∫⁻ c₁ in U, D.w n (qOf (T c₁)) ∂F.μ.fst := by
      let U' := T_inv ⁻¹' U
      have hU'_m : MeasurableSet U' := hTi_m hU
      let indU' : CrossingCode × CrossingCode → ℝ≥0∞ := (Prod.fst ⁻¹' U').indicator (fun _ => (1 : ℝ≥0∞))
      have h1 := D.lintegral_F_restrict_G_F n (f := indU') (measurable_const.indicator (measurable_fst hU'_m))
      have hlhs : ∫⁻ p in D.G_F n, indU' p ∂F.μ = F.μ A'_U := by
        change ∫⁻ p in D.G_F n, (Prod.fst ⁻¹' U').indicator 1 p ∂F.μ = F.μ A'_U
        rw [lintegral_indicator_one (measurable_fst hU'_m), Measure.restrict_apply (measurable_fst hU'_m), inter_comm]
      rw [hlhs] at h1
      have h2 : ∫⁻ c₁, (if qOf c₁ ∈ D.S n then D.w n (qOf c₁) * indU' (c₁, D.Θ_F n c₁) else 0) ∂F.μ.fst =
          ∫⁻ c₁, (if qOf (T c₁) ∈ D.S n then D.w n (qOf (T c₁)) * indU' (T c₁, D.Θ_F n (T c₁)) else 0) ∂F.μ.fst := by
        conv_lhs => rw [← hfst_inv]
        exact lintegral_map (Measurable.ite (hqOf_m (D.measurableSet_S n))
          (((D.measurable_w n).comp hqOf_m).mul
            ((measurable_const.indicator (measurable_fst hU'_m)).comp (measurable_id.prodMk (D.measurable_Θ_F n))))
          measurable_const) hT_m
      rw [h1, h2, ← lintegral_indicator hU]
      refine lintegral_congr_ae ?_
      have hGt_fst : ∀ᵐ c₁ ∂F.μ.fst, labelCodeOf c₁ = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
          IsRegCode γ c₁ ∧ c₁ ∈ fundDomCode γ ∧ IsRegCode γ (unstableShiftRaw γ t c₁) := by
        let G1 : Set CrossingCode :=
          (labelCodeOf ⁻¹' {(L₁.schedule.isAlternating, L₁.scale, L₁.multiplier)}) ∩
          { c₁ | IsRegCode γ c₁ } ∩ fundDomCode γ ∩ { c₁ | IsRegCode γ (unstableShiftRaw γ t c₁) }
        have hG1_m : MeasurableSet G1 :=
          (((measurable_labelCodeOf (measurableSet_singleton _)).inter (measurableSet_isRegCode γ)).inter
            (measurableSet_fundDomCode γ)).inter
            (measurable_unstableShiftRaw_comp_3b γ measurable_const measurable_id (measurableSet_isRegCode γ))
        have hnull : F.μ (Prod.fst ⁻¹' G1ᶜ) = 0 := by
          refine measure_mono_null (fun p hp => ?_) (ae_iff.mp hGt_ae)
          intro hG
          exact hp ⟨⟨⟨hG.1.1.1, hG.1.1.2.2.1⟩, hG.1.1.2.2.2.2.1⟩, hG.1.2⟩
        have h1' : F.μ.fst G1ᶜ = 0 := by rw [Measure.fst_apply hG1_m.compl]; exact hnull
        filter_upwards [ae_iff.mpr h1'] with c₁ hc₁
        exact ⟨hc₁.1.1.1, hc₁.1.1.2, hc₁.1.2, hc₁.2⟩
      filter_upwards [hGt_fst] with c₁ hc₁
      have hback : T_inv (T c₁) = c₁ := (unstableShiftFund_neg_cancel L₁ hc₁.1 hc₁.2.1 hc₁.2.2.1 hc₁.2.2.2).2.2.2
      by_cases hc : c₁ ∈ U
      · have hTcU' : T c₁ ∈ U' := by change T_inv (T c₁) ∈ U; rwa [hback]
        have hSn : qOf (T c₁) ∈ D.S n := (hUB hc).1.1.1.1.2
        simp only [hSn, ↓reduceIte, indU', indicator_of_mem hc,
          indicator_of_mem (show (T c₁, D.Θ_F n (T c₁)) ∈ Prod.fst ⁻¹' U' from hTcU'), mul_one]
      · have hTcNot : T c₁ ∉ U' := by change T_inv (T c₁) ∉ U; rwa [hback]
        simp only [indicator_of_notMem hc]
        by_cases hs : qOf (T c₁) ∈ D.S n
        · simp only [hs, ↓reduceIte, indU', indicator_of_notMem (show (T c₁, D.Θ_F n (T c₁)) ∉ Prod.fst ⁻¹' U' from hTcNot), mul_zero]
        · simp only [hs, ↓reduceIte]
    change ∫⁻ c₁ in U, D.w m (qOf c₁) ∂F.μ.fst = ∫⁻ c₁ in U, D.w n (qOf (T c₁)) ∂F.μ.fst
    rw [← hLHS, ← hRHS, hmeas_eq]
  have hall_c₁ := ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => hpair m n
  have hall_p : ∀ᵐ p ∂F.μ, ∀ m n : ℕ,
      ((codeToCoord L₁ p.1).1 ∈ D.S m ∧ (codeToCoord L₁ (T p.1)).1 ∈ D.S n ∧
        T (D.Θ_F m p.1) = D.Θ_F n (T p.1) ∧ (p.1, D.Θ_F m p.1) ∈ Good_t ∧
        D.Θ m (codeToCoord L₁ p.1).1 ∈ GoodSupp2 ∧ D.Θ n (codeToCoord L₁ (T p.1)).1 ∈ GoodSupp2) →
      D.w m (codeToCoord L₁ p.1).1 = D.w n (codeToCoord L₁ (T p.1)).1 := by
    obtain ⟨N, hN_sub, hN_m, hN_0⟩ := exists_measurable_superset_of_null (ae_iff.mp hall_c₁)
    rw [ae_iff]; refine measure_mono_null (t := Prod.fst ⁻¹' N) (fun p hp => hN_sub hp) ?_
    rw [← Measure.fst_apply hN_m]; exact hN_0
  have hmem_G : ∀ᵐ p ∂F.μ, p ∈ ⋃ m : ℕ, D.G_F m := ae_iff.mpr D.iUnion_G_F_compl_null
  have hmem_G' : ∀ᵐ p ∂F.μ, R_pair p ∈ ⋃ n : ℕ, D.G_F n := by
    have hUm := MeasurableSet.iUnion D.measurableSet_G_F
    rw [ae_iff]; change F.μ (R_pair ⁻¹' (⋃ n : ℕ, D.G_F n)ᶜ) = 0
    rw [← Measure.map_apply hRp_m hUm.compl, hinv_t]; exact D.iUnion_G_F_compl_null
  have hcomp_supp : ∀ᵐ p ∂F.μ, (compCode γ L₁ p).2 ∈ GoodSupp2 := by
    have h0 : C.σ_fin (Prod.snd ⁻¹' GoodSupp2ᶜ) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.mp C.supp_ae)
      intro hs; exact hx hs.2
    exact ae_iff.mpr (compCode_ac_σ_fin C (measurable_snd hGS2_m.compl) h0)
  have hcomp_supp' : ∀ᵐ p ∂F.μ, (compCode γ L₁ (R_pair p)).2 ∈ GoodSupp2 := by
    have h := hcomp_supp; rw [← hinv_t] at h
    exact ae_of_ae_map hRp_m.aemeasurable h
  filter_upwards [hGt_ae, hmem_G, hmem_G', hall_p, hcomp_supp, hcomp_supp'] with p hpG hpGF hp'GF heq hs1 hs2
  obtain ⟨m, hm⟩ := mem_iUnion.mp hpGF
  obtain ⟨n, hn⟩ := mem_iUnion.mp hp'GF
  change D.α (compCode γ L₁ (R_pair p)) = D.α (compCode γ L₁ p)
  rw [D.α_eq_w_on_G hm, D.α_eq_w_on_G hn]
  have hΘm : D.Θ m (codeToCoord L₁ p.1).1 ∈ GoodSupp2 := by
    change D.Θ m (compCode γ L₁ p).1 ∈ GoodSupp2; rw [← hm.2]; exact hs1
  have hΘn : D.Θ n (codeToCoord L₁ (T p.1)).1 ∈ GoodSupp2 := by
    change D.Θ n (compCode γ L₁ (R_pair p)).1 ∈ GoodSupp2; rw [← hn.2]; exact hs2
  have hp2_eq : p.2 = D.Θ_F m p.1 := by
    let u₁ := (codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1
    have h2 : codeToFund γ (codeHeightShift (-u₁) p.2) = D.Θ m (codeToCoord L₁ p.1).1 := hm.2
    unfold Θ_F; change p.2 = codeToFund γ (codeHeightShift u₁ (D.Θ m (codeToCoord L₁ p.1).1))
    rw [← h2, codeToFund_heightShift_comp_2b L₂ hpG.1.1.2.1 hpG.1.1.2.2.2.1 u₁ (-u₁), add_neg_cancel]
    have h0 : codeHeightShift 0 p.2 = p.2 := by rcases p.2 with ⟨b, A, a, k', z, E, Y⟩; simp [codeHeightShift]
    rw [h0]; exact (codeToFund_eq_self_of_fundDom L₂ hpG.1.1.2.1 hpG.1.1.2.2.2.1 hpG.1.1.2.2.2.2.2).symm
  have hp'2_eq : T p.2 = D.Θ_F n (T p.1) := by
    have h2s := unstableShiftFund_neg_cancel L₂ hpG.1.1.2.1 hpG.1.1.2.2.2.1 hpG.1.1.2.2.2.2.2 hpG.2
    let u₂ := (codeToCoord L₁ (T p.1)).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ (T p.1)).1
    have h2 : codeToFund γ (codeHeightShift (-u₂) (T p.2)) = D.Θ n (codeToCoord L₁ (T p.1)).1 := hn.2
    unfold Θ_F; change T p.2 = codeToFund γ (codeHeightShift u₂ (D.Θ n (codeToCoord L₁ (T p.1)).1))
    rw [← h2, codeToFund_heightShift_comp_2b L₂ h2s.1 h2s.2.1 u₂ (-u₂), add_neg_cancel]
    have h0 : codeHeightShift 0 (T p.2) = T p.2 := by rcases T p.2 with ⟨b, A, a, k', z, E, Y⟩; simp [codeHeightShift]
    rw [h0]; exact (codeToFund_eq_self_of_fundDom L₂ h2s.1 h2s.2.1 h2s.2.2.1).symm
  symm
  exact heq m n ⟨hm.1, hn.1, by rw [← hp2_eq]; exact hp'2_eq, by rw [← hp2_eq]; exact hpG, hΘm, hΘn⟩

/-! ### 2. Main Stage 3b4b Theorem: Transported-Atom Invariance Along Canonical Unstable Arcs -/

/-- **Main Stage 3b Theorem (closes Stage 3)**: for `C.σ_fin`-a.e. `x` and Lebesgue-a.e. `t : ℝ`,
both canonical unstable arcs through `(normCrossingCode L₁ x.1, x.2)` are regular at `t`, and
`unstableArcStep γ L₁ t x` lies in `⋃ n, D.G n` with the exact same conditional atom weight
`D.α` as `x`. -/
theorem unstable_arc_transported_atom_ae (D : GraphDecomp C) (hγ : 0 ≤ γ)
    (heq6 : ∀ᵐ x ∂C.σ_fin,
      matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 ∧
      matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 ∧
      (D.L_mat x).det = L₁.multiplier / L₂.multiplier) :
    ∀ᵐ x ∂C.σ_fin, ∀ᵐ t ∂(volume : Measure ℝ),
      IsRegCode γ (unstableShiftRaw γ t (normCrossingCode L₁ x.1)) ∧
      IsRegCode γ (unstableShiftRaw γ t x.2) ∧
      unstableArcStep γ L₁ t x ∈ (⋃ n : ℕ, D.G n) ∧
      D.α (unstableArcStep γ L₁ t x) = D.α x := by
  have : IsProbabilityMeasure F.μ := F.isProb
  have : IsFiniteMeasure C.σ_fin := C.σ_fin_finite
  let UG : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) := ⋃ n : ℕ, D.G n
  have hUG_m : MeasurableSet UG := MeasurableSet.iUnion D.measurableSet_G
  let GoodComp : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    { z | z.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
      labelCodeOf z.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ z.2 ∧ z.2 ∈ fundDomCode γ ∧
      ∀ k : ℤ, compDateStepZ γ L₁ k z ∈ UG ∧ D.α (compDateStepZ γ L₁ k z) = D.α z }
  have hGC_m : MeasurableSet GoodComp := by
    have h1 : MeasurableSet { z : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
        z.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule } :=
      (measurable_fst.comp measurable_fst) (measurableSet_scheduleRegSet L₁.scale L₁.schedule)
    have h2 : MeasurableSet { z : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
        labelCodeOf z.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) } :=
      (measurable_labelCodeOf.comp measurable_snd) (measurableSet_singleton _)
    have h3 : MeasurableSet { z : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
        IsRegCode γ z.2 } := measurable_snd (measurableSet_isRegCode γ)
    have h4 : MeasurableSet { z : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
        z.2 ∈ fundDomCode γ } := measurable_snd (measurableSet_fundDomCode γ)
    have h5 : MeasurableSet { z : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
        ∀ k : ℤ, compDateStepZ γ L₁ k z ∈ UG ∧ D.α (compDateStepZ γ L₁ k z) = D.α z } := by
      have heq : { z : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
          ∀ k : ℤ, compDateStepZ γ L₁ k z ∈ UG ∧ D.α (compDateStepZ γ L₁ k z) = D.α z } =
          ⋂ k : ℤ, ((compDateStepZ γ L₁ k ⁻¹' UG) ∩ { z | D.α (compDateStepZ γ L₁ k z) = D.α z }) := by
        ext z; simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage]
      rw [heq]
      exact MeasurableSet.iInter fun k =>
        ((measurable_compDateStepZ γ L₁ k) hUG_m).inter
          (measurableSet_eq_fun (D.measurable_α.comp (measurable_compDateStepZ γ L₁ k)) D.measurable_α)
    have heqG : GoodComp =
        { z | z.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule } ∩
        { z | labelCodeOf z.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) } ∩
        { z | IsRegCode γ z.2 } ∩ { z | z.2 ∈ fundDomCode γ } ∩
        { z | ∀ k : ℤ, compDateStepZ γ L₁ k z ∈ UG ∧ D.α (compDateStepZ γ L₁ k z) = D.α z } := by
      ext z; simp only [GoodComp, mem_ofPred_eq, mem_inter_iff, and_assoc]
    rw [heqG]; exact (((h1.inter h2).inter h3).inter h4).inter h5
  have hGC_ae : ∀ᵐ z ∂C.σ_fin, z ∈ GoodComp := by
    have hZ_G : ∀ k : ℤ, ∀ᵐ z ∂C.σ_fin, compDateStepZ γ L₁ k z ∈ UG := fun k => by
      have h : ∀ᵐ z ∂C.σ_fin, z ∈ UG := ae_iff.mpr D.iUnion_G_compl_null
      rw [← σ_fin_inv_compDateStepZ C k] at h
      exact ae_of_ae_map (measurable_compDateStepZ γ L₁ k).aemeasurable h
    have hZ_α : ∀ k : ℤ, ∀ᵐ z ∂C.σ_fin, D.α (compDateStepZ γ L₁ k z) = D.α z := fun k => by
      cases k with
      | ofNat m =>
        induction m with
        | zero => exact Eventually.of_forall fun _ => rfl
        | succ m ih =>
          have hstep : ∀ᵐ z ∂C.σ_fin, D.α (compDateStep γ L₁ (compDateStepZ γ L₁ (Int.ofNat m) z)) =
              D.α (compDateStepZ γ L₁ (Int.ofNat m) z) := by
            have h := D.α_compDateStep_ae; rw [← σ_fin_inv_compDateStepZ C (Int.ofNat m)] at h
            exact ae_of_ae_map (measurable_compDateStepZ γ L₁ (Int.ofNat m)).aemeasurable h
          filter_upwards [ih, hstep] with z h1 h2
          rw [show compDateStepZ γ L₁ (Int.ofNat (m + 1)) z = compDateStep γ L₁ (compDateStepZ γ L₁ (Int.ofNat m) z) from
            Function.iterate_succ_apply' (compDateStep γ L₁) m z]
          exact h2.trans h1
      | negSucc m =>
        induction m with
        | zero => exact D.α_compDateStepInv_ae
        | succ m ih =>
          have hstep : ∀ᵐ z ∂C.σ_fin, D.α (compDateStepInv γ L₁ (compDateStepZ γ L₁ (Int.negSucc m) z)) =
              D.α (compDateStepZ γ L₁ (Int.negSucc m) z) := by
            have h := D.α_compDateStepInv_ae; rw [← σ_fin_inv_compDateStepZ C (Int.negSucc m)] at h
            exact ae_of_ae_map (measurable_compDateStepZ γ L₁ (Int.negSucc m)).aemeasurable h
          filter_upwards [ih, hstep] with z h1 h2
          rw [show compDateStepZ γ L₁ (Int.negSucc (m + 1)) z = compDateStepInv γ L₁ (compDateStepZ γ L₁ (Int.negSucc m) z) from
            Function.iterate_succ_apply' (compDateStepInv γ L₁) (m + 1) z]
          exact h2.trans h1
    filter_upwards [C.supp_ae, ae_all_iff.mpr hZ_G, ae_all_iff.mpr hZ_α] with z hs hG hα
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, fun k => ⟨hG k, hα k⟩⟩
  have hGC_Z : ∀ {z}, z ∈ GoodComp → ∀ j : ℤ, compDateStepZ γ L₁ j z ∈ GoodComp ∧
      D.α (compDateStepZ γ L₁ j z) = D.α z := fun {z} hz j => by
    have hreg_j : (compDateStepZ γ L₁ j z).1.1 ∈ scheduleRegSet L₁.scale L₁.schedule := by
      cases j with
      | ofNat m =>
        induction m with
        | zero => exact hz.1
        | succ m ih =>
          rw [show compDateStepZ γ L₁ (Int.ofNat (m + 1)) z = compDateStep γ L₁ (compDateStepZ γ L₁ (Int.ofNat m) z) from
            Function.iterate_succ_apply' (compDateStep γ L₁) m z]
          obtain ⟨E, Y, χ, hr⟩ := ih; exact ⟨_, _, χ, isScheduleRegular_scheduleMap hr⟩
      | negSucc m =>
        induction m with
        | zero =>
          obtain ⟨E, Y, χ, hr⟩ := hz.1; exact ⟨_, _, χ, isScheduleRegular_scheduleInvMap hr⟩
        | succ m ih =>
          rw [show compDateStepZ γ L₁ (Int.negSucc (m + 1)) z = compDateStepInv γ L₁ (compDateStepZ γ L₁ (Int.negSucc m) z) from
            Function.iterate_succ_apply' (compDateStepInv γ L₁) (m + 1) z]
          obtain ⟨E, Y, χ, hr⟩ := ih; exact ⟨_, _, χ, isScheduleRegular_scheduleInvMap hr⟩
    have hsupp_j := compDateStepZ_supp L₁ L₂ j hz.2.1 hz.2.2.1 hz.2.2.2.1
    refine ⟨⟨hreg_j, hsupp_j.1, hsupp_j.2.1, hsupp_j.2.2, fun k => ?_⟩, (hz.2.2.2.2 j).2⟩
    rw [compDateStepZ_add L₁ L₂ k j hz.2.1 hz.2.2.1 hz.2.2.2.1]
    exact ⟨(hz.2.2.2.2 (k + j)).1, (hz.2.2.2.2 (k + j)).2.trans (hz.2.2.2.2 j).2.symm⟩
  have hnorm_m : Measurable (normCrossingCode L₁) :=
    (measurable_coordToCode L₁).comp (measurable_id.prodMk (measurable_logNormStableVel L₁.scale L₁.schedule))
  let GoodTX : Set (ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)) :=
    { tx | IsRegCode γ (unstableShiftRaw γ tx.1 (normCrossingCode L₁ tx.2.1)) ∧
      IsRegCode γ (unstableShiftRaw γ tx.1 tx.2.2) ∧
      unstableArcStep γ L₁ tx.1 tx.2 ∈ GoodComp ∧
      D.α (unstableArcStep γ L₁ tx.1 tx.2) = D.α tx.2 }
  have hGTX_m : MeasurableSet GoodTX := by
    have h1 : MeasurableSet { tx : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) |
        IsRegCode γ (unstableShiftRaw γ tx.1 (normCrossingCode L₁ tx.2.1)) } :=
      measurable_unstableShiftRaw_comp_3b γ measurable_fst (hnorm_m.comp (measurable_fst.comp measurable_snd))
        (measurableSet_isRegCode γ)
    have h2 : MeasurableSet { tx : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) |
        IsRegCode γ (unstableShiftRaw γ tx.1 tx.2.2) } :=
      measurable_unstableShiftRaw_comp_3b γ measurable_fst (measurable_snd.comp measurable_snd)
        (measurableSet_isRegCode γ)
    have h3 : MeasurableSet { tx : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) |
        unstableArcStep γ L₁ tx.1 tx.2 ∈ GoodComp } := (measurable_unstableArcStep γ L₁) hGC_m
    have h4 : MeasurableSet { tx : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) |
        D.α (unstableArcStep γ L₁ tx.1 tx.2) = D.α tx.2 } :=
      measurableSet_eq_fun (D.measurable_α.comp (measurable_unstableArcStep γ L₁)) (D.measurable_α.comp measurable_snd)
    have heq : GoodTX =
        { tx | IsRegCode γ (unstableShiftRaw γ tx.1 (normCrossingCode L₁ tx.2.1)) } ∩
        { tx | IsRegCode γ (unstableShiftRaw γ tx.1 tx.2.2) } ∩
        { tx | unstableArcStep γ L₁ tx.1 tx.2 ∈ GoodComp } ∩
        { tx | D.α (unstableArcStep γ L₁ tx.1 tx.2) = D.α tx.2 } := by
      ext tx; simp only [GoodTX, mem_ofPred_eq, mem_inter_iff, and_assoc]
    rw [heq]; exact ((h1.inter h2).inter h3).inter h4
  let P : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    { x | ∀ᵐ t ∂(volume : Measure ℝ), (t, x) ∈ GoodTX }
  have hP_m : MeasurableSet P := by
    have heq : P = (fun x => (volume : Measure ℝ) ((fun t => (t, x)) ⁻¹' GoodTXᶜ)) ⁻¹' {0} := by
      ext x; simp only [P, mem_ofPred_eq, mem_preimage, mem_singleton_iff, ae_iff]; rfl
    rw [heq]
    exact (measurable_measure_prodMk_right hGTX_m.compl) (measurableSet_singleton 0)
  have hae_scale : ∀ {c : ℝ} (_hc : c ≠ 0) {Q : Set ℝ}, MeasurableSet Q →
      (∀ᵐ s ∂(volume : Measure ℝ), s ∈ Q) → ∀ᵐ t ∂(volume : Measure ℝ), c * t ∈ Q := fun {c} hc {Q} hQ hQ_ae => by
    have h0 : volume Qᶜ = 0 := ae_iff.mp hQ_ae
    have hm : Measurable (fun t : ℝ => c * t) := measurable_const.mul measurable_id
    have h1 := Measure.map_apply hm hQ.compl (μ := (volume : Measure ℝ))
    rw [show (fun x : ℝ => c * x) = (c * ·) from rfl, Real.map_volume_mul_left hc,
      Measure.smul_apply, smul_eq_mul, h0, mul_zero] at h1
    exact ae_iff.mpr h1.symm
  -- Step 1: `∀ᵐ p ∂F.μ, compCode γ L₁ p ∈ P`
  have hP_F : ∀ᵐ p ∂F.μ, compCode γ L₁ p ∈ P := by
    let GoodSP : Set (ℝ × (CrossingCode × CrossingCode)) :=
      { sp | IsRegCode γ (unstableShiftRaw γ sp.1 sp.2.1) ∧
        IsRegCode γ (unstableShiftRaw γ sp.1 sp.2.2) ∧
        compCode γ L₁ (unstableShiftFund γ sp.1 sp.2.1, unstableShiftFund γ sp.1 sp.2.2) ∈ GoodComp ∧
        D.α_F (unstableShiftFund γ sp.1 sp.2.1, unstableShiftFund γ sp.1 sp.2.2) = D.α_F sp.2 }
    have hR_joint : Measurable (fun sp : ℝ × (CrossingCode × CrossingCode) =>
        (unstableShiftFund γ sp.1 sp.2.1, unstableShiftFund γ sp.1 sp.2.2)) :=
      (measurable_unstableShiftFund_comp γ measurable_fst (measurable_fst.comp measurable_snd)).prodMk
        (measurable_unstableShiftFund_comp γ measurable_fst (measurable_snd.comp measurable_snd))
    have hGSP_m : MeasurableSet GoodSP := by
      have h1 : MeasurableSet { sp : ℝ × (CrossingCode × CrossingCode) | IsRegCode γ (unstableShiftRaw γ sp.1 sp.2.1) } :=
        measurable_unstableShiftRaw_comp_3b γ measurable_fst (measurable_fst.comp measurable_snd)
          (measurableSet_isRegCode γ)
      have h2 : MeasurableSet { sp : ℝ × (CrossingCode × CrossingCode) | IsRegCode γ (unstableShiftRaw γ sp.1 sp.2.2) } :=
        measurable_unstableShiftRaw_comp_3b γ measurable_fst (measurable_snd.comp measurable_snd)
          (measurableSet_isRegCode γ)
      have h3 : MeasurableSet { sp : ℝ × (CrossingCode × CrossingCode) |
          compCode γ L₁ (unstableShiftFund γ sp.1 sp.2.1, unstableShiftFund γ sp.1 sp.2.2) ∈ GoodComp } :=
        ((measurable_compCode γ L₁).comp hR_joint) hGC_m
      have h4 : MeasurableSet { sp : ℝ × (CrossingCode × CrossingCode) |
          D.α_F (unstableShiftFund γ sp.1 sp.2.1, unstableShiftFund γ sp.1 sp.2.2) = D.α_F sp.2 } :=
        measurableSet_eq_fun (D.measurable_α_F.comp hR_joint) (D.measurable_α_F.comp measurable_snd)
      have heq : GoodSP =
          { sp | IsRegCode γ (unstableShiftRaw γ sp.1 sp.2.1) } ∩
          { sp | IsRegCode γ (unstableShiftRaw γ sp.1 sp.2.2) } ∩
          { sp | compCode γ L₁ (unstableShiftFund γ sp.1 sp.2.1, unstableShiftFund γ sp.1 sp.2.2) ∈ GoodComp } ∩
          { sp | D.α_F (unstableShiftFund γ sp.1 sp.2.1, unstableShiftFund γ sp.1 sp.2.2) = D.α_F sp.2 } := by
        ext sp; simp only [GoodSP, mem_ofPred_eq, mem_inter_iff, and_assoc]
      rw [heq]; exact ((h1.inter h2).inter h3).inter h4
    have hprod0 : ((volume : Measure ℝ).prod F.μ) GoodSPᶜ = 0 := by
      rw [Measure.prod_apply hGSP_m.compl]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hGSP_m.compl)).mpr ?_
      refine Eventually.of_forall fun s => ?_
      obtain ⟨hreg_s, hinv_s⟩ := D.F_unstableShiftFund_inv hγ heq6 s
      have hα_s := D.α_F_unstableShiftFund_ae hγ heq6 s
      have hGC_F : ∀ᵐ p ∂F.μ, compCode γ L₁ p ∈ GoodComp :=
        ae_iff.mpr (compCode_ac_σ_fin C hGC_m.compl (ae_iff.mp hGC_ae))
      have hGC_s : ∀ᵐ p ∂F.μ, compCode γ L₁ (unstableShiftFund γ s p.1, unstableShiftFund γ s p.2) ∈ GoodComp := by
        have h := hGC_F; rw [← hinv_s] at h
        exact ae_of_ae_map ((measurable_unstableShiftFund_comp γ measurable_const measurable_fst).prodMk
          (measurable_unstableShiftFund_comp γ measurable_const measurable_snd)).aemeasurable h
      change F.μ (Prod.mk s ⁻¹' GoodSPᶜ) = 0
      exact ae_iff.mp (by filter_upwards [hreg_s, hGC_s, hα_s] with p hpr hp1 hp2; exact ⟨hpr.1, hpr.2, hp1, hp2⟩)
    rw [Measure.prod_apply_symm hGSP_m.compl] at hprod0
    have hF_ae_s : ∀ᵐ p ∂F.μ, ∀ᵐ s ∂(volume : Measure ℝ), (s, p) ∈ GoodSP := by
      filter_upwards [(lintegral_eq_zero_iff (measurable_measure_prodMk_right hGSP_m.compl)).mp hprod0] with p hp
      exact ae_iff.mpr hp
    filter_upwards [ae_iff.mpr F.supp, hF_ae_s] with p hp hsp
    let u := (codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1
    let Q_p : Set ℝ := (fun s => (s, p)) ⁻¹' GoodSP
    have hQp_m : MeasurableSet Q_p := (measurable_id.prodMk measurable_const) hGSP_m
    have hsc := hae_scale (Real.exp_ne_zero u) hQp_m hsp
    filter_upwards [hsc] with t ht
    obtain ⟨ht1_norm, ht2_x, hlbl_arc, hreg_arc, hfd_arc, ⟨k, hk⟩⟩ :=
      compCode_unstableShiftFund_eq_compDateStepZ_unstableArcStep L₁ L₂ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2
        ht.1 ht.2.1
    have hinv_k : unstableArcStep γ L₁ t (compCode γ L₁ p) =
        compDateStepZ γ L₁ (-k) (compCode γ L₁ (unstableShiftFund γ (Real.exp u * t) p.1,
          unstableShiftFund γ (Real.exp u * t) p.2)) := by
      rw [hk, compDateStepZ_neg_cancel L₁ L₂ k hlbl_arc hreg_arc hfd_arc]
    have hGC_arc := hGC_Z ht.2.2.1 (-k)
    rw [← hinv_k] at hGC_arc
    exact ⟨ht1_norm, ht2_x, hGC_arc.1, hGC_arc.2.trans ht.2.2.2⟩
  -- Step 2: `∀ᵐ x ∂C.σ_fin, x ∈ P → compDateStep γ L₁ x ∈ P`
  have hP_step : ∀ᵐ x ∂C.σ_fin, x ∈ P → compDateStep γ L₁ x ∈ P := by
    filter_upwards [C.supp_ae, D.α_compDateStep_ae] with x hxs hαx hxP
    let r := logC1 L₁.scale L₁.schedule x.1
    have hQx_m : MeasurableSet { t : ℝ | (t, x) ∈ GoodTX } := (measurable_id.prodMk measurable_const) hGTX_m
    have hsc := hae_scale (Real.exp_ne_zero (-r)) hQx_m hxP
    filter_upwards [hsc] with s hs
    have ht_eq : Real.exp r * (Real.exp (-r) * s) = s := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hcomm := unstableArcStep_compDateStep L₁ L₂ hxs.1 hxs.2.1 hxs.2.2.1 hs.1 hs.2.1
    dsimp only at hcomm
    rw [show logC1 L₁.scale L₁.schedule x.1 = r from rfl, ht_eq] at hcomm
    have hGC_1 := hGC_Z hs.2.2.1 (Int.ofNat 1)
    change compDateStep γ L₁ (unstableArcStep γ L₁ (Real.exp (-r) * s) x) ∈ GoodComp ∧
      D.α (compDateStep γ L₁ (unstableArcStep γ L₁ (Real.exp (-r) * s) x)) =
        D.α (unstableArcStep γ L₁ (Real.exp (-r) * s) x) at hGC_1
    refine ⟨hcomm.1, hcomm.2.1, ?_, ?_⟩
    · rw [hcomm.2.2]; exact hGC_1.1
    · rw [hcomm.2.2, hGC_1.2, hs.2.2.2, hαx]
  -- Step 3: Conclude by `ae_of_compCode_ae_of_compDateStep_inv`!
  filter_upwards [ae_of_compCode_ae_of_compDateStep_inv C hP_m hP_F hP_step] with x hx
  filter_upwards [hx] with t ht
  exact ⟨ht.1, ht.2.1, (ht.2.2.1.2.2.2.2 0).1, ht.2.2.2⟩

/-- Convenience wrapper discharging `heq6` from `D.L_mat_eq6_ae hnorm`. -/
theorem unstable_arc_transported_atom_ae_of_hnorm (D : GraphDecomp C) (hγ : 0 ≤ γ)
    (hnorm : ∀ n : ℕ, ∀ x ∈ (D.P n).K,
      (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1) :
    ∀ᵐ x ∂C.σ_fin, ∀ᵐ t ∂(volume : Measure ℝ),
      IsRegCode γ (unstableShiftRaw γ t (normCrossingCode L₁ x.1)) ∧
      IsRegCode γ (unstableShiftRaw γ t x.2) ∧
      unstableArcStep γ L₁ t x ∈ (⋃ n : ℕ, D.G n) ∧
      D.α (unstableArcStep γ L₁ t x) = D.α x :=
  D.unstable_arc_transported_atom_ae hγ (D.L_mat_eq6_ae hnorm)

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
