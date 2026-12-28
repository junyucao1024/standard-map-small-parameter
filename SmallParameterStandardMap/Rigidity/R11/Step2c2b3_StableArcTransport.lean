module

public import SmallParameterStandardMap.Rigidity.R11.Step2c2b2_StableShiftAlgebra

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c2b3): Transported-Atom Invariance Along Canonical Stable Arcs

Closes all of Stage 2c2:
1. `compCode_ac_σ_fin` and `ae_of_compCode_ae_of_compDateStep_inv`: absolute continuity of
   `F.μ.map (compCode γ L₁)` with respect to `C.σ_fin` and transfer of `compDateStep`-invariant
   measurable properties from `F.μ` to `C.σ_fin`.
2. `GraphDecomp.lintegral_F_restrict_G_F` and `GraphDecomp.α_F_stableShiftFund_ae`: simultaneous
   `S_t`-invariance of the conditional atom weight `D.α_F` on `F.μ` for Lebesgue-a.e. `t : ℝ`.
3. `GraphDecomp.stable_arc_transported_atom_ae`: for `C.σ_fin`-a.e. `x` and Lebesgue-a.e. `t : ℝ`,
   both canonical stable arcs through `(normCrossingCode L₁ x.1, x.2)` are regular at `t`, and
   `stableArcStep γ L₁ t x ∈ ⋃ n, D.G n` with the exact same conditional atom weight
   `D.α (stableArcStep γ L₁ t x) = D.α x`.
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

private lemma measurable_stableShiftRaw_comp {α : Type*} [MeasurableSpace α] (γ : ℝ)
    {f : α → ℝ} {g : α → CrossingCode} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => stableShiftRaw γ (f a) (g a)) := by
  change Measurable (Function.uncurry (stableShiftRaw γ) ∘ fun a => (f a, g a))
  exact (measurable_stableShiftRaw γ).comp (hf.prodMk hg)

private lemma measurable_stableShiftFund_comp {α : Type*} [MeasurableSpace α] (γ : ℝ)
    {f : α → ℝ} {g : α → CrossingCode} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => stableShiftFund γ (f a) (g a)) := by
  change Measurable (Function.uncurry (stableShiftFund γ) ∘ fun a => (f a, g a))
  exact (measurable_stableShiftFund γ).comp (hf.prodMk hg)

/-! ### 1. Absolute continuity of `compCode` and `dateLift` transfer to `C.σ_fin` -/

lemma σ_fin_inv_compDateStepZ {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
    (C : CompensatedMatchLaw γ L₁ L₂ F) (k : ℤ) :
    C.σ_fin.map (compDateStepZ γ L₁ k) = C.σ_fin := by
  cases k with
  | ofNat m =>
    induction m with
    | zero => exact Measure.map_id
    | succ m ih =>
      have heq : compDateStepZ γ L₁ (Int.ofNat (m + 1)) = compDateStep γ L₁ ∘ compDateStepZ γ L₁ (Int.ofNat m) :=
        funext fun x => Function.iterate_succ_apply' (compDateStep γ L₁) m x
      rw [heq, ← Measure.map_map (measurable_compDateStep γ L₁) (measurable_compDateStepZ γ L₁ (Int.ofNat m)),
        ih, C.σ_fin_inv]
  | negSucc m =>
    induction m with
    | zero => exact σ_fin_inv_compDateStepInv C
    | succ m ih =>
      have heq : compDateStepZ γ L₁ (Int.negSucc (m + 1)) = compDateStepInv γ L₁ ∘ compDateStepZ γ L₁ (Int.negSucc m) :=
        funext fun x => Function.iterate_succ_apply' (compDateStepInv γ L₁) (m + 1) x
      rw [heq, ← Measure.map_map (measurable_compDateStepInv γ L₁) (measurable_compDateStepZ γ L₁ (Int.negSucc m)),
        ih, σ_fin_inv_compDateStepInv C]

lemma compCode_ac_σ_fin {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
    (C : CompensatedMatchLaw γ L₁ L₂ F)
    {E : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)}
    (hE : MeasurableSet E) (h0 : C.σ_fin E = 0) :
    F.μ (compCode γ L₁ ⁻¹' E) = 0 := by
  have hσ0 : C.σ E = 0 := C.σ_ac_fin h0
  let ρ : Measure (CrossingCoord L₁.schedule × CrossingCode) :=
    F.μ.map (Prod.map (codeToCoord L₁) id)
  have hmap_m : Measurable (Prod.map (codeToCoord L₁) (id : CrossingCode → CrossingCode)) :=
    (measurable_codeToCoord L₁).prodMap measurable_id
  let perm : ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) →
      CrossingCoord L₁.schedule × CrossingCode := fun x => ((x.1.1, x.2), x.1.2)
  let perm_inv : CrossingCoord L₁.schedule × CrossingCode →
      ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) := fun y => ((y.1.1, y.2), y.1.2)
  have hperm_m : Measurable perm :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  have hpermi_m : Measurable perm_inv :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  let S : Set (CrossingCoord L₁.schedule × CrossingCode) := perm_inv ⁻¹' (E ×ˢ univ)
  have hS_m : MeasurableSet S := hpermi_m (hE.prod MeasurableSet.univ)
  have hprod := congrArg (fun m => m S) C.product_eq
  rw [Measure.map_apply (measurable_compMap γ L₁) hS_m, Measure.map_apply hperm_m hS_m] at hprod
  have hpre_perm : perm ⁻¹' S = E ×ˢ (univ : Set ℝ) := by ext y; rfl
  rw [hpre_perm, Measure.prod_prod, hσ0, zero_mul] at hprod
  rw [dateLift_apply L₁ ρ ((measurable_compMap γ L₁) hS_m)] at hprod
  have hterm0 : ρ (Prod.map (dateShiftCoord L₁.scale L₁.schedule 0) id ⁻¹' (compMap γ L₁ ⁻¹' S)) = 0 :=
    (ENNReal.tsum_eq_zero.mp hprod) 0
  have hpre0 : Prod.map (codeToCoord L₁) id ⁻¹' (Prod.map (dateShiftCoord L₁.scale L₁.schedule 0) id ⁻¹'
      (compMap γ L₁ ⁻¹' S)) = compCode γ L₁ ⁻¹' E := by
    ext p; simp [S, perm_inv, compCode, compMap, dateShiftCoord]
  rw [Measure.map_apply hmap_m (((measurable_dateShiftCoord L₁.scale L₁.schedule 0).prodMap measurable_id)
      ((measurable_compMap γ L₁) hS_m)), hpre0] at hterm0
  exact hterm0

lemma ae_of_compCode_ae_of_compDateStep_inv {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F)
    {P : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)}
    (hP_m : MeasurableSet P)
    (hP_F : ∀ᵐ p ∂F.μ, compCode γ L₁ p ∈ P)
    (hP_step : ∀ᵐ x ∂C.σ_fin, x ∈ P → compDateStep γ L₁ x ∈ P) :
    ∀ᵐ x ∂C.σ_fin, x ∈ P := by
  have : IsFiniteMeasure C.σ_fin := C.σ_fin_finite
  have hT_m := measurable_compDateStep γ L₁
  have hTi_m := measurable_compDateStepInv γ L₁
  have hP_iff : ∀ᵐ x ∂C.σ_fin, compDateStep γ L₁ x ∈ P ↔ x ∈ P := by
    have hdiff1 : C.σ_fin (P \ (compDateStep γ L₁ ⁻¹' P)) = 0 := by
      have hsub : P \ (compDateStep γ L₁ ⁻¹' P) ⊆ { x | ¬ (x ∈ P → compDateStep γ L₁ x ∈ P) } := by
        intro x hx h; exact hx.2 (h hx.1)
      exact measure_mono_null hsub (ae_iff.mp hP_step)
    have hmeas_eq : C.σ_fin (compDateStep γ L₁ ⁻¹' P) = C.σ_fin P := by
      rw [← Measure.map_apply hT_m hP_m, C.σ_fin_inv]
    have hsplit1 : C.σ_fin (P ∩ compDateStep γ L₁ ⁻¹' P) + C.σ_fin (P \ (compDateStep γ L₁ ⁻¹' P)) = C.σ_fin P :=
      measure_inter_add_sdiff P (hT_m hP_m)
    rw [hdiff1, add_zero] at hsplit1
    have hsplit2 : C.σ_fin (compDateStep γ L₁ ⁻¹' P ∩ P) + C.σ_fin ((compDateStep γ L₁ ⁻¹' P) \ P) =
        C.σ_fin (compDateStep γ L₁ ⁻¹' P) := measure_inter_add_sdiff (compDateStep γ L₁ ⁻¹' P) hP_m
    rw [inter_comm, hsplit1, hmeas_eq] at hsplit2
    have hdiff2 : C.σ_fin ((compDateStep γ L₁ ⁻¹' P) \ P) = 0 := by
      have hfin : C.σ_fin P ≠ ⊤ := measure_ne_top C.σ_fin P
      exact (ENNReal.add_right_inj hfin).mp (by simpa using hsplit2)
    have hsym : C.σ_fin ((P \ (compDateStep γ L₁ ⁻¹' P)) ∪ ((compDateStep γ L₁ ⁻¹' P) \ P)) = 0 :=
      le_antisymm ((measure_union_le _ _).trans (by rw [hdiff1, hdiff2, add_zero])) bot_le
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hsym
    by_cases h1 : x ∈ P
    · exact Or.inl ⟨h1, fun h2 => hx ⟨fun _ => h1, fun _ => h2⟩⟩
    · by_cases h2 : compDateStep γ L₁ x ∈ P
      · exact Or.inr ⟨h2, h1⟩
      · exact (hx ⟨fun h => (h2 h).elim, fun h => (h1 h).elim⟩).elim
  have hP_inv : ∀ᵐ x ∂C.σ_fin, compDateStepInv γ L₁ x ∈ P ↔ x ∈ P := by
    have h1 : ∀ᵐ y ∂C.σ_fin, compDateStep γ L₁ (compDateStepInv γ L₁ y) ∈ P ↔ compDateStepInv γ L₁ y ∈ P := by
      have h := hP_iff; rw [← σ_fin_inv_compDateStepInv C] at h
      exact ae_of_ae_map hTi_m.aemeasurable h
    filter_upwards [C.supp_ae, h1] with y hy heq
    rw [compDateStep_compDateStepInv L₁ L₂ hy.2.1 hy.2.2.1 hy.2.2.2] at heq
    exact heq.symm
  have hP_Z : ∀ k : ℤ, ∀ᵐ x ∂C.σ_fin, compDateStepZ γ L₁ k x ∈ P ↔ x ∈ P := fun k => by
    cases k with
    | ofNat m =>
      induction m with
      | zero => exact Eventually.of_forall fun _ => Iff.rfl
      | succ m ih =>
        have hstep : ∀ᵐ x ∂C.σ_fin, compDateStep γ L₁ (compDateStepZ γ L₁ (Int.ofNat m) x) ∈ P ↔
            compDateStepZ γ L₁ (Int.ofNat m) x ∈ P := by
          have h := hP_iff; rw [← σ_fin_inv_compDateStepZ C (Int.ofNat m)] at h
          exact ae_of_ae_map (measurable_compDateStepZ γ L₁ (Int.ofNat m)).aemeasurable h
        filter_upwards [ih, hstep] with x h1 h2
        rw [show compDateStepZ γ L₁ (Int.ofNat (m + 1)) x = compDateStep γ L₁ (compDateStepZ γ L₁ (Int.ofNat m) x) from
          Function.iterate_succ_apply' (compDateStep γ L₁) m x]
        exact h2.trans h1
    | negSucc m =>
      induction m with
      | zero => exact hP_inv
      | succ m ih =>
        have hstep : ∀ᵐ x ∂C.σ_fin, compDateStepInv γ L₁ (compDateStepZ γ L₁ (Int.negSucc m) x) ∈ P ↔
            compDateStepZ γ L₁ (Int.negSucc m) x ∈ P := by
          have h := hP_inv; rw [← σ_fin_inv_compDateStepZ C (Int.negSucc m)] at h
          exact ae_of_ae_map (measurable_compDateStepZ γ L₁ (Int.negSucc m)).aemeasurable h
        filter_upwards [ih, hstep] with x h1 h2
        rw [show compDateStepZ γ L₁ (Int.negSucc (m + 1)) x = compDateStepInv γ L₁ (compDateStepZ γ L₁ (Int.negSucc m) x) from
          Function.iterate_succ_apply' (compDateStepInv γ L₁) (m + 1) x]
        exact h2.trans h1
  let ρ : Measure (CrossingCoord L₁.schedule × CrossingCode) :=
    F.μ.map (Prod.map (codeToCoord L₁) id)
  have hmap_m : Measurable (Prod.map (codeToCoord L₁) (id : CrossingCode → CrossingCode)) :=
    (measurable_codeToCoord L₁).prodMap measurable_id
  let perm : ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) →
      CrossingCoord L₁.schedule × CrossingCode := fun x => ((x.1.1, x.2), x.1.2)
  let perm_inv : CrossingCoord L₁.schedule × CrossingCode →
      ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) := fun y => ((y.1.1, y.2), y.1.2)
  have hperm_m : Measurable perm :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  have hpermi_m : Measurable perm_inv :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  let S : Set (CrossingCoord L₁.schedule × CrossingCode) := perm_inv ⁻¹' (Pᶜ ×ˢ Icc (0 : ℝ) 1)
  let S_big : Set (CrossingCoord L₁.schedule × CrossingCode) := perm_inv ⁻¹' (Pᶜ ×ˢ univ)
  have hS_m : MeasurableSet S := hpermi_m (hP_m.compl.prod measurableSet_Icc)
  have hSb_m : MeasurableSet S_big := hpermi_m (hP_m.compl.prod MeasurableSet.univ)
  have hσ_null : C.σ Pᶜ = 0 := by
    have hprod := congrArg (fun m => m S) C.product_eq
    rw [Measure.map_apply (measurable_compMap γ L₁) hS_m, Measure.map_apply hperm_m hS_m] at hprod
    have hpre : perm ⁻¹' S = Pᶜ ×ˢ Icc (0 : ℝ) 1 := by ext y; rfl
    rw [hpre, Measure.prod_prod, show (volume : Measure ℝ) (Icc (0 : ℝ) 1) = 1 by simp [Real.volume_Icc], mul_one] at hprod
    rw [← hprod]
    have hS_sub : S ⊆ S_big := fun _ hy => ⟨hy.1, mem_univ _⟩
    refine le_antisymm ((measure_mono (preimage_mono hS_sub)).trans ?_) bot_le
    rw [dateLift_apply L₁ ρ ((measurable_compMap γ L₁) hSb_m)]
    refine (ENNReal.tsum_eq_zero.mpr fun k => ?_).le
    rw [Measure.map_apply hmap_m (((measurable_dateShiftCoord L₁.scale L₁.schedule k).prodMap measurable_id)
        ((measurable_compMap γ L₁) hSb_m))]
    have hF_k : ∀ᵐ p ∂F.μ, compDateStepZ γ L₁ k (compCode γ L₁ p) ∈ P := by
      let Bk := { x | ¬ (compDateStepZ γ L₁ k x ∈ P ↔ x ∈ P) }
      have hBk_m : MeasurableSet Bk := by
        have heq : Bk = (((compDateStepZ γ L₁ k ⁻¹' P) ∩ P) ∪ ((compDateStepZ γ L₁ k ⁻¹' Pᶜ) ∩ Pᶜ))ᶜ := by
          ext x; simp only [Bk, mem_compl_iff, mem_union, mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
        rw [heq]
        exact (((measurable_compDateStepZ γ L₁ k hP_m).inter hP_m).union
          ((measurable_compDateStepZ γ L₁ k hP_m.compl).inter hP_m.compl)).compl
      have hBk_F : F.μ (compCode γ L₁ ⁻¹' Bk) = 0 := compCode_ac_σ_fin C hBk_m (ae_iff.mp (hP_Z k))
      filter_upwards [hP_F, ae_iff.mpr hBk_F] with p hp hiff
      exact hiff.mpr hp
    refine measure_mono_null (fun p hp => ?_) (ae_iff.mp (hF_k.and (ae_iff.mpr F.supp)))
    rintro ⟨hPk, hsupp⟩
    obtain ⟨_, hp1_reg, hp1_enc, _, _⟩ := regular_of_isRegCode_label hsupp.1 hsupp.2.2.1
    have hcc : compCode γ L₁ (coordToCode L₁ (dateShiftCoord L₁.scale L₁.schedule k (codeToCoord L₁ p.1)), p.2) =
        compDateStepZ γ L₁ k (compCode γ L₁ p) := by
      rw [compCode_dateShiftCoord L₁ L₂ k hp1_reg hsupp.2.1 hsupp.2.2.2.1, hp1_enc]
    have hmem : compCode γ L₁ (coordToCode L₁ (dateShiftCoord L₁.scale L₁.schedule k (codeToCoord L₁ p.1)), p.2) ∈ Pᶜ := by
      have h1 : (compMap γ L₁ (dateShiftCoord L₁.scale L₁.schedule k (codeToCoord L₁ p.1), p.2)) ∈ S_big := hp
      simpa only [compCode, compMap, S_big, perm_inv, mem_preimage, mem_prod, mem_univ, and_true,
        codeToCoord_coordToCode L₁] using h1
    rw [hcc] at hmem
    exact hmem hPk
  exact ae_iff.mpr (C.σ_fin_ac hσ_null)

/-! ### 2. `S_t`-invariance of `D.α_F` on `F.μ` -/

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

/-- Pullback of disjoint graph `D.G n` to `CrossingCode × CrossingCode`. -/
def G_F (n : ℕ) : Set (CrossingCode × CrossingCode) :=
  compCode γ L₁ ⁻¹' D.G n

lemma measurableSet_G_F (n : ℕ) : MeasurableSet (D.G_F n) :=
  measurable_compCode γ L₁ (D.measurableSet_G n)

lemma G_F_pairwiseDisjoint : Pairwise (Disjoint on D.G_F) := fun _ _ hmn =>
  (D.G_pairwiseDisjoint hmn).preimage (compCode γ L₁)

lemma iUnion_G_F_compl_null : F.μ (⋃ n : ℕ, D.G_F n)ᶜ = 0 := by
  have heq : (⋃ n : ℕ, D.G_F n)ᶜ = compCode γ L₁ ⁻¹' (⋃ n : ℕ, D.G n)ᶜ := by
    ext p; simp [G_F]
  rw [heq]
  exact compCode_ac_σ_fin C (MeasurableSet.iUnion D.measurableSet_G).compl D.iUnion_G_compl_null

lemma lintegral_F_restrict_G_F (n : ℕ) {f : CrossingCode × CrossingCode → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in D.G_F n, f p ∂F.μ =
      ∫⁻ c₁, (if (codeToCoord L₁ c₁).1 ∈ D.S n then
        D.w n (codeToCoord L₁ c₁).1 * f (c₁, D.Θ_F n c₁) else 0) ∂F.μ.fst := by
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
  have hq_good : ∀ m : ℕ, ∀ᵐ q ∂C.σ_fin.fst, q ∈ D.S m → D.w m q ≠ 0 → D.Θ m q ∈ GoodSupp2 := fun m => by
    let Bad_m := D.S m ∩ (D.Θ m ⁻¹' GoodSupp2ᶜ)
    have hBm_m : MeasurableSet Bad_m := (D.measurableSet_S m).inter ((D.Θ_meas m) hGS2_m.compl)
    have h0 : ∫⁻ q in Bad_m, D.w m q ∂C.σ_fin.fst = 0 := by
      let indB : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ≥0∞ :=
        (Prod.fst ⁻¹' Bad_m).indicator (fun _ => (1 : ℝ≥0∞))
      have h1 := D.lintegral_restrict_G m (f := indB) (measurable_const.indicator (measurable_fst hBm_m))
      have hlhs : ∫⁻ x in D.G m, indB x ∂C.σ_fin = C.σ_fin (D.G m ∩ Prod.fst ⁻¹' Bad_m) := by
        change ∫⁻ x in D.G m, (Prod.fst ⁻¹' Bad_m).indicator 1 x ∂C.σ_fin = _
        rw [lintegral_indicator_one (measurable_fst hBm_m), Measure.restrict_apply (measurable_fst hBm_m), inter_comm]
      have hnull_G : C.σ_fin (D.G m ∩ Prod.fst ⁻¹' Bad_m) = 0 := by
        refine measure_mono_null (fun x hx => ?_) (ae_iff.mp C.supp_ae)
        intro hs; exact hx.2.2 (by rw [← hx.1.2]; exact hs.2)
      rw [hlhs, hnull_G] at h1
      have hrhs : ∫⁻ q, (if q ∈ D.S m then D.w m q * indB (q, D.Θ m q) else 0) ∂C.σ_fin.fst =
          ∫⁻ q in Bad_m, D.w m q ∂C.σ_fin.fst := by
        rw [← lintegral_indicator hBm_m]
        congr 1; funext q
        by_cases hq : q ∈ Bad_m
        · simp only [hq.1, ↓reduceIte, indB, indicator_of_mem hq,
            indicator_of_mem (show (q, D.Θ m q) ∈ Prod.fst ⁻¹' Bad_m from hq), mul_one]
        · simp only [indicator_of_notMem hq]
          by_cases hs : q ∈ D.S m
          · simp only [hs, ↓reduceIte, indB, indicator_of_notMem (show (q, D.Θ m q) ∉ Prod.fst ⁻¹' Bad_m from hq), mul_zero]
          · simp only [hs, ↓reduceIte]
      rw [← hrhs, ← h1]
    have hae_B : ∀ᵐ q ∂(C.σ_fin.fst.restrict Bad_m), D.w m q = 0 :=
      (lintegral_eq_zero_iff (D.measurable_w m)).mp h0
    rw [ae_restrict_iff' hBm_m] at hae_B
    filter_upwards [hae_B] with q hq hSm hw0
    by_contra hnot
    exact hw0 (hq ⟨hSm, hnot⟩)
  have hq_all : ∀ᵐ q ∂C.σ_fin.fst, ∀ m : ℕ, q ∈ D.S m → D.w m q ≠ 0 → D.Θ m q ∈ GoodSupp2 :=
    ae_all_iff.mpr hq_good
  have hc₁_good : ∀ᵐ c₁ ∂F.μ.fst, ∀ m : ℕ, (codeToCoord L₁ c₁).1 ∈ D.S m →
      D.w m (codeToCoord L₁ c₁).1 ≠ 0 → D.Θ m (codeToCoord L₁ c₁).1 ∈ GoodSupp2 := by
    obtain ⟨N, hN_sub, hN_m, hN_0⟩ := exists_measurable_superset_of_null (ae_iff.mp hq_all)
    have hE0 : C.σ_fin (Prod.fst ⁻¹' N) = 0 := by
      rw [← Measure.map_apply measurable_fst hN_m]; exact hN_0
    have hF0 : F.μ (compCode γ L₁ ⁻¹' (Prod.fst ⁻¹' N)) = 0 :=
      compCode_ac_σ_fin C (measurable_fst hN_m) hE0
    have hFfst0 : F.μ.fst ((fun c₁ => (codeToCoord L₁ c₁).1) ⁻¹' N) = 0 := by
      have hq_m : Measurable (fun c₁ => (codeToCoord L₁ c₁).1) := measurable_fst.comp (measurable_codeToCoord L₁)
      rw [Measure.fst_apply (hq_m hN_m)]
      exact hF0
    rw [ae_iff]
    exact measure_mono_null (fun c₁ hc₁ => hN_sub hc₁) hFfst0
  rw [← lintegral_indicator (D.measurableSet_G_F n),
    D.lintegral_F_eq_sum_graphs (hf.indicator (D.measurableSet_G_F n))]
  refine lintegral_congr_ae ?_
  filter_upwards [hc₁_good] with c₁ hc₁
  let q := (codeToCoord L₁ c₁).1
  let u := (codeToCoord L₁ c₁).2 - logNormStableVel L₁.scale L₁.schedule q
  have hterm : ∀ m : ℕ, (if q ∈ D.S m then D.w m q * (D.G_F n).indicator f (c₁, D.Θ_F m c₁) else 0) =
      if m = n then (if q ∈ D.S n then D.w n q * f (c₁, D.Θ_F n c₁) else 0) else 0 := fun m => by
    by_cases hSm : q ∈ D.S m
    · by_cases hw : D.w m q = 0
      · by_cases hmn : m = n
        · subst hmn; simp only [hSm, hw, ↓reduceIte, zero_mul]
        · simp only [hSm, hw, hmn, ↓reduceIte, zero_mul]
      · have hGS := hc₁ m hSm hw
        have hcc : compCode γ L₁ (c₁, D.Θ_F m c₁) = (q, D.Θ m q) := by
          unfold compCode compMap Θ_F; dsimp only
          refine Prod.ext rfl ?_
          rw [codeToFund_heightShift_comp_2b L₂ hGS.1 hGS.2.1 (-u) u, neg_add_cancel]
          have h0 : codeHeightShift 0 (D.Θ m q) = D.Θ m q := by
            rcases D.Θ m q with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
          rw [h0]; exact codeToFund_eq_self_of_fundDom L₂ hGS.1 hGS.2.1 hGS.2.2
        have hmem_m : (q, D.Θ m q) ∈ D.G m := ⟨hSm, rfl⟩
        by_cases hmn : m = n
        · subst hmn
          have hmem_GF : (c₁, D.Θ_F m c₁) ∈ D.G_F m := by
            change compCode γ L₁ (c₁, D.Θ_F m c₁) ∈ D.G m; rw [hcc]; exact hmem_m
          simp only [hSm, ↓reduceIte, indicator_of_mem hmem_GF]
        · have hnot_GF : (c₁, D.Θ_F m c₁) ∉ D.G_F n := by
            change compCode γ L₁ (c₁, D.Θ_F m c₁) ∉ D.G n; rw [hcc]
            exact Set.disjoint_left.mp (D.G_pairwiseDisjoint hmn) hmem_m
          simp only [hSm, hmn, ↓reduceIte, indicator_of_notMem hnot_GF, mul_zero]
    · by_cases hmn : m = n
      · subst hmn; simp only [hSm, ↓reduceIte]
      · simp only [hSm, hmn, ↓reduceIte]
  have hfun : (fun m : ℕ => if (codeToCoord L₁ c₁).1 ∈ D.S m then
        D.w m (codeToCoord L₁ c₁).1 * (D.G_F n).indicator f (c₁, D.Θ_F m c₁) else 0) =
      fun m : ℕ => if m = n then (if q ∈ D.S n then D.w n q * f (c₁, D.Θ_F n c₁) else 0) else 0 :=
    funext hterm
  rw [hfun, tsum_ite_eq]

/-- Simultaneous `S_t`-invariance of the conditional atom weight `D.α_F` on `F.μ` for a.e. `t : ℝ`. -/
lemma α_F_stableShiftFund_ae :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ p ∂F.μ,
      D.α_F (stableShiftFund γ t p.1, stableShiftFund γ t p.2) = D.α_F p := by
  have : IsProbabilityMeasure F.μ := F.isProb
  have : IsFiniteMeasure F.μ := inferInstance
  have : IsFiniteMeasure F.μ.fst := Measure.isFiniteMeasure_map F.μ Prod.fst
  have hreg_comm : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ p ∂F.μ,
      IsRegCode γ (stableShiftRaw γ t p.1) ∧ IsRegCode γ (stableShiftRaw γ t p.2) := by
    let BadReg : Set (ℝ × (CrossingCode × CrossingCode)) :=
      { tp | ¬ (IsRegCode γ (stableShiftRaw γ tp.1 tp.2.1) ∧ IsRegCode γ (stableShiftRaw γ tp.1 tp.2.2)) }
    have hBR_m : MeasurableSet BadReg :=
      ((measurable_stableShiftRaw_comp γ measurable_fst (measurable_fst.comp measurable_snd) (measurableSet_isRegCode γ)).inter
        (measurable_stableShiftRaw_comp γ measurable_fst (measurable_snd.comp measurable_snd) (measurableSet_isRegCode γ))).compl
    have hprod0 : ((volume : Measure ℝ).prod F.μ) BadReg = 0 := by
      rw [Measure.prod_apply_symm hBR_m]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hBR_m)).mpr ?_
      filter_upwards [F.curve_reg] with p hp
      exact ae_iff.mp hp
    rw [Measure.prod_apply hBR_m] at hprod0
    have hae0 := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hBR_m)).mp hprod0
    filter_upwards [hae0] with t ht
    exact ae_iff.mpr ht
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
  filter_upwards [F.stable_inv, hreg_comm] with t hinv_t hreg_t
  let T := stableShiftFund γ t
  let T_inv := stableShiftFund γ (-t)
  let S_pair : CrossingCode × CrossingCode → CrossingCode × CrossingCode := fun p => (T p.1, T p.2)
  have hT_m : Measurable T := measurable_stableShiftFund_comp γ measurable_const measurable_id
  have hTi_m : Measurable T_inv := measurable_stableShiftFund_comp γ measurable_const measurable_id
  have hSp_m : Measurable S_pair := (hT_m.comp measurable_fst).prodMk (hT_m.comp measurable_snd)
  have hfst_inv : F.μ.fst.map T = F.μ.fst := by
    change (F.μ.map Prod.fst).map T = F.μ.map Prod.fst
    rw [Measure.map_map hT_m measurable_fst]
    have hcomm : T ∘ Prod.fst = Prod.fst ∘ S_pair := rfl
    rw [hcomm, ← Measure.map_map measurable_fst hSp_m, hinv_t]
  let Good_t : Set (CrossingCode × CrossingCode) :=
    SuppF ∩ { p | IsRegCode γ (stableShiftRaw γ t p.1) } ∩ { p | IsRegCode γ (stableShiftRaw γ t p.2) }
  have hGt_m : MeasurableSet Good_t :=
    (hSuppF_m.inter (measurable_stableShiftRaw_comp γ measurable_const measurable_fst (measurableSet_isRegCode γ))).inter
      (measurable_stableShiftRaw_comp γ measurable_const measurable_snd (measurableSet_isRegCode γ))
  have hGt_ae : ∀ᵐ p ∂F.μ, p ∈ Good_t := by
    filter_upwards [hSuppF_ae, hreg_t] with p hp hr; exact ⟨⟨hp, hr.1⟩, hr.2⟩
  have hS_cancel : ∀ p ∈ Good_t, (T_inv (T p.1), T_inv (T p.2)) = p := fun p hp =>
    Prod.ext (stableShiftFund_neg_cancel L₁ hp.1.1.1 hp.1.1.2.2.1 hp.1.1.2.2.2.2.1 hp.1.2).2.2.2
      (stableShiftFund_neg_cancel L₂ hp.1.1.2.1 hp.1.1.2.2.2.1 hp.1.1.2.2.2.2.2 hp.2).2.2.2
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
    have hAU_m : MeasurableSet A_U := (D.measurableSet_G_F m).inter (measurable_fst hU)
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
    have hpre_eq : ∀ p ∈ Good_t, (S_pair p ∈ A'_U ↔ p ∈ A_U) := fun p hpG => by
      have hpS_supp : S_pair p ∈ SuppF := by
        have h1 := stableShiftFund_neg_cancel L₁ hpG.1.1.1 hpG.1.1.2.2.1 hpG.1.1.2.2.2.2.1 hpG.1.2
        have h2 := stableShiftFund_neg_cancel L₂ hpG.1.1.2.1 hpG.1.1.2.2.2.1 hpG.1.1.2.2.2.2.2 hpG.2
        exact ⟨h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1⟩
      constructor
      · rintro ⟨hp'G, hp'U⟩
        have hcU : p.1 ∈ U := by
          have h1 : T_inv (T p.1) ∈ U := hp'U
          have hS1 : T_inv (T p.1) = p.1 := congrArg Prod.fst (hS_cancel p hpG)
          rwa [hS1] at h1
        have hcB := hUB hcU
        have hp'2 : T p.2 = D.Θ_F n (T p.1) := ((hGF_iff n (S_pair p) hpS_supp hcB.2).mp hp'G).2
        have hSp_eq : S_pair p = S_pair (p.1, D.Θ_F m p.1) :=
          Prod.ext rfl (hp'2.trans hcB.1.1.1.2.symm)
        have hp_eq : p = (p.1, D.Θ_F m p.1) := by
          have h1 := hS_cancel p hpG
          have h2 := hS_cancel (p.1, D.Θ_F m p.1) hcB.1.1.2
          calc p = (T_inv (S_pair p).1, T_inv (S_pair p).2) := h1.symm
            _ = (T_inv (S_pair (p.1, D.Θ_F m p.1)).1, T_inv (S_pair (p.1, D.Θ_F m p.1)).2) := by rw [hSp_eq]
            _ = (p.1, D.Θ_F m p.1) := h2
        refine ⟨(hGF_iff m p hpG.1.1 hcB.1.2).mpr ⟨hcB.1.1.1.1.1, congrArg Prod.snd hp_eq⟩, hcU⟩
      · rintro ⟨hpG_m, hcU⟩
        have hcB := hUB hcU
        have hp2 : p.2 = D.Θ_F m p.1 := ((hGF_iff m p hpG.1.1 hcB.1.2).mp hpG_m).2
        refine ⟨(hGF_iff n (S_pair p) hpS_supp hcB.2).mpr ⟨hcB.1.1.1.1.2, ?_⟩, ?_⟩
        · change T p.2 = D.Θ_F n (T p.1); rw [hp2]; exact hcB.1.1.1.2
        · change T_inv (T p.1) ∈ U
          have hS1 : T_inv (T p.1) = p.1 := congrArg Prod.fst (hS_cancel p hpG)
          rwa [hS1]
    have hmeas_eq : F.μ A_U = F.μ A'_U := by
      have h1 : F.μ A'_U = F.μ (S_pair ⁻¹' A'_U) := by rw [← Measure.map_apply hSp_m hA'U_m, hinv_t]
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
          IsRegCode γ c₁ ∧ c₁ ∈ fundDomCode γ ∧ IsRegCode γ (stableShiftRaw γ t c₁) := by
        let G1 : Set CrossingCode :=
          (labelCodeOf ⁻¹' {(L₁.schedule.isAlternating, L₁.scale, L₁.multiplier)}) ∩
          { c₁ | IsRegCode γ c₁ } ∩ fundDomCode γ ∩ { c₁ | IsRegCode γ (stableShiftRaw γ t c₁) }
        have hG1_m : MeasurableSet G1 :=
          (((measurable_labelCodeOf (measurableSet_singleton _)).inter (measurableSet_isRegCode γ)).inter
            (measurableSet_fundDomCode γ)).inter
            (measurable_stableShiftRaw_comp γ measurable_const measurable_id (measurableSet_isRegCode γ))
        have hnull : F.μ (Prod.fst ⁻¹' G1ᶜ) = 0 := by
          refine measure_mono_null (fun p hp => ?_) (ae_iff.mp hGt_ae)
          intro hG
          exact hp ⟨⟨⟨hG.1.1.1, hG.1.1.2.2.1⟩, hG.1.1.2.2.2.2.1⟩, hG.1.2⟩
        have h1' : F.μ.fst G1ᶜ = 0 := by rw [Measure.fst_apply hG1_m.compl]; exact hnull
        filter_upwards [ae_iff.mpr h1'] with c₁ hc₁
        exact ⟨hc₁.1.1.1, hc₁.1.1.2, hc₁.1.2, hc₁.2⟩
      filter_upwards [hGt_fst] with c₁ hc₁
      have hback : T_inv (T c₁) = c₁ := (stableShiftFund_neg_cancel L₁ hc₁.1 hc₁.2.1 hc₁.2.2.1 hc₁.2.2.2).2.2.2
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
  have hmem_G' : ∀ᵐ p ∂F.μ, S_pair p ∈ ⋃ n : ℕ, D.G_F n := by
    have hUm := MeasurableSet.iUnion D.measurableSet_G_F
    rw [ae_iff]; change F.μ (S_pair ⁻¹' (⋃ n : ℕ, D.G_F n)ᶜ) = 0
    rw [← Measure.map_apply hSp_m hUm.compl, hinv_t]; exact D.iUnion_G_F_compl_null
  have hcomp_supp : ∀ᵐ p ∂F.μ, (compCode γ L₁ p).2 ∈ GoodSupp2 := by
    have h0 : C.σ_fin (Prod.snd ⁻¹' GoodSupp2ᶜ) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.mp C.supp_ae)
      intro hs; exact hx hs.2
    exact ae_iff.mpr (compCode_ac_σ_fin C (measurable_snd hGS2_m.compl) h0)
  have hcomp_supp' : ∀ᵐ p ∂F.μ, (compCode γ L₁ (S_pair p)).2 ∈ GoodSupp2 := by
    have h := hcomp_supp; rw [← hinv_t] at h
    exact ae_of_ae_map hSp_m.aemeasurable h
  filter_upwards [hGt_ae, hmem_G, hmem_G', hall_p, hcomp_supp, hcomp_supp'] with p hpG hpGF hp'GF heq hs1 hs2
  obtain ⟨m, hm⟩ := mem_iUnion.mp hpGF
  obtain ⟨n, hn⟩ := mem_iUnion.mp hp'GF
  change D.α (compCode γ L₁ (S_pair p)) = D.α (compCode γ L₁ p)
  rw [D.α_eq_w_on_G hm, D.α_eq_w_on_G hn]
  have hΘm : D.Θ m (codeToCoord L₁ p.1).1 ∈ GoodSupp2 := by
    change D.Θ m (compCode γ L₁ p).1 ∈ GoodSupp2; rw [← hm.2]; exact hs1
  have hΘn : D.Θ n (codeToCoord L₁ (T p.1)).1 ∈ GoodSupp2 := by
    change D.Θ n (compCode γ L₁ (S_pair p)).1 ∈ GoodSupp2; rw [← hn.2]; exact hs2
  have hp2_eq : p.2 = D.Θ_F m p.1 := by
    let u₁ := (codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1
    have h2 : codeToFund γ (codeHeightShift (-u₁) p.2) = D.Θ m (codeToCoord L₁ p.1).1 := hm.2
    unfold Θ_F; change p.2 = codeToFund γ (codeHeightShift u₁ (D.Θ m (codeToCoord L₁ p.1).1))
    rw [← h2, codeToFund_heightShift_comp_2b L₂ hpG.1.1.2.1 hpG.1.1.2.2.2.1 u₁ (-u₁), add_neg_cancel]
    have h0 : codeHeightShift 0 p.2 = p.2 := by rcases p.2 with ⟨b, A, a, k', z, E, Y⟩; simp [codeHeightShift]
    rw [h0]; exact (codeToFund_eq_self_of_fundDom L₂ hpG.1.1.2.1 hpG.1.1.2.2.2.1 hpG.1.1.2.2.2.2.2).symm
  have hp'2_eq : T p.2 = D.Θ_F n (T p.1) := by
    have h2s := stableShiftFund_neg_cancel L₂ hpG.1.1.2.1 hpG.1.1.2.2.2.1 hpG.1.1.2.2.2.2.2 hpG.2
    let u₂ := (codeToCoord L₁ (T p.1)).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ (T p.1)).1
    have h2 : codeToFund γ (codeHeightShift (-u₂) (T p.2)) = D.Θ n (codeToCoord L₁ (T p.1)).1 := hn.2
    unfold Θ_F; change T p.2 = codeToFund γ (codeHeightShift u₂ (D.Θ n (codeToCoord L₁ (T p.1)).1))
    rw [← h2, codeToFund_heightShift_comp_2b L₂ h2s.1 h2s.2.1 u₂ (-u₂), add_neg_cancel]
    have h0 : codeHeightShift 0 (T p.2) = T p.2 := by rcases T p.2 with ⟨b, A, a, k', z, E, Y⟩; simp [codeHeightShift]
    rw [h0]; exact (codeToFund_eq_self_of_fundDom L₂ h2s.1 h2s.2.1 h2s.2.2.1).symm
  symm
  exact heq m n ⟨hm.1, hn.1, by rw [← hp2_eq]; exact hp'2_eq, by rw [← hp2_eq]; exact hpG, hΘm, hΘn⟩

/-! ### 3. Main Stage 2c2 theorem: transported-atom invariance along canonical stable arcs -/

/-- For `C.σ_fin`-a.e. `x` and Lebesgue-a.e. `t : ℝ`, both canonical stable arcs through
`(normCrossingCode L₁ x.1, x.2)` are regular at `t`, and `stableArcStep γ L₁ t x` lies in
`⋃ n, D.G n` with the exact same conditional atom weight `D.α` as `x`. -/
theorem stable_arc_transported_atom_ae :
    ∀ᵐ x ∂C.σ_fin, ∀ᵐ t ∂(volume : Measure ℝ),
      IsRegCode γ (stableShiftRaw γ t (normCrossingCode L₁ x.1)) ∧
      IsRegCode γ (stableShiftRaw γ t x.2) ∧
      stableArcStep γ L₁ t x ∈ (⋃ n : ℕ, D.G n) ∧
      D.α (stableArcStep γ L₁ t x) = D.α x := by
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
    { tx | IsRegCode γ (stableShiftRaw γ tx.1 (normCrossingCode L₁ tx.2.1)) ∧
      IsRegCode γ (stableShiftRaw γ tx.1 tx.2.2) ∧
      stableArcStep γ L₁ tx.1 tx.2 ∈ GoodComp ∧
      D.α (stableArcStep γ L₁ tx.1 tx.2) = D.α tx.2 }
  have hGTX_m : MeasurableSet GoodTX := by
    have h1 : MeasurableSet { tx : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) |
        IsRegCode γ (stableShiftRaw γ tx.1 (normCrossingCode L₁ tx.2.1)) } :=
      measurable_stableShiftRaw_comp γ measurable_fst (hnorm_m.comp (measurable_fst.comp measurable_snd))
        (measurableSet_isRegCode γ)
    have h2 : MeasurableSet { tx : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) |
        IsRegCode γ (stableShiftRaw γ tx.1 tx.2.2) } :=
      measurable_stableShiftRaw_comp γ measurable_fst (measurable_snd.comp measurable_snd)
        (measurableSet_isRegCode γ)
    have h3 : MeasurableSet { tx : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) |
        stableArcStep γ L₁ tx.1 tx.2 ∈ GoodComp } := (measurable_stableArcStep γ L₁) hGC_m
    have h4 : MeasurableSet { tx : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) |
        D.α (stableArcStep γ L₁ tx.1 tx.2) = D.α tx.2 } :=
      measurableSet_eq_fun (D.measurable_α.comp (measurable_stableArcStep γ L₁)) (D.measurable_α.comp measurable_snd)
    have heq : GoodTX =
        { tx | IsRegCode γ (stableShiftRaw γ tx.1 (normCrossingCode L₁ tx.2.1)) } ∩
        { tx | IsRegCode γ (stableShiftRaw γ tx.1 tx.2.2) } ∩
        { tx | stableArcStep γ L₁ tx.1 tx.2 ∈ GoodComp } ∩
        { tx | D.α (stableArcStep γ L₁ tx.1 tx.2) = D.α tx.2 } := by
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
      { sp | compCode γ L₁ (stableShiftFund γ sp.1 sp.2.1, stableShiftFund γ sp.1 sp.2.2) ∈ GoodComp ∧
        D.α_F (stableShiftFund γ sp.1 sp.2.1, stableShiftFund γ sp.1 sp.2.2) = D.α_F sp.2 }
    have hS_joint : Measurable (fun sp : ℝ × (CrossingCode × CrossingCode) =>
        (stableShiftFund γ sp.1 sp.2.1, stableShiftFund γ sp.1 sp.2.2)) :=
      (measurable_stableShiftFund_comp γ measurable_fst (measurable_fst.comp measurable_snd)).prodMk
        (measurable_stableShiftFund_comp γ measurable_fst (measurable_snd.comp measurable_snd))
    have hGSP_m : MeasurableSet GoodSP :=
      (((measurable_compCode γ L₁).comp hS_joint) hGC_m).inter
        (measurableSet_eq_fun (D.measurable_α_F.comp hS_joint) (D.measurable_α_F.comp measurable_snd))
    have hprod0 : ((volume : Measure ℝ).prod F.μ) GoodSPᶜ = 0 := by
      rw [Measure.prod_apply hGSP_m.compl]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hGSP_m.compl)).mpr ?_
      filter_upwards [F.stable_inv, D.α_F_stableShiftFund_ae] with s hinv_s hα_s
      have hGC_F : ∀ᵐ p ∂F.μ, compCode γ L₁ p ∈ GoodComp :=
        ae_iff.mpr (compCode_ac_σ_fin C hGC_m.compl (ae_iff.mp hGC_ae))
      have hGC_s : ∀ᵐ p ∂F.μ, compCode γ L₁ (stableShiftFund γ s p.1, stableShiftFund γ s p.2) ∈ GoodComp := by
        have h := hGC_F; rw [← hinv_s] at h
        exact ae_of_ae_map ((measurable_stableShiftFund_comp γ measurable_const measurable_fst).prodMk
          (measurable_stableShiftFund_comp γ measurable_const measurable_snd)).aemeasurable h
      change F.μ (Prod.mk s ⁻¹' GoodSPᶜ) = 0
      exact ae_iff.mp (by filter_upwards [hGC_s, hα_s] with p hp1 hp2; exact ⟨hp1, hp2⟩)
    rw [Measure.prod_apply_symm hGSP_m.compl] at hprod0
    have hF_ae_s : ∀ᵐ p ∂F.μ, ∀ᵐ s ∂(volume : Measure ℝ), (s, p) ∈ GoodSP := by
      filter_upwards [(lintegral_eq_zero_iff (measurable_measure_prodMk_right hGSP_m.compl)).mp hprod0] with p hp
      exact ae_iff.mpr hp
    filter_upwards [ae_iff.mpr F.supp, F.curve_reg, hF_ae_s] with p hp hcreg hsp
    let u := (codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1
    let Q_p : Set ℝ :=
      { s | IsRegCode γ (stableShiftRaw γ s p.1) } ∩
      { s | IsRegCode γ (stableShiftRaw γ s p.2) } ∩
      ((fun s => (s, p)) ⁻¹' GoodSP)
    have hQp_m : MeasurableSet Q_p :=
      ((measurable_stableShiftRaw_comp γ measurable_id measurable_const (measurableSet_isRegCode γ)).inter
        (measurable_stableShiftRaw_comp γ measurable_id measurable_const (measurableSet_isRegCode γ))).inter
        ((measurable_id.prodMk measurable_const) hGSP_m)
    have hQp_ae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Q_p := by
      filter_upwards [hcreg, hsp] with s hs1 hs2; exact ⟨⟨hs1.1, hs1.2⟩, hs2⟩
    have hsc := hae_scale (Real.exp_ne_zero (-u)) hQp_m hQp_ae
    filter_upwards [hsc] with t ht
    obtain ⟨ht1_norm, ht2_x, hlbl_arc, hreg_arc, hfd_arc, ⟨k, hk⟩⟩ :=
      compCode_stableShiftFund_eq_compDateStepZ_stableArcStep L₁ L₂ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2
        ht.1.1 ht.1.2
    have hinv_k : stableArcStep γ L₁ t (compCode γ L₁ p) =
        compDateStepZ γ L₁ (-k) (compCode γ L₁ (stableShiftFund γ (Real.exp (-u) * t) p.1,
          stableShiftFund γ (Real.exp (-u) * t) p.2)) := by
      rw [hk, compDateStepZ_neg_cancel L₁ L₂ k hlbl_arc hreg_arc hfd_arc]
    have hGC_arc := hGC_Z ht.2.1 (-k)
    rw [← hinv_k] at hGC_arc
    exact ⟨ht1_norm, ht2_x, hGC_arc.1, hGC_arc.2.trans ht.2.2⟩
  -- Step 2: `∀ᵐ x ∂C.σ_fin, x ∈ P → compDateStep γ L₁ x ∈ P`
  have hP_step : ∀ᵐ x ∂C.σ_fin, x ∈ P → compDateStep γ L₁ x ∈ P := by
    filter_upwards [C.supp_ae, D.α_compDateStep_ae] with x hxs hαx hxP
    let r := logC1 L₁.scale L₁.schedule x.1
    have hQx_m : MeasurableSet { t : ℝ | (t, x) ∈ GoodTX } := (measurable_id.prodMk measurable_const) hGTX_m
    have hsc := hae_scale (Real.exp_ne_zero r) hQx_m hxP
    filter_upwards [hsc] with s hs
    have ht_eq : Real.exp (-r) * (Real.exp r * s) = s := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hcomm := stableArcStep_compDateStep L₁ L₂ hxs.1 hxs.2.1 hxs.2.2.1 hs.1 hs.2.1
    dsimp only at hcomm
    rw [show logC1 L₁.scale L₁.schedule x.1 = r from rfl, ht_eq] at hcomm
    have hGC_1 := hGC_Z hs.2.2.1 (Int.ofNat 1)
    change compDateStep γ L₁ (stableArcStep γ L₁ (Real.exp r * s) x) ∈ GoodComp ∧
      D.α (compDateStep γ L₁ (stableArcStep γ L₁ (Real.exp r * s) x)) =
        D.α (stableArcStep γ L₁ (Real.exp r * s) x) at hGC_1
    refine ⟨hcomm.1, hcomm.2.1, ?_, ?_⟩
    · rw [hcomm.2.2]; exact hGC_1.1
    · rw [hcomm.2.2, hGC_1.2, hs.2.2.2, hαx]
  -- Step 3: Conclude by `ae_of_compCode_ae_of_compDateStep_inv`!
  filter_upwards [ae_of_compCode_ae_of_compDateStep_inv C hP_m hP_F hP_step] with x hx
  filter_upwards [hx] with t ht
  exact ⟨ht.1, ht.2.1, (ht.2.2.1.2.2.2.2 0).1, ht.2.2.2⟩

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
