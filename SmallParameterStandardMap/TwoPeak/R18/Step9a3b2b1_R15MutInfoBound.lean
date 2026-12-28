module

public import SmallParameterStandardMap.TwoPeak.R18.Step9a3b2a_TileEntropyBudget

@[expose] public section

/-!
# `R18` Step 9a3b2b1: `R15` Conditional Entropy Lower Bound & Weighted `I(R; C' | T)` Sum (`R15` L182–193)

1. `mutInfo_map_inj_ae` and `condFinEnt_map_fst_inj_ae`: invariance of `mutInfo` and `condFinEnt`
   under measurable product maps with measurable a.e. left inverses (two-sided `klDiv_map_le`).
2. `standardBorelSpace_liftStateTorus` and `r15Tag_nP1_sub_nP0_ge`.
3. `r15_tag_j_col_condEnt_ge`: chains `condFinEnt_pair_eq_add`, `condFinEnt_snd_le_pair`, and
   `condFinEnt_le_log_card_of_fiber` with `r15RowTileCover` (`≤ 165`) and `r15FinePCellCover` (`≤ 43`)
   to obtain `H_{μ_{θ,j}}(C' | (R_0, T)) ≥ condFinEnt (axisSubLaw ... S_{D,j,θ}) - log 165 - log 43`.
4. `r15_weighted_mutInfo_sum_le`: combines `sum_condAtom_mutInfo_eq_condFinEnt_sub`,
   `r15ColTileCover_card_le`, `condFinEnt_prod_fin_fst_eq_sum`, `r15_tag_j_col_condEnt_ge`, and
   `r14_higherPeak_entropy_bound` (`Step8c3b1b_FineAxisEntropy`) to bound
   `∑_{θ, T} m_{θ,T} I_{μ_{θ,T}}(R; C')`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Invariance of `mutInfo` & `condFinEnt` under A.E. Left-Invertible Product Maps -/

/-- Data-processing inequality for `mutInfo` under any measurable product map `Prod.map p q`. -/
lemma mutInfo_map_le {Ω γ₁ γ₂ δ₁ δ₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    [MeasurableSpace δ₁] [MeasurableSpace δ₂]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → γ₁} {Y : Ω → δ₁} (hX : Measurable X) (hY : Measurable Y)
    {p : γ₁ → γ₂} {q : δ₁ → δ₂} (hp : Measurable p) (hq : Measurable q) :
    mutInfo (μ.map (fun ω => (p (X ω), q (Y ω)))) ≤ mutInfo (μ.map (fun ω => (X ω, Y ω))) := by
  let ρ := μ.map (fun ω => (X ω, Y ω))
  let ρ' := μ.map (fun ω => (p (X ω), q (Y ω)))
  have hXY : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  have hpqXY : Measurable fun ω => (p (X ω), q (Y ω)) := (hp.comp hX).prodMk (hq.comp hY)
  have : IsProbabilityMeasure ρ := ⟨by rw [Measure.map_apply hXY MeasurableSet.univ]; exact measure_univ⟩
  have hmap1 : ρ.map (Prod.map p q) = ρ' := by rw [Measure.map_map (hp.prodMap hq) hXY]; rfl
  have hmap2 : (ρ.fst.prod ρ.snd).map (Prod.map p q) = ρ'.fst.prod ρ'.snd := by
    rw [(Measure.map_prod_map ρ.fst ρ.snd hp hq).symm]
    have hf : ρ.fst.map p = ρ'.fst := by
      dsimp only [ρ, ρ']; rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst hXY, Measure.map_map measurable_fst hpqXY]
      exact Measure.map_map hp hX
    have hs : ρ.snd.map q = ρ'.snd := by
      dsimp only [ρ, ρ']; rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd hXY, Measure.map_map measurable_snd hpqXY]
      exact Measure.map_map hq hY
    rw [hf, hs]
  change InformationTheory.klDiv ρ' (ρ'.fst.prod ρ'.snd) ≤ InformationTheory.klDiv ρ (ρ.fst.prod ρ.snd)
  exact (congrArg₂ InformationTheory.klDiv hmap1.symm hmap2.symm).trans_le
    (klDiv_map_le ρ (ρ.fst.prod ρ.snd) (hp.prodMap hq))

/-- Mutual information is invariant under any measurable product map `Prod.map f₁ f₂` admitting
a measurable a.e. left inverse `Prod.map g₁ g₂`. -/
lemma mutInfo_map_inj_ae {Ω α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α₁} {Y : Ω → β₁} (hX : Measurable X) (hY : Measurable Y)
    {f₁ : α₁ → α₂} {f₂ : β₁ → β₂} {g₁ : α₂ → α₁} {g₂ : β₂ → β₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hinv₁ : ∀ᵐ ω ∂μ, g₁ (f₁ (X ω)) = X ω) (hinv₂ : ∀ᵐ ω ∂μ, g₂ (f₂ (Y ω)) = Y ω) :
    mutInfo (μ.map (fun ω => (f₁ (X ω), f₂ (Y ω)))) = mutInfo (μ.map (fun ω => (X ω, Y ω))) := by
  refine le_antisymm (mutInfo_map_le μ hX hY hf₁ hf₂) ?_
  have hcongr : μ.map (fun ω => (X ω, Y ω)) = μ.map (fun ω => (g₁ (f₁ (X ω)), g₂ (f₂ (Y ω)))) :=
    Measure.map_congr ((hinv₁.and hinv₂).mono fun ω ⟨h1, h2⟩ => Prod.ext h1.symm h2.symm)
  rw [hcongr]
  exact mutInfo_map_le μ (hf₁.comp hX) (hf₂.comp hY) hg₁ hg₂

/-- Invariance of `condFinEnt` under a.e. left-invertible re-encoding of the conditioning variable `X`. -/
lemma condFinEnt_map_fst_inj_ae {Ω α₁ α₂ γ : Type*} [Fintype γ]
    [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace γ]
    [MeasurableSingletonClass γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α₁} {A : Ω → γ} (hX : Measurable X) (hA : Measurable A)
    {f : α₁ → α₂} {g : α₂ → α₁} (hf : Measurable f) (hg : Measurable g)
    (hinv : ∀ᵐ ω ∂μ, g (f (X ω)) = X ω) :
    condFinEnt (μ.map (fun ω => (f (X ω), A ω))) = condFinEnt (μ.map (fun ω => (X ω, A ω))) := by
  have hmut : mutInfo (μ.map (fun ω => (f (X ω), A ω))) = mutInfo (μ.map (fun ω => (X ω, A ω))) :=
    mutInfo_map_inj_ae μ hX hA hf measurable_id hg measurable_id hinv (ae_of_all _ fun _ => rfl)
  have hsnd : (μ.map (fun ω => (f (X ω), A ω))).snd = (μ.map (fun ω => (X ω, A ω))).snd := by
    have hm1 : Measurable fun ω => (f (X ω), A ω) := (hf.comp hX).prodMk hA
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd hm1,
      Measure.map_map measurable_snd (hX.prodMk hA)]; rfl
  unfold condFinEnt; rw [hsnd, hmut]

lemma standardBorelSpace_liftStateTorus : StandardBorelSpace (LiftState Torus) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have : BorelSpace (ℤ → Torus) := Pi.borelSpace
  have : BorelSpace (ℤ → ℝ × ℝ) := Pi.borelSpace
  have : BorelSpace (ℤ → ℝ) := Pi.borelSpace
  have : StandardBorelSpace Torus := inferInstance
  infer_instance

lemma measurableSet_diagonal_countable {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSet (Set.diagonal α) := by
  have heq : Set.diagonal α = ⋃ a : α, ({a} : Set α) ×ˢ {a} := by
    ext ⟨x, y⟩; simp [eq_comm]
  rw [heq]; exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod (measurableSet_singleton a)

private lemma condFinEnt_swap_fst {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Fintype γ] [MeasurableSingletonClass γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
    condFinEnt (μ.map (fun x => ((B x, A x), C x))) = condFinEnt (μ.map (fun x => ((A x, B x), C x))) := by
  have hf : (fun x => ((B x, A x), C x)) = (fun x => (Prod.swap (A x, B x), C x)) := funext fun _ => rfl
  rw [hf]
  exact condFinEnt_map_fst_inj_ae μ (hA.prodMk hB) hC measurable_swap measurable_swap (ae_of_all _ fun _ => rfl)

private lemma condFinEnt_chain_four {Ω α β γ δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [Fintype β] [MeasurableSingletonClass β] [Fintype γ] [MeasurableSingletonClass γ]
    [Fintype δ] [MeasurableSingletonClass δ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R0 : Ω → α} {T : Ω → β} {C : Ω → γ} {F : Ω → δ}
    (hR0 : Measurable R0) (hT : Measurable T) (hC : Measurable C) (hF : Measurable F) :
    condFinEnt (μ.map (fun x => (R0 x, F x))) ≤
      condFinEnt (μ.map (fun x => (R0 x, T x))) +
      condFinEnt (μ.map (fun x => ((R0 x, T x), C x))) +
      condFinEnt (μ.map (fun x => ((C x, (T x, R0 x)), F x))) := by
  have h1 := (condFinEnt_snd_le_pair μ hR0 hT hF).trans_eq (condFinEnt_pair_eq_add μ hR0 hT hF)
  have h2 := (condFinEnt_snd_le_pair μ (hT.prodMk hR0) hC hF).trans_eq (condFinEnt_pair_eq_add μ (hT.prodMk hR0) hC hF)
  have hsw := condFinEnt_swap_fst μ hR0 hT hC
  linarith only [h1, h2, hsw]

private lemma sum_slice_mutInfo_eq_condFinEnt_sub {Ω α β γ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace α]
    [Countable β] [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Countable γ] [DecidableEq γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (ν : Measure Ω) [IsFiniteMeasure ν] {S : Set Ω} (hS_m : MeasurableSet S) (hS_pos : 0 < ν S)
    {T_raw : Ω → β} {R_map : Ω → α} {C_raw : Ω → γ}
    (hT_raw : Measurable T_raw) (hR_meas : Measurable R_map) (hC_raw : Measurable C_raw)
    (𝒯' : Finset β) (𝒞' : Finset γ)
    (hT_in : ∀ x ∈ S, T_raw x ∈ 𝒯') (hC_in : ∀ x ∈ S, C_raw x ∈ 𝒞')
    (t₀ : { t : β // t ∈ 𝒯' }) (c₀ : { c : γ // c ∈ 𝒞' }) :
    let μ_S := (ν S)⁻¹ • ν.restrict S
    let T_map : Ω → { t : β // t ∈ 𝒯' } := fun x => if h : T_raw x ∈ 𝒯' then ⟨T_raw x, h⟩ else t₀
    let C_map : Ω → { c : γ // c ∈ 𝒞' } := fun x => if h : C_raw x ∈ 𝒞' then ⟨C_raw x, h⟩ else c₀
    ∑ T ∈ 𝒯',
      (let S_T := S ∩ T_raw ⁻¹' {T}
       if 0 < ν S_T then
         (ν S_T).toReal * (mutInfo (((ν S_T)⁻¹ • ν.restrict S_T).map (fun x => (R_map x, C_raw x)))).toReal
       else 0) =
    (ν S).toReal *
      (condFinEnt (μ_S.map (fun x => (T_map x, C_map x))) -
        condFinEnt (μ_S.map (fun x => ((R_map x, T_map x), C_map x)))) := by
  intro μ_S T_map C_map
  have hS0 : ν S ≠ 0 := hS_pos.ne'
  have hS_lt : ν S < ⊤ := measure_lt_top _ _
  have hmS_pos : 0 < (ν S).toReal := ENNReal.toReal_pos hS0 hS_lt.ne
  have hμS_prob : IsProbabilityMeasure μ_S :=
    ⟨by dsimp only [μ_S]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]; exact ENNReal.inv_mul_cancel hS0 hS_lt.ne⟩
  have hT_meas : Measurable T_map :=
    (measurable_of_countable (fun T : β => if h : T ∈ 𝒯' then (⟨T, h⟩ : { t : β // t ∈ 𝒯' }) else t₀)).comp hT_raw
  have hC_meas : Measurable C_map :=
    (measurable_of_countable (fun c : γ => if h : c ∈ 𝒞' then (⟨c, h⟩ : { c : γ // c ∈ 𝒞' }) else c₀)).comp hC_raw
  have hch := sum_condAtom_mutInfo_eq_condFinEnt_sub μ_S hT_meas hR_meas hC_meas
  rw [condFinEnt_swap_fst μ_S hR_meas hT_meas hC_meas] at hch
  rw [← hch, Finset.mul_sum, ← Finset.sum_coe_sort 𝒯']
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only; set S_T := S ∩ T_raw ⁻¹' {t.1}
  have hpre_eq : T_map ⁻¹' {t} ∩ S = S_T := by
    ext x; constructor
    · rintro ⟨ht, hxS⟩; have hin := hT_in x hxS
      change T_map x = t at ht; dsimp only [T_map] at ht; simp only [hin, ↓reduceDIte] at ht
      exact ⟨hxS, congrArg Subtype.val ht⟩
    · rintro ⟨hxS, hidx⟩; have hin := hT_in x hxS
      refine ⟨?_, hxS⟩; change T_map x = t; dsimp only [T_map]; simp only [hin, ↓reduceDIte]; exact Subtype.ext hidx
  have hprob_t : μ_S (T_map ⁻¹' {t}) = (ν S)⁻¹ * ν S_T := by
    dsimp only [μ_S]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hT_meas (measurableSet_singleton t)), hpre_eq]
  have hprob_real : (ν S).toReal * (μ_S (T_map ⁻¹' {t})).toReal = (ν S_T).toReal := by
    rw [hprob_t, ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc, mul_inv_cancel₀ hmS_pos.ne', one_mul]
  by_cases hTpos : 0 < ν S_T
  · rw [ite_eq_left_iff.mpr fun h => (h hTpos).elim, ← mul_assoc, hprob_real]
    have hTne : ν S_T ≠ 0 := hTpos.ne'
    have hm_pair : Measurable fun x : Ω => (x, T_map x) := measurable_id.prodMk hT_meas
    have hμt_eq : condAtom (μ_S.map (fun x => (x, T_map x))) t = (ν S_T)⁻¹ • ν.restrict S_T := by
      have hsnd_t : (μ_S.map (fun x => (x, T_map x))).snd {t} = (ν S)⁻¹ * ν S_T := by
        rw [Measure.snd, Measure.map_map measurable_snd hm_pair]
        change (μ_S.map T_map) {t} = _; rw [Measure.map_apply hT_meas (measurableSet_singleton t), hprob_t]
      have hsnd_ne : (μ_S.map (fun x => (x, T_map x))).snd {t} ≠ 0 := by
        rw [hsnd_t]; exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hS_lt.ne) hTne
      ext s hs; dsimp only [condAtom]
      rw [ite_eq_right_iff.mpr fun h => (hsnd_ne h).elim, hsnd_t, Measure.smul_apply, smul_eq_mul,
        Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
        Measure.map_apply hm_pair ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton t)))]
      dsimp only [μ_S]; rw [Measure.smul_apply, smul_eq_mul, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (hm_pair ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton t)))), Measure.restrict_apply hs]
      have hset : (fun x => (x, T_map x)) ⁻¹' (Prod.fst ⁻¹' s ∩ univ ×ˢ {t}) ∩ S = s ∩ S_T := by rw [← hpre_eq]; ext x; simp; tauto
      rw [hset, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hS_lt.ne)) (Or.inl (ENNReal.inv_ne_top.mpr hS0)),
        inv_inv, ← mul_assoc, mul_comm (ν S) (ν S_T)⁻¹, mul_assoc (ν S_T)⁻¹, ENNReal.mul_inv_cancel hS0 hS_lt.ne, mul_one]
    rw [hμt_eq]; let νt := (ν S_T)⁻¹ • ν.restrict S_T
    have : IsProbabilityMeasure νt := ⟨by dsimp only [νt]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]; exact ENNReal.inv_mul_cancel hTne (measure_ne_top _ _)⟩
    have hST_m : MeasurableSet S_T := hS_m.inter (hT_raw (measurableSet_singleton t.1))
    have hae_val : ∀ᵐ x ∂νt, (C_map x).1 = C_raw x := by
      have hST_ae : ∀ᵐ x ∂νt, x ∈ S_T := by
        rw [ae_iff]; change νt S_Tᶜ = 0; dsimp only [νt]
        rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hST_m.compl, compl_inter_self, measure_empty, mul_zero]
      exact hST_ae.mono fun x hx => by have hin := hC_in x hx.1; dsimp only [C_map]; simp only [hin, ↓reduceDIte]
    have hcongr : νt.map (fun x => (R_map x, C_raw x)) = νt.map (fun x => (R_map x, (C_map x).1)) :=
      Measure.map_congr (hae_val.mono fun x hx => Prod.ext rfl hx.symm)
    rw [show mutInfo (νt.map (fun x => (R_map x, C_raw x))) = mutInfo (νt.map (fun x => (R_map x, C_map x))) by
      rw [hcongr]
      let g : γ → { c : γ // c ∈ 𝒞' } := fun c => if h : c ∈ 𝒞' then ⟨c, h⟩ else c₀
      exact mutInfo_map_inj_ae νt hR_meas hC_meas measurable_id (measurable_of_countable Subtype.val)
        measurable_id (measurable_of_countable g) (ae_of_all _ fun _ => rfl)
        (ae_of_all _ fun x => by dsimp only [g]; simp [(C_map x).2])]
  · rw [ite_eq_right_iff.mpr fun h => (hTpos h).elim, ← mul_assoc, hprob_real,
      le_antisymm (not_lt.mp hTpos) zero_le, ENNReal.toReal_zero, zero_mul]

private lemma condFinEnt_pair_ge_sum_Ico {Ω α β γ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (ν : Measure Ω) [IsFiniteMeasure ν] {S : Set Ω} (hS_m : MeasurableSet S) (hS_pos : 0 < ν S)
    (J : ℕ) (hJ : 8 < J)
    {j_of : Ω → ℕ} {R2 : Ω → α} {T_map : Ω → β} {C_map : Ω → γ}
    (hj_meas : Measurable j_of) (hR2_meas : Measurable R2) (hT_meas : Measurable T_map) (hC_meas : Measurable C_map)
    (hj_in : ∀ x ∈ S, j_of x < J) (lb : ℕ → ℝ)
    (hlb : ∀ j ∈ Finset.Ico 8 J, 0 < ν (S ∩ j_of ⁻¹' {j}) →
      lb j ≤ condFinEnt (((ν (S ∩ j_of ⁻¹' {j}))⁻¹ • ν.restrict (S ∩ j_of ⁻¹' {j})).map
        (fun x => ((R2 x, T_map x), C_map x)))) :
    ∑ j ∈ Finset.Ico 8 J,
        (let S_j := S ∩ j_of ⁻¹' {j}
         if 0 < (ν S_j).toReal then ((ν S_j).toReal / (ν S).toReal) * lb j else 0) ≤
      condFinEnt (((ν S)⁻¹ • ν.restrict S).map (fun x => (((j_of x, R2 x), T_map x), C_map x))) := by
  let μ_S := (ν S)⁻¹ • ν.restrict S
  have hS0 : ν S ≠ 0 := hS_pos.ne'
  have hS_lt : ν S < ⊤ := measure_lt_top _ _
  have hmS_pos : 0 < (ν S).toReal := ENNReal.toReal_pos hS0 hS_lt.ne
  have hμS_prob : IsProbabilityMeasure μ_S :=
    ⟨by dsimp only [μ_S]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]; exact ENNReal.inv_mul_cancel hS0 hS_lt.ne⟩
  let toFinJ : ℕ → Fin J := fun n =>
    ⟨min (J - 1) n, Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) Nat.zero_lt_one)⟩
  let jFin : Ω → Fin J := fun x => toFinJ (j_of x)
  have hjFin_meas : Measurable jFin := (measurable_of_countable toFinJ).comp hj_meas
  have hR_split : condFinEnt (μ_S.map (fun x => (((j_of x, R2 x), T_map x), C_map x))) =
      condFinEnt (μ_S.map (fun x => ((jFin x, (R2 x, T_map x)), C_map x))) := by
    let f : (ℕ × α) × β → Fin J × (α × β) := fun p => (toFinJ p.1.1, (p.1.2, p.2))
    let g : Fin J × (α × β) → (ℕ × α) × β := fun q => ((q.1.1, q.2.1), q.2.2)
    have hf : Measurable f := ((measurable_of_countable toFinJ).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hg : Measurable g := (((measurable_of_countable Fin.val).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
    have hS_ae : ∀ᵐ x ∂μ_S, x ∈ S := by
      rw [ae_iff]; change μ_S Sᶜ = 0; dsimp only [μ_S]
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS_m.compl, compl_inter_self, measure_empty, mul_zero]
    have hinv : ∀ᵐ x ∂μ_S, g (f ((j_of x, R2 x), T_map x)) = ((j_of x, R2 x), T_map x) :=
      hS_ae.mono fun x hx => by have hj_lt := hj_in x hx; refine Prod.ext (Prod.ext ?_ rfl) rfl; change min (J - 1) (j_of x) = j_of x; omega
    exact (condFinEnt_map_fst_inj_ae μ_S ((hj_meas.prodMk hR2_meas).prodMk hT_meas) hC_meas hf hg hinv).symm
  change _ ≤ condFinEnt (μ_S.map (fun x => (((j_of x, R2 x), T_map x), C_map x)))
  rw [hR_split, condFinEnt_prod_fin_fst_eq_sum μ_S hjFin_meas (hR2_meas.prodMk hT_meas) hC_meas]
  let term : ℕ → ℝ := fun j => if hj : j < J then
      let jf : Fin J := ⟨j, hj⟩
      (μ_S (jFin ⁻¹' {jf})).toReal * condFinEnt ((condAtom (μ_S.map (fun x => (x, jFin x))) jf).map (fun x => ((R2 x, T_map x), C_map x)))
    else 0
  have hsum_fin : ∑ jf : Fin J,
        (μ_S (jFin ⁻¹' {jf})).toReal *
          condFinEnt ((condAtom (μ_S.map (fun x => (x, jFin x))) jf).map (fun x => ((R2 x, T_map x), C_map x))) =
      ∑ j ∈ Finset.range J, term j := by
    rw [← Fin.sum_univ_eq_sum_range term]; refine Finset.sum_congr rfl fun jf _ => by dsimp only [term]; simp [jf.2]
  rw [hsum_fin]
  have hge_ico : ∑ j ∈ Finset.Ico 8 J, term j ≤ ∑ j ∈ Finset.range J, term j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun j hj _ => ?_
    have hj_lt : j < J := Finset.mem_range.mp hj
    dsimp only [term]; simp only [hj_lt, ↓reduceDIte]
    let jf : Fin J := ⟨j, hj_lt⟩
    by_cases h0 : μ_S (jFin ⁻¹' {jf}) = 0
    · rw [h0, ENNReal.toReal_zero, zero_mul]
    · have : IsProbabilityMeasure (condAtom (μ_S.map (fun x => (x, jFin x))) jf) := isProbabilityMeasure_condAtom _ jf
      have : IsProbabilityMeasure ((condAtom (μ_S.map (fun x => (x, jFin x))) jf).map (fun x => ((R2 x, T_map x), C_map x))) :=
        ⟨by rw [Measure.map_apply ((hR2_meas.prodMk hT_meas).prodMk hC_meas) MeasurableSet.univ]; exact measure_univ⟩
      exact mul_nonneg ENNReal.toReal_nonneg (condFinEnt_nonneg _)
  refine le_trans ?_ hge_ico
  refine Finset.sum_le_sum fun j hj => ?_
  have hj_lt : j < J := (Finset.mem_Ico.mp hj).2
  dsimp only [term]; simp only [hj_lt, ↓reduceDIte]
  let jf : Fin J := ⟨j, hj_lt⟩; set S_j := S ∩ j_of ⁻¹' {j}
  have hpre_j : jFin ⁻¹' {jf} ∩ S = S_j := by
    ext x; constructor
    · rintro ⟨hjf, hxS⟩; have hlt := hj_in x hxS
      have h1 : min (J - 1) (j_of x) = j := congrArg Fin.val hjf
      exact ⟨hxS, show j_of x = j by omega⟩
    · rintro ⟨hxS, hjx⟩; refine ⟨?_, hxS⟩; apply Fin.ext
      change min (J - 1) (j_of x) = j; rw [show j_of x = j from hjx]; omega
  have hprob_j : μ_S (jFin ⁻¹' {jf}) = (ν S)⁻¹ * ν S_j := by
    dsimp only [μ_S]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hjFin_meas (measurableSet_singleton jf)), hpre_j]
  have hprob_j_real : (μ_S (jFin ⁻¹' {jf})).toReal = (ν S_j).toReal / (ν S).toReal := by
    rw [hprob_j, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
  by_cases hjpos : 0 < (ν S_j).toReal
  · simp only [hjpos, ↓reduceIte]
    have hj_pos_enn : 0 < ν S_j := by
      by_contra h; rw [le_antisymm (not_lt.mp h) zero_le, ENNReal.toReal_zero] at hjpos; exact lt_irrefl 0 hjpos
    have hm_pair : Measurable fun x : Ω => (x, jFin x) := measurable_id.prodMk hjFin_meas
    have hcond_j_eq : condAtom (μ_S.map (fun x => (x, jFin x))) jf = (ν S_j)⁻¹ • ν.restrict S_j := by
      have hsnd_j : (μ_S.map (fun x => (x, jFin x))).snd {jf} = (ν S)⁻¹ * ν S_j := by
        rw [Measure.snd, Measure.map_map measurable_snd hm_pair]
        change (μ_S.map jFin) {jf} = _; rw [Measure.map_apply hjFin_meas (measurableSet_singleton jf), hprob_j]
      have hsnd_ne : (μ_S.map (fun x => (x, jFin x))).snd {jf} ≠ 0 := by
        rw [hsnd_j]; exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hS_lt.ne) hj_pos_enn.ne'
      ext s hs; dsimp only [condAtom]
      rw [ite_eq_right_iff.mpr fun h => (hsnd_ne h).elim, hsnd_j, Measure.smul_apply, smul_eq_mul,
        Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
        Measure.map_apply hm_pair ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton jf)))]
      dsimp only [μ_S]; rw [Measure.smul_apply, smul_eq_mul, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (hm_pair ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton jf)))), Measure.restrict_apply hs]
      have hset : (fun x => (x, jFin x)) ⁻¹' (Prod.fst ⁻¹' s ∩ univ ×ˢ {jf}) ∩ S = s ∩ S_j := by rw [← hpre_j]; ext x; simp; tauto
      rw [hset, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hS_lt.ne)) (Or.inl (ENNReal.inv_ne_top.mpr hS0)),
        inv_inv, ← mul_assoc, mul_comm (ν S) (ν S_j)⁻¹, mul_assoc (ν S_j)⁻¹, ENNReal.mul_inv_cancel hS0 hS_lt.ne, mul_one]
    rw [hprob_j_real, hcond_j_eq]
    exact mul_le_mul_of_nonneg_left (hlb j hj hj_pos_enn) (div_nonneg ENNReal.toReal_nonneg hmS_pos.le)
  · simp only [hjpos, ↓reduceIte]
    rw [hprob_j_real, le_antisymm (not_lt.mp hjpos) ENNReal.toReal_nonneg, zero_div, zero_mul]

/-! ## 2. Per-`(D_band, θ, j)` Lower Bound on `H_{μ_{θ,j}}(C' | (R_0, T))` (`R15` L183–187) -/

/-- Exact relation between `R15Tag.nP0`, `R15Tag.nP1`, and `(200 - a₀) * D_band`. -/
lemma r15Tag_nP1_sub_nP0_ge {a₀ D_band : ℝ} (ha₀_hi : a₀ ≤ 1 / 16) (hDb_pos : 0 < D_band)
    {θ : R15Tag} {j : ℕ} (hBHat_nn : 0 ≤ θ.BHatP D_band j + a₀ * D_band) :
    θ.nP0 a₀ D_band j ≤ θ.nP1 D_band j ∧
    (200 - a₀) * D_band - Real.log 2 ≤
      ((θ.nP1 D_band j - θ.nP0 a₀ D_band j : ℕ) : ℝ) * Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle_arg : (θ.BHatP D_band j + a₀ * D_band) / Real.log 2 ≤
      (θ.BHatP D_band j + 200 * D_band) / Real.log 2 :=
    div_le_div_of_nonneg_right (by nlinarith only [ha₀_hi, hDb_pos]) hlog2.le
  have hn_le : θ.nP0 a₀ D_band j ≤ θ.nP1 D_band j := Nat.ceil_mono hle_arg
  have h0_lt : (θ.nP0 a₀ D_band j : ℝ) < (θ.BHatP D_band j + a₀ * D_band) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hBHat_nn hlog2.le)
  have h1_ge : (θ.BHatP D_band j + 200 * D_band) / Real.log 2 ≤ (θ.nP1 D_band j : ℝ) := Nat.le_ceil _
  refine ⟨hn_le, ?_⟩
  rw [Nat.cast_sub hn_le, sub_mul]
  have hm0 : (θ.nP0 a₀ D_band j : ℝ) * Real.log 2 < θ.BHatP D_band j + a₀ * D_band + Real.log 2 := by
    have := mul_lt_mul_of_pos_right h0_lt hlog2
    rwa [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
  have hm1 : θ.BHatP D_band j + 200 * D_band ≤ (θ.nP1 D_band j : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp h1_ge
  linarith only [hm0, hm1]

/-- Row-to-tile conditional entropy bound `H_{μ_{θ,j}}(T | R_0) ≤ log 165`. -/
private lemma r15_tag_j_tile_condEnt_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000)
    (hβ_arm : β ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048)
    (ha₀_lo : 1 / 128 ≤ a₀)
    {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    (hDb_row : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band)
    {j : ℕ} {θ : R15Tag}
    {μ : Measure (LiftState Torus)} [IsProbabilityMeasure μ]
    {S_jθ : Set (LiftState Torus)} (hSjθ_m : MeasurableSet S_jθ) (hSfull : μ S_jθ = 1)
    (hS_eq : S_jθ = r15TagJSlice SL β
      (R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β) D_band j θ)
    (𝒯 : Finset (ℤ × ℤ)) (t₀ : { t : ℤ × ℤ // t ∈ 𝒯 })
    {R0_map : LiftState Torus → ℤ × ℝ} (hR0_meas : Measurable R0_map)
    (hR0_def : R0_map = fun x =>
      let p := signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2))
      (dyadicFloor (θ.nP0 a₀ D_band j) p.1, p.2))
    {T_map : LiftState Torus → { t : ℤ × ℤ // t ∈ 𝒯 }}
    (hT_meas : Measurable T_map)
    (hT_def : T_map = fun x =>
      if h : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯
      then ⟨r15TileIdx F k_s β a₀ D_band θ x, h⟩ else t₀) :
    condFinEnt (μ.map (fun x => (R0_map x, T_map x))) ≤ Real.log 165 := by
  classical
  have : StandardBorelSpace (LiftState Torus) := standardBorelSpace_liftStateTorus
  have hdiag_R0 : MeasurableSet (Set.diagonal (ℤ × ℝ)) := isClosed_diagonal.measurableSet
  refine (condFinEnt_le_log_card_of_fiber hdiag_R0 μ hR0_meas hT_meas hSjθ_m hSfull (N := 165) ?_).trans_eq (by norm_num)
  intro x hx
  let F_cov : Finset { t : ℤ × ℤ // t ∈ 𝒯 } :=
    (r15RowTileCover F k_s β a₀ D_band θ x).image fun T => if h : T ∈ 𝒯 then ⟨T, h⟩ else t₀
  refine ⟨F_cov, (Finset.card_image_le).trans (r15RowTileCover_card_le F k_s β a₀ D_band θ x), fun x' hx' hR0_eq => ?_⟩
  rw [hS_eq] at hx hx'
  have hR_eq : r15RowLabelOf SL a₀ D_band θ x = r15RowLabelOf SL a₀ D_band θ x' := by
    unfold r15RowLabelOf; dsimp only
    rw [hx.1.2.2, hx'.1.2.2]
    rw [hR0_def] at hR0_eq
    exact Prod.ext rfl hR0_eq.symm
  have hrow := r15_row_fiber_tile_count_and_slope hD hB0 hB_step hB_avoid hCB6 hCT2 hL2 ha hd_nn hd_le hρ
    hβ_pos hβ_small hβ_arm ha₀_lo hW1 hGD htri_all hDb_row hx.1.1 hx'.1.1 hx.1.2.1 hx'.1.2.1 hx.2 hx'.2 hR_eq
  dsimp only at hrow
  have hT'_in_cov : r15TileIdx F k_s β a₀ D_band θ x' ∈ r15RowTileCover F k_s β a₀ D_band θ x := hrow.2.2.2.1
  rw [hT_def]
  exact Finset.mem_image.mpr ⟨r15TileIdx F k_s β a₀ D_band θ x', hT'_in_cov, rfl⟩

/-- Fine `P`-cell conditional entropy bound `H_{μ_{θ,j}}(F_sub | (C', (T, R_0))) ≤ log 43`. -/
private lemma r15_tag_j_fineP_condEnt_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    (hdet_step : ∀ z ∈ F.goodCarrier k_s, z ∉ B_torus →
      let r := ((F.sec k_s).stepBound z)⁻¹
      let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      ∀ ζ ∈ cBall r, let d1 := fderiv ℂ g ζ (1, 0); let d2 := fderiv ℂ g ζ (0, 1);
        d1.1 * d2.2 - d2.1 * d1.2 = 1)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000)
    (hβ_arm : β ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048)
    (ha₀_lo : 1 / 128 ≤ a₀) (ha₀_hi : a₀ ≤ 1 / 16)
    {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    (hDb_big : r15ColDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band)
    {j : ℕ} {θ : R15Tag}
    {μ : Measure (LiftState Torus)} [IsProbabilityMeasure μ]
    {S_jθ : Set (LiftState Torus)} (hSjθ_m : MeasurableSet S_jθ) (hSfull : μ S_jθ = 1)
    (hS_eq : S_jθ = r15TagJSlice SL β
      (R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β) D_band j θ)
    (𝒯 : Finset (ℤ × ℤ)) (𝒞 : Finset ℤ)
    (hT_mem : ∀ x ∈ S_jθ, r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯)
    (hC_mem : ∀ x ∈ S_jθ, r15ColLabelOf SD SL β a₀ D_band θ x ∈ 𝒞)
    (t₀ : { t : ℤ × ℤ // t ∈ 𝒯 }) (c₀ : { c : ℤ // c ∈ 𝒞 })
    {R0_map : LiftState Torus → ℤ × ℝ} (hR0_meas : Measurable R0_map)
    (hR0_def : R0_map = fun x =>
      let p := signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2))
      (dyadicFloor (θ.nP0 a₀ D_band j) p.1, p.2))
    {T_map : LiftState Torus → { t : ℤ × ℤ // t ∈ 𝒯 }}
    (hT_meas : Measurable T_map)
    (hT_def : T_map = fun x =>
      if h : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯
      then ⟨r15TileIdx F k_s β a₀ D_band θ x, h⟩ else t₀)
    {C_map : LiftState Torus → { c : ℤ // c ∈ 𝒞 }}
    (hC_meas : Measurable C_map)
    (hC_def : C_map = fun x =>
      if h : r15ColLabelOf SD SL β a₀ D_band θ x ∈ 𝒞
      then ⟨r15ColLabelOf SD SL β a₀ D_band θ x, h⟩ else c₀)
    {F_sub : LiftState Torus → Fin (2 ^ (θ.nP1 D_band j - θ.nP0 a₀ D_band j))}
    (hF_meas : Measurable F_sub)
    (hF_def : F_sub = fun x =>
      dyadicFloorSub (θ.nP0 a₀ D_band j) (θ.nP1 D_band j - θ.nP0 a₀ D_band j)
        (signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2))).1) :
    condFinEnt (μ.map (fun x => ((C_map x, (T_map x, R0_map x)), F_sub x))) ≤ Real.log 43 := by
  classical
  have : StandardBorelSpace (LiftState Torus) := standardBorelSpace_liftStateTorus
  set n0 := θ.nP0 a₀ D_band j
  set n1 := θ.nP1 D_band j
  have hDb_row : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band := (le_max_left _ _).trans hDb_big
  have hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_row
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
  have hDb_pos : 0 < D_band := by linarith only [hDb12]
  have hn0_le_n1 : n0 ≤ n1 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact Nat.ceil_mono (div_le_div_of_nonneg_right (by nlinarith only [ha₀_hi, hDb_pos]) hlog2.le)
  have hdiag : MeasurableSet (Set.diagonal ({ c : ℤ // c ∈ 𝒞 } × ({ t : ℤ × ℤ // t ∈ 𝒯 } × (ℤ × ℝ)))) := by
    have h1 : MeasurableSet (Set.diagonal { c : ℤ // c ∈ 𝒞 }) := measurableSet_diagonal_countable
    have h2 : MeasurableSet (Set.diagonal { t : ℤ × ℤ // t ∈ 𝒯 }) := measurableSet_diagonal_countable
    have h3 : MeasurableSet (Set.diagonal (ℤ × ℝ)) := isClosed_diagonal.measurableSet
    have heq : Set.diagonal ({ c : ℤ // c ∈ 𝒞 } × ({ t : ℤ × ℤ // t ∈ 𝒯 } × (ℤ × ℝ))) =
        (fun p : ({ c : ℤ // c ∈ 𝒞 } × ({ t : ℤ × ℤ // t ∈ 𝒯 } × (ℤ × ℝ))) ×
            ({ c : ℤ // c ∈ 𝒞 } × ({ t : ℤ × ℤ // t ∈ 𝒯 } × (ℤ × ℝ))) => (p.1.1, p.2.1)) ⁻¹' Set.diagonal _ ∩
        ((fun p => (p.1.2.1, p.2.2.1)) ⁻¹' Set.diagonal _ ∩
          (fun p => (p.1.2.2, p.2.2.2)) ⁻¹' Set.diagonal _) := by
      ext ⟨⟨c1, t1, r1⟩, ⟨c2, t2, r2⟩⟩; simp [Set.mem_diagonal_iff]
    rw [heq]
    exact (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)) h1).inter
      ((((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))) h2).inter
        (((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))) h3))
  refine (condFinEnt_le_log_card_of_fiber hdiag μ (hC_meas.prodMk (hT_meas.prodMk hR0_meas)) hF_meas hSjθ_m hSfull (N := 43) ?_).trans_eq (by norm_num)
  intro x hx
  let g_sub : ℤ → Fin (2 ^ (n1 - n0)) := fun z =>
    ⟨min (2 ^ (n1 - n0) - 1) (z - (2 ^ (n1 - n0) : ℤ) * (R0_map x).1).toNat,
      Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)⟩
  let F_cov : Finset (Fin (2 ^ (n1 - n0))) := (r15FinePCellCover SL D_band θ x).image g_sub
  refine ⟨F_cov, (Finset.card_image_le).trans (r15FinePCellCover_card_le SL D_band θ x), fun x' hx' hX_eq => ?_⟩
  have hC_eq_sub : C_map x' = C_map x := congrArg Prod.fst hX_eq
  have hT_eq_sub : T_map x' = T_map x := congrArg (Prod.fst ∘ Prod.snd) hX_eq
  have hR0_eq : R0_map x' = R0_map x := congrArg (Prod.snd ∘ Prod.snd) hX_eq
  have hTx_in : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯 := hT_mem x hx
  have hTx'_in : r15TileIdx F k_s β a₀ D_band θ x' ∈ 𝒯 := hT_mem x' hx'
  have hT_eq : r15TileIdx F k_s β a₀ D_band θ x' = r15TileIdx F k_s β a₀ D_band θ x := by
    rw [hT_def] at hT_eq_sub
    change (if h : r15TileIdx F k_s β a₀ D_band θ x' ∈ 𝒯 then ⟨r15TileIdx F k_s β a₀ D_band θ x', h⟩ else t₀) =
      (if h : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯 then ⟨r15TileIdx F k_s β a₀ D_band θ x, h⟩ else t₀) at hT_eq_sub
    simp only [hTx_in, hTx'_in, ↓reduceDIte] at hT_eq_sub
    exact congrArg Subtype.val hT_eq_sub
  have hCx_in : r15ColLabelOf SD SL β a₀ D_band θ x ∈ 𝒞 := hC_mem x hx
  have hCx'_in : r15ColLabelOf SD SL β a₀ D_band θ x' ∈ 𝒞 := hC_mem x' hx'
  rw [hS_eq] at hx hx'
  have hC_eq : r15ColLabelOf SD SL β a₀ D_band θ x' = r15ColLabelOf SD SL β a₀ D_band θ x := by
    rw [hC_def] at hC_eq_sub
    change (if h : r15ColLabelOf SD SL β a₀ D_band θ x' ∈ 𝒞 then ⟨r15ColLabelOf SD SL β a₀ D_band θ x', h⟩ else c₀) =
      (if h : r15ColLabelOf SD SL β a₀ D_band θ x ∈ 𝒞 then ⟨r15ColLabelOf SD SL β a₀ D_band θ x, h⟩ else c₀) at hC_eq_sub
    simp only [hCx_in, hCx'_in, ↓reduceDIte] at hC_eq_sub
    exact congrArg Subtype.val hC_eq_sub
  have hR_eq : r15RowLabelOf SL a₀ D_band θ x = r15RowLabelOf SL a₀ D_band θ x' := by
    unfold r15RowLabelOf; dsimp only
    rw [hx.1.2.2, hx'.1.2.2]
    rw [hR0_def] at hR0_eq
    exact Prod.ext rfl hR0_eq.symm
  have hfp_in := r15_fineP_fiber_bound hD hB0 hB_step hB_avoid hdet_step hCB6 hCT2 hL2 ha hd_nn hd_le hρ
    hβ_pos hβ_small hβ_arm ha₀_lo ha₀_hi hW1 hGD htri_all hDb_big hx.1.1 hx'.1.1 hx.1.2.1 hx'.1.2.1 hx.2 hx'.2
    hR_eq hT_eq hC_eq
  refine Finset.mem_image.mpr ⟨r15FinePCellOf SL D_band θ x', hfp_in, ?_⟩
  apply Fin.ext
  rw [hF_def]
  dsimp only [g_sub, dyadicFloorSub]
  have hfp_eq : r15FinePCellOf SL D_band θ x' =
      dyadicFloor (n0 + (n1 - n0)) (signedAxisCoord F k_s θ.s_P (x'.1 (valleyPDate (SL.H x') x'.2.2))).1 := by
    unfold r15FinePCellOf; dsimp only
    rw [hx'.1.2.2, Nat.add_sub_of_le hn0_le_n1]
  have hR0_1 : (R0_map x).1 = dyadicFloor n0 (signedAxisCoord F k_s θ.s_P (x'.1 (valleyPDate (SL.H x') x'.2.2))).1 := by
    calc (R0_map x).1 = (R0_map x').1 := (congrArg Prod.fst hR0_eq).symm
      _ = _ := by rw [hR0_def]
  rw [hfp_eq, hR0_1]

/-- **Per-`(D_band, θ, j)` conditional entropy lower bound (`R15` L183–187)**:
`condFinEnt (axisSubLaw ... S_{D,j,θ}) - log 165 - log 43 ≤ H_{μ_{θ,j}}(C' | (R_0, T))`. -/
theorem r15_tag_j_col_condEnt_ge {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hBm : MeasurableSet B_torus) (hGDm : MeasurableSet GoodDisk)
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    (hdet_step : ∀ z ∈ F.goodCarrier k_s, z ∉ B_torus →
      let r := ((F.sec k_s).stepBound z)⁻¹
      let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      ∀ ζ ∈ cBall r, let d1 := fderiv ℂ g ζ (1, 0); let d2 := fderiv ℂ g ζ (0, 1);
        d1.1 * d2.2 - d2.1 * d1.2 = 1)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000)
    (hβ_arm : β ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048)
    (ha₀_lo : 1 / 128 ≤ a₀) (ha₀_hi : a₀ ≤ 1 / 16)
    {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    (hDb_big : r15ColDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band)
    (j : ℕ) (θ : R15Tag)
    (hpos : 0 < SL.ν (r15TagJSlice SL β
      (R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β) D_band j θ))
    (𝒯 : Finset (ℤ × ℤ)) (𝒞 : Finset ℤ)
    (hT_mem : ∀ x ∈ r15TagJSlice SL β
      (R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β) D_band j θ,
      r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯)
    (hC_mem : ∀ x ∈ r15TagJSlice SL β
      (R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β) D_band j θ,
      r15ColLabelOf SD SL β a₀ D_band θ x ∈ 𝒞) :
    let Sel := R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β
    let S_jθ := r15TagJSlice SL β Sel D_band j θ
    let μ_jθ := (SL.ν S_jθ)⁻¹ • (SL.ν.restrict S_jθ)
    let n0 := θ.nP0 a₀ D_band j
    let n1 := θ.nP1 D_band j
    ∀ (t₀ : { t : ℤ × ℤ // t ∈ 𝒯 }) (c₀ : { c : ℤ // c ∈ 𝒞 }),
      let T_map : LiftState Torus → { t : ℤ × ℤ // t ∈ 𝒯 } := fun x =>
        if h : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯 then ⟨r15TileIdx F k_s β a₀ D_band θ x, h⟩ else t₀
      let C_map : LiftState Torus → { c : ℤ // c ∈ 𝒞 } := fun x =>
        if h : r15ColLabelOf SD SL β a₀ D_band θ x ∈ 𝒞 then ⟨r15ColLabelOf SD SL β a₀ D_band θ x, h⟩ else c₀
      let R0_map : LiftState Torus → ℤ × ℝ := fun x =>
        let p := signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2))
        (dyadicFloor n0 p.1, p.2)
      condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P n0 (n1 - n0) S_jθ) -
          Real.log 165 - Real.log 43 ≤
        condFinEnt (μ_jθ.map (fun x => ((R0_map x, T_map x), C_map x))) := by
  classical
  intro Sel S_jθ μ_jθ n0 n1 t₀ c₀ T_map C_map R0_map
  have := SL.isProb
  have hSel_m : MeasurableSet Sel := measurableSet_r15ValleySelection SD SL hBm hGDm C_B C₃ C₄ m₀ a_ref d_shape ρ β
  have hSjθ_m : MeasurableSet S_jθ := measurableSet_r15TagJSlice SL β hSel_m D_band j θ
  change 0 < SL.ν S_jθ at hpos
  have hSjθ_lt : SL.ν S_jθ < ⊤ := measure_lt_top _ _
  have hμ_prob : IsProbabilityMeasure μ_jθ :=
    ⟨by dsimp only [μ_jθ]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]; exact ENNReal.inv_mul_cancel hpos.ne' hSjθ_lt.ne⟩
  have hSfull : μ_jθ S_jθ = 1 := by
    dsimp only [μ_jθ]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSjθ_m, inter_self]
    exact ENNReal.inv_mul_cancel hpos.ne' hSjθ_lt.ne
  have hDb_row : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band := (le_max_left _ _).trans hDb_big
  have hm_P : Measurable fun x : LiftState Torus => valleyPDate (SL.H x) x.2.2 := measurable_valleyPDate SL
  have hm_pP : Measurable fun x : LiftState Torus => signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2)) := by
    intro s hs
    have heq : (fun x : LiftState Torus => signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2))) ⁻¹' s =
        ⋃ t : ℤ, (fun x => valleyPDate (SL.H x) x.2.2) ⁻¹' {t} ∩
          (fun x : LiftState Torus => signedAxisCoord F k_s θ.s_P (x.1 t)) ⁻¹' s := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨t, ht, h⟩ => ht ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun t => (hm_P (measurableSet_singleton t)).inter
      (((measurable_signedAxisCoord F k_s θ.s_P).comp ((measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp measurable_fst)) hs)
  have hR0_meas : Measurable R0_map := ((measurable_dyadicFloor n0).comp hm_pP.fst).prodMk hm_pP.snd
  have hT_meas : Measurable T_map := by
    let g : ℤ × ℤ → { t : ℤ × ℤ // t ∈ 𝒯 } := fun T => if h : T ∈ 𝒯 then ⟨T, h⟩ else t₀
    exact (measurable_of_countable g).comp (measurable_r15TileIdx F k_s β a₀ D_band θ)
  have hC_meas : Measurable C_map := by
    let g : ℤ → { c : ℤ // c ∈ 𝒞 } := fun c => if h : c ∈ 𝒞 then ⟨c, h⟩ else c₀
    exact (measurable_of_countable g).comp (measurable_r15ColLabelOf SD SL β a₀ D_band θ)
  let F_sub : LiftState Torus → Fin (2 ^ (n1 - n0)) := fun x =>
    dyadicFloorSub n0 (n1 - n0) (signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2))).1
  have hF_meas : Measurable F_sub := (measurable_dyadicFloorSub n0 (n1 - n0)).comp hm_pP.fst
  suffices hμ_core : ∀ (μ : Measure (LiftState Torus)) [IsProbabilityMeasure μ],
      μ = μ_jθ → μ S_jθ = 1 →
      condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P n0 (n1 - n0) S_jθ) -
          Real.log 165 - Real.log 43 ≤
        condFinEnt (μ.map (fun x => ((R0_map x, T_map x), C_map x))) from
    hμ_core μ_jθ rfl hSfull
  intro μ _ hμ_eq hμ_full
  have haxis_eq : μ.map (fun x => (R0_map x, F_sub x)) =
      axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P n0 (n1 - n0) S_jθ := by
    rw [hμ_eq]; unfold axisSubLaw; congr 1; funext x
    have h0 : (liftShiftZ (valleyPDate (SL.H x) x.2.2) x).1 0 = x.1 (valleyPDate (SL.H x) x.2.2) := by
      simp [liftShiftZ]
    simp only [R0_map, F_sub, h0]
  have hchain := condFinEnt_chain_four μ hR0_meas hT_meas hC_meas hF_meas
  have hH_T_le := r15_tag_j_tile_condEnt_le hD hB0 hB_step hB_avoid hCB6 hCT2 hL2 ha hd_nn hd_le hρ
    hβ_pos hβ_small hβ_arm ha₀_lo hW1 hGD htri_all hDb_row hSjθ_m hμ_full rfl 𝒯 t₀ hR0_meas rfl hT_meas rfl
  have hH_F_le := r15_tag_j_fineP_condEnt_le hD hB0 hB_step hB_avoid hdet_step hCB6 hCT2 hL2 ha hd_nn hd_le hρ
    hβ_pos hβ_small hβ_arm ha₀_lo ha₀_hi hW1 hGD htri_all hDb_big hSjθ_m hμ_full rfl
    𝒯 𝒞 hT_mem hC_mem t₀ c₀ hR0_meas rfl hT_meas rfl hC_meas rfl hF_meas rfl
  rw [← haxis_eq]
  linarith only [hchain, hH_T_le, hH_F_le]

/-! ## 3. Weighted `I(R; C' | T)` Sum Bound via `r14_higherPeak_entropy_bound` (`R15` L182–193) -/

/-- **Weighted `I(R; C' | T)` sum bound (`R15` L182–193)**:
for any dyadic band `D_band ≥ r15ColDepthThresh` and finite height cutoff `J`,
sums `(SL.ν S_{θ,T}).toReal * (mutInfo (μ_{θ,T}.map (R, C'))).toReal` over all `θ ∈ Θ` and
`T ∈ r15ActiveTileFinset` and bounds it via `r14_higherPeak_entropy_bound`. -/
theorem r15_weighted_mutInfo_sum_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hBm : MeasurableSet B_torus) (hGDm : MeasurableSet GoodDisk)
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    (hdet_step : ∀ z ∈ F.goodCarrier k_s, z ∉ B_torus →
      let r := ((F.sec k_s).stepBound z)⁻¹
      let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      ∀ ζ ∈ cBall r, let d1 := fderiv ℂ g ζ (1, 0); let d2 := fderiv ℂ g ζ (0, 1);
        d1.1 * d2.2 - d2.1 * d1.2 = 1)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000)
    (hβ_arm : β ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048)
    (ha₀_lo : 1 / 128 ≤ a₀) (ha₀_hi : a₀ ≤ 1 / 16)
    {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    (hDb_big : r15ColDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band)
    (J : ℕ) :
    let Sel := R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β
    let Θ := r15TagFinset C_T D_band β
    let C_tot := max 2 (pairMeas SL univ).toReal
    let m_D := (SL.ν (r15BandSlice SL Sel D_band J)).toReal
    ∑ θ ∈ Θ, ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ,
      (let S_θT := r15TagSlice SL β Sel D_band J θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
       if 0 < SL.ν S_θT then
         (SL.ν S_θT).toReal *
           (mutInfo (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map
             (fun x => (r15RowLabelOf SL a₀ D_band θ x, r15ColLabelOf SD SL β a₀ D_band θ x)))).toReal
       else 0) ≤
      8 * (2000 * ((8 * C_tot / D_band) * (1 + Real.log D_band) + C_tot / (Real.exp 1 * D_band)) +
          8 * C_tot / (Real.exp 1 * D_band)) +
        m_D * (1 + Real.log (Θ.card : ℝ) + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) := by
  classical
  intro Sel Θ C_tot m_D
  have := SL.isProb
  have : StandardBorelSpace (LiftState Torus) := standardBorelSpace_liftStateTorus
  have hSel_m : MeasurableSet Sel := measurableSet_r15ValleySelection SD SL hBm hGDm C_B C₃ C₄ m₀ a_ref d_shape ρ β
  have hDb_row : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band := (le_max_left _ _).trans hDb_big
  have hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_row
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
  have hDb_win : max (max (blockWinThreshold C_B) (d_shape + 10)) 100 ≤ D_band :=
    max_le (((le_max_left _ _).trans (le_max_left _ _)).trans hDb_frame) (by linarith only [hDb12])
  have hDb_pos : 0 < D_band := by linarith only [hDb12]
  have hΘ_spec := r15Tag_finset_cover_and_card (SD := SD) (SL := SL) (B_torus := B_torus)
    (C₃ := C₃) (C₄ := C₄) (m₀ := m₀) hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos
    (by linarith only [hβ_small]) hW1 hGD htri_all hDb_win
  by_cases hJ8 : J ≤ 8
  · have hIco_emp : Finset.Ico 8 J = ∅ := Finset.Ico_eq_empty (by omega)
    have hband_emp : r15BandSlice SL Sel D_band J = ∅ := by ext x; simp [r15BandSlice, hIco_emp]
    have hlhs0 : ∑ θ ∈ Θ, ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ,
        (let S_θT := r15TagSlice SL β Sel D_band J θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
         if 0 < SL.ν S_θT then (SL.ν S_θT).toReal * (mutInfo (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map
           (fun x => (r15RowLabelOf SL a₀ D_band θ x, r15ColLabelOf SD SL β a₀ D_band θ x)))).toReal else 0) = 0 :=
      Finset.sum_eq_zero fun θ _ => Finset.sum_eq_zero fun T _ => by
        dsimp only; rw [show r15TagSlice SL β Sel D_band J θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T} = ∅ by simp [r15TagSlice, hband_emp], measure_empty]; simp
    have hmD0 : m_D = 0 := by dsimp only [m_D]; rw [hband_emp, measure_empty, ENNReal.toReal_zero]
    rw [hlhs0, hmD0, zero_mul, add_zero]
    have hC_pos : 0 < C_tot := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hlogD_nn : 0 ≤ Real.log D_band := Real.log_nonneg (by linarith only [hDb12])
    positivity
  push Not at hJ8
  have hθ_bound : ∀ θ ∈ Θ,
      ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ,
        (let S_θT := r15TagSlice SL β Sel D_band J θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
         if 0 < SL.ν S_θT then
           (SL.ν S_θT).toReal *
             (mutInfo (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map
               (fun x => (r15RowLabelOf SL a₀ D_band θ x, r15ColLabelOf SD SL β a₀ D_band θ x)))).toReal
         else 0) ≤
        ∑ j ∈ Finset.Ico 8 J,
          (let S_jθ := r15TagJSlice SL β Sel D_band j θ
           if 0 < (SL.ν S_jθ).toReal then
             (SL.ν S_jθ).toReal *
               (((θ.nP1 D_band j - θ.nP0 a₀ D_band j : ℕ) : ℝ) * Real.log 2 -
                 condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P
                   (θ.nP0 a₀ D_band j) (θ.nP1 D_band j - θ.nP0 a₀ D_band j) S_jθ)) +
             (SL.ν S_jθ).toReal * (Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43)
           else 0) := fun θ _ => by
    set S_θ := r15TagSlice SL β Sel D_band J θ
    set 𝒯 := r15ActiveTileFinset SD β a₀ D_band θ
    set 𝒞 := 𝒯.biUnion (r15ColTileCover a₀ D_band)
    by_cases hθ0 : SL.ν S_θ = 0
    · have hL0 : ∑ T ∈ 𝒯,
          (let S_θT := S_θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
           if 0 < SL.ν S_θT then (SL.ν S_θT).toReal * (mutInfo (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map
             (fun x => (r15RowLabelOf SL a₀ D_band θ x, r15ColLabelOf SD SL β a₀ D_band θ x)))).toReal else 0) = 0 :=
        Finset.sum_eq_zero fun T _ => by
          dsimp only; rw [le_antisymm ((measure_mono inter_subset_left).trans_eq hθ0) zero_le]; simp
      have hR0 : ∑ j ∈ Finset.Ico 8 J,
          (let S_jθ := r15TagJSlice SL β Sel D_band j θ
           if 0 < (SL.ν S_jθ).toReal then (SL.ν S_jθ).toReal * (((θ.nP1 D_band j - θ.nP0 a₀ D_band j : ℕ) : ℝ) * Real.log 2 -
             condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P (θ.nP0 a₀ D_band j) (θ.nP1 D_band j - θ.nP0 a₀ D_band j) S_jθ)) +
             (SL.ν S_jθ).toReal * (Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          dsimp only
          have hsub : r15TagJSlice SL β Sel D_band j θ ⊆ S_θ := fun x hx => ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.2 ▸ hj⟩, hx.2⟩
          rw [le_antisymm ((measure_mono hsub).trans_eq hθ0) zero_le, ENNReal.toReal_zero]; simp
      rw [hL0, hR0]
    · have hθ_pos : 0 < SL.ν S_θ := pos_iff_ne_zero.mpr hθ0
      have hSθ_lt : SL.ν S_θ < ⊤ := measure_lt_top _ _
      have hmθ_pos : 0 < (SL.ν S_θ).toReal := ENNReal.toReal_pos hθ0 hSθ_lt.ne
      have hSθ_m : MeasurableSet S_θ := measurableSet_r15TagSlice SL β hSel_m D_band J θ
      have hSθ_ne : S_θ.Nonempty := by
        by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; rw [hem, measure_empty] at hθ_pos; exact lt_irrefl 0 hθ_pos
      obtain ⟨x₀, hx₀⟩ := hSθ_ne
      have hT_spec := r15ActiveTileFinset_spec hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small ha₀_lo hW1 hGD htri_all hDb_frame
        ⟨x₀, hx₀.1.1, hx₀.1.2.1, hx₀.2⟩
      dsimp only at hT_spec
      have ha₀_2ρ : 2 * ρ + 1 / 512 ≤ a₀ := by linarith only [hρ.2, ha₀_lo]
      have hT_in_all : ∀ x ∈ S_θ, r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯 := fun x hx =>
        hT_spec.1 x hx.1.1 hx.1.2.1 hx.2
      have hC_in_all : ∀ x ∈ S_θ, r15ColLabelOf SD SL β a₀ D_band θ x ∈ 𝒞 := fun x hx => by
        have hmid := r15_midline_spec_and_range hD hB0 hB_step hB_avoid hdet_step hCB6 hCT2 hL2 ha hd_nn hd_le hρ
          hβ_pos hβ_small ha₀_2ρ ha₀_hi hW1 hGD htri_all hDb_big hx.1.1 hx.1.2.1 hx.2
        exact Finset.mem_biUnion.mpr ⟨r15TileIdx F k_s β a₀ D_band θ x, hT_in_all x hx, hmid.2.2.2⟩
      have hμθ0_prob : IsProbabilityMeasure ((SL.ν S_θ)⁻¹ • SL.ν.restrict S_θ) :=
        ⟨by rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]; exact ENNReal.inv_mul_cancel hθ0 hSθ_lt.ne⟩
      have hμθ0_full : ((SL.ν S_θ)⁻¹ • SL.ν.restrict S_θ) S_θ = 1 := by
        rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSθ_m, inter_self]
        exact ENNReal.inv_mul_cancel hθ0 hSθ_lt.ne
      suffices hcore : ∀ (𝒯' : Finset (ℤ × ℤ)) (𝒞' : Finset ℤ)
          (μ_θ : Measure (LiftState Torus)) [IsProbabilityMeasure μ_θ],
          μ_θ = (SL.ν S_θ)⁻¹ • SL.ν.restrict S_θ → μ_θ S_θ = 1 →
          (∀ x ∈ S_θ, r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯') →
          (∀ x ∈ S_θ, r15ColLabelOf SD SL β a₀ D_band θ x ∈ 𝒞') →
          ∑ T ∈ 𝒯',
            (let S_θT := S_θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
             if 0 < SL.ν S_θT then
               (SL.ν S_θT).toReal *
                 (mutInfo (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map
                   (fun x => (r15RowLabelOf SL a₀ D_band θ x, r15ColLabelOf SD SL β a₀ D_band θ x)))).toReal
             else 0) ≤
          ∑ j ∈ Finset.Ico 8 J,
            (let S_jθ := r15TagJSlice SL β Sel D_band j θ
             if 0 < (SL.ν S_jθ).toReal then
               (SL.ν S_jθ).toReal *
                 (((θ.nP1 D_band j - θ.nP0 a₀ D_band j : ℕ) : ℝ) * Real.log 2 -
                   condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P
                     (θ.nP0 a₀ D_band j) (θ.nP1 D_band j - θ.nP0 a₀ D_band j) S_jθ)) +
               (SL.ν S_jθ).toReal * (Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43)
             else 0) from hcore 𝒯 𝒞 ((SL.ν S_θ)⁻¹ • SL.ν.restrict S_θ) rfl hμθ0_full hT_in_all hC_in_all
      intro 𝒯' 𝒞' μ_θ _ hμθ_def hμθ_full hT_in' hC_in'
      let t₀ : { t : ℤ × ℤ // t ∈ 𝒯' } := ⟨r15TileIdx F k_s β a₀ D_band θ x₀, hT_in' x₀ hx₀⟩
      let c₀ : { c : ℤ // c ∈ 𝒞' } := ⟨r15ColLabelOf SD SL β a₀ D_band θ x₀, hC_in' x₀ hx₀⟩
      let T_map : LiftState Torus → { t : ℤ × ℤ // t ∈ 𝒯' } := fun x =>
        if h : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯' then ⟨r15TileIdx F k_s β a₀ D_band θ x, h⟩ else t₀
      let C_map : LiftState Torus → { c : ℤ // c ∈ 𝒞' } := fun x =>
        if h : r15ColLabelOf SD SL β a₀ D_band θ x ∈ 𝒞' then ⟨r15ColLabelOf SD SL β a₀ D_band θ x, h⟩ else c₀
      let R_map : LiftState Torus → R15RowLabel := r15RowLabelOf SL a₀ D_band θ
      have hT_meas : Measurable T_map := by
        let g : ℤ × ℤ → { t : ℤ × ℤ // t ∈ 𝒯' } := fun T => if h : T ∈ 𝒯' then ⟨T, h⟩ else t₀
        exact (measurable_of_countable g).comp (measurable_r15TileIdx F k_s β a₀ D_band θ)
      have hC_meas : Measurable C_map := by
        let g : ℤ → { c : ℤ // c ∈ 𝒞' } := fun c => if h : c ∈ 𝒞' then ⟨c, h⟩ else c₀
        exact (measurable_of_countable g).comp (measurable_r15ColLabelOf SD SL β a₀ D_band θ)
      have hR_meas : Measurable R_map := measurable_r15RowLabelOf SL a₀ D_band θ
      -- Step A: `∑_T m_{θ,T} I_{μ_{θ,T}}(R; C') = m_θ * (H_{μ_θ}(C_map | T_map) - H_{μ_θ}(C_map | (R_map, T_map)))`
      have hsum_I_eq : ∑ T ∈ 𝒯',
          (let S_θT := S_θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
           if 0 < SL.ν S_θT then
             (SL.ν S_θT).toReal *
               (mutInfo (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map (fun x => (R_map x, r15ColLabelOf SD SL β a₀ D_band θ x)))).toReal
           else 0) =
          (SL.ν S_θ).toReal *
            (condFinEnt (μ_θ.map (fun x => (T_map x, C_map x))) -
              condFinEnt (μ_θ.map (fun x => ((R_map x, T_map x), C_map x)))) := by
        rw [hμθ_def]
        exact sum_slice_mutInfo_eq_condFinEnt_sub SL.ν hSθ_m hθ_pos
          (measurable_r15TileIdx F k_s β a₀ D_band θ) hR_meas
          (measurable_r15ColLabelOf SD SL β a₀ D_band θ) 𝒯' 𝒞' hT_in' hC_in' t₀ c₀
      -- Step B: `H_{μ_θ}(C_map | T_map) ≤ (200 - a₀) * D_band + log 4`
      have hH_CT_le : condFinEnt (μ_θ.map (fun x => (T_map x, C_map x))) ≤
          (200 - a₀) * D_band + Real.log 4 := by
        have hdiag_T : MeasurableSet (Set.diagonal { t : ℤ × ℤ // t ∈ 𝒯' }) := measurableSet_diagonal_countable
        set N_col : ℕ := Nat.floor (3 * Real.exp ((200 - a₀) * D_band) + 2)
        have hle_logN : condFinEnt (μ_θ.map (fun x => (T_map x, C_map x))) ≤ Real.log (N_col : ℝ) := by
          refine condFinEnt_le_log_card_of_fiber hdiag_T μ_θ hT_meas hC_meas hSθ_m hμθ_full (N := N_col) ?_
          intro x hx
          let F_cov : Finset { c : ℤ // c ∈ 𝒞' } :=
            (r15ColTileCover a₀ D_band (r15TileIdx F k_s β a₀ D_band θ x)).image fun c => if h : c ∈ 𝒞' then ⟨c, h⟩ else c₀
          have hcard_le : F_cov.card ≤ N_col := by
            have h1 : (F_cov.card : ℝ) ≤ 3 * Real.exp ((200 - a₀) * D_band) + 2 :=
              (Nat.cast_le.mpr Finset.card_image_le).trans
                (r15ColTileCover_card_le (by linarith only [ha₀_lo]) hDb_pos.le _)
            exact Nat.le_floor h1
          refine ⟨F_cov, hcard_le, fun x' hx' hT_eq_sub => ?_⟩
          have hTx_in : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯' := hT_in' x hx
          have hTx'_in : r15TileIdx F k_s β a₀ D_band θ x' ∈ 𝒯' := hT_in' x' hx'
          have hT_eq : r15TileIdx F k_s β a₀ D_band θ x' = r15TileIdx F k_s β a₀ D_band θ x := by
            dsimp only [T_map] at hT_eq_sub; simp only [hTx_in, hTx'_in, ↓reduceDIte] at hT_eq_sub
            exact congrArg Subtype.val hT_eq_sub
          have hmid' := r15_midline_spec_and_range hD hB0 hB_step hB_avoid hdet_step hCB6 hCT2 hL2 ha hd_nn hd_le hρ
            hβ_pos hβ_small ha₀_2ρ ha₀_hi hW1 hGD htri_all hDb_big hx'.1.1 hx'.1.2.1 hx'.2
          have hC'_in_cov : r15ColLabelOf SD SL β a₀ D_band θ x' ∈ r15ColTileCover a₀ D_band (r15TileIdx F k_s β a₀ D_band θ x) := by
            rw [← hT_eq]; exact hmid'.2.2.2
          exact Finset.mem_image.mpr ⟨r15ColLabelOf SD SL β a₀ D_band θ x', hC'_in_cov, rfl⟩
        have hN_pos : 0 < (N_col : ℝ) := by
          have : 1 ≤ N_col := Nat.le_floor (by push_cast; linarith only [Real.exp_pos ((200 - a₀) * D_band)])
          exact Nat.cast_pos.mpr (by omega)
        have hN_le : (N_col : ℝ) ≤ 4 * Real.exp ((200 - a₀) * D_band) := by
          have h1 : (N_col : ℝ) ≤ 3 * Real.exp ((200 - a₀) * D_band) + 2 := Nat.floor_le (by positivity)
          have h2 : (2 : ℝ) ≤ Real.exp ((200 - a₀) * D_band) := by
            have := Real.add_one_le_exp ((200 - a₀) * D_band)
            nlinarith only [this, ha₀_hi, hDb12]
          linarith only [h1, h2]
        calc condFinEnt (μ_θ.map (fun x => (T_map x, C_map x)))
            ≤ Real.log (N_col : ℝ) := hle_logN
          _ ≤ Real.log (4 * Real.exp ((200 - a₀) * D_band)) := Real.log_le_log hN_pos hN_le
          _ = (200 - a₀) * D_band + Real.log 4 := by
              rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
      -- Step C: Split `H_{μ_θ}(C_map | (R_map, T_map))` over `j ∈ Ico 8 J`
      have hH_RT_ge : ∑ j ∈ Finset.Ico 8 J,
            (let S_jθ := r15TagJSlice SL β Sel D_band j θ
             if 0 < (SL.ν S_jθ).toReal then
               ((SL.ν S_jθ).toReal / (SL.ν S_θ).toReal) *
                 (condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P
                   (θ.nP0 a₀ D_band j) (θ.nP1 D_band j - θ.nP0 a₀ D_band j) S_jθ) -
                   Real.log 165 - Real.log 43)
             else 0) ≤
          condFinEnt (μ_θ.map (fun x => ((R_map x, T_map x), C_map x))) := by
        let j_of : LiftState Torus → ℕ := fun x => Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_band / 8))
        have hslice_eq : ∀ j ∈ Finset.Ico 8 J, S_θ ∩ j_of ⁻¹' {j} = r15TagJSlice SL β Sel D_band j θ := fun j hj => by
          ext x; constructor
          · rintro ⟨hxS, hjx⟩; exact ⟨⟨hxS.1.1, hxS.1.2.1, hjx⟩, hxS.2⟩
          · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨⟨h1, h2, h3 ▸ hj⟩, h4⟩, h3⟩
        have hstepC := condFinEnt_pair_ge_sum_Ico SL.ν hSθ_m hθ_pos J hJ8
          (j_of := j_of) (R2 := fun x => (R_map x).2) (T_map := T_map) (C_map := C_map)
          (measurable_valleyPHeightGroup SL D_band) (measurable_snd.comp hR_meas) hT_meas hC_meas
          (fun x hx => (Finset.mem_Ico.mp hx.1.2.2).2)
          (fun j => condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P
            (θ.nP0 a₀ D_band j) (θ.nP1 D_band j - θ.nP0 a₀ D_band j) (r15TagJSlice SL β Sel D_band j θ)) -
            Real.log 165 - Real.log 43)
          (fun j hj hjpos => by
            rw [hslice_eq j hj] at hjpos ⊢
            set S_jθ := r15TagJSlice SL β Sel D_band j θ
            have hge := r15_tag_j_col_condEnt_ge hD hBm hGDm hB0 hB_step hB_avoid hdet_step
              hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hβ_arm ha₀_lo ha₀_hi hW1 hGD htri_all hDb_big j θ hjpos
              𝒯' 𝒞' (fun x hx => hT_in' x ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.2 ▸ hj⟩, hx.2⟩)
              (fun x hx => hC_in' x ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.2 ▸ hj⟩, hx.2⟩) t₀ c₀
            have hmap_eq : ((SL.ν S_jθ)⁻¹ • SL.ν.restrict S_jθ).map (fun x => (((R_map x).2, T_map x), C_map x)) =
                ((SL.ν S_jθ)⁻¹ • SL.ν.restrict S_jθ).map
                  (fun x => (((dyadicFloor (θ.nP0 a₀ D_band j) (signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2))).1,
                    (signedAxisCoord F k_s θ.s_P (x.1 (valleyPDate (SL.H x) x.2.2))).2), T_map x), C_map x)) := by
              have hSjθ_m : MeasurableSet S_jθ := measurableSet_r15TagJSlice SL β hSel_m D_band j θ
              have hae : ∀ᵐ x ∂((SL.ν S_jθ)⁻¹ • SL.ν.restrict S_jθ), x ∈ S_jθ := by
                rw [ae_iff]; change ((SL.ν S_jθ)⁻¹ • SL.ν.restrict S_jθ) S_jθᶜ = 0
                rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSjθ_m.compl, compl_inter_self, measure_empty, mul_zero]
              exact Measure.map_congr (hae.mono fun x hx => by dsimp only [R_map, r15RowLabelOf]; rw [hx.1.2.2])
            rwa [hmap_eq])
        rw [hμθ_def]
        refine le_trans ?_ hstepC
        refine le_of_eq (Finset.sum_congr rfl fun j hj => ?_)
        dsimp only; rw [hslice_eq j hj]
      -- Step D: Combine Steps A, B, C and `r15Tag_nP1_sub_nP0_ge`!
      have hmass_split : (SL.ν S_θ).toReal = ∑ j ∈ Finset.Ico 8 J, (SL.ν (r15TagJSlice SL β Sel D_band j θ)).toReal := by
        rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top SL.ν _),
          ← measure_biUnion_finset (f := fun j => r15TagJSlice SL β Sel D_band j θ)
            (fun j₁ _ j₂ _ hne => disjoint_left.mpr fun x h1 h2 => hne (h1.1.2.2.symm.trans h2.1.2.2))
            (fun j _ => measurableSet_r15TagJSlice SL β hSel_m D_band j θ)]
        congr 2; ext x
        simp only [S_θ, r15TagSlice, r15BandSlice, r15TagJSlice, r15BandJSlice, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
        exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨_, h3, ⟨h1, h2, rfl⟩, h4⟩,
          fun ⟨j, hj, ⟨h1, h2, h3⟩, h4⟩ => ⟨⟨h1, h2, h3 ▸ hj⟩, h4⟩⟩
      rw [hsum_I_eq]
      have hdiff_le : (SL.ν S_θ).toReal *
          (condFinEnt (μ_θ.map (fun x => (T_map x, C_map x))) -
            condFinEnt (μ_θ.map (fun x => ((R_map x, T_map x), C_map x)))) ≤
          (SL.ν S_θ).toReal * ((200 - a₀) * D_band + Real.log 4) -
            (SL.ν S_θ).toReal * ∑ j ∈ Finset.Ico 8 J,
              (let S_jθ := r15TagJSlice SL β Sel D_band j θ
               if 0 < (SL.ν S_jθ).toReal then
                 ((SL.ν S_jθ).toReal / (SL.ν S_θ).toReal) *
                   (condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P
                     (θ.nP0 a₀ D_band j) (θ.nP1 D_band j - θ.nP0 a₀ D_band j) S_jθ) -
                     Real.log 165 - Real.log 43)
               else 0) := by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (sub_le_sub hH_CT_le hH_RT_ge) hmθ_pos.le
      refine hdiff_le.trans ?_
      rw [hmass_split, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      dsimp only
      set S_jθ := r15TagJSlice SL β Sel D_band j θ
      by_cases hjpos : 0 < (SL.ν S_jθ).toReal
      · simp only [hjpos, ↓reduceIte]
        have hj_ne : S_jθ.Nonempty := by
          by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; rw [hem, measure_empty, ENNReal.toReal_zero] at hjpos; exact lt_irrefl 0 hjpos
        obtain ⟨xj, hxj⟩ := hj_ne
        have hBHat_nn : 0 ≤ θ.BHatP D_band j + a₀ * D_band := by
          have hB_nn : 0 ≤ SL.H xj (valleyPDate (SL.H xj) xj.2.2) :=
            (valley_H_Q_eq_and_nonneg_H_P SL hxj.1.1.1.1 (lt_of_le_of_lt bot_le hxj.1.1.1.2.1) hxj.1.1.1.2.2.1).2
          have hfl : (j : ℝ) * (D_band / 8) ≤ SL.H xj (valleyPDate (SL.H xj) xj.2.2) := by
            have := Nat.floor_le (div_nonneg hB_nn (by positivity : (0 : ℝ) ≤ D_band / 8))
            rw [hxj.1.2.2] at this; exact (le_div_iff₀ (by positivity)).mp this
          have ha_nn : 0 ≤ (θ.a_bin : ℝ) := by
            have ha_eq : Int.floor ((SL.H xj (valleyPDate (SL.H xj) xj.2.2) - (j : ℝ) * (D_band / 8)) * D_band) = θ.a_bin := by
              have := congrArg R15Tag.a_bin hxj.2; dsimp only [r15TagOf] at this
              rwa [hxj.1.2.1, hxj.1.2.2] at this
            exact_mod_cast (ha_eq ▸ Int.floor_nonneg.mpr (mul_nonneg (by linarith only [hfl]) hDb_pos.le))
          unfold R15Tag.BHatP R15Tag.aHat; positivity
        have hn_gap := (r15Tag_nP1_sub_nP0_ge ha₀_hi hDb_pos hBHat_nn).2
        have hcancel : (SL.ν S_θ).toReal * ((SL.ν S_jθ).toReal / (SL.ν S_θ).toReal *
            (condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P
              (θ.nP0 a₀ D_band j) (θ.nP1 D_band j - θ.nP0 a₀ D_band j) S_jθ) - Real.log 165 - Real.log 43)) =
            (SL.ν S_jθ).toReal * (condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P
              (θ.nP0 a₀ D_band j) (θ.nP1 D_band j - θ.nP0 a₀ D_band j) S_jθ) - Real.log 165 - Real.log 43) := by
          have : (SL.ν S_θ).toReal * ((SL.ν S_jθ).toReal / (SL.ν S_θ).toReal) = (SL.ν S_jθ).toReal :=
            mul_div_cancel₀ _ hmθ_pos.ne'
          rw [← mul_assoc, this]
        rw [← hmass_split, hcancel]
        nlinarith only [hn_gap, hjpos]
      · simp only [hjpos, ↓reduceIte]
        have h0 : (SL.ν S_jθ).toReal = 0 := le_antisymm (not_lt.mp hjpos) ENNReal.toReal_nonneg
        rw [h0]; simp
  -- Step E: Swap sums over `θ ∈ Θ` and `j ∈ Ico 8 J` and apply `r14_higherPeak_entropy_bound`!
  let a_env : ℕ → ℕ := fun j => Nat.floor ((j : ℝ) * (D_band / 8) / Real.log 2)
  let c_env : ℕ → ℕ := fun j => Nat.ceil ((((j : ℝ) + 1) * (D_band / 8) + 200 * D_band) / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
  have ha_le_c : ∀ j, a_env j ≤ c_env j := fun j =>
    (Nat.floor_le_ceil _).trans (Nat.ceil_mono (div_le_div_of_nonneg_right (by nlinarith only [hDb_pos]) hlog2.le))
  have hc_sep : ∀ j, c_env j ≤ a_env (j + 2000) := fun j => by
    have h1 : (c_env j : ℝ) < (((j : ℝ) + 1) * (D_band / 8) + 200 * D_band) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by positivity) hlog2.le)
    have h2 : (((j + 2000 : ℕ) : ℝ) * (D_band / 8)) / Real.log 2 - 1 < (a_env (j + 2000) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hgap : ((((j : ℝ) + 1) * (D_band / 8) + 200 * D_band) / Real.log 2 + 1) ≤
        ((((j + 2000 : ℕ) : ℝ) * (D_band / 8)) / Real.log 2 - 1) := by
      have hdiv_ge : (2 : ℝ) ≤ (399 / 8 : ℝ) * D_band / Real.log 2 := by
        rw [le_div_iff₀ hlog2]; nlinarith only [hlog2_lt1, hDb12]
      have hrew : (((j + 2000 : ℕ) : ℝ) * (D_band / 8)) / Real.log 2 - 1 -
          ((((j : ℝ) + 1) * (D_band / 8) + 200 * D_band) / Real.log 2 + 1) =
          (399 / 8 : ℝ) * D_band / Real.log 2 - 2 := by
        push_cast; ring
      linarith only [hrew, hdiv_ge]
    exact_mod_cast (show (c_env j : ℝ) ≤ (a_env (j + 2000) : ℝ) by linarith only [h1, h2, hgap])
  let n0_cl : ℕ → R15Tag → ℕ := fun j θ => max (a_env j) (min (c_env j) (θ.nP0 a₀ D_band j))
  let n1_cl : ℕ → R15Tag → ℕ := fun j θ => max (n0_cl j θ) (min (c_env j) (θ.nP1 D_band j))
  have hn_in : ∀ j θ, a_env j ≤ n0_cl j θ ∧ n0_cl j θ ≤ n1_cl j θ ∧ n1_cl j θ ≤ c_env j := fun j θ =>
    ⟨le_max_left _ _, le_max_left _ _, max_le (max_le (ha_le_c j) (min_le_left _ _)) (min_le_left _ _)⟩
  have hn_eq_on_hit : ∀ j θ, (r15TagJSlice SL β Sel D_band j θ).Nonempty →
      n0_cl j θ = θ.nP0 a₀ D_band j ∧ n1_cl j θ = θ.nP1 D_band j := fun j θ ⟨x, hx⟩ => by
    have hB_nn : 0 ≤ SL.H x (valleyPDate (SL.H x) x.2.2) :=
      (valley_H_Q_eq_and_nonneg_H_P SL hx.1.1.1.1 (lt_of_le_of_lt bot_le hx.1.1.1.2.1) hx.1.1.1.2.2.1).2
    have hfl : (j : ℝ) * (D_band / 8) ≤ SL.H x (valleyPDate (SL.H x) x.2.2) := by
      have := Nat.floor_le (div_nonneg hB_nn (by positivity : (0 : ℝ) ≤ D_band / 8))
      rw [hx.1.2.2] at this; exact (le_div_iff₀ (by positivity)).mp this
    have hfl_lt : SL.H x (valleyPDate (SL.H x) x.2.2) < ((j : ℝ) + 1) * (D_band / 8) := by
      have := Nat.lt_floor_add_one (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_band / 8))
      rw [hx.1.2.2] at this; exact (div_lt_iff₀ (by positivity)).mp this
    have ha_eq : Int.floor ((SL.H x (valleyPDate (SL.H x) x.2.2) - (j : ℝ) * (D_band / 8)) * D_band) = θ.a_bin := by
      have := congrArg R15Tag.a_bin hx.2; dsimp only [r15TagOf] at this; rwa [hx.1.2.1, hx.1.2.2] at this
    have ha_lo : 0 ≤ θ.aHat D_band := by
      unfold R15Tag.aHat; exact div_nonneg (by exact_mod_cast (ha_eq ▸ Int.floor_nonneg.mpr (mul_nonneg (by linarith only [hfl]) hDb_pos.le))) hDb_pos.le
    have ha_hi : θ.aHat D_band ≤ D_band / 8 := by
      unfold R15Tag.aHat; rw [div_le_iff₀ hDb_pos]
      have h1 := Int.floor_le ((SL.H x (valleyPDate (SL.H x) x.2.2) - (j : ℝ) * (D_band / 8)) * D_band)
      rw [ha_eq] at h1; nlinarith only [h1, hfl_lt, hDb_pos]
    have ha_le_0 : a_env j ≤ θ.nP0 a₀ D_band j :=
      (Nat.floor_le_ceil _).trans (Nat.ceil_mono (div_le_div_of_nonneg_right
        (by unfold R15Tag.BHatP; nlinarith only [ha_lo, ha₀_lo, hDb_pos]) hlog2.le))
    have h0_le_1 : θ.nP0 a₀ D_band j ≤ θ.nP1 D_band j :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by nlinarith only [ha₀_hi, hDb_pos]) hlog2.le)
    have h1_le_c : θ.nP1 D_band j ≤ c_env j :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by unfold R15Tag.BHatP; linarith only [ha_hi]) hlog2.le)
    dsimp only [n0_cl, n1_cl]
    rw [min_eq_right (h0_le_1.trans h1_le_c), max_eq_right ha_le_0, min_eq_right h1_le_c, max_eq_right h0_le_1]
    exact ⟨rfl, rfl⟩
  have hSel_R14 : ∀ j ∈ Finset.Ico 8 J, IsR14BandSelection SL D D_band j (r15BandJSlice SL Sel D_band j) := fun j _ => by
    refine ⟨measurableSet_r15BandJSlice SL hSel_m D_band j, fun x hx => ?_⟩
    have hb_fin : valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := hx.1.1.2.2.1.ne
    have h100_le : 100 ≤ (valleySmallerRise (SL.H x) x.2.2).toReal := by
      have h1 := ENNReal.toReal_mono hb_fin hx.1.1.2.1.le
      rw [ENNReal.toReal_ofReal (by linarith only [le_max_right D 100])] at h1
      linarith only [h1, le_max_right D 100]
    have hDb_sp := dyadicBand_spec (by linarith only [h100_le])
    rw [hx.2.1] at hDb_sp
    have hB_nn : 0 ≤ SL.H x (valleyPDate (SL.H x) x.2.2) :=
      (valley_H_Q_eq_and_nonneg_H_P SL hx.1.1.1 (lt_of_le_of_lt bot_le hx.1.1.2.1) hx.1.1.2.2.1).2
    refine ⟨hx.1.1.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left D 100)) hx.1.1.2.1, ?_, ?_, ?_, ?_,
      hx.1.1.2.2.2.2.2.2.2.2⟩
    · rw [← ENNReal.ofReal_toReal hb_fin]; exact ENNReal.ofReal_le_ofReal hDb_sp.2.1
    · rw [← ENNReal.ofReal_toReal hb_fin]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hDb_sp.2.2.1
    · have := Nat.floor_le (div_nonneg hB_nn (by positivity : (0 : ℝ) ≤ D_band / 8))
      rw [hx.2.2] at this; exact (le_div_iff₀ (by positivity)).mp this
    · have := Nat.lt_floor_add_one (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_band / 8))
      rw [hx.2.2] at this; push_cast; exact (div_lt_iff₀ (by positivity)).mp this
  have hr14 := r14_higherPeak_entropy_bound SD SL (by linarith only [hD]) (by linarith only [hDb12])
    Θ hΘ_spec.2.1 le_rfl J a_env c_env ha_le_c hc_sep n0_cl n1_cl hn_in
    (fun j => r15BandJSlice SL Sel D_band j) hSel_R14 (r15TagOf SL β)
    (fun θ _ => (measurable_r15TagOf SL β) (measurableSet_singleton θ))
    R15Tag.sh_P R15Tag.s_P
    (fun j _ θ _ x hx => by
      have hsh : (F.sec k_s).sheet (x.1 (valleyPDate (SL.H x) x.2.2)) = θ.sh_P := congrArg R15Tag.sh_P hx.2
      simpa [liftShiftZ] using hsh)
  dsimp only at hr14
  have hr14' : ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ,
        (if 0 < (SL.ν (r15TagJSlice SL β Sel D_band j θ)).toReal then
          (SL.ν (r15TagJSlice SL β Sel D_band j θ)).toReal *
            (((n1_cl j θ - n0_cl j θ : ℕ) : ℝ) * Real.log 2 -
              condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P
                (n0_cl j θ) (n1_cl j θ - n0_cl j θ) (r15TagJSlice SL β Sel D_band j θ)))
        else 0) ≤
      8 * (2000 * ((8 * C_tot / D_band) * (1 + Real.log D_band) + C_tot / (Real.exp 1 * D_band)) +
          8 * C_tot / (Real.exp 1 * D_band)) +
        (∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ, (SL.ν (r15TagJSlice SL β Sel D_band j θ)).toReal) *
          (1 + Real.log (Θ.card : ℝ)) := hr14
  have hMtot_eq : ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ, (SL.ν (r15TagJSlice SL β Sel D_band j θ)).toReal = m_D := by
    have hinner : ∀ j ∈ Finset.Ico 8 J,
        ∑ θ ∈ Θ, (SL.ν (r15TagJSlice SL β Sel D_band j θ)).toReal = (SL.ν (r15BandJSlice SL Sel D_band j)).toReal := fun j _ => by
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top SL.ν _),
        ← measure_biUnion_finset (f := r15TagJSlice SL β Sel D_band j)
          (fun θ₁ _ θ₂ _ hne => disjoint_left.mpr fun x h1 h2 => hne (h1.2.symm.trans h2.2))
          (fun θ _ => measurableSet_r15TagJSlice SL β hSel_m D_band j θ)]
      congr 2; ext x
      simp only [r15TagJSlice, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun hx => ⟨r15TagOf SL β x, hΘ_spec.1 x hx.1 hx.2.1, hx, rfl⟩⟩
    rw [Finset.sum_congr rfl hinner, ← ENNReal.toReal_sum (fun _ _ => measure_ne_top SL.ν _),
      ← measure_biUnion_finset (f := r15BandJSlice SL Sel D_band)
        (fun j₁ _ j₂ _ hne => disjoint_left.mpr fun x h1 h2 => hne (h1.2.2.symm.trans h2.2.2))
        (fun j _ => measurableSet_r15BandJSlice SL hSel_m D_band j)]
    congr 2; ext x
    simp only [r15BandJSlice, r15BandSlice, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨j, hj, h1, h2, h3⟩ => ⟨h1, h2, h3 ▸ hj⟩, fun ⟨h1, h2, h3⟩ => ⟨_, h3, h1, h2, rfl⟩⟩
  rw [hMtot_eq] at hr14'
  calc ∑ θ ∈ Θ, ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ, _
      ≤ ∑ θ ∈ Θ, ∑ j ∈ Finset.Ico 8 J,
          (let S_jθ := r15TagJSlice SL β Sel D_band j θ
           if 0 < (SL.ν S_jθ).toReal then
             (SL.ν S_jθ).toReal *
               (((θ.nP1 D_band j - θ.nP0 a₀ D_band j : ℕ) : ℝ) * Real.log 2 -
                 condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P
                   (θ.nP0 a₀ D_band j) (θ.nP1 D_band j - θ.nP0 a₀ D_band j) S_jθ)) +
             (SL.ν S_jθ).toReal * (Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43)
           else 0) := Finset.sum_le_sum hθ_bound
    _ = (∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ,
          if 0 < (SL.ν (r15TagJSlice SL β Sel D_band j θ)).toReal then
            (SL.ν (r15TagJSlice SL β Sel D_band j θ)).toReal *
              (((n1_cl j θ - n0_cl j θ : ℕ) : ℝ) * Real.log 2 -
                condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) θ.s_P
                  (n0_cl j θ) (n1_cl j θ - n0_cl j θ) (r15TagJSlice SL β Sel D_band j θ)))
          else 0) +
        (∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ, (SL.ν (r15TagJSlice SL β Sel D_band j θ)).toReal) *
          (Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun θ _ => ?_
        by_cases hjpos : 0 < (SL.ν (r15TagJSlice SL β Sel D_band j θ)).toReal
        · simp only [hjpos, ↓reduceIte]
          have hne : (r15TagJSlice SL β Sel D_band j θ).Nonempty := by
            by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; rw [hem, measure_empty, ENNReal.toReal_zero] at hjpos; exact lt_irrefl 0 hjpos
          obtain ⟨h0, h1⟩ := hn_eq_on_hit j θ hne
          rw [h0, h1]
        · simp only [hjpos, ↓reduceIte]
          have h0 : (SL.ν (r15TagJSlice SL β Sel D_band j θ)).toReal = 0 := le_antisymm (not_lt.mp hjpos) ENNReal.toReal_nonneg
          rw [h0, zero_mul, zero_add]
    _ ≤ (8 * (2000 * ((8 * C_tot / D_band) * (1 + Real.log D_band) + C_tot / (Real.exp 1 * D_band)) +
          8 * C_tot / (Real.exp 1 * D_band)) + m_D * (1 + Real.log (Θ.card : ℝ))) +
        m_D * (Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) := by
        rw [hMtot_eq]; exact add_le_add hr14' le_rfl
    _ = 8 * (2000 * ((8 * C_tot / D_band) * (1 + Real.log D_band) + C_tot / (Real.exp 1 * D_band)) +
          8 * C_tot / (Real.exp 1 * D_band)) +
        m_D * (1 + Real.log (Θ.card : ℝ) + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) := by
        ring

end

end SmallParameterStandardMap.TwoPeak.R18
