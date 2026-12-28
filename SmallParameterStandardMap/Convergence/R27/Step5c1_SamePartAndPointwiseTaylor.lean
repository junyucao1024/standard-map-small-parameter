module

public import SmallParameterStandardMap.Convergence.R27.Step5b_TranslatedSampling

@[expose] public section

/-!
# R27 Step 5c1 (`R25` Part 3): Simultaneous Good Pairs `(V)` & Pointwise Taylor Neighborhoods

First half of `Step5c` (without importing `SmallParameterStandardMap.Defs`):
1. `TranslatedGridSampling.tendsto_prob_all_samePart_and_goodPair`: probability `→ 1` as `δ → 0`
   that ALL shifted rows/columns stay in the same parts as `(r, b)` AND ALL `A × B` intersections
   satisfy any null-avoiding measurable predicate `GoodPair` (e.g., `(V)` + regularity).
2. `measurable_Γ_R`: joint measurability of `C.Γ_R` on `α × ℝ`.
3. `exists_eta_taylor_of_hasPartDerivsAt`: deterministic pointwise Taylor neighborhood lemma from
   `R25PartSystem.HasPartDerivsAt` + holomorphy of `C.Φ_C` and `Φ_dot_C`.
-/

namespace SmallParameterStandardMap.R27.Step5

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3 SmallParameterStandardMap.R27.Step4

/-! ## 1. Simultaneous same-part membership & null-avoiding good pairs (`(V)`) -/

/-- For any measurable `GoodPair` with full measure under `P_H ⊗ₘ (κ₁ ×ₖ κ₂)`, the probability
under `S.μ_samp δ` that ALL shifted rows/columns stay in the same parts as `(r, b)` AND ALL
`A × B` intersections lie in `GoodPair` tends to `1` as `δ → 0` (`R25` Part 3, L69–70). -/
theorem TranslatedGridSampling.tendsto_prob_all_samePart_and_goodPair
    {H Ω_uv α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace Ω_uv]
    [MeasurableSpace α₁] [MeasurableSpace α₂]
    {P_H : Measure H} [IsProbabilityMeasure P_H]
    {ν_uv : Measure Ω_uv} [IsProbabilityMeasure ν_uv]
    {κ₁ : Kernel H (ℝ × α₁)} [IsMarkovKernel κ₁]
    {κ₂ : Kernel H (ℝ × α₂)} [IsMarkovKernel κ₂]
    {Part₁ : ℕ → Set (H × (ℝ × α₁))} (hPart₁ : ∀ p, MeasurableSet (Part₁ p))
    (hdisj₁ : ∀ {p₁ p₂}, p₁ ≠ p₂ → Disjoint (Part₁ p₁) (Part₁ p₂))
    (hexh₁ : ∀ᵐ h ∂P_H, ∀ᵐ r ∂(κ₁ h), ∃ p, (h, r) ∈ Part₁ p)
    {Part₂ : ℕ → Set (H × (ℝ × α₂))} (hPart₂ : ∀ p, MeasurableSet (Part₂ p))
    (hdisj₂ : ∀ {p₁ p₂}, p₁ ≠ p₂ → Disjoint (Part₂ p₁) (Part₂ p₂))
    (hexh₂ : ∀ᵐ h ∂P_H, ∀ᵐ b ∂(κ₂ h), ∃ p, (h, b) ∈ Part₂ p)
    {A B : ℕ} [NeZero A] [NeZero B] {u : Ω_uv → Fin A → ℝ} {v : Ω_uv → Fin B → ℝ}
    (S : TranslatedGridSampling P_H ν_uv κ₁ κ₂ Part₁ Part₂ u v)
    {GoodPair : Set (H × (ℝ × α₁) × (ℝ × α₂))} (hGP_m : MeasurableSet GoodPair)
    (hGP_ae : ∀ᵐ h ∂P_H, ∀ᵐ rb ∂((κ₁ h).prod (κ₂ h)), (h, rb) ∈ GoodPair) :
    let p₁ := partIdxOfDisjoint Part₁
    let p₂ := partIdxOfDisjoint Part₂
    let GoodAll : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B) :=
      { w | ((w.1.1, w.2.1) ∈ Part₁ (p₁ (w.1.1, w.2.1)) ∧
          (w.1.1, w.2.2.1) ∈ Part₂ (p₂ (w.1.1, w.2.2.1))) ∧
        (∀ i : Fin A, (w.1.1, w.2.2.2.1 i) ∈ Part₁ (p₁ (w.1.1, w.2.1))) ∧
        (∀ j : Fin B, (w.1.1, w.2.2.2.2 j) ∈ Part₂ (p₂ (w.1.1, w.2.2.1))) ∧
        (∀ (i : Fin A) (j : Fin B), (w.1.1, (w.2.2.2.1 i, w.2.2.2.2 j)) ∈ GoodPair) }
    Tendsto (fun δ => (S.μ_samp δ GoodAllᶜ).toReal) (𝓝 0) (𝓝 0) := by
  dsimp only
  let p₁ := partIdxOfDisjoint Part₁
  let p₂ := partIdxOfDisjoint Part₂
  have hp₁_m : Measurable p₁ := measurable_partIdxOfDisjoint hPart₁
  have hp₂_m : Measurable p₂ := measurable_partIdxOfDisjoint hPart₂
  let BadPairIdx : Set ((H × Ω_uv) × (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂))) :=
    { z | (z.1.1, (z.2.1.1.2, z.2.1.2)) ∉ Part₁ z.2.1.1.1 ∨
          (z.1.1, (z.2.2.1.2, z.2.2.2)) ∉ Part₂ z.2.2.1.1 ∨
          (z.1.1, ((z.2.1.1.2, z.2.1.2), (z.2.2.1.2, z.2.2.2))) ∉ GoodPair }
  have hBad_m : MeasurableSet BadPairIdx := by
    have h1 : MeasurableSet { z : (H × Ω_uv) × (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂)) |
        (z.1.1, (z.2.1.1.2, z.2.1.2)) ∈ Part₁ z.2.1.1.1 } := by
      have heq : { z : (H × Ω_uv) × (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂)) |
          (z.1.1, (z.2.1.1.2, z.2.1.2)) ∈ Part₁ z.2.1.1.1 } =
          ⋃ q : ℕ, { z | z.2.1.1.1 = q } ∩ { z | (z.1.1, (z.2.1.1.2, z.2.1.2)) ∈ Part₁ q } := by
        ext z; simp
      rw [heq]
      exact MeasurableSet.iUnion fun q =>
        (measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
          (measurable_const (a := q))).inter
        (((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp (measurable_fst.comp measurable_snd)))) (hPart₁ q))
    have h2 : MeasurableSet { z : (H × Ω_uv) × (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂)) |
        (z.1.1, (z.2.2.1.2, z.2.2.2)) ∈ Part₂ z.2.2.1.1 } := by
      have heq : { z : (H × Ω_uv) × (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂)) |
          (z.1.1, (z.2.2.1.2, z.2.2.2)) ∈ Part₂ z.2.2.1.1 } =
          ⋃ q : ℕ, { z | z.2.2.1.1 = q } ∩ { z | (z.1.1, (z.2.2.1.2, z.2.2.2)) ∈ Part₂ q } := by
        ext z; simp
      rw [heq]
      exact MeasurableSet.iUnion fun q =>
        (measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
          (measurable_const (a := q))).inter
        (((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))) (hPart₂ q))
    have h3 : MeasurableSet { z : (H × Ω_uv) × (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂)) |
        (z.1.1, ((z.2.1.1.2, z.2.1.2), (z.2.2.1.2, z.2.2.2))) ∈ GoodPair } :=
      ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
         ((measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))) hGP_m
    exact h1.compl.union (h2.compl.union h3.compl)
  let κ₁₂ : Kernel (H × Ω_uv) ((ℝ × α₁) × (ℝ × α₂)) := (κ₁ ×ₖ κ₂).comap Prod.fst measurable_fst
  let μ_base := (P_H.prod ν_uv) ⊗ₘ κ₁₂
  let projO : ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) →
      (H × Ω_uv) × (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂)) := fun z =>
    (z.1, (((p₁ (z.1.1, z.2.1), z.2.1.1), z.2.1.2),
      ((p₂ (z.1.1, z.2.2), z.2.2.1), z.2.2.2)))
  have hprojO_m : Measurable projO :=
    measurable_fst.prodMk
      ((((hp₁_m.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).prodMk
        (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
      (((hp₂_m.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have horig_zero : (μ_base.map projO) BadPairIdx = 0 := by
    rw [Measure.map_apply hprojO_m hBad_m, Measure.compProd_apply (hprojO_m hBad_m),
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (hprojO_m hBad_m))]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hexh₁,
      Measure.quasiMeasurePreserving_fst.ae hexh₂,
      Measure.quasiMeasurePreserving_fst.ae hGP_ae] with ⟨h, ω⟩ h1 h2 hgp
    rw [Kernel.comap_apply, Kernel.prod_apply]
    change ((κ₁ h).prod (κ₂ h)) { rb | projO ((h, ω), rb) ∈ BadPairIdx } = 0
    have hae_ok : ∀ᵐ rb ∂((κ₁ h).prod (κ₂ h)), projO ((h, ω), rb) ∉ BadPairIdx := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
        Measure.quasiMeasurePreserving_snd.ae h2, hgp] with rb ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hgp_rb
      simp only [BadPairIdx, projO, Set.mem_ofPred_eq, not_or, not_not]
      exact ⟨by rw [show p₁ (h, rb.1) = q₁ from partIdxOfDisjoint_eq hdisj₁ hq₁]; exact hq₁,
        by rw [show p₂ (h, rb.2) = q₂ from partIdxOfDisjoint_eq hdisj₂ hq₂]; exact hq₂,
        hgp_rb⟩
    simpa [not_not] using ae_iff.mp hae_ok
  let GoodAll : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B) :=
    { w | ((w.1.1, w.2.1) ∈ Part₁ (p₁ (w.1.1, w.2.1)) ∧
        (w.1.1, w.2.2.1) ∈ Part₂ (p₂ (w.1.1, w.2.2.1))) ∧
      (∀ i : Fin A, (w.1.1, w.2.2.2.1 i) ∈ Part₁ (p₁ (w.1.1, w.2.1))) ∧
      (∀ j : Fin B, (w.1.1, w.2.2.2.2 j) ∈ Part₂ (p₂ (w.1.1, w.2.2.1))) ∧
      (∀ (i : Fin A) (j : Fin B), (w.1.1, (w.2.2.2.1 i, w.2.2.2.2 j)) ∈ GoodPair) }
  have horig_base_null : ∀ δ,
      S.μ_samp δ { w | (w.1.1, w.2.1) ∉ Part₁ (p₁ (w.1.1, w.2.1)) ∨
        (w.1.1, w.2.2.1) ∉ Part₂ (p₂ (w.1.1, w.2.2.1)) } = 0 := by
    intro δ
    let projB : ShiftedGridSpace H Ω_uv α₁ α₂ A B → (H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂)) :=
      fun w => (w.1, (w.2.1, w.2.2.1))
    have hprojB_m : Measurable projB :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have hsub : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        (w.1.1, w.2.1) ∉ Part₁ (p₁ (w.1.1, w.2.1)) ∨
        (w.1.1, w.2.2.1) ∉ Part₂ (p₂ (w.1.1, w.2.2.1)) } ⊆ projB ⁻¹' (projO ⁻¹' BadPairIdx) := by
      rintro w (h | h) <;> simp [projO, projB, BadPairIdx, h]
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply hprojB_m (hprojO_m hBad_m), S.base_marginal δ,
      ← Measure.map_apply hprojO_m hBad_m]
    exact horig_zero
  let projS : Fin A → Fin B → ShiftedGridSpace H Ω_uv α₁ α₂ A B →
      (H × Ω_uv) × (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂)) := fun i j w =>
    (w.1, (((p₁ (w.1.1, w.2.1), (w.2.2.2.1 i).1), (w.2.2.2.1 i).2),
      ((p₂ (w.1.1, w.2.2.1), (w.2.2.2.2 j).1), (w.2.2.2.2 j).2)))
  have hprojS_m : ∀ i j, Measurable (projS i j) := fun i j => by
    have hh : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.1.1) :=
      measurable_fst.comp measurable_fst
    have hri : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.2.2.2.1 i) :=
      (measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hbj : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.2.2.2.2 j) :=
      (measurable_pi_apply j).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact measurable_fst.prodMk
      ((((hp₁_m.comp (hh.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_fst.comp hri)).prodMk (measurable_snd.comp hri)).prodMk
      (((hp₂_m.comp (hh.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
        (measurable_fst.comp hbj)).prodMk (measurable_snd.comp hbj)))
  have hle_tv : ∀ δ : ℝ, (S.μ_samp δ GoodAllᶜ).toReal ≤ ((A * B : ℕ) : ℝ) * S.tvErr δ := by
    intro δ
    have := S.prob_samp δ
    let BadBase : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B) :=
      { w | (w.1.1, w.2.1) ∉ Part₁ (p₁ (w.1.1, w.2.1)) ∨
        (w.1.1, w.2.2.1) ∉ Part₂ (p₂ (w.1.1, w.2.2.1)) }
    have hcov : GoodAllᶜ ⊆ BadBase ∪ ⋃ ij ∈ (Finset.univ : Finset (Fin A × Fin B)),
        projS ij.1 ij.2 ⁻¹' BadPairIdx := by
      intro w hw
      by_cases hb : w ∈ BadBase
      · exact Or.inl hb
      · right
        simp only [BadBase, Set.mem_ofPred_eq, not_or, not_not] at hb
        simp only [GoodAll, Set.mem_compl_iff, Set.mem_ofPred_eq, hb, true_and,
          not_and_or, not_forall] at hw
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_preimage, projS,
          BadPairIdx, Set.mem_ofPred_eq]
        rcases hw with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨i, j, hij⟩
        · exact ⟨(i, (0 : Fin B)), Or.inl hi⟩
        · exact ⟨((0 : Fin A), j), Or.inr (Or.inl hj)⟩
        · exact ⟨(i, j), Or.inr (Or.inr hij)⟩
    have hmeas_le : S.μ_samp δ GoodAllᶜ ≤
        ∑ ij : Fin A × Fin B, S.μ_samp δ (projS ij.1 ij.2 ⁻¹' BadPairIdx) := by
      calc S.μ_samp δ GoodAllᶜ
          ≤ S.μ_samp δ (BadBase ∪ ⋃ ij ∈ (Finset.univ : Finset (Fin A × Fin B)),
              projS ij.1 ij.2 ⁻¹' BadPairIdx) := measure_mono hcov
        _ ≤ S.μ_samp δ BadBase + S.μ_samp δ (⋃ ij ∈ (Finset.univ : Finset (Fin A × Fin B)),
              projS ij.1 ij.2 ⁻¹' BadPairIdx) := measure_union_le _ _
        _ = S.μ_samp δ (⋃ ij ∈ (Finset.univ : Finset (Fin A × Fin B)),
              projS ij.1 ij.2 ⁻¹' BadPairIdx) := by rw [horig_base_null δ, zero_add]
        _ ≤ ∑ ij : Fin A × Fin B, S.μ_samp δ (projS ij.1 ij.2 ⁻¹' BadPairIdx) :=
            measure_biUnion_finset_le _ _
    have htoReal_le : (S.μ_samp δ GoodAllᶜ).toReal ≤
        ∑ ij : Fin A × Fin B, (S.μ_samp δ (projS ij.1 ij.2 ⁻¹' BadPairIdx)).toReal := by
      calc (S.μ_samp δ GoodAllᶜ).toReal
          ≤ (∑ ij : Fin A × Fin B, S.μ_samp δ (projS ij.1 ij.2 ⁻¹' BadPairIdx)).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun ij _ => measure_ne_top _ _) hmeas_le
        _ = ∑ ij : Fin A × Fin B, (S.μ_samp δ (projS ij.1 ij.2 ⁻¹' BadPairIdx)).toReal :=
            ENNReal.toReal_sum fun ij _ => measure_ne_top _ _
    calc (S.μ_samp δ GoodAllᶜ).toReal
        ≤ ∑ ij : Fin A × Fin B, (S.μ_samp δ (projS ij.1 ij.2 ⁻¹' BadPairIdx)).toReal := htoReal_le
      _ ≤ ∑ _ij : Fin A × Fin B, S.tvErr δ := by
          refine Finset.sum_le_sum fun ij _ => ?_
          have htv := S.tv_bound δ ij.1 ij.2 BadPairIdx hBad_m
          dsimp only at htv
          change |((S.μ_samp δ).map (projS ij.1 ij.2) BadPairIdx).toReal -
            ((μ_base.map projO) BadPairIdx).toReal| ≤ S.tvErr δ at htv
          rw [Measure.map_apply (hprojS_m ij.1 ij.2) hBad_m, horig_zero, ENNReal.toReal_zero,
            sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at htv
          exact htv
      _ = ((A * B : ℕ) : ℝ) * S.tvErr δ := by
          simp [Finset.sum_const, Fintype.card_prod, nsmul_eq_mul]
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) hle_tv ?_
  simpa using S.tendsto_tvErr.const_mul ((A * B : ℕ) : ℝ)

/-! ## 2. Deterministic pointwise Taylor bound from `HasPartDerivsAt` -/

lemma measurable_Γ_R {R : ℝ} {α : Type*} [MeasurableSpace α] (C : R25ChartSystem R α) :
    Measurable (fun p : α × ℝ => C.Γ_R p.1 p.2) :=
  (Complex.continuous_re.measurable.comp ((measurable_pi_apply 0).comp C.meas_Φ_C_Icc)).prodMk
    (Complex.continuous_re.measurable.comp ((measurable_pi_apply 1).comp C.meas_Φ_C_Icc))

/-- Deterministic pointwise Taylor neighborhood lemma: at any `(h, r) ∈ P.Part p` with
`P.HasPartDerivsAt h r` and interior evaluation point `t ∈ Ioo (-R) R`, for every `ε > 0` there
exists `η > 0` such that all same-part shifts with `|δ| < η` and `|u_val|, |v_val| ≤ M_uv`
satisfy the `o(δ)` Taylor bounds for `k_scale`, `Γ_R`, and `o(1)` bounds for `Y_R` and `jet`. -/
lemma exists_eta_taylor_of_hasPartDerivsAt
    {H α : Type*} [MeasurableSpace H] [MeasurableSpace α]
    {R : ℝ} {C : R25ChartSystem R α} {a b : H → ℝ}
    (P : R25PartSystem H R α C a b) {h : H} {r : ℝ × α} {p : ℕ}
    (hr_part : (h, r) ∈ P.Part p) (hr_der : P.HasPartDerivsAt h r)
    {t : ℝ} (ht : t ∈ Ioo (-R) R) (M_uv : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (δ u_val v_val : ℝ) (r' : ℝ × α),
      (h, r') ∈ P.Part p → r'.1 = r.1 + δ * u_val → |u_val| ≤ M_uv → |v_val| ≤ M_uv → |δ| < η →
      t + δ * v_val ∈ Icc (-R) R ∧
      |C.k_scale r'.2 - C.k_scale r.2 - P.k_dot (h, r) * (δ * u_val)| ≤ ε * |δ| ∧
      ‖C.Γ_R r'.2 (t + δ * v_val) - C.Γ_R r.2 t -
        ((δ * u_val) • P.Γ_dot (h, r) t + (δ * v_val) • C.Y_R r.2 t)‖ ≤ ε * |δ| ∧
      ‖C.Y_R r'.2 (t + δ * v_val) - C.Y_R r.2 t‖ ≤ ε ∧
      ‖C.jet r'.2 - C.jet r.2‖ ≤ ε := by
  have hr_mem := P.part_mem hr_part
  have hgm : r.2 ∈ C.GoodMark := hr_mem.1
  have hk_eq : C.chartIdx r.2 = P.chart_part p := hr_mem.2.2
  set k := P.chart_part p
  set r_k := C.r_chart k
  have hrk_pos : 0 < r_k := C.r_chart_pos k
  set M1 : ℝ := max M_uv 0 + 1
  have hM1_pos : 0 < M1 := by positivity
  set ε₁ : ℝ := ε / (3 * M1)
  have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨Φ_dot_C, hΦd_holo, _, hΦd_re, _, hTay⟩ := hr_der p hr_part
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hTay ε₁ hε₁_pos
  have ht_Icc : t ∈ Icc (-R) R := ⟨ht.1.le, ht.2.le⟩
  have ht_abs : |t| < R := abs_lt.mpr ht
  have ht_box2 : (t : ℂ) ∈ openComplexBox R (r_k / 2) := by
    simp only [openComplexBox, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨by linarith, by linarith⟩
  have ht_box1 : (t : ℂ) ∈ openComplexBox R r_k := by
    simp only [openComplexBox, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨by linarith, hrk_pos⟩
  have hΦ_holo : DifferentiableOn ℂ (C.Φ_C r.2) (openComplexBox R r_k) := by
    simpa [hk_eq] using C.Φ_holo r.2 hgm
  have hopen1 : IsOpen (openComplexBox R r_k) := isOpen_openComplexBox R r_k
  have hopen2 : IsOpen (openComplexBox R (r_k / 2)) := isOpen_openComplexBox R (r_k / 2)
  have hΦd_cont : ContinuousAt Φ_dot_C (t : ℂ) :=
    (hΦd_holo.differentiableAt (hopen2.mem_nhds ht_box2)).continuousAt
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hΦd_cont.tendsto ε₁ hε₁_pos)
  have hΦ_deriv : HasDerivAt (C.Φ_C r.2) (deriv (C.Φ_C r.2) (t : ℂ)) (t : ℂ) :=
    (hΦ_holo.differentiableAt (hopen1.mem_nhds ht_box1)).hasDerivAt
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ :=
    Metric.eventually_nhds_iff.mp (hΦ_deriv.isLittleO.bound hε₁_pos)
  have hdΦ_holo : DifferentiableOn ℂ (deriv (C.Φ_C r.2)) (openComplexBox R r_k) :=
    hΦ_holo.deriv hopen1
  have hdΦ_cont : ContinuousAt (deriv (C.Φ_C r.2)) (t : ℂ) :=
    (hdΦ_holo.differentiableAt (hopen1.mem_nhds ht_box1)).continuousAt
  obtain ⟨δ₄, hδ₄_pos, hδ₄⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hdΦ_cont.tendsto (ε / 3) (by positivity))
  have hdΦd_holo : DifferentiableOn ℂ (deriv Φ_dot_C) (openComplexBox R (r_k / 2)) :=
    hΦd_holo.deriv hopen2
  have hdΦd_cont : ContinuousAt (deriv Φ_dot_C) (t : ℂ) :=
    (hdΦd_holo.differentiableAt (hopen2.mem_nhds ht_box2)).continuousAt
  obtain ⟨δ₅, hδ₅_pos, hδ₅⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hdΦd_cont.tendsto 1 zero_lt_one)
  set D_bd : ℝ := ‖deriv Φ_dot_C (t : ℂ)‖ + 1
  have hD_bd_pos : 0 < D_bd := by positivity
  have hmargin_pos : 0 < min (t - (-R)) (R - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  set K_p : ℝ := P.lip_part p
  have hKp_nn : 0 ≤ K_p := P.lip_part_nonneg p
  set η_raw : ℝ := min (min δ₁ (min δ₂ δ₃))
    (min (min δ₄ δ₅) (min (min (t - (-R)) (R - t)) (min (ε / (3 * D_bd)) (ε / (K_p + 1)))))
  have hη_raw_pos : 0 < η_raw := by
    refine lt_min (lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos))
      (lt_min (lt_min hδ₄_pos hδ₅_pos) (lt_min hmargin_pos (lt_min (div_pos hε (by positivity))
        (div_pos hε (by positivity)))))
  refine ⟨min (η_raw / M1) 1, lt_min (div_pos hη_raw_pos hM1_pos) zero_lt_one,
    fun δ u_val v_val r' hr'_part hr'_pos hu_bd hv_bd hδ_lt => ?_⟩
  have hδ_lt1 : |δ| < 1 := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  have hδM : |δ| * M1 < η_raw := by
    have hlt := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    calc |δ| * M1 < (η_raw / M1) * M1 := mul_lt_mul_of_pos_right hlt hM1_pos
      _ = η_raw := div_mul_cancel₀ _ hM1_pos.ne'
  have hΔs_le : |δ * u_val| ≤ |δ| * M1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_bd.trans (by linarith [le_max_left M_uv 0])) (abs_nonneg _)
  have hΔt_le : |δ * v_val| ≤ |δ| * M1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_bd.trans (by linarith [le_max_left M_uv 0])) (abs_nonneg _)
  have hΔs_lt : |δ * u_val| < η_raw := lt_of_le_of_lt hΔs_le hδM
  have hΔt_lt : |δ * v_val| < η_raw := lt_of_le_of_lt hΔt_le hδM
  have hr'_sub : r'.1 - r.1 = δ * u_val := by linarith
  have ht'_Icc : t + δ * v_val ∈ Icc (-R) R := by
    have hm : |δ * v_val| < min (t - (-R)) (R - t) :=
      lt_of_lt_of_le hΔt_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h1 : |δ * v_val| < t - (-R) := lt_of_lt_of_le hm (min_le_left _ _)
    have h2 : |δ * v_val| < R - t := lt_of_lt_of_le hm (min_le_right _ _)
    rcases abs_lt.mp h1 with ⟨_, _⟩; rcases abs_lt.mp h2 with ⟨_, _⟩
    exact ⟨by linarith, by linarith⟩
  have hwt'_box3 : ((t + δ * v_val : ℝ) : ℂ) ∈ complexBox R (r_k / 3) := by
    simp only [complexBox, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨(abs_le.mpr ht'_Icc).trans (by linarith), by positivity⟩
  have hΔs_δ₁ : |r'.1 - r.1| < δ₁ := by
    rw [hr'_sub]; exact lt_of_lt_of_le hΔs_lt ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hk_tay, hΦ_tay, hdΦ_tay⟩ := hδ₁ r' hr'_part hΔs_δ₁
  have hgm' : r'.2 ∈ C.GoodMark := (P.part_mem hr'_part).1
  have hdist_t : dist ((t + δ * v_val : ℝ) : ℂ) (t : ℂ) = |δ * v_val| := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; ring_nf
  refine ⟨ht'_Icc, ?_, ?_, ?_, ?_⟩
  · rw [hr'_sub] at hk_tay
    calc |C.k_scale r'.2 - C.k_scale r.2 - P.k_dot (h, r) * (δ * u_val)|
        ≤ ε₁ * |δ * u_val| := hk_tay
      _ ≤ ε₁ * (|δ| * M1) := mul_le_mul_of_nonneg_left hΔs_le hε₁_pos.le
      _ = (ε / 3) * |δ| := by dsimp only [ε₁]; field_simp
      _ ≤ ε * |δ| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · have hcomp_bd : ∀ m : Fin 5,
        |(C.Φ_C r'.2 ((t + δ * v_val : ℝ) : ℂ) m).re - (C.Φ_C r.2 (t : ℂ) m).re -
          ((δ * u_val) * (Φ_dot_C (t : ℂ) m).re + (δ * v_val) * (deriv (C.Φ_C r.2) (t : ℂ) m).re)| ≤
          ε * |δ| := by
      intro m
      set wt : ℂ := (t : ℂ)
      set wt' : ℂ := ((t + δ * v_val : ℝ) : ℂ)
      have hterm1 : |((C.Φ_C r'.2 wt' - C.Φ_C r.2 wt' - ((δ * u_val : ℝ) : ℂ) • Φ_dot_C wt') m).re| ≤
          ε₁ * |δ * u_val| := by
        have h1 := hΦ_tay wt' hwt'_box3; rw [hr'_sub] at h1
        calc _ ≤ ‖(C.Φ_C r'.2 wt' - C.Φ_C r.2 wt' - ((δ * u_val : ℝ) : ℂ) • Φ_dot_C wt') m‖ :=
              Complex.abs_re_le_norm _
          _ ≤ ‖C.Φ_C r'.2 wt' - C.Φ_C r.2 wt' - ((δ * u_val : ℝ) : ℂ) • Φ_dot_C wt'‖ :=
              norm_le_pi_norm _ m
          _ ≤ ε₁ * |δ * u_val| := h1
      have hterm2 : |(δ * u_val) * ((Φ_dot_C wt' - Φ_dot_C wt) m).re| ≤ ε₁ * |δ * u_val| := by
        have hlt2 : dist wt' wt < δ₂ := by
          rw [hdist_t]; exact lt_of_lt_of_le hΔt_lt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have h2 : ‖Φ_dot_C wt' - Φ_dot_C wt‖ < ε₁ := by simpa [dist_eq_norm] using hδ₂ hlt2
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ m).trans h2.le)) (abs_nonneg _)
      have hterm3 : |((C.Φ_C r.2 wt' - C.Φ_C r.2 wt - ((δ * v_val : ℝ) : ℂ) • deriv (C.Φ_C r.2) wt) m).re| ≤
          ε₁ * |δ * v_val| := by
        have hlt3 : dist wt' wt < δ₃ := by
          rw [hdist_t]; exact lt_of_lt_of_le hΔt_lt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have h3 := hδ₃ hlt3
        have hsub_w : wt' - wt = ((δ * v_val : ℝ) : ℂ) := by
          dsimp only [wt', wt]; push_cast; ring
        have h3' : ‖C.Φ_C r.2 wt' - C.Φ_C r.2 wt - ((δ * v_val : ℝ) : ℂ) • deriv (C.Φ_C r.2) wt‖ ≤
            ε₁ * |δ * v_val| := by
          simpa [ContinuousLinearMap.smulRight_apply, hsub_w, Complex.norm_real, Real.norm_eq_abs]
            using h3
        calc _ ≤ ‖(C.Φ_C r.2 wt' - C.Φ_C r.2 wt - ((δ * v_val : ℝ) : ℂ) • deriv (C.Φ_C r.2) wt) m‖ :=
              Complex.abs_re_le_norm _
          _ ≤ ‖C.Φ_C r.2 wt' - C.Φ_C r.2 wt - ((δ * v_val : ℝ) : ℂ) • deriv (C.Φ_C r.2) wt‖ :=
              norm_le_pi_norm _ m
          _ ≤ ε₁ * |δ * v_val| := h3'
      have hsplit : (C.Φ_C r'.2 wt' m).re - (C.Φ_C r.2 wt m).re -
            ((δ * u_val) * (Φ_dot_C wt m).re + (δ * v_val) * (deriv (C.Φ_C r.2) wt m).re) =
          ((C.Φ_C r'.2 wt' - C.Φ_C r.2 wt' - ((δ * u_val : ℝ) : ℂ) • Φ_dot_C wt') m).re +
          (δ * u_val) * ((Φ_dot_C wt' - Φ_dot_C wt) m).re +
          ((C.Φ_C r.2 wt' - C.Φ_C r.2 wt - ((δ * v_val : ℝ) : ℂ) • deriv (C.Φ_C r.2) wt) m).re := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      rw [hsplit]
      calc _ ≤ |((C.Φ_C r'.2 wt' - C.Φ_C r.2 wt' - ((δ * u_val : ℝ) : ℂ) • Φ_dot_C wt') m).re| +
            |(δ * u_val) * ((Φ_dot_C wt' - Φ_dot_C wt) m).re| +
            |((C.Φ_C r.2 wt' - C.Φ_C r.2 wt - ((δ * v_val : ℝ) : ℂ) • deriv (C.Φ_C r.2) wt) m).re| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ ε₁ * |δ * u_val| + ε₁ * |δ * u_val| + ε₁ * |δ * v_val| :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
        _ ≤ ε₁ * (|δ| * M1) + ε₁ * (|δ| * M1) + ε₁ * (|δ| * M1) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hΔs_le hε₁_pos.le)
              (mul_le_mul_of_nonneg_left hΔs_le hε₁_pos.le))
              (mul_le_mul_of_nonneg_left hΔt_le hε₁_pos.le)
        _ = ε * |δ| := by dsimp only [ε₁]; field_simp; ring
    rw [C.Γ_R_eq hgm' ht'_Icc, C.Γ_R_eq hgm ht_Icc, C.Y_R_eq hgm ht_Icc]
    have hΓdot_eq : P.Γ_dot (h, r) t = ((Φ_dot_C (t : ℂ) 0).re, (Φ_dot_C (t : ℂ) 1).re) := by
      simp only [R25PartSystem.Γ_dot, hΦd_re t ht_Icc]
    rw [hΓdot_eq, Prod.norm_def]
    exact max_le
      (by simpa [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Real.norm_eq_abs] using hcomp_bd 0)
      (by simpa [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs] using hcomp_bd 1)
  · have hvel_bd : ∀ m : Fin 5,
        |(deriv (C.Φ_C r'.2) ((t + δ * v_val : ℝ) : ℂ) m).re - (deriv (C.Φ_C r.2) (t : ℂ) m).re| ≤ ε := by
      intro m
      set wt : ℂ := (t : ℂ)
      set wt' : ℂ := ((t + δ * v_val : ℝ) : ℂ)
      have hterm1 : |((deriv (C.Φ_C r'.2) wt' - deriv (C.Φ_C r.2) wt' -
          ((δ * u_val : ℝ) : ℂ) • deriv Φ_dot_C wt') m).re| ≤ ε / 3 := by
        have h1 := hdΦ_tay wt' hwt'_box3; rw [hr'_sub] at h1
        calc _ ≤ ‖deriv (C.Φ_C r'.2) wt' - deriv (C.Φ_C r.2) wt' -
              ((δ * u_val : ℝ) : ℂ) • deriv Φ_dot_C wt'‖ :=
              (Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ m)
          _ ≤ ε₁ * |δ * u_val| := h1
          _ ≤ ε₁ * (|δ| * M1) := mul_le_mul_of_nonneg_left hΔs_le hε₁_pos.le
          _ ≤ ε₁ * (1 * M1) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hδ_lt1.le hM1_pos.le) hε₁_pos.le
          _ = ε / 3 := by dsimp only [ε₁]; field_simp
      have hterm2 : |(δ * u_val) * (deriv Φ_dot_C wt' m).re| ≤ ε / 3 := by
        have hlt5 : dist wt' wt < δ₅ := by
          rw [hdist_t]; exact lt_of_lt_of_le hΔt_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
        have h5 : ‖deriv Φ_dot_C wt' - deriv Φ_dot_C wt‖ < 1 := by simpa [dist_eq_norm] using hδ₅ hlt5
        have hnorm_le : ‖deriv Φ_dot_C wt'‖ ≤ D_bd := by
          calc ‖deriv Φ_dot_C wt'‖ = ‖deriv Φ_dot_C wt + (deriv Φ_dot_C wt' - deriv Φ_dot_C wt)‖ := by abel_nf
            _ ≤ ‖deriv Φ_dot_C wt‖ + ‖deriv Φ_dot_C wt' - deriv Φ_dot_C wt‖ := norm_add_le _ _
            _ ≤ D_bd := by linarith
        have hΔs_D : |δ * u_val| ≤ ε / (3 * D_bd) :=
          (lt_of_lt_of_le hΔs_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))).le
        rw [abs_mul]
        calc |δ * u_val| * |(deriv Φ_dot_C wt' m).re|
            ≤ (ε / (3 * D_bd)) * D_bd := mul_le_mul hΔs_D
              ((Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ m).trans hnorm_le))
              (abs_nonneg _) (by positivity)
          _ = ε / 3 := by field_simp
      have hterm3 : |((deriv (C.Φ_C r.2) wt' - deriv (C.Φ_C r.2) wt) m).re| ≤ ε / 3 := by
        have hlt4 : dist wt' wt < δ₄ := by
          rw [hdist_t]; exact lt_of_lt_of_le hΔt_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        have h4 : ‖deriv (C.Φ_C r.2) wt' - deriv (C.Φ_C r.2) wt‖ < ε / 3 := by
          simpa [dist_eq_norm] using hδ₄ hlt4
        exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ m).trans h4.le)
      have hsplit : (deriv (C.Φ_C r'.2) wt' m).re - (deriv (C.Φ_C r.2) wt m).re =
          ((deriv (C.Φ_C r'.2) wt' - deriv (C.Φ_C r.2) wt' -
            ((δ * u_val : ℝ) : ℂ) • deriv Φ_dot_C wt') m).re +
          (δ * u_val) * (deriv Φ_dot_C wt' m).re +
          ((deriv (C.Φ_C r.2) wt' - deriv (C.Φ_C r.2) wt) m).re := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      rw [hsplit]
      calc _ ≤ |((deriv (C.Φ_C r'.2) wt' - deriv (C.Φ_C r.2) wt' -
              ((δ * u_val : ℝ) : ℂ) • deriv Φ_dot_C wt') m).re| +
            |(δ * u_val) * (deriv Φ_dot_C wt' m).re| +
            |((deriv (C.Φ_C r.2) wt' - deriv (C.Φ_C r.2) wt) m).re| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = ε := by ring
    rw [C.Y_R_eq hgm' ht'_Icc, C.Y_R_eq hgm ht_Icc, Prod.norm_def]
    exact max_le
      (by simpa [Prod.fst_sub, Real.norm_eq_abs] using hvel_bd 0)
      (by simpa [Prod.snd_sub, Real.norm_eq_abs] using hvel_bd 1)
  · have hΔs_K : |δ * u_val| ≤ ε / (K_p + 1) :=
      (lt_of_lt_of_le hΔs_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))).le
    calc ‖C.jet r'.2 - C.jet r.2‖
        ≤ K_p * |r'.1 - r.1| := P.part_jet_lip hr_part hr'_part
      _ = K_p * |δ * u_val| := by rw [hr'_sub]
      _ ≤ (K_p + 1) * (ε / (K_p + 1)) := mul_le_mul (by linarith) hΔs_K (abs_nonneg _) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

end SmallParameterStandardMap.R27.Step5
