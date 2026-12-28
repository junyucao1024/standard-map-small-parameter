module

public import SmallParameterStandardMap.Convergence.R27.Step5c1_SamePartAndPointwiseTaylor

@[expose] public section

/-!
# R27 Step 5c (`R25` Part 3 Final): Simultaneous First-Order Taylor Increments `(T)`

Completes `R25` Part 3 (`R25` L69–70, L154) and packages the exact translated-grid Taylor
increment theorem (`R26` eq. `(T)`) without importing `SmallParameterStandardMap.Defs`:
- `TranslatedGridSampling.tendsto_prob_taylor_increments`: via iterated dominated convergence over
  the base disintegration `(P_H.prod ν_uv) ⊗ₘ (κ₁ ×ₖ κ₂)`, proves that for every `ε > 0`, as
  `δ → 0`, with probability tending to `1` all `A × B` shifted rows and unit-speed columns
  simultaneously satisfy `(T)` for `(k_scale, Γ_R)` plus `o(1)` bounds on `(Y_R, jet)`.
-/

namespace SmallParameterStandardMap.R27.Step5

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3 SmallParameterStandardMap.R27.Step4

/-- **Main `R25` Part 3 Taylor Increment Theorem (`tendsto_prob_taylor_increments`, `R25` L69–70,
`R26` eq. `(T)`)**: Under `S : TranslatedGridSampling`, for every `ε > 0`, with probability tending
to `1` as `δ → 0`, ALL `A × B` shifted rows and unit-speed columns satisfy the simultaneous first-
order Taylor expansions `(T)` for `(k_scale, Γ_R)` plus `o(1)` bounds on `(Y_R, jet)`. -/
theorem TranslatedGridSampling.tendsto_prob_taylor_increments
    {H Ω_uv α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace Ω_uv]
    [MeasurableSpace α₁] [MeasurableSpace α₂] {R : ℝ}
    {P_H : Measure H} [IsProbabilityMeasure P_H]
    {ν_uv : Measure Ω_uv} [IsProbabilityMeasure ν_uv]
    {κ₁ : Kernel H (ℝ × α₁)} [IsMarkovKernel κ₁]
    {κ₂ : Kernel H (ℝ × α₂)} [IsMarkovKernel κ₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂)
    {a₁ b₁ a₂ b₂ : H → ℝ}
    (P_row : R25PartSystem H R α₁ C₁ a₁ b₁) (P_col : R25PartSystem H R α₂ C₂ a₂ b₂)
    (hiv : ∀ᵐ h ∂P_H, -R ≤ a₁ h ∧ a₁ h < b₁ h ∧ b₁ h ≤ R ∧ -R ≤ a₂ h ∧ a₂ h < b₂ h ∧ b₂ h ≤ R)
    (hrow_exh : ∀ᵐ h ∂P_H, ∀ᵐ r ∂(κ₁ h), ∃ p, (h, r) ∈ P_row.Part p)
    (hcol_exh : ∀ᵐ h ∂P_H, ∀ᵐ b ∂(κ₂ h), ∃ p, (h, b) ∈ P_col.Part p)
    (hrow_der : ∀ᵐ h ∂P_H, ∀ᵐ r ∂(κ₁ h), P_row.HasPartDerivsAt h r)
    (hcol_der : ∀ᵐ h ∂P_H, ∀ᵐ b ∂(κ₂ h), P_col.HasPartDerivsAt h b)
    (hcol_speed : ∀ᵐ h ∂P_H, ∀ᵐ b ∂(κ₂ h),
      P_col.k_dot (h, b) = 0 ∧ ∀ x ∈ Icc (-R) R, P_col.Γ_dot (h, b) x = C₂.Y_R b.2 x)
    {A B : ℕ} [NeZero A] [NeZero B] {u : Ω_uv → Fin A → ℝ} {v : Ω_uv → Fin B → ℝ}
    (hu_m : Measurable u) (hv_m : Measurable v)
    {M_uv : ℝ} (hu_bd : ∀ ω i, |u ω i| ≤ M_uv) (hv_bd : ∀ ω j, |v ω j| ≤ M_uv)
    (S : TranslatedGridSampling P_H ν_uv κ₁ κ₂ P_row.Part P_col.Part u v)
    {ε : ℝ} (hε : 0 < ε) :
    let GoodT : ℝ → Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B) := fun δ =>
      { w | ∀ (i : Fin A) (j : Fin B),
        |C₁.k_scale (w.2.2.2.1 i).2 - C₁.k_scale w.2.1.2 -
          P_row.k_dot (w.1.1, w.2.1) * (δ * u w.1.2 i)| ≤ ε * |δ| ∧
        ‖C₁.Γ_R (w.2.2.2.1 i).2 (w.2.2.1.1 + δ * v w.1.2 j) - C₁.Γ_R w.2.1.2 w.2.2.1.1 -
          ((δ * u w.1.2 i) • P_row.Γ_dot (w.1.1, w.2.1) w.2.2.1.1 +
            (δ * v w.1.2 j) • C₁.Y_R w.2.1.2 w.2.2.1.1)‖ ≤ ε * |δ| ∧
        ‖C₁.Y_R (w.2.2.2.1 i).2 (w.2.2.1.1 + δ * v w.1.2 j) -
          C₁.Y_R w.2.1.2 w.2.2.1.1‖ ≤ ε ∧
        ‖C₁.jet (w.2.2.2.1 i).2 - C₁.jet w.2.1.2‖ ≤ ε ∧
        |C₂.k_scale (w.2.2.2.2 j).2 - C₂.k_scale w.2.2.1.2| ≤ ε * |δ| ∧
        ‖C₂.Γ_R (w.2.2.2.2 j).2 (w.2.1.1 + δ * u w.1.2 i) - C₂.Γ_R w.2.2.1.2 w.2.1.1 -
          (δ * (u w.1.2 i + v w.1.2 j)) • C₂.Y_R w.2.2.1.2 w.2.1.1‖ ≤ ε * |δ| ∧
        ‖C₂.Y_R (w.2.2.2.2 j).2 (w.2.1.1 + δ * u w.1.2 i) -
          C₂.Y_R w.2.2.1.2 w.2.1.1‖ ≤ ε ∧
        ‖C₂.jet (w.2.2.2.2 j).2 - C₂.jet w.2.2.1.2‖ ≤ ε }
    Tendsto (fun δ => (S.μ_samp δ (GoodT δ)ᶜ).toReal) (𝓝 0) (𝓝 0) := by
  dsimp only
  let p₁ := partIdxOfDisjoint P_row.Part
  let p₂ := partIdxOfDisjoint P_col.Part
  have hp₁_m : Measurable p₁ := measurable_partIdxOfDisjoint P_row.meas_part
  have hp₂_m : Measurable p₂ := measurable_partIdxOfDisjoint P_col.meas_part
  let SamePart : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B) :=
    { w | ((w.1.1, w.2.1) ∈ P_row.Part (p₁ (w.1.1, w.2.1)) ∧
        (w.1.1, w.2.2.1) ∈ P_col.Part (p₂ (w.1.1, w.2.2.1))) ∧
      (∀ i : Fin A, (w.1.1, w.2.2.2.1 i) ∈ P_row.Part (p₁ (w.1.1, w.2.1))) ∧
      (∀ j : Fin B, (w.1.1, w.2.2.2.2 j) ∈ P_col.Part (p₂ (w.1.1, w.2.2.1))) ∧
      (∀ (i : Fin A) (j : Fin B), (w.1.1, (w.2.2.2.1 i, w.2.2.2.2 j)) ∈ Set.univ) }
  have hSame_tend : Tendsto (fun δ => (S.μ_samp δ SamePartᶜ).toReal) (𝓝 0) (𝓝 0) :=
    S.tendsto_prob_all_samePart_and_goodPair P_row.meas_part P_row.disjoint_part hrow_exh
      P_col.meas_part P_col.disjoint_part hcol_exh MeasurableSet.univ
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial)
  let PosExact : ℝ → Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B) := fun δ =>
    { w | (∀ i : Fin A, (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i) ∧
          (∀ j : Fin B, (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j) }
  let GoodT : ℝ → Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B) := fun δ =>
    { w | ∀ (i : Fin A) (j : Fin B),
      |C₁.k_scale (w.2.2.2.1 i).2 - C₁.k_scale w.2.1.2 -
        P_row.k_dot (w.1.1, w.2.1) * (δ * u w.1.2 i)| ≤ ε * |δ| ∧
      ‖C₁.Γ_R (w.2.2.2.1 i).2 (w.2.2.1.1 + δ * v w.1.2 j) - C₁.Γ_R w.2.1.2 w.2.2.1.1 -
        ((δ * u w.1.2 i) • P_row.Γ_dot (w.1.1, w.2.1) w.2.2.1.1 +
          (δ * v w.1.2 j) • C₁.Y_R w.2.1.2 w.2.2.1.1)‖ ≤ ε * |δ| ∧
      ‖C₁.Y_R (w.2.2.2.1 i).2 (w.2.2.1.1 + δ * v w.1.2 j) -
        C₁.Y_R w.2.1.2 w.2.2.1.1‖ ≤ ε ∧
      ‖C₁.jet (w.2.2.2.1 i).2 - C₁.jet w.2.1.2‖ ≤ ε ∧
      |C₂.k_scale (w.2.2.2.2 j).2 - C₂.k_scale w.2.2.1.2| ≤ ε * |δ| ∧
      ‖C₂.Γ_R (w.2.2.2.2 j).2 (w.2.1.1 + δ * u w.1.2 i) - C₂.Γ_R w.2.2.1.2 w.2.1.1 -
        (δ * (u w.1.2 i + v w.1.2 j)) • C₂.Y_R w.2.2.1.2 w.2.1.1‖ ≤ ε * |δ| ∧
      ‖C₂.Y_R (w.2.2.2.2 j).2 (w.2.1.1 + δ * u w.1.2 i) -
        C₂.Y_R w.2.2.1.2 w.2.1.1‖ ≤ ε ∧
      ‖C₂.jet (w.2.2.2.2 j).2 - C₂.jet w.2.2.1.2‖ ≤ ε }
  have hh : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.1.1) :=
    measurable_fst.comp measurable_fst
  have hr : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.2.1) :=
    measurable_fst.comp measurable_snd
  have hb : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hro : ∀ i, Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.2.2.2.1 i) :=
    fun i => (measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hbo : ∀ j, Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.2.2.2.2 j) :=
    fun j => (measurable_pi_apply j).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hui : ∀ i, Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => u w.1.2 i) :=
    fun i => (measurable_pi_apply i).comp (hu_m.comp (measurable_snd.comp measurable_fst))
  have hvj : ∀ j, Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => v w.1.2 j) :=
    fun j => (measurable_pi_apply j).comp (hv_m.comp (measurable_snd.comp measurable_fst))
  have hSame_m : MeasurableSet SamePart := by
    have hmem₁ : ∀ {f : ShiftedGridSpace H Ω_uv α₁ α₂ A B → ℝ × α₁}, Measurable f →
        MeasurableSet { w | (w.1.1, f w) ∈ P_row.Part (p₁ (w.1.1, w.2.1)) } := fun {f} hf => by
      have heq : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          (w.1.1, f w) ∈ P_row.Part (p₁ (w.1.1, w.2.1)) } =
          ⋃ q : ℕ, { w | p₁ (w.1.1, w.2.1) = q } ∩ { w | (w.1.1, f w) ∈ P_row.Part q } := by
        ext w; simp
      rw [heq]; exact MeasurableSet.iUnion fun q =>
        (measurableSet_eq_fun (hp₁_m.comp (hh.prodMk hr)) (measurable_const (a := q))).inter
          ((hh.prodMk hf) (P_row.meas_part q))
    have hmem₂ : ∀ {f : ShiftedGridSpace H Ω_uv α₁ α₂ A B → ℝ × α₂}, Measurable f →
        MeasurableSet { w | (w.1.1, f w) ∈ P_col.Part (p₂ (w.1.1, w.2.2.1)) } := fun {f} hf => by
      have heq : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          (w.1.1, f w) ∈ P_col.Part (p₂ (w.1.1, w.2.2.1)) } =
          ⋃ q : ℕ, { w | p₂ (w.1.1, w.2.2.1) = q } ∩ { w | (w.1.1, f w) ∈ P_col.Part q } := by
        ext w; simp
      rw [heq]; exact MeasurableSet.iUnion fun q =>
        (measurableSet_eq_fun (hp₂_m.comp (hh.prodMk hb)) (measurable_const (a := q))).inter
          ((hh.prodMk hf) (P_col.meas_part q))
    have hiA : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        ∀ i : Fin A, (w.1.1, w.2.2.2.1 i) ∈ P_row.Part (p₁ (w.1.1, w.2.1)) } := by
      have heq : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          ∀ i : Fin A, (w.1.1, w.2.2.2.1 i) ∈ P_row.Part (p₁ (w.1.1, w.2.1)) } =
          ⋂ i : Fin A, { w | (w.1.1, w.2.2.2.1 i) ∈ P_row.Part (p₁ (w.1.1, w.2.1)) } := by ext w; simp
      rw [heq]; exact MeasurableSet.iInter fun i => hmem₁ (hro i)
    have hjB : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        ∀ j : Fin B, (w.1.1, w.2.2.2.2 j) ∈ P_col.Part (p₂ (w.1.1, w.2.2.1)) } := by
      have heq : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          ∀ j : Fin B, (w.1.1, w.2.2.2.2 j) ∈ P_col.Part (p₂ (w.1.1, w.2.2.1)) } =
          ⋂ j : Fin B, { w | (w.1.1, w.2.2.2.2 j) ∈ P_col.Part (p₂ (w.1.1, w.2.2.1)) } := by ext w; simp
      rw [heq]; exact MeasurableSet.iInter fun j => hmem₂ (hbo j)
    have hSame_eq : SamePart =
        ({ w | (w.1.1, w.2.1) ∈ P_row.Part (p₁ (w.1.1, w.2.1)) } ∩
         { w | (w.1.1, w.2.2.1) ∈ P_col.Part (p₂ (w.1.1, w.2.2.1)) }) ∩
        ({ w | ∀ i : Fin A, (w.1.1, w.2.2.2.1 i) ∈ P_row.Part (p₁ (w.1.1, w.2.1)) } ∩
         { w | ∀ j : Fin B, (w.1.1, w.2.2.2.2 j) ∈ P_col.Part (p₂ (w.1.1, w.2.2.1)) }) := by
      ext w; simp [SamePart]
    rw [hSame_eq]; exact ((hmem₁ hr).inter (hmem₂ hb)).inter (hiA.inter hjB)
  have hPos_m : ∀ δ, MeasurableSet (PosExact δ) := fun δ => by
    have h1 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        ∀ i : Fin A, (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i } := by
      have heq : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          ∀ i : Fin A, (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i } =
          ⋂ i : Fin A, { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i } := by ext w; simp
      rw [heq]; exact MeasurableSet.iInter fun i =>
        measurableSet_eq_fun (measurable_fst.comp (hro i))
          ((measurable_fst.comp hr).add (measurable_const.mul (hui i)))
    have h2 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        ∀ j : Fin B, (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j } := by
      have heq : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          ∀ j : Fin B, (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j } =
          ⋂ j : Fin B, { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j } := by ext w; simp
      rw [heq]; exact MeasurableSet.iInter fun j =>
        measurableSet_eq_fun (measurable_fst.comp (hbo j))
          ((measurable_fst.comp hb).add (measurable_const.mul (hvj j)))
    exact h1.inter h2
  have hGoodT_m : ∀ δ, MeasurableSet (GoodT δ) := fun δ => by
    have hΓ₁_m := measurable_Γ_R C₁
    have hΓ₂_m := measurable_Γ_R C₂
    have hΓd₁_m : Measurable (fun p : (H × (ℝ × α₁)) × ℝ => P_row.Γ_dot p.1 p.2) :=
      ((measurable_pi_apply 0).comp P_row.meas_Φ_dot_R).prodMk
        ((measurable_pi_apply 1).comp P_row.meas_Φ_dot_R)
    have heq : GoodT δ = ⋂ i : Fin A, ⋂ j : Fin B,
        ({ w | |C₁.k_scale (w.2.2.2.1 i).2 - C₁.k_scale w.2.1.2 -
            P_row.k_dot (w.1.1, w.2.1) * (δ * u w.1.2 i)| ≤ ε * |δ| } ∩
         { w | ‖C₁.Γ_R (w.2.2.2.1 i).2 (w.2.2.1.1 + δ * v w.1.2 j) - C₁.Γ_R w.2.1.2 w.2.2.1.1 -
            ((δ * u w.1.2 i) • P_row.Γ_dot (w.1.1, w.2.1) w.2.2.1.1 +
              (δ * v w.1.2 j) • C₁.Y_R w.2.1.2 w.2.2.1.1)‖ ≤ ε * |δ| } ∩
         { w | ‖C₁.Y_R (w.2.2.2.1 i).2 (w.2.2.1.1 + δ * v w.1.2 j) -
            C₁.Y_R w.2.1.2 w.2.2.1.1‖ ≤ ε } ∩
         { w | ‖C₁.jet (w.2.2.2.1 i).2 - C₁.jet w.2.1.2‖ ≤ ε } ∩
         { w | |C₂.k_scale (w.2.2.2.2 j).2 - C₂.k_scale w.2.2.1.2| ≤ ε * |δ| } ∩
         { w | ‖C₂.Γ_R (w.2.2.2.2 j).2 (w.2.1.1 + δ * u w.1.2 i) - C₂.Γ_R w.2.2.1.2 w.2.1.1 -
            (δ * (u w.1.2 i + v w.1.2 j)) • C₂.Y_R w.2.2.1.2 w.2.1.1‖ ≤ ε * |δ| } ∩
         { w | ‖C₂.Y_R (w.2.2.2.2 j).2 (w.2.1.1 + δ * u w.1.2 i) -
            C₂.Y_R w.2.2.1.2 w.2.1.1‖ ≤ ε } ∩
         { w | ‖C₂.jet (w.2.2.2.2 j).2 - C₂.jet w.2.2.1.2‖ ≤ ε }) := by
      ext w
      simp only [GoodT, Set.mem_ofPred_eq, mem_iInter, mem_inter_iff, and_assoc]
    rw [heq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    have hm1 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        |C₁.k_scale (w.2.2.2.1 i).2 - C₁.k_scale w.2.1.2 -
          P_row.k_dot (w.1.1, w.2.1) * (δ * u w.1.2 i)| ≤ ε * |δ| } :=
      measurableSet_le (continuous_abs.measurable.comp
        (((C₁.meas_k_scale.comp (measurable_snd.comp (hro i))).sub
          (C₁.meas_k_scale.comp (measurable_snd.comp hr))).sub
          ((P_row.meas_k_dot.comp (hh.prodMk hr)).mul (measurable_const.mul (hui i)))))
        measurable_const
    have hm2 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        ‖C₁.Γ_R (w.2.2.2.1 i).2 (w.2.2.1.1 + δ * v w.1.2 j) - C₁.Γ_R w.2.1.2 w.2.2.1.1 -
          ((δ * u w.1.2 i) • P_row.Γ_dot (w.1.1, w.2.1) w.2.2.1.1 +
            (δ * v w.1.2 j) • C₁.Y_R w.2.1.2 w.2.2.1.1)‖ ≤ ε * |δ| } :=
      measurableSet_le (continuous_norm.measurable.comp
        (((hΓ₁_m.comp ((measurable_snd.comp (hro i)).prodMk
          ((measurable_fst.comp hb).add (measurable_const.mul (hvj j))))).sub
          (hΓ₁_m.comp ((measurable_snd.comp hr).prodMk (measurable_fst.comp hb)))).sub
          (((measurable_const.mul (hui i)).smul
            (hΓd₁_m.comp ((hh.prodMk hr).prodMk (measurable_fst.comp hb)))).add
            ((measurable_const.mul (hvj j)).smul
              (C₁.measurable_Y_R.comp ((measurable_snd.comp hr).prodMk (measurable_fst.comp hb)))))))
        measurable_const
    have hm3 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        ‖C₁.Y_R (w.2.2.2.1 i).2 (w.2.2.1.1 + δ * v w.1.2 j) - C₁.Y_R w.2.1.2 w.2.2.1.1‖ ≤ ε } :=
      measurableSet_le (continuous_norm.measurable.comp
        ((C₁.measurable_Y_R.comp ((measurable_snd.comp (hro i)).prodMk
          ((measurable_fst.comp hb).add (measurable_const.mul (hvj j))))).sub
          (C₁.measurable_Y_R.comp ((measurable_snd.comp hr).prodMk (measurable_fst.comp hb)))))
        measurable_const
    have hm4 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        ‖C₁.jet (w.2.2.2.1 i).2 - C₁.jet w.2.1.2‖ ≤ ε } :=
      measurableSet_le (continuous_norm.measurable.comp
        ((C₁.meas_jet.comp (measurable_snd.comp (hro i))).sub
          (C₁.meas_jet.comp (measurable_snd.comp hr)))) measurable_const
    have hm5 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        |C₂.k_scale (w.2.2.2.2 j).2 - C₂.k_scale w.2.2.1.2| ≤ ε * |δ| } :=
      measurableSet_le (continuous_abs.measurable.comp
        ((C₂.meas_k_scale.comp (measurable_snd.comp (hbo j))).sub
          (C₂.meas_k_scale.comp (measurable_snd.comp hb)))) measurable_const
    have hm6 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        ‖C₂.Γ_R (w.2.2.2.2 j).2 (w.2.1.1 + δ * u w.1.2 i) - C₂.Γ_R w.2.2.1.2 w.2.1.1 -
          (δ * (u w.1.2 i + v w.1.2 j)) • C₂.Y_R w.2.2.1.2 w.2.1.1‖ ≤ ε * |δ| } :=
      measurableSet_le (continuous_norm.measurable.comp
        (((hΓ₂_m.comp ((measurable_snd.comp (hbo j)).prodMk
          ((measurable_fst.comp hr).add (measurable_const.mul (hui i))))).sub
          (hΓ₂_m.comp ((measurable_snd.comp hb).prodMk (measurable_fst.comp hr)))).sub
          ((measurable_const.mul ((hui i).add (hvj j))).smul
            (C₂.measurable_Y_R.comp ((measurable_snd.comp hb).prodMk (measurable_fst.comp hr))))))
        measurable_const
    have hm7 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        ‖C₂.Y_R (w.2.2.2.2 j).2 (w.2.1.1 + δ * u w.1.2 i) - C₂.Y_R w.2.2.1.2 w.2.1.1‖ ≤ ε } :=
      measurableSet_le (continuous_norm.measurable.comp
        ((C₂.measurable_Y_R.comp ((measurable_snd.comp (hbo j)).prodMk
          ((measurable_fst.comp hr).add (measurable_const.mul (hui i))))).sub
          (C₂.measurable_Y_R.comp ((measurable_snd.comp hb).prodMk (measurable_fst.comp hr)))))
        measurable_const
    have hm8 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
        ‖C₂.jet (w.2.2.2.2 j).2 - C₂.jet w.2.2.1.2‖ ≤ ε } :=
      measurableSet_le (continuous_norm.measurable.comp
        ((C₂.meas_jet.comp (measurable_snd.comp (hbo j))).sub
          (C₂.meas_jet.comp (measurable_snd.comp hb)))) measurable_const
    exact ((((((hm1.inter hm2).inter hm3).inter hm4).inter hm5).inter hm6).inter hm7).inter hm8
  -- Iterated DCT on `BadT δ := SamePart ∩ PosExact δ ∩ (GoodT δ)ᶜ` over `P_H.prod ν_uv` and `κ₁ × κ₂`
  let BadT : ℝ → Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B) := fun δ =>
    SamePart ∩ PosExact δ ∩ (GoodT δ)ᶜ
  have hBadT_m : ∀ δ, MeasurableSet (BadT δ) := fun δ =>
    (hSame_m.inter (hPos_m δ)).inter (hGoodT_m δ).compl
  let κ₁₂ : Kernel (H × Ω_uv) ((ℝ × α₁) × (ℝ × α₂)) := (κ₁ ×ₖ κ₂).comap Prod.fst measurable_fst
  let μ_base : Measure ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) := (P_H.prod ν_uv) ⊗ₘ κ₁₂
  let pack : ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) × ((Fin A → ℝ × α₁) × (Fin B → ℝ × α₂)) →
      ShiftedGridSpace H Ω_uv α₁ α₂ A B := fun z => (z.1.1, (z.1.2.1, (z.1.2.2, (z.2.1, z.2.2))))
  have hpack_m : Measurable pack :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))))
  let g_bad : ℝ → ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) → ℝ := fun δ z =>
    (S.K_out δ z (Prod.mk z ⁻¹' (pack ⁻¹' BadT δ))).toReal
  have hg_m : ∀ δ, Measurable (g_bad δ) := fun δ => by
    have := S.markov_K_out δ
    exact ENNReal.measurable_toReal.comp (Kernel.measurable_kernel_prodMk_left (hpack_m (hBadT_m δ)))
  have hg_nn : ∀ δ z, 0 ≤ g_bad δ z := fun _ _ => ENNReal.toReal_nonneg
  have hg_le1 : ∀ δ z, g_bad δ z ≤ 1 := fun δ z => by
    have := S.markov_K_out δ
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hg_iter : ∀ δ, (S.μ_samp δ (BadT δ)).toReal =
      ∫ hω, (∫ rb, g_bad δ (hω, rb) ∂((κ₁ hω.1).prod (κ₂ hω.1))) ∂(P_H.prod ν_uv) := fun δ => by
    have := S.markov_K_out δ
    have hg_int : Integrable (g_bad δ) μ_base :=
      (integrable_const (1 : ℝ)).mono' (hg_m δ).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn δ z)]; exact hg_le1 δ z)
    rw [S.samp_eq_compProd δ, Measure.map_apply hpack_m (hBadT_m δ),
      Measure.compProd_apply (hpack_m (hBadT_m δ)),
      ← integral_toReal (Kernel.measurable_kernel_prodMk_left (hpack_m (hBadT_m δ))).aemeasurable
        (Eventually.of_forall fun z => measure_lt_top (S.K_out δ z) _),
      Measure.integral_compProd hg_int]
    refine integral_congr_ae (Eventually.of_forall fun hω => ?_)
    dsimp only; rw [Kernel.comap_apply, Kernel.prod_apply]
  have hBadT_tend : Tendsto (fun δ => (S.μ_samp δ (BadT δ)).toReal) (𝓝 0) (𝓝 0) := by
    simp_rw [hg_iter]
    have houter : Tendsto (fun δ : ℝ =>
        ∫ hω : H × Ω_uv, (∫ rb, g_bad δ (hω, rb) ∂((κ₁ hω.1).prod (κ₂ hω.1))) ∂(P_H.prod ν_uv))
        (𝓝 0) (𝓝 (∫ _hω : H × Ω_uv, (0 : ℝ) ∂(P_H.prod ν_uv))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
        (Eventually.of_forall fun δ => ?_) (Eventually.of_forall fun δ => Eventually.of_forall fun hω => ?_)
        (integrable_const 1) ?_
      · have hsm : StronglyMeasurable (fun hω : H × Ω_uv => ∫ rb, g_bad δ (hω, rb) ∂(κ₁₂ hω)) :=
          (hg_m δ).stronglyMeasurable.integral_kernel_prod_right
        exact hsm.aestronglyMeasurable.congr (Eventually.of_forall fun hω => by
          simp only [κ₁₂, Kernel.comap_apply, Kernel.prod_apply])
      · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => hg_nn δ _)]
        calc ∫ rb, g_bad δ (hω, rb) ∂((κ₁ hω.1).prod (κ₂ hω.1))
            ≤ ∫ _rb, (1 : ℝ) ∂((κ₁ hω.1).prod (κ₂ hω.1)) :=
              integral_mono
                ((integrable_const 1).mono'
                  ((hg_m δ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                  (Eventually.of_forall fun rb => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn δ _)]; exact hg_le1 δ _))
                (integrable_const 1) (fun rb => hg_le1 δ _)
          _ = 1 := by simp
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hiv,
          Measure.quasiMeasurePreserving_fst.ae hrow_exh,
          Measure.quasiMeasurePreserving_fst.ae hcol_exh,
          Measure.quasiMeasurePreserving_fst.ae hrow_der,
          Measure.quasiMeasurePreserving_fst.ae hcol_der,
          Measure.quasiMeasurePreserving_fst.ae hcol_speed]
          with ⟨h, ω⟩ ⟨ha₁_lo, _, hb₁_hi, ha₂_lo, _, hb₂_hi⟩ hre hce hrd hcd hcs
        have hinner : Tendsto (fun δ : ℝ => ∫ rb, g_bad δ ((h, ω), rb) ∂((κ₁ h).prod (κ₂ h)))
            (𝓝 0) (𝓝 (∫ _rb : (ℝ × α₁) × (ℝ × α₂), (0 : ℝ) ∂((κ₁ h).prod (κ₂ h)))) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
            (Eventually.of_forall fun δ =>
              ((hg_m δ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
            (Eventually.of_forall fun δ => Eventually.of_forall fun rb => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn δ _)]; exact hg_le1 δ _)
            (integrable_const 1) ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae hre,
            Measure.quasiMeasurePreserving_snd.ae hce,
            Measure.quasiMeasurePreserving_fst.ae hrd,
            Measure.quasiMeasurePreserving_snd.ae hcd,
            Measure.quasiMeasurePreserving_snd.ae hcs]
            with ⟨r, b⟩ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hr_der hb_der ⟨hk_col0, hΓ_col⟩
          have hr_Ioo : r.1 ∈ Ioo (-R) R :=
            ⟨lt_of_le_of_lt ha₁_lo (P_row.part_mem hq₁).2.1.1,
             lt_of_lt_of_le (P_row.part_mem hq₁).2.1.2 hb₁_hi⟩
          have hb_Ioo : b.1 ∈ Ioo (-R) R :=
            ⟨lt_of_le_of_lt ha₂_lo (P_col.part_mem hq₂).2.1.1,
             lt_of_lt_of_le (P_col.part_mem hq₂).2.1.2 hb₂_hi⟩
          obtain ⟨η₁, hη₁_pos, hη₁⟩ :=
            exists_eta_taylor_of_hasPartDerivsAt P_row hq₁ hr_der hb_Ioo M_uv hε
          obtain ⟨η₂, hη₂_pos, hη₂⟩ :=
            exists_eta_taylor_of_hasPartDerivsAt P_col hq₂ hb_der hr_Ioo M_uv hε
          refine tendsto_const_nhds.congr' ?_
          rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
          refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun δ hδ => ?_⟩
          rw [Real.dist_eq, sub_zero] at hδ
          have hempty : Prod.mk ((h, ω), (r, b)) ⁻¹' (pack ⁻¹' BadT δ) = ∅ := by
            ext out; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨hSame_w, hPos_w⟩, hNotT⟩
            apply hNotT
            intro i j
            have hp₁_eq : p₁ (h, r) = q₁ := partIdxOfDisjoint_eq P_row.disjoint_part hq₁
            have hp₂_eq : p₂ (h, b) = q₂ := partIdxOfDisjoint_eq P_col.disjoint_part hq₂
            have hri_part : (h, out.1 i) ∈ P_row.Part q₁ := by
              rw [← hp₁_eq]; exact hSame_w.2.1 i
            have hbj_part : (h, out.2 j) ∈ P_col.Part q₂ := by
              rw [← hp₂_eq]; exact hSame_w.2.2.1 j
            obtain ⟨_, hk₁, hΓ₁, hY₁, hj₁⟩ := hη₁ δ (u ω i) (v ω j) (out.1 i)
              hri_part (hPos_w.1 i) (hu_bd ω i) (hv_bd ω j) (lt_of_lt_of_le hδ (min_le_left _ _))
            obtain ⟨_, hk₂, hΓ₂, hY₂, hj₂⟩ := hη₂ δ (v ω j) (u ω i) (out.2 j)
              hbj_part (hPos_w.2 j) (hv_bd ω j) (hu_bd ω i) (lt_of_lt_of_le hδ (min_le_right _ _))
            rw [hk_col0, zero_mul, sub_zero] at hk₂
            rw [hΓ_col r.1 ⟨hr_Ioo.1.le, hr_Ioo.2.le⟩, ← add_smul,
              show δ * v ω j + δ * u ω i = δ * (u ω i + v ω j) by ring] at hΓ₂
            exact ⟨hk₁, hΓ₁, hY₁, hj₁, hk₂, hΓ₂, hY₂, hj₂⟩
          dsimp only [g_bad]; rw [hempty, measure_empty, ENNReal.toReal_zero]
        simpa using hinner
    simpa using houter
  have hle : ∀ δ : ℝ, (S.μ_samp δ (GoodT δ)ᶜ).toReal ≤
      (S.μ_samp δ SamePartᶜ).toReal + (S.μ_samp δ (BadT δ)).toReal := by
    intro δ
    have := S.prob_samp δ
    have hpos_null : S.μ_samp δ (PosExact δ)ᶜ = 0 := by
      have hae : ∀ᵐ w ∂(S.μ_samp δ), w ∈ PosExact δ :=
        (S.ae_exact δ).mono fun w hw => ⟨hw.1, hw.2.1⟩
      exact ae_iff.mp hae
    have hcov : (GoodT δ)ᶜ ⊆ SamePartᶜ ∪ (PosExact δ)ᶜ ∪ BadT δ := by
      intro w hw
      by_cases hs : w ∈ SamePart
      · by_cases hp : w ∈ PosExact δ
        · exact Or.inr ⟨⟨hs, hp⟩, hw⟩
        · exact Or.inl (Or.inr hp)
      · exact Or.inl (Or.inl hs)
    have hm_le : S.μ_samp δ (GoodT δ)ᶜ ≤ S.μ_samp δ SamePartᶜ + S.μ_samp δ (BadT δ) := by
      calc S.μ_samp δ (GoodT δ)ᶜ
          ≤ S.μ_samp δ (SamePartᶜ ∪ (PosExact δ)ᶜ ∪ BadT δ) := measure_mono hcov
        _ ≤ S.μ_samp δ (SamePartᶜ ∪ (PosExact δ)ᶜ) + S.μ_samp δ (BadT δ) := measure_union_le _ _
        _ ≤ (S.μ_samp δ SamePartᶜ + S.μ_samp δ (PosExact δ)ᶜ) + S.μ_samp δ (BadT δ) :=
            add_le_add (measure_union_le _ _) le_rfl
        _ = S.μ_samp δ SamePartᶜ + S.μ_samp δ (BadT δ) := by rw [hpos_null, add_zero]
    calc (S.μ_samp δ (GoodT δ)ᶜ).toReal
        ≤ (S.μ_samp δ SamePartᶜ + S.μ_samp δ (BadT δ)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hm_le
      _ = (S.μ_samp δ SamePartᶜ).toReal + (S.μ_samp δ (BadT δ)).toReal :=
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) hle ?_
  simpa using hSame_tend.add hBadT_tend

end SmallParameterStandardMap.R27.Step5
