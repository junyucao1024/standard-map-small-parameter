module

public import SmallParameterStandardMap.Convergence.R27.Step4e_LocalLipJets
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-!
# R27 Step 4f (`R25` Part 2a Partition & Kernel Annulus Averages)

Formalizes:
1. Self-contained Lipschitz a.e. differentiation & uniform-marginal null pullback.
2. `joinDisjoint`, `annAvg`, `annLim`, `measurable_annLim`, and `annLim_eq_of_secant` (`R25` L132).
3. `ae_ann_pos_and_neBot`: positive annulus denominators & non-isolatedness under uniform marginals.
4. `R25PartSystem` and `exists_disjoint_lip_parts`: disjoint countable measurable partition with
   **everywhere**-Lipschitz jets (`R25` Proof L128).
-/

namespace SmallParameterStandardMap.R27.Step4

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3

/-! ## 1. Self-contained Lipschitz a.e. differentiation & uniform-marginal null pullback -/

/-- Every globally `K`-Lipschitz function `g : ℝ → ℝ` is differentiable Lebesgue-a.e. -/
lemma ae_hasDerivAt_of_lipschitzWith_real {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) :
    ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt g (deriv g x) x := by
  let h : ℝ → ℝ := fun x => g x + (K : ℝ) * x
  have hh_mono : Monotone h := fun x y hxy => by
    have hdist : |g y - g x| ≤ (K : ℝ) * |y - x| := by
      simpa [Real.dist_eq] using hg.dist_le_mul y x
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    have hlo : -((K : ℝ) * (y - x)) ≤ g y - g x := (abs_le.mp hdist).1
    dsimp [h]; linarith
  filter_upwards [hh_mono.ae_hasDerivAt] with x hxh
  have hlin : HasDerivAt (fun t : ℝ => (K : ℝ) * t) (K : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (K : ℝ)
  have hdg : HasDerivAt g (deriv h x - (K : ℝ)) x := by
    have hsub := hxh.sub hlin
    rw [← hxh.deriv] at hsub
    have heq : (h - fun t => (K : ℝ) * t) = g := by funext t; simp [h]
    rwa [heq] at hsub
  rwa [hdg.deriv]

/-- Pulls any Lebesgue-a.e. predicate `P : ℝ → Prop` (measurable or not) back along `Prod.fst`
under `ν : Measure (ℝ × α)` whenever `ν.map Prod.fst = unifIooMeasure a b` (`a < b`). -/
lemma ae_unifIoo_of_ae_volume {α : Type*} [MeasurableSpace α] {ν : Measure (ℝ × α)}
    {a b : ℝ} (hab : a < b) (hunif : ν.map Prod.fst = unifIooMeasure a b)
    {P : ℝ → Prop} (hae : ∀ᵐ s ∂(volume : Measure ℝ), P s) :
    ∀ᵐ r ∂ν, P r.1 := by
  let N : Set ℝ := toMeasurable volume { s : ℝ | ¬ P s }
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume _
  have hN_vol : volume N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hae
  have hsub : { r : ℝ × α | ¬ P r.1 } ⊆ Prod.fst ⁻¹' N :=
    fun r hr => subset_toMeasurable volume { s : ℝ | ¬ P s } hr
  rw [ae_iff]
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply measurable_fst hN_meas, hunif]
  exact unifIooMeasure_null_of_volume_null hab hN_vol

/-! ## 2. Disjoint measurable function join & kernel annulus difference-quotient averages -/

/-- Joins a countable family of measurable functions `f p : Z → ℝ` across pairwise disjoint
measurable domains `E p : Set Z` via `Filter.limsup` of partial sums. -/
noncomputable def joinDisjoint {Z : Type*} (E : ℕ → Set Z) (f : ℕ → Z → ℝ) (z : Z) : ℝ :=
  Filter.limsup (fun N : ℕ => ∑ p ∈ Finset.range N, if z ∈ E p then f p z else 0) atTop

lemma measurable_joinDisjoint {Z : Type*} [MeasurableSpace Z]
    {E : ℕ → Set Z} (hE : ∀ p, MeasurableSet (E p))
    {f : ℕ → Z → ℝ} (hf : ∀ p, Measurable (f p)) :
    Measurable (joinDisjoint E f) :=
  Measurable.limsup fun N =>
    Finset.measurable_sum (Finset.range N) fun p _ =>
      Measurable.ite (hE p) (hf p) measurable_const

lemma joinDisjoint_eq_of_mem {Z : Type*} {E : ℕ → Set Z}
    (hdisj : ∀ {p₁ p₂ : ℕ}, p₁ ≠ p₂ → Disjoint (E p₁) (E p₂))
    (f : ℕ → Z → ℝ) {p₀ : ℕ} {z : Z} (hz : z ∈ E p₀) :
    joinDisjoint E f z = f p₀ z := by
  have htend : Tendsto (fun N : ℕ => ∑ p ∈ Finset.range N, if z ∈ E p then f p z else 0)
      atTop (𝓝 (f p₀ z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (p₀ + 1)] with N hN
    rw [Finset.sum_eq_single p₀]
    · simp [hz]
    · intro p _ hp_ne
      have hnot : z ∉ E p := Set.disjoint_left.mp (hdisj hp_ne.symm) hz
      simp [hnot]
    · intro hnot_mem
      exact False.elim (hnot_mem (Finset.mem_range.mpr hN))
  exact htend.limsup_eq

/-- Kernel annulus predicate `0 < |r'.1 - s₀| < 1 / (m + 1)` on `Part_p`. -/
def inPartAnn {H α : Type*} (Part_p : Set (H × (ℝ × α))) (m : ℕ)
    (h : H) (s₀ : ℝ) (r' : ℝ × α) : Prop :=
  (h, r') ∈ Part_p ∧ 0 < |r'.1 - s₀| ∧ |r'.1 - s₀| < 1 / ((m : ℝ) + 1)

/-- `m`-th kernel annulus average of a difference quotient `ΔF (z, r') / (r'.1 - (projR z).1)`
(`R25` Proof L132), defined via `lintegral` positive and negative parts. -/
noncomputable def annAvg {Z H α : Type*} [MeasurableSpace H] [MeasurableSpace α]
    (κ : Kernel H (ℝ × α)) (Part_p : Set (H × (ℝ × α)))
    (projH : Z → H) (projR : Z → ℝ × α) (ΔF : Z × (ℝ × α) → ℝ) (m : ℕ) (z : Z) : ℝ :=
  let h := projH z
  let s₀ := (projR z).1
  let denom := ((κ h) { r' | inPartAnn Part_p m h s₀ r' }).toReal
  let numPos := (∫⁻ r', ENNReal.ofReal
    (if inPartAnn Part_p m h s₀ r' then ΔF (z, r') / (r'.1 - s₀) else 0) ∂(κ h)).toReal
  let numNeg := (∫⁻ r', ENNReal.ofReal
    (if inPartAnn Part_p m h s₀ r' then -(ΔF (z, r') / (r'.1 - s₀)) else 0) ∂(κ h)).toReal
  denom⁻¹ * (numPos - numNeg)

/-- Measurable `Filter.limsup` limit of `annAvg` as `m → ∞`. -/
noncomputable def annLim {Z H α : Type*} [MeasurableSpace H] [MeasurableSpace α]
    (κ : Kernel H (ℝ × α)) (Part_p : Set (H × (ℝ × α)))
    (projH : Z → H) (projR : Z → ℝ × α) (ΔF : Z × (ℝ × α) → ℝ) (z : Z) : ℝ :=
  Filter.limsup (fun m : ℕ => annAvg κ Part_p projH projR ΔF m z) atTop

lemma measurable_annLim {Z H α : Type*}
    [MeasurableSpace Z] [MeasurableSpace H] [MeasurableSpace α]
    (κ : Kernel H (ℝ × α)) [IsMarkovKernel κ]
    {Part_p : Set (H × (ℝ × α))} (hPart : MeasurableSet Part_p)
    {projH : Z → H} (hH : Measurable projH)
    {projR : Z → ℝ × α} (hR : Measurable projR)
    {ΔF : Z × (ℝ × α) → ℝ} (hΔF : Measurable ΔF) :
    Measurable (annLim κ Part_p projH projR ΔF) := by
  let κ_Z : Kernel Z (ℝ × α) := κ.comap projH hH
  refine Measurable.limsup fun m => ?_
  let AnnZ : Set (Z × (ℝ × α)) :=
    { zr | inPartAnn Part_p m (projH zr.1) (projR zr.1).1 zr.2 }
  have hdiff_s : Measurable (fun zr : Z × (ℝ × α) => zr.2.1 - (projR zr.1).1) :=
    (measurable_fst.comp measurable_snd).sub ((measurable_fst.comp hR).comp measurable_fst)
  have hAnnZ : MeasurableSet AnnZ :=
    (((hH.comp measurable_fst).prodMk measurable_snd) hPart).inter <|
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hdiff_s)).inter
      (measurableSet_lt (continuous_abs.measurable.comp hdiff_s) measurable_const)
  have hdenom : Measurable (fun z : Z =>
      ((κ (projH z)) { r' | inPartAnn Part_p m (projH z) (projR z).1 r' }).toReal) :=
    ENNReal.measurable_toReal.comp (Kernel.measurable_kernel_prodMk_left (κ := κ_Z) hAnnZ)
  have hquot : Measurable (fun zr : Z × (ℝ × α) => ΔF zr / (zr.2.1 - (projR zr.1).1)) :=
    hΔF.div hdiff_s
  have hgPos : Measurable (Function.uncurry fun (z : Z) (r' : ℝ × α) => ENNReal.ofReal
      (if inPartAnn Part_p m (projH z) (projR z).1 r' then
        ΔF (z, r') / (r'.1 - (projR z).1) else (0 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite hAnnZ hquot measurable_const)
  have hgNeg : Measurable (Function.uncurry fun (z : Z) (r' : ℝ × α) => ENNReal.ofReal
      (if inPartAnn Part_p m (projH z) (projR z).1 r' then
        -(ΔF (z, r') / (r'.1 - (projR z).1)) else (0 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite hAnnZ hquot.neg measurable_const)
  have hnumPos : Measurable (fun z : Z => (∫⁻ r', ENNReal.ofReal
      (if inPartAnn Part_p m (projH z) (projR z).1 r' then
        ΔF (z, r') / (r'.1 - (projR z).1) else 0) ∂(κ_Z z)).toReal) :=
    ENNReal.measurable_toReal.comp (hgPos.lintegral_kernel_prod_right (κ := κ_Z))
  have hnumNeg : Measurable (fun z : Z => (∫⁻ r', ENNReal.ofReal
      (if inPartAnn Part_p m (projH z) (projR z).1 r' then
        -(ΔF (z, r') / (r'.1 - (projR z).1)) else 0) ∂(κ_Z z)).toReal) :=
    ENNReal.measurable_toReal.comp (hgNeg.lintegral_kernel_prod_right (κ := κ_Z))
  exact hdenom.inv.mul (hnumPos.sub hnumNeg)

/-- Whenever all annulus measures at `z` are positive and the difference quotients converge to `L`
along `Part_p`, `annLim` equals `L`. -/
lemma annLim_eq_of_secant {Z H α : Type*}
    [MeasurableSpace H] [MeasurableSpace α]
    (κ : Kernel H (ℝ × α)) [IsMarkovKernel κ]
    {Part_p : Set (H × (ℝ × α))} (hPart : MeasurableSet Part_p)
    (projH : Z → H) (projR : Z → ℝ × α) (ΔF : Z × (ℝ × α) → ℝ)
    {z : Z} (hΔF_z : Measurable (fun r' : ℝ × α => ΔF (z, r')))
    (hpos : ∀ m : ℕ, 0 < κ (projH z) { r' | inPartAnn Part_p m (projH z) (projR z).1 r' })
    {L : ℝ}
    (hsec : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r' : ℝ × α,
      (projH z, r') ∈ Part_p → 0 < |r'.1 - (projR z).1| → |r'.1 - (projR z).1| < δ →
        |ΔF (z, r') / (r'.1 - (projR z).1) - L| ≤ ε) :
    annLim κ Part_p projH projR ΔF z = L := by
  set h := projH z
  set s₀ := (projR z).1
  set μ := κ h
  have htend : Tendsto (fun m : ℕ => annAvg κ Part_p projH projR ΔF m z) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hsec (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    refine ⟨M, fun m hm => ?_⟩
    have hm_rad : 1 / ((m : ℝ) + 1) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 / δ < (m : ℝ) + 1 := lt_of_lt_of_le hM (by linarith)
      have h2 := (div_lt_iff₀ hδ_pos).mp h1; linarith
    let A : Set (ℝ × α) := { r' | inPartAnn Part_p m h s₀ r' }
    have hA_meas : MeasurableSet A :=
      ((measurable_const.prodMk measurable_id) hPart).inter <|
        (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (measurable_fst.sub measurable_const))).inter
        (measurableSet_lt (continuous_abs.measurable.comp (measurable_fst.sub measurable_const))
          measurable_const)
    have hμA_pos : 0 < (μ A).toReal :=
      ENNReal.toReal_pos (hpos m).ne' (measure_ne_top μ A)
    let q : (ℝ × α) → ℝ := fun r' => ΔF (z, r') / (r'.1 - s₀)
    have hq_meas : Measurable q := hΔF_z.div (measurable_fst.sub measurable_const)
    have hq_bd : ∀ r' ∈ A, |q r' - L| ≤ ε / 2 := fun r' hr' =>
      hδ r' hr'.1 hr'.2.1 (lt_of_lt_of_le hr'.2.2 hm_rad)
    let B : ℝ := |L| + ε / 2
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have hq_abs : ∀ r' ∈ A, |q r'| ≤ B := fun r' hr' => by
      have hbd := hq_bd r' hr'
      have htri := abs_add_le L (q r' - L)
      rw [add_sub_cancel] at htri
      dsimp [B]; linarith
    let gPos : (ℝ × α) → ℝ≥0∞ := fun r' => ENNReal.ofReal (if r' ∈ A then q r' else 0)
    let gNeg : (ℝ × α) → ℝ≥0∞ := fun r' => ENNReal.ofReal (if r' ∈ A then -(q r') else 0)
    let gB : (ℝ × α) → ℝ≥0∞ := A.indicator (fun _ => ENNReal.ofReal B)
    let gSh : (ℝ × α) → ℝ≥0∞ := fun r' => ENNReal.ofReal (if r' ∈ A then q r' + B else 0)
    have hgPos_m : Measurable gPos :=
      ENNReal.measurable_ofReal.comp (Measurable.ite hA_meas hq_meas measurable_const)
    have hgNeg_m : Measurable gNeg :=
      ENNReal.measurable_ofReal.comp (Measurable.ite hA_meas hq_meas.neg measurable_const)
    have hpt_id : ∀ r', gPos r' + gB r' = gNeg r' + gSh r' := fun r' => by
      by_cases hr' : r' ∈ A
      · simp only [gPos, gNeg, gB, gSh, hr', ↓reduceIte, Set.indicator_of_mem]
        have hqB : 0 ≤ q r' + B := by linarith [(abs_le.mp (hq_abs r' hr')).1]
        by_cases hq0 : 0 ≤ q r'
        · rw [ENNReal.ofReal_eq_zero.mpr (by linarith : -(q r') ≤ 0), zero_add,
            ← ENNReal.ofReal_add hq0 hB_nn]
        · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hq0), zero_add,
            ← ENNReal.ofReal_add (by linarith) hqB]
          congr 1; ring
      · simp [gPos, gNeg, gB, gSh, hr']
    have hint_id : (∫⁻ r', gPos r' ∂μ) + (∫⁻ r', gB r' ∂μ) =
        (∫⁻ r', gNeg r' ∂μ) + (∫⁻ r', gSh r' ∂μ) := by
      rw [← lintegral_add_left hgPos_m, ← lintegral_add_left hgNeg_m]
      exact lintegral_congr hpt_id
    have hfin_bound : ∀ {g : (ℝ × α) → ℝ≥0∞},
        (∀ r', g r' ≤ ENNReal.ofReal (2 * B)) → (∫⁻ r', g r' ∂μ) ≠ ⊤ := fun hle =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((lintegral_mono hle).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
    have hPos_fin : (∫⁻ r', gPos r' ∂μ) ≠ ⊤ := hfin_bound fun r' => by
      by_cases hr' : r' ∈ A
      · simp only [gPos, hr', ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hq_abs r' hr')).2])
      · simp [gPos, hr']
    have hNeg_fin : (∫⁻ r', gNeg r' ∂μ) ≠ ⊤ := hfin_bound fun r' => by
      by_cases hr' : r' ∈ A
      · simp only [gNeg, hr', ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hq_abs r' hr')).1])
      · simp [gNeg, hr']
    have hB_int : ∫⁻ r', gB r' ∂μ = ENNReal.ofReal B * μ A := by
      dsimp [gB]; rw [lintegral_indicator hA_meas, setLIntegral_const]
    have hB_fin : (∫⁻ r', gB r' ∂μ) ≠ ⊤ := by
      rw [hB_int]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)
    have hSh_fin : (∫⁻ r', gSh r' ∂μ) ≠ ⊤ := hfin_bound fun r' => by
      by_cases hr' : r' ∈ A
      · simp only [gSh, hr', ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hq_abs r' hr')).2])
      · simp [gSh, hr']
    have htoR_id : (∫⁻ r', gPos r' ∂μ).toReal + B * (μ A).toReal =
        (∫⁻ r', gNeg r' ∂μ).toReal + (∫⁻ r', gSh r' ∂μ).toReal := by
      have h1 := congrArg ENNReal.toReal hint_id
      rw [ENNReal.toReal_add hPos_fin hB_fin, ENNReal.toReal_add hNeg_fin hSh_fin, hB_int,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hB_nn] at h1
      exact h1
    have hSh_lo : (L - ε / 2 + B) * (μ A).toReal ≤ (∫⁻ r', gSh r' ∂μ).toReal := by
      have hlo_nn : 0 ≤ L - ε / 2 + B := by dsimp [B]; linarith [neg_le_abs L]
      have hle : ∫⁻ r', A.indicator (fun _ => ENNReal.ofReal (L - ε / 2 + B)) r' ∂μ ≤
          ∫⁻ r', gSh r' ∂μ := lintegral_mono fun r' => by
        by_cases hr' : r' ∈ A
        · simp only [gSh, hr', ↓reduceIte, Set.indicator_of_mem]
          exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hq_bd r' hr')).1])
        · simp [gSh, hr']
      have h1 := ENNReal.toReal_mono hSh_fin hle
      rwa [lintegral_indicator hA_meas, setLIntegral_const, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hlo_nn] at h1
    have hSh_hi : (∫⁻ r', gSh r' ∂μ).toReal ≤ (L + ε / 2 + B) * (μ A).toReal := by
      have hhi_nn : 0 ≤ L + ε / 2 + B := by dsimp [B]; linarith [neg_le_abs L]
      have hhi_fin : (ENNReal.ofReal (L + ε / 2 + B) * μ A) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)
      have hle : ∫⁻ r', gSh r' ∂μ ≤
          ∫⁻ r', A.indicator (fun _ => ENNReal.ofReal (L + ε / 2 + B)) r' ∂μ :=
        lintegral_mono fun r' => by
          by_cases hr' : r' ∈ A
          · simp only [gSh, hr', ↓reduceIte, Set.indicator_of_mem]
            exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hq_bd r' hr')).2])
          · simp [gSh, hr']
      rw [lintegral_indicator hA_meas, setLIntegral_const] at hle
      have h1 := ENNReal.toReal_mono hhi_fin hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hhi_nn] at h1
    have havg_eq : annAvg κ Part_p projH projR ΔF m z =
        ((∫⁻ r', gSh r' ∂μ).toReal - B * (μ A).toReal) / (μ A).toReal := by
      change ((μ A).toReal)⁻¹ * ((∫⁻ r', gPos r' ∂μ).toReal - (∫⁻ r', gNeg r' ∂μ).toReal) = _
      rw [inv_mul_eq_div]; congr 1; linarith
    rw [Real.dist_eq, havg_eq, abs_lt]
    refine ⟨?_, ?_⟩
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hμA_pos]
      nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hμA_pos]
      nlinarith
  exact htend.limsup_eq

/-! ## 3. Positive annulus denominators and non-isolatedness under uniform position marginals -/

/-- Under a uniform position marginal `ν.map Prod.fst = unifIooMeasure a b` (`a < b`), almost every
`r ∈ E` has strictly positive annulus mass in `E` at every scale `1 / (m + 1)` and non-isolated
projected position `(𝓝[(Prod.fst '' E) \ {r.1}] r.1).NeBot`. -/
lemma ae_ann_pos_and_neBot {α : Type*} [MeasurableSpace α]
    {ν : Measure (ℝ × α)} {a b : ℝ} (hab : a < b)
    (hunif : ν.map Prod.fst = unifIooMeasure a b) (E : Set (ℝ × α)) :
    ∀ᵐ r ∂ν, r ∈ E →
      (∀ m : ℕ, 0 < ν { r' ∈ E | 0 < |r'.1 - r.1| ∧ |r'.1 - r.1| < 1 / ((m : ℝ) + 1) }) ∧
      (𝓝[(Prod.fst '' E) \ {r.1}] r.1).NeBot := by
  have hatom : ∀ s₀ : ℝ, ν { r' : ℝ × α | r'.1 = s₀ } = 0 := fun s₀ => by
    change ν (Prod.fst ⁻¹' {s₀}) = 0
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton s₀), hunif]
    exact unifIooMeasure_null_of_volume_null hab Real.volume_singleton
  have hae_m : ∀ m : ℕ, ∀ᵐ r ∂ν, r ∈ E →
      0 < ν { r' ∈ E | 0 < |r'.1 - r.1| ∧ |r'.1 - r.1| < 1 / ((m : ℝ) + 1) } := fun m => by
    let rad : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hrad : 0 < rad := by dsimp [rad]; positivity
    let Bad : Set (ℝ × α) :=
      { r ∈ E | ν { r' ∈ E | 0 < |r'.1 - r.1| ∧ |r'.1 - r.1| < 1 / ((m : ℝ) + 1) } = 0 }
    let Iq : ℚ → Set (ℝ × α) := fun q => { r ∈ E | |r.1 - (q : ℝ)| < rad }
    have hcov : Bad ⊆ ⋃ (q : ℚ) (_ : ν (Iq q) = 0), Iq q := by
      intro r ⟨hrE, hr0⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : r.1 - rad < r.1)
      have hr_Iq : r ∈ Iq q := ⟨hrE, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      have hIq_null : ν (Iq q) = 0 := by
        have hsub : Iq q ⊆
            { r' ∈ E | 0 < |r'.1 - r.1| ∧ |r'.1 - r.1| < 1 / ((m : ℝ) + 1) } ∪
            { r' : ℝ × α | r'.1 = r.1 } := by
          intro r' ⟨hr'E, hr'q⟩
          by_cases heq : r'.1 = r.1
          · exact Or.inr heq
          · refine Or.inl ⟨hr'E, abs_pos.mpr (sub_ne_zero.mpr heq), ?_⟩
            have h2rad : rad + rad = 1 / ((m : ℝ) + 1) := by
              dsimp [rad]
              rw [← add_div, show (1 : ℝ) + 1 = 2 * 1 by norm_num,
                mul_div_mul_left _ _ two_ne_zero]
            calc |r'.1 - r.1|
                = |(r'.1 - (q : ℝ)) - (r.1 - (q : ℝ))| := by ring_nf
              _ ≤ |r'.1 - (q : ℝ)| + |r.1 - (q : ℝ)| := abs_sub _ _
              _ < rad + rad := add_lt_add hr'q hr_Iq.2
              _ = 1 / ((m : ℝ) + 1) := h2rad
        exact measure_mono_null hsub (measure_union_null hr0 (hatom r.1))
      exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hIq_null, hr_Iq⟩⟩
    rw [ae_iff]
    refine measure_mono_null (fun r hr => ?_)
      (measure_mono_null hcov (measure_iUnion_null fun q => measure_iUnion_null fun h0 => h0))
    push Not at hr
    exact ⟨hr.1, nonpos_iff_eq_zero.mp hr.2⟩
  filter_upwards [ae_all_iff.mpr hae_m] with r hall hrE
  have hpos_all : ∀ m : ℕ,
      0 < ν { r' ∈ E | 0 < |r'.1 - r.1| ∧ |r'.1 - r.1| < 1 / ((m : ℝ) + 1) } :=
    fun m => hall m hrE
  refine ⟨hpos_all, ⟨fun hbot => ?_⟩⟩
  have hemp : (∅ : Set ℝ) ∈ 𝓝[(Prod.fst '' E) \ {r.1}] r.1 := by simp [hbot]
  obtain ⟨U, hU_open, hrU, hUT⟩ := mem_nhdsWithin.mp hemp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open r.1 hrU
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_lt : 1 / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / ε < (m : ℝ) + 1 := lt_trans hm (by linarith)
    have h2 := (div_lt_iff₀ hε).mp h1; linarith
  obtain ⟨r', hr'E, hr'_pos, hr'_lt⟩ := nonempty_of_measure_ne_zero (hpos_all m).ne'
  have hr'_U : r'.1 ∈ U := hball (by
    rw [mem_ball, Real.dist_eq]; exact lt_trans hr'_lt hm_lt)
  have hr'_T : r'.1 ∈ (Prod.fst '' E) \ {r.1} :=
    ⟨⟨r', hr'E, rfl⟩, Set.mem_compl_singleton_iff.mpr (sub_ne_zero.mp (abs_pos.mp hr'_pos))⟩
  exact hUT ⟨hr'_U, hr'_T⟩

/-! ## 4. Partition & position-derivative bundle (`R25` Part 2, L64–68, L128–132) -/

/-- Disjoint countable measurable partition of `H × (ℝ × α)` refining `C : R25ChartSystem R α`,
equipped with everywhere-Lipschitz jet bounds and jointly measurable position derivatives. -/
structure R25PartSystem (H : Type*) [MeasurableSpace H] (R : ℝ)
    (α : Type*) [MeasurableSpace α] (C : R25ChartSystem R α) (a b : H → ℝ) where
  Part : ℕ → Set (H × (ℝ × α))
  meas_part : ∀ p : ℕ, MeasurableSet (Part p)
  disjoint_part : ∀ {p₁ p₂ : ℕ}, p₁ ≠ p₂ → Disjoint (Part p₁) (Part p₂)
  chart_part : ℕ → ℕ
  lip_part : ℕ → ℝ
  lip_part_nonneg : ∀ p : ℕ, 0 ≤ lip_part p
  part_mem : ∀ {p : ℕ} {h : H} {r : ℝ × α}, (h, r) ∈ Part p →
    r.2 ∈ C.GoodMark ∧ r.1 ∈ Ioo (a h) (b h) ∧ C.chartIdx r.2 = chart_part p
  part_jet_lip : ∀ {p : ℕ} {h : H} {r r' : ℝ × α},
    (h, r) ∈ Part p → (h, r') ∈ Part p →
      ‖C.jet r'.2 - C.jet r.2‖ ≤ lip_part p * |r'.1 - r.1|
  k_dot : H × (ℝ × α) → ℝ
  meas_k_dot : Measurable k_dot
  Φ_dot_R : H × (ℝ × α) → ℝ → (Fin 5 → ℝ)
  meas_Φ_dot_R : Measurable (fun q : (H × (ℝ × α)) × ℝ => Φ_dot_R q.1 q.2)
  deriv_Φ_dot_R : H × (ℝ × α) → ℝ → (Fin 5 → ℝ)
  meas_deriv_Φ_dot_R : Measurable (fun q : (H × (ℝ × α)) × ℝ => deriv_Φ_dot_R q.1 q.2)

namespace R25PartSystem

variable {H α : Type*} [MeasurableSpace H] [MeasurableSpace α] {R : ℝ}
  {C : R25ChartSystem R α} {a b : H → ℝ} (P : R25PartSystem H R α C a b)

noncomputable def Γ_dot (hr : H × (ℝ × α)) (x : ℝ) : ℝ × ℝ :=
  (P.Φ_dot_R hr x 0, P.Φ_dot_R hr x 1)
noncomputable def D_dot (hr : H × (ℝ × α)) (x : ℝ) : ℝ × ℝ :=
  (P.Φ_dot_R hr x 2, P.Φ_dot_R hr x 3)
noncomputable def G_dot (hr : H × (ℝ × α)) (x : ℝ) : ℝ :=
  P.Φ_dot_R hr x 4
noncomputable def Y_dot (hr : H × (ℝ × α)) (x : ℝ) : ℝ × ℝ :=
  (P.deriv_Φ_dot_R hr x 0, P.deriv_Φ_dot_R hr x 1)

lemma measurable_Γ_dot : Measurable (fun q : (H × (ℝ × α)) × ℝ => P.Γ_dot q.1 q.2) :=
  ((measurable_pi_apply 0).comp P.meas_Φ_dot_R).prodMk
    ((measurable_pi_apply 1).comp P.meas_Φ_dot_R)
lemma measurable_D_dot : Measurable (fun q : (H × (ℝ × α)) × ℝ => P.D_dot q.1 q.2) :=
  ((measurable_pi_apply 2).comp P.meas_Φ_dot_R).prodMk
    ((measurable_pi_apply 3).comp P.meas_Φ_dot_R)
lemma measurable_G_dot : Measurable (fun q : (H × (ℝ × α)) × ℝ => P.G_dot q.1 q.2) :=
  (measurable_pi_apply 4).comp P.meas_Φ_dot_R
lemma measurable_Y_dot : Measurable (fun q : (H × (ℝ × α)) × ℝ => P.Y_dot q.1 q.2) :=
  ((measurable_pi_apply 0).comp P.meas_deriv_Φ_dot_R).prodMk
    ((measurable_pi_apply 1).comp P.meas_deriv_Φ_dot_R)

end R25PartSystem

/-- **Disjoint Countable Measurable Partition with Everywhere-Lipschitz Jets (`R25` L128)**. -/
theorem exists_disjoint_lip_parts
    {H α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    {R : ℝ} {q : ℕ}
    (P_H : Measure H) [IsProbabilityMeasure P_H]
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁]
    (κ₂ : Kernel H (ℝ × α₂)) [IsMarkovKernel κ₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂)
    {a₁ b₁ a₂ b₂ : H → ℝ} (ha₁ : Measurable a₁) (hb₁ : Measurable b₁)
    {p₁ : H → ℝ × α₁ → Fin (q + 1) → ℝ} {p₂ : H → ℝ × α₂ → Fin (q + 1) → ℝ}
    (hp₁ : ∀ h, Measurable (p₁ h)) (hp₂ : ∀ h, Measurable (p₂ h))
    (hiv : ∀ᵐ h ∂P_H, -R ≤ a₁ h ∧ a₁ h < b₁ h ∧ b₁ h ≤ R ∧ -R ≤ a₂ h ∧ a₂ h < b₂ h ∧ b₂ h ≤ R ∧
      (κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h) ∧
      (κ₂ h).map Prod.fst = unifIooMeasure (a₂ h) (b₂ h) ∧
      (∀ᵐ r ∂(κ₁ h), r.2 ∈ C₁.GoodMark) ∧ (∀ᵐ b ∂(κ₂ h), b.2 ∈ C₂.GoodMark))
    (hid : ∀ᵐ h ∂P_H, ∀ᵐ rb ∂((κ₁ h).prod (κ₂ h)),
      C₁.F_val rb.1.2 rb.2.1 + (polyOfCoeffs (p₁ h rb.1)).eval rb.2.1 =
        C₂.F_val rb.2.2 rb.1.1 + (polyOfCoeffs (p₂ h rb.2)).eval rb.1.1) :
    ∃ (Part : ℕ → Set (H × (ℝ × α₁))) (chart_part : ℕ → ℕ) (lip_part : ℕ → ℝ),
      (∀ p, MeasurableSet (Part p)) ∧
      (∀ {p₁ p₂ : ℕ}, p₁ ≠ p₂ → Disjoint (Part p₁) (Part p₂)) ∧
      (∀ p, 0 ≤ lip_part p) ∧
      (∀ {p : ℕ} {h : H} {r : ℝ × α₁}, (h, r) ∈ Part p →
        r.2 ∈ C₁.GoodMark ∧ r.1 ∈ Ioo (a₁ h) (b₁ h) ∧ C₁.chartIdx r.2 = chart_part p) ∧
      (∀ {p : ℕ} {h : H} {r r' : ℝ × α₁}, (h, r) ∈ Part p → (h, r') ∈ Part p →
        ‖C₁.jet r'.2 - C₁.jet r.2‖ ≤ lip_part p * |r'.1 - r.1|) ∧
      (∀ᵐ h ∂P_H, ∀ᵐ r ∂(κ₁ h), ∃ p : ℕ, (h, r) ∈ Part p) := by
  obtain ⟨M_cut, hPiece_meas, hae_piece⟩ :=
    exists_dyadic_cutoff_pieces P_H κ₁ κ₂ C₁ C₂ ha₁ hb₁ hiv
  let Piece : ℕ → ℕ → Set (H × (ℝ × α₁)) := fun d k =>
    { hr | hr.2.2 ∈ C₁.GoodMark ∧ hr.2.1 ∈ Ioo (a₁ hr.1) (b₁ hr.1) ∧ C₁.chartIdx hr.2.2 = k ∧
      ∀ l : ℕ, κ₂ hr.1 { b | (hr.2, b) ∉ GoodPairCut C₁ C₂ (M_cut d l) } ≤
        (1 / 2 : ℝ≥0∞) ^ (l + 1) }
  let ValidH : Set H := { h | -R ≤ a₁ h ∧ b₁ h ≤ R }
  have hValid_meas : MeasurableSet ValidH :=
    (measurableSet_le measurable_const ha₁).inter (measurableSet_le hb₁ measurable_const)
  let PieceV : ℕ → ℕ → Set (H × (ℝ × α₁)) := fun d k => (Prod.fst ⁻¹' ValidH) ∩ Piece d k
  have hPieceV_meas : ∀ d k, MeasurableSet (PieceV d k) :=
    fun d k => (measurable_fst hValid_meas).inter (hPiece_meas d k)
  have hae_lip_dk : ∀ p : ℕ × ℕ, ∀ᵐ h ∂P_H, ∀ᵐ r ∂(κ₁ h), (h, r) ∈ PieceV p.1 p.2 →
      ∃ n : ℕ, (h, r) ∈ LocalLipAt κ₁ C₁ (PieceV p.1 p.2) n := fun ⟨d, k⟩ =>
    ae_exists_localLipAt_on_piece P_H κ₁ κ₂ C₁ C₂ hp₁ hp₂
      (hiv.mono fun h hh => ⟨hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1⟩) hid
      (M_l := M_cut d) (P_piece := PieceV d k) fun h r ⟨⟨ha1, hb1⟩, hgm, hIoo, hk, hcut⟩ =>
        ⟨hgm, ⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩, hk, hcut⟩
  let Idx := ℕ × ℕ × ℕ × (Fin 7 → ℚ)
  let RawCell : Idx → Set (H × (ℝ × α₁)) := fun ⟨d, k, n, q_v⟩ =>
    LocalLipAt κ₁ C₁ (PieceV d k) n ∩
      { hr | ‖C₁.jet hr.2.2 - (fun i => (q_v i : ℝ))‖ < 1 / (2 * ((n : ℝ) + 1)) }
  have hRaw_meas : ∀ idx : Idx, MeasurableSet (RawCell idx) := fun ⟨d, k, n, q_v⟩ =>
    (measurableSet_localLipAt κ₁ C₁ (hPieceV_meas d k) n).inter
      (measurableSet_lt (continuous_norm.measurable.comp
        ((C₁.meas_jet.comp (measurable_snd.comp measurable_snd)).sub measurable_const))
        measurable_const)
  let TrimCell : Idx → Set (H × (ℝ × α₁)) := fun idx => supportTrimJet κ₁ C₁ (RawCell idx)
  have hTrim_meas : ∀ idx : Idx, MeasurableSet (TrimCell idx) :=
    fun idx => measurableSet_supportTrimJet κ₁ C₁ (hRaw_meas idx)
  have hTrim_lip : ∀ (idx : Idx) {h : H} {r r' : ℝ × α₁},
      (h, r) ∈ TrimCell idx → (h, r') ∈ TrimCell idx →
      ‖C₁.jet r'.2 - C₁.jet r.2‖ ≤ ((idx.2.2.1 : ℝ) + 1) * |r'.1 - r.1| := by
    rintro ⟨d, k, n, q_v⟩ h r r' hr hr'
    refine lipschitz_on_supportTrimJet κ₁ C₁ (by positivity) (fun h₀ r₀ hr₀ => ?_) hr hr'
    refine measure_mono_null (fun r₁ ⟨hr₁_raw, hstrict⟩ => ?_) hr₀.1.2
    have hdiam : ‖C₁.jet r₁.2 - C₁.jet r₀.2‖ < 1 / ((n : ℝ) + 1) := by
      have hhalf_sum : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) =
          1 / ((n : ℝ) + 1) := by
        rw [← add_div, show (1 : ℝ) + 1 = 2 * 1 by norm_num, mul_div_mul_left _ _ two_ne_zero]
      calc ‖C₁.jet r₁.2 - C₁.jet r₀.2‖
          = ‖(C₁.jet r₁.2 - (fun i => (q_v i : ℝ))) -
              (C₁.jet r₀.2 - (fun i => (q_v i : ℝ)))‖ := by congr 1; ext i; simp
        _ ≤ ‖C₁.jet r₁.2 - (fun i => (q_v i : ℝ))‖ +
              ‖C₁.jet r₀.2 - (fun i => (q_v i : ℝ))‖ := norm_sub_le _ _
        _ < 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := add_lt_add hr₁_raw.2 hr₀.2
        _ = 1 / ((n : ℝ) + 1) := hhalf_sum
    exact ⟨hr₁_raw.1.1, hdiam, hstrict⟩
  obtain ⟨inj, hinj⟩ := Countable.exists_injective_nat' (α := Idx)
  let d₀ : Idx := (0, 0, 0, fun _ => 0)
  let enumIdx : ℕ → Idx := fun m =>
    if hm : ∃ idx : Idx, inj idx = m then Classical.choose hm else d₀
  have henum_surj : Function.Surjective enumIdx := fun idx =>
    ⟨inj idx, by
      have hex : ∃ i : Idx, inj i = inj idx := ⟨idx, rfl⟩
      simp only [enumIdx, hex, ↓reduceDIte]
      exact hinj (Classical.choose_spec hex)⟩
  let Part : ℕ → Set (H × (ℝ × α₁)) := fun p =>
    TrimCell (enumIdx p) \ ⋃ m < p, TrimCell (enumIdx m)
  have hPart_meas : ∀ p, MeasurableSet (Part p) := fun p =>
    (hTrim_meas (enumIdx p)).diff
      (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hTrim_meas (enumIdx m))
  have hPart_disj : ∀ {p₁ p₂ : ℕ}, p₁ ≠ p₂ → Disjoint (Part p₁) (Part p₂) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    intro hr hr₁ hr₂
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hr₂.2 (Set.mem_iUnion.mpr ⟨p₁, Set.mem_iUnion.mpr ⟨hlt, hr₁.1⟩⟩)
    · exact hr₁.2 (Set.mem_iUnion.mpr ⟨p₂, Set.mem_iUnion.mpr ⟨hgt, hr₂.1⟩⟩)
  refine ⟨Part, fun p => (enumIdx p).2.1, fun p => ((enumIdx p).2.2.1 : ℝ) + 1,
    hPart_meas, hPart_disj, fun p => by positivity,
    fun {p h r} hmem => ?_, fun {p h r r'} hr hr' => hTrim_lip (enumIdx p) hr.1 hr'.1, ?_⟩
  · obtain ⟨⟨_, hgm, hIoo, hk, _⟩, _⟩ := hmem.1.1.1
    exact ⟨hgm, hIoo, hk⟩
  · filter_upwards [hiv, hae_piece, ae_all_iff.mpr hae_lip_dk] with h hh hpiece_h hlip_h
    have hae_no_diff : ∀ᵐ r ∂(κ₁ h), ∀ idx : Idx,
        (h, r) ∈ RawCell idx → (h, r) ∈ TrimCell idx := by
      refine ae_all_iff.mpr fun idx => ?_
      rw [ae_iff]
      convert measure_diff_supportTrimJet_eq_zero κ₁ C₁ (RawCell idx) h using 2
      ext r; simp [TrimCell]
    filter_upwards [hpiece_h, ae_all_iff.mpr hlip_h, hae_no_diff] with r ⟨d, k, hr_dk⟩ hlip_r htrim_r
    have hr_dkV : (h, r) ∈ PieceV d k := ⟨⟨hh.1, hh.2.2.1⟩, hr_dk⟩
    obtain ⟨n, hn_lip⟩ := hlip_r (d, k) hr_dkV
    let rad : ℝ := 1 / (2 * ((n : ℝ) + 1))
    have hrad : 0 < rad := by dsimp [rad]; positivity
    have hex_qv : ∀ i : Fin 7, ∃ q : ℚ, |C₁.jet r.2 i - (q : ℝ)| < rad := fun i => by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (by linarith : C₁.jet r.2 i - rad < C₁.jet r.2 i)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q_v hqv using hex_qv
    have hr_raw : (h, r) ∈ RawCell (d, k, n, q_v) :=
      ⟨hn_lip, (pi_norm_lt_iff hrad).mpr fun i => by simpa [Real.norm_eq_abs] using hqv i⟩
    obtain ⟨p₀, hp₀⟩ := henum_surj (d, k, n, q_v)
    have hex_p : ∃ p : ℕ, (h, r) ∈ TrimCell (enumIdx p) :=
      ⟨p₀, by rw [hp₀]; exact htrim_r (d, k, n, q_v) hr_raw⟩
    refine ⟨Nat.find hex_p, Nat.find_spec hex_p, fun hlt_mem => ?_⟩
    simp only [Set.mem_iUnion, exists_prop] at hlt_mem
    rcases hlt_mem with ⟨m, hm_lt, hm_mem⟩
    exact Nat.find_min hex_p hm_lt hm_mem

end SmallParameterStandardMap.R27.Step4
