module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Disintegration.Unique

@[expose] public section

/-!
# `R18` Step 7a2a: Exact Maximal Density Coupling & Conditional Restoration (`R05` L92–96)

General measure-theoretic coupling engine on `StandardBorelSpace`s for `R05` and `R14`–`R16`:
1. `exists_density_maximal_coupling`: given a `σ`-finite reference measure `ρ` on a `StandardBorelSpace`
   `Z` and two probability densities `f₁, f₂ ≥ 0` (`∫ f₁ dρ = ∫ f₂ dρ = 1`), constructs a probability
   measure `γ` on `Z × Z` with exact marginals `ρ.withDensity (ofReal ∘ f₁)` and
   `ρ.withDensity (ofReal ∘ f₂)` and diagonal mismatch
   `γ { p | p.1 ≠ p.2 } ≤ ofReal ((1 / 2) * ∫ |f₁ - f₂| dρ)`.
2. `exists_equiv_density_coupling`: specialized to a `ρ`-preserving measurable equivalence
   `T : Z ≃ᵐ Z`, produces a coupling `γ` with BOTH marginals equal to `μ = ρ.withDensity (ofReal ∘ f)`
   and `γ { p | p.2 ≠ T p.1 } ≤ ofReal ((1 / 2) * ∫ |f - f ∘ T| dρ)`.
3. `exists_restored_multi_coupling`: given a probability measure `ℙ` on a `StandardBorelSpace` `X`,
   a measurable projection `π : X → Z` into a `StandardBorelSpace` `Z`, and `N` self-couplings `γ_a`
   of `Measure.map π ℙ`, restores `N` conditionally independent copies via `Measure.condKernel`,
   producing a probability measure `Π` on `X × (Fin N → X)` with exact marginals `ℙ` on every
   coordinate and exact joint law `γ_a` for `(π x, π (y a))`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators MeasureTheory ProbabilityTheory

/-! ## 1. Exact Maximal Coupling of Two Probability Densities -/

/-- Exact maximal coupling of two probability densities `f₁, f₂` with respect to `ρ` (`R05` L95). -/
theorem exists_density_maximal_coupling {Z : Type*} [MeasurableSpace Z] [MeasurableEq Z]
    (ρ : Measure Z) [SFinite ρ] {f₁ f₂ : Z → ℝ}
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
    (hf₁_nn : ∀ z, 0 ≤ f₁ z) (hf₂_nn : ∀ z, 0 ≤ f₂ z)
    (hf₁_int : Integrable f₁ ρ) (hf₂_int : Integrable f₂ ρ)
    (hf₁_one : ∫ z, f₁ z ∂ρ = 1) (hf₂_one : ∫ z, f₂ z ∂ρ = 1) :
    let μ₁ := ρ.withDensity (fun z => ENNReal.ofReal (f₁ z))
    let μ₂ := ρ.withDensity (fun z => ENNReal.ofReal (f₂ z))
    ∃ γ : Measure (Z × Z),
      IsProbabilityMeasure γ ∧
      Measure.map Prod.fst γ = μ₁ ∧
      Measure.map Prod.snd γ = μ₂ ∧
      γ { p : Z × Z | p.1 ≠ p.2 } ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∫ z, |f₁ z - f₂ z| ∂ρ) := by
  intro μ₁ μ₂
  have hwd_univ : ∀ {g : Z → ℝ}, (∀ z, 0 ≤ g z) → Integrable g ρ →
      (ρ.withDensity fun z => ENNReal.ofReal (g z)) univ = ENNReal.ofReal (∫ z, g z ∂ρ) := fun hg0 hgi => by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by rw [hwd_univ hf₁_nn hf₁_int, hf₁_one, ENNReal.ofReal_one]⟩
  have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨by rw [hwd_univ hf₂_nn hf₂_int, hf₂_one, ENNReal.ofReal_one]⟩
  have hdiag_m : MeasurableSet { p : Z × Z | p.1 ≠ p.2 } :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  let m (z : Z) : ℝ := min (f₁ z) (f₂ z)
  have hm_m : Measurable m := hf₁_m.min hf₂_m
  have hm_nn : ∀ z, 0 ≤ m z := fun z => le_min (hf₁_nn z) (hf₂_nn z)
  have hm_le1 : ∀ z, m z ≤ f₁ z := fun z => min_le_left _ _
  have hm_le2 : ∀ z, m z ≤ f₂ z := fun z => min_le_right _ _
  have hm_int : Integrable m ρ := hf₁_int.mono' hm_m.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hm_nn z)]; exact hm_le1 z)
  let α : ℝ := ∫ z, m z ∂ρ
  have hα_nn : 0 ≤ α := integral_nonneg hm_nn
  have hα_le1 : α ≤ 1 := (integral_mono hm_int hf₁_int hm_le1).trans_eq hf₁_one
  have htv_eq : 1 - α = (1 / 2 : ℝ) * ∫ z, |f₁ z - f₂ z| ∂ρ := by
    have hpt : ∀ z, f₁ z + f₂ z - 2 * m z = |f₁ z - f₂ z| := fun z => by
      dsimp only [m]; rcases le_total (f₁ z) (f₂ z) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    have hsum_int : Integrable (fun z => f₁ z + f₂ z) ρ := hf₁_int.add hf₂_int
    have h2m_int : Integrable (fun z => 2 * m z) ρ := hm_int.const_mul 2
    have hint_eq := integral_congr_ae (μ := ρ) (Eventually.of_forall hpt)
    rw [integral_sub hsum_int h2m_int, integral_add hf₁_int hf₂_int,
      integral_const_mul, hf₁_one, hf₂_one] at hint_eq
    linarith
  have hdiag : Measurable (fun z : Z => (z, z)) := measurable_id.prodMk measurable_id
  have hdiag_zero : ∀ ν : Measure Z, Measure.map (fun z => (z, z)) ν { p : Z × Z | p.1 ≠ p.2 } = 0 := fun ν => by
    rw [Measure.map_apply hdiag hdiag_m]
    have hemp : (fun z : Z => (z, z)) ⁻¹' { p : Z × Z | p.1 ≠ p.2 } = ∅ := by ext z; simp
    rw [hemp, measure_empty]
  rcases eq_or_lt_of_le hα_le1 with hα1 | hα_lt
  · have hae1 : ∀ᵐ z ∂ρ, m z = f₁ z := by
      have h0 : ∫ z, (f₁ z - m z) ∂ρ = 0 := by
        rw [integral_sub hf₁_int hm_int, hf₁_one]; exact sub_eq_zero.mpr hα1.symm
      exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z => sub_nonneg.mpr (hm_le1 z))
        (hf₁_int.sub hm_int)).mp h0).mono fun z hz => by dsimp only [Pi.zero_apply] at hz; linarith
    have hae2 : ∀ᵐ z ∂ρ, m z = f₂ z := by
      have h0 : ∫ z, (f₂ z - m z) ∂ρ = 0 := by
        rw [integral_sub hf₂_int hm_int, hf₂_one]; exact sub_eq_zero.mpr hα1.symm
      exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z => sub_nonneg.mpr (hm_le2 z))
        (hf₂_int.sub hm_int)).mp h0).mono fun z hz => by dsimp only [Pi.zero_apply] at hz; linarith
    have hμ_eq : μ₁ = μ₂ := withDensity_congr_ae <|
      (hae1.and hae2).mono fun z ⟨h1, h2⟩ => congrArg ENNReal.ofReal (h1.symm.trans h2)
    let γ : Measure (Z × Z) := Measure.map (fun z => (z, z)) μ₁
    refine ⟨γ, ⟨by rw [Measure.map_apply hdiag MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hdiag]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd hdiag, hμ_eq]; exact Measure.map_id
    · rw [hdiag_zero μ₁]; exact zero_le
  · have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
    let μ_diag : Measure Z := ρ.withDensity (fun z => ENNReal.ofReal (m z))
    let r₁ (z : Z) : ℝ := (f₁ z - m z) / (1 - α)
    let r₂ (z : Z) : ℝ := (f₂ z - m z) / (1 - α)
    let ν₁ : Measure Z := ρ.withDensity (fun z => ENNReal.ofReal (r₁ z))
    let ν₂ : Measure Z := ρ.withDensity (fun z => ENNReal.ofReal (r₂ z))
    have hr₁_m : Measurable r₁ := (hf₁_m.sub hm_m).div_const (1 - α)
    have hr₂_m : Measurable r₂ := (hf₂_m.sub hm_m).div_const (1 - α)
    have hr₁_nn : ∀ z, 0 ≤ r₁ z := fun z => div_nonneg (sub_nonneg.mpr (hm_le1 z)) h1α_pos.le
    have hr₂_nn : ∀ z, 0 ≤ r₂ z := fun z => div_nonneg (sub_nonneg.mpr (hm_le2 z)) h1α_pos.le
    have hr₁_int : Integrable r₁ ρ := (hf₁_int.sub hm_int).div_const (1 - α)
    have hr₂_int : Integrable r₂ ρ := (hf₂_int.sub hm_int).div_const (1 - α)
    have hr₁_one : ∫ z, r₁ z ∂ρ = 1 := by
      dsimp only [r₁]; rw [integral_div, integral_sub hf₁_int hm_int, hf₁_one, div_self h1α_pos.ne']
    have hr₂_one : ∫ z, r₂ z ∂ρ = 1 := by
      dsimp only [r₂]; rw [integral_div, integral_sub hf₂_int hm_int, hf₂_one, div_self h1α_pos.ne']
    have hν₁_prob : IsProbabilityMeasure ν₁ := ⟨by rw [hwd_univ hr₁_nn hr₁_int, hr₁_one, ENNReal.ofReal_one]⟩
    have hν₂_prob : IsProbabilityMeasure ν₂ := ⟨by rw [hwd_univ hr₂_nn hr₂_int, hr₂_one, ENNReal.ofReal_one]⟩
    let γ : Measure (Z × Z) :=
      Measure.map (fun z => (z, z)) μ_diag + ENNReal.ofReal (1 - α) • (ν₁.prod ν₂)
    have hadd_wd : ∀ (f r : Z → ℝ), Measurable r → (∀ z, 0 ≤ r z) →
        (∀ z, m z + (1 - α) * r z = f z) →
        μ_diag + ENNReal.ofReal (1 - α) • ρ.withDensity (fun z => ENNReal.ofReal (r z)) =
          ρ.withDensity (fun z => ENNReal.ofReal (f z)) := fun f r hrm hr0 heq => by
      ext A hA
      dsimp only [μ_diag]
      have hrm_of : Measurable fun z => ENNReal.ofReal (r z) := ENNReal.measurable_ofReal.comp hrm
      have hm_of : Measurable fun z => ENNReal.ofReal (m z) := ENNReal.measurable_ofReal.comp hm_m
      rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA, withDensity_apply _ hA,
        withDensity_apply _ hA, ← lintegral_const_mul _ hrm_of, ← lintegral_add_left hm_of]
      refine setLIntegral_congr_fun hA fun z _ => ?_
      rw [← ENNReal.ofReal_mul h1α_pos.le, ← ENNReal.ofReal_add (hm_nn z) (mul_nonneg h1α_pos.le (hr0 z)), heq z]
    have hfst : Measure.map Prod.fst γ = μ₁ := by
      ext A hA
      rw [Measure.map_apply measurable_fst hA, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        ← Measure.map_apply measurable_fst hA, Measure.map_map measurable_fst hdiag,
        show Prod.fst ∘ (fun z : Z => (z, z)) = id from rfl, Measure.map_id,
        show Prod.fst ⁻¹' A = A ×ˢ (univ : Set Z) from by ext ⟨_, _⟩; simp, Measure.prod_prod, measure_univ, mul_one]
      have h1 := congrArg (fun ν : Measure Z => ν A) (hadd_wd f₁ r₁ hr₁_m hr₁_nn fun z => by
        dsimp only [r₁]; rw [mul_div_cancel₀ _ h1α_pos.ne']; ring)
      simpa only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] using h1
    have hsnd : Measure.map Prod.snd γ = μ₂ := by
      ext A hA
      rw [Measure.map_apply measurable_snd hA, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        ← Measure.map_apply measurable_snd hA, Measure.map_map measurable_snd hdiag,
        show Prod.snd ∘ (fun z : Z => (z, z)) = id from rfl, Measure.map_id,
        show Prod.snd ⁻¹' A = (univ : Set Z) ×ˢ A from by ext ⟨_, _⟩; simp, Measure.prod_prod, measure_univ, one_mul]
      have h2 := congrArg (fun ν : Measure Z => ν A) (hadd_wd f₂ r₂ hr₂_m hr₂_nn fun z => by
        dsimp only [r₂]; rw [mul_div_cancel₀ _ h1α_pos.ne']; ring)
      simpa only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] using h2
    have hγ_prob : IsProbabilityMeasure γ := ⟨by
      have h := congrArg (fun ν : Measure Z => ν univ) hfst
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
      rw [h, measure_univ]⟩
    refine ⟨γ, hγ_prob, hfst, hsnd, ?_⟩
    rw [← htv_eq]
    dsimp only [γ]
    rw [Measure.add_apply, hdiag_zero μ_diag, zero_add, Measure.smul_apply, smul_eq_mul]
    calc ENNReal.ofReal (1 - α) * (ν₁.prod ν₂) { p | p.1 ≠ p.2 }
        ≤ ENNReal.ofReal (1 - α) * (ν₁.prod ν₂) univ := mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) zero_le
      _ = ENNReal.ofReal (1 - α) := by rw [measure_univ, mul_one]

/-- Self-coupling of `μ = ρ.withDensity (ofReal ∘ f)` along a `ρ`-preserving measurable equivalence
`T : Z ≃ᵐ Z`, with exact marginals `μ` and mismatch `γ { p | p.2 ≠ T p.1 } ≤ ofReal ((1/2) ∫ |f - f ∘ T| dρ)`. -/
theorem exists_equiv_density_coupling {Z : Type*} [MeasurableSpace Z] [MeasurableEq Z]
    (ρ : Measure Z) [SFinite ρ] {f : Z → ℝ}
    (hf_m : Measurable f) (hf_nn : ∀ z, 0 ≤ f z) (hf_int : Integrable f ρ) (hf_one : ∫ z, f z ∂ρ = 1)
    (T : Z ≃ᵐ Z) (hT_mp : MeasurePreserving T ρ ρ) :
    let μ := ρ.withDensity (fun z => ENNReal.ofReal (f z))
    ∃ γ : Measure (Z × Z),
      IsProbabilityMeasure γ ∧
      Measure.map Prod.fst γ = μ ∧
      Measure.map Prod.snd γ = μ ∧
      γ { p : Z × Z | p.2 ≠ T p.1 } ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∫ z, |f (T z) - f z| ∂ρ) := by
  intro μ
  have hT_inv_mp : MeasurePreserving T.symm ρ ρ := hT_mp.symm T
  have hf2_int : Integrable (fun z => f (T z)) ρ := hT_mp.integrable_comp_of_integrable hf_int
  have hf2_one : ∫ z, f (T z) ∂ρ = 1 := by rw [hT_mp.integral_comp' (g := f), hf_one]
  obtain ⟨γ₀, hγ₀_prob, hfst₀, hsnd₀, hmis₀⟩ := exists_density_maximal_coupling ρ hf_m
    (hf_m.comp T.measurable) hf_nn (fun z => hf_nn (T z)) hf_int hf2_int hf_one hf2_one
  let φ : Z × Z → Z × Z := fun p => (p.1, T p.2)
  have hφ_m : Measurable φ := measurable_fst.prodMk (T.measurable.comp measurable_snd)
  let γ : Measure (Z × Z) := Measure.map φ γ₀
  have hγ_prob : IsProbabilityMeasure γ := ⟨by rw [Measure.map_apply hφ_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hfst : Measure.map Prod.fst γ = μ := by
    rw [Measure.map_map measurable_fst hφ_m]; exact hfst₀
  have hsnd : Measure.map Prod.snd γ = μ := by
    rw [Measure.map_map measurable_snd hφ_m,
      show Prod.snd ∘ φ = T ∘ Prod.snd from rfl, ← Measure.map_map T.measurable measurable_snd, hsnd₀]
    ext A hA
    rw [Measure.map_apply T.measurable hA, withDensity_apply _ (T.measurable hA), withDensity_apply _ hA]
    have h1 := hT_mp.setLIntegral_comp_preimage_emb T.measurableEmbedding (fun z => ENNReal.ofReal (f z)) A
    exact h1
  refine ⟨γ, hγ_prob, hfst, hsnd, ?_⟩
  have hmis_m : MeasurableSet { p : Z × Z | p.2 ≠ T p.1 } :=
    (measurableSet_eq_fun measurable_snd (T.measurable.comp measurable_fst)).compl
  rw [Measure.map_apply hφ_m hmis_m]
  have hpre : φ ⁻¹' { p : Z × Z | p.2 ≠ T p.1 } = { p : Z × Z | p.1 ≠ p.2 } := by
    ext ⟨z₁, z₂⟩; simp only [φ, mem_preimage, mem_ofPred_eq, ne_eq, T.injective.eq_iff, eq_comm]
  rw [hpre]
  refine hmis₀.trans_eq (congrArg (fun r => ENNReal.ofReal ((1 / 2 : ℝ) * r)) ?_)
  refine integral_congr_ae (Eventually.of_forall fun z => abs_sub_comm (f z) (f (T z)))

/-! ## 2. Product Markov Kernel on `Fin N` & Conditional Restoration (`Measure.condKernel`) -/

private lemma kernel_map_map {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (κ : Kernel α β) {f : β → γ} {g : γ → δ}
    (hg : Measurable g) (hf : Measurable f) :
    (κ.map f).map g = κ.map (g ∘ f) := by
  ext a s hs
  rw [Kernel.map_apply' _ hg _ hs, Kernel.map_apply' _ hf _ (hg hs), Kernel.map_apply' _ (hg.comp hf) _ hs]
  rfl

/-- Independent product of `N` Markov kernels `Q : Fin N → Kernel X X`. -/
noncomputable def kernelPiFin {X : Type*} [MeasurableSpace X] :
    ∀ {N : ℕ}, (Fin N → Kernel X X) → Kernel X (Fin N → X)
  | 0, _ => Kernel.deterministic (fun _ => Fin.elim0) (measurable_pi_iff.mpr fun i => Fin.elim0 i)
  | _ + 1, Q =>
    Kernel.map (Kernel.prod (Q 0) (kernelPiFin (fun i => Q i.succ)))
      (fun p : X × (Fin _ → X) => Fin.cons (α := fun _ => X) p.1 p.2)

private lemma measurable_finCons {X : Type*} [MeasurableSpace X] {N : ℕ} :
    Measurable (fun p : X × (Fin N → X) => Fin.cons (α := fun _ => X) p.1 p.2) :=
  measurable_pi_iff.mpr fun i => Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i

lemma isMarkovKernel_kernelPiFin {X : Type*} [MeasurableSpace X] :
    ∀ {N : ℕ} (Q : Fin N → Kernel X X) [∀ a, IsMarkovKernel (Q a)], IsMarkovKernel (kernelPiFin Q)
  | 0, _, _ => by dsimp only [kernelPiFin]; infer_instance
  | _ + 1, Q, hQ => by
    dsimp only [kernelPiFin]
    have : IsMarkovKernel (kernelPiFin (fun i => Q i.succ)) := isMarkovKernel_kernelPiFin (fun i => Q i.succ)
    exact ⟨fun x => ⟨by
      rw [Kernel.map_apply _ measurable_finCons, Measure.map_apply measurable_finCons MeasurableSet.univ,
        preimage_univ, measure_univ]⟩⟩

lemma map_eval_kernelPiFin {X : Type*} [MeasurableSpace X] :
    ∀ {N : ℕ} (Q : Fin N → Kernel X X) [∀ a, IsMarkovKernel (Q a)] (a : Fin N),
      Kernel.map (kernelPiFin Q) (Function.eval a) = Q a
  | 0, _, _, a => Fin.elim0 a
  | n + 1, Q, hQ, a => by
    dsimp only [kernelPiFin]
    have : IsMarkovKernel (kernelPiFin (fun i => Q i.succ)) := isMarkovKernel_kernelPiFin (fun i => Q i.succ)
    rw [kernel_map_map _ (measurable_pi_apply a) measurable_finCons]
    refine Fin.cases ?_ ?_ a
    · have hcomp0 : Function.eval (0 : Fin (n + 1)) ∘
          (fun p : X × (Fin n → X) => Fin.cons (α := fun _ => X) p.1 p.2) = Prod.fst :=
        funext fun _ => by simp
      rw [hcomp0]
      ext x s hs
      rw [Kernel.map_apply' _ measurable_fst _ hs, Kernel.prod_apply,
        show Prod.fst ⁻¹' s = s ×ˢ (univ : Set (Fin n → X)) from by ext ⟨_, _⟩; simp, Measure.prod_prod, measure_univ, mul_one]
    · intro j
      have hcomp : Function.eval j.succ ∘ (fun p : X × (Fin n → X) => Fin.cons (α := fun _ => X) p.1 p.2) =
          Function.eval j ∘ Prod.snd := funext fun _ => rfl
      rw [hcomp, ← kernel_map_map _ (measurable_pi_apply j) measurable_snd]
      have hsnd : Kernel.map (Kernel.prod (Q 0) (kernelPiFin (fun i => Q i.succ))) Prod.snd =
          kernelPiFin (fun i => Q i.succ) := by
        ext x s hs
        rw [Kernel.map_apply' _ measurable_snd _ hs, Kernel.prod_apply,
          show Prod.snd ⁻¹' s = (univ : Set X) ×ˢ s from by ext ⟨_, _⟩; simp, Measure.prod_prod, measure_univ, one_mul]
      rw [hsnd]
      exact map_eval_kernelPiFin (fun i => Q i.succ) j

private lemma map_prodMap_id_compProd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ] {f : β → γ} (hf : Measurable f) :
    Measure.map (Prod.map id f) (μ ⊗ₘ κ) = μ ⊗ₘ (κ.map f) := by
  ext s hs
  rw [Measure.map_apply (measurable_id.prodMap hf) hs, Measure.compProd_apply ((measurable_id.prodMap hf) hs),
    Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  rw [Kernel.map_apply' _ hf _ (hs.preimage measurable_prodMk_left)]
  rfl

/-- Exact multi-copy conditional restoration on `StandardBorelSpace`s (`R05` L95–96).
Given a probability measure `P` on `X`, a measurable map `π : X → Z`, and `N` self-couplings `γ a`
of `Measure.map π P`, produces a probability measure `Π` on `X × (Fin N → X)` such that:
1. `Measure.map Prod.fst Π = P`;
2. `∀ a : Fin N, Measure.map (fun p => p.2 a) Π = P`;
3. `∀ a : Fin N, Measure.map (fun p => (π p.1, π (p.2 a))) Π = γ a`. -/
theorem exists_restored_multi_coupling {X Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (P : Measure X) [IsProbabilityMeasure P] (π : X → Z) (hπ : Measurable π)
    {N : ℕ} (γ : Fin N → Measure (Z × Z)) [∀ a, IsProbabilityMeasure (γ a)]
    (hfst : ∀ a, Measure.map Prod.fst (γ a) = Measure.map π P)
    (hsnd : ∀ a, Measure.map Prod.snd (γ a) = Measure.map π P) :
    ∃ μ_coup : Measure (X × (Fin N → X)),
      IsProbabilityMeasure μ_coup ∧
      Measure.map Prod.fst μ_coup = P ∧
      (∀ a : Fin N, Measure.map (fun p => p.2 a) μ_coup = P) ∧
      (∀ a : Fin N, Measure.map (fun p => (π p.1, π (p.2 a))) μ_coup = γ a) := by
  let μ : Measure Z := Measure.map π P
  have : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply hπ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hlift_m : Measurable (fun x : X => (π x, x)) := hπ.prodMk measurable_id
  let ρ_lift : Measure (Z × X) := Measure.map (fun x => (π x, x)) P
  have : IsProbabilityMeasure ρ_lift :=
    ⟨by rw [Measure.map_apply hlift_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hρ_fst : ρ_lift.fst = μ := by
    rw [Measure.fst, Measure.map_map measurable_fst hlift_m]; rfl
  let R : Kernel Z X := ρ_lift.condKernel
  have hR_dis : μ ⊗ₘ R = ρ_lift := by
    rw [← hρ_fst]; exact (Measure.condKernel.instIsCondKernel ρ_lift).disintegrate
  have hR_bind : R ∘ₘ μ = P := by
    rw [← Measure.snd_compProd, hR_dis, Measure.snd, Measure.map_map measurable_snd hlift_m]
    exact Measure.map_id
  have hR_proj : ∀ᵐ z ∂μ, Measure.map π (R z) = Measure.dirac z := by
    have hdiag : Measurable (fun z : Z => (z, z)) := measurable_id.prodMk measurable_id
    have hmap : Measure.map (Prod.map id π) (μ ⊗ₘ R) = Measure.map (fun z => (z, z)) μ := by
      rw [hR_dis, Measure.map_map (measurable_id.prodMap hπ) hlift_m,
        show Prod.map id π ∘ (fun x => (π x, x)) = (fun z => (z, z)) ∘ π from rfl,
        ← Measure.map_map hdiag hπ]
    have hcomp_eq : μ ⊗ₘ (R.map π) = μ ⊗ₘ Kernel.id := by
      rw [← map_prodMap_id_compProd μ R hπ, hmap]
      ext s hs
      rw [Measure.compProd_apply hs, Measure.map_apply hdiag hs, ← lintegral_indicator_one (hdiag hs)]
      refine lintegral_congr fun z => ?_
      rw [Kernel.id_apply, Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
      by_cases hz : (z, z) ∈ s <;> simp [hz]
    let ρ_diag : Measure (Z × Z) := μ ⊗ₘ Kernel.id
    have hρd_fst : ρ_diag.fst = μ := Measure.fst_compProd μ Kernel.id
    have : IsMarkovKernel (R.map π) := ⟨fun z => ⟨by
      rw [Kernel.map_apply _ hπ, Measure.map_apply hπ MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
    have h1 := eq_condKernel_of_measure_eq_compProd (ρ := ρ_diag) (R.map π) (by rw [hρd_fst]; exact hcomp_eq.symm)
    have h2 := eq_condKernel_of_measure_eq_compProd (ρ := ρ_diag) Kernel.id (by rw [hρd_fst])
    rw [hρd_fst] at h1 h2
    exact (h1.and h2).mono fun z ⟨hz1, hz2⟩ => by
      have hz := hz1.trans hz2.symm
      rw [Kernel.map_apply _ hπ, Kernel.id_apply] at hz; exact hz
  let K (a : Fin N) : Kernel Z Z := (γ a).condKernel
  have hK_dis : ∀ a, μ ⊗ₘ K a = γ a := fun a => by
    have hfst_a : (γ a).fst = μ := hfst a
    rw [← hfst_a]; exact (Measure.condKernel.instIsCondKernel (γ a)).disintegrate
  have hK_bind : ∀ a, K a ∘ₘ μ = μ := fun a => by
    rw [← Measure.snd_compProd, hK_dis a]; exact hsnd a
  let Q (a : Fin N) : Kernel X X := (R.comp (K a)).comap π hπ
  have : ∀ a, IsMarkovKernel (Q a) := fun a => inferInstance
  let Q_all : Kernel X (Fin N → X) := kernelPiFin Q
  have : IsMarkovKernel Q_all := isMarkovKernel_kernelPiFin Q
  let μ_coup : Measure (X × (Fin N → X)) := P ⊗ₘ Q_all
  refine ⟨μ_coup, inferInstance, Measure.fst_compProd P Q_all, fun a => ?_, fun a => ?_⟩
  · have hev : Measurable (Function.eval a : (Fin N → X) → X) := measurable_pi_apply a
    have heval : Measure.map (fun p : X × (Fin N → X) => p.2 a) μ_coup = (Q_all.map (Function.eval a)) ∘ₘ P := by
      rw [show (fun p : X × (Fin N → X) => p.2 a) = Prod.snd ∘ Prod.map id (Function.eval a) from rfl,
        ← Measure.map_map measurable_snd (measurable_id.prodMap hev),
        map_prodMap_id_compProd P Q_all hev]
      exact Measure.snd_compProd P (Q_all.map (Function.eval a))
    rw [heval, map_eval_kernelPiFin Q a]
    ext s hs
    rw [Measure.bind_apply hs (Q a).aemeasurable]
    have h1 : ∫⁻ x, Q a x s ∂P = ∫⁻ z, (R.comp (K a)) z s ∂μ := by
      dsimp only [Q, μ]
      rw [lintegral_map ((R.comp (K a)).measurable_coe hs) hπ]
      rfl
    rw [h1]
    have h2 : ∫⁻ z, (R.comp (K a)) z s ∂μ = (R ∘ₘ (K a ∘ₘ μ)) s := by
      rw [Measure.bind_apply hs R.aemeasurable, Measure.lintegral_bind (K a).aemeasurable (R.measurable_coe hs).aemeasurable]
      refine lintegral_congr fun z => ?_
      rw [Kernel.comp_apply' _ _ _ hs]
    rw [h2, hK_bind a, hR_bind]
  · have hπev : Measurable (fun y : Fin N → X => π (y a)) := hπ.comp (measurable_pi_apply a)
    have hfac : (fun p : X × (Fin N → X) => (π p.1, π (p.2 a))) =
        Prod.map π id ∘ Prod.map id (fun y : Fin N → X => π (y a)) := rfl
    have hmap_a : Q_all.map (fun y : Fin N → X => π (y a)) = (Q a).map π := by
      rw [show (fun y : Fin N → X => π (y a)) = π ∘ Function.eval a from rfl,
        ← kernel_map_map _ hπ (measurable_pi_apply a), map_eval_kernelPiFin Q a]
    rw [hfac, ← Measure.map_map (hπ.prodMap measurable_id) (measurable_id.prodMap hπev),
      map_prodMap_id_compProd P Q_all hπev, hmap_a]
    obtain ⟨E₀, hE₀_sub, hE₀_m, hE₀_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hR_proj)
    have hKa_null : ∀ᵐ z ∂μ, K a z E₀ = 0 := by
      have h0 : ∫⁻ z, K a z E₀ ∂μ = 0 := by
        rw [← Measure.bind_apply hE₀_m (K a).aemeasurable, hK_bind a, hE₀_null]
      exact (lintegral_eq_zero_iff ((K a).measurable_coe hE₀_m)).mp h0
    ext s hs
    rw [Measure.map_apply (hπ.prodMap measurable_id) hs, Measure.compProd_apply ((hπ.prodMap measurable_id) hs),
      ← hK_dis a, Measure.compProd_apply hs]
    have hslice : ∀ x : X, ((Q a).map π) x (Prod.mk x ⁻¹' (Prod.map π id ⁻¹' s)) =
        ∫⁻ z', Measure.map π (R z') (Prod.mk (π x) ⁻¹' s) ∂(K a (π x)) := fun x => by
      have hsm : MeasurableSet (Prod.mk (π x) ⁻¹' s) := hs.preimage measurable_prodMk_left
      have heq_set : Prod.mk x ⁻¹' (Prod.map π id ⁻¹' s) = Prod.mk (π x) ⁻¹' s := rfl
      rw [heq_set, Kernel.map_apply' _ hπ _ hsm]
      dsimp only [Q]
      rw [Kernel.comap_apply, Kernel.comp_apply' _ _ _ (hπ hsm)]
      refine lintegral_congr fun z' => (Measure.map_apply hπ hsm).symm
    simp_rw [hslice]
    have hmeas_g : Measurable fun z : Z => ∫⁻ z', Measure.map π (R z') (Prod.mk z ⁻¹' s) ∂(K a z) := by
      have heq_g : (fun z : Z => ∫⁻ z', Measure.map π (R z') (Prod.mk z ⁻¹' s) ∂(K a z)) =
          fun z => ∫⁻ b, s.indicator 1 (z, b) ∂(((R.map π).comp (K a)) z) := funext fun z => by
        have hsm : MeasurableSet (Prod.mk z ⁻¹' s) := hs.preimage measurable_prodMk_left
        rw [show (fun b => s.indicator (1 : Z × Z → ℝ≥0∞) (z, b)) = (Prod.mk z ⁻¹' s).indicator 1 from rfl,
          lintegral_indicator_one hsm, Kernel.comp_apply' _ _ _ hsm]
        refine lintegral_congr fun z' =>
          (congrArg (fun ν : Measure Z => ν (Prod.mk z ⁻¹' s)) (Kernel.map_apply R hπ z')).symm
      rw [heq_g]
      exact Measurable.lintegral_kernel_prod_right' (κ := (R.map π).comp (K a))
        (f := fun p : Z × Z => s.indicator 1 p) (measurable_const.indicator hs)
    rw [← lintegral_map hmeas_g hπ]
    refine lintegral_congr_ae (hKa_null.mono fun z hz => ?_)
    have hsm : MeasurableSet (Prod.mk z ⁻¹' s) := hs.preimage measurable_prodMk_left
    have hae_z' : ∀ᵐ z' ∂(K a z), Measure.map π (R z') = Measure.dirac z' := by
      rw [ae_iff]
      exact measure_mono_null hE₀_sub hz
    calc ∫⁻ z', Measure.map π (R z') (Prod.mk z ⁻¹' s) ∂(K a z)
        = ∫⁻ z', Measure.dirac z' (Prod.mk z ⁻¹' s) ∂(K a z) :=
          lintegral_congr_ae (hae_z'.mono fun z' hz' => by dsimp only; rw [hz'])
      _ = ∫⁻ z', (Prod.mk z ⁻¹' s).indicator 1 z' ∂(K a z) :=
          lintegral_congr fun z' => Measure.dirac_apply' z' hsm
      _ = K a z (Prod.mk z ⁻¹' s) := lintegral_indicator_one hsm

end SmallParameterStandardMap.TwoPeak.R18
