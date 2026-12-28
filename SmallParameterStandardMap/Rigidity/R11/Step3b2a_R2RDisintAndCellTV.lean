module

public import SmallParameterStandardMap.Rigidity.R11.Step3a3b_DerivativeIdentityEq6
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-!
# Track 5 (`R11`, Stage 3b2a): `L¹` Translation Continuity, Cell TV Bound, and `ℝ² × ℝ` Disintegration

1. `lintegral_enorm_sub_translate_tendsto_zero`: `L¹` continuity of horizontal translation
   `(z, u) ↦ (z - h • v, u)` on `(ℝ × ℝ) × ℝ` with respect to Lebesgue `volume`.
2. `cellTranslate` and `cellTranslate_tv_le`: rigid translation on a Borel cell `A ⊆ (ℝ × ℝ) × ℝ`
   (falling back to the identity when leaving `A`) has total variation error `≤ 3 * Δ_h` and
   failure mass `≤ Δ_h`, where `Δ_h` is the `L¹` translation error of the restricted density.
3. Exact `ℝ² × ℝ` disintegration of `F.μ` over a `GraphDecomp C`:
   `chartLift`, `pieceBaseSet`, `pieceEvent`, `codeOfPiece`, `pieceLift`, `pieceDensity`,
   `lintegral_F_eq_tsum_R2R`, and `F_restrict_pieceEvent`.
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

/-! ### 1. `L¹` Translation Continuity on `(ℝ × ℝ) × ℝ` -/

/-- Horizontal translation `(z, u) ↦ (z + w, u)` preserves `volume` on `(ℝ × ℝ) × ℝ`. -/
lemma measurePreserving_horizAdd (w : ℝ × ℝ) :
    MeasurePreserving (fun zu : (ℝ × ℝ) × ℝ => (zu.1 + w, zu.2))
      (volume : Measure ((ℝ × ℝ) × ℝ)) (volume : Measure ((ℝ × ℝ) × ℝ)) := by
  have h1 : MeasurePreserving (fun z : ℝ × ℝ => z + w)
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) :=
    measurePreserving_add_right volume w
  exact h1.prod (MeasurePreserving.id volume)

/-- Horizontal translation `(z, u) ↦ (z - w, u)` preserves `volume` on `(ℝ × ℝ) × ℝ`. -/
lemma measurePreserving_horizSub (w : ℝ × ℝ) :
    MeasurePreserving (fun zu : (ℝ × ℝ) × ℝ => (zu.1 - w, zu.2))
      (volume : Measure ((ℝ × ℝ) × ℝ)) (volume : Measure ((ℝ × ℝ) × ℝ)) := by
  simpa only [sub_eq_add_neg] using measurePreserving_horizAdd (-w)

/-- For any integrable `f : (ℝ × ℝ) × ℝ → ℝ` and `v : ℝ × ℝ`, the `L¹` translation error
`∫⁻ zu, ‖f (zu.1 - h • v, zu.2) - f zu‖ₑ ∂volume` tends to `0` as `h → 0`. -/
lemma lintegral_enorm_sub_translate_tendsto_zero {f : (ℝ × ℝ) × ℝ → ℝ}
    (hf : Integrable f (volume : Measure ((ℝ × ℝ) × ℝ))) (v : ℝ × ℝ) :
    Tendsto (fun h : ℝ =>
        ∫⁻ zu : (ℝ × ℝ) × ℝ, ‖f (zu.1 - h • v, zu.2) - f zu‖ₑ ∂volume)
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- Approximate `f` in `L¹` by a continuous compactly supported function `g`
  have hε3 : ε / 3 ≠ 0 := by
    intro h0
    have := ENNReal.div_eq_zero_iff.mp h0
    rcases this with h | h
    · exact hε.ne' h
    · norm_num at h
  obtain ⟨g, hg_supp, hg_approx, hg_cont, _⟩ :=
    hf.exists_hasCompactSupport_lintegral_sub_le hε3
  have hg_unif : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  -- Compact enlargement `K'` containing `tsupport g` and all translates for `|h| ≤ 1`
  let K : Set ((ℝ × ℝ) × ℝ) := tsupport g
  have hK_comp : IsCompact K := hg_supp
  let K_enlarge : Set ((ℝ × ℝ) × ℝ) :=
    (fun p : ℝ × ((ℝ × ℝ) × ℝ) => ((p.2.1.1 + p.1 * v.1, p.2.1.2 + p.1 * v.2), p.2.2)) ''
      (Icc (-1 : ℝ) 1 ×ˢ K)
  have hK'_comp : IsCompact K_enlarge := by
    have hcont_m : Continuous (fun p : ℝ × ((ℝ × ℝ) × ℝ) =>
        ((p.2.1.1 + p.1 * v.1, p.2.1.2 + p.1 * v.2), p.2.2)) :=
      (((continuous_fst.comp (continuous_fst.comp continuous_snd)).add
          (continuous_fst.mul continuous_const)).prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_snd)).add
          (continuous_fst.mul continuous_const))).prodMk
        (continuous_snd.comp continuous_snd)
    exact (isCompact_Icc.prod hK_comp).image hcont_m
  have hK'_fin : volume K_enlarge < ⊤ := hK'_comp.measure_lt_top
  let M : ℝ≥0∞ := volume K_enlarge + 1
  have hM_pos : 0 < M := by dsimp [M]; exact lt_of_lt_of_le zero_lt_one le_add_self
  have hM_ne_top : M ≠ ⊤ := by dsimp [M]; exact ENNReal.add_ne_top.mpr ⟨hK'_fin.ne, ENNReal.one_ne_top⟩
  let η_e : ℝ≥0∞ := min (ε / (3 * M)) 1
  have hη_pos : 0 < η_e := by
    refine lt_min ?_ zero_lt_one
    exact ENNReal.div_pos hε.ne' (ENNReal.mul_ne_top (by norm_num) hM_ne_top)
  have hη_ne_top : η_e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let η : ℝ := η_e.toReal
  have hη_real_pos : 0 < η := ENNReal.toReal_pos hη_pos.ne' hη_ne_top
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuous_iff.mp hg_unif η hη_real_pos
  -- Choose `r₀ > 0` small enough that `|h| < r₀` implies `|h| ≤ 1` and `dist (z - h•v, u) (z, u) < δ`
  let r₀ : ℝ := min 1 (δ / (‖v‖ + 1))
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh_le1 : |h| ≤ 1 := (hh.trans_le (min_le_left _ _)).le
  have hh_v : ‖h • v‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hlt : |h| < δ / (‖v‖ + 1) := hh.trans_le (min_le_right _ _)
    have hmul : |h| * (‖v‖ + 1) < δ := (lt_div_iff₀ (by positivity)).mp hlt
    nlinarith [abs_nonneg h, norm_nonneg v]
  -- Step 1: Uniform bound on `∫⁻ zu, ‖g (zu.1 - h • v, zu.2) - g zu‖ₑ ∂volume`
  have hg_shift_le : ∫⁻ zu : (ℝ × ℝ) × ℝ, ‖g (zu.1 - h • v, zu.2) - g zu‖ₑ ∂volume ≤ ε / 3 := by
    have hpt : ∀ zu : (ℝ × ℝ) × ℝ,
        ‖g (zu.1 - h • v, zu.2) - g zu‖ₑ ≤ K_enlarge.indicator (fun _ => η_e) zu := fun zu => by
      by_cases hmem : zu ∈ K_enlarge
      · rw [indicator_of_mem hmem]
        have hd : dist (zu.1 - h • v, zu.2) zu < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, sub_sub_cancel_left,
            norm_neg]
          exact hh_v
        have hlt := hδ_unif hd
        rw [Real.dist_eq] at hlt
        have h1 : ‖g (zu.1 - h • v, zu.2) - g zu‖ₑ ≤ ENNReal.ofReal η := by
          rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hlt.le
        simpa only [η, ENNReal.ofReal_toReal hη_ne_top] using h1
      · rw [indicator_of_notMem hmem]
        have h1 : zu ∉ K := fun hzK => hmem ⟨(0, zu), ⟨⟨by norm_num, by norm_num⟩, hzK⟩, by simp⟩
        have h2 : (zu.1 - h • v, zu.2) ∉ K := fun hzK => hmem
          ⟨(h, (zu.1 - h • v, zu.2)), ⟨⟨by linarith [(abs_le.mp hh_le1).1], (abs_le.mp hh_le1).2⟩, hzK⟩,
            by ext <;> simp [smul_eq_mul]⟩
        have hg1 : g zu = 0 := image_eq_zero_of_notMem_tsupport h1
        have hg2 : g (zu.1 - h • v, zu.2) = 0 := image_eq_zero_of_notMem_tsupport h2
        simp [hg1, hg2]
    calc ∫⁻ zu, ‖g (zu.1 - h • v, zu.2) - g zu‖ₑ ∂volume
        ≤ ∫⁻ zu, K_enlarge.indicator (fun _ => η_e) zu ∂volume := lintegral_mono hpt
      _ = η_e * volume K_enlarge := by
          rw [lintegral_indicator hK'_comp.isClosed.measurableSet, setLIntegral_const]
      _ ≤ (ε / (3 * M)) * M :=
          mul_le_mul' (min_le_left _ _) (le_self_add)
      _ = ε / 3 := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            mul_comm (3⁻¹ * M⁻¹) ε, mul_assoc ε, mul_assoc (3⁻¹ : ℝ≥0∞),
            ENNReal.inv_mul_cancel hM_pos.ne' hM_ne_top, mul_one, mul_comm ε,
            ← ENNReal.div_eq_inv_mul]
  -- Step 2: Translation invariance on `∫⁻ zu, ‖f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)‖ₑ`
  have hfg_shift : ∫⁻ zu : (ℝ × ℝ) × ℝ, ‖f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)‖ₑ ∂volume ≤ ε / 3 := by
    have hmp := measurePreserving_horizSub (h • v)
    have heq := hmp.lintegral_comp_emb (f := fun zu : (ℝ × ℝ) × ℝ => ‖f zu - g zu‖ₑ)
      (Homeomorph.prodCongr (Homeomorph.subRight (h • v)) (Homeomorph.refl ℝ)).measurableEmbedding
    change ∫⁻ zu : (ℝ × ℝ) × ℝ, ‖f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)‖ₑ ∂volume =
      ∫⁻ zu : (ℝ × ℝ) × ℝ, ‖f zu - g zu‖ₑ ∂volume at heq
    rw [heq]; exact hg_approx
  -- Step 3: Triangle inequality
  have htri : ∀ zu : (ℝ × ℝ) × ℝ,
      ‖f (zu.1 - h • v, zu.2) - f zu‖ₑ ≤
        ‖f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)‖ₑ +
        ‖g (zu.1 - h • v, zu.2) - g zu‖ₑ +
        ‖f zu - g zu‖ₑ := fun zu => by
    have heq : f (zu.1 - h • v, zu.2) - f zu =
        (f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)) +
        ((g (zu.1 - h • v, zu.2) - g zu) + (g zu - f zu)) := by ring
    rw [heq]
    calc ‖(f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)) +
            ((g (zu.1 - h • v, zu.2) - g zu) + (g zu - f zu))‖ₑ
        ≤ ‖f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)‖ₑ +
            ‖(g (zu.1 - h • v, zu.2) - g zu) + (g zu - f zu)‖ₑ := enorm_add_le _ _
      _ ≤ ‖f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)‖ₑ +
            (‖g (zu.1 - h • v, zu.2) - g zu‖ₑ + ‖g zu - f zu‖ₑ) :=
          add_le_add_right (enorm_add_le _ _) _
      _ = ‖f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)‖ₑ +
            ‖g (zu.1 - h • v, zu.2) - g zu‖ₑ + ‖f zu - g zu‖ₑ := by
          rw [← enorm_neg (g zu - f zu), neg_sub, add_assoc]
  have hsum3 : ε / 3 + ε / 3 + ε / 3 = ε := by
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    have : ε + ε + ε = 3 * ε := by
      rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
    rw [this, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  have hsub_m : Measurable (fun zu : (ℝ × ℝ) × ℝ => (zu.1 - h • v, zu.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have h1_m : AEMeasurable (fun zu : (ℝ × ℝ) × ℝ => ‖f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)‖ₑ) volume :=
    ((hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_horizSub (h • v))).sub
      (hg_cont.measurable.comp hsub_m).aestronglyMeasurable).enorm
  have h2_m : AEMeasurable (fun zu : (ℝ × ℝ) × ℝ => ‖g (zu.1 - h • v, zu.2) - g zu‖ₑ) volume :=
    ((hg_cont.measurable.comp hsub_m).sub hg_cont.measurable).aestronglyMeasurable.enorm
  have h3_m : AEMeasurable (fun zu : (ℝ × ℝ) × ℝ => ‖f zu - g zu‖ₑ) volume :=
    (hf.aestronglyMeasurable.sub hg_cont.measurable.aestronglyMeasurable).enorm
  calc ∫⁻ zu : (ℝ × ℝ) × ℝ, ‖f (zu.1 - h • v, zu.2) - f zu‖ₑ ∂volume
      ≤ ∫⁻ zu : (ℝ × ℝ) × ℝ, (‖f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)‖ₑ +
          ‖g (zu.1 - h • v, zu.2) - g zu‖ₑ + ‖f zu - g zu‖ₑ) ∂volume := lintegral_mono htri
    _ = (∫⁻ zu : (ℝ × ℝ) × ℝ, ‖f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)‖ₑ ∂volume) +
          (∫⁻ zu : (ℝ × ℝ) × ℝ, ‖g (zu.1 - h • v, zu.2) - g zu‖ₑ ∂volume) +
          (∫⁻ zu : (ℝ × ℝ) × ℝ, ‖f zu - g zu‖ₑ ∂volume) := by
        rw [lintegral_add_left' (f := fun zu : (ℝ × ℝ) × ℝ =>
              ‖f (zu.1 - h • v, zu.2) - g (zu.1 - h • v, zu.2)‖ₑ + ‖g (zu.1 - h • v, zu.2) - g zu‖ₑ)
            (h1_m.add h2_m),
          lintegral_add_left' h1_m]
    _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add hfg_shift hg_shift_le) hg_approx
    _ = ε := hsum3

/-! ### 2. Rigid Cell Translation Map and Exact Total Variation Bound -/

/-- Rigid horizontal translation by `w : ℝ × ℝ` on a Borel cell `A ⊆ (ℝ × ℝ) × ℝ`,
falling back to the identity whenever `(z + w, u) ∉ A`. -/
def cellTranslate (A : Set ((ℝ × ℝ) × ℝ)) (w : ℝ × ℝ) (zu : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  if zu ∈ A ∧ (zu.1 + w, zu.2) ∈ A then (zu.1 + w, zu.2) else zu

lemma measurable_cellTranslate {A : Set ((ℝ × ℝ) × ℝ)} (hA : MeasurableSet A) (w : ℝ × ℝ) :
    Measurable (cellTranslate A w) := by
  have hshift : Measurable (fun zu : (ℝ × ℝ) × ℝ => (zu.1 + w, zu.2)) :=
    (measurable_fst.add measurable_const).prodMk measurable_snd
  exact Measurable.ite (hA.inter (hshift hA)) hshift measurable_id

/-- Exact failure-mass and total variation bounds for `cellTranslate A w` on a finite-density
measure `μ = volume.withDensity g` supported on `A`. -/
lemma cellTranslate_tv_le {A : Set ((ℝ × ℝ) × ℝ)} (hA : MeasurableSet A) (w : ℝ × ℝ)
    {g : (ℝ × ℝ) × ℝ → ℝ≥0∞} (hg_m : Measurable g) (hg_fin : ∫⁻ zu, g zu ∂volume < ⊤)
    (hg_supp : ∀ zu, zu ∉ A → g zu = 0) :
    let μ : Measure ((ℝ × ℝ) × ℝ) := (volume : Measure ((ℝ × ℝ) × ℝ)).withDensity g
    let Δ : ℝ≥0∞ := ∫⁻ zu : (ℝ × ℝ) × ℝ, ‖(g (zu.1 - w, zu.2)).toReal - (g zu).toReal‖ₑ ∂volume
    μ { zu | zu ∈ A ∧ (zu.1 + w, zu.2) ∉ A } ≤ Δ ∧
    ∀ E : Set ((ℝ × ℝ) × ℝ), MeasurableSet E →
      (μ.map (cellTranslate A w)) E ≤ μ E + 2 * Δ ∧
      μ E ≤ (μ.map (cellTranslate A w)) E + 2 * Δ := by
  intro μ Δ
  have hg_lt_top : ∀ᵐ zu ∂(volume : Measure ((ℝ × ℝ) × ℝ)), g zu < ⊤ :=
    ae_lt_top hg_m hg_fin.ne
  have hg_shift_lt_top : ∀ᵐ zu ∂(volume : Measure ((ℝ × ℝ) × ℝ)), g (zu.1 - w, zu.2) < ⊤ := by
    have hmp := measurePreserving_horizSub w
    exact hmp.quasiMeasurePreserving.ae hg_lt_top
  have hshift_m : Measurable (fun zu : (ℝ × ℝ) × ℝ => (zu.1 + w, zu.2)) :=
    (measurable_fst.add measurable_const).prodMk measurable_snd
  have hsub_m : Measurable (fun zu : (ℝ × ℝ) × ℝ => (zu.1 - w, zu.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  let S_good : Set ((ℝ × ℝ) × ℝ) := { zu | zu ∈ A ∧ (zu.1 + w, zu.2) ∈ A }
  let S_fail : Set ((ℝ × ℝ) × ℝ) := { zu | zu ∈ A ∧ (zu.1 + w, zu.2) ∉ A }
  let S_img : Set ((ℝ × ℝ) × ℝ) := { zu | zu ∈ A ∧ (zu.1 - w, zu.2) ∈ A }
  have hSg_m : MeasurableSet S_good := hA.inter (hshift_m hA)
  have hSf_m : MeasurableSet S_fail := hA.inter (hshift_m hA).compl
  have hSi_m : MeasurableSet S_img := hA.inter (hsub_m hA)
  have hdiff_enorm : ∀ {a b : ℝ≥0∞}, a < ⊤ → b < ⊤ → a ≤ b + ‖a.toReal - b.toReal‖ₑ := by
    intro a b ha hb
    calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha.ne).symm
      _ ≤ ENNReal.ofReal (b.toReal + |a.toReal - b.toReal|) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (a.toReal - b.toReal)])
      _ = b + ‖a.toReal - b.toReal‖ₑ := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _), ENNReal.ofReal_toReal hb.ne,
            Real.enorm_eq_ofReal_abs]
  -- Failure mass bound: `μ S_fail ≤ Δ`
  have hfail_le : μ S_fail ≤ Δ := by
    rw [withDensity_apply g hSf_m]
    have hΔ_eq : Δ = ∫⁻ zu : (ℝ × ℝ) × ℝ, ‖(g zu).toReal - (g (zu.1 + w, zu.2)).toReal‖ₑ ∂volume := by
      have heq := (measurePreserving_horizAdd w).lintegral_comp_emb
        (f := fun zu : (ℝ × ℝ) × ℝ => ‖(g (zu.1 - w, zu.2)).toReal - (g zu).toReal‖ₑ)
        (Homeomorph.prodCongr (Homeomorph.addRight w) (Homeomorph.refl ℝ)).measurableEmbedding
      dsimp only [Δ]; rw [← heq]
      refine lintegral_congr fun zu => ?_
      simp only [add_sub_cancel_right]
    rw [hΔ_eq]
    have hle_ae : ∀ᵐ zu ∂(volume : Measure ((ℝ × ℝ) × ℝ)),
        S_fail.indicator g zu ≤ ‖(g zu).toReal - (g (zu.1 + w, zu.2)).toReal‖ₑ := by
      filter_upwards [hg_lt_top] with zu hzu
      by_cases h : zu ∈ S_fail
      · rw [indicator_of_mem h, hg_supp _ h.2, ENNReal.toReal_zero, sub_zero,
          Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hzu.ne]
      · simp [h]
    rw [← lintegral_indicator hSf_m]
    exact lintegral_mono_ae hle_ae
  -- Similarly, `μ (A \ S_img) ≤ Δ`
  have hmiss_le : μ (A \ S_img) ≤ Δ := by
    have hAm : MeasurableSet (A \ S_img) := hA.diff hSi_m
    rw [withDensity_apply g hAm, ← lintegral_indicator hAm]
    refine lintegral_mono_ae ?_
    filter_upwards [hg_lt_top] with zu hzu
    by_cases h : zu ∈ A \ S_img
    · have hnot : (zu.1 - w, zu.2) ∉ A := fun hm => h.2 ⟨h.1, hm⟩
      rw [indicator_of_mem h, hg_supp _ hnot, ENNReal.toReal_zero, zero_sub,
        Real.enorm_eq_ofReal_abs, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hzu.ne]
    · simp [h]
  refine ⟨hfail_le, fun E hE => ?_⟩
  -- Decompose `(μ.map (cellTranslate A w)) E` into `S_good` (shifted) + `S_fail` (unmoved)
  have hpre : cellTranslate A w ⁻¹' E ∩ A =
      (((fun zu : (ℝ × ℝ) × ℝ => (zu.1 + w, zu.2)) ⁻¹' (E ∩ S_img)) ∩ S_good) ∪ (E ∩ S_fail) := by
    ext zu; simp only [mem_inter_iff, mem_preimage, mem_union, cellTranslate, S_good, S_fail, S_img,
      mem_ofPred_eq]
    by_cases h1 : zu ∈ A ∧ (zu.1 + w, zu.2) ∈ A
    · simp only [h1, add_sub_cancel_right]; tauto
    · simp only [h1, ↓reduceIte]; tauto
  have hmap_eq : (μ.map (cellTranslate A w)) E =
      (∫⁻ zu in E ∩ S_img, g (zu.1 - w, zu.2) ∂volume) + μ (E ∩ S_fail) := by
    rw [Measure.map_apply (measurable_cellTranslate hA w) hE]
    have hsupp_eq : μ (cellTranslate A w ⁻¹' E) = μ (cellTranslate A w ⁻¹' E ∩ A) := by
      rw [withDensity_apply g ((measurable_cellTranslate hA w) hE),
        withDensity_apply g (((measurable_cellTranslate hA w) hE).inter hA),
        ← lintegral_indicator ((measurable_cellTranslate hA w) hE),
        ← lintegral_indicator (((measurable_cellTranslate hA w) hE).inter hA)]
      refine lintegral_congr fun zu => ?_
      by_cases hzuA : zu ∈ A
      · by_cases hzuE : cellTranslate A w zu ∈ E <;> simp [hzuA, hzuE]
      · simp [hzuA, hg_supp zu hzuA]
    rw [hsupp_eq, hpre, measure_union]
    · congr 1
      have hpre_eq : ((fun zu : (ℝ × ℝ) × ℝ => (zu.1 + w, zu.2)) ⁻¹' (E ∩ S_img)) ∩ S_good =
          (fun zu : (ℝ × ℝ) × ℝ => (zu.1 + w, zu.2)) ⁻¹' (E ∩ S_img) := by
        ext zu; simp only [mem_inter_iff, mem_preimage, S_img, S_good, mem_ofPred_eq,
          add_sub_cancel_right]; tauto
      rw [hpre_eq, withDensity_apply g (hshift_m (hE.inter hSi_m)),
        ← lintegral_indicator (hshift_m (hE.inter hSi_m)), ← lintegral_indicator (hE.inter hSi_m)]
      have heq := (measurePreserving_horizSub w).lintegral_comp_emb
        (f := fun zu => ((fun x : (ℝ × ℝ) × ℝ => (x.1 + w, x.2)) ⁻¹' (E ∩ S_img)).indicator g zu)
        (Homeomorph.prodCongr (Homeomorph.subRight w) (Homeomorph.refl ℝ)).measurableEmbedding
      rw [← heq]; refine lintegral_congr fun zu => ?_
      have hp : (zu.1 - w + w, zu.2) = zu := Prod.ext (sub_add_cancel zu.1 w) rfl
      rw [Set.indicator_apply, Set.indicator_apply, mem_preimage, hp]
      by_cases h : zu ∈ E ∩ S_img <;> simp [h]
    · rw [Set.disjoint_left]; rintro zu ⟨_, h1⟩ ⟨_, h2⟩; exact h2.2 h1.2
    · exact hE.inter hSf_m
  -- Compare `μ E` with `(∫⁻ zu in E ∩ S_img, g zu) + μ (E ∩ (A \ S_img))`
  have hμE_eq : μ E = (∫⁻ zu in E ∩ S_img, g zu ∂volume) + μ (E ∩ (A \ S_img)) := by
    have hsupp_eq : μ E = μ (E ∩ A) := by
      rw [withDensity_apply g hE, withDensity_apply g (hE.inter hA),
        ← lintegral_indicator hE, ← lintegral_indicator (hE.inter hA)]
      refine lintegral_congr fun zu => ?_
      by_cases hzuA : zu ∈ A
      · by_cases hzuE : zu ∈ E <;> simp [hzuA, hzuE]
      · simp [hzuA, hg_supp zu hzuA]
    have hsplit : E ∩ A = (E ∩ S_img) ∪ (E ∩ (A \ S_img)) := by
      ext zu; simp only [mem_inter_iff, mem_union, Set.mem_sdiff, S_img, mem_ofPred_eq]; tauto
    rw [hsupp_eq, hsplit, measure_union]
    · rw [withDensity_apply g (hE.inter hSi_m)]
    · rw [Set.disjoint_left]; rintro zu ⟨_, h1⟩ ⟨_, _, h2⟩; exact h2 h1
    · exact hE.inter (hA.diff hSi_m)
  -- Pointwise a.e. comparison on `E ∩ S_img`
  have h1 : ∫⁻ zu in E ∩ S_img, g (zu.1 - w, zu.2) ∂volume ≤
      (∫⁻ zu in E ∩ S_img, g zu ∂volume) + Δ := by
    have hle : ∀ᵐ zu ∂(volume.restrict (E ∩ S_img)),
        g (zu.1 - w, zu.2) ≤ g zu + ‖(g (zu.1 - w, zu.2)).toReal - (g zu).toReal‖ₑ := by
      filter_upwards [ae_restrict_of_ae hg_shift_lt_top, ae_restrict_of_ae hg_lt_top] with zu h1 h2
      exact hdiff_enorm h1 h2
    calc ∫⁻ zu in E ∩ S_img, g (zu.1 - w, zu.2) ∂volume
        ≤ ∫⁻ zu in E ∩ S_img, (g zu + ‖(g (zu.1 - w, zu.2)).toReal - (g zu).toReal‖ₑ) ∂volume :=
          lintegral_mono_ae hle
      _ = (∫⁻ zu in E ∩ S_img, g zu ∂volume) +
            ∫⁻ zu in E ∩ S_img, ‖(g (zu.1 - w, zu.2)).toReal - (g zu).toReal‖ₑ ∂volume :=
          lintegral_add_left hg_m _
      _ ≤ (∫⁻ zu in E ∩ S_img, g zu ∂volume) + Δ :=
          add_le_add_right (setLIntegral_le_lintegral _ _) _
  have h2 : ∫⁻ zu in E ∩ S_img, g zu ∂volume ≤
      (∫⁻ zu in E ∩ S_img, g (zu.1 - w, zu.2) ∂volume) + Δ := by
    have hle : ∀ᵐ zu ∂(volume.restrict (E ∩ S_img)),
        g zu ≤ g (zu.1 - w, zu.2) + ‖(g (zu.1 - w, zu.2)).toReal - (g zu).toReal‖ₑ := by
      filter_upwards [ae_restrict_of_ae hg_shift_lt_top, ae_restrict_of_ae hg_lt_top] with zu h1 h2
      have := hdiff_enorm h2 h1
      rwa [← enorm_neg, neg_sub] at this
    calc ∫⁻ zu in E ∩ S_img, g zu ∂volume
        ≤ ∫⁻ zu in E ∩ S_img, (g (zu.1 - w, zu.2) + ‖(g (zu.1 - w, zu.2)).toReal - (g zu).toReal‖ₑ) ∂volume :=
          lintegral_mono_ae hle
      _ = (∫⁻ zu in E ∩ S_img, g (zu.1 - w, zu.2) ∂volume) +
            ∫⁻ zu in E ∩ S_img, ‖(g (zu.1 - w, zu.2)).toReal - (g zu).toReal‖ₑ ∂volume :=
          lintegral_add_left (hg_m.comp hsub_m) _
      _ ≤ (∫⁻ zu in E ∩ S_img, g (zu.1 - w, zu.2) ∂volume) + Δ :=
          add_le_add_right (setLIntegral_le_lintegral _ _) _
  have h2Δ : Δ + Δ = 2 * Δ := by rw [two_mul]
  constructor
  · calc (μ.map (cellTranslate A w)) E
        = (∫⁻ zu in E ∩ S_img, g (zu.1 - w, zu.2) ∂volume) + μ (E ∩ S_fail) := hmap_eq
      _ ≤ ((∫⁻ zu in E ∩ S_img, g zu ∂volume) + Δ) + μ S_fail :=
          add_le_add h1 (measure_mono inter_subset_right)
      _ ≤ (μ E + Δ) + Δ := add_le_add (add_le_add_left (by rw [hμE_eq]; exact le_self_add) Δ) hfail_le
      _ = μ E + 2 * Δ := by rw [add_assoc, h2Δ]
  · calc μ E = (∫⁻ zu in E ∩ S_img, g zu ∂volume) + μ (E ∩ (A \ S_img)) := hμE_eq
      _ ≤ ((∫⁻ zu in E ∩ S_img, g (zu.1 - w, zu.2) ∂volume) + Δ) + μ (A \ S_img) :=
          add_le_add h2 (measure_mono inter_subset_right)
      _ ≤ ((μ.map (cellTranslate A w)) E + Δ) + Δ :=
          add_le_add (add_le_add_left (by rw [hmap_eq]; exact le_self_add) Δ) hmiss_le
      _ = (μ.map (cellTranslate A w)) E + 2 * Δ := by rw [add_assoc, h2Δ]

/-! ### 3. Local Chart Lift `chartLift` and `orientedArea` Disintegration on `ℝ²` -/

/-- Centered measurable lift `RadianTorus → Ioc (z₀.1 - π) (z₀.1 + π) × Ioc (z₀.2 - π) (z₀.2 + π)`. -/
def chartLift (z₀ : ℝ × ℝ) (w : RadianTorus) : ℝ × ℝ :=
  ((AddCircle.measurableEquivIoc (2 * Real.pi) (z₀.1 - Real.pi) w.1 : ℝ),
   (AddCircle.measurableEquivIoc (2 * Real.pi) (z₀.2 - Real.pi) w.2 : ℝ))

lemma measurable_chartLift (z₀ : ℝ × ℝ) : Measurable (chartLift z₀) :=
  (measurable_subtypeVal.comp ((AddCircle.measurableEquivIoc (2 * Real.pi) (z₀.1 - Real.pi)).measurable.comp
    measurable_fst)).prodMk
  (measurable_subtypeVal.comp ((AddCircle.measurableEquivIoc (2 * Real.pi) (z₀.2 - Real.pi)).measurable.comp
    measurable_snd))

lemma radianLiftProj_chartLift (z₀ : ℝ × ℝ) (w : RadianTorus) :
    radianLiftProj (chartLift z₀ w) = w :=
  Prod.ext (AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := z₀.1 - Real.pi))
    (AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := z₀.2 - Real.pi))

lemma chartLift_radianLiftProj_of_norm2_le_one {z₀ z : ℝ × ℝ} (h : norm2 (z - z₀) ≤ 1) :
    chartLift z₀ (radianLiftProj z) = z := by
  have hpi : (1 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  have h1 : |z.1 - z₀.1| ≤ 1 := by
    have hsq : (z.1 - z₀.1) ^ 2 ≤ norm2 (z - z₀) ^ 2 := by
      unfold norm2; rw [Real.sq_sqrt (by unfold normSq2; positivity)]; unfold normSq2; simp; linarith [sq_nonneg (z.2 - z₀.2)]
    exact (abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)).trans h
  have h2 : |z.2 - z₀.2| ≤ 1 := by
    have hsq : (z.2 - z₀.2) ^ 2 ≤ norm2 (z - z₀) ^ 2 := by
      unfold norm2; rw [Real.sq_sqrt (by unfold normSq2; positivity)]; unfold normSq2; simp; linarith [sq_nonneg (z.1 - z₀.1)]
    exact (abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)).trans h
  have hm1 : z.1 ∈ Ioc (z₀.1 - Real.pi) ((z₀.1 - Real.pi) + 2 * Real.pi) := by
    rw [abs_le] at h1; constructor <;> linarith
  have hm2 : z.2 ∈ Ioc (z₀.2 - Real.pi) ((z₀.2 - Real.pi) + 2 * Real.pi) := by
    rw [abs_le] at h2; constructor <;> linarith
  exact Prod.ext (AddCircle.equivIoc_coe_of_mem hm1) (AddCircle.equivIoc_coe_of_mem hm2)

/-- Constant relating `radianArea` on `RadianTorus` to `volume` on a `2π × 2π` square in `ℝ × ℝ`. -/
def cRadArea : ℝ≥0∞ := (ENNReal.ofReal (2 * Real.pi))⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹

/-- Exact change of variables from `radianArea` to `volume` on `Ioc (z₀.1 - π) (z₀.1 + π) ×ˢ ...`. -/
lemma lintegral_radianArea_eq_chart (z₀ : ℝ × ℝ) {f : RadianTorus → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂radianArea =
      cRadArea * ∫⁻ z in Ioc (z₀.1 - Real.pi) (z₀.1 + Real.pi) ×ˢ
        Ioc (z₀.2 - Real.pi) (z₀.2 + Real.pi), f (radianLiftProj z) ∂volume := by
  have hmp1 := AddCircle.measurePreserving_mk (2 * Real.pi) (z₀.1 - Real.pi)
  have hmp2 := AddCircle.measurePreserving_mk (2 * Real.pi) (z₀.2 - Real.pi)
  have heq1 : (z₀.1 - Real.pi) + 2 * Real.pi = z₀.1 + Real.pi := by ring
  have heq2 : (z₀.2 - Real.pi) + 2 * Real.pi = z₀.2 + Real.pi := by ring
  rw [heq1] at hmp1; rw [heq2] at hmp2
  have hmp := hmp1.prod hmp2
  have hrad_eq : radianArea = cRadArea • ((volume : Measure RadianCircle).prod (volume : Measure RadianCircle)) := by
    unfold radianArea radianHaar cRadArea
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [hrad_eq, lintegral_smul_measure, smul_eq_mul]
  congr 1
  have hmap : ((volume : Measure (ℝ × ℝ)).restrict
      (Ioc (z₀.1 - Real.pi) (z₀.1 + Real.pi) ×ˢ Ioc (z₀.2 - Real.pi) (z₀.2 + Real.pi))).map radianLiftProj =
      (volume : Measure RadianCircle).prod (volume : Measure RadianCircle) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hmp.map_eq
  rw [← hmap, lintegral_map hf (by
    exact (AddCircle.measurable_mk'.comp measurable_fst).prodMk (AddCircle.measurable_mk'.comp measurable_snd))]

/-! ### 4. Exact `ℝ² × ℝ` Disintegration of `F.μ` over `GraphDecomp C` -/

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

/-- Fixed reference center `z₀` in `D.E_base n` (or `(0, 0)` if empty). -/
def pieceCenter (n : ℕ) : ℝ × ℝ :=
  if h : (D.E_base n).Nonempty then Classical.choose h else (0, 0)

/-- Chart embedding `ℝ × ℝ → orientedBase` for piece `n`. -/
def chartMap (n : ℕ) (z : ℝ × ℝ) : (Fin L₁.schedule.period × RadianTorus) × Bool :=
  (((D.P n).i₁, radianLiftProj z), (D.P n).o₁)

lemma measurable_chartMap (n : ℕ) : Measurable (D.chartMap n) :=
  (measurable_const.prodMk
    ((AddCircle.measurable_mk'.comp measurable_fst).prodMk
      (AddCircle.measurable_mk'.comp measurable_snd))).prodMk measurable_const

/-- Borel lift domain `B_n ⊆ D.E_base n ⊆ ℝ × ℝ` corresponding to `D.S n` with target in `fundDomCode`. -/
def pieceBaseSet (n : ℕ) : Set (ℝ × ℝ) :=
  { z | z ∈ D.E_base n ∧ D.chartMap n z ∈ D.S n ∧ D.Θ n (D.chartMap n z) ∈ fundDomCode γ }

lemma measurableSet_pieceBaseSet (n : ℕ) : MeasurableSet (D.pieceBaseSet n) := by
  have hcomp : IsCompact (D.E_base n) := (D.P n).K_compact.image_of_continuousOn (D.P n).z₁_cont
  exact hcomp.isClosed.measurableSet.inter
    (((D.measurable_chartMap n) (D.measurableSet_S n)).inter
      (((D.Θ_meas n).comp (D.measurable_chartMap n)) (measurableSet_fundDomCode γ)))

lemma norm2_sub_pieceCenter_le_one {n : ℕ} {z : ℝ × ℝ} (hz : z ∈ D.E_base n) :
    norm2 (z - D.pieceCenter n) ≤ 1 := by
  have hne : (D.E_base n).Nonempty := ⟨z, hz⟩
  have hmem : D.pieceCenter n ∈ D.E_base n := by
    unfold pieceCenter; simp only [hne, ↓reduceDIte]; exact Classical.choose_spec hne
  rcases hz with ⟨x, hx, rfl⟩
  rcases hmem with ⟨x₀, hx₀, hx₀_eq⟩
  rw [← hx₀_eq]
  exact (D.hP_lip n x₀ hx₀ x hx).2.1

/-- Explicit `ℝ² × ℝ → CrossingCode × CrossingCode` embedding for piece `n`. -/
def codeOfPiece (n : ℕ) (zu : (ℝ × ℝ) × ℝ) : CrossingCode × CrossingCode :=
  let q := D.chartMap n zu.1
  (coordToCode L₁ (q, zu.2 + logNormStableVel L₁.scale L₁.schedule q),
   codeToFund γ (codeHeightShift zu.2 (D.Θ n q)))

lemma measurable_codeOfPiece (n : ℕ) : Measurable (D.codeOfPiece n) := by
  have hq : Measurable (fun zu : (ℝ × ℝ) × ℝ => D.chartMap n zu.1) :=
    (D.measurable_chartMap n).comp measurable_fst
  have hu : Measurable (fun zu : (ℝ × ℝ) × ℝ => zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)) :=
    measurable_snd.add ((measurable_logNormStableVel L₁.scale L₁.schedule).comp hq)
  exact ((measurable_coordToCode L₁).comp (hq.prodMk hu)).prodMk
    ((measurable_codeToFund γ).comp (measurable_codeHeightShift_uncurry.comp
      (measurable_snd.prodMk ((D.Θ_meas n).comp hq))))

/-- Compensated pair map `p ↦ (q, W)` used to identify the disjoint graph piece events. -/
def toCompPair (_D : GraphDecomp C) (p : CrossingCode × CrossingCode) :
    ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode :=
  let y := compMap γ L₁ (codeToCoord L₁ p.1, p.2)
  (y.1.1, y.2)

lemma measurable_toCompPair (_D : GraphDecomp C) : Measurable (_D.toCompPair) := by
  have h1 : Measurable (fun p : CrossingCode × CrossingCode => compMap γ L₁ (codeToCoord L₁ p.1, p.2)) :=
    (measurable_compMap γ L₁).comp (((measurable_codeToCoord L₁).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_fst.comp (measurable_fst.comp h1)).prodMk (measurable_snd.comp h1)

private lemma G_disjoint_3b2 {n m : ℕ} (hnm : n ≠ m) : Disjoint (D.G n) (D.G m) := by
  rw [Set.disjoint_left]
  intro x hxn hxm
  rw [D.G_eq_diff n] at hxn; rw [D.G_eq_diff m] at hxm
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · exact hxm.2 (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hlt, hxn.1⟩⟩)
  · exact hxn.2 (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hgt, hxm.1⟩⟩)

/-- Measurable event in `CrossingCode × CrossingCode` corresponding to piece `n`. -/
def pieceEvent (n : ℕ) : Set (CrossingCode × CrossingCode) :=
  { p | labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
        labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
        IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧
        p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ ∧
        D.toCompPair p ∈ D.G n }

lemma measurableSet_pieceEvent (n : ℕ) : MeasurableSet (D.pieceEvent n) := by
  have hlbl1 : MeasurableSet { p : CrossingCode × CrossingCode |
      labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) } :=
    (measurable_labelCodeOf.comp measurable_fst) (measurableSet_singleton _)
  have hlbl2 : MeasurableSet { p : CrossingCode × CrossingCode |
      labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) } :=
    (measurable_labelCodeOf.comp measurable_snd) (measurableSet_singleton _)
  exact hlbl1.inter (hlbl2.inter
    ((measurable_fst (measurableSet_isRegCode γ)).inter
      ((measurable_snd (measurableSet_isRegCode γ)).inter
        ((measurable_fst (measurableSet_fundDomCode γ)).inter
          ((measurable_snd (measurableSet_fundDomCode γ)).inter
            (D.measurable_toCompPair (D.measurableSet_G n)))))))

lemma pieceEvent_disjoint {n m : ℕ} (hnm : n ≠ m) :
    Disjoint (D.pieceEvent n) (D.pieceEvent m) := by
  rw [Set.disjoint_left]
  intro p hpn hpm
  exact Set.disjoint_left.mp (D.G_disjoint_3b2 hnm) hpn.2.2.2.2.2.2 hpm.2.2.2.2.2.2

/-- Measurable inverse lift `CrossingCode × CrossingCode → (ℝ × ℝ) × ℝ` on `D.pieceEvent n`. -/
def pieceLift (n : ℕ) (p : CrossingCode × CrossingCode) : (ℝ × ℝ) × ℝ :=
  let c := codeToCoord L₁ p.1
  (chartLift (D.pieceCenter n) c.1.1.2,
   c.2 - logNormStableVel L₁.scale L₁.schedule c.1)

lemma measurable_pieceLift (n : ℕ) : Measurable (D.pieceLift n) := by
  have hc : Measurable (fun p : CrossingCode × CrossingCode => codeToCoord L₁ p.1) :=
    (measurable_codeToCoord L₁).comp measurable_fst
  have hz : Measurable (fun p : CrossingCode × CrossingCode => chartLift (D.pieceCenter n) (codeToCoord L₁ p.1).1.1.2) :=
    (measurable_chartLift (D.pieceCenter n)).comp (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp hc)))
  have hu : Measurable (fun p : CrossingCode × CrossingCode =>
      (codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1) :=
    (measurable_snd.comp hc).sub ((measurable_logNormStableVel L₁.scale L₁.schedule).comp (measurable_fst.comp hc))
  exact hz.prodMk hu

/-- `ℝ≥0∞`-valued Lebesgue density of piece `n` on `(ℝ × ℝ) × ℝ`. -/
def pieceDensity (n : ℕ) (zu : (ℝ × ℝ) × ℝ) : ℝ≥0∞ :=
  let q := D.chartMap n zu.1
  if zu.1 ∈ D.pieceBaseSet n ∧ (q, zu.2 + logNormStableVel L₁.scale L₁.schedule q) ∈ fundDomCoord L₁
  then ((L₁.schedule.period : ℝ≥0∞)⁻¹ * cRadArea) * C.φ q * D.w n q
  else 0

lemma measurable_pieceDensity (n : ℕ) : Measurable (D.pieceDensity n) := by
  have hq : Measurable (fun zu : (ℝ × ℝ) × ℝ => D.chartMap n zu.1) :=
    (D.measurable_chartMap n).comp measurable_fst
  have hu : Measurable (fun zu : (ℝ × ℝ) × ℝ => zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)) :=
    measurable_snd.add ((measurable_logNormStableVel L₁.scale L₁.schedule).comp hq)
  have hcond : MeasurableSet { zu : (ℝ × ℝ) × ℝ |
      zu.1 ∈ D.pieceBaseSet n ∧ (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)) ∈ fundDomCoord L₁ } :=
    (measurable_fst (D.measurableSet_pieceBaseSet n)).inter ((hq.prodMk hu) (measurableSet_fundDomCoord L₁))
  exact Measurable.ite hcond
    ((measurable_const.mul (C.φ_meas.comp hq)).mul ((D.measurable_w n).comp hq)) measurable_const

lemma codeOfPiece_pieceLift {n : ℕ} {p : CrossingCode × CrossingCode} (hp : p ∈ D.pieceEvent n) :
    D.codeOfPiece n (D.pieceLift n p) = p := by
  rcases hp with ⟨hlbl1, hlbl2, hreg1, hreg2, hfd1, hfd2, hG⟩
  have hreg_p := (regular_of_isRegCode_label hlbl1 hreg1).2.1
  have henc1 := (regular_of_isRegCode_label hlbl1 hreg1).2.2.1
  have hK : D.toCompPair p ∈ (D.P n).K := by rw [D.G_eq_diff n] at hG; exact hG.1
  have hm := (D.P n).mem_spec _ hK
  have hq_eq : D.chartMap n (D.pieceLift n p).1 = (codeToCoord L₁ p.1).1 := by
    have hi1 : (codeToCoord L₁ p.1).1.1.1 = (D.P n).i₁ := hm.1
    have ho1 : (codeToCoord L₁ p.1).1.2 = (D.P n).o₁ := hm.2.1
    refine Prod.ext (Prod.ext hi1.symm ?_) ho1.symm
    exact radianLiftProj_chartLift _ _
  have hu_eq : (D.pieceLift n p).2 + logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1 =
      (codeToCoord L₁ p.1).2 := by
    dsimp [pieceLift]; ring
  apply Prod.ext
  · dsimp only [codeOfPiece]; rw [hq_eq, hu_eq]; exact henc1
  · dsimp only [codeOfPiece]; rw [hq_eq]
    have hΘ : D.Θ n (codeToCoord L₁ p.1).1 = (D.toCompPair p).2 := by
      have := hG.2; exact this.symm
    rw [hΘ]
    dsimp only [toCompPair, compMap, pieceLift]
    rw [codeToFund_heightShift_comp_2b L₂ hlbl2 hreg2, add_neg_cancel]
    have h0 : codeHeightShift 0 p.2 = p.2 := by rcases p.2 with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
    rw [h0]; exact codeToFund_eq_self_of_fundDom L₂ hlbl2 hreg2 hfd2

lemma pieceLift_codeOfPiece {n : ℕ} {zu : (ℝ × ℝ) × ℝ}
    (hz : zu.1 ∈ D.pieceBaseSet n) :
    D.pieceLift n (D.codeOfPiece n zu) = zu := by
  have hcc := codeToCoord_coordToCode L₁
    (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1))
  dsimp only [pieceLift, codeOfPiece]
  rw [hcc]
  refine Prod.ext ?_ (by ring)
  exact chartLift_radianLiftProj_of_norm2_le_one (D.norm2_sub_pieceCenter_le_one hz.1)

/-- Exact `ℝ² × ℝ` disintegration of `F.μ` over all graph pieces `n : ℕ`. -/
theorem lintegral_F_eq_tsum_R2R {f : CrossingCode × CrossingCode → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂F.μ =
      ∑' n : ℕ, ∫⁻ zu : (ℝ × ℝ) × ℝ, D.pieceDensity n zu * f (D.codeOfPiece n zu) ∂volume := by
  -- Start from `Step2c2b1`'s exact formula in terms of `C.σ.fst` and `volume` on `ℝ`
  rw [D.lintegral_F_eq_sum_graphs hf]
  -- Rewrite `∫⁻ c₁, h_fst c₁ ∂F.μ.fst` using `hstep1 + hstep2` pattern via `C.product_eq`
  -- Wait: `D.lintegral_F_eq_sum_graphs` already gives `∫⁻ p, f p ∂F.μ = ∫⁻ c₁, ... ∂F.μ.fst`,
  -- so directly re-express `∫⁻ p, f p ∂F.μ` via `C.product_eq` + `D.lintegral_σ_eq_sum_graphs`!
  let ρ := F.μ.map (Prod.map (codeToCoord L₁) id)
  have hmap_m : Measurable (Prod.map (codeToCoord L₁) (id : CrossingCode → CrossingCode)) :=
    (measurable_codeToCoord L₁).prodMap measurable_id
  let SuppF : Set (CrossingCode × CrossingCode) :=
    { p | labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
      labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧ p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ }
  have hSuppF_ae : ∀ᵐ p ∂F.μ, p ∈ SuppF := ae_iff.mpr F.supp
  have hρ_fd : ρ ((fundDomCoord L₁ ×ˢ univ)ᶜ) = 0 := by
    have hm : MeasurableSet (fundDomCoord L₁ ×ˢ (univ : Set CrossingCode))ᶜ :=
      ((measurableSet_fundDomCoord L₁).prod MeasurableSet.univ).compl
    rw [Measure.map_apply hmap_m hm]
    refine measure_mono_null (fun p hp => ?_) F.supp
    intro hS; apply hp
    have hr1 := (regular_of_isRegCode_label hS.1 hS.2.2.1).2.1
    have he1 := (regular_of_isRegCode_label hS.1 hS.2.2.1).2.2.1
    exact ⟨mem_fundDomCoord_of_mem_fundDomCode L₁ hr1 (by dsimp only [Prod.map]; rw [he1]; exact hS.2.2.2.2.1), mem_univ _⟩
  let g_comp : ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) → ℝ≥0∞ :=
    fun y =>
      let p₁ : CrossingCoord L₁.schedule := (y.1.1, y.2 + logNormStableVel L₁.scale L₁.schedule y.1.1)
      if p₁ ∈ fundDomCoord L₁ then
        f (coordToCode L₁ p₁, codeToFund γ (codeHeightShift y.2 y.1.2))
      else 0
  have hp₁_m : Measurable (fun y : ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) =>
      (y.1.1, y.2 + logNormStableVel L₁.scale L₁.schedule y.1.1)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.add ((measurable_logNormStableVel L₁.scale L₁.schedule).comp (measurable_fst.comp measurable_fst)))
  have hg_m : Measurable g_comp :=
    Measurable.ite (hp₁_m (measurableSet_fundDomCoord L₁))
      (hf.comp (((measurable_coordToCode L₁).comp hp₁_m).prodMk
        ((measurable_codeToFund γ).comp (measurable_codeHeightShift_uncurry.comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))))
      measurable_const
  let perm : ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) →
      CrossingCoord L₁.schedule × CrossingCode := fun x => ((x.1.1, x.2), x.1.2)
  let perm_inv : CrossingCoord L₁.schedule × CrossingCode →
      ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) := fun y => ((y.1.1, y.2), y.1.2)
  have hperm_m : Measurable perm := (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  have hpermi_m : Measurable perm_inv := (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  have hg_pi : Measurable (fun z => g_comp (perm_inv z)) := hg_m.comp hpermi_m
  -- Step 1: `∫⁻ p, f p ∂F.μ = ∫⁻ y, g_comp y ∂(C.σ.prod volume)`
  have hstep1 : ∫⁻ p, f p ∂F.μ = ∫⁻ y, g_comp y ∂(C.σ.prod (volume : Measure ℝ)) := by
    have hprod := congrArg (fun m => ∫⁻ z, g_comp (perm_inv z) ∂m) C.product_eq
    rw [lintegral_map hg_pi (measurable_compMap γ L₁), lintegral_map hg_pi hperm_m] at hprod
    rw [show (fun y => g_comp (perm_inv (perm y))) = g_comp from rfl] at hprod
    rw [← hprod]
    have hsupp_g : ∀ z : CrossingCoord L₁.schedule × CrossingCode,
        z ∉ fundDomCoord L₁ ×ˢ (univ : Set CrossingCode) → g_comp (perm_inv (compMap γ L₁ z)) = 0 := fun z hz => by
      have hz1 : z.1 ∉ fundDomCoord L₁ := fun h => hz ⟨h, mem_univ _⟩
      dsimp only [g_comp, perm_inv, compMap]
      rw [show (z.1.1, (z.1.2 - logNormStableVel L₁.scale L₁.schedule z.1.1) + logNormStableVel L₁.scale L₁.schedule z.1.1) = z.1
        from Prod.ext rfl (by ring)]
      simp [hz1]
    have hm : MeasurableSet (fundDomCoord L₁ ×ˢ (univ : Set CrossingCode)) :=
      (measurableSet_fundDomCoord L₁).prod MeasurableSet.univ
    have hrest : ∫⁻ z, g_comp (perm_inv (compMap γ L₁ z)) ∂(dateLift L₁ ρ) =
        ∫⁻ z in fundDomCoord L₁ ×ˢ (univ : Set CrossingCode), g_comp (perm_inv (compMap γ L₁ z)) ∂(dateLift L₁ ρ) := by
      have hsp := lintegral_add_compl (fun z => g_comp (perm_inv (compMap γ L₁ z))) hm (μ := dateLift L₁ ρ)
      have h0 : ∫⁻ z in (fundDomCoord L₁ ×ˢ (univ : Set CrossingCode))ᶜ,
          g_comp (perm_inv (compMap γ L₁ z)) ∂(dateLift L₁ ρ) = 0 :=
        (setLIntegral_congr_fun hm.compl fun z hz => hsupp_g z hz).trans (by simp)
      rw [h0, add_zero] at hsp; exact hsp.symm
    have hg_comp_map : Measurable (fun z => g_comp (perm_inv (compMap γ L₁ z))) :=
      hg_pi.comp (measurable_compMap γ L₁)
    rw [hrest, dateLift_restrict_fundDom L₁ hρ_fd]
    dsimp only [ρ]
    rw [lintegral_map hg_comp_map hmap_m]
    refine lintegral_congr_ae ?_
    filter_upwards [hSuppF_ae] with p hp
    have hr1 := (regular_of_isRegCode_label hp.1 hp.2.2.1).2.1
    have he1 := (regular_of_isRegCode_label hp.1 hp.2.2.1).2.2.1
    have hfd1 : codeToCoord L₁ p.1 ∈ fundDomCoord L₁ :=
      mem_fundDomCoord_of_mem_fundDomCode L₁ hr1 (by rw [he1]; exact hp.2.2.2.2.1)
    dsimp only [g_comp, perm_inv, compMap, Prod.map, id]
    rw [show ((codeToCoord L₁ p.1).1,
        (codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1 +
          logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1) = codeToCoord L₁ p.1
      from Prod.ext rfl (by ring)]
    simp only [hfd1, ↓reduceIte, he1]
    rw [codeToFund_heightShift_comp_2b L₂ hp.2.1 hp.2.2.2.1, add_neg_cancel]
    have h0 : codeHeightShift 0 p.2 = p.2 := by rcases p.2 with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
    rw [h0, codeToFund_eq_self_of_fundDom L₂ hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2]
  rw [← D.lintegral_F_eq_sum_graphs hf, hstep1]
  -- Step 2: Disintegrate `C.σ.prod volume` over `u` and `n`
  have : SigmaFinite C.σ := C.σ_sf
  have : SigmaFinite (orientedArea L₁.schedule) := by unfold orientedArea; infer_instance
  rw [lintegral_prod_symm _ hg_m.aemeasurable]
  have hstep2 : ∀ u : ℝ, ∫⁻ x, g_comp (x, u) ∂C.σ =
      ∑' n : ℕ, ∫⁻ z : ℝ × ℝ, D.pieceDensity n (z, u) * f (D.codeOfPiece n (z, u)) ∂volume := fun u => by
    have hgu : Measurable (fun x => g_comp (x, u)) := hg_m.comp (measurable_id.prodMk measurable_const)
    -- Restrict `g_comp` to `x.2 ∈ fundDomCode γ` (holds `C.σ`-a.e. by `C.supp_ae` + `C.σ_ac_fin`)
    have hfd_ae : ∀ᵐ x ∂C.σ, x.2 ∈ fundDomCode γ :=
      C.σ_ac_fin.ae_le (C.supp_ae.mono fun _ h => h.2.2.2)
    let g_u_fd : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ≥0∞ :=
      fun x => if x.2 ∈ fundDomCode γ then g_comp (x, u) else 0
    have hgu_fd_m : Measurable g_u_fd :=
      Measurable.ite (measurable_snd (measurableSet_fundDomCode γ)) hgu measurable_const
    have hgu_congr : ∫⁻ x, g_comp (x, u) ∂C.σ = ∫⁻ x, g_u_fd x ∂C.σ :=
      lintegral_congr_ae (hfd_ae.mono fun x hx => by simp [g_u_fd, hx])
    rw [hgu_congr, D.lintegral_σ_eq_sum_graphs hgu_fd_m, C.σ_fst]
    have hterm_m : ∀ n : ℕ, Measurable (fun q => if q ∈ D.S n then D.w n q * g_u_fd (q, D.Θ n q) else 0) :=
      fun n => Measurable.ite (D.measurableSet_S n)
        ((D.measurable_w n).mul (hgu_fd_m.comp (measurable_id.prodMk (D.Θ_meas n)))) measurable_const
    rw [lintegral_tsum (fun n => (hterm_m n).aemeasurable)]
    congr 1; funext n
    rw [lintegral_withDensity_eq_lintegral_mul _ C.φ_meas (hterm_m n)]
    -- Restrict `orientedArea` to sheet `(D.P n).i₁` and orientation `(D.P n).o₁`
    have hsupp_q : ∀ q, q ∈ D.S n → q.1.1 = (D.P n).i₁ ∧ q.2 = (D.P n).o₁ := fun q hq => by
      rcases hq.1 with ⟨x, hxK, rfl⟩
      have hm := (D.P n).mem_spec x hxK
      exact ⟨hm.1, hm.2.1⟩
    unfold orientedArea scheduleArea
    rw [lintegral_prod _ (C.φ_meas.mul (hterm_m n)).aemeasurable]
    have hbool : ∀ a : Fin L₁.schedule.period × RadianTorus,
        ∫⁻ b : Bool, (C.φ (a, b) * if (a, b) ∈ D.S n then D.w n (a, b) * g_u_fd ((a, b), D.Θ n (a, b)) else 0) ∂Measure.count =
        C.φ (a, (D.P n).o₁) * if (a, (D.P n).o₁) ∈ D.S n then
          D.w n (a, (D.P n).o₁) * g_u_fd ((a, (D.P n).o₁), D.Θ n (a, (D.P n).o₁)) else 0 := fun a => by
      rw [lintegral_count, tsum_fintype, Finset.sum_eq_single (D.P n).o₁]
      · intro b _ hne
        have hnot : (a, b) ∉ D.S n := fun h => hne (hsupp_q _ h).2
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine (lintegral_congr fun a => hbool a).trans ?_
    have hprod_m : Measurable (fun a : Fin L₁.schedule.period × RadianTorus =>
        C.φ (a, (D.P n).o₁) * if (a, (D.P n).o₁) ∈ D.S n then
          D.w n (a, (D.P n).o₁) * g_u_fd ((a, (D.P n).o₁), D.Θ n (a, (D.P n).o₁)) else 0) :=
      (C.φ_meas.mul (hterm_m n)).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod _ hprod_m.aemeasurable, lintegral_smul_measure, smul_eq_mul,
      lintegral_count, tsum_fintype, Finset.sum_eq_single (D.P n).i₁]
    · -- Now integrate over `radianArea` using `lintegral_radianArea_eq_chart (D.pieceCenter n)`!
      let h_tor : RadianTorus → ℝ≥0∞ := fun w =>
        let q := (((D.P n).i₁, w), (D.P n).o₁)
        C.φ q * if q ∈ D.S n then D.w n q * g_u_fd (q, D.Θ n q) else 0
      have h_tor_m : Measurable h_tor := by
        have hq : Measurable (fun w : RadianTorus => (((D.P n).i₁, w), (D.P n).o₁)) :=
          (measurable_const.prodMk measurable_id).prodMk measurable_const
        exact (C.φ_meas.comp hq).mul ((hterm_m n).comp hq)
      change (L₁.schedule.period : ℝ≥0∞)⁻¹ * ∫⁻ w, h_tor w ∂radianArea = _
      rw [lintegral_radianArea_eq_chart (D.pieceCenter n) h_tor_m, ← mul_assoc, ← lintegral_const_mul]
      · let F₀ := Ioc ((D.pieceCenter n).1 - Real.pi) ((D.pieceCenter n).1 + Real.pi) ×ˢ
            Ioc ((D.pieceCenter n).2 - Real.pi) ((D.pieceCenter n).2 + Real.pi)
        have hF₀_m : MeasurableSet F₀ := measurableSet_Ioc.prod measurableSet_Ioc
        rw [← lintegral_indicator hF₀_m]
        refine lintegral_congr fun z => ?_
        have hsub : D.pieceBaseSet n ⊆ F₀ := fun z' hz' => by
          have hle := D.norm2_sub_pieceCenter_le_one hz'.1
          have hpi : (1 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
          have h1 : |z'.1 - (D.pieceCenter n).1| ≤ 1 := by
            have hsq : (z'.1 - (D.pieceCenter n).1) ^ 2 ≤ norm2 (z' - D.pieceCenter n) ^ 2 := by
              unfold norm2; rw [Real.sq_sqrt (by unfold normSq2; positivity)]; unfold normSq2; simp; linarith [sq_nonneg (z'.2 - (D.pieceCenter n).2)]
            exact (abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)).trans hle
          have h2 : |z'.2 - (D.pieceCenter n).2| ≤ 1 := by
            have hsq : (z'.2 - (D.pieceCenter n).2) ^ 2 ≤ norm2 (z' - D.pieceCenter n) ^ 2 := by
              unfold norm2; rw [Real.sq_sqrt (by unfold normSq2; positivity)]; unfold normSq2; simp; linarith [sq_nonneg (z'.1 - (D.pieceCenter n).1)]
            exact (abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)).trans hle
          rw [abs_le] at h1 h2; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        by_cases hzB : z ∈ D.pieceBaseSet n
        · rw [indicator_of_mem (hsub hzB)]
          dsimp only [h_tor, pieceDensity, g_u_fd, g_comp, codeOfPiece, chartMap]
          have hS_z : (((D.P n).i₁, radianLiftProj z), (D.P n).o₁) ∈ D.S n := hzB.2.1
          have hfd_w : D.Θ n (((D.P n).i₁, radianLiftProj z), (D.P n).o₁) ∈ fundDomCode γ := hzB.2.2
          simp only [hzB, hS_z, hfd_w, true_and, ↓reduceIte]
          by_cases hfd : ((((D.P n).i₁, radianLiftProj z), (D.P n).o₁),
              u + logNormStableVel L₁.scale L₁.schedule (((D.P n).i₁, radianLiftProj z), (D.P n).o₁)) ∈ fundDomCoord L₁
          · simp only [hfd, ↓reduceIte]; ring
          · simp only [hfd, ↓reduceIte, mul_zero, zero_mul]
        · have hnot : z ∈ F₀ → D.chartMap n z ∈ D.S n → D.Θ n (D.chartMap n z) ∉ fundDomCode γ := fun hzF hS hfd_w => by
            apply hzB
            refine ⟨?_, hS, hfd_w⟩
            rcases hS.1 with ⟨x, hxK, hqx⟩
            have hm := (D.P n).mem_spec x hxK
            have hz1_mem : (D.P n).z₁ x ∈ D.E_base n := ⟨x, hxK, rfl⟩
            have hrad_eq : radianLiftProj z = radianLiftProj ((D.P n).z₁ x) := by
              rw [hm.2.2.2.2.1]; exact congrArg (fun q => q.1.2) hqx.symm
            have hz_eq : z = (D.P n).z₁ x := by
              have hc1 : chartLift (D.pieceCenter n) (radianLiftProj z) = z := by
                have h1 : z.1 ∈ Ioc ((D.pieceCenter n).1 - Real.pi) (((D.pieceCenter n).1 - Real.pi) + 2 * Real.pi) := by
                  simpa only [show ((D.pieceCenter n).1 - Real.pi) + 2 * Real.pi = (D.pieceCenter n).1 + Real.pi by ring] using hzF.1
                have h2 : z.2 ∈ Ioc ((D.pieceCenter n).2 - Real.pi) (((D.pieceCenter n).2 - Real.pi) + 2 * Real.pi) := by
                  simpa only [show ((D.pieceCenter n).2 - Real.pi) + 2 * Real.pi = (D.pieceCenter n).2 + Real.pi by ring] using hzF.2
                exact Prod.ext (AddCircle.equivIoc_coe_of_mem h1) (AddCircle.equivIoc_coe_of_mem h2)
              have hc2 : chartLift (D.pieceCenter n) (radianLiftProj ((D.P n).z₁ x)) = (D.P n).z₁ x :=
                chartLift_radianLiftProj_of_norm2_le_one (D.norm2_sub_pieceCenter_le_one hz1_mem)
              rw [← hc1, hrad_eq, hc2]
            rw [hz_eq]; exact hz1_mem
          by_cases hzF : z ∈ F₀
          · rw [indicator_of_mem hzF]
            dsimp only [h_tor, pieceDensity, g_u_fd]
            simp only [hzB, false_and, ↓reduceIte, zero_mul]
            by_cases hS : D.chartMap n z ∈ D.S n
            · have hnf := hnot hzF hS
              dsimp only [chartMap] at hS hnf
              simp [hS, hnf]
            · dsimp only [chartMap] at hS
              simp [hS]
          · rw [indicator_of_notMem hzF]
            dsimp only [pieceDensity]; simp [hzB]
      · exact h_tor_m.comp ((AddCircle.measurable_mk'.comp measurable_fst).prodMk (AddCircle.measurable_mk'.comp measurable_snd))
    · intro i _ hne
      have h0 : ∀ w : RadianTorus,
          C.φ ((i, w), (D.P n).o₁) * (if ((i, w), (D.P n).o₁) ∈ D.S n then
            D.w n ((i, w), (D.P n).o₁) * g_u_fd (((i, w), (D.P n).o₁), D.Θ n ((i, w), (D.P n).o₁)) else 0) = 0 := fun w => by
        have hnot : ((i, w), (D.P n).o₁) ∉ D.S n := fun h => hne (hsupp_q _ h).1
        simp [hnot]
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hstep2]
  have hmeas_n : ∀ n : ℕ, Measurable (fun u : ℝ => ∫⁻ z : ℝ × ℝ, D.pieceDensity n (z, u) * f (D.codeOfPiece n (z, u)) ∂volume) :=
    fun n => Measurable.lintegral_prod_left'
      ((D.measurable_pieceDensity n).mul (hf.comp (D.measurable_codeOfPiece n)))
  rw [lintegral_tsum (fun n => (hmeas_n n).aemeasurable)]
  congr 1; funext n
  exact (lintegral_prod_symm _ ((D.measurable_pieceDensity n).mul (hf.comp (D.measurable_codeOfPiece n))).aemeasurable).symm

/-- Total mass of all pieces equals `1`, so every `D.pieceDensity n` is integrable. -/
lemma tsum_lintegral_pieceDensity :
    ∑' n : ℕ, ∫⁻ zu : (ℝ × ℝ) × ℝ, D.pieceDensity n zu ∂volume = 1 := by
  have h := D.lintegral_F_eq_tsum_R2R (f := fun _ => 1) measurable_const
  simpa only [mul_one, lintegral_const, one_mul, F.isProb.measure_univ] using h.symm

lemma lintegral_pieceDensity_lt_top (n : ℕ) :
    ∫⁻ zu : (ℝ × ℝ) × ℝ, D.pieceDensity n zu ∂volume < ⊤ :=
  lt_of_le_of_lt (ENNReal.le_tsum (f := fun k => ∫⁻ zu, D.pieceDensity k zu ∂volume) n)
    (by rw [D.tsum_lintegral_pieceDensity]; exact ENNReal.one_lt_top)

private lemma mem_pieceEvent_of_cond (n : ℕ) {zu : (ℝ × ℝ) × ℝ}
    (hcond : zu.1 ∈ D.pieceBaseSet n ∧
      (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)) ∈ fundDomCoord L₁) :
    D.codeOfPiece n zu ∈ D.pieceEvent n := by
  rcases hcond.1.1 with ⟨x, hxK, hzx⟩
  have hm := (D.P n).mem_spec x hxK
  have hq_x : D.chartMap n zu.1 = x.1 := by
    refine Prod.ext (Prod.ext hm.1.symm ?_) hm.2.1.symm
    rw [← hzx]; exact hm.2.2.2.2.1
  have hreg1_base : (D.chartMap n zu.1).1 ∈ scheduleRegSet L₁.scale L₁.schedule := by
    rw [hq_x, show x.1.1 = ((D.P n).i₁, x.1.1.2) from Prod.ext hm.1 rfl]
    obtain ⟨χ₁, hr₁⟩ := hm.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨_, _, χ₁, hr₁⟩
  have hlbl1 : labelCodeOf (D.codeOfPiece n zu).1 =
      (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) := rfl
  have hreg1 : IsRegCode γ (D.codeOfPiece n zu).1 :=
    isRegCode_coordToCode L₁ hreg1_base
  let p₁ : CrossingCoord L₁.schedule :=
    (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1))
  have hfd1 : (D.codeOfPiece n zu).1 ∈ fundDomCode γ := by
    refine ⟨hcond.2.2.1, fun k => ?_⟩
    change 1 ≤ norm2 ((codeShiftFwd γ)^[k + 1] (coordToCode L₁ p₁)).2.2.2.2.2.1
    have hiter : (codeShiftFwd γ)^[k + 1] (coordToCode L₁ p₁) =
        coordToCode L₁ (dateShiftCoord L₁.scale L₁.schedule ((k + 1 : ℕ) : ℤ) p₁) :=
      codeShift_coordToCode L₁ (p := p₁) hreg1_base ((k + 1 : ℕ) : ℤ)
    have hE_nat := coordE_dateShiftCoord_nat L₁.multiplier_ne_zero (p := p₁) hreg1_base (k + 1)
    rw [hiter]
    dsimp only [coordToCode]
    rw [hE_nat]
    exact hcond.2.2.2 k
  have hΘ_x : D.Θ n (D.chartMap n zu.1) = x.2 := by rw [hq_x]; exact D.Θ_eq n x hxK
  have hlbl2_x : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) := hm.2.2.1
  have hreg2_x : IsRegCode γ x.2 := by
    obtain ⟨χ₂, hr₂⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1
    have hbr₂ : L₂.multiplier * det2 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 = 1 := by
      have := hm.2.2.2.2.2.2.2.2.2.1; rwa [det_B_orth] at this
    let X₂ : LabeledCrossing γ :=
      { label := L₂, point := ((D.P n).i₂, x.2.2.2.2.2.1),
        E := x.2.2.2.2.2.2.1, Y := x.2.2.2.2.2.2.2, bracket_one := hbr₂ }
    have hX₂_enc : X₂.encode = x.2 := by
      rcases x with ⟨q, ⟨b, A, a, k, z, E, Y⟩⟩
      dsimp only [LabeledCrossing.encode, X₂, labelCodeOf] at hlbl2_x hm ⊢
      have hb : b = L₂.schedule.isAlternating := congrArg Prod.fst hlbl2_x
      have hA : A = L₂.scale := congrArg (fun p => p.2.1) hlbl2_x
      have ha : a = L₂.multiplier := congrArg (fun p => p.2.2) hlbl2_x
      have hk : k = (D.P n).i₂.val := hm.2.2.2.1
      rw [hb, hA, ha, hk]
    rw [← hX₂_enc]; exact isRegCode_of_regular X₂ hr₂
  have hfd2_x : x.2 ∈ fundDomCode γ := by rw [← hΘ_x]; exact hcond.1.2.2
  have hsh2 := labelCodeOf_codeToFund_heightShift_2b L₂ hlbl2_x hreg2_x zu.2
  have hcomp_eq : D.toCompPair (D.codeOfPiece n zu) = x := by
    dsimp only [toCompPair, compMap, codeOfPiece]
    rw [codeToCoord_coordToCode L₁
      (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)),
      add_sub_cancel_right, hΘ_x]
    refine Prod.ext hq_x ?_
    rw [codeToFund_heightShift_comp_2b L₂ hlbl2_x hreg2_x, neg_add_cancel]
    have h0 : codeHeightShift 0 x.2 = x.2 := by rcases x.2 with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
    rw [h0]; exact codeToFund_eq_self_of_fundDom L₂ hlbl2_x hreg2_x hfd2_x
  have hxG : x ∈ D.G n := ⟨by rw [← hq_x]; exact hcond.1.2.1, (D.Θ_eq n x hxK).symm⟩
  exact ⟨hlbl1, by dsimp only [codeOfPiece]; rw [hΘ_x]; exact hsh2.1,
    hreg1, by dsimp only [codeOfPiece]; rw [hΘ_x]; exact hsh2.2.1,
    hfd1, by dsimp only [codeOfPiece]; rw [hΘ_x]; exact hsh2.2.2,
    by rw [hcomp_eq]; exact hxG⟩

/-- On each `D.pieceEvent n`, `F.μ.restrict (D.pieceEvent n)` is the exact pushforward of
`volume.withDensity (D.pieceDensity n)` along `D.codeOfPiece n`. -/
theorem F_restrict_pieceEvent (n : ℕ) :
    F.μ.restrict (D.pieceEvent n) =
      ((volume : Measure ((ℝ × ℝ) × ℝ)).withDensity (D.pieceDensity n)).map (D.codeOfPiece n) := by
  ext E hE
  have hμE : F.μ (E ∩ D.pieceEvent n) = ∫⁻ p, (E ∩ D.pieceEvent n).indicator (fun _ => 1) p ∂F.μ := by
    rw [lintegral_indicator (hE.inter (D.measurableSet_pieceEvent n)), setLIntegral_const, one_mul]
  rw [Measure.restrict_apply hE,
    Measure.map_apply (D.measurable_codeOfPiece n) hE,
    withDensity_apply (D.pieceDensity n) ((D.measurable_codeOfPiece n) hE),
    hμE,
    D.lintegral_F_eq_tsum_R2R (measurable_const.indicator (hE.inter (D.measurableSet_pieceEvent n)))]
  rw [tsum_eq_single n]
  · rw [← lintegral_indicator ((D.measurable_codeOfPiece n) hE)]
    refine lintegral_congr fun zu => ?_
    by_cases hcond : zu.1 ∈ D.pieceBaseSet n ∧
        (D.chartMap n zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap n zu.1)) ∈ fundDomCoord L₁
    · have hmem_ev : D.codeOfPiece n zu ∈ D.pieceEvent n := D.mem_pieceEvent_of_cond n hcond
      by_cases hE_mem : D.codeOfPiece n zu ∈ E
      · simp [hE_mem, hmem_ev]
      · simp [hE_mem]
    · have h0 : D.pieceDensity n zu = 0 := by dsimp [pieceDensity]; simp [hcond]
      by_cases hE_mem : D.codeOfPiece n zu ∈ E <;> simp [h0, hE_mem]
  · intro m hmn
    refine lintegral_eq_zero_iff' ((D.measurable_pieceDensity m).mul
      ((measurable_const.indicator (hE.inter (D.measurableSet_pieceEvent n))).comp (D.measurable_codeOfPiece m))).aemeasurable |>.mpr ?_
    refine Eventually.of_forall fun zu => ?_
    by_cases hcond : zu.1 ∈ D.pieceBaseSet m ∧
        (D.chartMap m zu.1, zu.2 + logNormStableVel L₁.scale L₁.schedule (D.chartMap m zu.1)) ∈ fundDomCoord L₁
    · have hmem_m := D.mem_pieceEvent_of_cond m hcond
      have hnot_n : D.codeOfPiece m zu ∉ D.pieceEvent n :=
        Set.disjoint_left.mp (D.pieceEvent_disjoint hmn) hmem_m
      simp [hnot_n]
    · have h0 : D.pieceDensity m zu = 0 := by dsimp [pieceDensity]; simp [hcond]
      simp [h0]

/-- The pairwise disjoint events `D.pieceEvent n` cover `F.μ`-almost all of `CrossingCode × CrossingCode`. -/
lemma F_iUnion_pieceEvent_compl_null : F.μ (⋃ n : ℕ, D.pieceEvent n)ᶜ = 0 := by
  have : IsProbabilityMeasure F.μ := F.isProb
  have hm : MeasurableSet (⋃ n : ℕ, D.pieceEvent n) := MeasurableSet.iUnion D.measurableSet_pieceEvent
  have hdisj : Pairwise (Disjoint on D.pieceEvent) := fun _ _ h => D.pieceEvent_disjoint h
  have hsum : F.μ (⋃ n : ℕ, D.pieceEvent n) = 1 := by
    rw [measure_iUnion hdisj D.measurableSet_pieceEvent]
    have hterm : ∀ n : ℕ, F.μ (D.pieceEvent n) = ∫⁻ zu, D.pieceDensity n zu ∂volume := fun n => by
      have h := congrArg (fun m => m univ) (D.F_restrict_pieceEvent n)
      simp only [Measure.restrict_apply_univ,
        Measure.map_apply (D.measurable_codeOfPiece n) MeasurableSet.univ,
        preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
      exact h
    simp_rw [hterm]
    exact D.tsum_lintegral_pieceDensity
  have htot : F.μ (⋃ n : ℕ, D.pieceEvent n) + F.μ (⋃ n : ℕ, D.pieceEvent n)ᶜ = 1 := by
    rw [measure_add_measure_compl hm, measure_univ]
  rw [hsum] at htot
  exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using htot)

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
