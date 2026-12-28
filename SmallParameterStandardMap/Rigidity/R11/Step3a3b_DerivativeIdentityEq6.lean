module

public import SmallParameterStandardMap.Rigidity.R11.Step3a3a2_StableArcDiffIdentities

@[expose] public section

/-!
# Track 5 (`R11`, Stage 3a3b): Closing the Derivative Identity Eq. (6)

Closes all of Stage 3a (`R11` L108–111) via the linear analytic obstruction already packed
inside `(D.P n).curve_spec`:
- `scheduleSignedSecant_zero`: `scheduleSignedSecant A d i₀ z₀ e₀ (0, 0) 0 = 0`.
- `GraphDecomp.L_mat_eq6_on_G_ae`: on each piece `D.G n`, for `C.σ_fin`-a.e. `x ∈ D.G n`,
  `D.L_mat x` sends `normExpandVel` to `E₂`, `normStableVel` to `Y₂`, and has determinant
  `L₁.multiplier / L₂.multiplier`.
- `GraphDecomp.L_mat_eq6_ae` and `exists_graphDecomp_eq6`: full-`C.σ_fin`-measure Eq. (6).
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

/-! ### 1. Zero signed secant and 1D real-analyticity helpers -/

lemma scheduleVarPast_zero (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) :
    ∀ k : ℕ, scheduleVarPast A d i₀ z₀ (0, 0) 0 k = (0, 0)
  | 0 => rfl
  | k + 1 => by
    simp only [scheduleVarPast, zero_mul, scheduleVarPast_zero A d i₀ z₀ k]
    simp [matApp]

lemma scheduleSignedSecant_zero (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ e₀ : ℝ × ℝ) :
    scheduleSignedSecant A d i₀ z₀ e₀ (0, 0) 0 = 0 := by
  unfold scheduleSignedSecant
  have hterm : ∀ k : ℕ, scheduleSecantTerm A d i₀ z₀ e₀ (0, 0) 0 k = 0 := fun k => by
    unfold scheduleSecantTerm
    rw [scheduleVarPast_zero A d i₀ z₀ (k + 1)]
    simp [scheduleLiftDeriv2, det2]
  simp [hterm]

/-- Entrywise real-analytic `2 × 2` matrix inversion on a set where `det ≠ 0`. -/
lemma analyticOnNhd_mat_inv {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {U : Set ℝ}
    (hM : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => M s i j) U)
    (hdet : ∀ s ∈ U, (M s).det ≠ 0) :
    ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => (M s)⁻¹ i j) U := by
  have hdet_an : AnalyticOnNhd ℝ (fun s => (M s).det) U := by
    intro s hs
    have h1 := ((hM 0 0 s hs).mul (hM 1 1 s hs)).sub ((hM 0 1 s hs).mul (hM 1 0 s hs))
    exact h1.congr (Eventually.of_forall fun t => by simp [Matrix.det_fin_two])
  intro i j s hs
  have hinv_det : AnalyticAt ℝ (fun t => (M t).det⁻¹) s := (hdet_an s hs).inv (hdet s hs)
  have hbase : AnalyticAt ℝ (fun t => (M t).det⁻¹ *
      (!![M t 1 1, -M t 0 1; -M t 1 0, M t 0 0] : Matrix (Fin 2) (Fin 2) ℝ) i j) s := by
    fin_cases i <;> fin_cases j
    · exact hinv_det.mul (hM 1 1 s hs)
    · exact hinv_det.mul (hM 0 1 s hs).neg
    · exact hinv_det.mul (hM 1 0 s hs).neg
    · exact hinv_det.mul (hM 0 0 s hs)
  have hdet_ev : ∀ᶠ t in 𝓝 s, (M t).det ≠ 0 :=
    (hdet_an s hs).continuousAt.eventually_ne (hdet s hs)
  refine hbase.congr (hdet_ev.mono fun t ht => ?_)
  have hdet_ne : M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using ht
  have hinv_t : (M t)⁻¹ = (M t).det⁻¹ • !![M t 1 1, -M t 0 1; -M t 1 0, M t 0 0] := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    · calc M t 0 0 * ((M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0)⁻¹ * M t 1 1) +
            -(M t 0 1 * ((M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0)⁻¹ * M t 1 0))
          = (M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0) * (M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hdet_ne
    · ring
    · ring
    · calc -(M t 1 0 * ((M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0)⁻¹ * M t 0 1)) +
            M t 1 1 * ((M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0)⁻¹ * M t 0 0)
          = (M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0) * (M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hdet_ne
  dsimp only; rw [hinv_t]; simp [Matrix.smul_apply]

/-- Entrywise real-analytic `2 × 2` matrix product. -/
lemma analyticOnNhd_mat_mul {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {U : Set ℝ}
    (hA : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => A s i j) U)
    (hB : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => B s i j) U) :
    ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => (A s * B s) i j) U := by
  intro i j s hs
  have h1 := ((hA i 0 s hs).mul (hB 0 j s hs)).add ((hA i 1 s hs).mul (hB 1 j s hs))
  exact h1.congr (Eventually.of_forall fun t => by simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Zero set of a non-identically-zero real-analytic function on `Ioo a b` is countable
(hence has Lebesgue measure zero). -/
lemma volume_zeroSet_eq_zero_of_analyticOnNhd_Ioo {f : ℝ → ℝ} {a b s₀ : ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo a b)) (hs₀ : s₀ ∈ Ioo a b) (hfs₀ : f s₀ ≠ 0) :
    volume { s ∈ Ioo a b | f s = 0 } = 0 := by
  let Z : Set ℝ := { s ∈ Ioo a b | f s = 0 }
  have hiso : ∀ s ∈ Z, ∃ ε > 0, ∀ t ∈ Z, |t - s| < ε → t = s := fun s hs => by
    rcases (hf s hs.1).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      have hall := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hs.1 hzero
      exact hfs₀ (hall hs₀)
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
      obtain ⟨ε, hε, hball⟩ := hne
      refine ⟨ε, hε, fun t ht hdist => ?_⟩
      by_contra hne_ts
      have := hball (show dist t s < ε by rwa [Real.dist_eq]) hne_ts
      exact this ht.2
  have hq : ∀ s : Z, ∃ q : ℚ × ℚ, (q.1 : ℝ) < s.1 ∧ s.1 < (q.2 : ℝ) ∧
      ∀ t ∈ Z, (q.1 : ℝ) < t → t < (q.2 : ℝ) → t = s.1 := fun s => by
    obtain ⟨ε, hε, hε_iso⟩ := hiso s.1 s.2
    obtain ⟨q₁, hq1a, hq1b⟩ := exists_rat_btwn (show s.1 - ε < s.1 by linarith)
    obtain ⟨q₂, hq2a, hq2b⟩ := exists_rat_btwn (show s.1 < s.1 + ε by linarith)
    refine ⟨(q₁, q₂), hq1b, hq2a, fun t ht ht1 ht2 => hε_iso t ht (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  choose g hg1 hg2 hg_uniq using hq
  have hg_inj : Function.Injective g := fun s₁ s₂ heq => by
    apply Subtype.ext
    have h1 : (g s₁).1 < s₂.1 := by rw [heq]; exact hg1 s₂
    have h2 : s₂.1 < (g s₁).2 := by rw [heq]; exact hg2 s₂
    exact (hg_uniq s₁ s₂.1 s₂.2 h1 h2).symm
  have hcnt : Z.Countable := Set.countable_coe_iff.mp (hg_inj.countable)
  exact hcnt.measure_zero volume

/-- Given an open subset `U ⊆ ℝ` and a measurable set `S ⊆ U` with `0 < volume S`, there exists
an open interval `Ioo a b ⊆ U` with `0 < volume (S ∩ Ioo a b)`. -/
lemma exists_Ioo_subset_volume_pos {U S : Set ℝ} (hU : IsOpen U) (hSU : S ⊆ U) (hS_pos : 0 < volume S) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ U ∧ 0 < volume (S ∩ Ioo a b) := by
  let idx := { p : ℚ × ℚ // (p.1 : ℝ) < (p.2 : ℝ) ∧ Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ U }
  have hcov : S ⊆ ⋃ p : idx, S ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) := fun s hs => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU s (hSU hs)
    obtain ⟨q₁, hq1a, hq1b⟩ := exists_rat_btwn (show s - ε < s by linarith)
    obtain ⟨q₂, hq2a, hq2b⟩ := exists_rat_btwn (show s < s + ε by linarith)
    have hsub : Ioo (q₁ : ℝ) (q₂ : ℝ) ⊆ U := fun t ht =>
      hball (show dist t s < ε by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    exact mem_iUnion.mpr ⟨⟨(q₁, q₂), lt_trans hq1b hq2a, hsub⟩, hs, hq1b, hq2a⟩
  by_contra hall
  push Not at hall
  have hnull : ∀ p : idx, volume (S ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)) = 0 := fun p =>
    le_antisymm (hall (p.1.1 : ℝ) (p.1.2 : ℝ) p.2.1 p.2.2) bot_le
  have hU0 : volume (⋃ p : idx, S ∩ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)) = 0 :=
    measure_iUnion_null hnull
  exact hS_pos.ne' (measure_mono_null hcov hU0)

/-- Image of a `volume`-null subset of `Ioo (-r) r` under `s ↦ s / (1 - b * s)` is `volume`-null
when `|b| * r < 1 / 2`. -/
lemma volume_image_projParamR_eq_zero {b r : ℝ} (hbr : |b| * r < 1 / 2)
    {N : Set ℝ} (hN_sub : N ⊆ Ioo (-r) r) (hN : volume N = 0) :
    volume (projParamR b '' N) = 0 := by
  let f2 : (ℝ × ℝ) → (ℝ × ℝ) := fun p => (projParamR b p.1, p.2)
  have hden : ∀ s ∈ Ioo (-r) r, 1 / 2 < 1 - b * s := fun s hs => by
    have habs : |b * s| < 1 / 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_lt.mpr hs).le (abs_nonneg _)).trans_lt hbr
    linarith [(abs_lt.mp habs).2]
  have hlip : ∀ p ∈ Ioo (-r) r ×ˢ Icc (0 : ℝ) 1, ∀ q ∈ Ioo (-r) r ×ˢ Icc (0 : ℝ) 1,
      ‖f2 q - f2 p‖ ≤ (4 : ℝ) * ‖q - p‖ := fun p hp q hq => by
    rw [Prod.norm_def, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [f2]
    have hd1 : 1 / 2 < 1 - b * p.1 := hden p.1 hp.1
    have hd2 : 1 / 2 < 1 - b * q.1 := hden q.1 hq.1
    have hdiff : projParamR b q.1 - projParamR b p.1 = (q.1 - p.1) / ((1 - b * q.1) * (1 - b * p.1)) := by
      unfold projParamR
      rw [div_sub_div _ _ (show 1 - b * q.1 ≠ 0 by linarith) (show 1 - b * p.1 ≠ 0 by linarith)]
      congr 1; ring
    have hpos_den : 0 < (1 - b * q.1) * (1 - b * p.1) := mul_pos (by linarith) (by linarith)
    have hfst : |projParamR b q.1 - projParamR b p.1| ≤ 4 * |q.1 - p.1| := by
      rw [hdiff, abs_div, abs_of_pos hpos_den, div_le_iff₀ hpos_den]
      have hprod : 1 / 4 < (1 - b * q.1) * (1 - b * p.1) := by nlinarith
      nlinarith [abs_nonneg (q.1 - p.1)]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    exact max_le_max hfst (by linarith [abs_nonneg (q.2 - p.2)])
  have hN2 : (volume : Measure (ℝ × ℝ)) (N ×ˢ Icc (0 : ℝ) 1) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hN, zero_mul]
  have hf2_lip : LipschitzOnWith (4 : ℝ≥0) f2 (N ×ˢ Icc (0 : ℝ) 1) :=
    LipschitzOnWith.of_dist_le_mul fun p hp q hq => by
      simpa only [NNReal.coe_ofNat, dist_eq_norm, norm_sub_rev] using
        hlip p ⟨hN_sub hp.1, hp.2⟩ q ⟨hN_sub hq.1, hq.2⟩
  have himg2 : (volume : Measure (ℝ × ℝ)) (f2 '' (N ×ˢ Icc (0 : ℝ) 1)) = 0 :=
    volume_image_eq_zero_of_lipschitzOn hf2_lip hN2
  have heq : f2 '' (N ×ˢ Icc (0 : ℝ) 1) = (projParamR b '' N) ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨u, v⟩; simp only [mem_image, mem_prod, Prod.exists, f2, Prod.mk.injEq]
    constructor
    · rintro ⟨s, w, ⟨hsN, hwI⟩, rfl, rfl⟩; exact ⟨⟨s, hsN, rfl⟩, hwI⟩
    · rintro ⟨⟨s, hsN, rfl⟩, hvI⟩; exact ⟨s, v, ⟨hsN, hvI⟩, rfl, rfl⟩
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one] at himg2
  exact himg2

/-- Real-analytic function on `Ioo a b` vanishing on a positive-measure subset vanishes everywhere
on `Ioo a b`. -/
lemma analyticOnNhd_eqOn_zero_of_volume_pos {f : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo a b)) (hS_sub : S ⊆ Ioo a b) (hS_pos : 0 < volume S)
    (hfS : ∀ s ∈ S, f s = 0) :
    ∀ s ∈ Ioo a b, f s = 0 := by
  have hacc_ae := ae_not_isolated_of_subset S
  have hnonempty : (S ∩ { s | s ∈ closure (S \ {s}) }).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : S ⊆ { s | ¬ (s ∈ S → s ∈ closure (S \ {s})) } := fun s hs h => by
      have : s ∈ S ∩ { t | t ∈ closure (S \ {t}) } := ⟨hs, h hs⟩
      rw [hempty] at this; exact this
    exact hS_pos.ne' (measure_mono_null hsub (ae_iff.mp hacc_ae))
  obtain ⟨s₀, hs₀S, hs₀_cl⟩ := hnonempty
  have hsub_zero : S \ {s₀} ⊆ { t | f t = 0 } \ {s₀} := fun t ht => ⟨hfS t ht.1, ht.2⟩
  have hcl_zero : s₀ ∈ closure ({ t | f t = 0 } \ {s₀}) := closure_mono hsub_zero hs₀_cl
  exact fun s hs => hf.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_Ioo (hS_sub hs₀S) hcl_zero hs

/-- Construct a real-analytic witness matrix `N(s)` on `Ioo (-r₁) r₁` mapping
`V₁ s ↦ V₂ s` and `F₁ s ↦ F₂ s + h s • V₂ s`, with determinant `a₁ / a₂`. -/
private lemma exists_analytic_witness_N {a₁ a₂ r₁ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    {V₁ V₂ : ℝ → ℝ × ℝ} {h : ℝ → ℝ}
    (hV1_an : AnalyticOnNhd ℝ V₁ (Ioo (-r₁) r₁))
    (hV2_an : AnalyticOnNhd ℝ V₂ (Ioo (-r₁) r₁))
    (hh_an : AnalyticOnNhd ℝ h (Ioo (-r₁) r₁))
    (hV1_ne : ∀ s ∈ Ioo (-r₁) r₁, V₁ s ≠ 0)
    (hV2_ne : ∀ s ∈ Ioo (-r₁) r₁, V₂ s ≠ 0) :
    ∃ N : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => N s i j) (Ioo (-r₁) r₁)) ∧
      (∀ s ∈ Ioo (-r₁) r₁, matApp (N s) (V₁ s) = V₂ s) ∧
      (∀ s ∈ Ioo (-r₁) r₁, matApp (N s) (frameComp (B_orth a₁) (V₁ s)) =
        frameComp (B_orth a₂) (V₂ s) + h s • V₂ s) ∧
      (∀ s ∈ Ioo (-r₁) r₁, (N s).det = a₁ / a₂) := by
  let F₁ : ℝ → ℝ × ℝ := fun s => frameComp (B_orth a₁) (V₁ s)
  let F₂ : ℝ → ℝ × ℝ := fun s => frameComp (B_orth a₂) (V₂ s)
  have hF1_an1 : AnalyticOnNhd ℝ (fun s => (F₁ s).1) (Ioo (-r₁) r₁) := fun s hs => by
    have hnsq_ne : a₁ * normSq2 (V₁ s) ≠ 0 :=
      mul_ne_zero ha₁ (normSq2_pos_of_ne_zero (hV1_ne s hs)).ne'
    have h1 : AnalyticAt ℝ (fun u => (V₁ u).1) s := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hV1_an s hs)
    have h2 : AnalyticAt ℝ (fun u => (V₁ u).2) s := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hV1_an s hs)
    have hden : AnalyticAt ℝ (fun u => a₁ * normSq2 (V₁ u)) s :=
      analyticAt_const.mul ((h1.pow 2).add (h2.pow 2))
    exact ((hden.inv hnsq_ne).mul h2).congr (Eventually.of_forall fun u => by simp [F₁, frameComp_B_orth ha₁])
  have hF1_an2 : AnalyticOnNhd ℝ (fun s => (F₁ s).2) (Ioo (-r₁) r₁) := fun s hs => by
    have hnsq_ne : a₁ * normSq2 (V₁ s) ≠ 0 :=
      mul_ne_zero ha₁ (normSq2_pos_of_ne_zero (hV1_ne s hs)).ne'
    have h1 : AnalyticAt ℝ (fun u => (V₁ u).1) s := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hV1_an s hs)
    have h2 : AnalyticAt ℝ (fun u => (V₁ u).2) s := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hV1_an s hs)
    have hden : AnalyticAt ℝ (fun u => a₁ * normSq2 (V₁ u)) s :=
      analyticAt_const.mul ((h1.pow 2).add (h2.pow 2))
    exact ((hden.inv hnsq_ne).mul h1.neg).congr (Eventually.of_forall fun u => by simp [F₁, frameComp_B_orth ha₁])
  have hF2_an1 : AnalyticOnNhd ℝ (fun s => (F₂ s).1) (Ioo (-r₁) r₁) := fun s hs => by
    have hnsq_ne : a₂ * normSq2 (V₂ s) ≠ 0 :=
      mul_ne_zero ha₂ (normSq2_pos_of_ne_zero (hV2_ne s hs)).ne'
    have h1 : AnalyticAt ℝ (fun u => (V₂ u).1) s := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hV2_an s hs)
    have h2 : AnalyticAt ℝ (fun u => (V₂ u).2) s := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hV2_an s hs)
    have hden : AnalyticAt ℝ (fun u => a₂ * normSq2 (V₂ u)) s :=
      analyticAt_const.mul ((h1.pow 2).add (h2.pow 2))
    exact ((hden.inv hnsq_ne).mul h2).congr (Eventually.of_forall fun u => by simp [F₂, frameComp_B_orth ha₂])
  have hF2_an2 : AnalyticOnNhd ℝ (fun s => (F₂ s).2) (Ioo (-r₁) r₁) := fun s hs => by
    have hnsq_ne : a₂ * normSq2 (V₂ s) ≠ 0 :=
      mul_ne_zero ha₂ (normSq2_pos_of_ne_zero (hV2_ne s hs)).ne'
    have h1 : AnalyticAt ℝ (fun u => (V₂ u).1) s := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hV2_an s hs)
    have h2 : AnalyticAt ℝ (fun u => (V₂ u).2) s := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hV2_an s hs)
    have hden : AnalyticAt ℝ (fun u => a₂ * normSq2 (V₂ u)) s :=
      analyticAt_const.mul ((h1.pow 2).add (h2.pow 2))
    exact ((hden.inv hnsq_ne).mul h1.neg).congr (Eventually.of_forall fun u => by simp [F₂, frameComp_B_orth ha₂])
  let W₂ : ℝ → ℝ × ℝ := fun s => F₂ s + h s • V₂ s
  let N : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
    !![a₁ * (V₁ s).2 * (W₂ s).1 + a₁ * (-(F₁ s).2) * (V₂ s).1,
       a₁ * (-(V₁ s).1) * (W₂ s).1 + a₁ * (F₁ s).1 * (V₂ s).1;
       a₁ * (V₁ s).2 * (W₂ s).2 + a₁ * (-(F₁ s).2) * (V₂ s).2,
       a₁ * (-(V₁ s).1) * (W₂ s).2 + a₁ * (F₁ s).1 * (V₂ s).2]
  have hN_app : ∀ s (u : ℝ × ℝ), matApp (N s) u =
      (a₁ * det2 u (V₁ s)) • W₂ s + (a₁ * det2 (F₁ s) u) • V₂ s := fun s u => by
    ext <;> simp [matApp, N, det2] <;> ring
  have hF1_br : ∀ s ∈ Ioo (-r₁) r₁, a₁ * det2 (F₁ s) (V₁ s) = 1 := fun s hs => by
    simpa [det_B_orth, F₁] using frameComp_det2_self (B := B_orth a₁) (by rw [det_B_orth]; exact ha₁) (hV1_ne s hs)
  have hF2_br : ∀ s ∈ Ioo (-r₁) r₁, a₂ * det2 (F₂ s) (V₂ s) = 1 := fun s hs => by
    simpa [det_B_orth, F₂] using frameComp_det2_self (B := B_orth a₂) (by rw [det_B_orth]; exact ha₂) (hV2_ne s hs)
  have hdet2_self : ∀ v : ℝ × ℝ, det2 v v = 0 := fun v => by unfold det2; ring
  have hN_V1 : ∀ s ∈ Ioo (-r₁) r₁, matApp (N s) (V₁ s) = V₂ s := fun s hs => by
    rw [hN_app, hdet2_self, mul_zero, zero_smul, zero_add, hF1_br s hs, one_smul]
  have hN_F1 : ∀ s ∈ Ioo (-r₁) r₁, matApp (N s) (F₁ s) = W₂ s := fun s hs => by
    rw [hN_app, hF1_br s hs, one_smul, hdet2_self, mul_zero, zero_smul, add_zero]
  refine ⟨N, ?_, hN_V1, hN_F1, fun s hs => ?_⟩
  · have hV1_1 : AnalyticOnNhd ℝ (fun s => (V₁ s).1) (Ioo (-r₁) r₁) := fun s hs =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hV1_an s hs)
    have hV1_2 : AnalyticOnNhd ℝ (fun s => (V₁ s).2) (Ioo (-r₁) r₁) := fun s hs =>
      (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hV1_an s hs)
    have hV2_1 : AnalyticOnNhd ℝ (fun s => (V₂ s).1) (Ioo (-r₁) r₁) := fun s hs =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (hV2_an s hs)
    have hV2_2 : AnalyticOnNhd ℝ (fun s => (V₂ s).2) (Ioo (-r₁) r₁) := fun s hs =>
      (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (hV2_an s hs)
    have hW2_1 : AnalyticOnNhd ℝ (fun s => (W₂ s).1) (Ioo (-r₁) r₁) := fun s hs =>
      (hF2_an1 s hs).add ((hh_an s hs).mul (hV2_1 s hs))
    have hW2_2 : AnalyticOnNhd ℝ (fun s => (W₂ s).2) (Ioo (-r₁) r₁) := fun s hs =>
      (hF2_an2 s hs).add ((hh_an s hs).mul (hV2_2 s hs))
    intro i j s hs
    fin_cases i <;> fin_cases j <;> dsimp only [N, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact ((analyticAt_const.mul (hV1_2 s hs)).mul (hW2_1 s hs)).add
        ((analyticAt_const.mul (hF1_an2 s hs).neg).mul (hV2_1 s hs))
    · exact ((analyticAt_const.mul (hV1_1 s hs).neg).mul (hW2_1 s hs)).add
        ((analyticAt_const.mul (hF1_an1 s hs)).mul (hV2_1 s hs))
    · exact ((analyticAt_const.mul (hV1_2 s hs)).mul (hW2_2 s hs)).add
        ((analyticAt_const.mul (hF1_an2 s hs).neg).mul (hV2_2 s hs))
    · exact ((analyticAt_const.mul (hV1_1 s hs).neg).mul (hW2_2 s hs)).add
        ((analyticAt_const.mul (hF1_an1 s hs)).mul (hV2_2 s hs))
  · have h1 : (N s).det * det2 (F₁ s) (V₁ s) = det2 (W₂ s) (V₂ s) := by
      rw [← hN_F1 s hs, ← hN_V1 s hs, det2_matApp]
    have h2 : det2 (W₂ s) (V₂ s) = det2 (F₂ s) (V₂ s) := by dsimp only [W₂, det2]; simp; ring
    have hd1 : det2 (F₁ s) (V₁ s) = a₁⁻¹ := eq_inv_of_mul_eq_one_right (hF1_br s hs)
    have hd2 : det2 (F₂ s) (V₂ s) = a₂⁻¹ := eq_inv_of_mul_eq_one_right (hF2_br s hs)
    rw [h2, hd1, hd2] at h1
    calc (N s).det = ((N s).det * a₁⁻¹) * a₁ := by rw [mul_assoc, inv_mul_cancel₀ ha₁, mul_one]
      _ = a₂⁻¹ * a₁ := by rw [h1]
      _ = a₁ / a₂ := by rw [div_eq_mul_inv, mul_comm]

/-- Projective reparametrization restricted to a subinterval `Ioo a b_hi ⊆ Ioo (-r₁) r₁`. -/
private lemma projParamR_subinterval_transfer {r₁ b a b_hi : ℝ} {S_proj : Set ℝ}
    (hr₁ : 0 < r₁) (hbr : |b| * r₁ < 1 / 2) (hab : a < b_hi)
    (hIab_r1 : Ioo a b_hi ⊆ Ioo (-r₁) r₁)
    (hSproj_m : MeasurableSet S_proj) (hSproj_sub : S_proj ⊆ Ioo a b_hi)
    (hSproj_pos : 0 < volume S_proj) :
    let φ : ℝ → ℝ := fun s => projParamR b s
    let ψ : ℝ → ℝ := fun t => t / (1 + b * t)
    let a' : ℝ := φ a
    let b' : ℝ := φ b_hi
    let S_t : Set ℝ := ψ ⁻¹' S_proj ∩ Ioo a' b'
    a' < b' ∧
    (∀ s ∈ Ioo a b_hi, φ s ∈ Ioo a' b' ∧ ψ (φ s) = s) ∧
    (∀ t ∈ Ioo a' b', ψ t ∈ Ioo a b_hi ∧ φ (ψ t) = t) ∧
    AnalyticOnNhd ℝ ψ (Ioo a' b') ∧
    MeasurableSet S_t ∧ 0 < volume S_t := by
  intro φ ψ a' b' S_t
  obtain ⟨_, _, hφ_prop, hψ_prop, hψ_an, hS_img⟩ := projParamR_bij_and_volume_pos hr₁ hbr
  have ha_ge : -r₁ ≤ a := by
    by_contra hlt; push Not at hlt
    have ht_mem : (a + min b_hi (-r₁)) / 2 ∈ Ioo a b_hi := by
      have h1 : a < min b_hi (-r₁) := lt_min hab hlt
      exact ⟨by linarith, by linarith [min_le_left b_hi (-r₁)]⟩
    have := (hIab_r1 ht_mem).1
    linarith [min_le_right b_hi (-r₁)]
  have hb_le : b_hi ≤ r₁ := by
    by_contra hlt; push Not at hlt
    have ht_mem : (max a r₁ + b_hi) / 2 ∈ Ioo a b_hi := by
      have h1 : max a r₁ < b_hi := max_lt hab hlt
      exact ⟨by linarith [le_max_left a r₁], by linarith⟩
    have := (hIab_r1 ht_mem).2
    linarith [le_max_right a r₁]
  have h1m_Icc : ∀ s ∈ Icc (-r₁) r₁, 1 / 2 < 1 - b * s := fun s hs => by
    have habs : |b * s| < 1 / 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (abs_nonneg _)).trans_lt hbr
    linarith [(abs_lt.mp habs).2]
  have hφ_strict_Icc : ∀ s₁ ∈ Icc (-r₁) r₁, ∀ s₂ ∈ Icc (-r₁) r₁, s₁ < s₂ → φ s₁ < φ s₂ :=
    fun s₁ hs₁ s₂ hs₂ hlt => by
      have hd1 : 0 < 1 - b * s₁ := by linarith [h1m_Icc s₁ hs₁]
      have hd2 : 0 < 1 - b * s₂ := by linarith [h1m_Icc s₂ hs₂]
      have hsub : φ s₂ - φ s₁ = (s₂ - s₁) / ((1 - b * s₂) * (1 - b * s₁)) := by
        dsimp only [φ, projParamR]; rw [div_sub_div _ _ hd2.ne' hd1.ne']; congr 1; ring
      have hpos : 0 < φ s₂ - φ s₁ := by rw [hsub]; exact div_pos (by linarith) (mul_pos hd2 hd1)
      linarith
  have ha_Icc : a ∈ Icc (-r₁) r₁ := ⟨ha_ge, le_trans hab.le hb_le⟩
  have hb_Icc : b_hi ∈ Icc (-r₁) r₁ := ⟨le_trans ha_ge hab.le, hb_le⟩
  have ha'b' : a' < b' := hφ_strict_Icc a ha_Icc b_hi hb_Icc hab
  have hIab'_sub : Ioo a' b' ⊆ Ioo (φ (-r₁)) (φ r₁) := fun t ht => by
    constructor
    · by_cases heq : -r₁ = a
      · rw [heq]; exact ht.1
      · exact lt_trans (hφ_strict_Icc (-r₁) ⟨le_rfl, by linarith⟩ a ha_Icc (lt_of_le_of_ne ha_ge heq)) ht.1
    · by_cases heq : b_hi = r₁
      · rw [← heq]; exact ht.2
      · exact lt_trans ht.2 (hφ_strict_Icc b_hi hb_Icc r₁ ⟨by linarith, le_rfl⟩ (lt_of_le_of_ne hb_le heq))
  have hψ_maps : ∀ t ∈ Ioo a' b', ψ t ∈ Ioo a b_hi ∧ φ (ψ t) = t := fun t ht => by
    have ht_big := hIab'_sub ht
    have hψ_r1 := (hψ_prop t ht_big).2.1
    have hφψ : φ (ψ t) = t := (hψ_prop t ht_big).2.2
    refine ⟨⟨?_, ?_⟩, hφψ⟩
    · by_contra hle; push Not at hle
      have : t ≤ a' := by
        dsimp only [a']; rw [← hφψ]
        by_cases heq : ψ t = a
        · rw [heq]
        · exact (hφ_strict_Icc (ψ t) ⟨hψ_r1.1.le, hψ_r1.2.le⟩ a ha_Icc (lt_of_le_of_ne hle heq)).le
      linarith [ht.1]
    · by_contra hle; push Not at hle
      have : b' ≤ t := by
        dsimp only [b']; rw [← hφψ]
        by_cases heq : b_hi = ψ t
        · rw [← heq]
        · exact (hφ_strict_Icc b_hi hb_Icc (ψ t) ⟨hψ_r1.1.le, hψ_r1.2.le⟩ (lt_of_le_of_ne hle heq)).le
      linarith [ht.2]
  have hSt_eq : S_t = ψ ⁻¹' S_proj ∩ Ioo (φ (-r₁)) (φ r₁) := by
    ext t; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hIab'_sub h2⟩
    · rintro ⟨h1, h2⟩
      have hψ_ab : ψ t ∈ Ioo a b_hi := hSproj_sub h1
      have hφψ : φ (ψ t) = t := (hψ_prop t h2).2.2
      refine ⟨h1, ?_, ?_⟩
      · rw [← hφψ]; exact hφ_strict_Icc a ha_Icc (ψ t) ⟨(hIab_r1 hψ_ab).1.le, (hIab_r1 hψ_ab).2.le⟩ hψ_ab.1
      · rw [← hφψ]; exact hφ_strict_Icc (ψ t) ⟨(hIab_r1 hψ_ab).1.le, (hIab_r1 hψ_ab).2.le⟩ b_hi hb_Icc hψ_ab.2
  obtain ⟨hSt_m0, hSt_pos0⟩ := hS_img S_proj hSproj_m (fun s hs => hIab_r1 (hSproj_sub hs)) hSproj_pos
  refine ⟨ha'b', fun s hs => ⟨⟨hφ_strict_Icc a ha_Icc s ⟨(hIab_r1 hs).1.le, (hIab_r1 hs).2.le⟩ hs.1,
      hφ_strict_Icc s ⟨(hIab_r1 hs).1.le, (hIab_r1 hs).2.le⟩ b_hi hb_Icc hs.2⟩,
      (hφ_prop s (hIab_r1 hs)).2.2.2⟩,
    hψ_maps, hψ_an.mono hIab'_sub, ?_, ?_⟩
  · rw [hSt_eq]; exact hSt_m0
  · rw [hSt_eq]; exact hSt_pos0

/-- Extract an open subinterval `Ioo a b_hi` of `{ s ∈ Ioo (-r₁) r₁ | (D₁_mat s).det ≠ 0 }`
intersecting `A` in positive Lebesgue measure. -/
private lemma exists_good_subinterval_Ioo {r₁ : ℝ} (hr₁_pos : 0 < r₁)
    {D₁_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hD1_an : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => D₁_mat s i j) (Ioo (-r₁) r₁))
    (hD1_0 : D₁_mat 0 = 1)
    {A : Set ℝ} (hA_sub : A ⊆ Ioo (-r₁) r₁)
    (hA_diff_vol : volume (Ioo (-r₁) r₁ \ A) ≤ ENNReal.ofReal (r₁ / 15)) :
    ∃ a b_hi : ℝ, a < b_hi ∧
      Ioo a b_hi ⊆ Ioo (-r₁) r₁ ∧
      (∀ s ∈ Ioo a b_hi, (D₁_mat s).det ≠ 0) ∧
      0 < volume (A ∩ Ioo a b_hi) := by
  have hD1_det_an : AnalyticOnNhd ℝ (fun s => (D₁_mat s).det) (Ioo (-r₁) r₁) := fun s hs => by
    have h1 := ((hD1_an 0 0 s hs).mul (hD1_an 1 1 s hs)).sub
      ((hD1_an 0 1 s hs).mul (hD1_an 1 0 s hs))
    exact h1.congr (Eventually.of_forall fun t => by simp [Matrix.det_fin_two])
  have h0_mem : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁_pos⟩
  have hZ_null : volume { s ∈ Ioo (-r₁) r₁ | (D₁_mat s).det = 0 } = 0 :=
    volume_zeroSet_eq_zero_of_analyticOnNhd_Ioo hD1_det_an h0_mem
      (by rw [hD1_0, Matrix.det_one]; exact one_ne_zero)
  let U : Set ℝ := { s ∈ Ioo (-r₁) r₁ | (D₁_mat s).det ≠ 0 }
  have hU_open : IsOpen U := hD1_det_an.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_ne
  have hA_pos : 0 < volume (A ∩ U) := by
    have hvol_Ioo : volume (Ioo (-r₁) r₁) = ENNReal.ofReal (2 * r₁) := by
      rw [Real.volume_Ioo]; congr 1; ring
    have hle : volume (Ioo (-r₁) r₁) ≤ volume A + volume (Ioo (-r₁) r₁ \ A) := by
      calc volume (Ioo (-r₁) r₁) ≤ volume (A ∪ (Ioo (-r₁) r₁ \ A)) :=
            measure_mono (fun s hs => by by_cases h : s ∈ A <;> simp [h, hs])
        _ ≤ volume A + volume (Ioo (-r₁) r₁ \ A) := measure_union_le _ _
    have hA_ge : ENNReal.ofReal (2 * r₁) ≤ volume A + ENNReal.ofReal (r₁ / 15) := by
      rw [← hvol_Ioo]; exact hle.trans (add_le_add le_rfl hA_diff_vol)
    have hA_pos0 : 0 < volume A := by
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      rw [h0, zero_add] at hA_ge
      have hlt : ENNReal.ofReal (r₁ / 15) < ENNReal.ofReal (2 * r₁) :=
        ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
      exact not_lt.mpr hA_ge hlt
    have hdiff_sub : A \ (A ∩ U) ⊆ { s ∈ Ioo (-r₁) r₁ | (D₁_mat s).det = 0 } := fun s ⟨hsA, hsAU⟩ =>
      ⟨hA_sub hsA, by by_contra hne; exact hsAU ⟨hsA, hA_sub hsA, hne⟩⟩
    have hdiff0 : volume (A \ (A ∩ U)) = 0 := measure_mono_null hdiff_sub hZ_null
    have hle2 : volume A ≤ volume (A ∩ U) + volume (A \ (A ∩ U)) := by
      calc volume A ≤ volume ((A ∩ U) ∪ (A \ (A ∩ U))) :=
            measure_mono (fun s hs => by by_cases h : s ∈ U <;> simp [hs])
        _ ≤ volume (A ∩ U) + volume (A \ (A ∩ U)) := measure_union_le _ _
    rw [hdiff0, add_zero] at hle2
    exact lt_of_lt_of_le hA_pos0 hle2
  obtain ⟨a, b_hi, hab, hIab_sub, hSproj_pos⟩ := exists_Ioo_subset_volume_pos hU_open inter_subset_right hA_pos
  exact ⟨a, b_hi, hab, fun s hs => (hIab_sub hs).1, fun s hs => (hIab_sub hs).2,
    lt_of_lt_of_le hSproj_pos (measure_mono fun s ⟨⟨hsA, _⟩, hsI⟩ => ⟨hsA, hsI⟩)⟩

/-- From `J_proj` diagonal on `Ioo a b_hi` and velocity matching on a positive-measure subset
`S_good ⊆ Ioo a b_hi`, deduce `D₂_mat 0 = N 0 * D₁_mat 0`. -/
private lemma mat_eq_at_zero_of_diag_J {r₁ a b_hi : ℝ} (hr₁_pos : 0 < r₁)
    {D₁_mat D₂_mat N : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {V₁ V₂ : ℝ → ℝ × ℝ} {S_good : Set ℝ}
    (hD1_an : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => D₁_mat s i j) (Ioo (-r₁) r₁))
    (hD2_an : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => D₂_mat s i j) (Ioo (-r₁) r₁))
    (hN_an : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => N s i j) (Ioo (-r₁) r₁))
    (hIab_r1 : Ioo a b_hi ⊆ Ioo (-r₁) r₁)
    (hIab_det : ∀ s ∈ Ioo a b_hi, (D₁_mat s).det ≠ 0)
    (hN_det_ne : ∀ s ∈ Ioo (-r₁) r₁, (N s).det ≠ 0)
    (hN_V1 : ∀ s ∈ Ioo (-r₁) r₁, matApp (N s) (V₁ s) = V₂ s)
    (hV2_ne : ∀ s ∈ Ioo (-r₁) r₁, V₂ s ≠ 0)
    (hSgood_sub : S_good ⊆ Ioo a b_hi) (hSgood_pos : 0 < volume S_good)
    (hvel : ∀ s ∈ S_good, matApp (D₂_mat s * (D₁_mat s)⁻¹) (V₁ s) = V₂ s)
    (hJ_diag : ∀ s ∈ Ioo a b_hi,
      let J := D₂_mat s * (D₁_mat s)⁻¹ * (N s)⁻¹
      J 0 1 = 0 ∧ J 1 0 = 0 ∧ J 0 0 = J 1 1) :
    D₂_mat 0 = N 0 * D₁_mat 0 := by
  have hD_eq : ∀ s ∈ S_good, D₂_mat s = N s * D₁_mat s := fun s hs => by
    have hs_ab : s ∈ Ioo a b_hi := hSgood_sub hs
    have hs_r1 : s ∈ Ioo (-r₁) r₁ := hIab_r1 hs_ab
    have hdet1_s : (D₁_mat s).det ≠ 0 := hIab_det s hs_ab
    let J := D₂_mat s * (D₁_mat s)⁻¹ * (N s)⁻¹
    have hJV2 : matApp J (V₂ s) = V₂ s := by
      have hN_inv_V2 : matApp (N s)⁻¹ (V₂ s) = V₁ s := by
        rw [← hN_V1 s hs_r1, ← matApp_mul, Matrix.nonsing_inv_mul (N s) (isUnit_iff_ne_zero.mpr (hN_det_ne s hs_r1))]
        simp [matApp]
      dsimp only [J]; rw [matApp_mul, hN_inv_V2, hvel s hs]
    obtain ⟨h01, h10, h00⟩ := hJ_diag s hs_ab
    have hJ_smul : matApp J (V₂ s) = (J 0 0) • V₂ s := by
      ext <;> simp [matApp, J, h01, h10, ← h00]
    have hlam1 : J 0 0 = 1 := by
      have h1 : (J 0 0 - 1) • V₂ s = 0 := by rw [sub_smul, one_smul, ← hJ_smul, hJV2, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right (hV2_ne s hs_r1))
    have hJ_one : J = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J, h01, h10, ← h00, hlam1]
    have hinvN : (N s)⁻¹ * N s = 1 := Matrix.nonsing_inv_mul (N s) (isUnit_iff_ne_zero.mpr (hN_det_ne s hs_r1))
    have hinvD1 : (D₁_mat s)⁻¹ * D₁_mat s = 1 := Matrix.nonsing_inv_mul (D₁_mat s) (isUnit_iff_ne_zero.mpr hdet1_s)
    calc D₂_mat s = D₂_mat s * ((D₁_mat s)⁻¹ * D₁_mat s) := by rw [hinvD1, mul_one]
      _ = (D₂_mat s * (D₁_mat s)⁻¹) * ((N s)⁻¹ * N s) * D₁_mat s := by rw [hinvN, mul_one, Matrix.mul_assoc]
      _ = (J * N s) * D₁_mat s := by simp only [J, Matrix.mul_assoc]
      _ = N s * D₁_mat s := by rw [hJ_one, one_mul]
  have hND1_an : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => (N s * D₁_mat s) i j) (Ioo (-r₁) r₁) :=
    analyticOnNhd_mat_mul hN_an hD1_an
  have h0_mem : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁_pos⟩
  ext i j
  have hdiff_an : AnalyticOnNhd ℝ (fun s => (D₂_mat s - N s * D₁_mat s) i j) (Ioo (-r₁) r₁) :=
    fun s hs => (hD2_an i j s hs).sub (hND1_an i j s hs)
  have h0 := analyticOnNhd_eqOn_zero_of_volume_pos hdiff_an
    (fun s hs => hIab_r1 (hSgood_sub hs)) hSgood_pos
    (fun s hs => by rw [hD_eq s hs, sub_self]; rfl) 0 h0_mem
  exact sub_eq_zero.mp h0

/-- Deduce the expanding-vector identity `L E₁ = E₂` from `L Y₁ = Y₂`, `det L = a₁ / a₂`,
and `det2 (L E₁) E₂ = 0`. -/
private lemma eq6_expand_of_stable_and_det {a₁ a₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    {L : Matrix (Fin 2) (Fin 2) ℝ} {E₁ Y₁ E₂ Y₂ : ℝ × ℝ}
    (hbr1 : a₁ * det2 E₁ Y₁ = 1) (hbr2 : a₂ * det2 E₂ Y₂ = 1)
    (hLY : matApp L Y₁ = Y₂) (hLdet : L.det = a₁ / a₂) (hE_line : det2 (matApp L E₁) E₂ = 0) :
    matApp L E₁ = E₂ := by
  have hE2_ne : E₂ ≠ 0 := fun h0 => by rw [h0] at hbr2; simp [det2] at hbr2
  obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hE2_ne hE_line
  have hdet_eq : c * det2 E₂ Y₂ = (a₁ / a₂) * det2 E₁ Y₁ := by
    calc c * det2 E₂ Y₂ = det2 (c • E₂) Y₂ := by unfold det2; simp; ring
      _ = det2 (matApp L E₁) (matApp L Y₁) := by rw [← hc, hLY]
      _ = (a₁ / a₂) * det2 E₁ Y₁ := by rw [det2_matApp, hLdet]
  have hd1 : det2 E₁ Y₁ = a₁⁻¹ := eq_inv_of_mul_eq_one_right hbr1
  have hd2 : det2 E₂ Y₂ = a₂⁻¹ := eq_inv_of_mul_eq_one_right hbr2
  have hdiv : (a₁ / a₂) * a₁⁻¹ = a₂⁻¹ := by field_simp [ha₁, ha₂]
  rw [hd1, hd2, hdiv] at hdet_eq
  have hc1 : c = 1 := by
    have h1 : (c - 1) * a₂⁻¹ = 0 := by linarith only [hdet_eq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (inv_ne_zero ha₂))
  rw [hc, hc1, one_smul]

/-- Pointwise verification of the linear-test hypothesis at `t = projParamR b s`. -/
private lemma linear_test_pointwise {A₂ a₁ a₂ b s t : ℝ}
    {d₂ : SineSchedule} {i₂ : Fin d₂.period}
    {Γ₂ : ℝ → ℝ × ℝ} {V₁ : ℝ × ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hΓ₂_an : AnalyticAt ℝ Γ₂ t)
    {M N : Matrix (Fin 2) (Fin 2) ℝ} {e₁ e₂ : ℝ × ℝ} {χ₂ h_s : ℝ}
    (h1m : 1 / 2 < 1 - b * s) (hφs : projParamR b s = t)
    (hV1_ne : V₁ ≠ 0)
    (hV2_ne : deriv (fun u => Γ₂ (projParamR b u)) s ≠ 0)
    (hbr1 : a₁ * det2 e₁ V₁ = 1)
    (hbr2 : a₂ * det2 e₂ (deriv (fun u => Γ₂ (projParamR b u)) s) = 1)
    (hreg2 : IsScheduleRegular A₂ d₂ (i₂, radianLiftProj (Γ₂ (projParamR b s))) e₂
      (deriv (fun u => Γ₂ (projParamR b u)) s) χ₂)
    (hN_V1 : matApp N V₁ = deriv (fun u => Γ₂ (projParamR b u)) s)
    (hN_F1 : matApp N (frameComp (B_orth a₁) V₁) =
      frameComp (B_orth a₂) (deriv (fun u => Γ₂ (projParamR b u)) s) +
        h_s • deriv (fun u => Γ₂ (projParamR b u)) s)
    (hN_det : N.det ≠ 0)
    (hdiff_c : a₂ * det2 (frameComp (B_orth a₂) (deriv (fun u => Γ₂ (projParamR b u)) s)) e₂ -
      a₁ * det2 (frameComp (B_orth a₁) V₁) e₁ = h_s)
    (hdet_zero : det2 (matApp M e₁) e₂ = 0) :
    ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
      (B_orth a₂).det * det2 E_t (deriv Γ₂ t) = 1 ∧
      IsScheduleRegular A₂ d₂ (i₂, radianLiftProj (Γ₂ t)) E_t (deriv Γ₂ t) χ_t ∧
      scheduleSignedSecant A₂ d₂ i₂.val (Γ₂ t) E_t (0, 0) 0 =
        det2 E_t (matApp (M * N⁻¹) E_t) := by
  let V₂ := deriv (fun u => Γ₂ (projParamR b u)) s
  have h1m_ne : 1 - b * s ≠ 0 := by linarith
  have hc_pos : 0 < (1 - b * s) ^ 2 := sq_pos_of_ne_zero h1m_ne
  have hV2_eq : V₂ = ((1 - b * s) ^ 2)⁻¹ • deriv Γ₂ t := by
    have hφ_der : HasDerivAt (projParamR b) ((1 - b * s) ^ 2)⁻¹ s := by
      have h1 := (hasDerivAt_id' s).div
        ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul b)) h1m_ne
      have hval : (1 * (1 - b * s) - s * (0 - b * 1)) / (1 - b * s) ^ 2 = ((1 - b * s) ^ 2)⁻¹ := by
        field_simp [h1m_ne]; ring
      rwa [hval] at h1
    have hΓ_der : HasDerivAt Γ₂ (deriv Γ₂ t) (projParamR b s) := by
      rw [hφs]; exact hΓ₂_an.differentiableAt.hasDerivAt
    exact (hΓ_der.scomp s hφ_der).deriv
  have hdC2 : deriv Γ₂ t = ((1 - b * s) ^ 2) • V₂ := by
    rw [hV2_eq, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  let E_t : ℝ × ℝ := ((1 - b * s) ^ 2)⁻¹ • e₂
  refine ⟨E_t, χ₂, ?_, ?_, ?_⟩
  · rw [det_B_orth, hdC2]
    have hdet_sc : det2 (((1 - b * s) ^ 2)⁻¹ • e₂) (((1 - b * s) ^ 2) • V₂) = det2 e₂ V₂ := by
      unfold det2; simp; field_simp [hc_pos.ne']
    rw [hdet_sc]; exact hbr2
  · rw [hdC2, ← hφs]
    exact isScheduleRegular_smul_b2 hreg2 (inv_ne_zero hc_pos.ne') hc_pos.ne'
  · rw [scheduleSignedSecant_zero]
    have hc1 := (frameComp_det2_and_cramer (B := B_orth a₁) (by rw [det_B_orth]; exact ha₁)
      hV1_ne (by rw [det_B_orth]; exact hbr1)).2
    have hc2 := (frameComp_det2_and_cramer (B := B_orth a₂) (by rw [det_B_orth]; exact ha₂)
      hV2_ne (by rw [det_B_orth]; exact hbr2)).2
    rw [det_B_orth] at hc1 hc2
    have hNe1 : matApp N e₁ = e₂ := by
      rw [hc1, matApp_add, matApp_smul, hN_F1, hN_V1, add_assoc, ← add_smul,
        show h_s + a₁ * det2 (frameComp (B_orth a₁) V₁) e₁ =
          a₂ * det2 (frameComp (B_orth a₂) V₂) e₂ by linarith only [hdiff_c], ← hc2]
    have hN_inv_e2 : matApp N⁻¹ e₂ = e₁ := by
      rw [← hNe1, ← matApp_mul, Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr hN_det)]
      simp [matApp]
    have hJe2 : matApp (M * N⁻¹) e₂ = matApp M e₁ := by rw [matApp_mul, hN_inv_e2]
    symm
    dsimp only [E_t]
    rw [matApp_smul, hJe2]
    set c_inv : ℝ := ((1 - b * s) ^ 2)⁻¹
    have hsc : det2 (c_inv • e₂) (c_inv • matApp M e₁) =
        -(c_inv ^ 2) * det2 (matApp M e₁) e₂ := by
      unfold det2; simp; ring
    rw [hsc, hdet_zero, mul_zero]

/-! ### 2. Closing Eq. (6) on each graph piece `D.G n` and globally -/

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

/-- Every real polynomial is real-analytic at every point. -/
private lemma analyticAt_poly_eval (Q : Polynomial ℝ) (s : ℝ) :
    AnalyticAt ℝ (fun u => Q.eval u) s := by
  have heq : (fun u => Q.eval u) =
      fun u => ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * u ^ i :=
    funext fun u => Polynomial.eval_eq_sum_range u
  rw [heq]
  exact Finset.analyticAt_fun_sum (Finset.range (Q.natDegree + 1)) fun i _ =>
    analyticAt_const.mul (analyticAt_id.pow i)

/-- Pointwise derivation of Eq. (6) at `x ∈ D.G n` given opaque canonical curves `C₁, C₂`
and the real-analytic differential matrices `D₁_mat, D₂_mat`. -/
private lemma L_mat_eq6_pointwise (n : ℕ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hxK : x ∈ (D.P n).K)
    (hvel : (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1)
    (hE_line : det2 (matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1))
      x.2.2.2.2.2.2.1 = 0)
    (C₁ : CanonicalStableCurve L₁.scale L₁.schedule (D.P n).i₁.val ((D.P n).z₁ x) ((D.P n).E₁ x)
      ((D.P n).Y₁ x) (B_orth L₁.multiplier).det)
    (C₂ : CanonicalStableCurve L₂.scale L₂.schedule (D.P n).i₂.val ((D.P n).z₂ x)
      x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (B_orth L₂.multiplier).det)
    {D₁_mat D₂_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hD1_an : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => D₁_mat t i j) (Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2)))
    (hD2_an : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => D₂_mat t i j) (Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2)))
    (hD1_0 : D₁_mat 0 = 1) (hD2_0 : D₂_mat 0 = D.L_mat x)
    (hae_t : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (-(D.P n).r_1) ((D.P n).r_1))),
      (D₁_mat t).det ≠ 0 →
        let M := D₂_mat t * (D₁_mat t)⁻¹
        matApp M (deriv (D.liftγ₁ n ((D.P n).z₁ x)) t) = deriv (D.liftγ₂ n ((D.P n).z₁ x)) t ∧
        ∀ (e₁ e₂ : ℝ × ℝ) (χ₁ χ₂ : ℝ),
          IsScheduleRegular L₁.scale L₁.schedule ((D.P n).i₁, radianLiftProj (D.liftγ₁ n ((D.P n).z₁ x) t))
            e₁ (deriv (D.liftγ₁ n ((D.P n).z₁ x)) t) χ₁ →
          IsScheduleRegular L₂.scale L₂.schedule ((D.P n).i₂, radianLiftProj (D.liftγ₂ n ((D.P n).z₁ x) t))
            e₂ (deriv (D.liftγ₂ n ((D.P n).z₁ x)) t) χ₂ →
          det2 (matApp M e₁) e₂ = 0) :
    matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 ∧
    matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 ∧
    (D.L_mat x).det = L₁.multiplier / L₂.multiplier := by
  have hm := (D.P n).mem_spec x hxK
  let r₁ := (D.P n).r_1
  let z₀ := (D.P n).z₁ x
  let b := (D.P n).b₁ x
  have hr₁_pos : 0 < r₁ := (D.P n).hr1_pos
  have hr₁_half : r₁ < (D.P n).r_0 / 2 := lt_trans (D.P n).hr1_lt (by linarith [(D.P n).hr0_pos])
  have hr₁_r0 : r₁ < (D.P n).r_0 := lt_trans hr₁_half (by linarith [(D.P n).hr0_pos])
  have hIoo_sub_half : Ioo (-r₁) r₁ ⊆ Ioo (-(D.P n).r_0 / 2) ((D.P n).r_0 / 2) := fun s hs =>
    ⟨by linarith [hs.1, hr₁_half], by linarith [hs.2, hr₁_half]⟩
  have hIoo_sub_r0 : Ioo (-r₁) r₁ ⊆ Ioo (-(D.P n).r_0) ((D.P n).r_0) := fun s hs =>
    ⟨by linarith [hs.1, hr₁_r0], by linarith [hs.2, hr₁_r0]⟩
  have hbr : |b| * r₁ < 1 / 2 := by
    have h1 : |b| * r₁ ≤ (D.P n).B_max * ((D.P n).r_0 / 4) :=
      mul_le_mul hm.2.2.2.2.2.2.1 (D.P n).hr1_lt.le hr₁_pos.le (D.P n).hBmax
    nlinarith [(D.P n).h4Br0, (D.P n).hr0_pos, (D.P n).hBmax]
  obtain ⟨_, _, hspec_eq, hspec_lin, hspec_eta, Q, A, _, hA_m, hA_sub, hA_diff_vol, hA_spec⟩ :=
    (D.P n).curve_spec x hxK C₁ C₂
  let φ : ℝ → ℝ := fun s => projParamR b s
  let ψ : ℝ → ℝ := fun t => t / (1 + b * t)
  obtain ⟨_, _, hφ_prop, _, _, _⟩ := projParamR_bij_and_volume_pos hr₁_pos hbr
  let γ_c : ℝ → ℝ × ℝ := fun s => C₁.Γ 0 (φ s)
  let η_c : ℝ → ℝ × ℝ := fun s => C₂.Γ 0 (φ s)
  have hlift1_eq : ∀ s ∈ Ioo (-r₁) r₁, D.liftγ₁ n z₀ s = γ_c s := fun s hs => by
    unfold liftγ₁; rw [D.liftγ₁_C_eq n hxK (s : ℂ), (hspec_eq s (hIoo_sub_r0 hs)).1]; rfl
  have hlift2_eq : ∀ s ∈ Ioo (-r₁) r₁, D.liftγ₂ n z₀ s = η_c s := fun s hs => by
    unfold liftγ₂; rw [D.liftγ₂_C_eq n hxK (s : ℂ), (hspec_eq s (hIoo_sub_r0 hs)).2.2.1]; rfl
  have hderiv1_eq : ∀ s ∈ Ioo (-r₁) r₁, deriv (D.liftγ₁ n z₀) s = deriv γ_c s := fun s hs =>
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hlift1_eq)
  have hderiv2_eq : ∀ s ∈ Ioo (-r₁) r₁, deriv (D.liftγ₂ n z₀) s = deriv η_c s := fun s hs =>
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hlift2_eq)
  have hφ_an : AnalyticOnNhd ℝ φ (Ioo (-r₁) r₁) := fun s hs =>
    analyticAt_id.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
      (by linarith [(hφ_prop s hs).1])
  let V₁ : ℝ → ℝ × ℝ := fun s => deriv γ_c s
  let V₂ : ℝ → ℝ × ℝ := fun s => deriv η_c s
  have hV1_an : AnalyticOnNhd ℝ V₁ (Ioo (-r₁) r₁) := fun s hs =>
    (((C₁.analytic 0 (φ s) (mem_univ _)).comp (hφ_an s hs)).deriv)
  have hV2_an : AnalyticOnNhd ℝ V₂ (Ioo (-r₁) r₁) := fun s hs =>
    (((C₂.analytic 0 (φ s) (mem_univ _)).comp (hφ_an s hs)).deriv)
  have hV1_ne : ∀ s ∈ Ioo (-r₁) r₁, V₁ s ≠ 0 := fun s hs h0 => by
    have hge := (hspec_eta s hs).1
    rw [show deriv (fun u => C₁.Γ 0 (projParamR b u)) s = V₁ s from rfl, h0] at hge
    norm_num [norm2, normSq2] at hge
    linarith [(D.P n).hηy_pos]
  have hV2_ne : ∀ s ∈ Ioo (-r₁) r₁, V₂ s ≠ 0 := fun s hs h0 => by
    have hge := (hspec_eta s hs).2
    rw [show deriv (fun u => C₂.Γ 0 (projParamR b u)) s = V₂ s from rfl, h0] at hge
    norm_num [norm2, normSq2] at hge
    linarith [(D.P n).hηy_pos]
  let G₁ : ℝ → ℝ := fun s => ((D.P n).G₁_C x (s : ℂ)).re
  let G₂ : ℝ → ℝ := fun s => ((D.P n).G₂_C x (s : ℂ)).re
  have hG1_an : AnalyticOnNhd ℝ G₁ (Ioo (-r₁) r₁) :=
    (analyticOnNhd_real_of_holo_C hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1).mono hIoo_sub_r0
  have hG2_an : AnalyticOnNhd ℝ G₂ (Ioo (-r₁) r₁) :=
    (analyticOnNhd_real_of_holo_C hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).mono hIoo_sub_r0
  have hQ_an : AnalyticOnNhd ℝ (fun s => Q.eval s) (Ioo (-r₁) r₁) := fun s _ => analyticAt_poly_eval Q s
  let h : ℝ → ℝ := fun s => Q.eval s - G₂ s + G₁ s
  have hh_an : AnalyticOnNhd ℝ h (Ioo (-r₁) r₁) := fun s hs =>
    ((hQ_an s hs).sub (hG2_an s hs)).add (hG1_an s hs)
  -- Build the real-analytic witness matrix `N(s)` sending `V₁ s ↦ V₂ s` and `F₁ s ↦ F₂ s + h s • V₂ s`
  obtain ⟨N, hN_an, hN_V1, hN_F1, hN_det⟩ := exists_analytic_witness_N
    L₁.multiplier_ne_zero L₂.multiplier_ne_zero hV1_an hV2_an hh_an hV1_ne hV2_ne
  have hN_det_ne : ∀ s ∈ Ioo (-r₁) r₁, (N s).det ≠ 0 := fun s hs => by
    rw [hN_det s hs]; exact div_ne_zero L₁.multiplier_ne_zero L₂.multiplier_ne_zero
  -- Find an open interval `Ioo a b_hi ⊆ { s ∈ Ioo (-r₁) r₁ | (D₁_mat s).det ≠ 0 }` with `0 < volume (A ∩ Ioo a b_hi)`
  have hD1_an_r1 : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => D₁_mat s i j) (Ioo (-r₁) r₁) :=
    fun i j => (hD1_an i j).mono hIoo_sub_half
  have hD2_an_r1 : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => D₂_mat s i j) (Ioo (-r₁) r₁) :=
    fun i j => (hD2_an i j).mono hIoo_sub_half
  have h0_mem : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁_pos⟩
  obtain ⟨a, b_hi, hab, hIab_r1, hIab_det, hSproj_vol_pos⟩ :=
    exists_good_subinterval_Ioo hr₁_pos hD1_an_r1 hD1_0 hA_sub hA_diff_vol
  let S_proj : Set ℝ := A ∩ Ioo a b_hi
  have hSproj_m : MeasurableSet S_proj := hA_m.inter measurableSet_Ioo
  -- Define `J_proj s := D₂_mat s * (D₁_mat s)⁻¹ * (N s)⁻¹` on `Ioo a b_hi`
  let J_proj : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s => D₂_mat s * (D₁_mat s)⁻¹ * (N s)⁻¹
  have hJproj_an : ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun s => J_proj s i j) (Ioo a b_hi) :=
    analyticOnNhd_mat_mul
      (analyticOnNhd_mat_mul (fun i j => (hD2_an_r1 i j).mono hIab_r1)
        (analyticOnNhd_mat_inv (fun i j => (hD1_an_r1 i j).mono hIab_r1) hIab_det))
      (analyticOnNhd_mat_inv (fun i j => (hN_an i j).mono hIab_r1) (fun s hs => hN_det_ne s (hIab_r1 hs)))
  -- Apply the linear obstruction test in `(D.P n).curve_spec` on `Ioo (φ a) (φ b_hi)`
  let a' := φ a
  let b' := φ b_hi
  let S_t : Set ℝ := ψ ⁻¹' S_proj ∩ Ioo a' b'
  obtain ⟨ha'b', hφ_sub, hψ_sub, hψ_an_sub, hSt_m, hSt_pos⟩ :=
    projParamR_subinterval_transfer hr₁_pos hbr hab hIab_r1 hSproj_m inter_subset_right hSproj_vol_pos
  -- Transfer the a.e. identity `hae_t` from `s ∈ Ioo (-r₁) r₁` to `t ∈ S_t`
  let Bad_s : Set ℝ :=
    { s ∈ Ioo (-r₁) r₁ |
      ¬ ((D₁_mat s).det ≠ 0 →
        let M := D₂_mat s * (D₁_mat s)⁻¹
        matApp M (deriv (D.liftγ₁ n z₀) s) = deriv (D.liftγ₂ n z₀) s ∧
        ∀ (e₁ e₂ : ℝ × ℝ) (χ₁ χ₂ : ℝ),
          IsScheduleRegular L₁.scale L₁.schedule ((D.P n).i₁, radianLiftProj (D.liftγ₁ n z₀ s))
            e₁ (deriv (D.liftγ₁ n z₀) s) χ₁ →
          IsScheduleRegular L₂.scale L₂.schedule ((D.P n).i₂, radianLiftProj (D.liftγ₂ n z₀ s))
            e₂ (deriv (D.liftγ₂ n z₀) s) χ₂ →
          det2 (matApp M e₁) e₂ = 0) }
  have hBad_s_null : volume Bad_s = 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae_t
    apply measure_mono_null _ hae_t
    rintro s ⟨hs1, hs2⟩
    exact ⟨hs2, hs1⟩
  have hBad_t_null : volume (φ '' Bad_s) = 0 :=
    volume_image_projParamR_eq_zero hbr (fun s hs => hs.1) hBad_s_null
  have hSt_ae : ∀ᵐ t ∂(volume.restrict S_t),
      ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
        (B_orth L₂.multiplier).det * det2 E_t (deriv (C₂.Γ 0) t) = 1 ∧
        IsScheduleRegular L₂.scale L₂.schedule ((D.P n).i₂, radianLiftProj (C₂.Γ 0 t)) E_t (deriv (C₂.Γ 0) t) χ_t ∧
        scheduleSignedSecant L₂.scale L₂.schedule (D.P n).i₂.val (C₂.Γ 0 t) E_t (0, 0) 0 =
          det2 E_t (matApp (J_proj (ψ t)) E_t) := by
    have hnotBad : ∀ᵐ t ∂(volume.restrict S_t), t ∉ φ '' Bad_s := by
      rw [ae_iff, Measure.restrict_apply' hSt_m]
      apply measure_mono_null _ hBad_t_null
      rintro t ⟨ht, _⟩
      exact of_not_not ht
    filter_upwards [ae_restrict_mem hSt_m, hnotBad] with t ⟨htS, htI⟩ ht_good
    let s := ψ t
    have hsA : s ∈ A := htS.1
    have hs_ab : s ∈ Ioo a b_hi := htS.2
    have hs_r1 : s ∈ Ioo (-r₁) r₁ := hIab_r1 hs_ab
    have hφs : φ s = t := (hψ_sub t htI).2
    have hs_notBad : s ∉ Bad_s := fun hbad => ht_good ⟨s, hbad, hφs⟩
    have hid_s : (let M := D₂_mat s * (D₁_mat s)⁻¹
        matApp M (deriv (D.liftγ₁ n z₀) s) = deriv (D.liftγ₂ n z₀) s ∧
        ∀ (e₁ e₂ : ℝ × ℝ) (χ₁ χ₂ : ℝ),
          IsScheduleRegular L₁.scale L₁.schedule ((D.P n).i₁, radianLiftProj (D.liftγ₁ n z₀ s))
            e₁ (deriv (D.liftγ₁ n z₀) s) χ₁ →
          IsScheduleRegular L₂.scale L₂.schedule ((D.P n).i₂, radianLiftProj (D.liftγ₂ n z₀ s))
            e₂ (deriv (D.liftγ₂ n z₀) s) χ₂ →
          det2 (matApp M e₁) e₂ = 0) := by
      by_contra hnot; exact hs_notBad ⟨hs_r1, fun h => hnot (h (hIab_det s hs_ab))⟩
    obtain ⟨e₁, e₂, χ₁_s, χ₂_s, hbr1, hbr2, hreg1_s, hreg2_s, _, _, _, _, hshear⟩ := hA_spec s hsA
    have hG1_s : G₁ s = (1 - b * s) ^ 4 * curveShearSeries (B_orth L₁.multiplier) C₁ (φ s) := by
      dsimp only [G₁]; rw [(hspec_eq s (hIoo_sub_r0 hs_r1)).2.1]; exact Complex.ofReal_re _
    have hG2_s : G₂ s = (1 - b * s) ^ 4 * curveShearSeries (B_orth L₂.multiplier) C₂ (φ s) := by
      dsimp only [G₂]; rw [(hspec_eq s (hIoo_sub_r0 hs_r1)).2.2.2]; exact Complex.ofReal_re _
    have hdiff_c : L₂.multiplier * det2 (frameComp (B_orth L₂.multiplier) (V₂ s)) e₂ -
        L₁.multiplier * det2 (frameComp (B_orth L₁.multiplier) (V₁ s)) e₁ = h s := by
      dsimp only [h]; rw [hG1_s, hG2_s]; linarith only [hshear]
    have hdet_zero : det2 (matApp (D₂_mat s * (D₁_mat s)⁻¹) e₁) e₂ = 0 := by
      apply hid_s.2 e₁ e₂ χ₁_s χ₂_s
      · rwa [hlift1_eq s hs_r1, hderiv1_eq s hs_r1]
      · rwa [hlift2_eq s hs_r1, hderiv2_eq s hs_r1]
    have hres := linear_test_pointwise (A₂ := L₂.scale) (a₁ := L₁.multiplier) (a₂ := L₂.multiplier)
      (b := b) (s := s) (t := t) (d₂ := L₂.schedule) (i₂ := (D.P n).i₂)
      (Γ₂ := C₂.Γ 0) (V₁ := V₁ s) (M := D₂_mat s * (D₁_mat s)⁻¹) (N := N s)
      (e₁ := e₁) (e₂ := e₂) (χ₂ := χ₂_s) (h_s := h s)
      L₁.multiplier_ne_zero L₂.multiplier_ne_zero
      (C₂.analytic 0 t (mem_univ _)) (hφ_prop s hs_r1).1 hφs (hV1_ne s hs_r1) (hV2_ne s hs_r1)
      hbr1 hbr2 hreg2_s (hN_V1 s hs_r1) (hN_F1 s hs_r1) (hN_det_ne s hs_r1) hdiff_c hdet_zero
    exact hres
  have hJ_diag_t := hspec_lin a' b' S_t (fun _ => (0, 0)) (fun t => J_proj (ψ t))
    ha'b' hSt_m inter_subset_right hSt_pos analyticOnNhd_const
    (fun i j t ht => (hJproj_an i j (ψ t) (hψ_sub t ht).1).comp (hψ_an_sub t ht))
    hSt_ae
  -- Therefore `J_proj s = (J_proj s 0 0) • 1` on `Ioo a b_hi`, and equals `1` on `S_proj \ Bad_s`
  have hJ_diag : ∀ s ∈ Ioo a b_hi, J_proj s 0 1 = 0 ∧ J_proj s 1 0 = 0 ∧ J_proj s 0 0 = J_proj s 1 1 := fun s hs => by
    have h1 := hJ_diag_t (φ s) (hφ_sub s hs).1
    have hψφ : ψ (φ s) = s := (hφ_sub s hs).2
    rw [hψφ] at h1
    exact h1.2
  -- Conclude `D₂_mat 0 = N 0 * D₁_mat 0` via `mat_eq_at_zero_of_diag_J`
  let S_good : Set ℝ := S_proj \ Bad_s
  have hSgood_pos : 0 < volume S_good := by
    have hle : volume S_proj ≤ volume S_good + volume Bad_s := by
      calc volume S_proj ≤ volume (S_good ∪ Bad_s) :=
            measure_mono (fun s hs => by by_cases h : s ∈ Bad_s <;> simp [S_good, h, hs])
        _ ≤ volume S_good + volume Bad_s := measure_union_le _ _
    rw [hBad_s_null, add_zero] at hle
    exact lt_of_lt_of_le hSproj_vol_pos hle
  have hD2_eq_ND1_0 : D₂_mat 0 = N 0 * D₁_mat 0 :=
    mat_eq_at_zero_of_diag_J hr₁_pos hD1_an_r1 hD2_an_r1 hN_an hIab_r1 hIab_det hN_det_ne hN_V1
      hV2_ne (fun s (hs : s ∈ S_good) => hs.1.2) hSgood_pos (fun s ⟨⟨_, hs_ab⟩, hs_notBad⟩ => by
        have hs_r1 : s ∈ Ioo (-r₁) r₁ := hIab_r1 hs_ab
        have hid_s : matApp (D₂_mat s * (D₁_mat s)⁻¹) (deriv (D.liftγ₁ n z₀) s) = deriv (D.liftγ₂ n z₀) s := by
          by_contra hnot; exact hs_notBad ⟨hs_r1, fun h => hnot (h (hIab_det s hs_ab)).1⟩
        rwa [hderiv1_eq s hs_r1, hderiv2_eq s hs_r1] at hid_s) hJ_diag
  have hL_eq_N0 : D.L_mat x = N 0 := by rw [← hD2_0, hD2_eq_ND1_0, hD1_0, mul_one]
  -- Evaluate `V₁ 0` and `V₂ 0` and conclude Eq. (6)
  have hφ0_der : HasDerivAt φ 1 0 := by
    have h1 := (hasDerivAt_id' (0 : ℝ)).fun_div
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id' (0 : ℝ)).const_mul b)) (by norm_num)
    have hval : (1 * (1 - b * 0) - 0 * (0 - b * 1)) / (1 - b * 0) ^ 2 = 1 := by ring
    rwa [hval] at h1
  have hV1_0 : V₁ 0 = normStableVel L₁.scale L₁.schedule x.1 := by
    have hΓ1 : HasDerivAt (C₁.Γ 0) (deriv (C₁.Γ 0) 0) (φ 0) := by
      rw [show φ 0 = 0 by simp [φ, projParamR]]
      exact (C₁.analytic 0 0 (mem_univ _)).differentiableAt.hasDerivAt
    have hd : deriv γ_c 0 = (1 : ℝ) • deriv (C₁.Γ 0) 0 := (hΓ1.scomp (0 : ℝ) hφ0_der).deriv
    change deriv γ_c 0 = _
    rw [hd, one_smul, C₁.vel0, hvel.2]
  have hV2_0 : V₂ 0 = x.2.2.2.2.2.2.2 := by
    have hΓ2 : HasDerivAt (C₂.Γ 0) (deriv (C₂.Γ 0) 0) (φ 0) := by
      rw [show φ 0 = 0 by simp [φ, projParamR]]
      exact (C₂.analytic 0 0 (mem_univ _)).differentiableAt.hasDerivAt
    have hd : deriv η_c 0 = (1 : ℝ) • deriv (C₂.Γ 0) 0 := (hΓ2.scomp (0 : ℝ) hφ0_der).deriv
    change deriv η_c 0 = _
    rw [hd, one_smul, C₂.vel0]
  have hLY : matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 := by
    rw [hL_eq_N0, ← hV1_0, hN_V1 0 h0_mem, hV2_0]
  have hLdet : (D.L_mat x).det = L₁.multiplier / L₂.multiplier := by
    rw [hL_eq_N0, hN_det 0 h0_mem]
  have hLE : matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 :=
    eq6_expand_of_stable_and_det L₁.multiplier_ne_zero L₂.multiplier_ne_zero
      (by rw [← hvel.1, ← hvel.2]; simpa [det_B_orth] using hm.2.2.2.2.2.2.2.2.1)
      (by simpa [det_B_orth] using hm.2.2.2.2.2.2.2.2.2.1) hLY hLdet hE_line
  exact ⟨hLE, hLY, hLdet⟩

/-- Eq. (6) holds at `C.σ_fin`-a.e. `x ∈ D.G n`. -/
theorem L_mat_eq6_on_G_ae (n : ℕ)
    (hnorm : ∀ x ∈ (D.P n).K,
      (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1) :
    ∀ᵐ x ∂C.σ_fin, x ∈ D.G n →
      matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 ∧
      matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 ∧
      (D.L_mat x).det = L₁.multiplier / L₂.multiplier := by
  filter_upwards [D.ae_baseDiff_stableArc_identities n hnorm, D.L_mat_preserves_expanding_line_ae]
    with x hid hE_line hxG
  have hxK : x ∈ (D.P n).K := by rw [D.G_eq_diff n] at hxG; exact hxG.1
  have hm := (D.P n).mem_spec x hxK
  obtain ⟨D₁_mat, D₂_mat, hD1_an, hD2_an, hD1_0, hD2_0, hae_t⟩ := hid hxG
  obtain ⟨χ₁_x, hreg₁_x⟩ := hm.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨χ₂_x, hreg₂_x⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1
  let C₁ : CanonicalStableCurve L₁.scale L₁.schedule (D.P n).i₁.val ((D.P n).z₁ x) ((D.P n).E₁ x)
      ((D.P n).Y₁ x) (B_orth L₁.multiplier).det :=
    mkCanonicalCurve (z := ((D.P n).i₁, x.1.1.2)) L₁.scale_pos (by rw [det_B_orth]; exact L₁.multiplier_ne_zero)
      hm.2.2.2.2.1 hreg₁_x hm.2.2.2.2.2.2.2.2.1
  let C₂ : CanonicalStableCurve L₂.scale L₂.schedule (D.P n).i₂.val ((D.P n).z₂ x)
      x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (B_orth L₂.multiplier).det :=
    mkCanonicalCurve (z := ((D.P n).i₂, x.2.2.2.2.2.1)) L₂.scale_pos (by rw [det_B_orth]; exact L₂.multiplier_ne_zero)
      hm.2.2.2.2.2.1 hreg₂_x hm.2.2.2.2.2.2.2.2.2.1
  exact D.L_mat_eq6_pointwise n hxK (hnorm x hxK) hE_line C₁ C₂ hD1_an hD2_an hD1_0 hD2_0 hae_t

/-- Full-`C.σ_fin`-measure Derivative Identity Eq. (6) across all graph pieces. -/
theorem L_mat_eq6_ae
    (hnorm : ∀ n : ℕ, ∀ x ∈ (D.P n).K,
      (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1) :
    ∀ᵐ x ∂C.σ_fin,
      matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 ∧
      matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 ∧
      (D.L_mat x).det = L₁.multiplier / L₂.multiplier := by
  have hcov : ∀ᵐ x ∂C.σ_fin, x ∈ ⋃ n : ℕ, D.G n := ae_iff.mpr D.iUnion_G_compl_null
  have hall : ∀ᵐ x ∂C.σ_fin, ∀ n : ℕ, x ∈ D.G n →
      matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 ∧
      matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 ∧
      (D.L_mat x).det = L₁.multiplier / L₂.multiplier :=
    ae_all_iff.mpr fun n => D.L_mat_eq6_on_G_ae n (hnorm n)
  filter_upwards [hcov, hall] with x h1 h2
  obtain ⟨n, hn⟩ := mem_iUnion.mp h1
  exact h2 n hn

end GraphDecomp

/-- Bundled Stage 3a deliverable: there exists a `GraphDecomp C` whose base differential `D.L_mat`
satisfies Eq. (6) for `C.σ_fin`-a.e. `x`. -/
theorem exists_graphDecomp_eq6 {γ : ℝ} (hγ : 1 < γ)
    {L₁ L₂ : RigidityLabel γ} (hA₂_not : L₂.scale ∉ D_exc_R08 γ hγ)
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F) :
    ∃ D : GraphDecomp C,
      (∀ n : ℕ, ∀ x ∈ (D.P n).K,
        (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
        (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1) ∧
      ∀ᵐ x ∂C.σ_fin,
        matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 ∧
        matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 ∧
        (D.L_mat x).det = L₁.multiplier / L₂.multiplier := by
  obtain ⟨D, hnorm⟩ := exists_graphDecomp_normVel hγ hA₂_not C
  exact ⟨D, hnorm, D.L_mat_eq6_ae hnorm⟩

end SmallParameterStandardMap.Rigidity.R11
