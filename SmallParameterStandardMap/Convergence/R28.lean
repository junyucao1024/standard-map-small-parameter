module

public import SmallParameterStandardMap.Defs
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-!
# R28 (`acdbbff48b1571fa`): Convergence of the Mean Return Exponent at Rotation One Third

Formalizes record `R28`:
1. Determinant and time-reversal frame identities `actionFrame_det`, `reversalFrame_det`, and
   `actionFrame_mul_reversalFrame_det` (`R28` L56–59).
2. The opposite-sign multiplier / cyclic kick schedule obstruction
   `opposite_action_schedule_contradiction`: equal signed physical area multipliers
   `(∓ s_P) / (2π)² = (± s_Q) / (2π)²` at nonzero action `s_P ≠ 0` force `s_Q = -s_P`, so
   one schedule is constant `(1)` and the other is alternating `(1, γ)`, ruling out
   schedule equality (`R28` L65).
3. Monotonicity of `CrossingMatchLaw` in the countable scale exclusion set `CrossingMatchLaw.mono`.
4. `meanReturnExponentConvergence_proof : MeanReturnExponentConvergenceProp`, combining
   `FiniteWindowLimsupProp` (`R02`), `UniformSaddleDataProp` (`R08`),
   `FixedScheduleCurveTestProp` (`R09`), `RegularProfilesProp` (`R23`),
   `ScaleResponseObstructionProp` (`R24`), `VariableLabelRigidityProp` (`R11`),
   `StrictLossTwoPeakArraysProp` (`R18`), `CentralDiskProfileJetsProp` (`R22`), and
   `TwoPeakGridMatchingProp` (`R27`) to prove `lim_{n → ∞} L_{k_n} = L_*(D_+, D_-, C)`.
-/

namespace SmallParameterStandardMap

open MeasureTheory Filter Topology Set

/-! ## 1. Phase-to-physical action frame determinants & schedule contradiction (`R28` L56–65) -/

/-- The phase-to-physical frame `B_s(u, v) = (u, s(u - v)) / (2π)` has determinant `-s / (2π)²`. -/
theorem actionFrame_det (s : ℝ) : (actionFrame s).det = -s / (2 * Real.pi) ^ 2 := by
  unfold actionFrame
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp
  ring

/-- The time-reversal involution `J(u, v) = (-v, -u)` has determinant `-1`. -/
theorem reversalFrame_det : reversalFrame.det = -1 := by
  unfold reversalFrame
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Composing `actionFrame s` with `reversalFrame` flips the determinant sign to `+s / (2π)²`. -/
theorem actionFrame_mul_reversalFrame_det (s : ℝ) :
    (actionFrame s * reversalFrame).det = s / (2 * Real.pi) ^ 2 := by
  rw [Matrix.det_mul, actionFrame_det, reversalFrame_det]
  ring

/-- **Cyclic kick schedule obstruction (`R28` L65):**
On a fixed temporal side `pOnLeft`, the physical area multipliers `(∓ sP) / (2π)²` and
`(± sQ) / (2π)²` have opposite sign conventions. Therefore, if `sP ≠ 0` and the two multipliers
coincide, then `sQ = -sP`, so one action is positive (constant schedule `(1)`) and the other is
negative (alternating schedule `(1, γ)`), contradicting equality of schedules. -/
theorem opposite_action_schedule_contradiction (pOnLeft : Bool) (γ sP sQ : ℝ)
    (hsP : sP ≠ 0)
    (hmul : (if pOnLeft then -1 else 1) * sP / (2 * Real.pi) ^ 2 =
      (if pOnLeft then 1 else -1) * sQ / (2 * Real.pi) ^ 2)
    (hsch : (if 0 < sP then SineSchedule.constant else SineSchedule.alternating γ) =
      (if 0 < sQ then SineSchedule.constant else SineSchedule.alternating γ)) :
    False := by
  have hpi : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  have hlin : (if pOnLeft then -1 else 1) * sP = (if pOnLeft then 1 else -1) * sQ := by
    have h1 :
        ((if pOnLeft then -1 else 1) * sP / (2 * Real.pi) ^ 2) * (2 * Real.pi) ^ 2 =
          ((if pOnLeft then 1 else -1) * sQ / (2 * Real.pi) ^ 2) * (2 * Real.pi) ^ 2 :=
      congrArg (fun x => x * (2 * Real.pi) ^ 2) hmul
    rwa [div_mul_cancel₀ _ hpi, div_mul_cancel₀ _ hpi] at h1
  have hsQ_eq : sQ = -sP := by
    cases pOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlin <;> linarith
  rw [hsQ_eq] at hsch
  rcases lt_or_gt_of_ne hsP with hneg | hpos
  · have hnp : ¬ 0 < sP := not_lt_of_ge hneg.le
    have hpp : 0 < -sP := neg_pos.mpr hneg
    simp only [hnp, hpp, ↓reduceIte] at hsch
    exact SineSchedule.noConfusion hsch
  · have hnp : ¬ 0 < -sP := not_lt_of_ge (neg_nonpos.mpr hpos.le)
    simp only [hpos, hnp, ↓reduceIte] at hsch
    exact SineSchedule.noConfusion hsch

/-! ## 2. Scale-exclusion monotonicity of `CrossingMatchLaw` -/

/-- A `CrossingMatchLaw` avoiding a larger scale exclusion set `D₂` also avoids any subset `D₁ ⊆ D₂`. -/
def CrossingMatchLaw.mono {γ : ℝ} {D₁ D₂ : Set ℝ} (hsub : D₁ ⊆ D₂)
    (M : CrossingMatchLaw γ D₂) : CrossingMatchLaw γ D₁ where
  Ω := M.Ω
  mΩ := M.mΩ
  π := M.π
  isProb := M.isProb
  X₁ := M.X₁
  X₂ := M.X₂
  meas₁ := M.meas₁
  meas₂ := M.meas₂
  regular_and_scale := by
    let _ : MeasurableSpace M.Ω := M.mΩ
    filter_upwards [M.regular_and_scale] with ω hω
    rcases hω with ⟨h1, h2, h3, h4⟩
    exact ⟨fun hm => h1 (hsub hm), fun hm => h2 (hsub hm), h3, h4⟩
  ac₁ := M.ac₁
  ac₂ := M.ac₂
  height_inv := M.height_inv
  stable_inv := M.stable_inv
  analytic_match := M.analytic_match

/-! ## 3. Main convergence theorem (`R28` `meanReturnExponentConvergence_proof`) -/

/-- **`R28` (`acdbbff48b1571fa`): Convergence of the mean return exponent `L_{k_n} → L_*`.**
Combines the finite-window upper bound `limsup L_{k_n} ≤ L_*` (`R02`) with a proof by
contradiction against strict loss `liminf L_{k_n} < L_*`: passing to a subsequence achieving
`liminf` produces a `TwoPeakArrayRealization` (`R18`), upgrades it via central block disks and
single-arm profiles to a `MarkedProfileGrid` (`R22`), matches the fresh intersection `(X, Z)`
to a `CrossingMatchLaw` (`R27`), and forces equal schedules and multipliers (`R11`), contradicting
opposite-sign physical multipliers (`opposite_action_schedule_contradiction`). -/
theorem meanReturnExponentConvergence_proof : MeanReturnExponentConvergenceProp := by
  intro hLimsup hR08 hR09 hR23 hR24 hR11 hR18 hR22 hR27 d_plus d_minus h_mult b C F ks
    D_plus D_minus hSplit hC hDp hDpDm hks_pos hks_lim hDp_lim hDm_lim
  let u : ℕ → ENNReal := fun n => (F.sec (ks n)).meanExponent
  let L_star : ENNReal := limitingMeanExponent D_plus D_minus C
  have h_limsup : Filter.limsup u atTop ≤ L_star :=
    hLimsup d_plus d_minus h_mult b C F ks D_plus D_minus hC hks_pos hks_lim hDp_lim hDm_lim
  refine tendsto_of_le_liminf_of_limsup_le ?_ h_limsup
  by_contra h_not_le
  have h_lt : Filter.liminf u atTop < L_star := lt_of_not_ge h_not_le
  let y : ENNReal := Filter.liminf u atTop
  have hy_ne_top : y ≠ ⊤ := ne_top_of_lt h_lt
  let ℓ : ℝ := y.toReal
  have hℓ_nonneg : 0 ≤ ℓ := ENNReal.toReal_nonneg
  have hℓ_eq : ENNReal.ofReal ℓ = y := ENNReal.ofReal_toReal hy_ne_top
  have hℓ_lt : ENNReal.ofReal ℓ < L_star := by
    rw [hℓ_eq]; exact h_lt
  obtain ⟨x, hx_lim, hx_top⟩ := exists_seq_tendsto_liminf (u := u) (f := atTop)
  rw [show Filter.liminf u atTop = ENNReal.ofReal ℓ from hℓ_eq.symm] at hx_lim
  let ks' : ℕ → ℝ := fun n => ks (x n)
  have hks'_pos : ∀ n, 0 < ks' n := fun n => hks_pos (x n)
  have hks'_lim : Tendsto ks' atTop (𝓝 0) := hks_lim.comp hx_top
  have hDp'_lim : Tendsto (fun n => normSlope d_plus b (ks' n)) atTop (𝓝 D_plus) :=
    hDp_lim.comp hx_top
  have hDm'_lim : Tendsto (fun n => normSlope d_minus b (ks' n)) atTop (𝓝 D_minus) :=
    hDm_lim.comp hx_top
  have hu'_lim : Tendsto (fun n => (F.sec (ks' n)).meanExponent) atTop (𝓝 (ENNReal.ofReal ℓ)) :=
    hx_lim
  obtain ⟨T⟩ := hR18 hR08 hR09 hR23 hR11 d_plus d_minus h_mult b C F ks' D_plus D_minus ℓ
    hSplit hC hDp hDpDm hks'_pos hks'_lim hDp'_lim hDm'_lim hu'_lim hℓ_nonneg hℓ_lt
  let γ : ℝ := D_minus / D_plus
  have hγ : 1 < γ := (one_lt_div hDp).mpr hDpDm
  obtain ⟨D_exc_11, hD11_cnt, hD11_sub, hD11_rig⟩ := hR11 γ hγ
  obtain ⟨D_exc_27, hD27_cnt, hD27_sub, hD27_match⟩ := hR27 hR08 hR09 hR23 hR24 γ hγ
  let D_all : Set ℝ := D_exc_27 ∪ D_exc_11
  have hDall_cnt : D_all.Countable := hD27_cnt.union hD11_cnt
  have hDall_sub : D_all ⊆ Ioi 0 := Set.union_subset hD27_sub hD11_sub
  obtain ⟨G, f₁, _hf₁_meas, hf₁_mp, hf₁_XZ⟩ :=
    hR22 hR23 d_plus d_minus h_mult b C F ks' D_plus D_minus ℓ
      hSplit hC hDp hDpDm hks'_pos hks'_lim hDp'_lim hDm'_lim T D_all hDall_cnt hDall_sub
  obtain ⟨M, f₂, _hf₂_meas, hf₂_mp, hf₂_XZ⟩ :=
    hD27_match D_all Set.subset_union_left G
  let _ : MeasurableSpace T.Ω := T.mΩ
  let _ : MeasurableSpace G.Ω := G.mΩ
  let _ : MeasurableSpace M.Ω := M.mΩ
  have _ : IsProbabilityMeasure T.π := T.isProb
  let M' : CrossingMatchLaw γ D_exc_11 := M.mono Set.subset_union_right
  have h_rig_M : ∀ᵐ z ∂M.π,
      (M.X₁ z).label.schedule = (M.X₂ z).label.schedule ∧
      (M.X₁ z).label.scale = (M.X₂ z).label.scale ∧
      (M.X₁ z).label.multiplier = (M.X₂ z).label.multiplier :=
    hD11_rig M'
  have h_comp_mp : MeasurePreserving (f₂ ∘ f₁) T.π M.π := hf₂_mp.comp hf₁_mp
  have h_rig_T := h_comp_mp.quasiMeasurePreserving.ae h_rig_M
  have h_false : ∀ᵐ ω ∂T.π, False := by
    filter_upwards [T.action_labels, h_rig_T] with ω hact hrig
    rcases hact with ⟨hlP, hlQ, hP_all, hQ_all⟩
    rcases hP_all 0 with ⟨hsP_ne, _hsP_lt, hmulP, hschP, _hscaleP⟩
    rcases hQ_all 0 with ⟨_hsQ_ne, _hsQ_lt, hmulQ, hschQ, _hscaleQ⟩
    rcases hrig with ⟨hsch_eq, _hscale_eq, hmul_eq⟩
    have hX1 : M.X₁ ((f₂ ∘ f₁) ω) = T.X ω := by
      dsimp only [Function.comp_apply]
      rw [(hf₂_XZ (f₁ ω)).1, (hf₁_XZ ω).1]
    have hX2 : M.X₂ ((f₂ ∘ f₁) ω) = T.Z ω := by
      dsimp only [Function.comp_apply]
      rw [(hf₂_XZ (f₁ ω)).2, (hf₁_XZ ω).2]
    rw [hX1, hX2, ← hlP, ← hlQ] at hsch_eq hmul_eq
    rw [hmulP, hmulQ] at hmul_eq
    rw [hschP, hschQ] at hsch_eq
    exact opposite_action_schedule_contradiction T.pOnLeft γ (T.sP 0 ω) (T.sQ 0 ω)
      hsP_ne hmul_eq hsch_eq
  obtain ⟨_ω, hFalse⟩ := h_false.exists
  exact hFalse

end SmallParameterStandardMap
