module

public import SmallParameterStandardMap.Rigidity.R09.Step1c_ShortArcReturnNull
public import SmallParameterStandardMap.Rigidity.R10.Step1b2a_ClosingOp

@[expose] public section

/-!
# Track 5 (`R09`, Stage 1d): Boundary Graphs `φ, ψ` for Short Unstable/Stable Arcs (`R09`/`R24`)

Builds on `Step1c_ShortArcReturnNull`:
- **`exists_shortArc_boundary_graphs` (`R09` L129 & `R24` L83)**: at any point `z ∈ P.piece`
  and any unit frame `(E₀, Y₀)` spanning the unstable and stable lines at `z` (i.e. collinear
  with `unstableVelOf` and `normY`), there exist `r_g > 0` and `(1/8)`-Lipschitz boundary graph
  functions `φ, ψ : ℝ → ℝ` (`φ 0 = 0`, `ψ 0 = 0`) parametrizing the short unstable arc as
  `z_l + u • E₀ + φ u • Y₀` and the short stable arc as `z_l + ψ s • E₀ + s • Y₀` inside
  `[-returnSubRadius P, returnSubRadius P]`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10

private lemma exists_fixedPoint_1d {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ}
    (hmaps : ∀ x : ℝ, |x| ≤ δ → |f x| ≤ δ)
    (hlip : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ → |f x - f y| ≤ (1 / 4 : ℝ) * |x - y|) :
    ∃ x : ℝ, |x| ≤ δ ∧ f x = x := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (f p.1, 0)
  have hF_maps : ∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → |(F p).1| ≤ δ ∧ |(F p).2| ≤ δ :=
    fun p hp1 _ => ⟨hmaps p.1 hp1, by simp [F, hδ.le]⟩
  have hF_lip : ∀ p q : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → |q.1| ≤ δ → |q.2| ≤ δ →
      max |(F p).1 - (F q).1| |(F p).2 - (F q).2| ≤ (1 / 4 : ℝ) * max |p.1 - q.1| |p.2 - q.2| := by
    intro p q hp1 _ hq1 _
    simp only [F, sub_self, abs_zero]
    rw [max_eq_left (abs_nonneg _)]
    exact (hlip p.1 q.1 hp1 hq1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  obtain ⟨p, hp1, _, hp_fix⟩ := exists_fixedPoint_box hδ hF_maps hF_lip
  exact ⟨p.1, hp1, congrArg Prod.fst hp_fix⟩

/-- **Uniform Boundary Graphs (`R09` L129 & `R24` L83)**:
Given `P : RefinedPieceData A d` and positive lower bounds `α_lo > 0` and `C_f ≥ 1`, there exists
a UNIFORM radius `r_g > 0` (independent of `z`) such that at EVERY `z ∈ P.piece` with
`α_lo ≤ norm2 (unstableVelOf A d P.m' z)` and `α_lo ≤ norm2 (normY (decodeIdx P.m) A d z)` and
every unit frame `(E₀, Y₀)` spanning the unstable and stable lines at `z` with `C_f⁻¹ ≤ |det2 E₀ Y₀|`,
there exist `(1/8)`-Lipschitz functions `φ, ψ : ℝ → ℝ` (`φ 0 = 0`, `ψ 0 = 0`) such that for every
`|u| ≤ r_g` and `|s| ≤ r_g`, `z_l + u • E₀ + φ u • Y₀` lies on the short unstable arc
`borelProjUnstable A d P.m' z t` (`|t| ≤ returnSubRadius P`), and `z_l + ψ s • E₀ + s • Y₀`
lies on the short stable arc `borelProjGamma A d P.m z τ` (`|τ| ≤ returnSubRadius P`). -/
theorem exists_shortArc_boundary_graphs {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    (P : RefinedPieceData A d) {α_lo C_f : ℝ} (hα_lo : 0 < α_lo) (hCf : 1 ≤ C_f) :
    ∃ r_g : ℝ, 0 < r_g ∧
      ∀ {z : Fin d.period × RadianTorus}, z ∈ P.piece →
        α_lo ≤ norm2 (unstableVelOf A d P.m' z) →
        α_lo ≤ norm2 (normY (decodeIdx P.m) A d z) →
        ∀ {E₀ Y₀ : ℝ × ℝ}, norm2 E₀ = 1 → norm2 Y₀ = 1 → C_f⁻¹ ≤ |det2 E₀ Y₀| →
          det2 (unstableVelOf A d P.m' z) E₀ = 0 →
          det2 (normY (decodeIdx P.m) A d z) Y₀ = 0 →
          ∃ φ ψ : ℝ → ℝ,
            φ 0 = 0 ∧ ψ 0 = 0 ∧
            (∀ u₁ u₂ : ℝ, |u₁| ≤ r_g → |u₂| ≤ r_g → |φ u₁ - φ u₂| ≤ (1 / 8 : ℝ) * |u₁ - u₂|) ∧
            (∀ s₁ s₂ : ℝ, |s₁| ≤ r_g → |s₂| ≤ r_g → |ψ s₁ - ψ s₂| ≤ (1 / 8 : ℝ) * |s₁ - s₂|) ∧
            (∀ u : ℝ, |u| ≤ r_g → ∃ t ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
              borelProjUnstable A d P.m' z t = torusCanonLift z.2 + u • E₀ + φ u • Y₀) ∧
            (∀ s : ℝ, |s| ≤ r_g → ∃ τ ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
              borelProjGamma A d P.m z τ = torusCanonLift z.2 + ψ s • E₀ + s • Y₀) := by
  classical
  -- Obtain the `C¹` quadratic bounds on `P.m` and `P.m'` (independent of `z`)
  obtain ⟨δ_s, _, K_s, hδs_pos, _, _, hKs_nn, _, _, _, _, hSc1⟩ :=
    exists_projPiece_shortArc_c1 hA d P.m
  obtain ⟨δ_u, _, K_u, hδu_pos, _, _, hKu_nn, _, _, _, _, hUc1⟩ :=
    exists_projPiece_shortArc_c1 hA d P.m'
  have hCf_pos : 0 < C_f := lt_of_lt_of_le zero_lt_one hCf
  set δ_g : ℝ := min (min (returnSubRadius P) (min δ_s δ_u))
    (α_lo / (32 * C_f * (K_s + K_u + 1)))
  have hδg_pos : 0 < δ_g :=
    lt_min (lt_min (returnSubRadius_pos P) (lt_min hδs_pos hδu_pos)) (by positivity)
  have hδg_ret : δ_g ≤ returnSubRadius P := (min_le_left _ _).trans (min_le_left _ _)
  have hδg_s : δ_g ≤ δ_s := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδg_u : δ_g ≤ δ_u := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set r_g : ℝ := (α_lo / 2) * δ_g
  have hrg_pos : 0 < r_g := by positivity
  refine ⟨r_g, hrg_pos, ?_⟩
  intro z hz hvu_lo hvs_lo E₀ Y₀ hE₀ hY₀ hdet_lo hE_col hY_col
  have hdet_pos : 0 < |det2 E₀ Y₀| := lt_of_lt_of_le (inv_pos.mpr hCf_pos) hdet_lo
  have hdet : det2 E₀ Y₀ ≠ 0 := abs_pos.mp hdet_pos
  set v_s := normY (decodeIdx P.m) A d z
  set v_u := unstableVelOf A d P.m' z
  have hvs_ne : v_s ≠ 0 := fun h0 => by
    have := det2_stable_unstable_ne_zero (P.hsub hz); dsimp only [v_s] at h0; rw [h0] at this; simp [det2] at this
  have hvu_ne : v_u ≠ 0 := fun h0 => by
    have := det2_stable_unstable_ne_zero (P.hsub hz); dsimp only [v_u] at h0; rw [h0] at this; simp [det2] at this
  -- Express `v_u = α_u • E₀` and `v_s = α_s • Y₀` with `|α_u| = norm2 v_u ≥ α_lo`, `|α_s| = norm2 v_s ≥ α_lo`
  have hvu_eq : v_u = uCoord E₀ Y₀ v_u • E₀ := by
    have hs0 : sCoord E₀ Y₀ v_u = 0 := by
      unfold sCoord; rw [show det2 E₀ v_u = -det2 v_u E₀ by unfold det2; ring, hE_col, neg_zero, zero_div]
    conv_lhs => rw [frame_decomp hdet v_u]
    rw [hs0, zero_smul, add_zero]
  have hvs_eq : v_s = sCoord E₀ Y₀ v_s • Y₀ := by
    have hu0 : uCoord E₀ Y₀ v_s = 0 := by unfold uCoord; rw [hY_col, zero_div]
    conv_lhs => rw [frame_decomp hdet v_s]
    rw [hu0, zero_smul, zero_add]
  set α_u := uCoord E₀ Y₀ v_u
  set α_s := sCoord E₀ Y₀ v_s
  have hαu_abs : |α_u| = norm2 v_u := by
    have h1 := congrArg norm2 hvu_eq; rw [norm2_smul', hE₀, mul_one] at h1; exact h1.symm
  have hαs_abs : |α_s| = norm2 v_s := by
    have h1 := congrArg norm2 hvs_eq; rw [norm2_smul', hY₀, mul_one] at h1; exact h1.symm
  have hαu_ge : α_lo ≤ |α_u| := hαu_abs ▸ hvu_lo
  have hαs_ge : α_lo ≤ |α_s| := hαs_abs ▸ hvs_lo
  have hαu_ne : α_u ≠ 0 := abs_pos.mp (lt_of_lt_of_le hα_lo hαu_ge)
  have hαs_ne : α_s ≠ 0 := abs_pos.mp (lt_of_lt_of_le hα_lo hαs_ge)
  -- Coordinate norm bound: `|uCoord E₀ Y₀ w|, |sCoord E₀ Y₀ w| ≤ C_f * norm2 w`
  set M_f : ℝ := |det2 E₀ Y₀|⁻¹
  have hMf_pos : 0 < M_f := inv_pos.mpr hdet_pos
  have hMf_le : M_f ≤ C_f := (inv_le_comm₀ hdet_pos hCf_pos).mpr hdet_lo
  have hcoord_bd : ∀ w : ℝ × ℝ, |uCoord E₀ Y₀ w| ≤ M_f * norm2 w ∧ |sCoord E₀ Y₀ w| ≤ M_f * norm2 w := by
    intro w
    have hcs : ∀ a b : ℝ × ℝ, |det2 a b| ≤ norm2 a * norm2 b := fun a b => by
      have hsq : (det2 a b) ^ 2 ≤ normSq2 a * normSq2 b := by
        unfold det2 normSq2; nlinarith [sq_nonneg (a.1 * b.1 + a.2 * b.2)]
      rw [← Real.sqrt_sq_eq_abs, norm2, norm2, ← Real.sqrt_mul (by unfold normSq2; positivity)]
      exact Real.sqrt_le_sqrt hsq
    constructor
    · unfold uCoord; rw [abs_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((hcs w Y₀).trans (by rw [hY₀, mul_one])) hMf_pos.le
    · unfold sCoord; rw [abs_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((hcs E₀ w).trans (by rw [hE₀, one_mul])) hMf_pos.le
  set α_min : ℝ := min |α_u| |α_s|
  have hαmin_ge : α_lo ≤ α_min := le_min hαu_ge hαs_ge
  have hK_small : M_f * (K_s + K_u) * δ_g ≤ α_min / 32 := by
    have hle1 : δ_g ≤ α_lo / (32 * C_f * (K_s + K_u + 1)) := min_le_right _ _
    have hden : 0 < K_s + K_u + 1 := by linarith [hKs_nn, hKu_nn]
    calc M_f * (K_s + K_u) * δ_g
        ≤ C_f * (K_s + K_u + 1) * (α_lo / (32 * C_f * (K_s + K_u + 1))) :=
          mul_le_mul (mul_le_mul hMf_le (by linarith only []) (by linarith [hKs_nn, hKu_nn]) hCf_pos.le)
            hle1 hδg_pos.le (by positivity)
      _ = α_lo / 32 := by field_simp [hCf_pos.ne', hden.ne']
      _ ≤ α_min / 32 := div_le_div_of_nonneg_right hαmin_ge (by norm_num)
  -- Invert `t ↦ uCoord E₀ Y₀ (U_z t - z_l)` on `[-δ_g, δ_g]` for `|u| ≤ r_g`
  let U_disp : ℝ → ℝ × ℝ := fun t => borelProjUnstable A d P.m' z t - torusCanonLift z.2
  let S_disp : ℝ → ℝ × ℝ := fun τ => borelProjGamma A d P.m z τ - torusCanonLift z.2
  have hU_disp_c1 : ∀ t₁ t₂ : ℝ, |t₁| ≤ δ_g → |t₂| ≤ δ_g →
      norm2 ((U_disp t₂ - U_disp t₁) - (t₂ - t₁) • v_u) ≤ K_u * δ_g * |t₂ - t₁| := fun t₁ t₂ ht₁ ht₂ => by
    have hrev_eq : (U_disp t₂ - U_disp t₁) - (t₂ - t₁) • v_u =
        revLift ((borelProjGamma A d P.m' (scheduleRev d z) t₂ - borelProjGamma A d P.m' (scheduleRev d z) t₁) -
          (t₂ - t₁) • normY (decodeIdx P.m') A d (scheduleRev d z)) := by
      ext <;> simp [U_disp, borelProjUnstable, v_u, unstableVelOf, revLift]
    rw [hrev_eq, norm2_revLift]
    exact hUc1 (scheduleRev d z) (P.hsub hz).2 δ_g hδg_pos hδg_u t₁ (abs_le.mp ht₁) t₂ (abs_le.mp ht₂)
  have hS_disp_c1 : ∀ τ₁ τ₂ : ℝ, |τ₁| ≤ δ_g → |τ₂| ≤ δ_g →
      norm2 ((S_disp τ₂ - S_disp τ₁) - (τ₂ - τ₁) • v_s) ≤ K_s * δ_g * |τ₂ - τ₁| := fun τ₁ τ₂ hτ₁ hτ₂ => by
    have hrew : S_disp τ₂ - S_disp τ₁ = borelProjGamma A d P.m z τ₂ - borelProjGamma A d P.m z τ₁ := by
      dsimp only [S_disp]; abel
    rw [hrew]
    exact hSc1 z (P.hsub hz).1 δ_g hδg_pos hδg_s τ₁ (abs_le.mp hτ₁) τ₂ (abs_le.mp hτ₂)
  -- For `|u| ≤ r_g`, solve `uCoord E₀ Y₀ (U_disp t) = u` via 1D contraction `t ↦ t + α_u⁻¹ * (u - uCoord (U_disp t))`
  have hex_u : ∀ u : ℝ, |u| ≤ r_g → ∃ t : ℝ, |t| ≤ δ_g ∧ uCoord E₀ Y₀ (U_disp t) = u := by
    intro u hu
    let f : ℝ → ℝ := fun t => t + α_u⁻¹ * (u - uCoord E₀ Y₀ (U_disp t))
    have hflip : ∀ t₁ t₂ : ℝ, |t₁| ≤ δ_g → |t₂| ≤ δ_g → |f t₁ - f t₂| ≤ (1 / 4 : ℝ) * |t₁ - t₂| := by
      intro t₁ t₂ ht₁ ht₂
      have heq : f t₁ - f t₂ = -α_u⁻¹ * uCoord E₀ Y₀ ((U_disp t₁ - U_disp t₂) - (t₁ - t₂) • v_u) := by
        rw [uCoord_sub, uCoord_sub, uCoord_smul]
        change (t₁ + α_u⁻¹ * (u - uCoord E₀ Y₀ (U_disp t₁))) - (t₂ + α_u⁻¹ * (u - uCoord E₀ Y₀ (U_disp t₂))) =
          -α_u⁻¹ * (uCoord E₀ Y₀ (U_disp t₁) - uCoord E₀ Y₀ (U_disp t₂) - (t₁ - t₂) * α_u)
        field_simp [hαu_ne]; ring
      rw [heq, abs_mul, abs_neg, abs_inv]
      have h1 := (hcoord_bd _).1.trans (mul_le_mul_of_nonneg_left (hU_disp_c1 t₂ t₁ ht₂ ht₁) hMf_pos.le)
      have hKu_le : M_f * (K_u * δ_g) ≤ |α_u| / 32 := by
        have h1' : M_f * (K_u * δ_g) ≤ M_f * (K_s + K_u) * δ_g := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hKs_nn]) hMf_pos.le) hδg_pos.le
        exact h1'.trans (hK_small.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
      calc |α_u|⁻¹ * |uCoord E₀ Y₀ ((U_disp t₁ - U_disp t₂) - (t₁ - t₂) • v_u)|
          ≤ |α_u|⁻¹ * (M_f * (K_u * δ_g * |t₁ - t₂|)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg _))
        _ = (|α_u|⁻¹ * (M_f * (K_u * δ_g))) * |t₁ - t₂| := by ring
        _ ≤ (|α_u|⁻¹ * (|α_u| / 32)) * |t₁ - t₂| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKu_le (inv_nonneg.mpr (abs_nonneg _))) (abs_nonneg _)
        _ = (1 / 32 : ℝ) * |t₁ - t₂| := by field_simp [abs_ne_zero.mpr hαu_ne]
        _ ≤ (1 / 4 : ℝ) * |t₁ - t₂| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have hf0 : |f 0| ≤ δ_g / 2 := by
      have hU0_eq : U_disp 0 = 0 := by simp [U_disp, P.hU0 z hz]
      have hf0_eq : f 0 = α_u⁻¹ * u := by
        dsimp only [f]; rw [hU0_eq]; unfold uCoord det2; simp
      rw [hf0_eq, abs_mul, abs_inv]
      have hα_le : α_lo ≤ |α_u| := hαu_ge
      calc |α_u|⁻¹ * |u| ≤ |α_u|⁻¹ * ((α_lo / 2) * δ_g) :=
            mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr (abs_nonneg _))
        _ ≤ |α_u|⁻¹ * ((|α_u| / 2) * δ_g) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hα_le (by norm_num)) hδg_pos.le) (inv_nonneg.mpr (abs_nonneg _))
        _ = δ_g / 2 := by field_simp [abs_ne_zero.mpr hαu_ne]
    have hmaps : ∀ t : ℝ, |t| ≤ δ_g → |f t| ≤ δ_g := fun t ht => by
      have hL := hflip t 0 ht (by simp [hδg_pos.le])
      rw [sub_zero] at hL
      have htri : |f t| ≤ |f t - f 0| + |f 0| := by simpa [sub_add_cancel] using abs_add_le (f t - f 0) (f 0)
      linarith only [htri, hL, ht, hf0, hδg_pos]
    obtain ⟨t, ht, hfix⟩ := exists_fixedPoint_1d hδg_pos hmaps hflip
    refine ⟨t, ht, ?_⟩
    have h0 : α_u⁻¹ * (u - uCoord E₀ Y₀ (U_disp t)) = 0 := by
      have : t + α_u⁻¹ * (u - uCoord E₀ Y₀ (U_disp t)) = t := hfix
      linarith only [this]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (inv_ne_zero hαu_ne))).symm
  -- Symmetrically, for `|s| ≤ r_g`, solve `sCoord E₀ Y₀ (S_disp τ) = s` via 1D contraction
  have hex_s : ∀ s : ℝ, |s| ≤ r_g → ∃ τ : ℝ, |τ| ≤ δ_g ∧ sCoord E₀ Y₀ (S_disp τ) = s := by
    intro s hs
    let f : ℝ → ℝ := fun τ => τ + α_s⁻¹ * (s - sCoord E₀ Y₀ (S_disp τ))
    have hflip : ∀ τ₁ τ₂ : ℝ, |τ₁| ≤ δ_g → |τ₂| ≤ δ_g → |f τ₁ - f τ₂| ≤ (1 / 4 : ℝ) * |τ₁ - τ₂| := by
      intro τ₁ τ₂ hτ₁ hτ₂
      have heq : f τ₁ - f τ₂ = -α_s⁻¹ * sCoord E₀ Y₀ ((S_disp τ₁ - S_disp τ₂) - (τ₁ - τ₂) • v_s) := by
        rw [sCoord_sub, sCoord_sub, sCoord_smul]
        change (τ₁ + α_s⁻¹ * (s - sCoord E₀ Y₀ (S_disp τ₁))) - (τ₂ + α_s⁻¹ * (s - sCoord E₀ Y₀ (S_disp τ₂))) =
          -α_s⁻¹ * (sCoord E₀ Y₀ (S_disp τ₁) - sCoord E₀ Y₀ (S_disp τ₂) - (τ₁ - τ₂) * α_s)
        field_simp [hαs_ne]; ring
      rw [heq, abs_mul, abs_neg, abs_inv]
      have h1 := (hcoord_bd _).2.trans (mul_le_mul_of_nonneg_left (hS_disp_c1 τ₂ τ₁ hτ₂ hτ₁) hMf_pos.le)
      have hKs_le : M_f * (K_s * δ_g) ≤ |α_s| / 32 := by
        have h1' : M_f * (K_s * δ_g) ≤ M_f * (K_s + K_u) * δ_g := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hKu_nn]) hMf_pos.le) hδg_pos.le
        exact h1'.trans (hK_small.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
      calc |α_s|⁻¹ * |sCoord E₀ Y₀ ((S_disp τ₁ - S_disp τ₂) - (τ₁ - τ₂) • v_s)|
          ≤ |α_s|⁻¹ * (M_f * (K_s * δ_g * |τ₁ - τ₂|)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg _))
        _ = (|α_s|⁻¹ * (M_f * (K_s * δ_g))) * |τ₁ - τ₂| := by ring
        _ ≤ (|α_s|⁻¹ * (|α_s| / 32)) * |τ₁ - τ₂| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKs_le (inv_nonneg.mpr (abs_nonneg _))) (abs_nonneg _)
        _ = (1 / 32 : ℝ) * |τ₁ - τ₂| := by field_simp [abs_ne_zero.mpr hαs_ne]
        _ ≤ (1 / 4 : ℝ) * |τ₁ - τ₂| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have hf0 : |f 0| ≤ δ_g / 2 := by
      have hS0_eq : S_disp 0 = 0 := by simp [S_disp, P.hS0 z hz]
      have hf0_eq : f 0 = α_s⁻¹ * s := by
        dsimp only [f]; rw [hS0_eq]; unfold sCoord det2; simp
      rw [hf0_eq, abs_mul, abs_inv]
      have hα_le : α_lo ≤ |α_s| := hαs_ge
      calc |α_s|⁻¹ * |s| ≤ |α_s|⁻¹ * ((α_lo / 2) * δ_g) :=
            mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (abs_nonneg _))
        _ ≤ |α_s|⁻¹ * ((|α_s| / 2) * δ_g) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hα_le (by norm_num)) hδg_pos.le) (inv_nonneg.mpr (abs_nonneg _))
        _ = δ_g / 2 := by field_simp [abs_ne_zero.mpr hαs_ne]
    have hmaps : ∀ τ : ℝ, |τ| ≤ δ_g → |f τ| ≤ δ_g := fun τ hτ => by
      have hL := hflip τ 0 hτ (by simp [hδg_pos.le])
      rw [sub_zero] at hL
      have htri : |f τ| ≤ |f τ - f 0| + |f 0| := by simpa [sub_add_cancel] using abs_add_le (f τ - f 0) (f 0)
      linarith only [htri, hL, hτ, hf0, hδg_pos]
    obtain ⟨τ, hτ, hfix⟩ := exists_fixedPoint_1d hδg_pos hmaps hflip
    refine ⟨τ, hτ, ?_⟩
    have h0 : α_s⁻¹ * (s - sCoord E₀ Y₀ (S_disp τ)) = 0 := by
      have : τ + α_s⁻¹ * (s - sCoord E₀ Y₀ (S_disp τ)) = τ := hfix
      linarith only [this]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (inv_ne_zero hαs_ne))).symm
  -- Define `t_of u`, `τ_of s`, `φ u := sCoord (U_disp (t_of u))`, `ψ s := uCoord (S_disp (τ_of s))`
  let t_of : ℝ → ℝ := fun u => if u = 0 then 0 else if h : |u| ≤ r_g then Classical.choose (hex_u u h) else 0
  let τ_of : ℝ → ℝ := fun s => if s = 0 then 0 else if h : |s| ≤ r_g then Classical.choose (hex_s s h) else 0
  have ht_spec : ∀ u : ℝ, |u| ≤ r_g → |t_of u| ≤ δ_g ∧ uCoord E₀ Y₀ (U_disp (t_of u)) = u := fun u hu => by
    dsimp only [t_of]
    split_ifs with h0
    · subst h0; exact ⟨by simp [hδg_pos.le], by simp [U_disp, P.hU0 z hz, uCoord, det2]⟩
    · exact Classical.choose_spec (hex_u u hu)
  have hτ_spec : ∀ s : ℝ, |s| ≤ r_g → |τ_of s| ≤ δ_g ∧ sCoord E₀ Y₀ (S_disp (τ_of s)) = s := fun s hs => by
    dsimp only [τ_of]
    split_ifs with h0
    · subst h0; exact ⟨by simp [hδg_pos.le], by simp [S_disp, P.hS0 z hz, sCoord, det2]⟩
    · exact Classical.choose_spec (hex_s s hs)
  let φ : ℝ → ℝ := fun u => sCoord E₀ Y₀ (U_disp (t_of u))
  let ψ : ℝ → ℝ := fun s => uCoord E₀ Y₀ (S_disp (τ_of s))
  refine ⟨φ, ψ,
    by simp [φ, t_of, U_disp, P.hU0 z hz, sCoord, det2],
    by simp [ψ, τ_of, S_disp, P.hS0 z hz, uCoord, det2], ?_, ?_, ?_, ?_⟩
  · -- `Lip φ ≤ 1/8`
    intro u₁ u₂ hu₁ hu₂
    obtain ⟨ht₁, hcu₁⟩ := ht_spec u₁ hu₁
    obtain ⟨ht₂, hcu₂⟩ := ht_spec u₂ hu₂
    set t₁ := t_of u₁; set t₂ := t_of u₂
    have hKu_le : M_f * (K_u * δ_g) ≤ |α_u| / 32 := by
      have h1' : M_f * (K_u * δ_g) ≤ M_f * (K_s + K_u) * δ_g := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hKs_nn]) hMf_pos.le) hδg_pos.le
      exact h1'.trans (hK_small.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
    have hrem_u : |(u₁ - u₂) - (t₁ - t₂) * α_u| ≤ (|α_u| / 32) * |t₁ - t₂| := by
      have heq : (u₁ - u₂) - (t₁ - t₂) * α_u = uCoord E₀ Y₀ ((U_disp t₁ - U_disp t₂) - (t₁ - t₂) • v_u) := by
        rw [uCoord_sub, uCoord_sub, uCoord_smul, hcu₁, hcu₂]
      rw [heq]
      have h1 := (hcoord_bd _).1.trans (mul_le_mul_of_nonneg_left (hU_disp_c1 t₂ t₁ ht₂ ht₁) hMf_pos.le)
      exact h1.trans ((by ring : M_f * (K_u * δ_g * |t₁ - t₂|) = (M_f * (K_u * δ_g)) * |t₁ - t₂|) ▸
        mul_le_mul_of_nonneg_right hKu_le (abs_nonneg _))
    have ht_diff : |t₁ - t₂| * |α_u| ≤ (32 / 31 : ℝ) * |u₁ - u₂| := by
      have htri : |(t₁ - t₂) * α_u| ≤ |u₁ - u₂| + |(u₁ - u₂) - (t₁ - t₂) * α_u| := by
        simpa [sub_sub_cancel] using abs_sub (u₁ - u₂) ((u₁ - u₂) - (t₁ - t₂) * α_u)
      rw [abs_mul] at htri; linarith only [htri, hrem_u]
    have hrem_s : |φ u₁ - φ u₂| ≤ (|α_u| / 32) * |t₁ - t₂| := by
      have hs_vu : sCoord E₀ Y₀ v_u = 0 := by
        unfold sCoord; rw [show det2 E₀ v_u = -det2 v_u E₀ by unfold det2; ring, hE_col, neg_zero, zero_div]
      have heq : φ u₁ - φ u₂ = sCoord E₀ Y₀ ((U_disp t₁ - U_disp t₂) - (t₁ - t₂) • v_u) := by
        rw [sCoord_sub, sCoord_sub, sCoord_smul, hs_vu, mul_zero, sub_zero]
      rw [heq]
      have h1 := (hcoord_bd _).2.trans (mul_le_mul_of_nonneg_left (hU_disp_c1 t₂ t₁ ht₂ ht₁) hMf_pos.le)
      exact h1.trans ((by ring : M_f * (K_u * δ_g * |t₁ - t₂|) = (M_f * (K_u * δ_g)) * |t₁ - t₂|) ▸
        mul_le_mul_of_nonneg_right hKu_le (abs_nonneg _))
    linarith only [hrem_s, ht_diff, abs_nonneg (u₁ - u₂)]
  · -- `Lip ψ ≤ 1/8`
    intro s₁ s₂ hs₁ hs₂
    obtain ⟨hτ₁, hcs₁⟩ := hτ_spec s₁ hs₁
    obtain ⟨hτ₂, hcs₂⟩ := hτ_spec s₂ hs₂
    set τ₁ := τ_of s₁; set τ₂ := τ_of s₂
    have hKs_le : M_f * (K_s * δ_g) ≤ |α_s| / 32 := by
      have h1' : M_f * (K_s * δ_g) ≤ M_f * (K_s + K_u) * δ_g := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hKu_nn]) hMf_pos.le) hδg_pos.le
      exact h1'.trans (hK_small.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
    have hrem_s : |(s₁ - s₂) - (τ₁ - τ₂) * α_s| ≤ (|α_s| / 32) * |τ₁ - τ₂| := by
      have heq : (s₁ - s₂) - (τ₁ - τ₂) * α_s = sCoord E₀ Y₀ ((S_disp τ₁ - S_disp τ₂) - (τ₁ - τ₂) • v_s) := by
        rw [sCoord_sub, sCoord_sub, sCoord_smul, hcs₁, hcs₂]
      rw [heq]
      have h1 := (hcoord_bd _).2.trans (mul_le_mul_of_nonneg_left (hS_disp_c1 τ₂ τ₁ hτ₂ hτ₁) hMf_pos.le)
      exact h1.trans ((by ring : M_f * (K_s * δ_g * |τ₁ - τ₂|) = (M_f * (K_s * δ_g)) * |τ₁ - τ₂|) ▸
        mul_le_mul_of_nonneg_right hKs_le (abs_nonneg _))
    have hτ_diff : |τ₁ - τ₂| * |α_s| ≤ (32 / 31 : ℝ) * |s₁ - s₂| := by
      have htri : |(τ₁ - τ₂) * α_s| ≤ |s₁ - s₂| + |(s₁ - s₂) - (τ₁ - τ₂) * α_s| := by
        simpa [sub_sub_cancel] using abs_sub (s₁ - s₂) ((s₁ - s₂) - (τ₁ - τ₂) * α_s)
      rw [abs_mul] at htri; linarith only [htri, hrem_s]
    have hrem_u : |ψ s₁ - ψ s₂| ≤ (|α_s| / 32) * |τ₁ - τ₂| := by
      have hu_vs : uCoord E₀ Y₀ v_s = 0 := by unfold uCoord; rw [hY_col, zero_div]
      have heq : ψ s₁ - ψ s₂ = uCoord E₀ Y₀ ((S_disp τ₁ - S_disp τ₂) - (τ₁ - τ₂) • v_s) := by
        rw [uCoord_sub, uCoord_sub, uCoord_smul, hu_vs, mul_zero, sub_zero]
      rw [heq]
      have h1 := (hcoord_bd _).1.trans (mul_le_mul_of_nonneg_left (hS_disp_c1 τ₂ τ₁ hτ₂ hτ₁) hMf_pos.le)
      exact h1.trans ((by ring : M_f * (K_s * δ_g * |τ₁ - τ₂|) = (M_f * (K_s * δ_g)) * |τ₁ - τ₂|) ▸
        mul_le_mul_of_nonneg_right hKs_le (abs_nonneg _))
    linarith only [hrem_u, hτ_diff, abs_nonneg (s₁ - s₂)]
  · intro u hu
    obtain ⟨ht, hcu⟩ := ht_spec u hu
    refine ⟨t_of u, abs_le.mp (ht.trans hδg_ret), ?_⟩
    have hdec := frame_decomp hdet (U_disp (t_of u))
    rw [hcu] at hdec
    dsimp only [U_disp, φ] at hdec ⊢
    calc borelProjUnstable A d P.m' z (t_of u)
        = torusCanonLift z.2 + (borelProjUnstable A d P.m' z (t_of u) - torusCanonLift z.2) := by abel
      _ = torusCanonLift z.2 + (u • E₀ + sCoord E₀ Y₀ (borelProjUnstable A d P.m' z (t_of u) - torusCanonLift z.2) • Y₀) := by rw [← hdec]
      _ = torusCanonLift z.2 + u • E₀ + sCoord E₀ Y₀ (borelProjUnstable A d P.m' z (t_of u) - torusCanonLift z.2) • Y₀ := by abel
  · intro s hs
    obtain ⟨hτ, hcs⟩ := hτ_spec s hs
    refine ⟨τ_of s, abs_le.mp (hτ.trans hδg_ret), ?_⟩
    have hdec := frame_decomp hdet (S_disp (τ_of s))
    rw [hcs] at hdec
    dsimp only [S_disp, ψ] at hdec ⊢
    calc borelProjGamma A d P.m z (τ_of s)
        = torusCanonLift z.2 + (borelProjGamma A d P.m z (τ_of s) - torusCanonLift z.2) := by abel
      _ = torusCanonLift z.2 + (uCoord E₀ Y₀ (borelProjGamma A d P.m z (τ_of s) - torusCanonLift z.2) • E₀ + s • Y₀) := by rw [← hdec]
      _ = torusCanonLift z.2 + uCoord E₀ Y₀ (borelProjGamma A d P.m z (τ_of s) - torusCanonLift z.2) • E₀ + s • Y₀ := by abel

end SmallParameterStandardMap.Rigidity.R09
