module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4b2a_GermHelpers

@[expose] public section

/-!
# `R02` Stage 4b2b: Analytic Forward/Inverse Return Germs, Unit Determinant, and Log Derivative Bound

Builds on `Step4b2a_GermHelpers` to prove `sectionLiftStep_germs_and_log_norm` (`Defs.lean`
L512–533, L540, L657–672).
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- Real derivative matrix, unit determinant, inverse derivative, and log operator norm bound
extracted from holomorphic forward/inverse germs at `(0, 0)`. -/
private lemma germ_real_deriv_and_log_norm {germFwd germInv F : ℂ × ℂ → ℂ × ℂ} {p₀ : ℂ × ℂ}
    {r r2 M_W M_log s₀' : ℝ}
    (hr_pos : 0 < r) (hr2_pos : 0 < r2) (hMW_pos : 0 < M_W)
    (hMlog_eq : M_log = 2 + |Real.log (12 * M_W)|)
    (hinv0 : germInv (0, 0) = (0, 0))
    (hfwd_diff0 : DifferentiableAt ℂ germFwd (0, 0))
    (hfwd_det0 : (jacMat germFwd (0, 0)).det = 1)
    (hinv_diff0 : DifferentiableAt ℂ germInv (0, 0))
    (hJ_fwd0 : jacMat germFwd (0, 0) = jacMat F p₀)
    (hreal_germs : ∀ u v : ℝ, ‖(u : ℂ)‖ ^ 2 + ‖(v : ℂ)‖ ^ 2 < r ^ 2 →
      (germFwd (u, v)).1.im = 0 ∧ (germFwd (u, v)).2.im = 0 ∧
      (germInv (u, v)).1.im = 0 ∧ (germInv (u, v)).2.im = 0)
    (hright_r2 : ∀ z : ℂ × ℂ, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r2 ^ 2 → germFwd (germInv z) = z)
    (hfd0 : ‖fderiv ℂ germFwd (0, 0)‖ ≤ M_W * (1 + 2 / |s₀'|)) :
    let D_step : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun row col => (jacMat F p₀ row col).re
    D_step.det = 1 ∧
    1 + Real.log (eucOpNorm D_step) ≤ M_log * (1 + max 0 (Real.log |s₀'|⁻¹)) ∧
    (∀ u v : ℝ,
      let w := matApp D_step (u, v)
      fderiv ℂ germFwd (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) ∧
    (∀ u v : ℝ,
      let w := matApp D_step⁻¹ (u, v)
      fderiv ℂ germInv (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) := by
  have hJ_fwd_real : ∀ row col : Fin 2, (jacMat germFwd (0, 0) row col).im = 0 := by
    refine jacMat_real_of_preserves_real (r := r / 2) (by positivity) hfwd_diff0 ?_
    intro u v hu hv
    have huv : ‖(u : ℂ)‖ ^ 2 + ‖(v : ℂ)‖ ^ 2 < r ^ 2 := by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith only [abs_nonneg u, abs_nonneg v, hu, hv, hr_pos]
    simpa using ⟨(hreal_germs u v huv).1, (hreal_germs u v huv).2.1⟩
  have hJ_inv_real : ∀ row col : Fin 2, (jacMat germInv (0, 0) row col).im = 0 := by
    refine jacMat_real_of_preserves_real (r := r / 2) (by positivity) hinv_diff0 ?_
    intro u v hu hv
    have huv : ‖(u : ℂ)‖ ^ 2 + ‖(v : ℂ)‖ ^ 2 < r ^ 2 := by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith only [abs_nonneg u, abs_nonneg v, hu, hv, hr_pos]
    simpa using ⟨(hreal_germs u v huv).2.2.1, (hreal_germs u v huv).2.2.2⟩
  set D_step : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun row col => (jacMat F p₀ row col).re
  set D_inv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun row col => (jacMat germInv (0, 0) row col).re
  have hreF : ∀ a b : Fin 2, jacMat germFwd (0, 0) a b = ((D_step a b : ℝ) : ℂ) := fun a b => by
    have h1 := hJ_fwd_real a b
    have h2 : (jacMat germFwd (0, 0) a b).re = D_step a b := by rw [hJ_fwd0]; rfl
    exact Complex.ext (by simp [h2]) (by simpa using h1)
  have hD_det : D_step.det = 1 := by
    have h1 := hfwd_det0
    rw [Matrix.det_fin_two, hreF 0 0, hreF 1 1, hreF 0 1, hreF 1 0, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_one] at h1
    have h2 := Complex.ofReal_injective h1
    rwa [Matrix.det_fin_two]
  have hD_mul_inv : D_step * D_inv = 1 := by
    have hev : (germFwd ∘ germInv) =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] id := by
      filter_upwards [Metric.ball_mem_nhds ((0 : ℂ), (0 : ℂ)) (by positivity : (0 : ℝ) < r2 / 2)] with z hz
      rw [show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, mem_ball_zero_iff] at hz
      have hz2 : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r2 ^ 2 := by
        have h1 : ‖z.1‖ < r2 / 2 := (le_max_left _ _).trans_lt hz
        have h2 : ‖z.2‖ < r2 / 2 := (le_max_right _ _).trans_lt hz
        nlinarith only [norm_nonneg z.1, norm_nonneg z.2, h1, h2, hr2_pos]
      exact hright_r2 z hz2
    have hJ_comp : jacMat germFwd (0, 0) * jacMat germInv (0, 0) = 1 := by
      have h1 : jacMat (germFwd ∘ germInv) (0, 0) = jacMat germFwd (germInv (0, 0)) * jacMat germInv (0, 0) :=
        jacMat_comp (by rw [hinv0]; exact hfwd_diff0) hinv_diff0
      rw [hinv0] at h1
      have h2 : fderiv ℂ (germFwd ∘ germInv) (0, 0) = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
        rw [hev.fderiv_eq, fderiv_id]
      rw [← h1]; ext row col; unfold jacMat; rw [h2]; fin_cases row <;> fin_cases col <;> simp
    ext row col
    have h1 := congrFun (congrFun hJ_comp row) col
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
    have hreI : ∀ a b : Fin 2, jacMat germInv (0, 0) a b = ((D_inv a b : ℝ) : ℂ) := fun a b =>
      Complex.ext rfl (by simpa using hJ_inv_real a b)
    rw [hreF, hreF, hreI, hreI, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add] at h1
    have h1_re := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h1_re
    rw [Matrix.mul_apply, Fin.sum_univ_two, h1_re]
    fin_cases row <;> fin_cases col <;> simp
  have hD_inv_eq : D_inv = D_step⁻¹ := by
    have hunit : IsUnit D_step.det := by rw [hD_det]; exact isUnit_one
    calc D_inv = 1 * D_inv := (Matrix.one_mul _).symm
      _ = (D_step⁻¹ * D_step) * D_inv := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = D_step⁻¹ * (D_step * D_inv) := Matrix.mul_assoc _ _ _
      _ = D_step⁻¹ := by rw [hD_mul_inv, Matrix.mul_one]
  have hlog_bd : 1 + Real.log (eucOpNorm D_step) ≤ M_log * (1 + max 0 (Real.log |s₀'|⁻¹)) := by
    have hent : ∀ row col : Fin 2, |D_step row col| ≤ M_W * (1 + 2 / |s₀'|) := fun row col => by
      have h1 : |D_step row col| ≤ ‖jacMat germFwd (0, 0) row col‖ := by
        dsimp [D_step]; rw [hJ_fwd0]; exact Complex.abs_re_le_norm _
      have h2 : ‖jacMat germFwd (0, 0) row col‖ ≤ ‖fderiv ℂ germFwd (0, 0)‖ := by
        fin_cases row <;> fin_cases col <;>
          first
          | exact ((le_max_left _ _).trans ((fderiv ℂ germFwd (0, 0)).le_opNorm (1, 0))).trans (by simp)
          | exact ((le_max_left _ _).trans ((fderiv ℂ germFwd (0, 0)).le_opNorm (0, 1))).trans (by simp)
          | exact ((le_max_right _ _).trans ((fderiv ℂ germFwd (0, 0)).le_opNorm (1, 0))).trans (by simp)
          | exact ((le_max_right _ _).trans ((fderiv ℂ germFwd (0, 0)).le_opNorm (0, 1))).trans (by simp)
      exact h1.trans (h2.trans hfd0)
    have hop_le : eucOpNorm D_step ≤ 12 * M_W * max 1 |s₀'|⁻¹ := by
      have h1 := eucOpNorm_le_two_mul_max D_step (by positivity : 0 ≤ M_W * (1 + 2 / |s₀'|)) hent
      have h2 : 1 + 2 / |s₀'| ≤ 3 * max 1 |s₀'|⁻¹ := by
        rw [div_eq_mul_inv]; linarith only [le_max_left (1 : ℝ) |s₀'|⁻¹, le_max_right (1 : ℝ) |s₀'|⁻¹]
      have h3 : 2 * (M_W * (1 + 2 / |s₀'|)) ≤ 12 * M_W * max 1 |s₀'|⁻¹ := by
        nlinarith only [hMW_pos, le_max_left (1 : ℝ) |s₀'|⁻¹, h2]
      exact h1.trans h3
    by_cases hpos : 0 < eucOpNorm D_step
    · have hm_pos : 0 < max (1 : ℝ) |s₀'|⁻¹ := lt_of_lt_of_le one_pos (le_max_left _ _)
      have h1 := Real.log_le_log hpos hop_le
      rw [Real.log_mul (by positivity) hm_pos.ne'] at h1
      have h2 : Real.log (max 1 |s₀'|⁻¹) = max 0 (Real.log |s₀'|⁻¹) := by
        rcases le_total 1 |s₀'|⁻¹ with hle | hle
        · rw [max_eq_right hle, max_eq_right (Real.log_nonneg hle)]
        · rw [max_eq_left hle, Real.log_one, max_eq_left (Real.log_nonpos (inv_nonneg.mpr (abs_nonneg _)) hle)]
      have hle_abs : Real.log (12 * M_W) ≤ |Real.log (12 * M_W)| := le_abs_self _
      have hmx_nn : 0 ≤ max 0 (Real.log |s₀'|⁻¹) := le_max_left _ _
      rw [hMlog_eq]; nlinarith only [abs_nonneg (Real.log (12 * M_W)), hle_abs, hmx_nn, h1, h2]
    · have h0 : eucOpNorm D_step = 0 := le_antisymm (not_lt.mp hpos) (norm_nonneg _)
      rw [h0, Real.log_zero, add_zero, hMlog_eq]
      have hmx_nn : 0 ≤ max 0 (Real.log |s₀'|⁻¹) := le_max_left _ _
      nlinarith only [abs_nonneg (Real.log (12 * M_W)), hmx_nn]
  exact ⟨hD_det, hlog_bd,
    fun u v => by simpa [D_step, hJ_fwd0] using fderiv_real_eq_matApp hJ_fwd_real u v,
    fun u v => by simpa [← hD_inv_eq, D_inv] using fderiv_real_eq_matApp hJ_inv_real u v⟩

/-- Pointwise analytic germ and log-norm construction for a fixed `(k, i, x₀, w₀)` on the enlarged
real cylinder `|h w₀| < (3/2) C` off zero input and post-kick energy. -/
private lemma sectionLiftStep_germs_pointwise {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s)
    {K b_k C M_W M_del C₁ M_log : ℝ} (i : Bool) (x₀ w₀ : ℝ)
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4) (hb0 : 0 < b_k)
    (hC : 0 < C) (hMW_pos : 0 < M_W) (hC1_4 : 4 ≤ C₁)
    (hC1_MW : 16 * (M_W + 1) ^ 2 ≤ C₁) (hC1_C : 8 / C ≤ C₁)
    (hMlog_eq : M_log = 2 + |Real.log (12 * M_W)|)
    (ht₀_lt : |symCrossingTime pack ρ₂_s loc K (sheetSign i)| < 1 / 4)
    (hexp_c : 4 * M_del * Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle K) ≤ 1 / 2)
    (hhw₀ : |Splitting.R01.hSaddle K * w₀| < (3 / 2 : ℝ) * C) (hw₀_ne : w₀ ≠ 0)
    (hw₀'_ne : (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x₀ : ℂ), (w₀ : ℂ))).2.re ≠ 0)
    (hq₀_im : (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x₀ : ℂ), (w₀ : ℂ))).1.im = 0 ∧
      (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x₀ : ℂ), (w₀ : ℂ))).2.im = 0)
    (hs₀'_le : |Splitting.R01.hSaddle K * (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x₀ : ℂ), (w₀ : ℂ))).2.re| ≤
      (7 / 4 : ℝ) * C)
    (hW_real_pt : ∀ p : ℂ × ℂ, p.1.im = 0 → p.2.im = 0 → ‖(Splitting.R01.hSaddle K : ℂ) * p.2‖ ≤ 2 * C →
      (kickMap pack ρ₂_s loc K (sheetSign i) b_k p).1.im = 0 ∧
      (kickMap pack ρ₂_s loc K (sheetSign i) b_k p).2.im = 0)
    (W_inv : ℂ × ℂ → ℂ × ℂ)
    (hW_fwd : ∀ p : ℂ × ℂ, |p.1.im| ≤ 1 → ‖(Splitting.R01.hSaddle K : ℂ) * p.2‖ ≤ 2 * C →
      DifferentiableAt ℂ (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p ∧
      (jacMat (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p).det = 1 ∧
      ‖fderiv ℂ (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p‖ ≤ M_W ∧
      W_inv (kickMap pack ρ₂_s loc K (sheetSign i) b_k p) = p)
    (hW_inv : ∀ q : ℂ × ℂ, |q.1.im| ≤ 1 → ‖(Splitting.R01.hSaddle K : ℂ) * q.2‖ ≤ 2 * C →
      DifferentiableAt ℂ W_inv q ∧ (jacMat W_inv q).det = 1 ∧
      jacMat (kickMap pack ρ₂_s loc K (sheetSign i) b_k) (W_inv q) * jacMat W_inv q = 1 ∧
      kickMap pack ρ₂_s loc K (sheetSign i) b_k (W_inv q) = q ∧
      ‖fderiv ℂ W_inv q‖ ≤ M_W)
    (hW_inv_real : ∀ q : ℂ × ℂ, |q.1.im| ≤ 1 → ‖(Splitting.R01.hSaddle K : ℂ) * q.2‖ ≤ 2 * C →
      q.1.im = 0 → q.2.im = 0 → (W_inv q).1.im = 0 ∧ (W_inv q).2.im = 0)
    (hdel_sec : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ w : ℂ, 0 < σ * w.re → |w.im| < σ * w.re →
      ‖(Splitting.R01.hSaddle K : ℂ) * w‖ ≤ 4 * C →
      ‖(b_k : ℂ) * w‖ < pack.RA / 32 ∧ DifferentiableAt ℂ (delayHolo pack ρ₂_s loc K b_k i) w)
    (hdel_der : ∀ w₀_d : ℝ, w₀_d ≠ 0 → |Splitting.R01.hSaddle K * w₀_d| ≤ 2 * C →
      ∀ w ∈ ball (w₀_d : ℂ) (|w₀_d| / 4),
        ‖deriv (delayHolo pack ρ₂_s loc K b_k i) w - ((Splitting.R01.hSaddle K : ℂ) * w)⁻¹‖ ≤
          (4 * M_del / |w₀_d|) * Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle K)) :
    let h := Splitting.R01.hSaddle K
    let w₀' := (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x₀ : ℂ), (w₀ : ℂ))).2.re
    let B := C₁ * (1 + |h * w₀|⁻¹ + |h * w₀'|⁻¹)
    let r := B⁻¹
    let r2 := (2 * B ^ 2)⁻¹
    let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }
    let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r2 ^ 2 }
    let D_step : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun row col => (jacMat (sectionLiftStep pack ρ₂_s loc K b_k i) ((x₀ : ℂ), (w₀ : ℂ)) row col).re
    2 ≤ B ∧ D_step.det = 1 ∧
    1 + Real.log (eucOpNorm D_step) ≤ M_log * (1 + max 0 (Real.log |h * w₀'|⁻¹)) ∧
    ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      DifferentiableOn ℂ germFwd U_r ∧
      DifferentiableOn ℂ germInv U_r ∧
      (∀ ζ ∈ U_r,
        let base := sectionLiftStep pack ρ₂_s loc K b_k i ((x₀ : ℂ), (w₀ : ℂ))
        let shifted := sectionLiftStep pack ρ₂_s loc K b_k i ((x₀ : ℂ) + ζ.1, (w₀ : ℂ) + ζ.2)
        germFwd ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      (∀ ζ ∈ U_r,
        let d1 := fderiv ℂ germFwd ζ (1, 0)
        let d2 := fderiv ℂ germFwd ζ (0, 1)
        d1.1 * d2.2 - d2.1 * d1.2 = 1) ∧
      germFwd (0, 0) = (0, 0) ∧
      germInv (0, 0) = (0, 0) ∧
      (∀ ζ ∈ U_r2,
        germFwd ζ ∈ U_r ∧ germInv (germFwd ζ) = ζ ∧
        germInv ζ ∈ U_r ∧ germFwd (germInv ζ) = ζ) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
        (germFwd (u, v)).1.im = 0 ∧ (germFwd (u, v)).2.im = 0 ∧
        (germInv (u, v)).1.im = 0 ∧ (germInv (u, v)).2.im = 0) ∧
      (∀ ζ ∈ U_r, ‖fderiv ℂ germFwd ζ‖ ≤ B ∧ ‖fderiv ℂ germInv ζ‖ ≤ B) ∧
      (∀ u v : ℝ,
        let w := matApp D_step (u, v)
        fderiv ℂ germFwd (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) ∧
      (∀ u v : ℝ,
        let w := matApp D_step⁻¹ (u, v)
        fderiv ℂ germInv (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) := by
  have _ := ht₀_lt
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
  set W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
  set T := delayMap pack ρ₂_s loc K b_k i
  set T_inv := delayMapInv pack ρ₂_s loc K b_k i
  set P := delayHolo pack ρ₂_s loc K b_k i
  set p₀ : ℂ × ℂ := ((x₀ : ℂ), (w₀ : ℂ))
  set q₀ : ℂ × ℂ := W p₀
  set w₀' : ℝ := q₀.2.re
  set s₀ : ℝ := h * w₀
  set s₀' : ℝ := h * w₀'
  have hs₀_pos : 0 < |s₀| := abs_pos.mpr (mul_ne_zero hh0.ne' hw₀_ne)
  have hs₀'_pos : 0 < |s₀'| := abs_pos.mpr (mul_ne_zero hh0.ne' hw₀'_ne)
  have hq2_eq : q₀.2 = (w₀' : ℂ) := Complex.ext rfl hq₀_im.2
  -- Parameters `B`, `r`, `r2`
  set B : ℝ := C₁ * (1 + |s₀|⁻¹ + |s₀'|⁻¹)
  set r : ℝ := B⁻¹
  set r2 : ℝ := (2 * B ^ 2)⁻¹
  have hB_ge4 : 4 ≤ B := by
    have h1 : 1 ≤ 1 + |s₀|⁻¹ + |s₀'|⁻¹ := by linarith only [inv_pos.mpr hs₀_pos, inv_pos.mpr hs₀'_pos]
    dsimp [B]; nlinarith only [hC1_4, h1]
  have hB_pos : 0 < B := by linarith only [hB_ge4]
  have hr_pos : 0 < r := inv_pos.mpr hB_pos
  have hr_le_1 : r ≤ 1 / 4 := by dsimp [r]; rw [inv_le_comm₀ hB_pos (by norm_num)]; linarith only [hB_ge4]
  have hr_le_C : r ≤ C / 8 := by
    have hge1 : 1 ≤ 1 + |s₀|⁻¹ + |s₀'|⁻¹ := by linarith only [inv_pos.mpr hs₀_pos, inv_pos.mpr hs₀'_pos]
    have h1 : 8 / C ≤ B := hC1_C.trans (by dsimp [B]; nlinarith only [hC1_4, hge1])
    dsimp [r]; rw [inv_le_comm₀ hB_pos (by positivity)]
    exact (by simpa [div_eq_mul_inv] using h1 : (C / 8)⁻¹ ≤ B)
  have hr_le_s' : r * (16 * (M_W + 1) ^ 2) ≤ |s₀'| := by
    have h1 : 16 * (M_W + 1) ^ 2 * |s₀'|⁻¹ ≤ B := by
      have hpos : 0 < |s₀'|⁻¹ := inv_pos.mpr hs₀'_pos
      have hle : |s₀'|⁻¹ ≤ 1 + |s₀|⁻¹ + |s₀'|⁻¹ := by linarith only [inv_pos.mpr hs₀_pos]
      calc 16 * (M_W + 1) ^ 2 * |s₀'|⁻¹ ≤ C₁ * |s₀'|⁻¹ := mul_le_mul_of_nonneg_right hC1_MW hpos.le
        _ ≤ C₁ * (1 + |s₀|⁻¹ + |s₀'|⁻¹) := mul_le_mul_of_nonneg_left hle (by linarith only [hC1_4])
    dsimp [r]; rw [inv_mul_le_iff₀ hB_pos]
    have h2 := mul_le_mul_of_nonneg_right h1 hs₀'_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hs₀'_pos.ne', mul_one] at h2
    linarith only [h2]
  have hr_le_w' : r * (16 * (M_W + 1) ^ 2) ≤ |w₀'| := by
    have hsw : |s₀'| ≤ |w₀'| := by
      dsimp [s₀']; rw [abs_mul, abs_of_pos hh0]; nlinarith only [abs_nonneg w₀', hh14]
    exact hr_le_s'.trans hsw
  have hB_ge_prod : M_W * (1 + 2 / |s₀'|) ≤ B := by
    have h1 : 1 + 2 / |s₀'| ≤ 2 * (1 + |s₀|⁻¹ + |s₀'|⁻¹) := by
      rw [div_eq_mul_inv]; linarith only [inv_pos.mpr hs₀_pos]
    have h2 : 2 * M_W ≤ C₁ := by nlinarith only [hC1_MW, hMW_pos]
    calc M_W * (1 + 2 / |s₀'|) ≤ M_W * (2 * (1 + |s₀|⁻¹ + |s₀'|⁻¹)) := mul_le_mul_of_nonneg_left h1 hMW_pos.le
      _ = (2 * M_W) * (1 + |s₀|⁻¹ + |s₀'|⁻¹) := by ring
      _ ≤ C₁ * (1 + |s₀|⁻¹ + |s₀'|⁻¹) := mul_le_mul_of_nonneg_right h2 (by positivity)
  -- Delay bounds on `ball (w₀' : ℂ) (|w₀'| / 4)`
  have hP_ball : ∀ w ∈ ball (w₀' : ℂ) (|w₀'| / 4),
      DifferentiableAt ℂ P w ∧ ‖deriv P w‖ ≤ 2 / |s₀'| ∧ ‖(b_k : ℂ) * w‖ < pack.RA / 32 := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    set σ : ℝ := if 0 < w₀' then 1 else -1
    have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
    have hσw'_eq : σ * w₀' = |w₀'| := by
      dsimp [σ]; split_ifs with hpos
      · rw [one_mul, abs_of_pos hpos]
      · have hneg : w₀' < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw₀'_ne
        rw [abs_of_neg hneg]; ring
    have hre_diff : |w.re - w₀'| < |w₀'| / 4 := (Complex.abs_re_le_norm _).trans_lt hw
    have him_lt : |w.im| < |w₀'| / 4 := by
      have := (Complex.abs_im_le_norm _).trans_lt hw; simpa using this
    have hσw_ge : (3 / 4 : ℝ) * |w₀'| < σ * w.re := by
      have h1 : |σ * w.re - σ * w₀'| < |w₀'| / 4 := by
        rw [← mul_sub, abs_mul, show |σ| = 1 by rcases hσ with h | h <;> rw [h] <;> norm_num, one_mul]
        exact hre_diff
      linarith [(abs_lt.mp h1).1, hσw'_eq]
    have hhw_le : ‖(h : ℂ) * w‖ ≤ 4 * C := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
      have hwn : ‖w‖ ≤ (5 / 4 : ℝ) * |w₀'| := by
        have ht := norm_add_le (w - (w₀' : ℂ)) (w₀' : ℂ)
        rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at ht; linarith
      have hs'_eq : h * |w₀'| = |s₀'| := by dsimp [s₀']; rw [abs_mul, abs_of_pos hh0]
      nlinarith only [hs₀'_le, hh0, hwn, hs'_eq, hC]
    have hsec := hdel_sec σ hσ w (by linarith [abs_pos.mpr hw₀'_ne]) (by linarith [him_lt, hσw_ge, abs_pos.mpr hw₀'_ne]) hhw_le
    have hder_w := hdel_der w₀' hw₀'_ne (by linarith only [hs₀'_le, hC]) w (by rw [mem_ball, dist_eq_norm]; exact hw)
    have hwn_ge : (3 / 4 : ℝ) * |w₀'| ≤ ‖w‖ := by
      have h1 : (3 / 4 : ℝ) * |w₀'| < |w.re| := by
        have : |σ * w.re| = |w.re| := by
          rw [abs_mul, show |σ| = 1 by rcases hσ with h | h <;> rw [h] <;> norm_num, one_mul]
        rw [← this]; exact hσw_ge.trans_le (le_abs_self _)
      exact h1.le.trans (Complex.abs_re_le_norm w)
    have hinv_le : ‖((h : ℂ) * w)⁻¹‖ ≤ 4 / (3 * |s₀'|) := by
      rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
      have hs'_eq : h * |w₀'| = |s₀'| := by dsimp [s₀']; rw [abs_mul, abs_of_pos hh0]
      have hden_ge : (3 / 4 : ℝ) * |s₀'| ≤ h * ‖w‖ := by nlinarith only [hwn_ge, hs'_eq, hh0]
      calc (h * ‖w‖)⁻¹ ≤ ((3 / 4 : ℝ) * |s₀'|)⁻¹ := inv_anti₀ (by positivity) hden_ge
        _ = 4 / (3 * |s₀'|) := by field_simp [hs₀'_pos.ne']
    have herr_le : (4 * M_del / |w₀'|) * Real.exp (-(Real.pi * ρ₂_s / 2) / h) ≤ 1 / (2 * |s₀'|) := by
      rw [show (4 * M_del / |w₀'|) * Real.exp (-(Real.pi * ρ₂_s / 2) / h) =
          (4 * M_del * Real.exp (-(Real.pi * ρ₂_s / 2) / h)) / |w₀'| by ring]
      have h2 := div_le_div_of_nonneg_right hexp_c (abs_nonneg w₀')
      have hs'_le_w' : |s₀'| ≤ |w₀'| := by dsimp [s₀']; rw [abs_mul, abs_of_pos hh0]; nlinarith only [abs_nonneg w₀', hh14]
      have h3 : (1 / 2) / |w₀'| ≤ 1 / (2 * |s₀'|) := by
        rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
      exact h2.trans h3
    have hder_bd : ‖deriv P w‖ ≤ 2 / |s₀'| := by
      have ht := norm_add_le (deriv P w - ((h : ℂ) * w)⁻¹) ((h : ℂ) * w)⁻¹
      rw [sub_add_cancel] at ht
      have h1 : 4 / (3 * |s₀'|) + 1 / (2 * |s₀'|) ≤ 2 / |s₀'| := by
        rw [show 4 / (3 * |s₀'|) + 1 / (2 * |s₀'|) = (11 / 6) / |s₀'| by field_simp [hs₀'_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by norm_num) hs₀'_pos.le
      linarith
    exact ⟨hsec.2, hder_bd, hsec.1⟩
  -- Define `base`, `germFwd`, `germInv`
  let base : ℂ × ℂ := sectionLiftStep pack ρ₂_s loc K b_k i p₀
  let germFwd : ℂ × ℂ → ℂ × ℂ := fun ζ =>
    let shifted := sectionLiftStep pack ρ₂_s loc K b_k i (p₀ + ζ)
    (shifted.1 - base.1, shifted.2 - base.2)
  let germInv : ℂ × ℂ → ℂ × ℂ := fun η => W_inv (T_inv (base + η)) - p₀
  let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }
  let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r2 ^ 2 }
  have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ U_r := by
    change ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 < r ^ 2; simp [sq_pos_of_pos hr_pos]
  have hT_eq : T = fun q => (q.1 + ((1 : ℝ) : ℂ) * P q.2, q.2) := by funext q; ext <;> simp [T, delayMap, P]
  have hTinv_eq : T_inv = fun q => (q.1 + ((-1 : ℝ) : ℂ) * P q.2, q.2) := by
    funext q; ext <;> simp [T_inv, delayMapInv, P, sub_eq_add_neg]
  -- Forward germ properties on `U_r`
  have hp_in_dom : ∀ ζ ∈ U_r, |(p₀ + ζ).1.im| ≤ 1 ∧ ‖(h : ℂ) * (p₀ + ζ).2‖ ≤ 2 * C := fun ζ hζ => by
    have hζn : ‖ζ‖ < r := norm_lt_of_mem_eucBall2D hr_pos hζ
    refine ⟨by simp [p₀]; exact ((Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans hζn.le)).trans (by linarith only [hr_le_1]), ?_⟩
    simp only [p₀, Prod.snd_add, mul_add]
    have ht := norm_add_le ((h : ℂ) * (w₀ : ℂ)) ((h : ℂ) * ζ.2)
    have h1 : ‖(h : ℂ) * (w₀ : ℂ)‖ = |h * w₀| := by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(h : ℂ) * ζ.2‖ = h * ‖ζ.2‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
    have h3 : ‖ζ.2‖ ≤ r := (le_max_right _ _).trans hζn.le
    have h4 : h * ‖ζ.2‖ ≤ C / 32 := by nlinarith only [hh0, hh14, hr_le_C, h3, norm_nonneg ζ.2]
    linarith only [ht, h1, h2, h4, hhw₀, hC]
  have hW_ball : ∀ ζ ∈ U_r, (W (p₀ + ζ)).2 ∈ ball (w₀' : ℂ) (|w₀'| / 4) := fun ζ hζ => by
    have hζn : ‖ζ‖ < r := norm_lt_of_mem_eucBall2D hr_pos hζ
    have hW_inc : ‖W (p₀ + ζ) - W p₀‖ ≤ M_W * ‖ζ‖ := by
      have hconv := convex_eucBall2D r
      have hR : ∀ z ∈ U_r, DifferentiableAt ℝ (fun u => W (p₀ + u)) z ∧ ‖fderiv ℝ (fun u => W (p₀ + u)) z‖ ≤ M_W := fun z hz => by
        have hd := hW_fwd (p₀ + z) (hp_in_dom z hz).1 (hp_in_dom z hz).2
        have hcomp := hd.1.hasFDerivAt.comp z ((hasFDerivAt_const p₀ z).add (hasFDerivAt_id z))
        have hR' := hcomp.restrictScalars ℝ
        refine ⟨hR'.differentiableAt, ?_⟩
        rw [← Function.comp_def (f := W), hR'.fderiv]
        refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_).trans hd.2.2.1
        change ‖(fderiv ℂ W (p₀ + z) ∘SL (0 + ContinuousLinearMap.id ℂ (ℂ × ℂ))) v‖ ≤ _
        simpa using (fderiv ℂ W (p₀ + z)).le_opNorm v
      have hm := hconv.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hR z hz).1) (fun z hz => (hR z hz).2) h0_mem hζ
      have h1 : p₀ + ((0 : ℂ), (0 : ℂ)) = p₀ := by ext <;> simp
      have h2 : ζ - ((0 : ℂ), (0 : ℂ)) = ζ := by ext <;> simp
      rwa [h1, h2] at hm
    rw [mem_ball, dist_eq_norm, ← hq2_eq]
    have h1 : ‖(W (p₀ + ζ)).2 - q₀.2‖ ≤ M_W * ‖ζ‖ := (le_max_right _ _).trans hW_inc
    have h2 : M_W * ‖ζ‖ < M_W * r := mul_lt_mul_of_pos_left hζn hMW_pos
    have hMW_le : M_W ≤ 4 * (M_W + 1) ^ 2 := by nlinarith only [hMW_pos]
    have h3 : M_W * r ≤ |w₀'| / 4 := by nlinarith only [hr_le_w', hMW_le, hr_pos]
    linarith only [h1, h2, h3]
  have hfwd_at : ∀ ζ ∈ U_r, DifferentiableAt ℂ germFwd ζ ∧ (jacMat germFwd ζ).det = 1 ∧ ‖fderiv ℂ germFwd ζ‖ ≤ B := by
    intro ζ hζ
    have hWd := hW_fwd (p₀ + ζ) (hp_in_dom ζ hζ).1 (hp_in_dom ζ hζ).2
    have hPb := hP_ball (W (p₀ + ζ)).2 (hW_ball ζ hζ)
    have hTd := delayShear_fderiv_and_norm (P := P) (p := W (p₀ + ζ)) 1 (Or.inl rfl) (by positivity) hPb.1 hPb.2.1
    dsimp only at hTd; rw [← hT_eq] at hTd
    have hTW := hTd.1.hasFDerivAt.comp (p₀ + ζ) hWd.1.hasFDerivAt
    have hcomp := (hTW.comp ζ ((hasFDerivAt_const p₀ ζ).add (hasFDerivAt_id ζ))).sub_const base
    have hrew : germFwd = fun u => (T ∘ W) (p₀ + u) - base := by funext u; ext <;> rfl
    have hfd_eq : fderiv ℂ germFwd ζ = (fderiv ℂ T (W (p₀ + ζ))).comp (fderiv ℂ W (p₀ + ζ)) := by
      rw [hrew]; simpa [Function.comp_def] using hcomp.fderiv
    refine ⟨by rw [hrew]; exact hcomp.differentiableAt, ?_, ?_⟩
    · have hJ : jacMat germFwd ζ = jacMat T (W (p₀ + ζ)) * jacMat W (p₀ + ζ) := by
        have hcompJ := jacMat_comp hTd.1 hWd.1
        ext row col; unfold jacMat; rw [hfd_eq, ← hTW.fderiv]
        exact congrFun (congrFun hcompJ row) col
      rw [hJ, Matrix.det_mul, hTd.2.1, hWd.2.1, mul_one]
    · rw [hfd_eq]
      calc ‖(fderiv ℂ T (W (p₀ + ζ))).comp (fderiv ℂ W (p₀ + ζ))‖
          ≤ ‖fderiv ℂ T (W (p₀ + ζ))‖ * ‖fderiv ℂ W (p₀ + ζ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (1 + 2 / |s₀'|) * M_W := mul_le_mul hTd.2.2 hWd.2.2.1 (norm_nonneg _) (by positivity)
        _ ≤ B := by linarith only [hB_ge_prod]
  -- Inverse germ properties on `U_r`
  have hy_ball : ∀ η ∈ U_r, (base + η).2 ∈ ball (w₀' : ℂ) (|w₀'| / 4) := fun η hη => by
    have hηn : ‖η‖ < r := norm_lt_of_mem_eucBall2D hr_pos hη
    rw [mem_ball, dist_eq_norm, Prod.snd_add, show base.2 = (w₀' : ℂ) from hq2_eq, add_sub_cancel_left]
    have h1 : ‖η.2‖ < r := (le_max_right _ _).trans_lt hηn
    have h1_le : (1 : ℝ) ≤ 4 * (M_W + 1) ^ 2 := by nlinarith only [hMW_pos]
    have h2 : r ≤ |w₀'| / 4 := by nlinarith only [hr_le_w', h1_le, hr_pos]
    linarith only [h1, h2]
  have hTinv_in_dom : ∀ η ∈ U_r, |(T_inv (base + η)).1.im| ≤ 1 ∧ ‖(h : ℂ) * (T_inv (base + η)).2‖ ≤ 2 * C := fun η hη => by
    have hηn : ‖η‖ < r := norm_lt_of_mem_eucBall2D hr_pos hη
    have hTinv_inc : ‖T_inv (base + η) - q₀‖ ≤ (1 + 2 / |s₀'|) * ‖η‖ := by
      have hconv := convex_eucBall2D r
      have hR : ∀ z ∈ U_r, DifferentiableAt ℝ (fun u => T_inv (base + u)) z ∧
          ‖fderiv ℝ (fun u => T_inv (base + u)) z‖ ≤ 1 + 2 / |s₀'| := fun z hz => by
        have hPb := hP_ball (base + z).2 (hy_ball z hz)
        have hTd := delayShear_fderiv_and_norm (P := P) (p := base + z) (-1) (Or.inr rfl) (by positivity) hPb.1 hPb.2.1
        dsimp only at hTd; rw [← hTinv_eq] at hTd
        have hcomp := hTd.1.hasFDerivAt.comp z ((hasFDerivAt_const base z).add (hasFDerivAt_id z))
        have hR' := hcomp.restrictScalars ℝ
        refine ⟨hR'.differentiableAt, ?_⟩
        rw [← Function.comp_def (f := T_inv), hR'.fderiv]
        refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_).trans hTd.2.2
        change ‖(fderiv ℂ T_inv (base + z) ∘SL (0 + ContinuousLinearMap.id ℂ (ℂ × ℂ))) v‖ ≤ _
        simpa using (fderiv ℂ T_inv (base + z)).le_opNorm v
      have hm := hconv.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hR z hz).1) (fun z hz => (hR z hz).2) h0_mem hη
      have h1 : base + ((0 : ℂ), (0 : ℂ)) = base := by ext <;> simp
      have h2 : η - ((0 : ℂ), (0 : ℂ)) = η := by ext <;> simp
      have h3 : T_inv base = q₀ := delayMapInv_delayMap pack ρ₂_s loc K b_k i q₀
      rwa [h1, h2, h3] at hm
    refine ⟨?_, ?_⟩
    · have h1 : |(T_inv (base + η)).1.im| ≤ (1 + 2 / |s₀'|) * r := by
        have hsub : |(T_inv (base + η)).1.im - q₀.1.im| ≤ (1 + 2 / |s₀'|) * ‖η‖ :=
          (Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans hTinv_inc)
        rw [hq₀_im.1, sub_zero] at hsub
        exact hsub.trans (mul_le_mul_of_nonneg_left hηn.le (by positivity))
      have h2 : (1 + 2 / |s₀'|) * r ≤ 1 := by
        rw [div_eq_mul_inv]
        have h3 : 1 + 2 * |s₀'|⁻¹ ≤ B := by
          have h4 : 1 + 2 * |s₀'|⁻¹ ≤ 2 * (1 + |s₀|⁻¹ + |s₀'|⁻¹) := by linarith only [inv_pos.mpr hs₀_pos]
          dsimp [B]; nlinarith only [hC1_4, h4, inv_pos.mpr hs₀_pos, inv_pos.mpr hs₀'_pos]
        dsimp [r]; rw [mul_inv_le_iff₀ hB_pos]; linarith only [h3]
      exact h1.trans h2
    · change ‖(h : ℂ) * (base.2 + η.2)‖ ≤ 2 * C
      rw [mul_add]
      have ht := norm_add_le ((h : ℂ) * base.2) ((h : ℂ) * η.2)
      have h1 : ‖(h : ℂ) * base.2‖ = |s₀'| := by
        rw [show base.2 = (w₀' : ℂ) from hq2_eq, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖(h : ℂ) * η.2‖ = h * ‖η.2‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
      have h3 : ‖η.2‖ ≤ r := (le_max_right _ _).trans hηn.le
      have h4 : h * ‖η.2‖ ≤ C / 32 := by nlinarith only [hh0, hh14, hr_le_C, h3, norm_nonneg η.2]
      have hs'_le' : |s₀'| ≤ (7 / 4 : ℝ) * C := hs₀'_le
      linarith only [ht, h1, h2, h4, hs'_le', hC]
  have hinv_at : ∀ η ∈ U_r, DifferentiableAt ℂ germInv η ∧ ‖fderiv ℂ germInv η‖ ≤ B := by
    intro η hη
    have hPb := hP_ball (base + η).2 (hy_ball η hη)
    have hTd := delayShear_fderiv_and_norm (P := P) (p := base + η) (-1) (Or.inr rfl) (by positivity) hPb.1 hPb.2.1
    dsimp only at hTd; rw [← hTinv_eq] at hTd
    have hWinvd := hW_inv (T_inv (base + η)) (hTinv_in_dom η hη).1 (hTinv_in_dom η hη).2
    have hcomp := ((hWinvd.1.hasFDerivAt.comp (base + η) hTd.1.hasFDerivAt).comp η
      ((hasFDerivAt_const base η).add (hasFDerivAt_id η))).sub_const p₀
    have hrew : germInv = fun u => (W_inv ∘ T_inv) (base + u) - p₀ := by funext u; rfl
    have hfd_eq : fderiv ℂ germInv η = (fderiv ℂ W_inv (T_inv (base + η))).comp (fderiv ℂ T_inv (base + η)) := by
      rw [hrew]; simpa [Function.comp_def] using hcomp.fderiv
    refine ⟨by rw [hrew]; exact hcomp.differentiableAt, ?_⟩
    rw [hfd_eq]
    calc ‖(fderiv ℂ W_inv (T_inv (base + η))).comp (fderiv ℂ T_inv (base + η))‖
        ≤ ‖fderiv ℂ W_inv (T_inv (base + η))‖ * ‖fderiv ℂ T_inv (base + η)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_W * (1 + 2 / |s₀'|) := mul_le_mul hWinvd.2.2.2.2 hTd.2.2 (norm_nonneg _) hMW_pos.le
      _ ≤ B := hB_ge_prod
  -- Base values and realness on `U_r`
  have hfwd0 : germFwd (0, 0) = (0, 0) := by
    have h0 : p₀ + ((0 : ℂ), (0 : ℂ)) = p₀ := by ext <;> simp
    ext <;> simp [germFwd, base, h0]
  have hinv0 : germInv (0, 0) = (0, 0) := by
    have h0 : base + ((0 : ℂ), (0 : ℂ)) = base := by ext <;> simp
    have hT0 : T_inv base = q₀ := delayMapInv_delayMap pack ρ₂_s loc K b_k i q₀
    have hW0 := (hW_fwd p₀ (by simp [p₀]) (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; linarith only [hhw₀, hC])).2.2.2
    dsimp [germInv]; rw [h0, hT0, hW0, sub_self]; rfl
  have hbase_im : base.1.im = 0 ∧ base.2.im = 0 := by
    have hbw_lt := (hP_ball (w₀' : ℂ) (mem_ball_self (by positivity))).2.2
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at hbw_lt
    have hPim := delayHolo_real loc hK0 (hKK'.trans loc.hK₀'_le) hb0 hw₀'_ne hbw_lt.le i
    exact ⟨by change (q₀.1 + P q₀.2).im = 0; rw [hq2_eq, Complex.add_im, hq₀_im.1, hPim, add_zero], hq₀_im.2⟩
  have hreal_germs : ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
      (germFwd (u, v)).1.im = 0 ∧ (germFwd (u, v)).2.im = 0 ∧
      (germInv (u, v)).1.im = 0 ∧ (germInv (u, v)).2.im = 0 := by
    intro u v huv
    have hW_real := hW_real_pt (p₀ + ((u : ℂ), (v : ℂ))) (by simp [p₀]) (by simp [p₀]) (hp_in_dom ((u : ℂ), (v : ℂ)) huv).2
    set q_uv := W (p₀ + ((u : ℂ), (v : ℂ)))
    have hquv_ball := hW_ball ((u : ℂ), (v : ℂ)) huv
    have hquv_ne : q_uv.2.re ≠ 0 := by
      have h1 : |q_uv.2.re - w₀'| < |w₀'| / 4 := (Complex.abs_re_le_norm _).trans_lt (by simpa [mem_ball, dist_eq_norm] using hquv_ball)
      intro h0; rw [h0, zero_sub, abs_neg] at h1; linarith [abs_pos.mpr hw₀'_ne]
    have hquv_bw : |b_k * q_uv.2.re| ≤ pack.RA / 32 := by
      have h1 := (hP_ball q_uv.2 hquv_ball).2.2
      rw [show q_uv.2 = (q_uv.2.re : ℂ) from Complex.ext rfl hW_real.2, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1.le
    have hP_uv_im : (P q_uv.2).im = 0 := by
      rw [show q_uv.2 = (q_uv.2.re : ℂ) from Complex.ext rfl hW_real.2]
      exact delayHolo_real loc hK0 (hKK'.trans loc.hK₀'_le) hb0 hquv_ne hquv_bw i
    have hyuv_ball := hy_ball ((u : ℂ), (v : ℂ)) huv
    have hyuv_ne : (base.2 + (v : ℂ)).re ≠ 0 := by
      have h1 : |(base.2 + (v : ℂ)).re - w₀'| < |w₀'| / 4 :=
        (Complex.abs_re_le_norm _).trans_lt (by simpa [mem_ball, dist_eq_norm] using hyuv_ball)
      intro h0; rw [h0, zero_sub, abs_neg] at h1; linarith [abs_pos.mpr hw₀'_ne]
    have hyuv_im2 : (base.2 + (v : ℂ)).im = 0 := by simp [hbase_im.2]
    have hyuv_bw : |b_k * (base.2 + (v : ℂ)).re| ≤ pack.RA / 32 := by
      have h1 := (hP_ball (base + ((u : ℂ), (v : ℂ))).2 hyuv_ball).2.2
      rw [Prod.snd_add, show base.2 + (v : ℂ) = ((base.2 + (v : ℂ)).re : ℂ) from Complex.ext rfl hyuv_im2,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1.le
    have hP_y_im : (P (base + ((u : ℂ), (v : ℂ))).2).im = 0 := by
      rw [Prod.snd_add, show base.2 + (v : ℂ) = ((base.2 + (v : ℂ)).re : ℂ) from Complex.ext rfl hyuv_im2]
      exact delayHolo_real loc hK0 (hKK'.trans loc.hK₀'_le) hb0 hyuv_ne hyuv_bw i
    have hTinv_im : (T_inv (base + ((u : ℂ), (v : ℂ)))).1.im = 0 ∧ (T_inv (base + ((u : ℂ), (v : ℂ)))).2.im = 0 :=
      ⟨by change ((base.1 + (u : ℂ)) - P (base + ((u : ℂ), (v : ℂ))).2).im = 0
          rw [Complex.sub_im, Complex.add_im, hbase_im.1, Complex.ofReal_im, hP_y_im]; ring, hyuv_im2⟩
    have hTdom := hTinv_in_dom ((u : ℂ), (v : ℂ)) huv
    have hWinv_im := hW_inv_real _ hTdom.1 hTdom.2 hTinv_im.1 hTinv_im.2
    exact ⟨by change ((q_uv.1 + P q_uv.2) - base.1).im = 0
              rw [Complex.sub_im, Complex.add_im, hW_real.1, hP_uv_im, hbase_im.1]; ring,
      by change (q_uv.2 - base.2).im = 0; rw [Complex.sub_im, hW_real.2, hbase_im.2, sub_self],
      by change ((W_inv _).1 - (x₀ : ℂ)).im = 0; rw [Complex.sub_im, hWinv_im.1, Complex.ofReal_im, sub_self],
      by change ((W_inv _).2 - (w₀ : ℂ)).im = 0; rw [Complex.sub_im, hWinv_im.2, Complex.ofReal_im, sub_self]⟩
  -- Two-sided inversion on `U_r2`
  have hinv_r2 : ∀ ζ ∈ U_r2, germFwd ζ ∈ U_r ∧ germInv (germFwd ζ) = ζ ∧ germInv ζ ∈ U_r ∧ germFwd (germInv ζ) = ζ := by
    intro ζ hζ2
    have hr2_pos : 0 < r2 := by dsimp [r2]; positivity
    have hζn2 : ‖ζ‖ < r2 := norm_lt_of_mem_eucBall2D hr2_pos hζ2
    have hr2_lt_r : r2 < r := by dsimp [r2, r]; rw [inv_lt_inv₀ (by positivity) hB_pos]; nlinarith only [hB_ge4]
    have hζ_r : ζ ∈ U_r := lt_trans hζ2 (pow_lt_pow_left₀ hr2_lt_r hr2_pos.le (by norm_num))
    have hfwd_n : ‖germFwd ζ‖ ≤ B * ‖ζ‖ :=
      norm_sub_zero_le_of_fderiv_le_eucBall2D hr_pos hfwd0 (fun z hz => ⟨(hfwd_at z hz).1, (hfwd_at z hz).2.2⟩) hζ_r
    have hinv_n : ‖germInv ζ‖ ≤ B * ‖ζ‖ :=
      norm_sub_zero_le_of_fderiv_le_eucBall2D hr_pos hinv0 (fun z hz => ⟨(hinv_at z hz).1, (hinv_at z hz).2⟩) hζ_r
    have hB_r2_sq : 2 * (B * r2) ^ 2 < r ^ 2 := by
      have heq : 2 * (B * r2) ^ 2 = (2 * B ^ 2)⁻¹ := by dsimp [r2]; field_simp [hB_pos.ne']
      have hr_sq : r ^ 2 = (B ^ 2)⁻¹ := by dsimp [r]; rw [inv_pow]
      rw [heq, hr_sq, inv_lt_inv₀ (by positivity) (sq_pos_of_pos hB_pos)]; nlinarith only [sq_pos_of_pos hB_pos]
    have hfwd_mem : germFwd ζ ∈ U_r := by
      have h1 : ‖(germFwd ζ).1‖ ^ 2 + ‖(germFwd ζ).2‖ ^ 2 ≤ 2 * ‖germFwd ζ‖ ^ 2 := by
        have a1 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖(germFwd ζ).1‖ ‖(germFwd ζ).2‖) 2
        have a2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖(germFwd ζ).1‖ ‖(germFwd ζ).2‖) 2
        rw [← Prod.norm_def] at a1 a2; linarith
      have h2 : ‖germFwd ζ‖ < B * r2 := hfwd_n.trans_lt (mul_lt_mul_of_pos_left hζn2 hB_pos)
      have h3 : 2 * ‖germFwd ζ‖ ^ 2 < 2 * (B * r2) ^ 2 := by nlinarith only [norm_nonneg (germFwd ζ), h2]
      exact (h1.trans_lt h3).trans hB_r2_sq
    have hinv_mem : germInv ζ ∈ U_r := by
      have h1 : ‖(germInv ζ).1‖ ^ 2 + ‖(germInv ζ).2‖ ^ 2 ≤ 2 * ‖germInv ζ‖ ^ 2 := by
        have a1 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖(germInv ζ).1‖ ‖(germInv ζ).2‖) 2
        have a2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖(germInv ζ).1‖ ‖(germInv ζ).2‖) 2
        rw [← Prod.norm_def] at a1 a2; linarith
      have h2 : ‖germInv ζ‖ < B * r2 := hinv_n.trans_lt (mul_lt_mul_of_pos_left hζn2 hB_pos)
      have h3 : 2 * ‖germInv ζ‖ ^ 2 < 2 * (B * r2) ^ 2 := by nlinarith only [norm_nonneg (germInv ζ), h2]
      exact (h1.trans_lt h3).trans hB_r2_sq
    have hleft : germInv (germFwd ζ) = ζ := by
      have hadd : base + germFwd ζ = T (W (p₀ + ζ)) := by ext <;> simp [germFwd, base, sectionLiftStep, T, W]
      dsimp [germInv]; rw [hadd]; dsimp only [T, T_inv]
      rw [delayMapInv_delayMap, (hW_fwd (p₀ + ζ) (hp_in_dom ζ hζ_r).1 (hp_in_dom ζ hζ_r).2).2.2.2, add_sub_cancel_left]
    have hright : germFwd (germInv ζ) = ζ := by
      have hadd : p₀ + germInv ζ = W_inv (T_inv (base + ζ)) := by dsimp [germInv]; abel
      have hTdom := hTinv_in_dom ζ hζ_r
      have hW_eq : W (p₀ + germInv ζ) = T_inv (base + ζ) := by rw [hadd]; exact (hW_inv _ hTdom.1 hTdom.2).2.2.2.1
      have hstep_eq : sectionLiftStep pack ρ₂_s loc K b_k i (p₀ + germInv ζ) = base + ζ := by
        change T (W (p₀ + germInv ζ)) = base + ζ; rw [hW_eq]; dsimp only [T, T_inv]; exact delayMap_delayMapInv _ _ _ _ _ _ _
      ext <;> simp [germFwd, hstep_eq]
    exact ⟨hfwd_mem, hleft, hinv_mem, hright⟩
  -- Real derivative matrix `D_step`, its inverse, and log operator norm bound
  have hJ_fwd0 : jacMat germFwd (0, 0) = jacMat (sectionLiftStep pack ρ₂_s loc K b_k i) p₀ := by
    have hrew : germFwd = fun u => sectionLiftStep pack ρ₂_s loc K b_k i (p₀ + u) - base := by funext u; ext <;> rfl
    have hWd := (hW_fwd p₀ (by simp [p₀]) (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; linarith only [hhw₀, hC])).1
    have hPb := (hP_ball (w₀' : ℂ) (mem_ball_self (by positivity))).1
    have hTd := delayShear_fderiv_and_norm (P := P) (p := q₀) 1 (Or.inl rfl) (norm_nonneg _)
      (by rw [hq2_eq]; exact hPb) le_rfl
    dsimp only at hTd; rw [← hT_eq] at hTd
    have hS_diff : DifferentiableAt ℂ (sectionLiftStep pack ρ₂_s loc K b_k i) p₀ := hTd.1.comp p₀ hWd
    have h0p : p₀ + ((0 : ℂ), (0 : ℂ)) = p₀ := by ext <;> simp
    have hcomp := ((h0p.symm ▸ hS_diff.hasFDerivAt).comp ((0 : ℂ), (0 : ℂ))
      ((hasFDerivAt_const p₀ ((0 : ℂ), (0 : ℂ))).add (hasFDerivAt_id ((0 : ℂ), (0 : ℂ))))).sub_const base
    have hfd_eq : fderiv ℂ germFwd (0, 0) = fderiv ℂ (sectionLiftStep pack ρ₂_s loc K b_k i) p₀ := by
      have h1 : HasFDerivAt germFwd (fderiv ℂ (sectionLiftStep pack ρ₂_s loc K b_k i) p₀) ((0 : ℂ), (0 : ℂ)) := by
        convert hcomp using 1
        · exact hrew
        · ext <;> simp [h0p]
      exact h1.fderiv
    ext row col; unfold jacMat; rw [hfd_eq]
  have hfd0 : ‖fderiv ℂ germFwd (0, 0)‖ ≤ M_W * (1 + 2 / |s₀'|) := by
    have hWd := hW_fwd p₀ (by simp [p₀]) (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; linarith only [hhw₀, hC])
    have hPb := hP_ball (w₀' : ℂ) (mem_ball_self (by positivity))
    have hTd := delayShear_fderiv_and_norm (P := P) (p := q₀) (M_p := 2 / |s₀'|) 1 (Or.inl rfl) (by positivity)
      (by rw [hq2_eq]; exact hPb.1) (by rw [hq2_eq]; exact hPb.2.1)
    dsimp only at hTd; rw [← hT_eq] at hTd
    have hrew : germFwd = fun u => (T ∘ W) (p₀ + u) - base := by funext u; ext <;> rfl
    have h0p : p₀ + ((0 : ℂ), (0 : ℂ)) = p₀ := by ext <;> simp
    have hTW0 := hTd.1.hasFDerivAt.comp p₀ hWd.1.hasFDerivAt
    have hcomp := ((h0p.symm ▸ hTW0).comp ((0 : ℂ), (0 : ℂ))
      ((hasFDerivAt_const p₀ ((0 : ℂ), (0 : ℂ))).add (hasFDerivAt_id ((0 : ℂ), (0 : ℂ))))).sub_const base
    have hfd_eq : fderiv ℂ germFwd (0, 0) = (fderiv ℂ T q₀).comp (fderiv ℂ W p₀) := by
      have h1 : HasFDerivAt germFwd ((fderiv ℂ T q₀).comp (fderiv ℂ W p₀)) ((0 : ℂ), (0 : ℂ)) := by
        convert hcomp using 1
        · exact hrew
        · ext <;> simp [h0p]
      exact h1.fderiv
    rw [hfd_eq]
    calc ‖(fderiv ℂ T q₀).comp (fderiv ℂ W p₀)‖
        ≤ ‖fderiv ℂ T q₀‖ * ‖fderiv ℂ W p₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 + 2 / |s₀'|) * M_W := mul_le_mul hTd.2.2 hWd.2.2.1 (norm_nonneg _) (by positivity)
      _ = M_W * (1 + 2 / |s₀'|) := mul_comm _ _
  have hreal_der := germ_real_deriv_and_log_norm (F := sectionLiftStep pack ρ₂_s loc K b_k i) (p₀ := p₀)
    hr_pos (by dsimp [r2]; positivity) hMW_pos hMlog_eq hinv0
    (hfwd_at (0, 0) h0_mem).1 (hfwd_at (0, 0) h0_mem).2.1 (hinv_at (0, 0) h0_mem).1
    hJ_fwd0 hreal_germs (fun z hz => (hinv_r2 z hz).2.2.2) hfd0
  refine ⟨by linarith only [hB_ge4], hreal_der.1, hreal_der.2.1, germFwd, germInv,
    fun ζ hζ => (hfwd_at ζ hζ).1.differentiableWithinAt,
    fun η hη => (hinv_at η hη).1.differentiableWithinAt,
    fun _ _ => rfl,
    fun ζ hζ => by
      have hdet := (hfwd_at ζ hζ).2.1
      simpa [jacMat, Matrix.det_fin_two, mul_comm] using hdet,
    hfwd0, hinv0, hinv_r2, hreal_germs,
    fun ζ hζ => ⟨(hfwd_at ζ hζ).2.2, (hinv_at ζ hζ).2⟩,
    hreal_der.2.2.1, hreal_der.2.2.2⟩

/-- Analytic forward/inverse return germs, unit determinant on `U_r`, and uniform log derivative
bound for `sectionLiftStep` on the enlarged real cylinder `|h w₀| < (3/2) C` (`Defs.lean`
L512–533, L540, L657–672). -/
theorem sectionLiftStep_germs_and_log_norm {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ}
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    {C : ℝ} (hC : 0 < C) :
    ∃ (C₁ M_log : ℝ), 4 ≤ C₁ ∧ 1 ≤ M_log ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
      let K := SmallParameterStandardMap.K k
      let h := h_mult k
      ∀ (i : Bool) (x₀ w₀ : ℝ),
        |h * w₀| < (3 / 2 : ℝ) * C → w₀ ≠ 0 →
        let q₀ := kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x₀ : ℂ), (w₀ : ℂ))
        let w₀' := q₀.2.re
        w₀' ≠ 0 →
        let B := C₁ * (1 + |h * w₀|⁻¹ + |h * w₀'|⁻¹)
        let r := B⁻¹
        let r2 := (2 * B ^ 2)⁻¹
        let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }
        let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r2 ^ 2 }
        let D_step : Matrix (Fin 2) (Fin 2) ℝ :=
          Matrix.of fun row col => (jacMat (sectionLiftStep pack ρ₂_s loc K (b k) i) ((x₀ : ℂ), (w₀ : ℂ)) row col).re
        2 ≤ B ∧ D_step.det = 1 ∧
        1 + Real.log (eucOpNorm D_step) ≤ M_log * (1 + max 0 (Real.log |h * w₀'|⁻¹)) ∧
        ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
          DifferentiableOn ℂ germFwd U_r ∧
          DifferentiableOn ℂ germInv U_r ∧
          (∀ ζ ∈ U_r,
            let base := sectionLiftStep pack ρ₂_s loc K (b k) i ((x₀ : ℂ), (w₀ : ℂ))
            let shifted := sectionLiftStep pack ρ₂_s loc K (b k) i ((x₀ : ℂ) + ζ.1, (w₀ : ℂ) + ζ.2)
            germFwd ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
          (∀ ζ ∈ U_r,
            let d1 := fderiv ℂ germFwd ζ (1, 0)
            let d2 := fderiv ℂ germFwd ζ (0, 1)
            d1.1 * d2.2 - d2.1 * d1.2 = 1) ∧
          germFwd (0, 0) = (0, 0) ∧
          germInv (0, 0) = (0, 0) ∧
          (∀ ζ ∈ U_r2,
            germFwd ζ ∈ U_r ∧ germInv (germFwd ζ) = ζ ∧
            germInv ζ ∈ U_r ∧ germFwd (germInv ζ) = ζ) ∧
          (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
            (germFwd (u, v)).1.im = 0 ∧ (germFwd (u, v)).2.im = 0 ∧
            (germInv (u, v)).1.im = 0 ∧ (germInv (u, v)).2.im = 0) ∧
          (∀ ζ ∈ U_r, ‖fderiv ℂ germFwd ζ‖ ≤ B ∧ ‖fderiv ℂ germInv ζ‖ ≤ B) ∧
          (∀ u v : ℝ,
            let w := matApp D_step (u, v)
            fderiv ℂ germFwd (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) ∧
          (∀ u v : ℝ,
            let w := matApp D_step⁻¹ (u, v)
            fderiv ℂ germInv (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) := by
  obtain ⟨_, D_star, hc_star, hD_star, hslope_bds⟩ := hsplit.bounds
  set D_max : ℝ := D_star + 1
  have hDmax_pos : 0 < D_max := by dsimp [D_max]; linarith
  obtain ⟨M_W, hMW_pos, hinv_ev⟩ := kickMap_global_inv_and_derivs hρ_pos hρ_lt loc hsplit hβ_lt hb_lower
    (L := 1) (by norm_num) (B_s := 2 * C) (by positivity)
  have hkick := kickMap_holo_asymp hρ_pos hρ_lt loc hsplit hβ_lt hb_lower
    (L := 1) (by norm_num) (B_s := 2 * C) (by positivity) (1 / 32) (by norm_num)
  obtain ⟨M_del, _, hdel⟩ := delayHolo_exp_asymp_and_deriv hρ_pos hρ_lt loc hsplit (B_s := 4 * C) (by positivity)
  set C₁ : ℝ := max 4 (max (16 * (M_W + 1) ^ 2) (8 / C))
  set M_log : ℝ := 2 + |Real.log (12 * M_W)|
  refine ⟨C₁, M_log, le_max_left _ _, by dsimp [M_log]; linarith [abs_nonneg (Real.log (12 * M_W))], ?_⟩
  have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k); change 0 < 2 * Real.pi * k; positivity
  have hh_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ), Splitting.R01.hSaddle (SmallParameterStandardMap.K k) * (D_max + 1) ≤ C / 4 := by
    have h1 := (Splitting.R01.tendsto_hSaddle_zero.comp hKt).mul_const (D_max + 1)
    rw [zero_mul] at h1
    exact h1.eventually (Iic_mem_nhds (by positivity))
  have hexp_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      4 * M_del * Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) ≤ 1 / 2 := by
    have hh_gt : Tendsto (fun k => Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (Splitting.R01.tendsto_hSaddle_zero.comp hKt) ?_
      filter_upwards [self_mem_nhdsWithin, hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds pack.hK₀))] with k (hk : 0 < k) hKle
      exact (pack.hSaddle_bds (by unfold SmallParameterStandardMap.K; positivity) hKle).1
    have hinv : Tendsto (fun h : ℝ => (Real.pi * ρ₂_s / 2) / h) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
    have h1 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv).const_mul (4 * M_del)).comp hh_gt
    rw [mul_zero] at h1
    have h2 : Tendsto (fun k => 4 * M_del * Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine h1.congr fun k => ?_; simp only [Function.comp_apply, neg_div]
    exact h2.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hinv_ev (1 / 32) (by norm_num) le_rfl, hkick, hdel, hh_sm, hexp_sm, hslope_bds] with
    k hinv_k hkick_k hdel_k hh_c hexp_c hsb_k
  obtain ⟨hK0, hKK', hhm, hh14, hb0, hinv_i⟩ := hinv_k
  obtain ⟨_, _, _, _, _, _, hkick_i⟩ := hkick_k
  obtain ⟨_, _, _, _, hdel_sec, _, hdel_der⟩ := hdel_k
  set K := SmallParameterStandardMap.K k
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
  dsimp only; intro i x₀ w₀ hhw₀ hw₀_ne hw₀'_ne
  rw [hhm] at hhw₀ ⊢
  have hsgn : sheetSign i = 1 ∨ sheetSign i = -1 := by cases i <;> simp [sheetSign]
  obtain ⟨ht₀_lt, hWa⟩ := hkick_i i
  obtain ⟨_, _, W_inv, hW_fwd, hW_inv, hW_inv_real, _⟩ := hinv_i i
  have hW_real_pt : ∀ p : ℂ × ℂ, p.1.im = 0 → p.2.im = 0 → ‖(h : ℂ) * p.2‖ ≤ 2 * C →
      (kickMap pack ρ₂_s loc K (sheetSign i) (b k) p).1.im = 0 ∧
      (kickMap pack ρ₂_s loc K (sheetSign i) (b k) p).2.im = 0 := fun p hp1 hp2 hhp => by
    have hW0 := hWa p (by rw [hp1, abs_zero]; norm_num) hhp
    have hddr := kickMap_diff_det_real loc hK0 hKK' hh14 hsgn (by linarith [ht₀_lt]) hb0.ne'
      (p := p) (by rw [hp1, abs_zero]; positivity) (hW0.1.trans_lt (by linarith [loc.hrE_pos]))
    exact hddr.2.2 hp1 hp2
  have hq₀_im := hW_real_pt ((x₀ : ℂ), (w₀ : ℂ)) rfl rfl
    (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; linarith)
  have hs₀'_le : |h * (kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x₀ : ℂ), (w₀ : ℂ))).2.re| ≤ (7 / 4 : ℝ) * C := by
    have hW0 := hWa ((x₀ : ℂ), (w₀ : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; linarith)
    set α := normSlope (if i then d_plus else d_minus) b k
    have hα_bd : |α| ≤ D_max := by
      cases i
      · have : |normSlope d_minus b k| ≤ D_star := (le_max_right _ _).trans hsb_k.2
        dsimp [α, D_max]; linarith
      · have : |normSlope d_plus b k| ≤ D_star := (le_max_left _ _).trans hsb_k.2
        dsimp [α, D_max]; linarith
    set w₀' := (kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x₀ : ℂ), (w₀ : ℂ))).2.re
    have hq2_re : |w₀' - (w₀ + α * Real.sin (2 * Real.pi * x₀))| ≤ 1 / 32 := by
      have h1 := (Complex.abs_re_le_norm _).trans hW0.2.2.2.2.le
      have hsin_eq : ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x₀ : ℂ))).re = α * Real.sin (2 * Real.pi * x₀) := by
        rw [show 2 * (Real.pi : ℂ) * (x₀ : ℂ) = ((2 * Real.pi * x₀ : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_re]
      simpa [w₀', Complex.sub_re, Complex.add_re, hsin_eq] using h1
    have hq2_abs : |w₀' - w₀| ≤ D_max + 1 := by
      have h1 : |α * Real.sin (2 * Real.pi * x₀)| ≤ D_max := by
        rw [abs_mul]; exact (mul_le_mul hα_bd (Real.abs_sin_le_one _) (abs_nonneg _) hDmax_pos.le).trans (by linarith)
      have h2 := abs_add_le (w₀' - (w₀ + α * Real.sin (2 * Real.pi * x₀))) (α * Real.sin (2 * Real.pi * x₀))
      rw [show w₀' - (w₀ + α * Real.sin (2 * Real.pi * x₀)) + α * Real.sin (2 * Real.pi * x₀) = w₀' - w₀ by ring] at h2
      linarith
    have htri := abs_add_le (h * (w₀' - w₀)) (h * w₀)
    rw [← mul_add, sub_add_cancel] at htri
    have hab1 : |h * (w₀' - w₀)| = h * |w₀' - w₀| := by rw [abs_mul, abs_of_pos hh0]
    have hmul : h * |w₀' - w₀| ≤ h * (D_max + 1) := mul_le_mul_of_nonneg_left hq2_abs hh0.le
    linarith [hh_c, hhw₀]
  exact sectionLiftStep_germs_pointwise loc i x₀ w₀ hK0 hKK' hh14 hb0 hC hMW_pos (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) rfl
    ht₀_lt hexp_c hhw₀ hw₀_ne hw₀'_ne hq₀_im hs₀'_le hW_real_pt W_inv hW_fwd
    (fun q hq1 hq2 => let h := hW_inv q hq1 hq2; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    hW_inv_real (fun σ hσ w hw1 hw2 hhw => let h := hdel_sec i σ hσ w hw1 hw2 hhw; ⟨h.1, h.2.1⟩)
    (fun w₀_d hw_ne hhw => hdel_der i w₀_d hw_ne (by linarith))

end SmallParameterStandardMap.ReturnGeom.R02
