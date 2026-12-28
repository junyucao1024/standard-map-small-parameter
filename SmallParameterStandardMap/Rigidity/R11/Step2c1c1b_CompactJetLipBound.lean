module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1c1a_TwoMovingAndPoly4

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1c1b): Compact Jet-Lipschitz Bound (`GoodCompactPiece`)

Exports:
- `GoodCompactPiece`: compact subset `K` of `((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode`
  carrying fixed source/target sheets, source orientation/chart, forward/backward bins, continuous
  lifted coordinates and jets, holomorphic/shear disk bounds, `R09` fixed-scale linear test on
  target, and `calC` degree-`≤ 4` polynomial identity on a large subset `A ⊆ Ioo (-r_1) r_1`.
- `projJetDist`: target projective 2-jet distance `|Δw| + |Δη'(0)| + |Δη''(0)|`.
- `exists_jetLip_on_goodCompactPiece`: contradiction via Montel normal families, Lagrange
  degree-`≤ 4` polynomial compactness, reverse Fatou `limsup`, two-moving past-bin secant rule,
  and `R09`'s fixed-scale linear analytic test showing `projJetDist P x x' ≤ C_lip * |Δz₁|` for
  sufficiently small `projJetDist P x x'` on `P.K`.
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

/-- Second derivative at `0` of `s ↦ Γ(projParamR b s)` equals `2 • (w2_0 + b • Y₀)`. -/
lemma iteratedDeriv_two_comp_projParamR {Γ : ℝ → ℝ × ℝ} (hΓ : AnalyticOnNhd ℝ Γ univ) (b : ℝ) :
    iteratedDeriv 2 (fun s => Γ (projParamR b s)) 0 =
      (2 : ℝ) • (((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (Γ s).1) 0,
          (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (Γ s).2) 0) + b • deriv Γ 0) := by
  have hφ_der : ∀ s : ℝ, 1 - b * s ≠ 0 →
      HasDerivAt (projParamR b) (((1 - b * s) ^ 2)⁻¹) s := fun s hne => by
    have h1 := (hasDerivAt_id' s).div
      ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul b)) hne
    have hval : (1 * (1 - b * s) - s * (0 - b * 1)) / (1 - b * s) ^ 2 = ((1 - b * s) ^ 2)⁻¹ := by
      field_simp [hne]; ring
    rwa [hval] at h1
  have hne_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), 1 - b * s ≠ 0 := by
    have hcont : Continuous (fun s : ℝ => 1 - b * s) := continuous_const.sub (continuous_const.mul continuous_id)
    exact (hcont.tendsto 0).eventually (isOpen_ne.mem_nhds (by norm_num : (1 : ℝ) - b * 0 ≠ 0))
  have hder1_ev : deriv (fun s => Γ (projParamR b s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => ((1 - b * s) ^ 2)⁻¹ • deriv Γ (projParamR b s) := by
    filter_upwards [hne_nhds] with s hs
    have hΓs : HasDerivAt Γ (deriv Γ (projParamR b s)) (projParamR b s) :=
      (hΓ (projParamR b s) (mem_univ _)).differentiableAt.hasDerivAt
    exact (hΓs.scomp s (hφ_der s hs)).deriv
  have hinv_der : HasDerivAt (fun s : ℝ => ((1 - b * s) ^ 2)⁻¹) (2 * b) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (1 - b * s) ^ 2) (-(2 * b)) 0 := by
      have hlin : HasDerivAt (fun s : ℝ => 1 - b * s) (-b) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id' (0 : ℝ)).const_mul b)
      have hp := hlin.fun_pow 2
      convert hp using 1; ring
    have h2 := h1.fun_inv (by norm_num : (1 - b * (0 : ℝ)) ^ 2 ≠ 0)
    convert h2 using 1; ring
  have h0_eq : projParamR b 0 = 0 := by simp [projParamR]
  have hΓ'_der : HasDerivAt (fun s => deriv Γ (projParamR b s)) (deriv (deriv Γ) 0) 0 := by
    have hΓ' : HasDerivAt (deriv Γ) (deriv (deriv Γ) 0) (projParamR b 0) := by
      rw [h0_eq]; exact (hΓ 0 (mem_univ _)).deriv.differentiableAt.hasDerivAt
    have hφ0 : HasDerivAt (projParamR b) 1 0 := by simpa using hφ_der 0 (by norm_num)
    have h := hΓ'.scomp 0 hφ0
    rw [one_smul] at h
    exact h
  have hprod_der := hinv_der.fun_smul hΓ'_der
  have h2_eq : iteratedDeriv 2 (fun s => Γ (projParamR b s)) 0 =
      deriv (deriv Γ) 0 + (2 * b) • deriv Γ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hder1_ev.deriv_eq, hprod_der.deriv]
    simp [h0_eq]
  have hcomp_d2 : deriv (deriv Γ) 0 =
      (iteratedDeriv 2 (fun s => (Γ s).1) 0, iteratedDeriv 2 (fun s => (Γ s).2) 0) := by
    have h1 : deriv Γ = fun s => (deriv (fun u => (Γ u).1) s, deriv (fun u => (Γ u).2) s) := by
      funext s
      have hd := (hΓ s (mem_univ _)).differentiableAt.hasDerivAt
      exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd)).unique hd |>.symm ▸
        Prod.ext (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).deriv).symm
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).deriv).symm
    have hΓ1_d : DifferentiableAt ℝ (deriv (fun u => (Γ u).1)) 0 :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (hΓ 0 (mem_univ _))).deriv.differentiableAt
    have hΓ2_d : DifferentiableAt ℝ (deriv (fun u => (Γ u).2)) 0 :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (hΓ 0 (mem_univ _))).deriv.differentiableAt
    rw [h1, (hΓ1_d.hasDerivAt.prodMk hΓ2_d.hasDerivAt).deriv, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2_eq, hcomp_d2]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- A compact piece on which all lifted source/target coordinates, jets, holomorphic disk bounds,
`R09` linear test, `calC` degree-`≤ 4` identity, and past-bin bounds hold uniformly. -/
structure GoodCompactPiece {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F) where
  K : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)
  K_compact : IsCompact K
  i₁ : Fin L₁.schedule.period
  o₁ : Bool
  k₁ : Fin 4
  i₂ : Fin L₂.schedule.period
  B_max : ℝ
  r_0 : ℝ
  r_1 : ℝ
  L_γ₁ : ℝ
  L_G₁ : ℝ
  L_γ₂ : ℝ
  L_G₂ : ℝ
  η_y : ℝ
  χ_p1 : ℝ
  χ_p2 : ℝ
  K_p : ℝ
  hBmax : 0 ≤ B_max
  hr0_pos : 0 < r_0
  hr0_half : r_0 ≤ 1 / 2
  h4Br0 : 4 * (B_max + 1) * r_0 ≤ 1
  hr1_pos : 0 < r_1
  hr1_lt : r_1 < r_0 / 4
  hLγ₁ : 0 ≤ L_γ₁
  hLG₁ : 0 ≤ L_G₁
  hLγ₂ : 0 ≤ L_γ₂
  hLG₂ : 0 ≤ L_G₂
  hηy_pos : 0 < η_y
  hχp1 : 0 < χ_p1
  hχp2 : 0 < χ_p2
  hKp : 1 ≤ K_p
  z₁ : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ × ℝ
  z₂ : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ × ℝ
  E₁ : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ × ℝ
  Y₁ : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ × ℝ
  b₁ : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ
  w2₂_0 : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ × ℝ
  z₁_cont : ContinuousOn z₁ K
  z₂_cont : ContinuousOn z₂ K
  E₁_cont : ContinuousOn E₁ K
  Y₁_cont : ContinuousOn Y₁ K
  b₁_cont : ContinuousOn b₁ K
  w2₂_0_cont : ContinuousOn w2₂_0 K
  γ₁_C : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℂ → ℂ × ℂ
  G₁_C : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℂ → ℂ
  γ₂_C : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℂ → ℂ × ℂ
  G₂_C : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℂ → ℂ
  mem_spec : ∀ x ∈ K,
    x.1.1.1 = i₁ ∧ x.1.2 = o₁ ∧
    labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
    x.2.2.2.2.1 = i₂.val ∧
    radianLiftProj (z₁ x) = x.1.1.2 ∧
    radianLiftProj (z₂ x) = x.2.2.2.2.2.1 ∧
    |b₁ x| ≤ B_max ∧
    projCoord k₁ (Y₁ x) = 1 ∧
    (B_orth L₁.multiplier).det * det2 (E₁ x) (Y₁ x) = 1 ∧
    (B_orth L₂.multiplier).det * det2 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 = 1 ∧
    (∃ χ₁_x, IsScheduleRegular L₁.scale L₁.schedule (i₁, x.1.1.2) (E₁ x) (Y₁ x) χ₁_x) ∧
    (∃ χ₂_x, IsScheduleRegular L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1) x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 χ₂_x) ∧
    DifferentiableOn ℂ (γ₁_C x) (ball (0 : ℂ) r_0) ∧
    DifferentiableOn ℂ (G₁_C x) (ball (0 : ℂ) r_0) ∧
    DifferentiableOn ℂ (γ₂_C x) (ball (0 : ℂ) r_0) ∧
    DifferentiableOn ℂ (G₂_C x) (ball (0 : ℂ) r_0)
  source_lip : ∀ x ∈ K, ∀ x' ∈ K, ∀ ζ ∈ ball (0 : ℂ) r_0,
    ‖γ₁_C x' ζ - γ₁_C x ζ‖ ≤ L_γ₁ * norm2 (z₁ x' - z₁ x) ∧
    ‖G₁_C x' ζ - G₁_C x ζ‖ ≤ L_G₁ * norm2 (z₁ x' - z₁ x)
  target_lip : ∀ x ∈ K, ∀ x' ∈ K, ∀ Δ_s > 0,
    norm2 (z₂ x' - z₂ x) + norm2 (x'.2.2.2.2.2.2.2 - x.2.2.2.2.2.2.2) +
      norm2 ((2 : ℝ) • (w2₂_0 x' + b₁ x' • x'.2.2.2.2.2.2.2) -
             (2 : ℝ) • (w2₂_0 x + b₁ x • x.2.2.2.2.2.2.2)) ≤ Δ_s →
    ∀ ζ ∈ ball (0 : ℂ) r_0,
      ‖γ₂_C x' ζ - γ₂_C x ζ‖ ≤ L_γ₂ * Δ_s ∧
      ‖G₂_C x' ζ - G₂_C x ζ‖ ≤ L_G₂ * Δ_s
  curve_spec : ∀ x ∈ K,
    ∀ (C₁ : CanonicalStableCurve L₁.scale L₁.schedule i₁.val (z₁ x) (E₁ x) (Y₁ x) (B_orth L₁.multiplier).det)
      (C₂ : CanonicalStableCurve L₂.scale L₂.schedule i₂.val (z₂ x) x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (B_orth L₂.multiplier).det),
      let w2₂_0_val : ℝ × ℝ := ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₂.Γ 0 s).1) 0,
        (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₂.Γ 0 s).2) 0)
      w2₂_0 x = w2₂_0_val ∧
      (∀ t : ℝ, deriv (C₂.Γ 0) t ≠ 0) ∧
      (∀ s ∈ Ioo (-r_0) r_0,
        γ₁_C x (s : ℂ) = toC2 (C₁.Γ 0 (projParamR (b₁ x) s)) ∧
        G₁_C x (s : ℂ) = (((1 - b₁ x * s) ^ 4 * curveShearSeries (B_orth L₁.multiplier) C₁ (projParamR (b₁ x) s) : ℝ) : ℂ) ∧
        γ₂_C x (s : ℂ) = toC2 (C₂.Γ 0 (projParamR (b₁ x) s)) ∧
        G₂_C x (s : ℂ) = (((1 - b₁ x * s) ^ 4 * curveShearSeries (B_orth L₂.multiplier) C₂ (projParamR (b₁ x) s) : ℝ) : ℂ)) ∧
      (∀ (a₁ b₁_t : ℝ) (S : Set ℝ) (V : ℝ → ℝ × ℝ) (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        a₁ < b₁_t → MeasurableSet S → S ⊆ Ioo a₁ b₁_t → 0 < volume S →
        AnalyticOnNhd ℝ V (Ioo a₁ b₁_t) →
        (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => J t i j) (Ioo a₁ b₁_t)) →
        (∀ᵐ t ∂(volume.restrict S),
          ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
            (B_orth L₂.multiplier).det * det2 E_t (deriv (C₂.Γ 0) t) = 1 ∧
            IsScheduleRegular L₂.scale L₂.schedule (i₂, radianLiftProj (C₂.Γ 0 t)) E_t (deriv (C₂.Γ 0) t) χ_t ∧
            scheduleSignedSecant L₂.scale L₂.schedule i₂.val (C₂.Γ 0 t) E_t (V t) 0 =
              det2 E_t (matApp (J t) E_t)) →
        ∀ t ∈ Ioo a₁ b₁_t, V t = (0, 0) ∧ J t 0 1 = 0 ∧ J t 1 0 = 0 ∧ J t 0 0 = J t 1 1) ∧
      (∀ s ∈ Ioo (-r_1) r_1,
        η_y ≤ norm2 (deriv (fun u => C₁.Γ 0 (projParamR (b₁ x) u)) s) ∧
        η_y ≤ norm2 (deriv (fun u => C₂.Γ 0 (projParamR (b₁ x) u)) s)) ∧
      ∃ (Q : Polynomial ℝ) (A : Set ℝ),
        Q.natDegree ≤ 4 ∧ MeasurableSet A ∧ A ⊆ Ioo (-r_1) r_1 ∧
        volume (Ioo (-r_1) r_1 \ A) ≤ ENNReal.ofReal (r_1 / 15) ∧
        ∀ s ∈ A,
          let γ : ℝ → ℝ × ℝ := fun u => C₁.Γ 0 (projParamR (b₁ x) u)
          let η : ℝ → ℝ × ℝ := fun u => C₂.Γ 0 (projParamR (b₁ x) u)
          ∃ (e₁ e₂ : ℝ × ℝ) (χ₁_s χ₂_s : ℝ),
            L₁.multiplier * det2 e₁ (deriv γ s) = 1 ∧
            L₂.multiplier * det2 e₂ (deriv η s) = 1 ∧
            IsScheduleRegular L₁.scale L₁.schedule (i₁, radianLiftProj (γ s)) e₁ (deriv γ s) χ₁_s ∧
            IsScheduleRegular L₂.scale L₂.schedule (i₂, radianLiftProj (η s)) e₂ (deriv η s) χ₂_s ∧
            (∀ l : ℕ, norm2 (scheduleVecPast L₁.scale L₁.schedule i₁.val (γ s) e₁ l) ≤
              K_p * Real.exp (-(999 / 1000) * χ_p1 * (l : ℝ))) ∧
            (∀ l : ℕ, norm2 (scheduleVecPast L₁.scale L₁.schedule i₁.val (γ s) (deriv γ s) l) ≤
              K_p * Real.exp ((1001 / 1000) * χ_p1 * (l : ℝ))) ∧
            (∀ l : ℕ, norm2 (scheduleVecPast L₂.scale L₂.schedule i₂.val (η s) e₂ l) ≤
              K_p * Real.exp (-(999 / 1000) * χ_p2 * (l : ℝ))) ∧
            (∀ l : ℕ, norm2 (scheduleVecPast L₂.scale L₂.schedule i₂.val (η s) (deriv η s) l) ≤
              K_p * Real.exp ((1001 / 1000) * χ_p2 * (l : ℝ))) ∧
            (L₂.multiplier * det2 (frameComp (B_orth L₂.multiplier) (deriv η s)) e₂ +
              (1 - b₁ x * s) ^ 4 * curveShearSeries (B_orth L₂.multiplier) C₂ (projParamR (b₁ x) s)) -
            (L₁.multiplier * det2 (frameComp (B_orth L₁.multiplier) (deriv γ s)) e₁ +
              (1 - b₁ x * s) ^ 4 * curveShearSeries (B_orth L₁.multiplier) C₁ (projParamR (b₁ x) s)) =
              Q.eval s

/-- Target projective 2-jet distance `|Δw| + |Δη'(0)| + |Δη''(0)|` on `GoodCompactPiece`. -/
def projJetDist {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    (P : GoodCompactPiece C)
    (x x' : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) : ℝ :=
  norm2 (P.z₂ x' - P.z₂ x) +
  norm2 (x'.2.2.2.2.2.2.2 - x.2.2.2.2.2.2.2) +
  norm2 ((2 : ℝ) • (P.w2₂_0 x' + P.b₁ x' • x'.2.2.2.2.2.2.2) -
         (2 : ℝ) • (P.w2₂_0 x + P.b₁ x • x.2.2.2.2.2.2.2))

lemma projJetDist_nonneg {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    (P : GoodCompactPiece C) (x x' : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :
    0 ≤ projJetDist P x x' :=
  add_nonneg (add_nonneg (norm2_nonneg_r11 _) (norm2_nonneg_r11 _)) (norm2_nonneg_r11 _)

/-- Helper: real-axis `deriv` of `re2 ∘ F ∘ ofReal` equals `re2 (deriv F s)` on `ball 0 r`. -/
private lemma deriv_re2_ofReal_eq {F : ℂ → ℂ × ℂ} {r s : ℝ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) r)) (hs : |s| < r) :
    deriv (fun u : ℝ => re2 (F (u : ℂ))) s = re2 (deriv F (s : ℂ)) := by
  have hs_mem : (s : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hs
  have hdF : HasDerivAt F (deriv F (s : ℂ)) (s : ℂ) :=
    (hF.differentiableAt (isOpen_ball.mem_nhds hs_mem)).hasDerivAt
  have hd_real : HasDerivAt (fun u : ℝ => F (u : ℂ)) (deriv F (s : ℂ)) s := by
    have h1 := (hdF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
    change HasDerivAt (fun u : ℝ => F (u : ℂ)) _ s at h1
    simpa [ContinuousLinearMap.smulRight_apply] using h1
  have hd1 : HasDerivAt (fun u : ℝ => (F (u : ℂ)).1.re) ((deriv F (s : ℂ)).1.re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).comp_hasDerivAt s hd_real)
  have hd2 : HasDerivAt (fun u : ℝ => (F (u : ℂ)).2.re) ((deriv F (s : ℂ)).2.re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt).comp_hasDerivAt s hd_real)
  exact (hd1.prodMk hd2).deriv

/-- Helper: Cauchy uniform convergence of `0, 1, 2`-th derivatives on `closedBall 0 r₁` from
uniform convergence on `ball 0 r₂` (`0 < r₁ < r₂`). -/
private lemma tendsto_derivs_of_uniform_ball {F_seq : ℕ → ℂ → ℂ × ℂ} {F_lim : ℂ → ℂ × ℂ}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hF_diff : ∀ n, DifferentiableOn ℂ (F_seq n) (ball (0 : ℂ) r₂))
    (hFl_diff : DifferentiableOn ℂ F_lim (ball (0 : ℂ) r₂))
    (hunif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ ζ ∈ ball (0 : ℂ) r₂, ‖F_seq n ζ - F_lim ζ‖ ≤ ε)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) r₁) :
    Tendsto (fun n => F_seq n ζ) atTop (𝓝 (F_lim ζ)) ∧
    Tendsto (fun n => deriv (F_seq n) ζ) atTop (𝓝 (deriv F_lim ζ)) ∧
    Tendsto (fun n => deriv (deriv (F_seq n)) ζ) atTop (𝓝 (deriv (deriv F_lim) ζ)) := by
  let δ : ℝ := (r₂ - r₁) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hr₁₂)
  have hsub : ball (0 : ℂ) (r₁ + δ) ⊆ ball (0 : ℂ) r₂ := ball_subset_ball (by dsimp [δ]; linarith)
  have hζ_ball : ζ ∈ ball (0 : ℂ) r₂ := by
    have : ‖ζ‖ ≤ r₁ := by simpa [mem_closedBall, dist_zero_right] using hζ
    rw [mem_ball, dist_zero_right]; linarith
  have h0 : Tendsto (fun n => F_seq n ζ) atTop (𝓝 (F_lim ζ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
    exact ⟨N, fun n hn => by rw [dist_eq_norm]; linarith [hN n hn ζ hζ_ball]⟩
  have h12 : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      ‖deriv (F_seq n) ζ - deriv F_lim ζ‖ < ε ∧
      ‖deriv (deriv (F_seq n)) ζ - deriv (deriv F_lim) ζ‖ < ε := by
    intro ε hε
    let M_c : ℝ := (10 / δ) + (10 / δ) ^ 2 + 1
    have hMc_pos : 0 < M_c := by dsimp [M_c]; positivity
    obtain ⟨N, hN⟩ := hunif (ε / (2 * M_c)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hc := cauchy_deriv_shifted_le hr₁.le hδ_pos (by positivity)
      ((hF_diff n).sub hFl_diff |>.mono hsub)
      (fun w hw => hN n hn w (hsub hw)) hζ
    have hd1 : deriv (F_seq n - F_lim) ζ = deriv (F_seq n) ζ - deriv F_lim ζ :=
      (((hF_diff n).differentiableAt (isOpen_ball.mem_nhds hζ_ball)).hasDerivAt.sub
        ((hFl_diff.differentiableAt (isOpen_ball.mem_nhds hζ_ball)).hasDerivAt)).deriv
    have hd2 : deriv (deriv (F_seq n - F_lim)) ζ = deriv (deriv (F_seq n)) ζ - deriv (deriv F_lim) ζ := by
      have hev : deriv (F_seq n - F_lim) =ᶠ[𝓝 ζ] fun w => deriv (F_seq n) w - deriv F_lim w := by
        filter_upwards [isOpen_ball.mem_nhds hζ_ball] with w hw
        exact (((hF_diff n).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.sub
          ((hFl_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)).deriv
      rw [hev.deriv_eq]
      exact ((((hF_diff n).deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hζ_ball)).hasDerivAt.sub
        (((hFl_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hζ_ball)).hasDerivAt)).deriv
    rw [hd1, hd2] at hc
    have h1_lt : (10 / δ) * (ε / (2 * M_c)) < ε := by
      have : 10 / δ < 2 * M_c := by dsimp [M_c]; nlinarith [sq_nonneg (10 / δ)]
      calc (10 / δ) * (ε / (2 * M_c)) = ((10 / δ) / (2 * M_c)) * ε := by ring
        _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr this) hε
        _ = ε := one_mul ε
    have h2_lt : (10 / δ) ^ 2 * (ε / (2 * M_c)) < ε := by
      have : (10 / δ) ^ 2 < 2 * M_c := by dsimp [M_c]; nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 10) hδ_pos.le]
      calc (10 / δ) ^ 2 * (ε / (2 * M_c)) = ((10 / δ) ^ 2 / (2 * M_c)) * ε := by ring
        _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr this) hε
        _ = ε := one_mul ε
    exact ⟨lt_of_le_of_lt hc.1 h1_lt, lt_of_le_of_lt hc.2 h2_lt⟩
  refine ⟨h0, Metric.tendsto_atTop.mpr fun ε hε => ?_, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  · obtain ⟨N, hN⟩ := h12 ε hε
    exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact (hN n hn).1⟩
  · obtain ⟨N, hN⟩ := h12 ε hε
    exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact (hN n hn).2⟩

/-- Helper: every real polynomial is real-analytic on any set. -/
private lemma poly_analyticOnNhd (Q : Polynomial ℝ) (S : Set ℝ) :
    AnalyticOnNhd ℝ (fun s : ℝ => Q.eval s) S := by
  have heq : (fun s : ℝ => Q.eval s) = fun s : ℝ => ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * s ^ k :=
    funext fun s => Q.eval_eq_sum_range s
  rw [heq]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ => analyticOnNhd_const.mul (analyticOnNhd_id.pow k)

/-- Helper: `norm2 (f k - v) → 0` implies `f k → v`. -/
private lemma tendsto_of_norm2_sub_zero {f : ℕ → ℝ × ℝ} {v : ℝ × ℝ}
    (hf : Tendsto (fun k => norm2 (f k - v)) atTop (𝓝 0)) : Tendsto f atTop (𝓝 v) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf ε hε
  refine ⟨N, fun k hk => ?_⟩
  have hlt : norm2 (f k - v) < ε := by
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm2_nonneg_r11 _)] using hN k hk
  have hd : dist (f k) v ≤ norm2 (f k - v) := by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨?_, ?_⟩ <;> rw [norm2, ← Real.sqrt_sq_eq_abs] <;>
      exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg ((f k).1 - v.1), sq_nonneg ((f k).2 - v.2)])
  exact lt_of_le_of_lt hd hlt

/-- Helper: isolated pointwise derivation of the linearized signed-secant identity from two moving
regular sequences, avoiding local-context bloat inside the main contradiction proof. -/
private lemma pointwise_secant_relation_of_limits
    {A₂ a₂ χ_p2 K_p : ℝ} {d₂ : SineSchedule} {i₂ : ℕ}
    (hA₂ : 0 < A₂) (ha₂ : a₂ ≠ 0) (hχp2 : 0 < χ_p2) (hKp : 1 ≤ K_p)
    {z₂_k z₂'_k y₂_k y₂'_k e₂_k e₂'_k : ℕ → ℝ × ℝ} {ρ_k : ℕ → ℝ}
    {z₂_lim y₂_lim e₂_lim V_s V'_s : ℝ × ℝ} {h_s : ℝ}
    (hy₂_ne : y₂_lim ≠ 0)
    (hbr_k : ∀ k, a₂ * det2 (e₂_k k) (y₂_k k) = 1)
    (hbr'_k : ∀ k, a₂ * det2 (e₂'_k k) (y₂'_k k) = 1)
    (he_k_bd : ∀ k l, norm2 (scheduleVecPast A₂ d₂ i₂ (z₂_k k) (e₂_k k) l) ≤
      K_p * Real.exp (-(999 / 1000) * χ_p2 * (l : ℝ)))
    (hy_k_bd : ∀ k l, norm2 (scheduleVecPast A₂ d₂ i₂ (z₂_k k) (y₂_k k) l) ≤
      K_p * Real.exp ((1001 / 1000) * χ_p2 * (l : ℝ)))
    (he'_k_bd : ∀ k l, norm2 (scheduleVecPast A₂ d₂ i₂ (z₂'_k k) (e₂'_k k) l) ≤
      K_p * Real.exp (-(999 / 1000) * χ_p2 * (l : ℝ)))
    (hz_lim : Tendsto z₂_k atTop (𝓝 z₂_lim)) (hz'_lim : Tendsto z₂'_k atTop (𝓝 z₂_lim))
    (hy_lim : Tendsto y₂_k atTop (𝓝 y₂_lim)) (hy'_lim : Tendsto y₂'_k atTop (𝓝 y₂_lim))
    (he_lim : Tendsto e₂_k atTop (𝓝 e₂_lim)) (he'_lim : Tendsto e₂'_k atTop (𝓝 e₂_lim))
    (hρ_ne : ∀ k, ρ_k k ≠ 0)
    (hV_q : Tendsto (fun k => (ρ_k k)⁻¹ • (z₂'_k k - z₂_k k)) atTop (𝓝 V_s))
    (hVp_q : Tendsto (fun k => (ρ_k k)⁻¹ • (y₂'_k k - y₂_k k)) atTop (𝓝 V'_s))
    (hc_q : Tendsto (fun k => (ρ_k k)⁻¹ *
      (a₂ * det2 (frameComp (B_orth a₂) (y₂'_k k)) (e₂'_k k) -
       a₂ * det2 (frameComp (B_orth a₂) (y₂_k k)) (e₂_k k))) atTop (𝓝 h_s)) :
    scheduleSignedSecant A₂ d₂ i₂ z₂_lim e₂_lim V_s 0 =
      det2 e₂_lim (frameCompDotExpr a₂ y₂_lim V'_s + h_s • y₂_lim +
        (a₂ * det2 (frameComp (B_orth a₂) y₂_lim) e₂_lim) • V'_s) := by
  have hLHS_lim := past_secant_tendsto_two_moving hA₂ ha₂ hχp2 hKp
    hbr_k he_k_bd hy_k_bd he'_k_bd hz_lim hz'_lim he_lim he'_lim hρ_ne hV_q
  have hD_q := tendsto_frameComp_diff_quot_two_moving ha₂ hy₂_ne hy_lim hy'_lim hρ_ne hVp_q
  let c₂_k : ℕ → ℝ := fun k => a₂ * det2 (frameComp (B_orth a₂) (y₂_k k)) (e₂_k k)
  let c₂'_k : ℕ → ℝ := fun k => a₂ * det2 (frameComp (B_orth a₂) (y₂'_k k)) (e₂'_k k)
  let c₂_lim : ℝ := a₂ * det2 (frameComp (B_orth a₂) y₂_lim) e₂_lim
  have hc₂_k_lim : Tendsto c₂_k atTop (𝓝 c₂_lim) := by
    have hD_lim : Tendsto (fun k => frameComp (B_orth a₂) (y₂_k k)) atTop (𝓝 (frameComp (B_orth a₂) y₂_lim)) := by
      have hnsq_pos : 0 < normSq2 y₂_lim := by
        unfold normSq2; by_contra hle; push Not at hle
        exact hy₂_ne (Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg y₂_lim.1, sq_nonneg y₂_lim.2]))
          (sq_eq_zero_iff.mp (by linarith [sq_nonneg y₂_lim.1, sq_nonneg y₂_lim.2])))
      have hcont_D : ContinuousAt (frameComp (B_orth a₂)) y₂_lim := by
        have h1 : ContinuousAt (fun y : ℝ × ℝ => (a₂ * normSq2 y)⁻¹ • (y.2, -y.1)) y₂_lim :=
          (((continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousAt).inv₀
            (mul_ne_zero ha₂ hnsq_pos.ne')).smul (continuous_snd.prodMk continuous_fst.neg).continuousAt
        exact h1.congr (Eventually.of_forall fun y => (frameComp_B_orth ha₂ y).symm)
      exact hcont_D.tendsto.comp hy_lim
    have hdet_c : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => a₂ * det2 p.1 p.2) :=
      continuous_const.mul (((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_snd)).sub
        ((continuous_snd.comp continuous_fst).mul (continuous_fst.comp continuous_snd)))
    exact hdet_c.continuousAt.tendsto.comp (hD_lim.prodMk_nhds he_lim)
  have hE_decomp : ∀ (y e : ℝ × ℝ), a₂ * det2 e y = 1 →
      e = frameComp (B_orth a₂) y + (a₂ * det2 (frameComp (B_orth a₂) y) e) • y := by
    intro y e hbr_e
    have hy_ne : y ≠ 0 := fun h0 => by rw [h0] at hbr_e; simp [det2] at hbr_e
    have hnsq_ne : normSq2 y ≠ 0 := by
      intro h0; unfold normSq2 at h0
      exact hy_ne (Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg y.1, sq_nonneg y.2]))
        (sq_eq_zero_iff.mp (by linarith [sq_nonneg y.1, sq_nonneg y.2])))
    rw [frameComp_B_orth ha₂]
    dsimp only [det2] at hbr_e
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2, Prod.smul_snd]
      field_simp [ha₂, hnsq_ne]; unfold normSq2
      linear_combination y.2 * hbr_e
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, det2, Prod.smul_fst]
      field_simp [ha₂, hnsq_ne]; unfold normSq2
      linear_combination -y.1 * hbr_e
  have he₂_q : Tendsto (fun k => (ρ_k k)⁻¹ • (e₂'_k k - e₂_k k)) atTop
      (𝓝 (frameCompDotExpr a₂ y₂_lim V'_s + h_s • y₂_lim + c₂_lim • V'_s)) := by
    have hsum := (hD_q.add (hc_q.smul hy'_lim)).add (hc₂_k_lim.smul hVp_q)
    refine hsum.congr fun k => ?_
    conv_rhs => rw [hE_decomp (y₂'_k k) (e₂'_k k) (hbr'_k k), hE_decomp (y₂_k k) (e₂_k k) (hbr_k k)]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, c₂_k] <;> ring
  have hRHS_lim : Tendsto (fun k => det2 (e₂_k k) (e₂'_k k) / ρ_k k) atTop
      (𝓝 (det2 e₂_lim (frameCompDotExpr a₂ y₂_lim V'_s + h_s • y₂_lim + c₂_lim • V'_s))) := by
    have hdet_c : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => det2 p.1 p.2) :=
      ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_snd)).sub
        ((continuous_snd.comp continuous_fst).mul (continuous_fst.comp continuous_snd))
    refine (hdet_c.continuousAt.tendsto.comp (he_lim.prodMk_nhds he₂_q)).congr fun k => ?_
    dsimp only [Function.comp_apply, det2, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    field_simp [hρ_ne k]; ring
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-- Helper: transport `CanonicalStableCurve` along a determinant equality without changing `Γ`. -/
private def castCurveDet {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z E Y : ℝ × ℝ} {d₁ d₂ : ℝ}
    (h : d₁ = d₂) (C : CanonicalStableCurve A d i₀ z E Y d₁) :
    CanonicalStableCurve A d i₀ z E Y d₂ := h ▸ C

private lemma castCurveDet_Γ {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z E Y : ℝ × ℝ} {d₁ d₂ : ℝ}
    (h : d₁ = d₂) (C : CanonicalStableCurve A d i₀ z E Y d₁) :
    (castCurveDet h C).Γ = C.Γ := by subst h; rfl

/-- Main Stage 2c1 contradiction theorem: on any `P : GoodCompactPiece C`, there exist `δ₀ > 0`
and `C_lip ≥ 0` such that `projJetDist P x x' ≤ C_lip * norm2 (P.z₁ x' - P.z₁ x)` whenever
`x, x' ∈ P.K` and `projJetDist P x x' < δ₀`. -/
theorem exists_jetLip_on_goodCompactPiece {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    (P : GoodCompactPiece C) :
    ∃ (δ₀ C_lip : ℝ), 0 < δ₀ ∧ 0 ≤ C_lip ∧
      ∀ x ∈ P.K, ∀ x' ∈ P.K,
        projJetDist P x x' < δ₀ → projJetDist P x x' ≤ C_lip * norm2 (P.z₁ x' - P.z₁ x) := by
  by_contra hno
  push Not at hno
  -- Step 1: Extract contradiction sequence `(x_n, x'_n)` with `0 < ρ_n < 1/(n+1)` and `ρ_n > (n+1) * |Δz₁|`
  have hpair : ∀ n : ℕ, ∃ x ∈ P.K, ∃ x' ∈ P.K,
      projJetDist P x x' < ((n : ℝ) + 1)⁻¹ ∧
      ((n : ℝ) + 1) * norm2 (P.z₁ x' - P.z₁ x) < projJetDist P x x' := fun n =>
    hno ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1) (by positivity) (by positivity)
  choose x0 hx0_mem x0' hx0'_mem hρ0_lt hΔz0_lt using hpair
  -- Step 2: Compactness subsequence `x_n → x_lim ∈ P.K`, `x'_n → x'_lim ∈ P.K`
  obtain ⟨x_lim, hx_lim_mem, φ₁, hφ₁_mono, hφ₁_lim⟩ := P.K_compact.tendsto_subseq hx0_mem
  obtain ⟨x'_lim, hx'_lim_mem, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
    P.K_compact.tendsto_subseq (fun n => hx0'_mem (φ₁ n))
  let φ₁₂ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ₁₂_mono : StrictMono φ₁₂ := hφ₁_mono.comp hφ₂_mono
  let x_s : ℕ → _ := fun n => x0 (φ₁₂ n)
  let x'_s : ℕ → _ := fun n => x0' (φ₁₂ n)
  let ρ_s : ℕ → ℝ := fun n => projJetDist P (x_s n) (x'_s n)
  have hx_s_mem : ∀ n, x_s n ∈ P.K := fun n => hx0_mem (φ₁₂ n)
  have hx'_s_mem : ∀ n, x'_s n ∈ P.K := fun n => hx0'_mem (φ₁₂ n)
  have hx_s_lim : Tendsto x_s atTop (𝓝 x_lim) := hφ₁_lim.comp hφ₂_mono.tendsto_atTop
  have hx'_s_lim : Tendsto x'_s atTop (𝓝 x'_lim) := hφ₂_lim
  have hρ_pos : ∀ n, 0 < ρ_s n := fun n =>
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm2_nonneg_r11 _)) (hΔz0_lt (φ₁₂ n))
  have hρ_lim : Tendsto ρ_s atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hρ_pos n).le) (fun n => (hρ0_lt (φ₁₂ n)).le) ?_
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
    exact h1.comp hφ₁₂_mono.tendsto_atTop
  have hΔz_div_lim : Tendsto (fun n => norm2 (P.z₁ (x'_s n) - P.z₁ (x_s n)) / ρ_s n) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n => ((φ₁₂ n : ℝ) + 1)⁻¹)
      (fun n => div_nonneg (norm2_nonneg_r11 _) (hρ_pos n).le) (fun n => ?_) ?_
    · rw [div_le_iff₀ (hρ_pos n)]
      have h1 := (hΔz0_lt (φ₁₂ n)).le
      have hpos : (0 : ℝ) < (φ₁₂ n : ℝ) + 1 := by positivity
      calc norm2 (P.z₁ (x'_s n) - P.z₁ (x_s n))
          = ((φ₁₂ n : ℝ) + 1)⁻¹ * (((φ₁₂ n : ℝ) + 1) * norm2 (P.z₁ (x'_s n) - P.z₁ (x_s n))) := by
            field_simp [hpos.ne']
        _ ≤ ((φ₁₂ n : ℝ) + 1)⁻¹ * ρ_s n := mul_le_mul_of_nonneg_left h1 (by positivity)
    · exact ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop).comp
        hφ₁₂_mono.tendsto_atTop
  -- Step 3: Normalized target holomorphic sequences `(γ₂' - γ₂)/ρ` and `(G₂' - G₂)/ρ` -> Montel
  let r₂ : ℝ := P.r_0 / 2
  have hr₂_pos : 0 < r₂ := half_pos P.hr0_pos
  have hr₂_lt : r₂ < P.r_0 := half_lt_self P.hr0_pos
  have hr₁_lt_r₂ : P.r_1 < r₂ := by dsimp [r₂]; linarith only [P.hr1_lt, P.hr0_pos]
  let V_C_seq : ℕ → ℂ → ℂ × ℂ := fun n ζ => ((ρ_s n : ℂ)⁻¹) • (P.γ₂_C (x'_s n) ζ - P.γ₂_C (x_s n) ζ)
  let G₂_C_seq : ℕ → ℂ → ℂ := fun n ζ => ((ρ_s n : ℂ)⁻¹) * (P.G₂_C (x'_s n) ζ - P.G₂_C (x_s n) ζ)
  have hVC_diff : ∀ n, DifferentiableOn ℂ (V_C_seq n) (ball (0 : ℂ) P.r_0) := fun n =>
    (differentiableOn_const ((ρ_s n : ℂ)⁻¹)).smul
      ((P.mem_spec (x'_s n) (hx'_s_mem n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.fun_sub
        (P.mem_spec (x_s n) (hx_s_mem n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hVC_bd : ∀ n, ∀ ζ ∈ ball (0 : ℂ) P.r_0, ‖V_C_seq n ζ‖ ≤ P.L_γ₂ := fun n ζ hζ => by
    dsimp only [V_C_seq]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
    have hl := (P.target_lip (x_s n) (hx_s_mem n) (x'_s n) (hx'_s_mem n) (ρ_s n) (hρ_pos n) le_rfl ζ hζ).1
    exact (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr (hρ_pos n).le)).trans_eq
      (by field_simp [(hρ_pos n).ne'])
  have hG₂C_diff : ∀ n, DifferentiableOn ℂ (G₂_C_seq n) (ball (0 : ℂ) P.r_0) := fun n =>
    (differentiableOn_const ((ρ_s n : ℂ)⁻¹)).mul
      ((P.mem_spec (x'_s n) (hx'_s_mem n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.fun_sub
        (P.mem_spec (x_s n) (hx_s_mem n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hG₂C_bd : ∀ n, ∀ ζ ∈ ball (0 : ℂ) P.r_0, ‖G₂_C_seq n ζ‖ ≤ P.L_G₂ := fun n ζ hζ => by
    dsimp only [G₂_C_seq]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
    have hl := (P.target_lip (x_s n) (hx_s_mem n) (x'_s n) (hx'_s_mem n) (ρ_s n) (hρ_pos n) le_rfl ζ hζ).2
    exact (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr (hρ_pos n).le)).trans_eq
      (by field_simp [(hρ_pos n).ne'])
  obtain ⟨ψ₁, V_C_lim, hψ₁_mono, hVCl_diff_34, _, hVCl_unif_ev⟩ :=
    holo_normal_family_subseq_C2 P.hr0_pos P.hLγ₂ V_C_seq hVC_diff hVC_bd
  have hVCl_diff : DifferentiableOn ℂ V_C_lim (ball (0 : ℂ) r₂) :=
    hVCl_diff_34.mono (ball_subset_ball (by dsimp [r₂]; linarith only [P.hr0_pos]))
  have hVCl_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ζ ∈ ball (0 : ℂ) r₂,
      ‖V_C_seq (ψ₁ n) ζ - V_C_lim ζ‖ < ε := fun ε hε => by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hVCl_unif_ev ε hε)
    exact ⟨N, fun n hn ζ hζ => hN n hn ζ (ball_subset_closedBall hζ)⟩
  obtain ⟨ψ₂, G₂_C_lim, hψ₂_mono, hG₂Cl_diff_34, _, hG₂Cl_unif_ev⟩ :=
    holo_normal_family_subseq_C P.hr0_pos P.hLG₂
      (fun n => G₂_C_seq (ψ₁ n)) (fun n => hG₂C_diff (ψ₁ n)) (fun n => hG₂C_bd (ψ₁ n))
  have hG₂Cl_diff : DifferentiableOn ℂ G₂_C_lim (ball (0 : ℂ) r₂) :=
    hG₂Cl_diff_34.mono (ball_subset_ball (by dsimp [r₂]; linarith only [P.hr0_pos]))
  have hG₂Cl_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ζ ∈ ball (0 : ℂ) r₂,
      ‖G₂_C_seq (ψ₁ (ψ₂ n)) ζ - G₂_C_lim ζ‖ < ε := fun ε hε => by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hG₂Cl_unif_ev ε hε)
    exact ⟨N, fun n hn ζ hζ => hN n hn ζ (ball_subset_closedBall hζ)⟩
  let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hψ_mono : StrictMono ψ := hψ₁_mono.comp hψ₂_mono
  -- Step 4: Canonical curves at every `x ∈ P.K` and polynomial compactness on `A_n`
  have hC_ex : ∀ x ∈ P.K,
      ∃ (C₁ : CanonicalStableCurve L₁.scale L₁.schedule P.i₁.val (P.z₁ x) (P.E₁ x) (P.Y₁ x)
          (B_orth L₁.multiplier).det)
        (C₂ : CanonicalStableCurve L₂.scale L₂.schedule P.i₂.val (P.z₂ x)
          x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (B_orth L₂.multiplier).det), True := fun x hx => by
    have hm := P.mem_spec x hx
    obtain ⟨χ₁_x, hreg₁⟩ := hm.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨χ₂_x, hreg₂⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨mkCanonicalCurve (z := (P.i₁, x.1.1.2)) L₁.scale_pos (by rw [det_B_orth]; exact L₁.multiplier_ne_zero)
        hm.2.2.2.2.1 hreg₁ hm.2.2.2.2.2.2.2.2.1,
      mkCanonicalCurve (z := (P.i₂, x.2.2.2.2.2.1)) L₂.scale_pos (by rw [det_B_orth]; exact L₂.multiplier_ne_zero)
        hm.2.2.2.2.2.1 hreg₂ hm.2.2.2.2.2.2.2.2.2.1, trivial⟩
  let C₁_of : ∀ x, x ∈ P.K → CanonicalStableCurve L₁.scale L₁.schedule P.i₁.val
      (P.z₁ x) (P.E₁ x) (P.Y₁ x) (B_orth L₁.multiplier).det := fun x hx => (hC_ex x hx).choose
  let C₂_of : ∀ x, x ∈ P.K → CanonicalStableCurve L₂.scale L₂.schedule P.i₂.val
      (P.z₂ x) x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (B_orth L₂.multiplier).det := fun x hx => (hC_ex x hx).choose_spec.choose
  let C₁_lim := C₁_of x_lim hx_lim_mem
  let C₂_lim := C₂_of x_lim hx_lim_mem
  have hspec_all := fun x hx => P.curve_spec x hx (C₁_of x hx) (C₂_of x hx)
  let Q_of : ∀ x, x ∈ P.K → Polynomial ℝ := fun x hx => (hspec_all x hx).2.2.2.2.2.choose
  let A_of : ∀ x, x ∈ P.K → Set ℝ := fun x hx => (hspec_all x hx).2.2.2.2.2.choose_spec.choose
  have hQA_spec : ∀ x hx, (Q_of x hx).natDegree ≤ 4 ∧ MeasurableSet (A_of x hx) ∧
      A_of x hx ⊆ Ioo (-P.r_1) P.r_1 ∧
      volume (Ioo (-P.r_1) P.r_1 \ A_of x hx) ≤ ENNReal.ofReal (P.r_1 / 15) ∧
      ∀ s ∈ A_of x hx,
        let γ : ℝ → ℝ × ℝ := fun u => (C₁_of x hx).Γ 0 (projParamR (P.b₁ x) u)
        let η : ℝ → ℝ × ℝ := fun u => (C₂_of x hx).Γ 0 (projParamR (P.b₁ x) u)
        ∃ (e₁ e₂ : ℝ × ℝ) (χ₁_s χ₂_s : ℝ),
          L₁.multiplier * det2 e₁ (deriv γ s) = 1 ∧
          L₂.multiplier * det2 e₂ (deriv η s) = 1 ∧
          IsScheduleRegular L₁.scale L₁.schedule (P.i₁, radianLiftProj (γ s)) e₁ (deriv γ s) χ₁_s ∧
          IsScheduleRegular L₂.scale L₂.schedule (P.i₂, radianLiftProj (η s)) e₂ (deriv η s) χ₂_s ∧
          (∀ l : ℕ, norm2 (scheduleVecPast L₁.scale L₁.schedule P.i₁.val (γ s) e₁ l) ≤
            P.K_p * Real.exp (-(999 / 1000) * P.χ_p1 * (l : ℝ))) ∧
          (∀ l : ℕ, norm2 (scheduleVecPast L₁.scale L₁.schedule P.i₁.val (γ s) (deriv γ s) l) ≤
            P.K_p * Real.exp ((1001 / 1000) * P.χ_p1 * (l : ℝ))) ∧
          (∀ l : ℕ, norm2 (scheduleVecPast L₂.scale L₂.schedule P.i₂.val (η s) e₂ l) ≤
            P.K_p * Real.exp (-(999 / 1000) * P.χ_p2 * (l : ℝ))) ∧
          (∀ l : ℕ, norm2 (scheduleVecPast L₂.scale L₂.schedule P.i₂.val (η s) (deriv η s) l) ≤
            P.K_p * Real.exp ((1001 / 1000) * P.χ_p2 * (l : ℝ))) ∧
          (L₂.multiplier * det2 (frameComp (B_orth L₂.multiplier) (deriv η s)) e₂ +
            (1 - P.b₁ x * s) ^ 4 * curveShearSeries (B_orth L₂.multiplier) (C₂_of x hx) (projParamR (P.b₁ x) s)) -
          (L₁.multiplier * det2 (frameComp (B_orth L₁.multiplier) (deriv γ s)) e₁ +
            (1 - P.b₁ x * s) ^ 4 * curveShearSeries (B_orth L₁.multiplier) (C₁_of x hx) (projParamR (P.b₁ x) s)) =
            (Q_of x hx).eval s := fun x hx => (hspec_all x hx).2.2.2.2.2.choose_spec.choose_spec
  -- Uniform derivative Lipschitz on `Ioo (-r_1) r_1` via Cauchy from `ball 0 r_0`
  have hδ_r1 : 0 < P.r_0 - P.r_1 := by linarith only [P.hr1_lt, P.hr0_pos]
  let C_der : ℝ := 20 / (P.r_0 - P.r_1)
  have hCder_nn : 0 ≤ C_der := by dsimp [C_der]; positivity
  have hγ_real_eq : ∀ x hx, ∀ s ∈ Ioo (-P.r_0) P.r_0,
      (C₁_of x hx).Γ 0 (projParamR (P.b₁ x) s) = re2 (P.γ₁_C x (s : ℂ)) ∧
      (C₂_of x hx).Γ 0 (projParamR (P.b₁ x) s) = re2 (P.γ₂_C x (s : ℂ)) := fun x hx s hs => by
    have h := (hspec_all x hx).2.2.1 s hs
    exact ⟨by rw [h.1, re2_toC2], by rw [h.2.2.1, re2_toC2]⟩
  have hγ_deriv_eq : ∀ x hx, ∀ s ∈ Ioo (-P.r_1) P.r_1,
      deriv (fun u => (C₁_of x hx).Γ 0 (projParamR (P.b₁ x) u)) s = re2 (deriv (P.γ₁_C x) (s : ℂ)) ∧
      deriv (fun u => (C₂_of x hx).Γ 0 (projParamR (P.b₁ x) u)) s = re2 (deriv (P.γ₂_C x) (s : ℂ)) := by
    intro x hx s hs
    have hs_abs : |s| < P.r_0 := by
      have : |s| < P.r_1 := abs_lt.mpr hs; linarith only [this, P.hr1_lt, P.hr0_pos]
    have hev1 : (fun u => (C₁_of x hx).Γ 0 (projParamR (P.b₁ x) u)) =ᶠ[𝓝 s] fun u => re2 (P.γ₁_C x (u : ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hs_abs)] with u hu; exact (hγ_real_eq x hx u hu).1
    have hev2 : (fun u => (C₂_of x hx).Γ 0 (projParamR (P.b₁ x) u)) =ᶠ[𝓝 s] fun u => re2 (P.γ₂_C x (u : ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hs_abs)] with u hu; exact (hγ_real_eq x hx u hu).2
    rw [hev1.deriv_eq, hev2.deriv_eq]
    exact ⟨deriv_re2_ofReal_eq (P.mem_spec x hx).2.2.2.2.2.2.2.2.2.2.2.2.1 hs_abs,
      deriv_re2_ofReal_eq (P.mem_spec x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs_abs⟩
  have hre2_le : ∀ w : ℂ × ℂ, norm2 (re2 w) ≤ 2 * ‖w‖ := fun w => by
    have h1 : |w.1.re| ≤ ‖w‖ := (Complex.abs_re_le_norm w.1).trans (le_max_left _ _)
    have h2 : |w.2.re| ≤ ‖w‖ := (Complex.abs_re_le_norm w.2).trans (le_max_right _ _)
    rw [norm2, show 2 * ‖w‖ = Real.sqrt ((2 * ‖w‖) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_; dsimp [re2, normSq2]
    have hs1 : w.1.re ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs w.1.re]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : w.2.re ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs w.2.re]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith only [hs1, hs2, sq_nonneg ‖w‖]
  have hγ_pos_vel_lip : ∀ x hx x' hx', ∀ s ∈ Ioo (-P.r_1) P.r_1,
      norm2 ((C₁_of x' hx').Γ 0 (projParamR (P.b₁ x') s) - (C₁_of x hx).Γ 0 (projParamR (P.b₁ x) s)) ≤
        (2 * P.L_γ₁) * norm2 (P.z₁ x' - P.z₁ x) ∧
      norm2 (deriv (fun u => (C₁_of x' hx').Γ 0 (projParamR (P.b₁ x') u)) s -
        deriv (fun u => (C₁_of x hx).Γ 0 (projParamR (P.b₁ x) u)) s) ≤
        (C_der * P.L_γ₁) * norm2 (P.z₁ x' - P.z₁ x) ∧
      ∀ Δ_s > 0, projJetDist P x x' ≤ Δ_s →
        norm2 ((C₂_of x' hx').Γ 0 (projParamR (P.b₁ x') s) - (C₂_of x hx).Γ 0 (projParamR (P.b₁ x) s)) ≤
          (2 * P.L_γ₂) * Δ_s ∧
        norm2 (deriv (fun u => (C₂_of x' hx').Γ 0 (projParamR (P.b₁ x') u)) s -
          deriv (fun u => (C₂_of x hx).Γ 0 (projParamR (P.b₁ x) u)) s) ≤
          (C_der * P.L_γ₂) * Δ_s := by
    intro x hx x' hx' s hs
    have hs_r0 : s ∈ Ioo (-P.r_0) P.r_0 := ⟨by linarith [hs.1, P.hr1_lt, P.hr0_pos], by linarith [hs.2, P.hr1_lt, P.hr0_pos]⟩
    have hs_ball : (s : ℂ) ∈ ball (0 : ℂ) P.r_0 := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hs_r0
    have hs_cb : (s : ℂ) ∈ closedBall (0 : ℂ) P.r_1 := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.mpr hs).le
    have hre_sub : ∀ u v : ℂ × ℂ, re2 u - re2 v = re2 (u - v) := fun u v => by ext <;> simp [re2]
    have hadd_r : P.r_1 + (P.r_0 - P.r_1) = P.r_0 := by ring
    refine ⟨?_, ?_, fun Δ_s hΔ_pos hΔ_le => ⟨?_, ?_⟩⟩
    · rw [(hγ_real_eq x' hx' s hs_r0).1, (hγ_real_eq x hx s hs_r0).1, hre_sub]
      exact (hre2_le _).trans ((mul_le_mul_of_nonneg_left
        (P.source_lip x hx x' hx' (s : ℂ) hs_ball).1 zero_le_two).trans_eq (by ring))
    · rw [(hγ_deriv_eq x' hx' s hs).1, (hγ_deriv_eq x hx s hs).1, hre_sub]
      have hdiff1 : DifferentiableOn ℂ (P.γ₁_C x' - P.γ₁_C x) (ball (0 : ℂ) (P.r_1 + (P.r_0 - P.r_1))) := by
        rw [hadd_r]
        exact (P.mem_spec x' hx').2.2.2.2.2.2.2.2.2.2.2.2.1.sub (P.mem_spec x hx).2.2.2.2.2.2.2.2.2.2.2.2.1
      have hc := (cauchy_deriv_shifted_le P.hr1_pos.le hδ_r1 (mul_nonneg P.hLγ₁ (norm2_nonneg_r11 _))
        hdiff1 (fun w hw => (P.source_lip x hx x' hx' w (by rwa [hadd_r] at hw)).1) hs_cb).1
      have hd_eq : deriv (P.γ₁_C x' - P.γ₁_C x) (s : ℂ) = deriv (P.γ₁_C x') (s : ℂ) - deriv (P.γ₁_C x) (s : ℂ) :=
        (((P.mem_spec x' hx').2.2.2.2.2.2.2.2.2.2.2.2.1.differentiableAt (isOpen_ball.mem_nhds hs_ball)).hasDerivAt.sub
          ((P.mem_spec x hx).2.2.2.2.2.2.2.2.2.2.2.2.1.differentiableAt (isOpen_ball.mem_nhds hs_ball)).hasDerivAt).deriv
      rw [hd_eq] at hc
      exact (hre2_le _).trans ((mul_le_mul_of_nonneg_left hc zero_le_two).trans_eq (by dsimp [C_der]; ring))
    · rw [(hγ_real_eq x' hx' s hs_r0).2, (hγ_real_eq x hx s hs_r0).2, hre_sub]
      exact (hre2_le _).trans ((mul_le_mul_of_nonneg_left
        (P.target_lip x hx x' hx' Δ_s hΔ_pos hΔ_le (s : ℂ) hs_ball).1 zero_le_two).trans_eq (by ring))
    · rw [(hγ_deriv_eq x' hx' s hs).2, (hγ_deriv_eq x hx s hs).2, hre_sub]
      have hdiff2 : DifferentiableOn ℂ (P.γ₂_C x' - P.γ₂_C x) (ball (0 : ℂ) (P.r_1 + (P.r_0 - P.r_1))) := by
        rw [hadd_r]
        exact (P.mem_spec x' hx').2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.sub (P.mem_spec x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hc := (cauchy_deriv_shifted_le P.hr1_pos.le hδ_r1 (mul_nonneg P.hLγ₂ hΔ_pos.le)
        hdiff2 (fun w hw => (P.target_lip x hx x' hx' Δ_s hΔ_pos hΔ_le w (by rwa [hadd_r] at hw)).1) hs_cb).1
      have hd_eq : deriv (P.γ₂_C x' - P.γ₂_C x) (s : ℂ) = deriv (P.γ₂_C x') (s : ℂ) - deriv (P.γ₂_C x) (s : ℂ) :=
        (((P.mem_spec x' hx').2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.differentiableAt (isOpen_ball.mem_nhds hs_ball)).hasDerivAt.sub
          ((P.mem_spec x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.differentiableAt (isOpen_ball.mem_nhds hs_ball)).hasDerivAt).deriv
      rw [hd_eq] at hc
      exact (hre2_le _).trans ((mul_le_mul_of_nonneg_left hc zero_le_two).trans_eq (by dsimp [C_der]; ring))
  -- Past-bin Lipschitz constants for `c₁, c₂`
  obtain ⟨C_p1, hCp1_pos, hlip1⟩ := past_e_and_c_lip (A := L₁.scale) (a := L₁.multiplier)
    (d := L₁.schedule) (i₀ := P.i₁.val) L₁.scale_pos L₁.multiplier_ne_zero P.hχp1 P.hKp P.hηy_pos
  obtain ⟨C_p2, hCp2_pos, hlip2⟩ := past_e_and_c_lip (A := L₂.scale) (a := L₂.multiplier)
    (d := L₂.schedule) (i₀ := P.i₂.val) L₂.scale_pos L₂.multiplier_ne_zero P.hχp2 P.hKp P.hηy_pos
  -- Step 5: Polynomial compactness for `ΔQ_n := (Q(x'_n) - Q(x_n)) / ρ_n` on `A_n`
  let A_int : ℕ → Set ℝ := fun n =>
    A_of (x_s (ψ n)) (hx_s_mem (ψ n)) ∩ A_of (x'_s (ψ n)) (hx'_s_mem (ψ n)) ∩ A_of x_lim hx_lim_mem
  have hAint_meas : ∀ n, MeasurableSet (A_int n) := fun n =>
    ((hQA_spec (x_s (ψ n)) (hx_s_mem (ψ n))).2.1.inter (hQA_spec (x'_s (ψ n)) (hx'_s_mem (ψ n))).2.1).inter
      (hQA_spec x_lim hx_lim_mem).2.1
  have hAint_sub : ∀ n, A_int n ⊆ Ioo (-P.r_1) P.r_1 := fun n _ hs => (hQA_spec x_lim hx_lim_mem).2.2.1 hs.2
  have hAint_comp : ∀ n, volume (Ioo (-P.r_1) P.r_1 \ A_int n) ≤ ENNReal.ofReal (P.r_1 / 5) := fun n => by
    have hsub : Ioo (-P.r_1) P.r_1 \ A_int n ⊆
        (Ioo (-P.r_1) P.r_1 \ A_of (x_s (ψ n)) (hx_s_mem (ψ n))) ∪
        (Ioo (-P.r_1) P.r_1 \ A_of (x'_s (ψ n)) (hx'_s_mem (ψ n))) ∪
        (Ioo (-P.r_1) P.r_1 \ A_of x_lim hx_lim_mem) := by
      intro s ⟨hsI, hsN⟩; by_contra hnot; simp only [mem_union, Set.mem_sdiff, not_or] at hnot
      exact hsN ⟨⟨by by_contra h; exact hnot.1.1 ⟨hsI, h⟩, by by_contra h; exact hnot.1.2 ⟨hsI, h⟩⟩,
        by by_contra h; exact hnot.2 ⟨hsI, h⟩⟩
    have hr1_15_nn : 0 ≤ P.r_1 / 15 := div_nonneg P.hr1_pos.le (by norm_num)
    calc volume (Ioo (-P.r_1) P.r_1 \ A_int n)
        ≤ volume (Ioo (-P.r_1) P.r_1 \ A_of (x_s (ψ n)) (hx_s_mem (ψ n))) +
          volume (Ioo (-P.r_1) P.r_1 \ A_of (x'_s (ψ n)) (hx'_s_mem (ψ n))) +
          volume (Ioo (-P.r_1) P.r_1 \ A_of x_lim hx_lim_mem) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ ENNReal.ofReal (P.r_1 / 15) + ENNReal.ofReal (P.r_1 / 15) + ENNReal.ofReal (P.r_1 / 15) :=
          add_le_add (add_le_add (hQA_spec (x_s (ψ n)) (hx_s_mem (ψ n))).2.2.2.1
            (hQA_spec (x'_s (ψ n)) (hx'_s_mem (ψ n))).2.2.2.1) (hQA_spec x_lim hx_lim_mem).2.2.2.1
      _ = ENNReal.ofReal (P.r_1 / 5) := by
          rw [← ENNReal.ofReal_add hr1_15_nn hr1_15_nn,
            ← ENNReal.ofReal_add (add_nonneg hr1_15_nn hr1_15_nn) hr1_15_nn]; congr 1; ring
  let ΔQ_seq : ℕ → Polynomial ℝ := fun n =>
    Polynomial.C ((ρ_s (ψ n))⁻¹) * (Q_of (x'_s (ψ n)) (hx'_s_mem (ψ n)) - Q_of (x_s (ψ n)) (hx_s_mem (ψ n)))
  have hΔQ_deg : ∀ n, (ΔQ_seq n).natDegree ≤ 4 := fun n =>
    Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_C, zero_add]
      exact Polynomial.natDegree_sub_le_of_le (hQA_spec (x'_s (ψ n)) (hx'_s_mem (ψ n))).1
        (hQA_spec (x_s (ψ n)) (hx_s_mem (ψ n))).1)
  let M_Q : ℝ := C_p2 * (2 * P.L_γ₂ + C_der * P.L_γ₂) + P.L_G₂ +
    C_p1 * (2 * P.L_γ₁ + C_der * P.L_γ₁) + P.L_G₁
  have hMQ_nn : 0 ≤ M_Q := by
    have hL1 := P.hLγ₁; have hL2 := P.hLγ₂; have hG1 := P.hLG₁; have hG2 := P.hLG₂
    dsimp [M_Q]; positivity
  have hΔQ_bd : ∀ n, ∀ s ∈ A_int n, |(ΔQ_seq n).eval s| ≤ M_Q := by
    intro n s hs
    have hs_I := hAint_sub n hs
    have hs_r0 : s ∈ Ioo (-P.r_0) P.r_0 :=
      ⟨by linarith [hs_I.1, P.hr1_lt, P.hr0_pos], by linarith [hs_I.2, P.hr1_lt, P.hr0_pos]⟩
    have hs_ball : (s : ℂ) ∈ ball (0 : ℂ) P.r_0 := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hs_r0
    obtain ⟨e₁, e₂, _, _, hbr₁, hbr₂, _, _, he₁, hy₁, he₂, hy₂, hcal⟩ :=
      (hQA_spec (x_s (ψ n)) (hx_s_mem (ψ n))).2.2.2.2 s hs.1.1
    obtain ⟨e₁', e₂', _, _, hbr₁', hbr₂', _, _, he₁', _, he₂', _, hcal'⟩ :=
      (hQA_spec (x'_s (ψ n)) (hx'_s_mem (ψ n))).2.2.2.2 s hs.1.2
    have hvel := (hspec_all (x_s (ψ n)) (hx_s_mem (ψ n))).2.2.2.2.1 s hs_I
    have hvel' := (hspec_all (x'_s (ψ n)) (hx'_s_mem (ψ n))).2.2.2.2.1 s hs_I
    have hlip_s := hγ_pos_vel_lip (x_s (ψ n)) (hx_s_mem (ψ n)) (x'_s (ψ n)) (hx'_s_mem (ψ n)) s hs_I
    have hΔz_le_ρ : norm2 (P.z₁ (x'_s (ψ n)) - P.z₁ (x_s (ψ n))) ≤ ρ_s (ψ n) := by
      have h1 := (hΔz0_lt (φ₁₂ (ψ n))).le
      have hge1 : (1 : ℝ) ≤ (φ₁₂ (ψ n) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (φ₁₂ (ψ n))]
      exact (le_mul_of_one_le_left (norm2_nonneg_r11 _) hge1).trans h1
    have hc1_d : |L₁.multiplier * det2 (frameComp (B_orth L₁.multiplier)
          (deriv (fun u => (C₁_of _ (hx'_s_mem (ψ n))).Γ 0 (projParamR (P.b₁ (x'_s (ψ n))) u)) s)) e₁' -
        L₁.multiplier * det2 (frameComp (B_orth L₁.multiplier)
          (deriv (fun u => (C₁_of _ (hx_s_mem (ψ n))).Γ 0 (projParamR (P.b₁ (x_s (ψ n))) u)) s)) e₁| ≤
        (C_p1 * (2 * P.L_γ₁ + C_der * P.L_γ₁)) * ρ_s (ψ n) := by
      have h1 := (hlip1 hbr₁ hbr₁' hvel.1 hvel'.1 he₁ hy₁ he₁').2.2
      have hL1 := P.hLγ₁
      exact h1.trans ((mul_le_mul_of_nonneg_left (add_le_add hlip_s.1 hlip_s.2.1) hCp1_pos.le).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hΔz_le_ρ (by positivity))))
    have hc2_d : |L₂.multiplier * det2 (frameComp (B_orth L₂.multiplier)
          (deriv (fun u => (C₂_of _ (hx'_s_mem (ψ n))).Γ 0 (projParamR (P.b₁ (x'_s (ψ n))) u)) s)) e₂' -
        L₂.multiplier * det2 (frameComp (B_orth L₂.multiplier)
          (deriv (fun u => (C₂_of _ (hx_s_mem (ψ n))).Γ 0 (projParamR (P.b₁ (x_s (ψ n))) u)) s)) e₂| ≤
        (C_p2 * (2 * P.L_γ₂ + C_der * P.L_γ₂)) * ρ_s (ψ n) := by
      have h1 := (hlip2 hbr₂ hbr₂' hvel.2 hvel'.2 he₂ hy₂ he₂').2.2
      have ht := hlip_s.2.2 (ρ_s (ψ n)) (hρ_pos (ψ n)) le_rfl
      exact h1.trans ((mul_le_mul_of_nonneg_left (add_le_add ht.1 ht.2) hCp2_pos.le).trans_eq (by ring))
    have hG1_d : |(1 - P.b₁ (x'_s (ψ n)) * s) ^ 4 * curveShearSeries (B_orth L₁.multiplier) (C₁_of _ (hx'_s_mem (ψ n))) (projParamR (P.b₁ (x'_s (ψ n))) s) -
        (1 - P.b₁ (x_s (ψ n)) * s) ^ 4 * curveShearSeries (B_orth L₁.multiplier) (C₁_of _ (hx_s_mem (ψ n))) (projParamR (P.b₁ (x_s (ψ n))) s)| ≤
        P.L_G₁ * ρ_s (ψ n) := by
      have heq1 := (hspec_all _ (hx_s_mem (ψ n))).2.2.1 s hs_r0 |>.2.1
      have heq1' := (hspec_all _ (hx'_s_mem (ψ n))).2.2.1 s hs_r0 |>.2.1
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← heq1', ← heq1]
      exact (P.source_lip _ (hx_s_mem (ψ n)) _ (hx'_s_mem (ψ n)) (s : ℂ) hs_ball).2.trans
        (mul_le_mul_of_nonneg_left hΔz_le_ρ P.hLG₁)
    have hG2_d : |(1 - P.b₁ (x'_s (ψ n)) * s) ^ 4 * curveShearSeries (B_orth L₂.multiplier) (C₂_of _ (hx'_s_mem (ψ n))) (projParamR (P.b₁ (x'_s (ψ n))) s) -
        (1 - P.b₁ (x_s (ψ n)) * s) ^ 4 * curveShearSeries (B_orth L₂.multiplier) (C₂_of _ (hx_s_mem (ψ n))) (projParamR (P.b₁ (x_s (ψ n))) s)| ≤
        P.L_G₂ * ρ_s (ψ n) := by
      have heq2 := (hspec_all _ (hx_s_mem (ψ n))).2.2.1 s hs_r0 |>.2.2.2
      have heq2' := (hspec_all _ (hx'_s_mem (ψ n))).2.2.1 s hs_r0 |>.2.2.2
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← heq2', ← heq2]
      exact (P.target_lip _ (hx_s_mem (ψ n)) _ (hx'_s_mem (ψ n)) (ρ_s (ψ n)) (hρ_pos (ψ n)) le_rfl (s : ℂ) hs_ball).2
    dsimp only [ΔQ_seq]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, abs_mul, abs_inv,
      abs_of_pos (hρ_pos (ψ n))]
    have htri : |(Q_of (x'_s (ψ n)) (hx'_s_mem (ψ n))).eval s -
        (Q_of (x_s (ψ n)) (hx_s_mem (ψ n))).eval s| ≤ M_Q * ρ_s (ψ n) := by
      rw [← hcal', ← hcal]
      have hre : ∀ a b c d a' b' c' d' : ℝ,
          ((a' + b') - (c' + d')) - ((a + b) - (c + d)) =
          ((a' - a) + (b' - b)) - ((c' - c) + (d' - d)) := fun _ _ _ _ _ _ _ _ => by ring
      rw [hre]
      have h1 := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hc2_d hG2_d))
        ((abs_add_le _ _).trans (add_le_add hc1_d hG1_d)))
      linarith only [h1]
    exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (hρ_pos (ψ n)).le)).trans_eq
      (by field_simp [(hρ_pos (ψ n)).ne'])
  obtain ⟨ψ₃, Q_lim, hψ₃_mono, _, hQ_lim⟩ :=
    poly4_subseq_of_large_subset_bound P.hr1_pos hMQ_nn hΔQ_deg hAint_sub hAint_comp hΔQ_bd
  let idx_f : ℕ → ℕ := ψ ∘ ψ₃
  have hidx_f_mono : StrictMono idx_f := hψ_mono.comp hψ₃_mono
  -- Step 6: Reverse Fatou positive-measure `S_proj := limsup A_int (ψ₃ n)`
  have hAint_vol : ∀ n, ENNReal.ofReal (P.r_1) ≤ volume (A_int (ψ₃ n)) := fun n => by
    have hcompl := hAint_comp (ψ₃ n)
    have hIoo : volume (Ioo (-P.r_1) P.r_1) = ENNReal.ofReal (2 * P.r_1) := by
      rw [Real.volume_Ioo]; congr 1; ring
    have hsplit : volume (A_int (ψ₃ n)) + volume (Ioo (-P.r_1) P.r_1 \ A_int (ψ₃ n)) =
        volume (Ioo (-P.r_1) P.r_1) := by
      rw [← measure_union disjoint_sdiff_self_right (measurableSet_Ioo.diff (hAint_meas (ψ₃ n))),
        union_sdiff_cancel (hAint_sub (ψ₃ n))]
    have hfin : volume (Ioo (-P.r_1) P.r_1 \ A_int (ψ₃ n)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcompl
    have hle : ENNReal.ofReal P.r_1 + ENNReal.ofReal (P.r_1 / 5) ≤ ENNReal.ofReal (2 * P.r_1) := by
      rw [← ENNReal.ofReal_add P.hr1_pos.le (div_nonneg P.hr1_pos.le (by norm_num))]
      exact ENNReal.ofReal_le_ofReal (by linarith only [P.hr1_pos])
    have h2 : ENNReal.ofReal P.r_1 + volume (Ioo (-P.r_1) P.r_1 \ A_int (ψ₃ n)) ≤
        volume (A_int (ψ₃ n)) + volume (Ioo (-P.r_1) P.r_1 \ A_int (ψ₃ n)) := by
      rw [hsplit, hIoo]; exact (add_le_add le_rfl hcompl).trans hle
    exact (ENNReal.add_le_add_iff_right hfin).mp h2
  obtain ⟨hS_meas, hS_sub, hS_ge⟩ := volume_limsup_ge_of_subset_Ioo
    (fun n => hAint_meas (ψ₃ n)) (fun n => hAint_sub (ψ₃ n)) hAint_vol
  let S_proj : Set ℝ := ⋂ N : ℕ, ⋃ (n : ℕ) (_ : N ≤ n), A_int (ψ₃ n)
  have hS_pos : 0 < volume S_proj := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr P.hr1_pos) hS_ge
  -- Step 7: Analytic `V_proj`, `h_lim` on `Ioo (-P.r_1) P.r_1` and pointwise relation on `S_proj`
  let V_proj : ℝ → ℝ × ℝ := fun s => re2 (V_C_lim (s : ℂ))
  let h_lim : ℝ → ℝ := fun s => Q_lim.eval s - (G₂_C_lim (s : ℂ)).re
  have hV_an : AnalyticOnNhd ℝ V_proj (Ioo (-P.r_1) P.r_1) :=
    (analyticOnNhd_real_of_holo_C2 hVCl_diff).mono
      (Ioo_subset_Ioo (by linarith only [hr₁_lt_r₂]) hr₁_lt_r₂.le)
  have hG₂_an : AnalyticOnNhd ℝ (fun s : ℝ => (G₂_C_lim (s : ℂ)).re) (Ioo (-P.r_1) P.r_1) :=
    (analyticOnNhd_real_of_holo_C hG₂Cl_diff).mono
      (Ioo_subset_Ioo (by linarith only [hr₁_lt_r₂]) hr₁_lt_r₂.le)
  have hh_an : AnalyticOnNhd ℝ h_lim (Ioo (-P.r_1) P.r_1) :=
    (poly_analyticOnNhd Q_lim _).sub hG₂_an
  -- Continuity of `projJetDist P x_lim (x_s n) → 0` and `projJetDist P x_lim (x'_s n) → 0`
  have hcont_dist : ContinuousOn (fun y => projJetDist P x_lim y) P.K := by
    have hn2 : Continuous norm2 := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    have hY₂_c : Continuous (fun y : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode => y.2.2.2.2.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
    have h1 := hn2.comp_continuousOn (P.z₂_cont.sub (continuousOn_const (c := P.z₂ x_lim)))
    have h2 := hn2.comp_continuousOn ((hY₂_c.continuousOn (s := P.K)).sub (continuousOn_const (c := x_lim.2.2.2.2.2.2.2)))
    have hjet : ContinuousOn (fun y => (2 : ℝ) • (P.w2₂_0 y + P.b₁ y • y.2.2.2.2.2.2.2)) P.K :=
      (continuousOn_const (c := (2 : ℝ))).smul (P.w2₂_0_cont.add (P.b₁_cont.smul (hY₂_c.continuousOn (s := P.K))))
    have h3 := hn2.comp_continuousOn (hjet.sub (continuousOn_const (c := (2 : ℝ) • (P.w2₂_0 x_lim + P.b₁ x_lim • x_lim.2.2.2.2.2.2.2))))
    exact (h1.add h2).add h3
  have hdist_x_lim : Tendsto (fun n => projJetDist P x_lim (x_s n)) atTop (𝓝 0) := by
    have h0 : projJetDist P x_lim x_lim = 0 := by
      simp [projJetDist, norm2, normSq2]
    have h := (hcont_dist x_lim hx_lim_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_s_lim (Eventually.of_forall hx_s_mem))
    rwa [h0] at h
  have hdist_x'_lim : Tendsto (fun n => projJetDist P x_lim (x'_s n)) atTop (𝓝 0) := by
    have htri : ∀ n, projJetDist P x_lim (x'_s n) ≤ projJetDist P x_lim (x_s n) + ρ_s n := fun n => by
      dsimp only [projJetDist, ρ_s]
      have t1 : norm2 (P.z₂ (x'_s n) - P.z₂ x_lim) ≤ norm2 (P.z₂ (x_s n) - P.z₂ x_lim) + norm2 (P.z₂ (x'_s n) - P.z₂ (x_s n)) := by
        rw [show P.z₂ (x'_s n) - P.z₂ x_lim = (P.z₂ (x_s n) - P.z₂ x_lim) + (P.z₂ (x'_s n) - P.z₂ (x_s n)) by abel]
        exact norm2_add_le _ _
      have t2 : norm2 ((x'_s n).2.2.2.2.2.2.2 - x_lim.2.2.2.2.2.2.2) ≤
          norm2 ((x_s n).2.2.2.2.2.2.2 - x_lim.2.2.2.2.2.2.2) + norm2 ((x'_s n).2.2.2.2.2.2.2 - (x_s n).2.2.2.2.2.2.2) := by
        rw [show (x'_s n).2.2.2.2.2.2.2 - x_lim.2.2.2.2.2.2.2 =
          ((x_s n).2.2.2.2.2.2.2 - x_lim.2.2.2.2.2.2.2) + ((x'_s n).2.2.2.2.2.2.2 - (x_s n).2.2.2.2.2.2.2) by abel]
        exact norm2_add_le _ _
      have t3 : norm2 ((2 : ℝ) • (P.w2₂_0 (x'_s n) + P.b₁ (x'_s n) • (x'_s n).2.2.2.2.2.2.2) -
            (2 : ℝ) • (P.w2₂_0 x_lim + P.b₁ x_lim • x_lim.2.2.2.2.2.2.2)) ≤
          norm2 ((2 : ℝ) • (P.w2₂_0 (x_s n) + P.b₁ (x_s n) • (x_s n).2.2.2.2.2.2.2) -
            (2 : ℝ) • (P.w2₂_0 x_lim + P.b₁ x_lim • x_lim.2.2.2.2.2.2.2)) +
          norm2 ((2 : ℝ) • (P.w2₂_0 (x'_s n) + P.b₁ (x'_s n) • (x'_s n).2.2.2.2.2.2.2) -
            (2 : ℝ) • (P.w2₂_0 (x_s n) + P.b₁ (x_s n) • (x_s n).2.2.2.2.2.2.2)) := by
        rw [show (2 : ℝ) • (P.w2₂_0 (x'_s n) + P.b₁ (x'_s n) • (x'_s n).2.2.2.2.2.2.2) -
              (2 : ℝ) • (P.w2₂_0 x_lim + P.b₁ x_lim • x_lim.2.2.2.2.2.2.2) =
            ((2 : ℝ) • (P.w2₂_0 (x_s n) + P.b₁ (x_s n) • (x_s n).2.2.2.2.2.2.2) -
              (2 : ℝ) • (P.w2₂_0 x_lim + P.b₁ x_lim • x_lim.2.2.2.2.2.2.2)) +
            ((2 : ℝ) • (P.w2₂_0 (x'_s n) + P.b₁ (x'_s n) • (x'_s n).2.2.2.2.2.2.2) -
              (2 : ℝ) • (P.w2₂_0 (x_s n) + P.b₁ (x_s n) • (x_s n).2.2.2.2.2.2.2)) by abel]
        exact norm2_add_le _ _
      linarith only [t1, t2, t3]
    exact squeeze_zero (fun n => projJetDist_nonneg P _ _) htri (by simpa only [add_zero] using hdist_x_lim.add hρ_lim)
  -- Pointwise linear relation on `S_proj`
  have hrel_S : ∀ᵐ s ∂(volume.restrict S_proj),
      let φ : ℝ → ℝ := fun u => u / (1 - P.b₁ x_lim * u)
      let η : ℝ → ℝ × ℝ := fun u => C₂_lim.Γ 0 (φ u)
      let Y_p : ℝ × ℝ := deriv η s
      let D_p : ℝ × ℝ := frameComp (B_orth L₂.multiplier) Y_p
      ∃ E_p : ℝ × ℝ, ∃ χ_s : ℝ,
        L₂.multiplier * det2 E_p Y_p = 1 ∧
        IsScheduleRegular L₂.scale L₂.schedule (P.i₂, radianLiftProj (η s)) E_p Y_p χ_s ∧
        scheduleSignedSecant L₂.scale L₂.schedule P.i₂.val (η s) E_p (V_proj s) 0 =
          det2 E_p (frameCompDotExpr L₂.multiplier Y_p (deriv V_proj s) +
            h_lim s • Y_p + (L₂.multiplier * det2 D_p E_p) • deriv V_proj s) := by
    rw [ae_restrict_iff' hS_meas]
    refine Eventually.of_forall fun s hsS => ?_
    have hs_I : s ∈ Ioo (-P.r_1) P.r_1 := hS_sub hsS
    have hs_r0 : s ∈ Ioo (-P.r_0) P.r_0 :=
      ⟨by linarith [hs_I.1, P.hr1_lt, P.hr0_pos], by linarith [hs_I.2, P.hr1_lt, P.hr0_pos]⟩
    have hs_ball_r0 : (s : ℂ) ∈ ball (0 : ℂ) P.r_0 := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hs_r0
    have hs_cb_r1 : (s : ℂ) ∈ closedBall (0 : ℂ) P.r_1 := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.mpr hs_I).le
    -- Extract strictly increasing subsequence `ν : ℕ → ℕ` with `s ∈ A_int (ψ₃ (ν k))`
    have hex_inf : ∀ N : ℕ, ∃ n ≥ N, s ∈ A_int (ψ₃ n) := fun N => by
      rcases mem_iUnion₂.mp (mem_iInter.mp hsS N) with ⟨n, hn, hsn⟩; exact ⟨n, hn, hsn⟩
    let ν : ℕ → ℕ := Nat.rec (hex_inf 0).choose fun k prev => (hex_inf (prev + 1)).choose
    have hν_mono : StrictMono ν := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_succ_le (hex_inf (ν k + 1)).choose_spec.1
    have hν_mem : ∀ k, s ∈ A_int (ψ₃ (ν k)) := fun k => by
      cases k with
      | zero => exact (hex_inf 0).choose_spec.2
      | succ k => exact (hex_inf (ν k + 1)).choose_spec.2
    -- Limit past data at `x_lim`
    obtain ⟨_, e₂_lim, _, χ₂_s, _, hbr₂_lim, _, hreg₂_lim, _, _, he₂_lim, hy₂_lim, _⟩ :=
      (hQA_spec x_lim hx_lim_mem).2.2.2.2 s (hν_mem 0).2
    refine ⟨e₂_lim, χ₂_s, hbr₂_lim, hreg₂_lim, ?_⟩
    -- Moving sequences along `m k := idx_f (ν k)`
    let m : ℕ → ℕ := fun k => idx_f (ν k)
    have hm_mono : StrictMono m := hidx_f_mono.comp hν_mono
    have hmk_data := fun k => (hQA_spec (x_s (m k)) (hx_s_mem (m k))).2.2.2.2 s (hν_mem k).1.1
    have hmk'_data := fun k => (hQA_spec (x'_s (m k)) (hx'_s_mem (m k))).2.2.2.2 s (hν_mem k).1.2
    let e₁_k : ℕ → ℝ × ℝ := fun k => (hmk_data k).choose
    let e₂_k : ℕ → ℝ × ℝ := fun k => (hmk_data k).choose_spec.choose
    let e₁'_k : ℕ → ℝ × ℝ := fun k => (hmk'_data k).choose
    let e₂'_k : ℕ → ℝ × ℝ := fun k => (hmk'_data k).choose_spec.choose
    have hmk_sp : ∀ k, L₁.multiplier * det2 (e₁_k k) _ = 1 ∧ L₂.multiplier * det2 (e₂_k k) _ = 1 ∧
        (∀ l, norm2 (scheduleVecPast L₁.scale L₁.schedule P.i₁.val _ (e₁_k k) l) ≤ P.K_p * Real.exp (-(999 / 1000) * P.χ_p1 * (l : ℝ))) ∧
        (∀ l, norm2 (scheduleVecPast L₁.scale L₁.schedule P.i₁.val _ _ l) ≤ P.K_p * Real.exp ((1001 / 1000) * P.χ_p1 * (l : ℝ))) ∧
        (∀ l, norm2 (scheduleVecPast L₂.scale L₂.schedule P.i₂.val _ (e₂_k k) l) ≤ P.K_p * Real.exp (-(999 / 1000) * P.χ_p2 * (l : ℝ))) ∧
        (∀ l, norm2 (scheduleVecPast L₂.scale L₂.schedule P.i₂.val _ _ l) ≤ P.K_p * Real.exp ((1001 / 1000) * P.χ_p2 * (l : ℝ))) ∧
        (L₂.multiplier * det2 (frameComp (B_orth L₂.multiplier) _) (e₂_k k) + _) -
        (L₁.multiplier * det2 (frameComp (B_orth L₁.multiplier) _) (e₁_k k) + _) = (Q_of _ (hx_s_mem (m k))).eval s := fun k => by
      obtain ⟨_, _, h1, h2, _, _, h3, h4, h5, h6, h7⟩ := (hmk_data k).choose_spec.choose_spec
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hmk'_sp : ∀ k, L₁.multiplier * det2 (e₁'_k k) _ = 1 ∧ L₂.multiplier * det2 (e₂'_k k) _ = 1 ∧
        (∀ l, norm2 (scheduleVecPast L₁.scale L₁.schedule P.i₁.val _ (e₁'_k k) l) ≤ P.K_p * Real.exp (-(999 / 1000) * P.χ_p1 * (l : ℝ))) ∧
        (∀ l, norm2 (scheduleVecPast L₂.scale L₂.schedule P.i₂.val _ (e₂'_k k) l) ≤ P.K_p * Real.exp (-(999 / 1000) * P.χ_p2 * (l : ℝ))) ∧
        (L₂.multiplier * det2 (frameComp (B_orth L₂.multiplier) _) (e₂'_k k) + _) -
        (L₁.multiplier * det2 (frameComp (B_orth L₁.multiplier) _) (e₁'_k k) + _) = (Q_of _ (hx'_s_mem (m k))).eval s := fun k => by
      obtain ⟨_, _, h1, h2, _, _, h3, _, h5, _, h7⟩ := (hmk'_data k).choose_spec.choose_spec
      exact ⟨h1, h2, h3, h5, h7⟩
    let z₂_k : ℕ → ℝ × ℝ := fun k => (C₂_of _ (hx_s_mem (m k))).Γ 0 (projParamR (P.b₁ (x_s (m k))) s)
    let z₂'_k : ℕ → ℝ × ℝ := fun k => (C₂_of _ (hx'_s_mem (m k))).Γ 0 (projParamR (P.b₁ (x'_s (m k))) s)
    let y₂_k : ℕ → ℝ × ℝ := fun k => deriv (fun u => (C₂_of _ (hx_s_mem (m k))).Γ 0 (projParamR (P.b₁ (x_s (m k))) u)) s
    let y₂'_k : ℕ → ℝ × ℝ := fun k => deriv (fun u => (C₂_of _ (hx'_s_mem (m k))).Γ 0 (projParamR (P.b₁ (x'_s (m k))) u)) s
    let z₂_lim : ℝ × ℝ := C₂_lim.Γ 0 (projParamR (P.b₁ x_lim) s)
    let y₂_lim : ℝ × ℝ := deriv (fun u => C₂_lim.Γ 0 (projParamR (P.b₁ x_lim) u)) s
    -- Convergence `z₂_k, z₂'_k → z₂_lim`, `y₂_k, y₂'_k → y₂_lim`, `e₂_k, e₂'_k → e₂_lim`
    have hinv_k : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop
    have hdist_mul_lim : ∀ {g : ℕ → ℝ}, Tendsto g atTop (𝓝 0) → ∀ c : ℝ,
        Tendsto (fun k => c * (g k + ((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := fun hg c => by
      have h1 := (hg.add hinv_k).const_mul c; rwa [add_zero, mul_zero] at h1
    have hlim_pos_vel : ∀ (u : ℕ → _) (hu : ∀ k, u k ∈ P.K),
        Tendsto (fun k => projJetDist P x_lim (u k)) atTop (𝓝 0) →
        Tendsto (fun k => (C₂_of _ (hu k)).Γ 0 (projParamR (P.b₁ (u k)) s)) atTop (𝓝 z₂_lim) ∧
        Tendsto (fun k => deriv (fun t => (C₂_of _ (hu k)).Γ 0 (projParamR (P.b₁ (u k)) t)) s) atTop (𝓝 y₂_lim) := by
      intro u hu hdu
      refine ⟨tendsto_of_norm2_sub_zero (squeeze_zero
          (g := fun k => (2 * P.L_γ₂) * (projJetDist P x_lim (u k) + ((k : ℝ) + 1)⁻¹))
          (fun _ => norm2_nonneg_r11 _) (fun k =>
            ((hγ_pos_vel_lip x_lim hx_lim_mem (u k) (hu k) s hs_I).2.2 _
              (add_pos_of_nonneg_of_pos (projJetDist_nonneg P _ _) (by positivity))
              (le_add_of_nonneg_right (by positivity))).1) (hdist_mul_lim hdu _)),
        tendsto_of_norm2_sub_zero (squeeze_zero
          (g := fun k => (C_der * P.L_γ₂) * (projJetDist P x_lim (u k) + ((k : ℝ) + 1)⁻¹))
          (fun _ => norm2_nonneg_r11 _) (fun k =>
            ((hγ_pos_vel_lip x_lim hx_lim_mem (u k) (hu k) s hs_I).2.2 _
              (add_pos_of_nonneg_of_pos (projJetDist_nonneg P _ _) (by positivity))
              (le_add_of_nonneg_right (by positivity))).2) (hdist_mul_lim hdu _))⟩
    obtain ⟨hz₂_k_lim, hy₂_k_lim⟩ := hlim_pos_vel (fun k => x_s (m k)) (fun k => hx_s_mem (m k))
      (hdist_x_lim.comp hm_mono.tendsto_atTop)
    obtain ⟨hz₂'_k_lim, hy₂'_k_lim⟩ := hlim_pos_vel (fun k => x'_s (m k)) (fun k => hx'_s_mem (m k))
      (hdist_x'_lim.comp hm_mono.tendsto_atTop)
    have hcont_n2 : Continuous norm2 := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    have hnorm0 : norm2 (0 : ℝ × ℝ) = 0 := by simp [norm2, normSq2]
    have hsub0 : ∀ {f : ℕ → ℝ × ℝ} {v : ℝ × ℝ}, Tendsto f atTop (𝓝 v) →
        Tendsto (fun k => norm2 (f k - v)) atTop (𝓝 0) := fun {f v} hf => by
      have h1 : Tendsto (fun k => f k - v) atTop (𝓝 0) := by simpa only [sub_self] using hf.sub_const v
      have h2 := (hcont_n2.tendsto 0).comp h1; rwa [hnorm0] at h2
    have he₂_k_lim : Tendsto e₂_k atTop (𝓝 e₂_lim) := by
      refine tendsto_of_norm2_sub_zero (squeeze_zero
        (g := fun k => C_p2 * (norm2 (z₂_k k - z₂_lim) + norm2 (y₂_k k - y₂_lim)))
        (fun _ => norm2_nonneg_r11 _) (fun k =>
          (hlip2 (z_x := z₂_lim) (z_x' := z₂_k k) (e_x := e₂_lim) (e_x' := e₂_k k)
            (y_x := y₂_lim) (y_x' := y₂_k k) hbr₂_lim (hmk_sp k).2.1
            ((hspec_all x_lim hx_lim_mem).2.2.2.2.1 s hs_I).2 ((hspec_all _ (hx_s_mem (m k))).2.2.2.2.1 s hs_I).2
            he₂_lim hy₂_lim (hmk_sp k).2.2.2.2.1).2.1) ?_)
      have h := ((hsub0 hz₂_k_lim).add (hsub0 hy₂_k_lim)).const_mul C_p2; rwa [add_zero, mul_zero] at h
    have he₂'_k_lim : Tendsto e₂'_k atTop (𝓝 e₂_lim) := by
      refine tendsto_of_norm2_sub_zero (squeeze_zero
        (g := fun k => C_p2 * (norm2 (z₂'_k k - z₂_lim) + norm2 (y₂'_k k - y₂_lim)))
        (fun _ => norm2_nonneg_r11 _) (fun k =>
          (hlip2 (z_x := z₂_lim) (z_x' := z₂'_k k) (e_x := e₂_lim) (e_x' := e₂'_k k)
            (y_x := y₂_lim) (y_x' := y₂'_k k) hbr₂_lim (hmk'_sp k).2.1
            ((hspec_all x_lim hx_lim_mem).2.2.2.2.1 s hs_I).2 ((hspec_all _ (hx'_s_mem (m k))).2.2.2.2.1 s hs_I).2
            he₂_lim hy₂_lim (hmk'_sp k).2.2.2.1).2.1) ?_)
      have h := ((hsub0 hz₂'_k_lim).add (hsub0 hy₂'_k_lim)).const_mul C_p2; rwa [add_zero, mul_zero] at h
    -- Difference quotient limits `(z₂'_k - z₂_k)/ρ → V_proj s` and `(y₂'_k - y₂_k)/ρ → deriv V_proj s`
    have hV_der_k := tendsto_derivs_of_uniform_ball P.hr1_pos hr₁_lt_r₂
      (fun k => (hVC_diff (m k)).mono (ball_subset_ball hr₂_lt.le)) hVCl_diff
      (fun ε hε => by
        obtain ⟨N, hN⟩ := hVCl_unif ε hε
        exact ⟨N, fun k hk ζ hζ => (hN (ψ₂ (ψ₃ (ν k))) (le_trans hk ((hψ₂_mono.comp (hψ₃_mono.comp hν_mono)).id_le k)) ζ hζ).le⟩)
      hs_cb_r1
    have hre2_cont : Continuous re2 :=
      (Complex.continuous_re.comp continuous_fst).prodMk (Complex.continuous_re.comp continuous_snd)
    have hV_q : Tendsto (fun k => (ρ_s (m k))⁻¹ • (z₂'_k k - z₂_k k)) atTop (𝓝 (V_proj s)) := by
      refine (hre2_cont.continuousAt.tendsto.comp hV_der_k.1).congr fun k => ?_
      dsimp only [Function.comp_apply, V_C_seq, z₂'_k, z₂_k]
      rw [(hγ_real_eq _ (hx'_s_mem (m k)) s hs_r0).2, (hγ_real_eq _ (hx_s_mem (m k)) s hs_r0).2]
      ext <;> simp [re2]
    have hVp_q : Tendsto (fun k => (ρ_s (m k))⁻¹ • (y₂'_k k - y₂_k k)) atTop (𝓝 (deriv V_proj s)) := by
      have hdV_eq : deriv V_proj s = re2 (deriv V_C_lim (s : ℂ)) :=
        deriv_re2_ofReal_eq hVCl_diff (lt_trans (abs_lt.mpr hs_I) hr₁_lt_r₂)
      rw [hdV_eq]
      refine (hre2_cont.continuousAt.tendsto.comp hV_der_k.2.1).congr fun k => ?_
      dsimp only [Function.comp_apply, y₂'_k, y₂_k]
      rw [(hγ_deriv_eq _ (hx'_s_mem (m k)) s hs_I).2, (hγ_deriv_eq _ (hx_s_mem (m k)) s hs_I).2]
      have hd_sc : deriv (V_C_seq (m k)) (s : ℂ) =
          ((ρ_s (m k) : ℂ)⁻¹) • (deriv (P.γ₂_C (x'_s (m k))) (s : ℂ) - deriv (P.γ₂_C (x_s (m k))) (s : ℂ)) := by
        have hd1 := ((P.mem_spec _ (hx'_s_mem (m k))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.differentiableAt
          (isOpen_ball.mem_nhds hs_ball_r0)).hasDerivAt
        have hd2 := ((P.mem_spec _ (hx_s_mem (m k))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.differentiableAt
          (isOpen_ball.mem_nhds hs_ball_r0)).hasDerivAt
        exact ((hd1.sub hd2).const_smul ((ρ_s (m k) : ℂ)⁻¹)).deriv
      rw [hd_sc]; ext <;> simp [re2]
    -- `(c₂'_k - c₂_k)/ρ → h_lim s` and invoke isolated helper `pointwise_secant_relation_of_limits`
    let c₂_k : ℕ → ℝ := fun k => L₂.multiplier * det2 (frameComp (B_orth L₂.multiplier) (y₂_k k)) (e₂_k k)
    let c₂'_k : ℕ → ℝ := fun k => L₂.multiplier * det2 (frameComp (B_orth L₂.multiplier) (y₂'_k k)) (e₂'_k k)
    have hc₁_q0 : Tendsto (fun k => (ρ_s (m k))⁻¹ *
        (L₁.multiplier * det2 (frameComp (B_orth L₁.multiplier)
          (deriv (fun u => (C₁_of _ (hx'_s_mem (m k))).Γ 0 (projParamR (P.b₁ (x'_s (m k))) u)) s)) (e₁'_k k) -
         L₁.multiplier * det2 (frameComp (B_orth L₁.multiplier)
          (deriv (fun u => (C₁_of _ (hx_s_mem (m k))).Γ 0 (projParamR (P.b₁ (x_s (m k))) u)) s)) (e₁_k k)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) (by
        have h := (hΔz_div_lim.comp hm_mono.tendsto_atTop).const_mul (C_p1 * (2 * P.L_γ₁ + C_der * P.L_γ₁))
        rwa [mul_zero] at h)
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hρ_pos (m k))]
      have hlip_s := hγ_pos_vel_lip (x_s (m k)) (hx_s_mem (m k)) (x'_s (m k)) (hx'_s_mem (m k)) s hs_I
      have h1 := (hlip1 (hmk_sp k).1 (hmk'_sp k).1
        ((hspec_all _ (hx_s_mem (m k))).2.2.2.2.1 s hs_I).1
        ((hspec_all _ (hx'_s_mem (m k))).2.2.2.2.1 s hs_I).1
        (hmk_sp k).2.2.1 (hmk_sp k).2.2.2.1 (hmk'_sp k).2.2.1).2.2
      exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
        (add_le_add hlip_s.1 hlip_s.2.1) hCp1_pos.le)) (inv_nonneg.mpr (hρ_pos (m k)).le)).trans_eq
        (by dsimp only [Function.comp_apply]; rw [div_eq_mul_inv]; ring)
    have hG₁_q0 : Tendsto (fun k => (ρ_s (m k))⁻¹ *
        ((1 - P.b₁ (x'_s (m k)) * s) ^ 4 * curveShearSeries (B_orth L₁.multiplier) (C₁_of _ (hx'_s_mem (m k))) (projParamR (P.b₁ (x'_s (m k))) s) -
         (1 - P.b₁ (x_s (m k)) * s) ^ 4 * curveShearSeries (B_orth L₁.multiplier) (C₁_of _ (hx_s_mem (m k))) (projParamR (P.b₁ (x_s (m k))) s)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) (by
        have h := (hΔz_div_lim.comp hm_mono.tendsto_atTop).const_mul P.L_G₁
        rwa [mul_zero] at h)
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hρ_pos (m k)), ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
        ← ((hspec_all _ (hx'_s_mem (m k))).2.2.1 s hs_r0).2.1, ← ((hspec_all _ (hx_s_mem (m k))).2.2.1 s hs_r0).2.1]
      exact (mul_le_mul_of_nonneg_left
        (P.source_lip _ (hx_s_mem (m k)) _ (hx'_s_mem (m k)) (s : ℂ) hs_ball_r0).2
        (inv_nonneg.mpr (hρ_pos (m k)).le)).trans_eq
        (by dsimp only [Function.comp_apply]; rw [div_eq_mul_inv]; ring)
    have hG₂_q : Tendsto (fun k => (ρ_s (m k))⁻¹ *
        ((1 - P.b₁ (x'_s (m k)) * s) ^ 4 * curveShearSeries (B_orth L₂.multiplier) (C₂_of _ (hx'_s_mem (m k))) (projParamR (P.b₁ (x'_s (m k))) s) -
         (1 - P.b₁ (x_s (m k)) * s) ^ 4 * curveShearSeries (B_orth L₂.multiplier) (C₂_of _ (hx_s_mem (m k))) (projParamR (P.b₁ (x_s (m k))) s)))
        atTop (𝓝 ((G₂_C_lim (s : ℂ)).re)) := by
      have hG₂_lim_s : Tendsto (fun k => G₂_C_seq (m k) (s : ℂ)) atTop (𝓝 (G₂_C_lim (s : ℂ))) := by
        refine Metric.tendsto_atTop.mpr fun ε hε => ?_
        obtain ⟨N, hN⟩ := hG₂Cl_unif (ε / 2) (half_pos hε)
        refine ⟨N, fun k hk => ?_⟩
        rw [dist_eq_norm]
        have hs_r2 : (s : ℂ) ∈ ball (0 : ℂ) r₂ := by
          rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
          exact lt_trans (abs_lt.mpr hs_I) hr₁_lt_r₂
        have hlt := hN (ψ₃ (ν k)) (le_trans hk ((hψ₃_mono.comp hν_mono).id_le k)) (s : ℂ) hs_r2
        exact lt_trans hlt (half_lt_self hε)
      refine (Complex.continuous_re.continuousAt.tendsto.comp hG₂_lim_s).congr fun k => ?_
      dsimp only [Function.comp_apply, G₂_C_seq]
      rw [((hspec_all _ (hx'_s_mem (m k))).2.2.1 s hs_r0).2.2.2, ((hspec_all _ (hx_s_mem (m k))).2.2.1 s hs_r0).2.2.2,
        ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hQ_q : Tendsto (fun k => (ΔQ_seq (ψ₃ (ν k))).eval s) atTop (𝓝 (Q_lim.eval s)) :=
      (hQ_lim s).comp hν_mono.tendsto_atTop
    have hc₂_q : Tendsto (fun k => (ρ_s (m k))⁻¹ * (c₂'_k k - c₂_k k)) atTop (𝓝 (h_lim s)) := by
      have hcomb := ((hQ_q.sub hG₂_q).add hc₁_q0).add hG₁_q0
      simp only [add_zero] at hcomb
      refine hcomb.congr fun k => ?_
      dsimp only [ΔQ_seq, c₂'_k, c₂_k, y₂'_k, y₂_k, m, idx_f, Function.comp_apply]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, ← (hmk'_sp k).2.2.2.2, ← (hmk_sp k).2.2.2.2.2.2]
      dsimp only [m, idx_f, Function.comp_apply]
      ring
    have hy₂_ne : y₂_lim ≠ 0 := fun h0 => by
      have := ((hspec_all x_lim hx_lim_mem).2.2.2.2.1 s hs_I).2
      rw [show deriv (fun u => C₂_lim.Γ 0 (projParamR (P.b₁ x_lim) u)) s = y₂_lim from rfl, h0] at this
      simp [norm2, normSq2] at this; linarith only [this, P.hηy_pos]
    exact pointwise_secant_relation_of_limits L₂.scale_pos L₂.multiplier_ne_zero P.hχp2 P.hKp hy₂_ne
      (fun k => (hmk_sp k).2.1) (fun k => (hmk'_sp k).2.1)
      (fun k => (hmk_sp k).2.2.2.2.1) (fun k => (hmk_sp k).2.2.2.2.2.1) (fun k => (hmk'_sp k).2.2.2.1)
      hz₂_k_lim hz₂'_k_lim hy₂_k_lim hy₂'_k_lim he₂_k_lim he₂'_k_lim
      (fun k => (hρ_pos (m k)).ne') hV_q hVp_q hc₂_q
  -- Step 8: Apply `contradict_fixed_scale_linear_test_2c` -> `V_proj ≡ 0` on `Ioo (-r_1) r_1`
  have hbr_r1 : |P.b₁ x_lim| * P.r_1 < 1 / 2 := by
    have hb1 : |P.b₁ x_lim| ≤ P.B_max + 1 := by linarith only [(P.mem_spec x_lim hx_lim_mem).2.2.2.2.2.2.1]
    have h1 := mul_le_mul_of_nonneg_right hb1 P.hr1_pos.le
    have h2 : (P.B_max + 1) * P.r_1 < (P.B_max + 1) * P.r_0 :=
      mul_lt_mul_of_pos_left (by linarith only [P.hr1_lt, P.hr0_pos]) (by linarith only [P.hBmax])
    linarith only [h1, h2, P.h4Br0]
  have hΓ_cast : (castCurveDet (det_B_orth L₂.multiplier) C₂_lim).Γ = C₂_lim.Γ :=
    castCurveDet_Γ (det_B_orth L₂.multiplier) C₂_lim
  have hV_zero := contradict_fixed_scale_linear_test_2c L₂.multiplier_ne_zero P.hr1_pos hbr_r1
    (castCurveDet (det_B_orth L₂.multiplier) C₂_lim)
    (by rw [hΓ_cast]; exact (hspec_all x_lim hx_lim_mem).2.1)
    (by rw [hΓ_cast]; exact (hspec_all x_lim hx_lim_mem).2.2.2.1)
    hV_an hh_an hS_meas hS_sub hS_pos (by rw [hΓ_cast]; exact hrel_S)
  -- Step 9: Contradict `norm2 (V_proj 0) + norm2 (V_proj' 0) + norm2 (V_proj'' 0) = 1`!
  have hV0_all := tendsto_derivs_of_uniform_ball P.hr1_pos hr₁_lt_r₂
    (fun k => (hVC_diff (ψ k)).mono (ball_subset_ball hr₂_lt.le)) hVCl_diff
    (fun ε hε => by
      obtain ⟨N, hN⟩ := hVCl_unif ε hε
      exact ⟨N, fun k hk ζ hζ => (hN (ψ₂ k) (le_trans hk (hψ₂_mono.id_le k)) ζ hζ).le⟩)
    (mem_closedBall_self P.hr1_pos.le)
  have hre2_cont : Continuous re2 :=
    (Complex.continuous_re.comp continuous_fst).prodMk (Complex.continuous_re.comp continuous_snd)
  have hcont_n2 : Continuous norm2 := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hV_eq_zero_nhds : V_proj =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ × ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-P.r_1) P.r_1 by constructor <;> linarith [P.hr1_pos])] with s hs
    exact hV_zero s hs
  have hV0_z : V_proj 0 = 0 := hV_zero 0 ⟨by linarith [P.hr1_pos], P.hr1_pos⟩
  have hV1_z : deriv V_proj 0 = 0 := by rw [hV_eq_zero_nhds.deriv_eq]; simp
  have hV2_z : deriv (deriv V_proj) 0 = 0 := by
    have hev : deriv V_proj =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ × ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-P.r_1) P.r_1 by constructor <;> linarith [P.hr1_pos])] with s hs
      have h1 : V_proj =ᶠ[𝓝 s] fun _ => (0 : ℝ × ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu; exact hV_zero u hu
      rw [h1.deriv_eq]; simp
    rw [hev.deriv_eq]; simp
  have hsum_lim : Tendsto (fun k =>
      norm2 (re2 (V_C_seq (ψ k) 0)) + norm2 (re2 (deriv (V_C_seq (ψ k)) 0)) +
      norm2 (re2 (deriv (deriv (V_C_seq (ψ k))) 0))) atTop (𝓝 0) := by
    have h0 := (hcont_n2.comp hre2_cont).continuousAt.tendsto.comp hV0_all.1
    have h1 := (hcont_n2.comp hre2_cont).continuousAt.tendsto.comp hV0_all.2.1
    have h2 := (hcont_n2.comp hre2_cont).continuousAt.tendsto.comp hV0_all.2.2
    have h0_eq : re2 (V_C_lim 0) = 0 := hV0_z
    have h1_eq : re2 (deriv V_C_lim 0) = 0 := by
      have h1' := deriv_re2_ofReal_eq (s := 0) hVCl_diff (by simpa using hr₂_pos)
      rw [Complex.ofReal_zero] at h1'; rw [← h1']; exact hV1_z
    have h2_eq : re2 (deriv (deriv V_C_lim) 0) = 0 := by
      have hev : deriv V_proj =ᶠ[𝓝 (0 : ℝ)] fun u => re2 (deriv V_C_lim (u : ℂ)) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-r₂) r₂ by constructor <;> linarith [hr₂_pos])] with u hu
        exact deriv_re2_ofReal_eq hVCl_diff (abs_lt.mpr hu)
      have h2' := deriv_re2_ofReal_eq (s := 0) (hVCl_diff.deriv isOpen_ball) (by simpa using hr₂_pos)
      rw [Complex.ofReal_zero] at h2'; rw [← h2', ← hev.deriv_eq]; exact hV2_z
    have hnorm0 : norm2 (0 : ℝ × ℝ) = 0 := by simp [norm2, normSq2]
    simpa [h0_eq, h1_eq, h2_eq, hnorm0] using (h0.add h1).add h2
  have hsum_one : ∀ k,
      norm2 (re2 (V_C_seq (ψ k) 0)) + norm2 (re2 (deriv (V_C_seq (ψ k)) 0)) +
      norm2 (re2 (deriv (deriv (V_C_seq (ψ k))) 0)) = 1 := fun k => by
    let n := ψ k
    have hjet_eq : ∀ x hx,
        re2 (P.γ₂_C x 0) = P.z₂ x ∧
        re2 (deriv (P.γ₂_C x) 0) = x.2.2.2.2.2.2.2 ∧
        re2 (deriv (deriv (P.γ₂_C x)) 0) =
          (2 : ℝ) • (P.w2₂_0 x + P.b₁ x • x.2.2.2.2.2.2.2) := fun x hx => by
      have h0_r : (0 : ℝ) ∈ Ioo (-P.r_0) P.r_0 := ⟨by linarith [P.hr0_pos], P.hr0_pos⟩
      have h0_r1 : (0 : ℝ) ∈ Ioo (-P.r_1) P.r_1 := ⟨by linarith [P.hr1_pos], P.hr1_pos⟩
      let hΓ := C₂_of x hx
      have h0' : re2 (P.γ₂_C x 0) = P.z₂ x := by
        have h := (hγ_real_eq x hx 0 h0_r).2
        simp only [projParamR, zero_div, Complex.ofReal_zero] at h
        rw [hΓ.base] at h; exact h.symm
      have h1' : re2 (deriv (P.γ₂_C x) 0) = x.2.2.2.2.2.2.2 := by
        have h := (hγ_deriv_eq x hx 0 h0_r1).2
        rw [Complex.ofReal_zero] at h; rw [← h]
        have hp0 : projParamR (P.b₁ x) 0 = 0 := by simp [projParamR]
        have hφ0 : HasDerivAt (projParamR (P.b₁ x)) 1 0 := by
          have h1 := (hasDerivAt_id' (0 : ℝ)).fun_div
            ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id' (0 : ℝ)).const_mul (P.b₁ x))) (by norm_num)
          have hv : (1 * (1 - P.b₁ x * 0) - 0 * (0 - P.b₁ x * 1)) / (1 - P.b₁ x * 0) ^ 2 = 1 := by
            simp only [mul_zero, sub_zero, mul_one, zero_mul, one_pow, div_one]
          rw [hv] at h1; exact h1
        have hΓ0 : HasDerivAt (hΓ.Γ 0) (deriv (hΓ.Γ 0) 0) (projParamR (P.b₁ x) 0) := by
          rw [hp0]; exact (hΓ.analytic 0 0 (mem_univ _)).differentiableAt.hasDerivAt
        have hcomp := hΓ0.scomp (0 : ℝ) hφ0
        rw [one_smul] at hcomp
        exact hcomp.deriv.trans hΓ.vel0
      have h2' : re2 (deriv (deriv (P.γ₂_C x)) 0) = (2 : ℝ) • (P.w2₂_0 x + P.b₁ x • x.2.2.2.2.2.2.2) := by
        have hev : deriv (fun u => hΓ.Γ 0 (projParamR (P.b₁ x) u)) =ᶠ[𝓝 (0 : ℝ)]
            fun u => re2 (deriv (P.γ₂_C x) (u : ℂ)) := by
          filter_upwards [isOpen_Ioo.mem_nhds h0_r1] with u hu; exact (hγ_deriv_eq x hx u hu).2
        have h2a := deriv_re2_ofReal_eq (s := 0) ((P.mem_spec x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.deriv isOpen_ball)
          (by simpa using P.hr0_pos)
        rw [Complex.ofReal_zero] at h2a
        rw [← h2a, ← hev.deriv_eq,
          show deriv (deriv (fun u => hΓ.Γ 0 (projParamR (P.b₁ x) u))) 0 =
            iteratedDeriv 2 (fun u => hΓ.Γ 0 (projParamR (P.b₁ x) u)) 0 by rw [iteratedDeriv_succ, iteratedDeriv_one],
          iteratedDeriv_two_comp_projParamR (hΓ.analytic 0) (P.b₁ x), (hspec_all x hx).1, hΓ.vel0]
      exact ⟨h0', h1', h2'⟩
    have hj1 := hjet_eq (x_s n) (hx_s_mem n)
    have hj2 := hjet_eq (x'_s n) (hx'_s_mem n)
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) P.r_0 := mem_ball_self P.hr0_pos
    have hsm0 : re2 (V_C_seq n 0) = (ρ_s n)⁻¹ • (P.z₂ (x'_s n) - P.z₂ (x_s n)) := by
      dsimp only [V_C_seq]; rw [← hj2.1, ← hj1.1]; ext <;> simp [re2]
    have hsm1 : re2 (deriv (V_C_seq n) 0) = (ρ_s n)⁻¹ • ((x'_s n).2.2.2.2.2.2.2 - (x_s n).2.2.2.2.2.2.2) := by
      have hd_sc : deriv (V_C_seq n) 0 =
          ((ρ_s n : ℂ)⁻¹) • (deriv (P.γ₂_C (x'_s n)) 0 - deriv (P.γ₂_C (x_s n)) 0) := by
        have h1 := (hasDerivAt_const (0 : ℂ) ((ρ_s n : ℂ)⁻¹)).fun_smul
          (((P.mem_spec _ (hx'_s_mem n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt.fun_sub
            ((P.mem_spec _ (hx_s_mem n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt)
        simpa only [zero_smul, add_zero] using h1.deriv
      rw [hd_sc, ← hj2.2.1, ← hj1.2.1]; ext <;> simp [re2]
    have hsm2 : re2 (deriv (deriv (V_C_seq n)) 0) =
        (ρ_s n)⁻¹ • ((2 : ℝ) • (P.w2₂_0 (x'_s n) + P.b₁ (x'_s n) • (x'_s n).2.2.2.2.2.2.2) -
                     (2 : ℝ) • (P.w2₂_0 (x_s n) + P.b₁ (x_s n) • (x_s n).2.2.2.2.2.2.2)) := by
      have hev : deriv (V_C_seq n) =ᶠ[𝓝 (0 : ℂ)] fun w =>
          ((ρ_s n : ℂ)⁻¹) • (deriv (P.γ₂_C (x'_s n)) w - deriv (P.γ₂_C (x_s n)) w) := by
        filter_upwards [isOpen_ball.mem_nhds h0_mem] with w hw
        have h1 := (hasDerivAt_const w ((ρ_s n : ℂ)⁻¹)).fun_smul
          (((P.mem_spec _ (hx'_s_mem n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.fun_sub
            ((P.mem_spec _ (hx_s_mem n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)
        simpa only [zero_smul, add_zero] using h1.deriv
      have hd2_sc : deriv (deriv (V_C_seq n)) 0 =
          ((ρ_s n : ℂ)⁻¹) • (deriv (deriv (P.γ₂_C (x'_s n))) 0 - deriv (deriv (P.γ₂_C (x_s n))) 0) := by
        rw [hev.deriv_eq]
        have h1 := (hasDerivAt_const (0 : ℂ) ((ρ_s n : ℂ)⁻¹)).fun_smul
          ((((P.mem_spec _ (hx'_s_mem n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt.fun_sub
            (((P.mem_spec _ (hx_s_mem n)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt)
        simpa only [zero_smul, add_zero] using h1.deriv
      rw [hd2_sc, ← hj2.2.2, ← hj1.2.2]; ext <;> simp [re2]
    rw [hsm0, hsm1, hsm2, norm2_smul, norm2_smul, norm2_smul, abs_inv, abs_of_pos (hρ_pos n)]
    have hsum_eq : (ρ_s n)⁻¹ * norm2 (P.z₂ (x'_s n) - P.z₂ (x_s n)) +
        (ρ_s n)⁻¹ * norm2 ((x'_s n).2.2.2.2.2.2.2 - (x_s n).2.2.2.2.2.2.2) +
        (ρ_s n)⁻¹ * norm2 ((2 : ℝ) • (P.w2₂_0 (x'_s n) + P.b₁ (x'_s n) • (x'_s n).2.2.2.2.2.2.2) -
          (2 : ℝ) • (P.w2₂_0 (x_s n) + P.b₁ (x_s n) • (x_s n).2.2.2.2.2.2.2)) =
        (ρ_s n)⁻¹ * ρ_s n := by dsimp only [ρ_s, projJetDist]; ring
    rw [hsum_eq, inv_mul_cancel₀ (hρ_pos n).ne']
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun k => (hsum_one k).symm) hsum_lim
  norm_num at h01

end SmallParameterStandardMap.Rigidity.R11
