module

public import SmallParameterStandardMap.Rigidity.R23.JetComparison

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix

namespace SmallParameterStandardMap.Rigidity.R23

open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 5f. Complex complement & shear Lipschitz helpers, chart bins, and `R23` Part 2 -/

/-- Complexified Euclidean/frame complement `B⁻¹ (u_2 / (u_1^2 + u_2^2), -u_1 / (u_1^2 + u_2^2))`
of a complex tangent vector `v` with `u = B v`. -/
noncomputable def vecCompC (B : Matrix (Fin 2) (Fin 2) ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  let u := matAppC B v
  let Q := u.1 ^ 2 + u.2 ^ 2
  matAppC B⁻¹ (u.2 / Q, -u.1 / Q)

noncomputable def uComplex (B : Matrix (Fin 2) (Fin 2) ℝ) (Γ_C : ℂ → ℂ × ℂ) (w : ℂ) : ℂ × ℂ :=
  matAppC B (deriv Γ_C w)

noncomputable def qComplex (B : Matrix (Fin 2) (Fin 2) ℝ) (Γ_C : ℂ → ℂ × ℂ) (w : ℂ) : ℂ :=
  (uComplex B Γ_C w).1 ^ 2 + (uComplex B Γ_C w).2 ^ 2

noncomputable def compComplex (B : Matrix (Fin 2) (Fin 2) ℝ) (Γ_C : ℂ → ℂ × ℂ) (w : ℂ) : ℂ × ℂ :=
  vecCompC B (deriv Γ_C w)

noncomputable def shearStepComplex (B : Matrix (Fin 2) (Fin 2) ℝ) (K_seq : ℤ → ℝ) (i : ℤ)
    (Γ_i Γ_next : ℂ → ℂ × ℂ) (w : ℂ) : ℂ :=
  (B.det : ℂ) * det2C (compComplex B Γ_next w)
    (sineDerivAppC K_seq i (Γ_i w) (compComplex B Γ_i w))

/-- Holomorphy of `compComplex` and `shearStepComplex` on any set where `qComplex ≠ 0`. -/
lemma shearStepComplex_holo (B : Matrix (Fin 2) (Fin 2) ℝ) (K_seq : ℤ → ℝ) (i : ℤ)
    {Γ_i Γ_next : ℂ → ℂ × ℂ} (hΓ_i : Differentiable ℂ Γ_i) (hΓ_next : Differentiable ℂ Γ_next)
    {S : Set ℂ} (hQ_i : ∀ w ∈ S, qComplex B Γ_i w ≠ 0)
    (hQ_next : ∀ w ∈ S, qComplex B Γ_next w ≠ 0) :
    DifferentiableOn ℂ (compComplex B Γ_i) S ∧
    DifferentiableOn ℂ (compComplex B Γ_next) S ∧
    DifferentiableOn ℂ (shearStepComplex B K_seq i Γ_i Γ_next) S := by
  have hcomp_one : ∀ {G : ℂ → ℂ × ℂ}, Differentiable ℂ G →
      (∀ w ∈ S, qComplex B G w ≠ 0) → DifferentiableOn ℂ (compComplex B G) S := by
    intro G hG hQ
    have hdG : Differentiable ℂ (deriv G) :=
      differentiableOn_univ.mp (hG.differentiableOn.deriv isOpen_univ)
    have hdu : Differentiable ℂ (uComplex B G) := (matAppCLM B).differentiable.comp hdG
    have hu1 : Differentiable ℂ (fun w => (uComplex B G w).1) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp hdu
    have hu2 : Differentiable ℂ (fun w => (uComplex B G w).2) :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp hdu
    have hdQ : Differentiable ℂ (qComplex B G) := (hu1.pow 2).add (hu2.pow 2)
    have hpair : DifferentiableOn ℂ
        (fun w => ((uComplex B G w).2 / qComplex B G w, -(uComplex B G w).1 / qComplex B G w)) S :=
      (hu2.differentiableOn.div hdQ.differentiableOn hQ).prodMk
        (hu1.neg.differentiableOn.div hdQ.differentiableOn hQ)
    exact (matAppCLM B⁻¹).differentiable.comp_differentiableOn hpair
  have hc0 := hcomp_one hΓ_i hQ_i
  have hc1 := hcomp_one hΓ_next hQ_next
  refine ⟨hc0, hc1, ?_⟩
  have hΓ1 : DifferentiableOn ℂ (fun w => (Γ_i w).1) S :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp hΓ_i).differentiableOn
  have hcos : DifferentiableOn ℂ (fun w => Complex.cos (Γ_i w).1) S :=
    Complex.differentiable_cos.comp_differentiableOn hΓ1
  have hc0_1 : DifferentiableOn ℂ (fun w => (compComplex B Γ_i w).1) S :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hc0
  have hc0_2 : DifferentiableOn ℂ (fun w => (compComplex B Γ_i w).2) S :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hc0
  have hc1_1 : DifferentiableOn ℂ (fun w => (compComplex B Γ_next w).1) S :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hc1
  have hc1_2 : DifferentiableOn ℂ (fun w => (compComplex B Γ_next w).2) S :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hc1
  have happ_1 : DifferentiableOn ℂ
      (fun w => (2 + (K_seq i : ℂ) * Complex.cos (Γ_i w).1) *
        (compComplex B Γ_i w).1 - (compComplex B Γ_i w).2) S :=
    (((differentiableOn_const 2).add (hcos.const_mul _)).mul hc0_1).sub hc0_2
  have hdet : DifferentiableOn ℂ (fun w =>
      det2C (compComplex B Γ_next w)
        (sineDerivAppC K_seq i (Γ_i w) (compComplex B Γ_i w))) S :=
    (hc1_1.mul hc0_1).sub (hc1_2.mul happ_1)
  exact hdet.const_mul (B.det : ℂ)

/-- Real-axis agreement of `qComplex`, `compComplex`, `shearStepComplex`, and `tay4C` with
`normSq2`, `curveCompSeq`, `curveShearStep`, and `tay4` for any `CanonicalStableCurve`. -/
lemma shearStepComplex_real_and_tay4 {A : ℝ} {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A) (hB : B.det ≠ 0)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : B.det * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det) :
    let D := mkRegularOrbitData hA hB hz hreg hbr
    (∀ (j : ℤ) (s : ℝ),
      qComplex B (D.Γ_C j) (s : ℂ) = (normSq2 (matApp B (deriv (D.Γ j) s)) : ℂ) ∧
      qComplex B (D.Γ_C j) (s : ℂ) ≠ 0 ∧
      compComplex B (D.Γ_C j) (s : ℂ) = toC2 (curveCompSeq B C j s)) ∧
    (∀ (i : ℕ) (s : ℝ),
      shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)) (s : ℂ) =
        (curveShearStep B C i s : ℂ) ∧
      tay4C (shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))) (s : ℂ) =
        ((tay4 (curveShearStep B C i) s : ℝ) : ℂ)) := by
  intro D
  have hC_eq : ∀ j t, C.Γ j t = D.Γ j t :=
    canonicalCurve_unique hA hB hz hreg hbr C (mkCanonicalCurve hA hB hz hreg hbr)
  have hC_fun : ∀ j, C.Γ j = D.Γ j := fun j => funext (hC_eq j)
  have hvel_all_ne : ∀ (j : ℤ) (s : ℝ), deriv (D.Γ j) s ≠ 0 := deriv_Γ_all_ne_zero D
  have hpart1 : ∀ (j : ℤ) (s : ℝ),
      qComplex B (D.Γ_C j) (s : ℂ) = (normSq2 (matApp B (deriv (D.Γ j) s)) : ℂ) ∧
      qComplex B (D.Γ_C j) (s : ℂ) ≠ 0 ∧
      compComplex B (D.Γ_C j) (s : ℂ) = toC2 (curveCompSeq B C j s) := by
    intro j s
    have hu_eq : uComplex B (D.Γ_C j) (s : ℂ) = toC2 (matApp B (deriv (D.Γ j) s)) := by
      dsimp [uComplex]; rw [← D.toC2_deriv_Γ j s, ← toC2_matApp]
    have hQ_eq : qComplex B (D.Γ_C j) (s : ℂ) = (normSq2 (matApp B (deriv (D.Γ j) s)) : ℂ) := by
      dsimp [qComplex]; rw [hu_eq]; simp [toC2, normSq2]
    have hQ_ne : qComplex B (D.Γ_C j) (s : ℂ) ≠ 0 := by
      rw [hQ_eq, Complex.ofReal_ne_zero]
      have hBy_ne : matApp B (deriv (D.Γ j) s) ≠ 0 := by
        intro h0
        apply hvel_all_ne j s
        rw [← matApp_inv_matApp hB (deriv (D.Γ j) s), h0]
        simp [matApp]
      exact (normSq2_pos_of_ne_zero hBy_ne).ne'
    have hcomp_eq : compComplex B (D.Γ_C j) (s : ℂ) = toC2 (curveCompSeq B C j s) := by
      dsimp [compComplex, vecCompC, curveCompSeq, frameComp, eucComp]
      change matAppC B⁻¹ ((uComplex B (D.Γ_C j) (s : ℂ)).2 / qComplex B (D.Γ_C j) (s : ℂ),
        -(uComplex B (D.Γ_C j) (s : ℂ)).1 / qComplex B (D.Γ_C j) (s : ℂ)) = _
      rw [hu_eq, hQ_eq, hC_fun j]
      apply Prod.ext <;> simp [matAppC, matApp, toC2]
    exact ⟨hQ_eq, hQ_ne, hcomp_eq⟩
  have hUC_real : ∀ (i : ℕ) (s : ℝ),
      shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)) (s : ℂ) =
        (curveShearStep B C i s : ℂ) := by
    intro i s
    dsimp [shearStepComplex, curveShearStep]
    rw [(hpart1 ((i : ℤ) + 1) s).2.2, (hpart1 (i : ℤ) s).2.2,
      ← D.toC2_Γ (i : ℤ) s, ← hC_eq (i : ℤ) s]
    apply Complex.ext <;>
      simp [det2C, det2, sineDerivAppC, matApp, scheduleLiftDeriv, toC2, D, mkRegularOrbitData,
        scheduleKickSeq, ← Complex.ofReal_cos, sub_eq_add_neg]
  refine ⟨hpart1, fun i s => ⟨hUC_real i s, ?_⟩⟩
  let U_i := shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))
  have hcontQ : ∀ j : ℤ, Continuous (qComplex B (D.Γ_C j)) := fun j => by
    have hdG : Differentiable ℂ (deriv (D.Γ_C j)) :=
      differentiableOn_univ.mp ((D.differentiable_Γ_C j).differentiableOn.deriv isOpen_univ)
    have hdu : Differentiable ℂ (uComplex B (D.Γ_C j)) := (matAppCLM B).differentiable.comp hdG
    exact (((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp hdu).pow 2 |>.add
      (((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp hdu).pow 2)).continuous
  have hopen : IsOpen {ζ : ℂ | qComplex B (D.Γ_C (i : ℤ)) ζ ≠ 0 ∧
      qComplex B (D.Γ_C ((i : ℤ) + 1)) ζ ≠ 0} :=
    (isOpen_compl_singleton.preimage (hcontQ (i : ℤ))).inter
      (isOpen_compl_singleton.preimage (hcontQ ((i : ℤ) + 1)))
  have h0_mem : (0 : ℂ) ∈ {ζ : ℂ | qComplex B (D.Γ_C (i : ℤ)) ζ ≠ 0 ∧
      qComplex B (D.Γ_C ((i : ℤ) + 1)) ζ ≠ 0} :=
    ⟨(hpart1 (i : ℤ) 0).2.1, (hpart1 ((i : ℤ) + 1) 0).2.1⟩
  obtain ⟨δ_i, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  have hhol_i : DifferentiableOn ℂ U_i (ball (0 : ℂ) δ_i) :=
    (shearStepComplex_holo B D.K_seq (i : ℤ) (D.differentiable_Γ_C (i : ℤ))
      (D.differentiable_Γ_C ((i : ℤ) + 1))
      (fun ζ hζ => (hball_sub hζ).1) (fun ζ hζ => (hball_sub hζ).2)).2.2
  have him_i : ∀ u ∈ Ioo ((0 : ℝ) - δ_i) (0 + δ_i), (U_i (u : ℂ)).im = 0 := by
    intro u _; dsimp [U_i]; rw [hUC_real]; simp
  have hre_i : ∀ u ∈ Ioo ((0 : ℝ) - δ_i) (0 + δ_i),
      curveShearStep B C i u = (U_i (u : ℂ)).re := by
    intro u _; dsimp [U_i]; rw [hUC_real]; simp
  have hiter := iteratedDeriv_real_of_holo hδ_pos hhol_i him_i hre_i
  have h0_in : (0 : ℝ) ∈ Ioo ((0 : ℝ) - δ_i) (0 + δ_i) := ⟨by linarith, by linarith⟩
  dsimp [tay4C, tay4, U_i]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkeq : iteratedDeriv k U_i 0 = ((iteratedDeriv k (curveShearStep B C i) 0 : ℝ) : ℂ) := by
    rw [(hiter k).2.2 0 h0_in]
    apply Complex.ext
    · simp
    · simpa using (hiter k).2.1 0 h0_in
  rw [← hkeq]

noncomputable def compBoundConst (K_B M_v η_Q : ℝ) : ℝ :=
  (K_B ^ 2 * M_v) / η_Q

lemma norm_vecCompC_le {B : Matrix (Fin 2) (Fin 2) ℝ} {v : ℂ × ℂ} {K_B M_v η_Q : ℝ}
    (hKB : 0 ≤ K_B) (hMv : 0 ≤ M_v) (hη : 0 < η_Q) (hv : ‖v‖ ≤ M_v)
    (hB : ∀ z, ‖matAppC B z‖ ≤ K_B * ‖z‖)
    (hBinv : ∀ z, ‖matAppC B⁻¹ z‖ ≤ K_B * ‖z‖)
    (hQ_lo : η_Q ≤ ‖(matAppC B v).1 ^ 2 + (matAppC B v).2 ^ 2‖) :
    ‖vecCompC B v‖ ≤ compBoundConst K_B M_v η_Q := by
  set u := matAppC B v
  set Q := u.1 ^ 2 + u.2 ^ 2
  have hu : ‖u‖ ≤ K_B * M_v := (hB v).trans (mul_le_mul_of_nonneg_left hv hKB)
  have hpair : ‖(u.2 / Q, -u.1 / Q)‖ ≤ (K_B * M_v) / η_Q := by
    have h1 : ‖(u.2 / Q, -u.1 / Q)‖ ≤ ‖u‖ / ‖Q‖ := by
      rw [Prod.norm_def]
      exact max_le (by rw [norm_div]; exact div_le_div_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        (by rw [norm_div, norm_neg]; exact div_le_div_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact h1.trans (div_le_div₀ (mul_nonneg hKB hMv) hu hη hQ_lo)
  calc ‖vecCompC B v‖ ≤ K_B * ‖(u.2 / Q, -u.1 / Q)‖ := hBinv _
    _ ≤ K_B * ((K_B * M_v) / η_Q) := mul_le_mul_of_nonneg_left hpair hKB
    _ = compBoundConst K_B M_v η_Q := by dsimp [compBoundConst]; ring

noncomputable def compLipConst (K_B M_v C_dv η_Q : ℝ) : ℝ :=
  (K_B ^ 2 * (2 * M_v + C_dv)) / η_Q + (4 * K_B ^ 4 * M_v ^ 2 * (M_v + C_dv)) / η_Q ^ 2

lemma norm_vecCompC_sub_le {B B' : Matrix (Fin 2) (Fin 2) ℝ} {v v' : ℂ × ℂ}
    {K_B M_v C_dv η_Q Δ : ℝ}
    (hKB : 1 ≤ K_B) (hMv : 0 ≤ M_v) (hCdv : 0 ≤ C_dv) (hη : 0 < η_Q) (hΔ : 0 ≤ Δ)
    (hv : ‖v‖ ≤ M_v) (hv' : ‖v'‖ ≤ M_v) (hdv : ‖v' - v‖ ≤ C_dv * Δ)
    (hB : ∀ z, ‖matAppC B z‖ ≤ K_B * ‖z‖)
    (hB' : ∀ z, ‖matAppC B' z‖ ≤ K_B * ‖z‖)
    (hBinv : ∀ z, ‖matAppC B⁻¹ z‖ ≤ K_B * ‖z‖)
    (hB_lip : ∀ z, ‖matAppC B' z - matAppC B z‖ ≤ K_B * Δ * ‖z‖)
    (hBinv_lip : ∀ z, ‖matAppC B'⁻¹ z - matAppC B⁻¹ z‖ ≤ K_B * Δ * ‖z‖)
    (hQ_lo : η_Q ≤ ‖(matAppC B v).1 ^ 2 + (matAppC B v).2 ^ 2‖)
    (hQ'_lo : η_Q ≤ ‖(matAppC B' v').1 ^ 2 + (matAppC B' v').2 ^ 2‖) :
    ‖vecCompC B' v' - vecCompC B v‖ ≤ compLipConst K_B M_v C_dv η_Q * Δ := by
  have hKB0 : 0 ≤ K_B := by linarith
  set u := matAppC B v
  set u' := matAppC B' v'
  set Q := u.1 ^ 2 + u.2 ^ 2
  set Q' := u'.1 ^ 2 + u'.2 ^ 2
  have hu : ‖u‖ ≤ K_B * M_v := (hB v).trans (mul_le_mul_of_nonneg_left hv hKB0)
  have hu' : ‖u'‖ ≤ K_B * M_v := (hB' v').trans (mul_le_mul_of_nonneg_left hv' hKB0)
  have hdu : ‖u' - u‖ ≤ K_B * (M_v + C_dv) * Δ := by
    have hsplit : u' - u = (matAppC B' v' - matAppC B v') + matAppC B (v' - v) := by
      dsimp [u', u]; rw [matAppC_sub]; abel
    rw [hsplit]
    have h1 : ‖matAppC B' v' - matAppC B v'‖ ≤ K_B * Δ * M_v :=
      (hB_lip v').trans (mul_le_mul_of_nonneg_left hv' (by positivity))
    have h2 : ‖matAppC B (v' - v)‖ ≤ K_B * (C_dv * Δ) :=
      (hB (v' - v)).trans (mul_le_mul_of_nonneg_left hdv hKB0)
    refine (norm_add_le _ _).trans ?_; linarith
  have hdQ : ‖Q' - Q‖ ≤ 4 * K_B ^ 2 * M_v * (M_v + C_dv) * Δ := by
    have hfac : Q' - Q = (u'.1 + u.1) * (u'.1 - u.1) + (u'.2 + u.2) * (u'.2 - u.2) := by
      dsimp [Q', Q]; ring
    rw [hfac]
    have hs1 : ‖u'.1 + u.1‖ ≤ 2 * K_B * M_v :=
      (norm_add_le _ _).trans (by linarith [(le_max_left _ _).trans hu', (le_max_left _ _).trans hu])
    have hs2 : ‖u'.2 + u.2‖ ≤ 2 * K_B * M_v :=
      (norm_add_le _ _).trans (by linarith [(le_max_right _ _).trans hu', (le_max_right _ _).trans hu])
    have hd1 : ‖u'.1 - u.1‖ ≤ ‖u' - u‖ := le_max_left _ _
    have hd2 : ‖u'.2 - u.2‖ ≤ ‖u' - u‖ := le_max_right _ _
    have hp1 : ‖(u'.1 + u.1) * (u'.1 - u.1)‖ ≤ (2 * K_B * M_v) * (K_B * (M_v + C_dv) * Δ) := by
      rw [norm_mul]
      exact mul_le_mul hs1 (hd1.trans hdu) (norm_nonneg _) (by positivity)
    have hp2 : ‖(u'.2 + u.2) * (u'.2 - u.2)‖ ≤ (2 * K_B * M_v) * (K_B * (M_v + C_dv) * Δ) := by
      rw [norm_mul]
      exact mul_le_mul hs2 (hd2.trans hdu) (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_; linarith
  have hQ_ne : Q ≠ 0 := fun h0 => by rw [h0, norm_zero] at hQ_lo; linarith
  have hQ'_ne : Q' ≠ 0 := fun h0 => by rw [h0, norm_zero] at hQ'_lo; linarith
  have hdiv_lip : ∀ {a a' : ℂ}, ‖a‖ ≤ K_B * M_v → ‖a' - a‖ ≤ ‖u' - u‖ →
      ‖a' / Q' - a / Q‖ ≤
        ((K_B * (M_v + C_dv)) / η_Q + (4 * K_B ^ 3 * M_v ^ 2 * (M_v + C_dv)) / η_Q ^ 2) * Δ := by
    intro a a' ha hda
    have hEq : a' / Q' - a / Q = (a' - a) / Q' - (a * (Q' - Q)) / (Q' * Q) := by
      field_simp [hQ_ne, hQ'_ne]; ring
    rw [hEq]
    have ht1 : ‖(a' - a) / Q'‖ ≤ ((K_B * (M_v + C_dv)) / η_Q) * Δ := by
      rw [norm_div]
      refine (div_le_div₀ (by positivity) (hda.trans hdu) hη hQ'_lo).trans (le_of_eq (by ring))
    have ht2 : ‖(a * (Q' - Q)) / (Q' * Q)‖ ≤
        ((4 * K_B ^ 3 * M_v ^ 2 * (M_v + C_dv)) / η_Q ^ 2) * Δ := by
      rw [norm_div, norm_mul, norm_mul]
      have hden : η_Q ^ 2 ≤ ‖Q'‖ * ‖Q‖ := by
        rw [sq]; exact mul_le_mul hQ'_lo hQ_lo hη.le (norm_nonneg _)
      have hnum : ‖a‖ * ‖Q' - Q‖ ≤ 4 * K_B ^ 3 * M_v ^ 2 * (M_v + C_dv) * Δ := by
        calc ‖a‖ * ‖Q' - Q‖ ≤ (K_B * M_v) * (4 * K_B ^ 2 * M_v * (M_v + C_dv) * Δ) :=
              mul_le_mul ha hdQ (norm_nonneg _) (by positivity)
          _ = _ := by ring
      refine (div_le_div₀ (by positivity) hnum (sq_pos_of_pos hη) hden).trans (le_of_eq (by ring))
    exact (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans (le_of_eq (by ring)))
  set p := (u.2 / Q, -u.1 / Q)
  set p' := (u'.2 / Q', -u'.1 / Q')
  have hp'_bd : ‖p'‖ ≤ (K_B * M_v) / η_Q := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [norm_div]; exact div_le_div₀ (by positivity) ((le_max_right _ _).trans hu') hη hQ'_lo
    · rw [norm_div, norm_neg]; exact div_le_div₀ (by positivity) ((le_max_left _ _).trans hu') hη hQ'_lo
  have hdp : ‖p' - p‖ ≤
      ((K_B * (M_v + C_dv)) / η_Q + (4 * K_B ^ 3 * M_v ^ 2 * (M_v + C_dv)) / η_Q ^ 2) * Δ := by
    rw [Prod.norm_def]
    refine max_le (hdiv_lip ((le_max_right _ _).trans hu) (le_max_right _ _)) ?_
    exact hdiv_lip (by rw [norm_neg]; exact (le_max_left _ _).trans hu)
      (by
        have heq : -u'.1 - -u.1 = -(u'.1 - u.1) := by ring
        change ‖-u'.1 - -u.1‖ ≤ _
        rw [heq, norm_neg]; exact le_max_left _ _)
  have hsplit : vecCompC B' v' - vecCompC B v =
      (matAppC B'⁻¹ p' - matAppC B⁻¹ p') + matAppC B⁻¹ (p' - p) := by
    change matAppC B'⁻¹ p' - matAppC B⁻¹ p = _
    rw [matAppC_sub]; abel
  rw [hsplit]
  have hs1 : ‖matAppC B'⁻¹ p' - matAppC B⁻¹ p'‖ ≤ ((K_B ^ 2 * M_v) / η_Q) * Δ := by
    calc ‖matAppC B'⁻¹ p' - matAppC B⁻¹ p'‖
        ≤ K_B * Δ * ((K_B * M_v) / η_Q) :=
          (hBinv_lip p').trans (mul_le_mul_of_nonneg_left hp'_bd (by positivity))
      _ = _ := by ring
  have hs2 : ‖matAppC B⁻¹ (p' - p)‖ ≤
      K_B * (((K_B * (M_v + C_dv)) / η_Q + (4 * K_B ^ 3 * M_v ^ 2 * (M_v + C_dv)) / η_Q ^ 2) * Δ) :=
    (hBinv (p' - p)).trans (mul_le_mul_of_nonneg_left hdp hKB0)
  refine (norm_add_le _ _).trans ((add_le_add hs1 hs2).trans (le_of_eq ?_))
  dsimp [compLipConst]; field_simp [hη.ne']; ring

noncomputable def shearBilinLipConst (K_B K_max d_max M_c L_c M_cos C_dcos : ℝ) : ℝ :=
  K_B * (4 + K_max * M_cos) * M_c ^ 2 +
    K_B * ((8 + 2 * K_max * M_cos) * M_c * L_c + (d_max * M_cos + K_max * C_dcos) * M_c ^ 2)

lemma norm_shear_bilinear_sub_le {c₀ c₀' c₁ c₁' : ℂ × ℂ} {c_z c_z' : ℂ}
    {d₀ d₀' K_i K_i' K_B K_max d_max M_c L_c M_cos C_dcos Δ : ℝ}
    (hKB : 0 ≤ K_B) (hKm : 0 ≤ K_max) (hdm : 0 ≤ d_max)
    (hMc : 0 ≤ M_c) (hLc : 0 ≤ L_c) (hMcos : 0 ≤ M_cos) (hCdcos : 0 ≤ C_dcos) (hΔ : 0 ≤ Δ)
    (hd₀ : |d₀| ≤ K_B) (hdd₀ : |d₀' - d₀| ≤ K_B * Δ)
    (hKi : |K_i| ≤ K_max) (hKi' : |K_i'| ≤ K_max) (hdKi : |K_i' - K_i| ≤ d_max * Δ)
    (hcz : ‖c_z‖ ≤ M_cos) (hcz' : ‖c_z'‖ ≤ M_cos) (hdcz : ‖c_z' - c_z‖ ≤ C_dcos * Δ)
    (_hc₀ : ‖c₀‖ ≤ M_c) (hc₀' : ‖c₀'‖ ≤ M_c) (hdc₀ : ‖c₀' - c₀‖ ≤ L_c * Δ)
    (hc₁ : ‖c₁‖ ≤ M_c) (hc₁' : ‖c₁'‖ ≤ M_c) (hdc₁ : ‖c₁' - c₁‖ ≤ L_c * Δ) :
    ‖(d₀' : ℂ) * det2C c₁' ((2 + (K_i' : ℂ) * c_z') * c₀'.1 - c₀'.2, c₀'.1) -
        (d₀ : ℂ) * det2C c₁ ((2 + (K_i : ℂ) * c_z) * c₀.1 - c₀.2, c₀.1)‖ ≤
      shearBilinLipConst K_B K_max d_max M_c L_c M_cos C_dcos * Δ := by
  set α := (2 : ℂ) + (K_i : ℂ) * c_z
  set α' := (2 : ℂ) + (K_i' : ℂ) * c_z'
  set D_val := det2C c₁ (α * c₀.1 - c₀.2, c₀.1)
  set D_val' := det2C c₁' (α' * c₀'.1 - c₀'.2, c₀'.1)
  have hα_bd : ‖α‖ ≤ 2 + K_max * M_cos := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul hKi hcz (norm_nonneg _) hKm]
  have hα'_bd : ‖α'‖ ≤ 2 + K_max * M_cos := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul hKi' hcz' (norm_nonneg _) hKm]
  have hdα : ‖α' - α‖ ≤ (d_max * M_cos + K_max * C_dcos) * Δ := by
    have heq : α' - α = ((K_i' - K_i : ℝ) : ℂ) * c_z' + (K_i : ℂ) * (c_z' - c_z) := by
      dsimp [α', α]; push_cast; ring
    rw [heq]
    have h1 : ‖((K_i' - K_i : ℝ) : ℂ) * c_z'‖ ≤ d_max * M_cos * Δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |K_i' - K_i| * ‖c_z'‖ ≤ (d_max * Δ) * M_cos :=
            mul_le_mul hdKi hcz' (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 : ‖(K_i : ℂ) * (c_z' - c_z)‖ ≤ K_max * C_dcos * Δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |K_i| * ‖c_z' - c_z‖ ≤ K_max * (C_dcos * Δ) :=
            mul_le_mul hKi hdcz (norm_nonneg _) hKm
        _ = _ := by ring
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
  have hprod_lip : ∀ {a a' b b' : ℂ}, ‖a‖ ≤ M_c → ‖b'‖ ≤ M_c →
      ‖a' - a‖ ≤ L_c * Δ → ‖b' - b‖ ≤ L_c * Δ →
      ‖a' * b' - a * b‖ ≤ 2 * M_c * L_c * Δ := by
    intro a a' b b' ha hb' hda hdb
    have heq : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
    rw [heq]
    have h1 : ‖(a' - a) * b'‖ ≤ (L_c * Δ) * M_c := by
      rw [norm_mul]; exact mul_le_mul hda hb' (norm_nonneg _) (by positivity)
    have h2 : ‖a * (b' - b)‖ ≤ M_c * (L_c * Δ) := by
      rw [norm_mul]; exact mul_le_mul ha hdb (norm_nonneg _) hMc
    exact (norm_add_le _ _).trans (by linarith)
  have hD'_bd : ‖D_val'‖ ≤ (4 + K_max * M_cos) * M_c ^ 2 := by
    have heq : D_val' = c₁'.1 * c₀'.1 + c₁'.2 * c₀'.2 - α' * (c₁'.2 * c₀'.1) := by
      dsimp [D_val', det2C]; ring
    rw [heq]
    have hp1 : ‖c₁'.1 * c₀'.1‖ ≤ M_c ^ 2 := by
      rw [norm_mul, sq]
      exact mul_le_mul ((le_max_left _ _).trans hc₁') ((le_max_left _ _).trans hc₀')
        (norm_nonneg _) hMc
    have hp2 : ‖c₁'.2 * c₀'.2‖ ≤ M_c ^ 2 := by
      rw [norm_mul, sq]
      exact mul_le_mul ((le_max_right _ _).trans hc₁') ((le_max_right _ _).trans hc₀')
        (norm_nonneg _) hMc
    have hp3 : ‖α' * (c₁'.2 * c₀'.1)‖ ≤ (2 + K_max * M_cos) * M_c ^ 2 := by
      rw [norm_mul, norm_mul]
      have hsub : ‖c₁'.2‖ * ‖c₀'.1‖ ≤ M_c ^ 2 := by
        rw [sq]
        exact mul_le_mul ((le_max_right _ _).trans hc₁') ((le_max_left _ _).trans hc₀')
          (norm_nonneg _) hMc
      exact mul_le_mul hα'_bd hsub (by positivity) (by positivity)
    have ht1 := norm_sub_le (c₁'.1 * c₀'.1 + c₁'.2 * c₀'.2) (α' * (c₁'.2 * c₀'.1))
    have ht2 := norm_add_le (c₁'.1 * c₀'.1) (c₁'.2 * c₀'.2)
    have : 0 ≤ M_c ^ 2 := sq_nonneg M_c
    linarith
  have hdD : ‖D_val' - D_val‖ ≤
      ((8 + 2 * K_max * M_cos) * M_c * L_c + (d_max * M_cos + K_max * C_dcos) * M_c ^ 2) * Δ := by
    have heq : D_val' - D_val =
        (c₁'.1 * c₀'.1 - c₁.1 * c₀.1) + (c₁'.2 * c₀'.2 - c₁.2 * c₀.2) -
          ((α' - α) * (c₁'.2 * c₀'.1) + α * (c₁'.2 * c₀'.1 - c₁.2 * c₀.1)) := by
      dsimp [D_val', D_val, det2C]; ring
    rw [heq]
    have h1 := hprod_lip ((le_max_left _ _).trans hc₁) ((le_max_left _ _).trans hc₀')
      ((le_max_left _ _).trans hdc₁) ((le_max_left _ _).trans hdc₀)
    have h2 := hprod_lip ((le_max_right _ _).trans hc₁) ((le_max_right _ _).trans hc₀')
      ((le_max_right _ _).trans hdc₁) ((le_max_right _ _).trans hdc₀)
    have h3 : ‖(α' - α) * (c₁'.2 * c₀'.1)‖ ≤
        (d_max * M_cos + K_max * C_dcos) * M_c ^ 2 * Δ := by
      rw [norm_mul, norm_mul]
      have hsub : ‖c₁'.2‖ * ‖c₀'.1‖ ≤ M_c ^ 2 := by
        rw [sq]
        exact mul_le_mul ((le_max_right _ _).trans hc₁') ((le_max_left _ _).trans hc₀')
          (norm_nonneg _) hMc
      calc ‖α' - α‖ * (‖c₁'.2‖ * ‖c₀'.1‖)
          ≤ ((d_max * M_cos + K_max * C_dcos) * Δ) * M_c ^ 2 :=
            mul_le_mul hdα hsub (by positivity) (by positivity)
        _ = _ := by ring
    have h4 : ‖α * (c₁'.2 * c₀'.1 - c₁.2 * c₀.1)‖ ≤
        (2 + K_max * M_cos) * (2 * M_c * L_c * Δ) := by
      rw [norm_mul]
      exact mul_le_mul hα_bd
        (hprod_lip ((le_max_right _ _).trans hc₁) ((le_max_left _ _).trans hc₀')
          ((le_max_right _ _).trans hdc₁) ((le_max_left _ _).trans hdc₀))
        (norm_nonneg _) (by positivity)
    have ht1 := norm_sub_le ((c₁'.1 * c₀'.1 - c₁.1 * c₀.1) + (c₁'.2 * c₀'.2 - c₁.2 * c₀.2))
      ((α' - α) * (c₁'.2 * c₀'.1) + α * (c₁'.2 * c₀'.1 - c₁.2 * c₀.1))
    have ht2 := norm_add_le (c₁'.1 * c₀'.1 - c₁.1 * c₀.1) (c₁'.2 * c₀'.2 - c₁.2 * c₀.2)
    have ht3 := norm_add_le ((α' - α) * (c₁'.2 * c₀'.1)) (α * (c₁'.2 * c₀'.1 - c₁.2 * c₀.1))
    have : 0 ≤ M_c * L_c * Δ := by positivity
    linarith
  have htop : (d₀' : ℂ) * D_val' - (d₀ : ℂ) * D_val =
      ((d₀' - d₀ : ℝ) : ℂ) * D_val' + (d₀ : ℂ) * (D_val' - D_val) := by
    push_cast; ring
  rw [htop]
  have hs1 : ‖((d₀' - d₀ : ℝ) : ℂ) * D_val'‖ ≤
      (K_B * (4 + K_max * M_cos) * M_c ^ 2) * Δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |d₀' - d₀| * ‖D_val'‖ ≤ (K_B * Δ) * ((4 + K_max * M_cos) * M_c ^ 2) :=
          mul_le_mul hdd₀ hD'_bd (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hs2 : ‖(d₀ : ℂ) * (D_val' - D_val)‖ ≤
      K_B * (((8 + 2 * K_max * M_cos) * M_c * L_c +
        (d_max * M_cos + K_max * C_dcos) * M_c ^ 2) * Δ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hd₀ hdD (norm_nonneg _) hKB
  refine (norm_add_le _ _).trans ((add_le_add hs1 hs2).trans (le_of_eq ?_))
  dsimp [shearBilinLipConst]; ring

lemma comp_and_shear_exp_scale {K_B K_max d_max M_v0 C_dv0 η_0 C_dcos0 χ₀ : ℝ}
    (hKB : 1 ≤ K_B) (hKm : 0 ≤ K_max) (hdm : 0 ≤ d_max)
    (hMv0 : 0 ≤ M_v0) (hCdv0 : 0 ≤ C_dv0) (hη0 : 0 < η_0) (hCdcos0 : 0 ≤ C_dcos0)
    (hχ₀ : 0 < χ₀) (i : ℕ) :
    let M_c0 := compBoundConst K_B M_v0 η_0
    let L_c0 := compLipConst K_B M_v0 C_dv0 η_0
    let M_v := M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ))
    let C_dv := C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ))
    let η_Q := η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))
    let M_c := M_c0 * Real.exp ((1003 / 1000) * χ₀ * (i : ℝ))
    let L_c := L_c0 * Real.exp ((2036 / 1000) * χ₀ * (i : ℝ))
    let C_dcos := C_dcos0 * Real.exp ((1020 / 1000) * χ₀ * (i : ℝ))
    0 ≤ M_c0 ∧ 0 ≤ L_c0 ∧
    compBoundConst K_B M_v η_Q = M_c ∧
    compLipConst K_B M_v C_dv η_Q ≤ L_c ∧
    shearBilinLipConst K_B K_max d_max M_c L_c (Real.exp 1) C_dcos ≤
      shearBilinLipConst K_B K_max d_max M_c0 L_c0 (Real.exp 1) C_dcos0 *
        Real.exp ((3039 / 1000) * χ₀ * (i : ℝ)) := by
  intro M_c0 L_c0 M_v C_dv η_Q M_c L_c C_dcos
  have hχi : 0 ≤ χ₀ * (i : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg i)
  have hMc0_nn : 0 ≤ M_c0 := by dsimp [M_c0, compBoundConst]; positivity
  have hLc0_nn : 0 ≤ L_c0 := by dsimp [L_c0, compLipConst]; positivity
  have hcomp_eq : compBoundConst K_B M_v η_Q = M_c := by
    dsimp [compBoundConst, M_c, M_c0, M_v, η_Q]
    have hη_ne : η_0 ≠ 0 := hη0.ne'
    have hex_ne : Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≠ 0 := Real.exp_ne_zero _
    have hex_div : Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) /
        Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) =
        Real.exp ((1003 / 1000) * χ₀ * (i : ℝ)) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc (K_B ^ 2 * (M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)))) /
            (η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)))
        = ((K_B ^ 2 * M_v0) / η_0) *
            (Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) /
              Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) := by
          field_simp [hη_ne, hex_ne]
      _ = _ := by rw [hex_div]
  have hlip_le : compLipConst K_B M_v C_dv η_Q ≤ L_c := by
    dsimp [compLipConst, L_c, L_c0, M_v, C_dv, η_Q]
    have hex_v : Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) ≤
        Real.exp ((30 / 1000) * χ₀ * (i : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hsum1 : 2 * (M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ))) +
        C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ)) ≤
        (2 * M_v0 + C_dv0) * Real.exp ((30 / 1000) * χ₀ * (i : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hex_v (by positivity : 0 ≤ 2 * M_v0)
      linarith
    have hsum2 : M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) +
        C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ)) ≤
        (M_v0 + C_dv0) * Real.exp ((30 / 1000) * χ₀ * (i : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hex_v hMv0
      linarith
    have ht1 : (K_B ^ 2 * (2 * (M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ))) +
          C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ)))) /
        (η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) ≤
        ((K_B ^ 2 * (2 * M_v0 + C_dv0)) / η_0) * Real.exp ((2036 / 1000) * χ₀ * (i : ℝ)) := by
      have h1 : (K_B ^ 2 * (2 * (M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ))) +
            C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ)))) /
          (η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) ≤
          (K_B ^ 2 * ((2 * M_v0 + C_dv0) * Real.exp ((30 / 1000) * χ₀ * (i : ℝ)))) /
            (η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum1 (by positivity))
          (by positivity)
      have h2 : (K_B ^ 2 * ((2 * M_v0 + C_dv0) * Real.exp ((30 / 1000) * χ₀ * (i : ℝ)))) /
          (η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) =
          ((K_B ^ 2 * (2 * M_v0 + C_dv0)) / η_0) * Real.exp ((2032 / 1000) * χ₀ * (i : ℝ)) := by
        have hη_ne : η_0 ≠ 0 := hη0.ne'
        have hex_ne : Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≠ 0 := Real.exp_ne_zero _
        calc _ = ((K_B ^ 2 * (2 * M_v0 + C_dv0)) / η_0) *
              (Real.exp ((30 / 1000) * χ₀ * (i : ℝ)) /
                Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) := by field_simp [hη_ne, hex_ne]
          _ = _ := by rw [← Real.exp_sub]; congr 2; ring
      refine h1.trans (h2.le.trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have ht2 : (4 * K_B ^ 4 * (M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ))) ^ 2 *
          (M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) +
            C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ)))) /
        (η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) ^ 2 ≤
        ((4 * K_B ^ 4 * M_v0 ^ 2 * (M_v0 + C_dv0)) / η_0 ^ 2) *
          Real.exp ((2036 / 1000) * χ₀ * (i : ℝ)) := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum2 (by positivity)) (by positivity)).trans (le_of_eq ?_)
      have hη_ne : η_0 ≠ 0 := hη0.ne'
      have hex_ne : Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≠ 0 := Real.exp_ne_zero _
      have hpow1 : (Real.exp (-(999 / 1000) * χ₀ * (i : ℝ))) ^ 2 *
          Real.exp ((30 / 1000) * χ₀ * (i : ℝ)) =
          Real.exp (-(1968 / 1000) * χ₀ * (i : ℝ)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
      have hpow2 : (Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) ^ 2 =
          Real.exp (-(4004 / 1000) * χ₀ * (i : ℝ)) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, hpow2]
      have hex_ne2 : Real.exp (-(4004 / 1000) * χ₀ * (i : ℝ)) ≠ 0 := Real.exp_ne_zero _
      calc (4 * K_B ^ 4 * (M_v0 ^ 2 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) ^ 2) *
              ((M_v0 + C_dv0) * Real.exp ((30 / 1000) * χ₀ * (i : ℝ)))) /
            (η_0 ^ 2 * Real.exp (-(4004 / 1000) * χ₀ * (i : ℝ)))
          = ((4 * K_B ^ 4 * M_v0 ^ 2 * (M_v0 + C_dv0)) / η_0 ^ 2) *
              ((Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) ^ 2 *
                  Real.exp ((30 / 1000) * χ₀ * (i : ℝ))) /
                Real.exp (-(4004 / 1000) * χ₀ * (i : ℝ))) := by
            field_simp [hη_ne, hex_ne2]
        _ = _ := by rw [hpow1, ← Real.exp_sub]; congr 2; ring
    linarith
  refine ⟨hMc0_nn, hLc0_nn, hcomp_eq, hlip_le, ?_⟩
  dsimp [shearBilinLipConst, M_c, L_c, C_dcos]
  set E_top := Real.exp ((3039 / 1000) * χ₀ * (i : ℝ))
  have hex_mc2 : (Real.exp ((1003 / 1000) * χ₀ * (i : ℝ))) ^ 2 =
      Real.exp ((2006 / 1000) * χ₀ * (i : ℝ)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hex_mclc : Real.exp ((1003 / 1000) * χ₀ * (i : ℝ)) *
      Real.exp ((2036 / 1000) * χ₀ * (i : ℝ)) = E_top := by
    dsimp [E_top]; rw [← Real.exp_add]; congr 1; ring
  have hex1 : Real.exp ((2006 / 1000) * χ₀ * (i : ℝ)) ≤ E_top := by
    dsimp [E_top]; exact Real.exp_le_exp.mpr (by linarith)
  have hex2 : Real.exp ((1020 / 1000) * χ₀ * (i : ℝ)) *
      Real.exp ((2006 / 1000) * χ₀ * (i : ℝ)) ≤ E_top := by
    dsimp [E_top]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hs1 : K_B * (4 + K_max * Real.exp 1) * (M_c0 * Real.exp ((1003 / 1000) * χ₀ * (i : ℝ))) ^ 2 ≤
      K_B * (4 + K_max * Real.exp 1) * M_c0 ^ 2 * E_top := by
    rw [mul_pow, hex_mc2]
    calc K_B * (4 + K_max * Real.exp 1) * (M_c0 ^ 2 * Real.exp ((2006 / 1000) * χ₀ * (i : ℝ)))
        = (K_B * (4 + K_max * Real.exp 1) * M_c0 ^ 2) * Real.exp ((2006 / 1000) * χ₀ * (i : ℝ)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hex1 (by positivity)
  have hs2 : (8 + 2 * K_max * Real.exp 1) * (M_c0 * Real.exp ((1003 / 1000) * χ₀ * (i : ℝ))) *
        (L_c0 * Real.exp ((2036 / 1000) * χ₀ * (i : ℝ))) =
      (8 + 2 * K_max * Real.exp 1) * M_c0 * L_c0 * E_top := by
    calc _ = ((8 + 2 * K_max * Real.exp 1) * M_c0 * L_c0) *
          (Real.exp ((1003 / 1000) * χ₀ * (i : ℝ)) *
            Real.exp ((2036 / 1000) * χ₀ * (i : ℝ))) := by ring
      _ = _ := by rw [hex_mclc]
  have hs3 : (d_max * Real.exp 1 + K_max * (C_dcos0 * Real.exp ((1020 / 1000) * χ₀ * (i : ℝ)))) *
        (M_c0 * Real.exp ((1003 / 1000) * χ₀ * (i : ℝ))) ^ 2 ≤
      (d_max * Real.exp 1 + K_max * C_dcos0) * M_c0 ^ 2 * E_top := by
    rw [mul_pow, hex_mc2]
    have h1 : d_max * Real.exp 1 + K_max * (C_dcos0 * Real.exp ((1020 / 1000) * χ₀ * (i : ℝ))) ≤
        (d_max * Real.exp 1 + K_max * C_dcos0) * Real.exp ((1020 / 1000) * χ₀ * (i : ℝ)) := by
      have hex_ge1 : 1 ≤ Real.exp ((1020 / 1000) * χ₀ * (i : ℝ)) :=
        Real.one_le_exp (by linarith)
      have := mul_le_mul_of_nonneg_left hex_ge1 (by positivity : 0 ≤ d_max * Real.exp 1)
      linarith
    calc _ ≤ ((d_max * Real.exp 1 + K_max * C_dcos0) * Real.exp ((1020 / 1000) * χ₀ * (i : ℝ))) *
            (M_c0 ^ 2 * Real.exp ((2006 / 1000) * χ₀ * (i : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((d_max * Real.exp 1 + K_max * C_dcos0) * M_c0 ^ 2) *
            (Real.exp ((1020 / 1000) * χ₀ * (i : ℝ)) *
              Real.exp ((2006 / 1000) * χ₀ * (i : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hex2 (by positivity)
  have hKB_mul := mul_le_mul_of_nonneg_left (add_le_add (le_of_eq hs2) hs3) (by positivity : 0 ≤ K_B)
  linarith

lemma compLipConst_nonneg {K_B M_v C_dv η_Q : ℝ}
    (_hKB : 0 ≤ K_B) (hMv : 0 ≤ M_v) (hCdv : 0 ≤ C_dv) (hη : 0 < η_Q) :
    0 ≤ compLipConst K_B M_v C_dv η_Q := by
  dsimp [compLipConst]; positivity

lemma compBoundConst_nonneg {K_B M_v η_Q : ℝ}
    (_hKB : 0 ≤ K_B) (hMv : 0 ≤ M_v) (hη : 0 < η_Q) :
    0 ≤ compBoundConst K_B M_v η_Q := by
  dsimp [compBoundConst]; positivity

lemma shearBilinLipConst_nonneg {K_B K_max d_max M_c L_c M_cos C_dcos : ℝ}
    (hKB : 0 ≤ K_B) (hKm : 0 ≤ K_max) (hdm : 0 ≤ d_max)
    (hMc : 0 ≤ M_c) (hLc : 0 ≤ L_c) (hMcos : 0 ≤ M_cos) (hCdcos : 0 ≤ C_dcos) :
    0 ≤ shearBilinLipConst K_B K_max d_max M_c L_c M_cos C_dcos := by
  dsimp [shearBilinLipConst]; positivity

attribute [irreducible] compBoundConst compLipConst shearBilinLipConst

/-- Automatic Lyapunov exponent floor `(999 / 1000) * χ₀ ≤ χ` from `0.999 * χ₀` forward contraction. -/
lemma regular_exponent_ge_of_decay {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ K_f χ₀ : ℝ}
    (hKf : 1 ≤ K_f) (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ)
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A d z.1.val) z_lift n) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) :
    (999 / 1000) * χ₀ ≤ χ := by
  have hY_ne : ∀ n : ℕ,
      0 < norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) Y) := by
    intro n
    rw [cocycleProdGen_eq_scheduleLiftDerivIter A d z z_lift hz n,
      ← sineDerivProd_eq_scheduleLiftDerivIter]
    have hdet_ne : det2 (matApp (sineDerivProd (scheduleKickSeq A d z.1.val) z_lift n) E)
        (matApp (sineDerivProd (scheduleKickSeq A d z.1.val) z_lift n) Y) ≠ 0 := by
      rw [det2_matApp, det_sineDerivProd, one_mul]
      exact hreg.2.1
    have hv_ne : matApp (sineDerivProd (scheduleKickSeq A d z.1.val) z_lift n) Y ≠ 0 := by
      intro h0; rw [h0] at hdet_ne; simp [det2] at hdet_ne
    exact Real.sqrt_pos.mpr (normSq2_pos_of_ne_zero hv_ne)
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) Y)) /
          (n : ℝ) ≤
        Real.log K_f / (n : ℝ) + -(999 / 1000) * χ₀ := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hbd_n : norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) Y) ≤
        K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) := by
      rw [cocycleProdGen_eq_scheduleLiftDerivIter A d z z_lift hz n,
        ← sineDerivProd_eq_scheduleLiftDerivIter]
      exact hY n
    have hlog := Real.log_le_log (hY_ne n) hbd_n
    rw [Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp] at hlog
    calc Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) Y)) /
            (n : ℝ)
        ≤ (Real.log K_f + -(999 / 1000) * χ₀ * (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog hn_pos.le
      _ = Real.log K_f / (n : ℝ) + -(999 / 1000) * χ₀ := by
          rw [add_div, mul_div_cancel_right₀ _ hn_pos.ne']
  have hinv : Tendsto (fun n : ℕ => Real.log K_f / (n : ℝ)) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log K_f)
    rw [mul_zero] at h0
    exact h0.congr fun n => by simp [div_eq_mul_inv, Function.comp]
  have hlim_rhs : Tendsto (fun n : ℕ => Real.log K_f / (n : ℝ) + -(999 / 1000) * χ₀)
      atTop (𝓝 (0 + -(999 / 1000) * χ₀)) :=
    hinv.add tendsto_const_nhds
  have hineq := le_of_tendsto_of_tendsto hreg.2.2.2.1 hlim_rhs hle_ev
  linarith

/-- Automatic lower bound `(2 * K_B ^ 2 * K_f)⁻¹ * exp (-1.001 * χ₀ * n) ≤ norm2 (matApp B Y_n)`
from `d₀ * det2 E Y = 1` (`|d₀| ≤ K_B`) and `1.001 * χ₀` forward bound on `E_n`. -/
lemma frame_vel_lower_bound {K_seq : ℤ → ℝ} {z₀ E Y : ℝ × ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} {d₀ K_B K_f χ₀ : ℝ}
    (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hd₀_hi : |d₀| ≤ K_B) (hbr : d₀ * det2 E Y = 1)
    (hB_lo : ∀ y : ℝ × ℝ, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp B y))
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd K_seq z₀ n) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ))) (n : ℕ) :
    (2 * K_B ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (n : ℝ)) ≤
      norm2 (matApp B (matApp (sineDerivProd K_seq z₀ n) Y)) := by
  set E_n := matApp (sineDerivProd K_seq z₀ n) E
  set Y_n := matApp (sineDerivProd K_seq z₀ n) Y
  have hbr_n : d₀ * det2 E_n Y_n = 1 := by
    dsimp [E_n, Y_n]; rw [det2_matApp, det_sineDerivProd, one_mul]; exact hbr
  have hdet_cs : |det2 E_n Y_n| ≤ norm2 E_n * norm2 Y_n := by
    have hns_nn : 0 ≤ normSq2 E_n := by dsimp [normSq2]; positivity
    rw [← Real.sqrt_sq_eq_abs, norm2, norm2, ← Real.sqrt_mul hns_nn]
    apply Real.sqrt_le_sqrt
    dsimp [det2, normSq2]
    nlinarith [sq_nonneg (E_n.1 * Y_n.1 + E_n.2 * Y_n.2)]
  have h1 : 1 ≤ K_B * (K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ))) * norm2 Y_n := by
    have hEq : (1 : ℝ) = |d₀ * det2 E_n Y_n| := by rw [hbr_n]; norm_num
    rw [hEq, abs_mul]
    calc |d₀| * |det2 E_n Y_n|
        ≤ K_B * (norm2 E_n * norm2 Y_n) :=
          mul_le_mul hd₀_hi hdet_cs (abs_nonneg _) (by positivity)
      _ = (K_B * norm2 E_n) * norm2 Y_n := by ring
      _ ≤ (K_B * (K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))) * norm2 Y_n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE n) (by positivity))
            (Real.sqrt_nonneg _)
  have hfac_pos : 0 < (2 * K_B ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (n : ℝ)) := by
    positivity
  have hYn_lo : (K_B * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (n : ℝ)) ≤ norm2 Y_n := by
    have hmul := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ (K_B * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (n : ℝ)))
    have hKB_ne : K_B ≠ 0 := by linarith
    have hKf_ne : K_f ≠ 0 := by linarith
    have hex_prod : Real.exp (-(1001 / 1000) * χ₀ * (n : ℝ)) *
        Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)) = 1 := by
      rw [← Real.exp_add, show -(1001 / 1000) * χ₀ * (n : ℝ) + (1001 / 1000) * χ₀ * (n : ℝ) = 0
        by ring, Real.exp_zero]
    have hrhs : ((K_B * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (n : ℝ))) *
        (K_B * (K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ))) * norm2 Y_n) = norm2 Y_n := by
      calc _ = ((K_B * K_f)⁻¹ * (K_B * K_f)) *
            (Real.exp (-(1001 / 1000) * χ₀ * (n : ℝ)) *
              Real.exp ((1001 / 1000) * χ₀ * (n : ℝ))) * norm2 Y_n := by ring
        _ = 1 * 1 * norm2 Y_n := by
            rw [inv_mul_cancel₀ (mul_ne_zero hKB_ne hKf_ne), hex_prod]
        _ = norm2 Y_n := by ring
    rw [mul_one, hrhs] at hmul
    exact hmul
  calc (2 * K_B ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (n : ℝ))
      = (2 * K_B)⁻¹ * ((K_B * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (n : ℝ))) := by
        have hKB_ne : K_B ≠ 0 := by linarith
        have hKf_ne : K_f ≠ 0 := by linarith
        field_simp [hKB_ne, hKf_ne]
    _ ≤ (2 * K_B)⁻¹ * norm2 Y_n := mul_le_mul_of_nonneg_left hYn_lo (by positivity)
    _ ≤ norm2 (matApp B Y_n) := hB_lo Y_n

lemma binCQuad_nonneg {K_B K_f A_hi d_max χ₀ : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) :
    0 ≤ binCQuad K_B K_f A_hi d_max χ₀ := by
  have hrat : Real.exp (-(997 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : 0 < (1 - Real.exp (-(997 / 1000) * χ₀))⁻¹ := inv_pos.mpr (sub_pos.mpr hrat)
  dsimp [binCQuad, binCT, binCNl, binSm]; positivity

lemma binCw2All_nonneg {K_max K_f C_q : ℝ}
    (hKm : 0 ≤ K_max) (_hKf : 0 ≤ K_f) (hCq : 0 ≤ C_q) (χ₀ : ℝ) (i_cut : ℕ) :
    0 ≤ binCw2All K_max K_f C_q χ₀ i_cut := by
  dsimp [binCw2All]; positivity

attribute [local irreducible] binCQuad binCw2All

noncomputable def binCutoffShear (K_B K_f A_hi d_max χ₀ R C_q : ℝ) : ℕ :=
  max (binCutoffZ K_B K_f A_hi d_max χ₀ R C_q)
    (⌈Real.log (max 1 (1440 * K_B ^ 3 * K_f * C_q)) / ((195 / 1000) * χ₀)⌉₊ + 1)

/-- Single-curve tail velocity upper bound, quadratic nonvanishing/lower bound, and complex cosine
bound on `closedBall 0 (2 * R_j)` for `j ≥ binCutoffShear`. -/
lemma single_curve_tail_quad_lower (D : RegularOrbitData)
    {B : Matrix (Fin 2) (Fin 2) ℝ} {K_B K_f A_hi d_max χ₀ R C_q : ℝ} {j : ℕ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (_hAhi : 1 ≤ A_hi) (_hd1 : 1 ≤ d_max)
    (_hR : 0 < R) (hCq : 0 ≤ C_q)
    (hj : binCutoffShear K_B K_f A_hi d_max χ₀ R C_q ≤ j)
    (hd₀_hi : |D.d₀| ≤ K_B)
    (hB_hi : ∀ v : ℂ × ℂ, ‖matAppC B v‖ ≤ K_B * ‖v‖)
    (hB_lo : ∀ y : ℝ × ℝ, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp B y))
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hZ_bd : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
      ‖D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j)‖ ≤ 1 ∧
      ‖(D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j)) -
          w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ j) D.Y)‖ ≤
        C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ)))
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (2 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ)))) :
    ‖deriv (D.Γ_C (j : ℤ)) w‖ ≤ (K_f + 90 * C_q) * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) ∧
    (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀ * (j : ℝ)) ≤
      ‖qComplex B (D.Γ_C (j : ℤ)) w‖ ∧
    qComplex B (D.Γ_C (j : ℤ)) w ≠ 0 ∧
    ‖Complex.cos (D.Γ_C (j : ℤ) w).1‖ ≤ Real.exp 1 := by
  set R_j := Real.exp ((800 / 1000) * χ₀ * (j : ℝ))
  have hRj_pos : 0 < R_j := Real.exp_pos _
  have hχj : 0 ≤ χ₀ * (j : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg j)
  set Y_j := matApp (sineDerivProd D.K_seq D.z₀ j) D.Y
  set z_j := sineOrbit D.K_seq D.z₀ j
  let F_q : ℂ → ℂ × ℂ := fun ζ => (D.Γ_C (j : ℤ) ζ - toC2 z_j) - ζ • toC2 Y_j
  have hFq_diff : Differentiable ℂ F_q :=
    ((D.differentiable_Γ_C (j : ℤ)).sub (differentiable_const _)).sub
      (differentiable_id.smul_const _)
  have hFq_bd : ∀ ζ ∈ ball (0 : ℂ) (2 * R_j + R_j),
      ‖F_q ζ‖ ≤ (9 * C_q * R_j ^ 2) * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ)) := by
    intro ζ hζ
    have hζ_le : ‖ζ‖ ≤ 3 * R_j := by
      have : ‖ζ‖ < 2 * R_j + R_j := by simpa [mem_ball, dist_zero_right] using hζ
      linarith
    have hζ_4 : ζ ∈ ball (0 : ℂ) (4 * R_j) := by
      rw [mem_ball, dist_zero_right]; linarith
    have hq := (hZ_bd ζ hζ_4).2
    have hsq : ‖ζ‖ ^ 2 ≤ 9 * R_j ^ 2 := by
      calc ‖ζ‖ ^ 2 ≤ (3 * R_j) ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) hζ_le
        _ = 9 * R_j ^ 2 := by ring
    calc ‖F_q ζ‖ ≤ C_q * (9 * R_j ^ 2) * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ)) :=
          hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hCq)
            (Real.exp_nonneg _))
      _ = _ := by ring
  have hcau := (cauchy_deriv_shifted_le (by positivity) hRj_pos (by positivity)
    hFq_diff.differentiableOn hFq_bd hw).1
  have hdFq_eq : deriv F_q w = deriv (D.Γ_C (j : ℤ)) w - toC2 Y_j := by
    have hd1 := (D.differentiable_Γ_C (j : ℤ) w).hasDerivAt.sub_const (toC2 z_j)
    have hd2 : HasDerivAt (fun ζ : ℂ => ζ • toC2 Y_j) (toC2 Y_j) w := by
      simpa using (hasDerivAt_id w).smul_const (toC2 Y_j)
    exact (hd1.sub hd2).deriv
  have herr_d : ‖deriv (D.Γ_C (j : ℤ)) w - toC2 Y_j‖ ≤
      90 * C_q * Real.exp (-(1196 / 1000) * χ₀ * (j : ℝ)) := by
    rw [← hdFq_eq]
    refine hcau.trans (le_of_eq ?_)
    have hRj_ne : R_j ≠ 0 := hRj_pos.ne'
    have hdiv : (10 / R_j) * ((9 * C_q * R_j ^ 2) * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ))) =
        90 * C_q * (R_j * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ))) := by
      field_simp [hRj_ne]; ring
    rw [hdiv]; dsimp [R_j]; rw [← Real.exp_add]; congr 1; ring
  have hd_bd : ‖deriv (D.Γ_C (j : ℤ)) w‖ ≤
      (K_f + 90 * C_q) * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) := by
    have htri : ‖deriv (D.Γ_C (j : ℤ)) w‖ ≤
        ‖deriv (D.Γ_C (j : ℤ)) w - toC2 Y_j‖ + ‖toC2 Y_j‖ := by
      simpa using norm_add_le (deriv (D.Γ_C (j : ℤ)) w - toC2 Y_j) (toC2 Y_j)
    have hex : Real.exp (-(1196 / 1000) * χ₀ * (j : ℝ)) ≤
        Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h1 : ‖deriv (D.Γ_C (j : ℤ)) w - toC2 Y_j‖ ≤
        90 * C_q * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) :=
      herr_d.trans (mul_le_mul_of_nonneg_left hex (by positivity))
    have h2 : ‖toC2 Y_j‖ ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) :=
      (norm_toC2_le_eucNorm2 Y_j).trans (hY j)
    linarith
  have hBy_lo : (2 * K_B ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (j : ℝ)) ≤
      norm2 (matApp B Y_j) :=
    frame_vel_lower_bound hKB hKf hd₀_hi D.bracket_one hB_lo hE j
  have hsmall_j : 90 * K_B * C_q * Real.exp (-(195 / 1000) * χ₀ * (j : ℝ)) ≤
      (1 / 8 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ := by
    set B_sh := 1440 * K_B ^ 3 * K_f * C_q
    have hj_sh : ⌈Real.log (max 1 B_sh) / ((195 / 1000) * χ₀)⌉₊ + 1 ≤ j :=
      le_trans (le_max_right _ _) hj
    have hlog1 : Real.log (max 1 B_sh) / ((195 / 1000) * χ₀) ≤ (j : ℝ) := by
      calc Real.log (max 1 B_sh) / ((195 / 1000) * χ₀)
          ≤ (⌈Real.log (max 1 B_sh) / ((195 / 1000) * χ₀)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((⌈Real.log (max 1 B_sh) / ((195 / 1000) * χ₀)⌉₊ + 1 : ℕ) : ℝ) := by
            push_cast; linarith
        _ ≤ (j : ℝ) := Nat.cast_le.mpr hj_sh
    have hlog2 : Real.log (max 1 B_sh) ≤ (195 / 1000) * χ₀ * (j : ℝ) := by
      rw [div_le_iff₀ (by linarith)] at hlog1; linarith
    have hex_ge : B_sh ≤ Real.exp ((195 / 1000) * χ₀ * (j : ℝ)) :=
      (le_max_right 1 B_sh).trans
        (by rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 B_sh))]
            exact Real.exp_le_exp.mpr hlog2)
    have hmul := mul_le_mul_of_nonneg_right hex_ge
      (Real.exp_nonneg (-(195 / 1000) * χ₀ * (j : ℝ)))
    rw [← Real.exp_add, show (195 / 1000) * χ₀ * (j : ℝ) + -(195 / 1000) * χ₀ * (j : ℝ) = 0 by ring,
      Real.exp_zero] at hmul
    have hKB_ne : K_B ≠ 0 := by linarith
    have hKf_ne : K_f ≠ 0 := by linarith
    rw [le_mul_inv_iff₀ (by positivity)]
    dsimp [B_sh] at hmul; linarith
  have herr_u : ‖uComplex B (D.Γ_C (j : ℤ)) w - toC2 (matApp B Y_j)‖ ≤
      (1 / 8 : ℝ) * norm2 (matApp B Y_j) := by
    have hsub : uComplex B (D.Γ_C (j : ℤ)) w - toC2 (matApp B Y_j) =
        matAppC B (deriv (D.Γ_C (j : ℤ)) w - toC2 Y_j) := by
      dsimp [uComplex]; rw [toC2_matApp, ← matAppC_sub]
    rw [hsub]
    have hsp : Real.exp (-(1196 / 1000) * χ₀ * (j : ℝ)) =
        Real.exp (-(195 / 1000) * χ₀ * (j : ℝ)) *
          Real.exp (-(1001 / 1000) * χ₀ * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖matAppC B (deriv (D.Γ_C (j : ℤ)) w - toC2 Y_j)‖
        ≤ K_B * (90 * C_q * Real.exp (-(1196 / 1000) * χ₀ * (j : ℝ))) :=
          (hB_hi _).trans (mul_le_mul_of_nonneg_left herr_d (by linarith))
      _ = (90 * K_B * C_q * Real.exp (-(195 / 1000) * χ₀ * (j : ℝ))) *
            Real.exp (-(1001 / 1000) * χ₀ * (j : ℝ)) := by rw [hsp]; ring
      _ ≤ ((1 / 8 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹) *
            Real.exp (-(1001 / 1000) * χ₀ * (j : ℝ)) :=
          mul_le_mul_of_nonneg_right hsmall_j (Real.exp_nonneg _)
      _ = (1 / 8 : ℝ) * ((2 * K_B ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (j : ℝ))) := by
          ring
      _ ≤ (1 / 8 : ℝ) * norm2 (matApp B Y_j) :=
          mul_le_mul_of_nonneg_left hBy_lo (by norm_num)
  have hQ_close := norm_quad_ge_of_close herr_u
  change (1 / 4 : ℝ) * normSq2 (matApp B Y_j) ≤ ‖qComplex B (D.Γ_C (j : ℤ)) w‖ at hQ_close
  have hQ_lo : (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 *
      Real.exp (-(2002 / 1000) * χ₀ * (j : ℝ)) ≤ ‖qComplex B (D.Γ_C (j : ℤ)) w‖ := by
    have hsq : ((2 * K_B ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (j : ℝ))) ^ 2 ≤
        normSq2 (matApp B Y_j) := by
      rw [← sq_norm2]
      exact pow_le_pow_left₀ (by positivity) hBy_lo 2
    have hex2 : ((2 * K_B ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (j : ℝ))) ^ 2 =
        (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀ * (j : ℝ)) := by
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hex2] at hsq
    linarith
  have hQ_ne : qComplex B (D.Γ_C (j : ℤ)) w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hQ_lo
    have : 0 < (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 *
        Real.exp (-(2002 / 1000) * χ₀ * (j : ℝ)) := by positivity
    linarith
  have hcos_le : ‖Complex.cos (D.Γ_C (j : ℤ) w).1‖ ≤ Real.exp 1 := by
    apply norm_complex_cos_le_exp_strip
    have hw_4 : w ∈ ball (0 : ℂ) (4 * R_j) := by
      have hw_le : ‖w‖ ≤ 2 * R_j := by simpa using hw
      rw [mem_ball, dist_zero_right]; linarith
    have him_eq : (D.Γ_C (j : ℤ) w).1.im = (D.Γ_C (j : ℤ) w - toC2 z_j).1.im := by
      simp [toC2]
    rw [him_eq]
    exact ((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans (hZ_bd w hw_4).1
  exact ⟨hd_bd, hQ_lo, hQ_ne, hcos_le⟩

lemma binCutoffShear_ge (K_B K_f A_hi d_max χ₀ R C_q : ℝ) :
    binCutoff K_B K_f A_hi d_max χ₀ R ≤ binCutoffZ K_B K_f A_hi d_max χ₀ R C_q ∧
    binCutoff K_B K_f A_hi d_max χ₀ R ≤ binCutoffShear K_B K_f A_hi d_max χ₀ R C_q ∧
    binCutoffZ K_B K_f A_hi d_max χ₀ R C_q ≤ binCutoffShear K_B K_f A_hi d_max χ₀ R C_q :=
  ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_left _ _), le_max_left _ _⟩

attribute [local irreducible] binCutoff binCutoffZ
attribute [irreducible] binCutoffShear

noncomputable def binCShearTail (K_B K_f A_hi d_max χ₀ R C_q C_w2 : ℝ) : ℝ :=
  let M_v0 := K_f + 90 * C_q
  let C_dv0 := 10 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Real.exp ((30 / 1000) * χ₀)
  let η_0 := (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)
  let M_c0 := compBoundConst K_B M_v0 η_0
  let L_c0 := compLipConst K_B M_v0 C_dv0 η_0
  let C_dcos0 := Real.exp 1 * (binCTrig K_B K_f A_hi d_max χ₀ +
    2 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2)
  let C_ΔU0 := shearBilinLipConst K_B (A_hi * d_max) d_max M_c0 L_c0 (Real.exp 1) C_dcos0
  200 * C_ΔU0 * R ^ 5

lemma binCShearTail_nonneg {K_B K_f A_hi d_max χ₀ R C_q C_w2 : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hR : 0 < R) (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2) :
    0 ≤ binCShearTail K_B K_f A_hi d_max χ₀ R C_q C_w2 := by
  have h1 := binCTrig_pos hχ₀ hKB hKf hAhi hd1
  have h2 := binCDZ_nonneg hχ₀ hKB hKf hAhi hd1 hCq hCw2
  have hMc0 := compBoundConst_nonneg (K_B := K_B) (M_v := K_f + 90 * C_q)
    (η_Q := (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀))
    (by linarith) (by positivity) (by positivity)
  have hLc0 := compLipConst_nonneg (K_B := K_B) (M_v := K_f + 90 * C_q)
    (C_dv := 10 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Real.exp ((30 / 1000) * χ₀))
    (η_Q := (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀))
    (by linarith) (by positivity) (by positivity) (by positivity)
  have hsh := shearBilinLipConst_nonneg (K_B := K_B) (K_max := A_hi * d_max) (d_max := d_max)
    (M_cos := Real.exp 1)
    (C_dcos := Real.exp 1 * (binCTrig K_B K_f A_hi d_max χ₀ +
      2 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2))
    (by linarith) (by positivity) (by linarith) hMc0 hLc0 (Real.exp_nonneg 1) (by positivity)
  dsimp [binCShearTail]; positivity

/-- Shared bin wrapper extracting single-curve `Z_c` bounds and two-curve `Z_c' - Z_c` bounds for
all `j ≥ binCutoffZ` for two `CanonicalStableCurve`s in the same bin (with opaque `D, D'`). -/
lemma two_curve_bin_Z_diff {d : SineSchedule} {i₀ : Fin d.period}
    {K_B K_f A_hi d_max χ₀ R C_q C_w2 Δ_jet : ℝ}
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hR : 0 < R) (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2)
    (hd_bd : ∀ n : ℕ, |d.entry n| ≤ d_max)
    {A A' : ℝ} (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (hA'_pos : 0 < A') (hA'_hi : A' ≤ A_hi)
    {z_lift z_lift' E Y E' Y' : ℝ × ℝ} {χ χ' : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hreg' : IsScheduleRegular A' d (i₀, radianLiftProj z_lift') E' Y' χ')
    (hB_det : (B_fam A).det ≠ 0) (hB'_det : (B_fam A').det ≠ 0)
    (hbr : (B_fam A).det * det2 E Y = 1) (hbr' : (B_fam A').det * det2 E' Y' = 1)
    (hd₀_hi : |(B_fam A).det| ≤ K_B) (hd₀'_hi : |(B_fam A').det| ≤ K_B)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
    (C' : CanonicalStableCurve A' d i₀.val z_lift' E' Y' (B_fam A').det)
    {D D' : RegularOrbitData}
    (hD : D = mkRegularOrbitData hA_pos hB_det (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr)
    (hD' : D' = mkRegularOrbitData hA'_pos hB'_det (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr')
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift n) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift n) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hE' : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A' d i₀.val) z_lift' n) E') ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY' : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A' d i₀.val) z_lift' n) Y') ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hCq_eq : C_q = binCQuad K_B K_f A_hi d_max χ₀)
    (hCw2_eq : C_w2 = binCw2All (A_hi * d_max) K_f C_q χ₀ (binCutoff K_B K_f A_hi d_max χ₀ R))
    (hΔ_jet : |A' - A| + norm2 (z_lift' - z_lift) + norm2 (Y' - Y) +
      (1 / 2 : ℝ) * norm2 ((iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0,
          iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0) -
        (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
          iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)) ≤ Δ_jet) :
    0 ≤ Δ_jet ∧ |A' - A| ≤ Δ_jet ∧
    (∀ j ≥ binCutoff K_B K_f A_hi d_max χ₀ R,
      ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
        ‖D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq z_lift j)‖ ≤ 1 ∧
        ‖(D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq z_lift j)) -
            w • toC2 (matApp (sineDerivProd D.K_seq z_lift j) Y)‖ ≤
          C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ))) ∧
    (∀ j ≥ binCutoff K_B K_f A_hi d_max χ₀ R,
      ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
        ‖D'.Γ_C (j : ℤ) w - toC2 (sineOrbit D'.K_seq z_lift' j)‖ ≤ 1 ∧
        ‖(D'.Γ_C (j : ℤ) w - toC2 (sineOrbit D'.K_seq z_lift' j)) -
            w • toC2 (matApp (sineDerivProd D'.K_seq z_lift' j) Y')‖ ≤
          C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ))) ∧
    (∀ j ≥ binCutoffZ K_B K_f A_hi d_max χ₀ R C_q,
      ∀ w ∈ ball (0 : ℂ) (3 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
        ‖(D'.Γ_C (j : ℤ) w - toC2 (sineOrbit D'.K_seq z_lift' j)) -
            (D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq z_lift j))‖ ≤
          binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet *
            Real.exp ((830 / 1000) * χ₀ * (j : ℝ))) := by
  subst hD; subst hD'
  have hχ_lo : (999 / 1000) * χ₀ ≤ χ := regular_exponent_ge_of_decay hKf rfl hreg hY
  have hχ'_lo : (999 / 1000) * χ₀ ≤ χ' := regular_exponent_ge_of_decay hKf rfl hreg' hY'
  set i_cut := binCutoff K_B K_f A_hi d_max χ₀ R
  obtain ⟨hZ_ub, _⟩ := uniform_bin_single_curve (z := (i₀, radianLiftProj z_lift))
    hA_pos hA_hi hB_det hd₀_hi hχ₀ hχ_lo hKB hKf hAhi hd1 hR (fun n => hd_bd _) rfl hreg hbr hE hY
  obtain ⟨hZ'_ub, _⟩ := uniform_bin_single_curve (z := (i₀, radianLiftProj z_lift'))
    hA'_pos hA'_hi hB'_det hd₀'_hi hχ₀ hχ'_lo hKB hKf hAhi hd1 hR (fun n => hd_bd _)
    rfl hreg' hbr' hE' hY'
  set D0 := mkRegularOrbitData hA_pos hB_det (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr
  set D0' := mkRegularOrbitData hA'_pos hB'_det (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr'
  let Z_c : ℕ → ℂ → ℂ × ℂ := fun l w => D0.Γ_C (l : ℤ) w - toC2 (sineOrbit D0.K_seq z_lift l)
  let Z_c' : ℕ → ℂ → ℂ × ℂ := fun l w => D0'.Γ_C (l : ℤ) w - toC2 (sineOrbit D0'.K_seq z_lift' l)
  have hKm1 : 1 ≤ max (A_hi * d_max) K_f := le_trans hKf (le_max_right _ _)
  have hc_bd : ∀ n : ℕ, |d.entry (i₀.val + (n : ℤ)).natAbs| ≤ d_max := fun n => hd_bd _
  have hK_bd : ∀ l : ℕ, |D0.K_seq (l : ℤ)| ≤ max (A_hi * d_max) K_f := fun l => by
    refine le_trans ?_ (le_max_left _ _)
    change |A * d.entry (i₀.val + (l : ℤ)).natAbs| ≤ A_hi * d_max
    rw [abs_mul, abs_of_pos hA_pos]
    exact mul_le_mul hA_hi (hc_bd l) (abs_nonneg _) (by linarith)
  have hK'_bd : ∀ l : ℕ, |D0'.K_seq (l : ℤ)| ≤ max (A_hi * d_max) K_f := fun l => by
    refine le_trans ?_ (le_max_left _ _)
    change |A' * d.entry (i₀.val + (l : ℤ)).natAbs| ≤ A_hi * d_max
    rw [abs_mul, abs_of_pos hA'_pos]
    exact mul_le_mul hA'_hi (hc_bd l) (abs_nonneg _) (by linarith)
  have hR_ge1 : ∀ l : ℕ, 1 ≤ Real.exp ((800 / 1000) * χ₀ * (l : ℝ)) := fun l =>
    Real.one_le_exp (by have := mul_nonneg hχ₀.le (Nat.cast_nonneg l); linarith)
  have hw2_pack := second_jet_step_and_bound (Γ_r := fun l => D0.Γ (l : ℤ)) (Z_c := Z_c)
    (i_cut := i_cut) hχ₀ hKm1 hCq hK_bd
    (fun l => (hY l).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
    (fun l => ((D0.differentiable_Γ_C (l : ℤ)).sub (differentiable_const _)).differentiableOn)
    (fun l s _ => by dsimp [Z_c]; rw [← D0.toC2_Γ]; abel)
    (fun l => by
      change re2 (D0.Γ_C (l : ℤ) 0) = _
      rw [(D0.Γ_C_zero_at_nat l).1, re2_toC2]; rfl)
    (fun l => by
      rw [D0.deriv_Γ_eq_re2 (l : ℤ) 0, Complex.ofReal_zero, (D0.Γ_C_zero_at_nat l).2, re2_toC2]
      rfl)
    (fun l s => by
      rw [show ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 by omega]; exact D0.Γ_transport (l : ℤ) s)
    (fun l hl w hw => by
      have hw4 : w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (l : ℝ))) := by
        rw [mem_ball, dist_zero_right] at hw ⊢; linarith [hR_ge1 l]
      have hq := (hZ_ub l hl l le_rfl w hw4).2.2.1
      rw [← hCq_eq] at hq
      have hw2 : ‖w‖ ^ 2 ≤ 1 := by
        have hw1 : ‖w‖ ≤ 1 := le_of_lt (by simpa [mem_ball, dist_zero_right] using hw)
        calc ‖w‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw1 2
          _ = 1 := one_pow 2
      exact hq.trans (by
        calc C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))
            ≤ C_q * 1 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 hCq) (Real.exp_nonneg _)
          _ = _ := by ring))
  have hw2'_pack := second_jet_step_and_bound (Γ_r := fun l => D0'.Γ (l : ℤ)) (Z_c := Z_c')
    (i_cut := i_cut) hχ₀ hKm1 hCq hK'_bd
    (fun l => (hY' l).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
    (fun l => ((D0'.differentiable_Γ_C (l : ℤ)).sub (differentiable_const _)).differentiableOn)
    (fun l s _ => by dsimp [Z_c']; rw [← D0'.toC2_Γ]; abel)
    (fun l => by
      change re2 (D0'.Γ_C (l : ℤ) 0) = _
      rw [(D0'.Γ_C_zero_at_nat l).1, re2_toC2]; rfl)
    (fun l => by
      rw [D0'.deriv_Γ_eq_re2 (l : ℤ) 0, Complex.ofReal_zero, (D0'.Γ_C_zero_at_nat l).2, re2_toC2]
      rfl)
    (fun l s => by
      rw [show ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 by omega]; exact D0'.Γ_transport (l : ℤ) s)
    (fun l hl w hw => by
      have hw4 : w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (l : ℝ))) := by
        rw [mem_ball, dist_zero_right] at hw ⊢; linarith [hR_ge1 l]
      have hq := (hZ'_ub l hl l le_rfl w hw4).2.2.1
      rw [← hCq_eq] at hq
      have hw2 : ‖w‖ ^ 2 ≤ 1 := by
        have hw1 : ‖w‖ ≤ 1 := le_of_lt (by simpa [mem_ball, dist_zero_right] using hw)
        calc ‖w‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw1 2
          _ = 1 := one_pow 2
      exact hq.trans (by
        calc C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))
            ≤ C_q * 1 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 hCq) (Real.exp_nonneg _)
          _ = _ := by ring))
  let w2 : ℕ → ℝ × ℝ := fun l =>
    ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D0.Γ (l : ℤ) s).1) 0,
      (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D0.Γ (l : ℤ) s).2) 0)
  let w2' : ℕ → ℝ × ℝ := fun l =>
    ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D0'.Γ (l : ℤ) s).1) 0,
      (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D0'.Γ (l : ℤ) s).2) 0)
  have hC0_eq : C.Γ 0 = D0.Γ 0 :=
    funext (canonicalCurve_unique hA_pos hB_det (z := (i₀, radianLiftProj z_lift))
      rfl hreg hbr C (mkCanonicalCurve hA_pos hB_det rfl hreg hbr) 0)
  have hC0'_eq : C'.Γ 0 = D0'.Γ 0 :=
    funext (canonicalCurve_unique hA'_pos hB'_det (z := (i₀, radianLiftProj z_lift'))
      rfl hreg' hbr' C' (mkCanonicalCurve hA'_pos hB'_det rfl hreg' hbr') 0)
  have hΔ_w2 : |A' - A| + norm2 (z_lift' - z_lift) + norm2 (Y' - Y) +
      norm2 (w2' 0 - w2 0) ≤ Δ_jet := by
    have hw2_0 : norm2 (w2' 0 - w2 0) =
        (1 / 2 : ℝ) * norm2 ((iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0,
            iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0) -
          (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
            iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)) := by
      rw [hC0_eq, hC0'_eq]
      have hsm : w2' 0 - w2 0 = (1 / 2 : ℝ) •
          ((iteratedDeriv 2 (fun s => (D0'.Γ 0 s).1) 0,
              iteratedDeriv 2 (fun s => (D0'.Γ 0 s).2) 0) -
            (iteratedDeriv 2 (fun s => (D0.Γ 0 s).1) 0,
              iteratedDeriv 2 (fun s => (D0.Γ 0 s).2) 0)) := by
        ext <;> simp [w2', w2] <;> ring
      rw [hsm, norm2_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hw2_0]; exact hΔ_jet
  have hΔ_nn : 0 ≤ Δ_jet :=
    le_trans (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hΔ_w2
  have hA_le : |A' - A| ≤ Δ_jet := by
    have := Real.sqrt_nonneg (normSq2 (z_lift' - z_lift))
    have := Real.sqrt_nonneg (normSq2 (Y' - Y))
    have := Real.sqrt_nonneg (normSq2 (w2' 0 - w2 0))
    dsimp [norm2] at hΔ_w2; linarith
  have hAd_ge1 : 1 ≤ A_hi * d_max := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ A_hi * d_max := mul_le_mul hAhi hd1 zero_le_one (by linarith)
  have hw2_all : ∀ l : ℕ, norm2 (w2 l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by
    rw [hCw2_eq]
    exact w2_all_bound hχ₀ hAd_ge1 hKf hCq
      (fun l => by
        change |A * d.entry (i₀.val + (l : ℤ)).natAbs| ≤ A_hi * d_max
        rw [abs_mul, abs_of_pos hA_pos]
        exact mul_le_mul hA_hi (hc_bd l) (abs_nonneg _) (by linarith))
      hY hw2_pack.1 hw2_pack.2.1
  have hw2'_all : ∀ l : ℕ, norm2 (w2' l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by
    rw [hCw2_eq]
    exact w2_all_bound hχ₀ hAd_ge1 hKf hCq
      (fun l => by
        change |A' * d.entry (i₀.val + (l : ℤ)).natAbs| ≤ A_hi * d_max
        rw [abs_mul, abs_of_pos hA'_pos]
        exact mul_le_mul hA'_hi (hc_bd l) (abs_nonneg _) (by linarith))
      hY' hw2'_pack.1 hw2'_pack.2.1
  refine ⟨hΔ_nn, hA_le,
    fun j hj w hw => ⟨(hZ_ub j hj j le_rfl w hw).1, by rw [hCq_eq]; exact (hZ_ub j hj j le_rfl w hw).2.2.1⟩,
    fun j hj w hw => ⟨(hZ'_ub j hj j le_rfl w hw).1, by rw [hCq_eq]; exact (hZ'_ub j hj j le_rfl w hw).2.2.1⟩,
    fun j hj w hw => ?_⟩
  exact two_curve_Z_diff_bound (c_seq := fun m => d.entry (i₀.val + m).natAbs)
    (Z_c := Z_c) (Z_c' := Z_c')
    hχ₀ hKB hKf hAhi hd1 hR hCq hCw2 le_rfl hj hc_bd
    hA_pos hA_hi hA'_pos hA'_hi hB_det hd₀_hi hbr hB'_det hd₀'_hi hbr'
    hE hY hE' hY'
    (fun l ζ => by
      dsimp only [Z_c]
      rw [show ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 by omega, D0.Γ_C_step (l : ℤ)]
      change toC2 (sineOrbit D0.K_seq z_lift (l + 1)) +
          (sineStepC D0.K_seq (l : ℤ) (D0.Γ_C (l : ℤ) ζ) -
            toC2 (sineOrbit D0.K_seq z_lift (l + 1))) =
        sineStepC D0.K_seq (l : ℤ)
          (toC2 (sineOrbit D0.K_seq z_lift l) +
            (D0.Γ_C (l : ℤ) ζ - toC2 (sineOrbit D0.K_seq z_lift l)))
      rw [add_sub_cancel, add_sub_cancel])
    (fun l ζ => by
      dsimp only [Z_c']
      rw [show ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 by omega, D0'.Γ_C_step (l : ℤ)]
      change toC2 (sineOrbit D0'.K_seq z_lift' (l + 1)) +
          (sineStepC D0'.K_seq (l : ℤ) (D0'.Γ_C (l : ℤ) ζ) -
            toC2 (sineOrbit D0'.K_seq z_lift' (l + 1))) =
        sineStepC D0'.K_seq (l : ℤ)
          (toC2 (sineOrbit D0'.K_seq z_lift' l) +
            (D0'.Γ_C (l : ℤ) ζ - toC2 (sineOrbit D0'.K_seq z_lift' l)))
      rw [add_sub_cancel, add_sub_cancel])
    hw2_pack.1 hw2'_pack.1 hw2_pack.2.1 hw2'_pack.2.1 hw2_all hw2'_all
    (fun m hm ζ hζ => by
      obtain ⟨h1, h2, h3, _⟩ := hZ_ub m
        (le_trans (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).1 (le_trans hj hm)) m le_rfl ζ hζ
      rw [← hCq_eq] at h3; exact ⟨h1, h2, h3⟩)
    (fun m hm ζ hζ => by
      obtain ⟨h1, h2, h3, _⟩ := hZ'_ub m
        (le_trans (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).1 (le_trans hj hm)) m le_rfl ζ hζ
      rw [← hCq_eq] at h3; exact ⟨h1, h2, h3⟩)
    hΔ_w2 hw

/-- Pointwise holomorphic bound `‖U_C' w - U_C w‖ ≤ C_ΔU0 * exp (3.039 * χ₀ * i) * Δ_jet`
on `ball 0 (2 * R_i)` for opaque `D, D' : RegularOrbitData` (`i ≥ binCutoffShear`). -/
lemma two_curve_shear_tail_pointwise (D D' : RegularOrbitData)
    {c_seq : ℤ → ℝ} {B B' : Matrix (Fin 2) (Fin 2) ℝ}
    {A A' K_B K_f A_hi d_max χ₀ R C_q C_w2 Δ_jet : ℝ} {i : ℕ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hR : 0 < R) (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2)
    (hi : binCutoffShear K_B K_f A_hi d_max χ₀ R C_q ≤ i)
    (hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max)
    (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (hA'_pos : 0 < A') (hA'_hi : A' ≤ A_hi)
    (hK_eq : D.K_seq = fun m => A * c_seq m)
    (hK'_eq : D'.K_seq = fun m => A' * c_seq m)
    (hΔ_nn : 0 ≤ Δ_jet) (hA_le : |A' - A| ≤ Δ_jet)
    (hΔ1 : |A' - A| + norm2 (D'.z₀ - D.z₀) + norm2 (D'.Y - D.Y) ≤ Δ_jet)
    (hd₀_eq : D.d₀ = B.det) (hd₀'_eq : D'.d₀ = B'.det)
    (hd₀_hi : |B.det| ≤ K_B) (hd₀'_hi : |B'.det| ≤ K_B)
    (hB_hi : ∀ v, ‖matAppC B v‖ ≤ K_B * ‖v‖) (hB'_hi : ∀ v, ‖matAppC B' v‖ ≤ K_B * ‖v‖)
    (hBi_hi : ∀ v, ‖matAppC B⁻¹ v‖ ≤ K_B * ‖v‖) (hBi'_hi : ∀ v, ‖matAppC B'⁻¹ v‖ ≤ K_B * ‖v‖)
    (hB_lo : ∀ y, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp B y))
    (hB'_lo : ∀ y, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp B' y))
    (hBdet_lip : |B'.det - B.det| ≤ K_B * |A' - A|)
    (hB_lip : ∀ v, ‖matAppC B' v - matAppC B v‖ ≤ K_B * |A' - A| * ‖v‖)
    (hBi_lip : ∀ v, ‖matAppC B'⁻¹ v - matAppC B⁻¹ v‖ ≤ K_B * |A' - A| * ‖v‖)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hE' : ∀ n : ℕ, norm2 (matApp (sineDerivProd D'.K_seq D'.z₀ n) D'.E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY' : ∀ n : ℕ, norm2 (matApp (sineDerivProd D'.K_seq D'.z₀ n) D'.Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hZ_1 : ∀ j ≥ binCutoff K_B K_f A_hi d_max χ₀ R,
      ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
        ‖D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j)‖ ≤ 1 ∧
        ‖(D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j)) -
            w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ j) D.Y)‖ ≤
          C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ)))
    (hZ'_1 : ∀ j ≥ binCutoff K_B K_f A_hi d_max χ₀ R,
      ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
        ‖D'.Γ_C (j : ℤ) w - toC2 (sineOrbit D'.K_seq D'.z₀ j)‖ ≤ 1 ∧
        ‖(D'.Γ_C (j : ℤ) w - toC2 (sineOrbit D'.K_seq D'.z₀ j)) -
            w • toC2 (matApp (sineDerivProd D'.K_seq D'.z₀ j) D'.Y)‖ ≤
          C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ)))
    (hZ_diff : ∀ j ≥ binCutoffZ K_B K_f A_hi d_max χ₀ R C_q,
      ∀ w ∈ ball (0 : ℂ) (3 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
        ‖(D'.Γ_C (j : ℤ) w - toC2 (sineOrbit D'.K_seq D'.z₀ j)) -
            (D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j))‖ ≤
          binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet *
            Real.exp ((830 / 1000) * χ₀ * (j : ℝ))) :
    DifferentiableOn ℂ (shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)))
      (ball (0 : ℂ) (2 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ)))) ∧
    DifferentiableOn ℂ (shearStepComplex B' D'.K_seq (i : ℤ) (D'.Γ_C (i : ℤ)) (D'.Γ_C ((i : ℤ) + 1)))
      (ball (0 : ℂ) (2 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ)))) ∧
    ∀ w ∈ ball (0 : ℂ) (2 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
      ‖shearStepComplex B' D'.K_seq (i : ℤ) (D'.Γ_C (i : ℤ)) (D'.Γ_C ((i : ℤ) + 1)) w -
          shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)) w‖ ≤
        (shearBilinLipConst K_B (A_hi * d_max) d_max
          (compBoundConst K_B (K_f + 90 * C_q)
            ((1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)))
          (compLipConst K_B (K_f + 90 * C_q)
            (10 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Real.exp ((30 / 1000) * χ₀))
            ((1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)))
          (Real.exp 1)
          (Real.exp 1 * (binCTrig K_B K_f A_hi d_max χ₀ +
            2 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2)) *
          Real.exp ((3039 / 1000) * χ₀ * (i : ℝ))) * Δ_jet := by
  have hi_Z : binCutoffZ K_B K_f A_hi d_max χ₀ R C_q ≤ i :=
    le_trans (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).2.2 hi
  have hi_cut : binCutoff K_B K_f A_hi d_max χ₀ R ≤ i :=
    le_trans (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).2.1 hi
  set R_i := Real.exp ((800 / 1000) * χ₀ * (i : ℝ))
  have hχi : 0 ≤ χ₀ * (i : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg i)
  have hCDZ_nn := binCDZ_nonneg hχ₀ hKB hKf hAhi hd1 hCq hCw2
  have hCTrig_pos := binCTrig_pos hχ₀ hKB hKf hAhi hd1
  set M_v0 := K_f + 90 * C_q
  set C_dv0 := 10 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Real.exp ((30 / 1000) * χ₀)
  set η_0 := (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)
  have hdate_bd : ∀ j : ℕ, i ≤ j → j ≤ i + 1 →
      ∀ w ∈ closedBall (0 : ℂ) (2 * R_i),
        ‖deriv (D.Γ_C (j : ℤ)) w‖ ≤ M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) ∧
        ‖deriv (D'.Γ_C (j : ℤ)) w‖ ≤ M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) ∧
        η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤
          ‖qComplex B (D.Γ_C (j : ℤ)) w‖ ∧
        η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤
          ‖qComplex B' (D'.Γ_C (j : ℤ)) w‖ ∧
        qComplex B (D.Γ_C (j : ℤ)) w ≠ 0 ∧
        qComplex B' (D'.Γ_C (j : ℤ)) w ≠ 0 ∧
        ‖Complex.cos (D.Γ_C (j : ℤ) w).1‖ ≤ Real.exp 1 ∧
        ‖Complex.cos (D'.Γ_C (j : ℤ) w).1‖ ≤ Real.exp 1 ∧
        ‖deriv (D'.Γ_C (j : ℤ)) w - deriv (D.Γ_C (j : ℤ)) w‖ ≤
          (C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ))) * Δ_jet := by
    intro j hji hj1 w hw
    set R_j := Real.exp ((800 / 1000) * χ₀ * (j : ℝ))
    have hRj_pos : 0 < R_j := Real.exp_pos _
    have hij_le : (j : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hj1
    have hij_ge : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hji
    have hRi_Rj : R_i ≤ R_j :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hij_ge (by positivity))
    have hw_j : w ∈ closedBall (0 : ℂ) (2 * R_j) :=
      closedBall_subset_closedBall (by linarith) hw
    have hq1 := single_curve_tail_quad_lower D hχ₀ hKB hKf hAhi hd1 hR hCq
      (le_trans hi hji) (by rw [hd₀_eq]; exact hd₀_hi) hB_hi hB_lo hE hY
      (hZ_1 j (le_trans hi_cut hji)) hw_j
    have hq2 := single_curve_tail_quad_lower D' hχ₀ hKB hKf hAhi hd1 hR hCq
      (le_trans hi hji) (by rw [hd₀'_eq]; exact hd₀'_hi) hB'_hi hB'_lo hE' hY'
      (hZ'_1 j (le_trans hi_cut hji)) hw_j
    have hex_v : Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) ≤
        Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hij_ge (by positivity : 0 ≤ (999 / 1000) * χ₀)
      linarith
    have hex_q : Real.exp (-(2002 / 1000) * χ₀) * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤
        Real.exp (-(2002 / 1000) * χ₀ * (j : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hij_le (by positivity : 0 ≤ (2002 / 1000) * χ₀)
      linarith
    let F_d : ℂ → ℂ × ℂ := fun ζ =>
      (D'.Γ_C (j : ℤ) ζ - toC2 (sineOrbit D'.K_seq D'.z₀ j)) -
        (D.Γ_C (j : ℤ) ζ - toC2 (sineOrbit D.K_seq D.z₀ j))
    have hFd_diff : Differentiable ℂ F_d :=
      ((D'.differentiable_Γ_C (j : ℤ)).sub (differentiable_const _)).sub
        ((D.differentiable_Γ_C (j : ℤ)).sub (differentiable_const _))
    have hFd_bd : ∀ ζ ∈ ball (0 : ℂ) (2 * R_j + R_j),
        ‖F_d ζ‖ ≤ binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet *
          Real.exp ((830 / 1000) * χ₀ * (j : ℝ)) := by
      intro ζ hζ
      have hζ3 : ζ ∈ ball (0 : ℂ) (3 * R_j) := by
        rw [mem_ball, dist_zero_right] at hζ ⊢; linarith
      exact hZ_diff j (le_trans hi_Z hji) ζ hζ3
    have hcau := (cauchy_deriv_shifted_le (by positivity) hRj_pos (by positivity)
      hFd_diff.differentiableOn hFd_bd hw_j).1
    have hdFd_eq : deriv F_d w = deriv (D'.Γ_C (j : ℤ)) w - deriv (D.Γ_C (j : ℤ)) w := by
      have hd1 := (D'.differentiable_Γ_C (j : ℤ) w).hasDerivAt.sub_const
        (toC2 (sineOrbit D'.K_seq D'.z₀ j))
      have hd2 := (D.differentiable_Γ_C (j : ℤ) w).hasDerivAt.sub_const
        (toC2 (sineOrbit D.K_seq D.z₀ j))
      exact (hd1.sub hd2).deriv
    have hdv_bd : ‖deriv (D'.Γ_C (j : ℤ)) w - deriv (D.Γ_C (j : ℤ)) w‖ ≤
        (C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ))) * Δ_jet := by
      rw [← hdFd_eq]
      have hdiv : (10 / R_j) * (binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet *
            Real.exp ((830 / 1000) * χ₀ * (j : ℝ))) =
          10 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet *
            Real.exp ((30 / 1000) * χ₀ * (j : ℝ)) := by
        calc _ = 10 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet *
              (Real.exp ((830 / 1000) * χ₀ * (j : ℝ)) / R_j) := by ring
          _ = _ := by dsimp [R_j]; rw [← Real.exp_sub]; congr 2; ring
      have hex30 : Real.exp ((30 / 1000) * χ₀ * (j : ℝ)) ≤
          Real.exp ((30 / 1000) * χ₀) * Real.exp ((30 / 1000) * χ₀ * (i : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hij_le (by positivity : 0 ≤ (30 / 1000) * χ₀)
        linarith
      refine hcau.trans ?_
      rw [hdiv]
      calc 10 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet *
              Real.exp ((30 / 1000) * χ₀ * (j : ℝ))
          ≤ 10 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet *
              (Real.exp ((30 / 1000) * χ₀) * Real.exp ((30 / 1000) * χ₀ * (i : ℝ))) :=
            mul_le_mul_of_nonneg_left hex30 (by positivity)
        _ = _ := by dsimp [C_dv0]; ring
    exact ⟨hq1.1.trans (mul_le_mul_of_nonneg_left hex_v (by positivity)),
      hq2.1.trans (mul_le_mul_of_nonneg_left hex_v (by positivity)),
      (by
        calc η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))
            = ((1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2) *
                (Real.exp (-(2002 / 1000) * χ₀) * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) := by
              dsimp [η_0]; ring
          _ ≤ ((1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2) *
                Real.exp (-(2002 / 1000) * χ₀ * (j : ℝ)) :=
              mul_le_mul_of_nonneg_left hex_q (by positivity)
          _ ≤ ‖qComplex B (D.Γ_C (j : ℤ)) w‖ := by simpa [mul_assoc] using hq1.2.1),
      (by
        calc η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))
            = ((1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2) *
                (Real.exp (-(2002 / 1000) * χ₀) * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) := by
              dsimp [η_0]; ring
          _ ≤ ((1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2) *
                Real.exp (-(2002 / 1000) * χ₀ * (j : ℝ)) :=
              mul_le_mul_of_nonneg_left hex_q (by positivity)
          _ ≤ ‖qComplex B' (D'.Γ_C (j : ℤ)) w‖ := by simpa [mul_assoc] using hq2.2.1),
      hq1.2.2.1, hq2.2.2.1, hq1.2.2.2, hq2.2.2.2, hdv_bd⟩
  have hcast1 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
  have hhol_U : DifferentiableOn ℂ
      (shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)))
      (ball (0 : ℂ) (2 * R_i)) :=
    (shearStepComplex_holo B D.K_seq (i : ℤ) (D.differentiable_Γ_C (i : ℤ))
      (D.differentiable_Γ_C ((i : ℤ) + 1))
      (fun w hw => (hdate_bd i le_rfl (Nat.le_succ i) w (ball_subset_closedBall hw)).2.2.2.2.1)
      (fun w hw => by
        rw [← hcast1]
        exact (hdate_bd (i + 1) (Nat.le_succ i) le_rfl w (ball_subset_closedBall hw)).2.2.2.2.1)).2.2
  have hhol_U' : DifferentiableOn ℂ
      (shearStepComplex B' D'.K_seq (i : ℤ) (D'.Γ_C (i : ℤ)) (D'.Γ_C ((i : ℤ) + 1)))
      (ball (0 : ℂ) (2 * R_i)) :=
    (shearStepComplex_holo B' D'.K_seq (i : ℤ) (D'.differentiable_Γ_C (i : ℤ))
      (D'.differentiable_Γ_C ((i : ℤ) + 1))
      (fun w hw => (hdate_bd i le_rfl (Nat.le_succ i) w (ball_subset_closedBall hw)).2.2.2.2.2.1)
      (fun w hw => by
        rw [← hcast1]
        exact (hdate_bd (i + 1) (Nat.le_succ i) le_rfl w (ball_subset_closedBall hw)).2.2.2.2.2.1)).2.2
  refine ⟨hhol_U, hhol_U', fun w hw => ?_⟩
  set C_dcos0 := Real.exp 1 * (binCTrig K_B K_f A_hi d_max χ₀ +
    2 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2)
  obtain ⟨_, _, hMc_eq, hLc_le, hsh_scale⟩ :=
    comp_and_shear_exp_scale (K_B := K_B) (K_max := A_hi * d_max) (d_max := d_max)
      (M_v0 := M_v0) (C_dv0 := C_dv0) (η_0 := η_0) (C_dcos0 := C_dcos0)
      hKB (by positivity) (by linarith) (by dsimp [M_v0]; positivity)
      (by dsimp [C_dv0]; positivity) (by dsimp [η_0]; positivity)
      (by dsimp [C_dcos0]; positivity) hχ₀ i
  have hwc : w ∈ closedBall (0 : ℂ) (2 * R_i) := ball_subset_closedBall hw
  have hdi := hdate_bd i le_rfl (Nat.le_succ i) w hwc
  have hdi1 := hdate_bd (i + 1) (Nat.le_succ i) le_rfl w hwc
  rw [hcast1] at hdi1
  have hdcos : ‖Complex.cos (D'.Γ_C (i : ℤ) w).1 - Complex.cos (D.Γ_C (i : ℤ) w).1‖ ≤
      (C_dcos0 * Real.exp ((1020 / 1000) * χ₀ * (i : ℝ))) * Δ_jet := by
    set q := (sineOrbit D.K_seq D.z₀ i).1
    set q' := (sineOrbit D'.K_seq D'.z₀ i).1
    set ζ := (D.Γ_C (i : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i)).1
    set ζ' := (D'.Γ_C (i : ℤ) w - toC2 (sineOrbit D'.K_seq D'.z₀ i)).1
    have hsplit_q : (D.Γ_C (i : ℤ) w).1 = (q : ℂ) + ζ := by simp [q, ζ, toC2]
    have hsplit_q' : (D'.Γ_C (i : ℤ) w).1 = (q' : ℂ) + ζ' := by simp [q', ζ', toC2]
    rw [hsplit_q', hsplit_q, Complex.cos_add, Complex.cos_add,
      ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
    have hRi_pos : 0 < R_i := Real.exp_pos _
    have hw4 : w ∈ ball (0 : ℂ) (4 * R_i) := ball_subset_ball (by linarith) hw
    have hw3 : w ∈ ball (0 : ℂ) (3 * R_i) := ball_subset_ball (by linarith) hw
    have hζ_im : |ζ.im| ≤ 1 :=
      ((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans (hZ_1 i hi_cut w hw4).1
    have hζ'_im : |ζ'.im| ≤ 1 :=
      ((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans (hZ'_1 i hi_cut w hw4).1
    have hζ_diff : ‖ζ' - ζ‖ ≤
        binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet *
          Real.exp ((1020 / 1000) * χ₀ * (i : ℝ)) := by
      have h1 : ‖ζ' - ζ‖ ≤
          ‖(D'.Γ_C (i : ℤ) w - toC2 (sineOrbit D'.K_seq D'.z₀ i)) -
            (D.Γ_C (i : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i))‖ := le_max_left _ _
      have hex : Real.exp ((830 / 1000) * χ₀ * (i : ℝ)) ≤
          Real.exp ((1020 / 1000) * χ₀ * (i : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact (h1.trans (hZ_diff i hi_Z w hw3)).trans
        (mul_le_mul_of_nonneg_left hex (by positivity))
    have htrig : |Real.sin q' - Real.sin q| + |Real.cos q' - Real.cos q| ≤
        binCTrig K_B K_f A_hi d_max χ₀ * Δ_jet * Real.exp ((1020 / 1000) * χ₀ * (i : ℝ)) := by
      dsimp [q, q']
      rw [hK_eq, hK'_eq]
      exact (two_curve_Y_diff_bound hχ₀ hKB hKf hAhi hd1 hc_bd hA_pos hA_hi hA'_pos.le hA'_hi
        D.d₀_ne (by rw [hd₀_eq]; exact hd₀_hi) D.bracket_one
        (by rw [← hK_eq]; exact hE) (by rw [← hK_eq]; exact hY) (by rw [← hK'_eq]; exact hY')
        hΔ1 i).1
    have hEq : ((Real.cos q' : ℂ) * Complex.cos ζ' - (Real.sin q' : ℂ) * Complex.sin ζ') -
        ((Real.cos q : ℂ) * Complex.cos ζ - (Real.sin q : ℂ) * Complex.sin ζ) =
        (((Real.cos q' - Real.cos q : ℝ) : ℂ) * Complex.cos ζ' -
          ((Real.sin q' - Real.sin q : ℝ) : ℂ) * Complex.sin ζ') +
        ((Real.cos q : ℂ) * (Complex.cos ζ' - Complex.cos ζ) -
          (Real.sin q : ℂ) * (Complex.sin ζ' - Complex.sin ζ)) := by
      push_cast; ring
    rw [hEq]
    have ha : ‖((Real.cos q' - Real.cos q : ℝ) : ℂ) * Complex.cos ζ' -
          ((Real.sin q' - Real.sin q : ℝ) : ℂ) * Complex.sin ζ'‖ ≤
        Real.exp 1 * (binCTrig K_B K_f A_hi d_max χ₀ * Δ_jet *
          Real.exp ((1020 / 1000) * χ₀ * (i : ℝ))) := by
      have h1 : ‖((Real.cos q' - Real.cos q : ℝ) : ℂ) * Complex.cos ζ'‖ ≤
          |Real.cos q' - Real.cos q| * Real.exp 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_complex_cos_le_exp_strip hζ'_im) (abs_nonneg _)
      have h2 : ‖((Real.sin q' - Real.sin q : ℝ) : ℂ) * Complex.sin ζ'‖ ≤
          |Real.sin q' - Real.sin q| * Real.exp 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_complex_sin_le_exp_strip hζ'_im) (abs_nonneg _)
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
      calc (|Real.cos q' - Real.cos q| * Real.exp 1 + |Real.sin q' - Real.sin q| * Real.exp 1)
          = Real.exp 1 * (|Real.sin q' - Real.sin q| + |Real.cos q' - Real.cos q|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left htrig (Real.exp_nonneg 1)
    have hb : ‖(Real.cos q : ℂ) * (Complex.cos ζ' - Complex.cos ζ) -
          (Real.sin q : ℂ) * (Complex.sin ζ' - Complex.sin ζ)‖ ≤
        2 * Real.exp 1 * (binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Δ_jet *
          Real.exp ((1020 / 1000) * χ₀ * (i : ℝ))) := by
      have h1 : ‖(Real.cos q : ℂ) * (Complex.cos ζ' - Complex.cos ζ)‖ ≤
          1 * (Real.exp 1 * ‖ζ' - ζ‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (Real.abs_cos_le_one q)
          (norm_complex_cos_sub_le_strip hζ'_im hζ_im) (norm_nonneg _) zero_le_one
      have h2 : ‖(Real.sin q : ℂ) * (Complex.sin ζ' - Complex.sin ζ)‖ ≤
          1 * (Real.exp 1 * ‖ζ' - ζ‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (Real.abs_sin_le_one q)
          (norm_complex_sin_sub_le_strip hζ'_im hζ_im) (norm_nonneg _) zero_le_one
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
      calc 1 * (Real.exp 1 * ‖ζ' - ζ‖) + 1 * (Real.exp 1 * ‖ζ' - ζ‖)
          = (2 * Real.exp 1) * ‖ζ' - ζ‖ := by ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hζ_diff (by positivity : 0 ≤ 2 * Real.exp 1)
            linarith
    exact (norm_add_le _ _).trans ((add_le_add ha hb).trans (le_of_eq (by dsimp [C_dcos0]; ring)))
  set M_v := M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ))
  set C_dv := C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ))
  set η_Q := η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))
  set M_c := compBoundConst K_B M_v0 η_0 * Real.exp ((1003 / 1000) * χ₀ * (i : ℝ))
  set L_c := compLipConst K_B M_v0 C_dv0 η_0 * Real.exp ((2036 / 1000) * χ₀ * (i : ℝ))
  have hMc_nn : 0 ≤ M_c := mul_nonneg (compBoundConst_nonneg (by linarith)
    (by dsimp [M_v0]; positivity) (by dsimp [η_0]; positivity)) (Real.exp_nonneg _)
  have hLc_nn : 0 ≤ L_c := mul_nonneg (compLipConst_nonneg (by linarith)
    (by dsimp [M_v0]; positivity) (by dsimp [C_dv0]; positivity) (by dsimp [η_0]; positivity))
    (Real.exp_nonneg _)
  have hB_lip_Δ : ∀ z, ‖matAppC B' z - matAppC B z‖ ≤ K_B * Δ_jet * ‖z‖ :=
    fun z => (hB_lip z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (by linarith)) (norm_nonneg z))
  have hBi_lip_Δ : ∀ z, ‖matAppC B'⁻¹ z - matAppC B⁻¹ z‖ ≤ K_B * Δ_jet * ‖z‖ :=
    fun z => (hBi_lip z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (by linarith)) (norm_nonneg z))
  have hc0_bd : ‖compComplex B (D.Γ_C (i : ℤ)) w‖ ≤ M_c := by
    rw [← hMc_eq]
    exact norm_vecCompC_le (by linarith) (by dsimp [M_v, M_v0]; positivity)
      (by dsimp [η_Q, η_0]; positivity) hdi.1 hB_hi hBi_hi hdi.2.2.1
  have hc0'_bd : ‖compComplex B' (D'.Γ_C (i : ℤ)) w‖ ≤ M_c := by
    rw [← hMc_eq]
    exact norm_vecCompC_le (by linarith) (by dsimp [M_v, M_v0]; positivity)
      (by dsimp [η_Q, η_0]; positivity) hdi.2.1 hB'_hi hBi'_hi hdi.2.2.2.1
  have hc1_bd : ‖compComplex B (D.Γ_C ((i : ℤ) + 1)) w‖ ≤ M_c := by
    rw [← hMc_eq]
    exact norm_vecCompC_le (by linarith) (by dsimp [M_v, M_v0]; positivity)
      (by dsimp [η_Q, η_0]; positivity) hdi1.1 hB_hi hBi_hi hdi1.2.2.1
  have hc1'_bd : ‖compComplex B' (D'.Γ_C ((i : ℤ) + 1)) w‖ ≤ M_c := by
    rw [← hMc_eq]
    exact norm_vecCompC_le (by linarith) (by dsimp [M_v, M_v0]; positivity)
      (by dsimp [η_Q, η_0]; positivity) hdi1.2.1 hB'_hi hBi'_hi hdi1.2.2.2.1
  have hdc0 : ‖compComplex B' (D'.Γ_C (i : ℤ)) w -
        compComplex B (D.Γ_C (i : ℤ)) w‖ ≤ L_c * Δ_jet :=
    (norm_vecCompC_sub_le hKB (by dsimp [M_v, M_v0]; positivity)
      (by dsimp [C_dv, C_dv0]; positivity) (by dsimp [η_Q, η_0]; positivity) hΔ_nn
      hdi.1 hdi.2.1 hdi.2.2.2.2.2.2.2.2 hB_hi hB'_hi hBi_hi hB_lip_Δ hBi_lip_Δ
      hdi.2.2.1 hdi.2.2.2.1).trans (mul_le_mul_of_nonneg_right hLc_le hΔ_nn)
  have hdc1 : ‖compComplex B' (D'.Γ_C ((i : ℤ) + 1)) w -
        compComplex B (D.Γ_C ((i : ℤ) + 1)) w‖ ≤ L_c * Δ_jet :=
    (norm_vecCompC_sub_le hKB (by dsimp [M_v, M_v0]; positivity)
      (by dsimp [C_dv, C_dv0]; positivity) (by dsimp [η_Q, η_0]; positivity) hΔ_nn
      hdi1.1 hdi1.2.1 hdi1.2.2.2.2.2.2.2.2 hB_hi hB'_hi hBi_hi hB_lip_Δ hBi_lip_Δ
      hdi1.2.2.1 hdi1.2.2.2.1).trans (mul_le_mul_of_nonneg_right hLc_le hΔ_nn)
  have hKi_bd : |D.K_seq (i : ℤ)| ≤ A_hi * d_max := by
    rw [hK_eq, abs_mul, abs_of_pos hA_pos]
    exact mul_le_mul hA_hi (hc_bd i) (abs_nonneg _) (by linarith)
  have hKi'_bd : |D'.K_seq (i : ℤ)| ≤ A_hi * d_max := by
    rw [hK'_eq, abs_mul, abs_of_pos hA'_pos]
    exact mul_le_mul hA'_hi (hc_bd i) (abs_nonneg _) (by linarith)
  have hdKi : |D'.K_seq (i : ℤ) - D.K_seq (i : ℤ)| ≤ d_max * Δ_jet := by
    rw [hK'_eq, hK_eq, ← sub_mul, abs_mul]
    calc |A' - A| * |c_seq i| ≤ Δ_jet * d_max :=
          mul_le_mul hA_le (hc_bd i) (abs_nonneg _) hΔ_nn
      _ = d_max * Δ_jet := by ring
  have hbil := norm_shear_bilinear_sub_le (by linarith) (by positivity) (by linarith)
    hMc_nn hLc_nn (Real.exp_nonneg 1) (by dsimp [C_dcos0]; positivity) hΔ_nn
    hd₀_hi (hBdet_lip.trans (mul_le_mul_of_nonneg_left hA_le (by linarith)))
    hKi_bd hKi'_bd hdKi hdi.2.2.2.2.2.2.1 hdi.2.2.2.2.2.2.2.1 hdcos
    hc0_bd hc0'_bd hdc0 hc1_bd hc1'_bd hdc1
  exact hbil.trans (mul_le_mul_of_nonneg_right hsh_scale hΔ_nn)

/-- Two-curve degree-4-corrected shear tail Lipschitz bound (`i ≥ binCutoffShear`, `t ∈ [-R, R]`):
`|(U'_i(t) - T_4 U'_i(t)) - (U_i(t) - T_4 U_i(t))| ≤ binCShearTail * Δ_jet * exp (-0.961 * χ₀ * i)`. -/
lemma two_curve_shear_tail_lip {d : SineSchedule} {i₀ : Fin d.period}
    {K_B K_f A_hi d_max χ₀ R C_q C_w2 Δ_jet : ℝ}
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {i : ℕ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hR : 0 < R) (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2)
    (hi : binCutoffShear K_B K_f A_hi d_max χ₀ R C_q ≤ i)
    (hd_bd : ∀ n : ℕ, |d.entry n| ≤ d_max)
    {A A' : ℝ} (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (hA'_pos : 0 < A') (hA'_hi : A' ≤ A_hi)
    {z_lift z_lift' E Y E' Y' : ℝ × ℝ} {χ χ' : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hreg' : IsScheduleRegular A' d (i₀, radianLiftProj z_lift') E' Y' χ')
    (hB_det : (B_fam A).det ≠ 0) (hB'_det : (B_fam A').det ≠ 0)
    (hbr : (B_fam A).det * det2 E Y = 1) (hbr' : (B_fam A').det * det2 E' Y' = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
    (C' : CanonicalStableCurve A' d i₀.val z_lift' E' Y' (B_fam A').det)
    (hB_bounds :
      |(B_fam A).det| ≤ K_B ∧ |(B_fam A').det| ≤ K_B ∧
      (∀ v, ‖matAppC (B_fam A) v‖ ≤ K_B * ‖v‖) ∧
      (∀ v, ‖matAppC (B_fam A') v‖ ≤ K_B * ‖v‖) ∧
      (∀ v, ‖matAppC (B_fam A)⁻¹ v‖ ≤ K_B * ‖v‖) ∧
      (∀ v, ‖matAppC (B_fam A')⁻¹ v‖ ≤ K_B * ‖v‖) ∧
      (∀ y, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp (B_fam A) y)) ∧
      (∀ y, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp (B_fam A') y)) ∧
      |(B_fam A').det - (B_fam A).det| ≤ K_B * |A' - A| ∧
      (∀ v, ‖matAppC (B_fam A') v - matAppC (B_fam A) v‖ ≤ K_B * |A' - A| * ‖v‖) ∧
      (∀ v, ‖matAppC (B_fam A')⁻¹ v - matAppC (B_fam A)⁻¹ v‖ ≤ K_B * |A' - A| * ‖v‖))
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift n) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift n) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hE' : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A' d i₀.val) z_lift' n) E') ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY' : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A' d i₀.val) z_lift' n) Y') ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hCq_eq : C_q = binCQuad K_B K_f A_hi d_max χ₀)
    (hCw2_eq : C_w2 = binCw2All (A_hi * d_max) K_f C_q χ₀ (binCutoff K_B K_f A_hi d_max χ₀ R))
    (hΔ_jet : |A' - A| + norm2 (z_lift' - z_lift) + norm2 (Y' - Y) +
      (1 / 2 : ℝ) * norm2 ((iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0,
          iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0) -
        (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
          iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)) ≤ Δ_jet)
    {t : ℝ} (ht : t ∈ Icc (-R) R) :
    |(curveShearStep (B_fam A') C' i t - tay4 (curveShearStep (B_fam A') C' i) t) -
        (curveShearStep (B_fam A) C i t - tay4 (curveShearStep (B_fam A) C i) t)| ≤
      binCShearTail K_B K_f A_hi d_max χ₀ R C_q C_w2 * Δ_jet *
        Real.exp (-(961 / 1000) * χ₀ * (i : ℝ)) := by
  obtain ⟨hΔ_nn, hA_le, hZ_1, hZ'_1, hZ_diff⟩ := two_curve_bin_Z_diff hχ₀ hKB hKf hAhi hd1
    hR hCq hCw2 hd_bd hA_pos hA_hi hA'_pos hA'_hi hreg hreg' hB_det hB'_det hbr hbr'
    hB_bounds.1 hB_bounds.2.1 C C' rfl rfl hE hY hE' hY' hCq_eq hCw2_eq hΔ_jet
  rcases hB_bounds with ⟨hd₀_hi, hd₀'_hi, hB_hi, hB'_hi, hBi_hi, hBi'_hi, hB_lo, hB'_lo,
    hBdet_lip, hB_lip, hBi_lip⟩
  have hΔ1 : |A' - A| + norm2 (z_lift' - z_lift) + norm2 (Y' - Y) ≤ Δ_jet := by
    have : 0 ≤ (1 / 2 : ℝ) * norm2 ((iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0,
        iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0) -
      (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
        iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    linarith
  obtain ⟨hhol_U, hhol_U', hU_diff_bd⟩ := two_curve_shear_tail_pointwise
    (mkRegularOrbitData hA_pos hB_det (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr)
    (mkRegularOrbitData hA'_pos hB'_det (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr')
    (c_seq := fun m => d.entry (i₀.val + m).natAbs)
    hχ₀ hKB hKf hAhi hd1 hR hCq hCw2 hi (fun n => hd_bd _)
    hA_pos hA_hi hA'_pos hA'_hi rfl rfl hΔ_nn hA_le hΔ1 rfl rfl
    hd₀_hi hd₀'_hi hB_hi hB'_hi hBi_hi hBi'_hi hB_lo hB'_lo
    hBdet_lip hB_lip hBi_lip hE hY hE' hY' hZ_1 hZ'_1 hZ_diff
  have hi_cut : binCutoff K_B K_f A_hi d_max χ₀ R ≤ i :=
    le_trans (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).2.1 hi
  set R_i := Real.exp ((800 / 1000) * χ₀ * (i : ℝ))
  have h2Ri_pos : 0 < 2 * R_i := by dsimp [R_i]; positivity
  have hreal := (shearStepComplex_real_and_tay4 hA_pos hB_det
    (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr C).2 i t
  have hreal' := (shearStepComplex_real_and_tay4 hA'_pos hB'_det
    (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr' C').2 i t
  have ht_abs : |t| ≤ R := abs_le.mpr ht
  have hR3_i : R + 3 ≤ R_i := (binCutoff_spec hχ₀ hKB hKf hAhi hd1 hR hi_cut).1
  have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) ((2 * R_i) / 2) := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  set C_ΔU0 := shearBilinLipConst K_B (A_hi * d_max) d_max
    (compBoundConst K_B (K_f + 90 * C_q)
      ((1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)))
    (compLipConst K_B (K_f + 90 * C_q)
      (10 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2 * Real.exp ((30 / 1000) * χ₀))
      ((1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)))
    (Real.exp 1)
    (Real.exp 1 * (binCTrig K_B K_f A_hi d_max χ₀ +
      2 * binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2))
  have hCΔU0_nn : 0 ≤ C_ΔU0 := by
    have h1 := binCTrig_pos hχ₀ hKB hKf hAhi hd1
    have h2 := binCDZ_nonneg hχ₀ hKB hKf hAhi hd1 hCq hCw2
    exact shearBilinLipConst_nonneg (by linarith) (by positivity) (by linarith)
      (compBoundConst_nonneg (by linarith) (by positivity) (by positivity))
      (compLipConst_nonneg (by linarith) (by positivity) (by positivity) (by positivity))
      (Real.exp_nonneg 1) (by positivity)
  have htay_bd := norm_sub_tay4C_le (F := fun z =>
      shearStepComplex (B_fam A') (mkRegularOrbitData hA'_pos hB'_det
          (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr').K_seq (i : ℤ)
        ((mkRegularOrbitData hA'_pos hB'_det
          (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr').Γ_C (i : ℤ))
        ((mkRegularOrbitData hA'_pos hB'_det
          (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr').Γ_C ((i : ℤ) + 1)) z -
      shearStepComplex (B_fam A) (mkRegularOrbitData hA_pos hB_det
          (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr).K_seq (i : ℤ)
        ((mkRegularOrbitData hA_pos hB_det
          (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr).Γ_C (i : ℤ))
        ((mkRegularOrbitData hA_pos hB_det
          (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr).Γ_C ((i : ℤ) + 1)) z)
    h2Ri_pos (mul_nonneg (mul_nonneg hCΔU0_nn (Real.exp_nonneg _)) hΔ_nn)
    (hhol_U'.sub hhol_U) hU_diff_bd ht_ball
  rw [tay4C_sub_on_ball h2Ri_pos hhol_U' hhol_U (t : ℂ)] at htay_bd
  rw [hreal'.1, hreal.1, hreal'.2, hreal.2] at htay_bd
  have hcast_lhs : (((curveShearStep (B_fam A') C' i t : ℝ) : ℂ) -
        ((curveShearStep (B_fam A) C i t : ℝ) : ℂ)) -
      (((tay4 (curveShearStep (B_fam A') C' i) t : ℝ) : ℂ) -
        ((tay4 (curveShearStep (B_fam A) C i) t : ℝ) : ℂ)) =
      (((curveShearStep (B_fam A') C' i t - tay4 (curveShearStep (B_fam A') C' i) t) -
        (curveShearStep (B_fam A) C i t - tay4 (curveShearStep (B_fam A) C i) t) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast_lhs, Complex.norm_real, Real.norm_eq_abs] at htay_bd
  have hquot_5 : (‖(t : ℂ)‖ / (2 * R_i)) ^ 5 ≤
      (R ^ 5 / 32) * Real.exp (-(4000 / 1000) * χ₀ * (i : ℝ)) := by
    have h1 : ‖(t : ℂ)‖ / (2 * R_i) ≤ R / (2 * R_i) := by
      apply div_le_div_of_nonneg_right _ h2Ri_pos.le
      rw [Complex.norm_real, Real.norm_eq_abs]; exact ht_abs
    calc (‖(t : ℂ)‖ / (2 * R_i)) ^ 5
        ≤ (R / (2 * R_i)) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
      _ = (R ^ 5 / 32) * (1 / R_i ^ 5) := by
          rw [div_pow, mul_pow]
          have : (2 : ℝ) ^ 5 = 32 := by norm_num
          rw [this]; ring
      _ = _ := by
          congr 1; dsimp [R_i]
          rw [← Real.exp_natCast_mul, one_div, ← Real.exp_neg]
          congr 1; push_cast; ring
  refine htay_bd.trans ?_
  calc (5000 * ((C_ΔU0 * Real.exp ((3039 / 1000) * χ₀ * (i : ℝ))) * Δ_jet)) *
          (‖(t : ℂ)‖ / (2 * R_i)) ^ 5
      ≤ (5000 * ((C_ΔU0 * Real.exp ((3039 / 1000) * χ₀ * (i : ℝ))) * Δ_jet)) *
          ((R ^ 5 / 32) * Real.exp (-(4000 / 1000) * χ₀ * (i : ℝ))) :=
        mul_le_mul_of_nonneg_left hquot_5 (by positivity)
    _ = ((5000 / 32 : ℝ) * C_ΔU0 * R ^ 5 * Δ_jet) *
          (Real.exp ((3039 / 1000) * χ₀ * (i : ℝ)) *
            Real.exp (-(4000 / 1000) * χ₀ * (i : ℝ))) := by ring
    _ = ((5000 / 32 : ℝ) * C_ΔU0 * R ^ 5 * Δ_jet) *
          Real.exp (-(961 / 1000) * χ₀ * (i : ℝ)) := by
        rw [← Real.exp_add]; congr 2; ring
    _ ≤ (200 * C_ΔU0 * R ^ 5 * Δ_jet) * Real.exp (-(961 / 1000) * χ₀ * (i : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        have : 0 ≤ C_ΔU0 * R ^ 5 * Δ_jet := by positivity
        nlinarith
    _ = binCShearTail K_B K_f A_hi d_max χ₀ R C_q C_w2 * Δ_jet *
          Real.exp (-(961 / 1000) * χ₀ * (i : ℝ)) := by
        dsimp [binCShearTail, C_ΔU0]

attribute [irreducible] binCShearTail

/-! #### Finite-head (`0 ≤ j ≤ binCutoffShear`) strip pullback, chart bins, and `R23` Part 2 -/

lemma pullbackImBound_mono {K_max : ℝ} (hK : 0 ≤ K_max) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    pullbackImBound K_max s₁ ≤ pullbackImBound K_max s₂ := by
  induction hs with
  | refl => exact le_rfl
  | @step m _ ih =>
    simp only [pullbackImBound]
    have h1 := pullbackImBound_ge_one hK m
    have h2 : 0 ≤ K_max * Real.exp (pullbackImBound K_max m) := by positivity
    linarith

lemma pullbackLipConst_mono {K_max : ℝ} (hK : 0 ≤ K_max) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    pullbackLipConst K_max s₁ ≤ pullbackLipConst K_max s₂ := by
  induction hs with
  | refl => exact le_rfl
  | @step m _ ih =>
    simp only [pullbackLipConst]
    have h1 := pullbackLipConst_ge_one hK m
    have h2 : 1 ≤ 4 + K_max * Real.exp (pullbackImBound K_max m) +
        Real.exp (pullbackImBound K_max m) := by
      have : 0 ≤ K_max * Real.exp (pullbackImBound K_max m) := by positivity
      have : 0 ≤ Real.exp (pullbackImBound K_max m) := Real.exp_nonneg _
      linarith
    exact ih.trans (le_mul_of_one_le_right (by linarith) h2)

lemma norm_tay4C_le_of_ball {F : ℂ → ℂ} {r M R : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (_hR : 0 ≤ R)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) r))
    (hbd : ∀ ζ ∈ ball (0 : ℂ) r, ‖F ζ‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖tay4C F w‖ ≤ (∑ k ∈ Finset.range 5, (10 * R / r) ^ k) * M := by
  dsimp [tay4C]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk_lt : k < 5 := Finset.mem_range.mp hk
  have hk_le5 : k ≤ 5 := by omega
  have hk_le4 : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) (r - (k : ℝ) * (r / 10)) := by
    rw [mem_ball, dist_zero_right, norm_zero]
    have : (k : ℝ) * (r / 10) ≤ 4 * (r / 10) :=
      mul_le_mul_of_nonneg_right hk_le4 (by positivity)
    linarith
  have hcau := (norm_iteratedDeriv_le_of_ball hr hM hF hbd k).2 hk_le5 0 h0_mem
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  have hdiv_le : ‖iteratedDeriv k F 0‖ / (Nat.factorial k : ℝ) ≤ ‖iteratedDeriv k F 0‖ :=
    div_le_self (norm_nonneg _) hfac_ge1
  calc (‖iteratedDeriv k F 0‖ / (Nat.factorial k : ℝ)) * ‖w‖ ^ k
      ≤ ((10 / r) ^ k * M) * R ^ k :=
        mul_le_mul (hdiv_le.trans hcau) (pow_le_pow_left₀ (norm_nonneg w) hw k)
          (by positivity) (by positivity)
    _ = (10 * R / r) ^ k * M := by
        rw [show 10 * R / r = (10 / r) * R by ring, mul_pow]; ring

noncomputable def headRadius (K_B K_max : ℝ) (i_ref : ℕ) (η_Q : ℝ) : ℝ :=
  min (1 / 2) (Real.sqrt η_Q / (800 * K_B * pullbackLipConst K_max i_ref))

lemma headRadius_pos {K_B K_max η_Q : ℝ} (hKB : 1 ≤ K_B) (hKm : 0 ≤ K_max)
    (i_ref : ℕ) (hη : 0 < η_Q) :
    0 < headRadius K_B K_max i_ref η_Q ∧ headRadius K_B K_max i_ref η_Q ≤ 1 / 2 := by
  have hL := pullbackLipConst_ge_one hKm i_ref
  have hsq := Real.sqrt_pos.mpr hη
  dsimp [headRadius]
  exact ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩

/-- Single-curve finite-head (`j ≤ i_ref`) strip, velocity, and quadratic lower bound on
`closedBall (s : ℂ) (headRadius K_B (A_hi * d_max) i_ref η_Q)` for `s ∈ Icc (-R) R`. -/
lemma single_curve_head_quad_lower (D : RegularOrbitData)
    {c_seq : ℤ → ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    {A K_B A_hi d_max χ₀ R η_Q : ℝ} {i_ref j : ℕ}
    (hKB : 1 ≤ K_B) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) (hR : 0 < R) (hη : 0 < η_Q)
    (hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max)
    (hA0 : 0 ≤ A) (hA_hi : A ≤ A_hi)
    (hK_eq : D.K_seq = fun m => A * c_seq m)
    (hR3 : R + 3 ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)))
    (hZ_ref : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref)‖ ≤ 1)
    (hB_hi : ∀ v : ℂ × ℂ, ‖matAppC B v‖ ≤ K_B * ‖v‖)
    (hreal_Q : ∀ s ∈ Icc (-R) R, η_Q ≤ normSq2 (matApp B (deriv (D.Γ (j : ℤ)) s)))
    (hj : j ≤ i_ref) {s : ℝ} (hs : s ∈ Icc (-R) R)
    {w : ℂ} (hw : w ∈ closedBall (s : ℂ) (headRadius K_B (A_hi * d_max) i_ref η_Q)) :
    |(D.Γ_C (j : ℤ) w).1.im| ≤ pullbackImBound (A_hi * d_max) i_ref ∧
    ‖deriv (D.Γ_C (j : ℤ)) w‖ ≤ 10 * pullbackLipConst (A_hi * d_max) i_ref ∧
    (1 / 4 : ℝ) * η_Q ≤ ‖qComplex B (D.Γ_C (j : ℤ)) w‖ ∧
    qComplex B (D.Γ_C (j : ℤ)) w ≠ 0 := by
  set K_max := A_hi * d_max
  have hKm_nn : 0 ≤ K_max := by dsimp [K_max]; positivity
  set M_pull := pullbackLipConst K_max i_ref
  have hMp_ge1 : 1 ≤ M_pull := pullbackLipConst_ge_one hKm_nn i_ref
  set r_h := headRadius K_B K_max i_ref η_Q
  obtain ⟨hrh_pos, hrh_half⟩ := headRadius_pos hKB hKm_nn i_ref hη
  have hs_abs : |s| ≤ R := abs_le.mpr hs
  have hw_sub_s : ‖w - (s : ℂ)‖ ≤ r_h := by simpa [mem_closedBall, dist_eq_norm] using hw
  -- Every `ζ ∈ closedBall (s : ℂ) r_h` lies in `closedBall 0 (R + 2)`
  have hcb_sub : closedBall (s : ℂ) r_h ⊆ closedBall (0 : ℂ) (R + 2) := by
    intro ζ hζ
    rw [mem_closedBall, dist_zero_right]
    have hζs : ‖ζ - (s : ℂ)‖ ≤ r_h := by simpa [mem_closedBall, dist_eq_norm] using hζ
    have htri : ‖ζ‖ ≤ ‖ζ - (s : ℂ)‖ + ‖(s : ℂ)‖ := by simpa using norm_add_le (ζ - (s : ℂ)) (s : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    linarith
  -- Strip pullback on `ball 0 (R + 3)`
  have hpull_ball : ∀ ζ ∈ ball (0 : ℂ) ((R + 2) + 1),
      |(D.Γ_C (j : ℤ) ζ).1.im| ≤ pullbackImBound K_max i_ref ∧
      ‖D.Γ_C (j : ℤ) ζ - D.Γ_C (j : ℤ) 0‖ ≤ M_pull := by
    intro ζ hζ
    have hR_pos : 0 < Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)) := Real.exp_pos _
    have hζ4 : ζ ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
      rw [mem_ball, dist_zero_right] at hζ ⊢; linarith
    have h0_eq : D.Γ_C (i_ref : ℤ) 0 = toC2 (sineOrbit D.K_seq D.z₀ i_ref) :=
      (D.Γ_C_zero_at_nat i_ref).1
    set u0 := D.Γ_C (i_ref : ℤ) 0
    set uζ := D.Γ_C (i_ref : ℤ) ζ
    have hu0_im : |u0.1.im| ≤ 1 ∧ |u0.2.im| ≤ 1 := by
      rw [show u0 = toC2 (sineOrbit D.K_seq D.z₀ i_ref) from h0_eq]; simp [toC2]
    have huζ_bd : ‖uζ - u0‖ ≤ 1 := by rw [show u0 = _ from h0_eq]; exact hZ_ref ζ hζ4
    have huζ_im : |uζ.1.im| ≤ 1 ∧ |uζ.2.im| ≤ 1 := by
      have h1 : uζ.1.im = (uζ - u0).1.im := by rw [show u0 = _ from h0_eq]; simp [toC2]
      have h2 : uζ.2.im = (uζ - u0).2.im := by rw [show u0 = _ from h0_eq]; simp [toC2]
      rw [h1, h2]
      exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans huζ_bd,
        ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans huζ_bd⟩
    have hadd : j + (i_ref - j) = i_ref := Nat.add_sub_of_le hj
    have hp0 : pullbackInvC (fun m => A * c_seq m) j (i_ref - j) u0 = D.Γ_C (j : ℤ) 0 := by
      rw [← hK_eq]
      have h := pullbackInvC_Γ_C D j (i_ref - j) 0
      rwa [hadd] at h
    have hpζ : pullbackInvC (fun m => A * c_seq m) j (i_ref - j) uζ = D.Γ_C (j : ℤ) ζ := by
      rw [← hK_eq]
      have h := pullbackInvC_Γ_C D j (i_ref - j) ζ
      rwa [hadd] at h
    have hpl := pullbackInvC_strip_lip hd1 hAhi hc_bd hA0 hA_hi hA0 hA_hi
      j (i_ref - j) hu0_im huζ_im
    have him1 := hpl.2.1.1
    have hlip1 := hpl.2.2
    rw [hpζ] at him1
    rw [hpζ, hp0, sub_self, abs_zero, mul_zero, zero_add] at hlip1
    refine ⟨him1.trans (pullbackImBound_mono hKm_nn (Nat.sub_le i_ref j)), ?_⟩
    calc ‖D.Γ_C (j : ℤ) ζ - D.Γ_C (j : ℤ) 0‖
        ≤ pullbackLipConst K_max (i_ref - j) * 1 :=
          hlip1.trans (mul_le_mul_of_nonneg_left huζ_bd
            (le_trans zero_le_one (pullbackLipConst_ge_one hKm_nn _)))
      _ ≤ M_pull := by rw [mul_one]; exact pullbackLipConst_mono hKm_nn (Nat.sub_le i_ref j)
  -- Cauchy 1st and 2nd derivative bounds on `closedBall 0 (R + 2)`
  let F0 : ℂ → ℂ × ℂ := fun ζ => D.Γ_C (j : ℤ) ζ - D.Γ_C (j : ℤ) 0
  have hF0_diff : Differentiable ℂ F0 := (D.differentiable_Γ_C (j : ℤ)).sub (differentiable_const _)
  have hcau_all : ∀ ζ ∈ closedBall (0 : ℂ) (R + 2),
      ‖deriv (D.Γ_C (j : ℤ)) ζ‖ ≤ 10 * M_pull ∧
      ‖deriv (deriv (D.Γ_C (j : ℤ))) ζ‖ ≤ 100 * M_pull := by
    intro ζ hζ
    have hc := cauchy_deriv_shifted_le (by linarith : 0 ≤ R + 2) one_pos (by linarith)
      hF0_diff.differentiableOn (fun ξ hξ => (hpull_ball ξ hξ).2) hζ
    have hd1_eq : deriv F0 = deriv (D.Γ_C (j : ℤ)) := by
      funext ξ; exact ((D.differentiable_Γ_C (j : ℤ) ξ).hasDerivAt.sub_const _).deriv
    rw [hd1_eq] at hc
    exact ⟨hc.1.trans (le_of_eq (by ring)), hc.2.trans (le_of_eq (by ring))⟩
  have hw_R2 : w ∈ closedBall (0 : ℂ) (R + 2) := hcb_sub hw
  have hw_R3 : w ∈ ball (0 : ℂ) ((R + 2) + 1) := by
    have : ‖w‖ ≤ R + 2 := by simpa [mem_closedBall, dist_zero_right] using hw_R2
    rw [mem_ball, dist_zero_right]; linarith
  -- Mean value bound on `uComplex B (D.Γ_C j)` from `(s : ℂ)` to `w`
  have hdΓ_diff : Differentiable ℂ (deriv (D.Γ_C (j : ℤ))) :=
    differentiableOn_univ.mp ((D.differentiable_Γ_C (j : ℤ)).differentiableOn.deriv isOpen_univ)
  have herr_u : ‖uComplex B (D.Γ_C (j : ℤ)) w - toC2 (matApp B (deriv (D.Γ (j : ℤ)) s))‖ ≤
      (1 / 8 : ℝ) * norm2 (matApp B (deriv (D.Γ (j : ℤ)) s)) := by
    have hu_s : uComplex B (D.Γ_C (j : ℤ)) (s : ℂ) = toC2 (matApp B (deriv (D.Γ (j : ℤ)) s)) := by
      dsimp [uComplex]; rw [← D.toC2_deriv_Γ (j : ℤ) s, ← toC2_matApp]
    rw [← hu_s]
    have hmv := (convex_closedBall (s : ℂ) r_h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := uComplex B (D.Γ_C (j : ℤ)))
      (f' := fun ζ => matAppC B (deriv (deriv (D.Γ_C (j : ℤ))) ζ))
      (fun ζ _ => ((matAppCLM B).hasFDerivAt.comp_hasDerivAt ζ
        (hdΓ_diff ζ).hasDerivAt).hasDerivWithinAt)
      (fun ζ hζ => (hB_hi _).trans
        (mul_le_mul_of_nonneg_left (hcau_all ζ (hcb_sub hζ)).2 (by linarith)))
      (mem_closedBall_self hrh_pos.le) hw
    have hr_le : r_h ≤ Real.sqrt η_Q / (800 * K_B * M_pull) := min_le_right _ _
    have hKB_ne : K_B ≠ 0 := by linarith
    have hMp_ne : M_pull ≠ 0 := by linarith
    have hBy_lo : Real.sqrt η_Q ≤ norm2 (matApp B (deriv (D.Γ (j : ℤ)) s)) :=
      Real.sqrt_le_sqrt (hreal_Q s hs)
    calc ‖uComplex B (D.Γ_C (j : ℤ)) w - uComplex B (D.Γ_C (j : ℤ)) (s : ℂ)‖
        ≤ (K_B * (100 * M_pull)) * r_h :=
          hmv.trans (mul_le_mul_of_nonneg_left hw_sub_s (by positivity))
      _ ≤ (K_B * (100 * M_pull)) * (Real.sqrt η_Q / (800 * K_B * M_pull)) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = (1 / 8 : ℝ) * Real.sqrt η_Q := by field_simp [hKB_ne, hMp_ne]; ring
      _ ≤ (1 / 8 : ℝ) * norm2 (matApp B (deriv (D.Γ (j : ℤ)) s)) :=
          mul_le_mul_of_nonneg_left hBy_lo (by norm_num)
  have hQ_close := norm_quad_ge_of_close herr_u
  change (1 / 4 : ℝ) * normSq2 (matApp B (deriv (D.Γ (j : ℤ)) s)) ≤
    ‖qComplex B (D.Γ_C (j : ℤ)) w‖ at hQ_close
  have hQ_lo : (1 / 4 : ℝ) * η_Q ≤ ‖qComplex B (D.Γ_C (j : ℤ)) w‖ :=
    (mul_le_mul_of_nonneg_left (hreal_Q s hs) (by norm_num)).trans hQ_close
  have hQ_ne : qComplex B (D.Γ_C (j : ℤ)) w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hQ_lo; linarith
  exact ⟨(hpull_ball w hw_R3).1, (hcau_all w hw_R2).1, hQ_lo, hQ_ne⟩

noncomputable def binCDGammaHead (A_hi d_max χ₀ C_DZ : ℝ) (i_ref : ℕ) : ℝ :=
  let K_max := A_hi * d_max
  pullbackLipConst K_max i_ref *
    (d_max + 2 * (5 + K_max) ^ i_ref * (d_max + 1) +
      C_DZ * Real.exp ((830 / 1000) * χ₀ * (i_ref : ℝ)))

lemma binCDGammaHead_nonneg {A_hi d_max C_DZ : ℝ}
    (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) (χ₀ : ℝ) (hCDZ : 0 ≤ C_DZ) (i_ref : ℕ) :
    0 ≤ binCDGammaHead A_hi d_max χ₀ C_DZ i_ref := by
  have := pullbackLipConst_ge_one (by positivity : 0 ≤ A_hi * d_max) i_ref
  dsimp [binCDGammaHead]; positivity

/-- Finite-head (`j ≤ i_ref`) complex curve and velocity difference bounds on `ball 0 (R + 3)` and
`closedBall 0 (R + 2)`. -/
lemma two_curve_head_gamma_and_vel (D D' : RegularOrbitData)
    {c_seq : ℤ → ℝ} {A A' A_hi d_max χ₀ R C_DZ Δ_jet : ℝ} {i_ref j : ℕ}
    (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) (hR : 0 < R) (hCDZ : 0 ≤ C_DZ) (hΔ : 0 ≤ Δ_jet)
    (hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max)
    (hA0 : 0 ≤ A) (hA_hi : A ≤ A_hi) (hA'0 : 0 ≤ A') (hA'_hi : A' ≤ A_hi)
    (hK_eq : D.K_seq = fun m => A * c_seq m)
    (hK'_eq : D'.K_seq = fun m => A' * c_seq m)
    (hΔ0 : |A' - A| + norm2 (D'.z₀ - D.z₀) ≤ Δ_jet)
    (hR3 : R + 3 ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)))
    (hZ_ref : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref)‖ ≤ 1)
    (hZ'_ref : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D'.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D'.K_seq D'.z₀ i_ref)‖ ≤ 1)
    (hZ_diff_ref : ∀ w ∈ ball (0 : ℂ) (3 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖(D'.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D'.K_seq D'.z₀ i_ref)) -
          (D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref))‖ ≤
        C_DZ * Δ_jet * Real.exp ((830 / 1000) * χ₀ * (i_ref : ℝ)))
    (hj : j ≤ i_ref) :
    (∀ ζ ∈ ball (0 : ℂ) (R + 3),
      ‖D'.Γ_C (j : ℤ) ζ - D.Γ_C (j : ℤ) ζ‖ ≤
        binCDGammaHead A_hi d_max χ₀ C_DZ i_ref * Δ_jet) ∧
    (∀ w ∈ closedBall (0 : ℂ) (R + 2),
      ‖deriv (D'.Γ_C (j : ℤ)) w - deriv (D.Γ_C (j : ℤ)) w‖ ≤
        10 * binCDGammaHead A_hi d_max χ₀ C_DZ i_ref * Δ_jet) := by
  set K_max := A_hi * d_max
  have hKm_nn : 0 ≤ K_max := by dsimp [K_max]; positivity
  have hA_le : |A' - A| ≤ Δ_jet := by
    have := Real.sqrt_nonneg (normSq2 (D'.z₀ - D.z₀)); dsimp [norm2] at hΔ0; linarith
  have hz_le : norm2 (D'.z₀ - D.z₀) ≤ Δ_jet := by
    have := abs_nonneg (A' - A); linarith
  have hΓ_ball : ∀ ζ ∈ ball (0 : ℂ) (R + 3),
      ‖D'.Γ_C (j : ℤ) ζ - D.Γ_C (j : ℤ) ζ‖ ≤
        binCDGammaHead A_hi d_max χ₀ C_DZ i_ref * Δ_jet := by
    intro ζ hζ
    have hR_pos : 0 < Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)) := Real.exp_pos _
    have hζ3 : ζ ∈ ball (0 : ℂ) (3 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
      rw [mem_ball, dist_zero_right] at hζ ⊢; linarith
    have hζ4 : ζ ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
      rw [mem_ball, dist_zero_right] at hζ ⊢; linarith
    set u := D.Γ_C (i_ref : ℤ) ζ
    set u' := D'.Γ_C (i_ref : ℤ) ζ
    have hu_im : |u.1.im| ≤ 1 ∧ |u.2.im| ≤ 1 := by
      have h1 : u.1.im = (u - toC2 (sineOrbit D.K_seq D.z₀ i_ref)).1.im := by simp [toC2]
      have h2 : u.2.im = (u - toC2 (sineOrbit D.K_seq D.z₀ i_ref)).2.im := by simp [toC2]
      rw [h1, h2]
      exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans (hZ_ref ζ hζ4),
        ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans (hZ_ref ζ hζ4)⟩
    have hu'_im : |u'.1.im| ≤ 1 ∧ |u'.2.im| ≤ 1 := by
      have h1 : u'.1.im = (u' - toC2 (sineOrbit D'.K_seq D'.z₀ i_ref)).1.im := by simp [toC2]
      have h2 : u'.2.im = (u' - toC2 (sineOrbit D'.K_seq D'.z₀ i_ref)).2.im := by simp [toC2]
      rw [h1, h2]
      exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans (hZ'_ref ζ hζ4),
        ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans (hZ'_ref ζ hζ4)⟩
    have horb_lip : ‖toC2 (sineOrbit D'.K_seq D'.z₀ i_ref) -
          toC2 (sineOrbit D.K_seq D.z₀ i_ref)‖ ≤
        (2 * (5 + K_max) ^ i_ref * (d_max + 1)) * Δ_jet := by
      have hsub : toC2 (sineOrbit D'.K_seq D'.z₀ i_ref) -
          toC2 (sineOrbit D.K_seq D.z₀ i_ref) =
          toC2 (sineOrbit D'.K_seq D'.z₀ i_ref - sineOrbit D.K_seq D.z₀ i_ref) := by
        ext <;> simp [toC2]
      rw [hsub]
      refine (norm_toC2_le_eucNorm2 _).trans ?_
      rw [hK'_eq, hK_eq]
      have hg := sineOrbit_global_lip (A' := A') hd1 hAhi hc_bd hA0 hA_hi D.z₀ D'.z₀ i_ref
      have hdz : d_max * |A' - A| + norm2 (D'.z₀ - D.z₀) ≤ 2 * (d_max + 1) * Δ_jet := by
        have := mul_le_mul_of_nonneg_left hA_le (by linarith : 0 ≤ d_max)
        nlinarith
      calc norm2 (sineOrbit (fun m => A' * c_seq m) D'.z₀ i_ref -
              sineOrbit (fun m => A * c_seq m) D.z₀ i_ref)
          ≤ (5 + K_max) ^ i_ref * (2 * (d_max + 1) * Δ_jet) :=
            hg.trans (mul_le_mul_of_nonneg_left hdz (by positivity))
        _ = _ := by ring
    have hu_diff : ‖u' - u‖ ≤
        (2 * (5 + K_max) ^ i_ref * (d_max + 1) +
          C_DZ * Real.exp ((830 / 1000) * χ₀ * (i_ref : ℝ))) * Δ_jet := by
      have hsplit : u' - u =
          (toC2 (sineOrbit D'.K_seq D'.z₀ i_ref) - toC2 (sineOrbit D.K_seq D.z₀ i_ref)) +
          ((u' - toC2 (sineOrbit D'.K_seq D'.z₀ i_ref)) -
            (u - toC2 (sineOrbit D.K_seq D.z₀ i_ref))) := by abel
      rw [hsplit]
      exact (norm_add_le _ _).trans
        ((add_le_add horb_lip (hZ_diff_ref ζ hζ3)).trans (le_of_eq (by ring)))
    have hadd : j + (i_ref - j) = i_ref := Nat.add_sub_of_le hj
    have hp : pullbackInvC (fun m => A * c_seq m) j (i_ref - j) u = D.Γ_C (j : ℤ) ζ := by
      rw [← hK_eq]; have h := pullbackInvC_Γ_C D j (i_ref - j) ζ; rwa [hadd] at h
    have hp' : pullbackInvC (fun m => A' * c_seq m) j (i_ref - j) u' = D'.Γ_C (j : ℤ) ζ := by
      rw [← hK'_eq]; have h := pullbackInvC_Γ_C D' j (i_ref - j) ζ; rwa [hadd] at h
    have hpl := (pullbackInvC_strip_lip hd1 hAhi hc_bd hA0 hA_hi hA'0 hA'_hi
      j (i_ref - j) hu_im hu'_im).2.2
    rw [hp', hp] at hpl
    have hmono := pullbackLipConst_mono hKm_nn (Nat.sub_le i_ref j)
    have hA_dm : d_max * |A' - A| ≤ d_max * Δ_jet :=
      mul_le_mul_of_nonneg_left hA_le (by linarith)
    calc ‖D'.Γ_C (j : ℤ) ζ - D.Γ_C (j : ℤ) ζ‖
        ≤ pullbackLipConst K_max i_ref *
            (d_max * Δ_jet + (2 * (5 + K_max) ^ i_ref * (d_max + 1) +
              C_DZ * Real.exp ((830 / 1000) * χ₀ * (i_ref : ℝ))) * Δ_jet) :=
          hpl.trans (mul_le_mul hmono (add_le_add hA_dm hu_diff)
            (add_nonneg (by positivity) (norm_nonneg _))
            (le_trans zero_le_one (pullbackLipConst_ge_one hKm_nn i_ref)))
      _ = binCDGammaHead A_hi d_max χ₀ C_DZ i_ref * Δ_jet := by
          dsimp [binCDGammaHead]; ring
  refine ⟨hΓ_ball, fun w hw => ?_⟩
  have hFd_diff : Differentiable ℂ (fun ζ => D'.Γ_C (j : ℤ) ζ - D.Γ_C (j : ℤ) ζ) :=
    (D'.differentiable_Γ_C (j : ℤ)).sub (D.differentiable_Γ_C (j : ℤ))
  have hCG_nn := binCDGammaHead_nonneg hAhi hd1 χ₀ hCDZ i_ref
  have hcau := (cauchy_deriv_shifted_le (by linarith : 0 ≤ R + 2) one_pos (by positivity)
    hFd_diff.differentiableOn
    (fun ζ hζ => hΓ_ball ζ (by simpa [add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using hζ)) hw).1
  have hd_eq : deriv (fun ζ => D'.Γ_C (j : ℤ) ζ - D.Γ_C (j : ℤ) ζ) w =
      deriv (D'.Γ_C (j : ℤ)) w - deriv (D.Γ_C (j : ℤ)) w :=
    (((D'.differentiable_Γ_C (j : ℤ) w).hasDerivAt).sub
      ((D.differentiable_Γ_C (j : ℤ) w).hasDerivAt)).deriv
  rw [hd_eq] at hcau
  exact hcau.trans (le_of_eq (by ring))

noncomputable def binCHeadLip (K_B A_hi d_max χ₀ R C_DZ η_Q : ℝ) (i_ref : ℕ) : ℝ :=
  let K_max := A_hi * d_max
  let M_pull := pullbackLipConst K_max i_ref
  let M_im := pullbackImBound K_max i_ref
  let C_dΓ := binCDGammaHead A_hi d_max χ₀ C_DZ i_ref
  let M_c := compBoundConst K_B (10 * M_pull) ((1 / 4 : ℝ) * η_Q)
  let L_c := compLipConst K_B (10 * M_pull) (10 * C_dΓ) ((1 / 4 : ℝ) * η_Q)
  let C_U := shearBilinLipConst K_B K_max d_max M_c L_c (Real.exp M_im) (Real.exp M_im * C_dΓ)
  let r_h := headRadius K_B K_max i_ref η_Q
  2 * C_dΓ + 2 * L_c + (1 + ∑ k ∈ Finset.range 5, (10 * R / r_h) ^ k) * C_U

lemma binCHeadLip_nonneg {K_B A_hi d_max χ₀ R C_DZ η_Q : ℝ} {i_ref : ℕ}
    (hKB : 1 ≤ K_B) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) (hR : 0 < R)
    (hCDZ : 0 ≤ C_DZ) (hη : 0 < η_Q) :
    0 ≤ binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref := by
  have hMp := pullbackLipConst_ge_one (by positivity : 0 ≤ A_hi * d_max) i_ref
  have hCdΓ := binCDGammaHead_nonneg hAhi hd1 χ₀ hCDZ i_ref
  have hrh := (headRadius_pos (K_max := A_hi * d_max) hKB (by positivity) i_ref hη).1
  have hMc := compBoundConst_nonneg (K_B := K_B) (M_v := 10 * pullbackLipConst (A_hi * d_max) i_ref)
    (η_Q := (1 / 4 : ℝ) * η_Q) (by linarith) (by positivity) (by positivity)
  have hLc := compLipConst_nonneg (K_B := K_B) (M_v := 10 * pullbackLipConst (A_hi * d_max) i_ref)
    (C_dv := 10 * binCDGammaHead A_hi d_max χ₀ C_DZ i_ref)
    (η_Q := (1 / 4 : ℝ) * η_Q) (by linarith) (by positivity) (by positivity) (by positivity)
  have hCU := shearBilinLipConst_nonneg (K_B := K_B) (K_max := A_hi * d_max) (d_max := d_max)
    (M_cos := Real.exp (pullbackImBound (A_hi * d_max) i_ref))
    (C_dcos := Real.exp (pullbackImBound (A_hi * d_max) i_ref) *
      binCDGammaHead A_hi d_max χ₀ C_DZ i_ref)
    (by linarith) (by positivity) (by linarith) hMc hLc (Real.exp_nonneg _) (by positivity)
  have hsum : 0 ≤ ∑ k ∈ Finset.range 5,
      (10 * R / headRadius K_B (A_hi * d_max) i_ref η_Q) ^ k :=
    Finset.sum_nonneg fun k _ => pow_nonneg (by positivity) k
  dsimp [binCHeadLip]; nlinarith

/-- Finite-head Lipschitz bounds for `C.Γ 0 t`, `curveCompSeq (B_fam A) C 0 t`, and
`curveShearStep (B_fam A) C i t - tay4 (curveShearStep (B_fam A) C i) t` (`i < i_ref`). -/
lemma two_curve_head_lip (D D' : RegularOrbitData)
    {d : SineSchedule} {i₀ : Fin d.period} {B B' : Matrix (Fin 2) (Fin 2) ℝ}
    {A A' K_B A_hi d_max χ₀ R C_DZ η_Q Δ_jet : ℝ} {i_ref : ℕ}
    {z_lift z_lift' E Y E' Y' : ℝ × ℝ} {χ χ' : ℝ}
    (hKB : 1 ≤ K_B) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) (hR : 0 < R)
    (hCDZ : 0 ≤ C_DZ) (hη : 0 < η_Q) (hΔ : 0 ≤ Δ_jet)
    (hd_bd : ∀ n : ℕ, |d.entry n| ≤ d_max)
    (hA_pos : 0 < A) (hA_hi : A ≤ A_hi) (hA'_pos : 0 < A') (hA'_hi : A' ≤ A_hi)
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hreg' : IsScheduleRegular A' d (i₀, radianLiftProj z_lift') E' Y' χ')
    (hB_det : B.det ≠ 0) (hB'_det : B'.det ≠ 0)
    (hbr : B.det * det2 E Y = 1) (hbr' : B'.det * det2 E' Y' = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det)
    (C' : CanonicalStableCurve A' d i₀.val z_lift' E' Y' B'.det)
    (hD : D = mkRegularOrbitData hA_pos hB_det (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr)
    (hD' : D' = mkRegularOrbitData hA'_pos hB'_det (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr')
    (hΔ0 : |A' - A| + norm2 (z_lift' - z_lift) ≤ Δ_jet)
    (hR3 : R + 3 ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)))
    (hd₀_hi : |B.det| ≤ K_B) (_hd₀'_hi : |B'.det| ≤ K_B)
    (hB_hi : ∀ v, ‖matAppC B v‖ ≤ K_B * ‖v‖) (hB'_hi : ∀ v, ‖matAppC B' v‖ ≤ K_B * ‖v‖)
    (hBi_hi : ∀ v, ‖matAppC B⁻¹ v‖ ≤ K_B * ‖v‖) (hBi'_hi : ∀ v, ‖matAppC B'⁻¹ v‖ ≤ K_B * ‖v‖)
    (hBdet_lip : |B'.det - B.det| ≤ K_B * |A' - A|)
    (hB_lip : ∀ v, ‖matAppC B' v - matAppC B v‖ ≤ K_B * |A' - A| * ‖v‖)
    (hBi_lip : ∀ v, ‖matAppC B'⁻¹ v - matAppC B⁻¹ v‖ ≤ K_B * |A' - A| * ‖v‖)
    (hreal_Q : ∀ j ≤ i_ref, ∀ s ∈ Icc (-R) R, η_Q ≤ normSq2 (matApp B (deriv (D.Γ (j : ℤ)) s)))
    (hreal'_Q : ∀ j ≤ i_ref, ∀ s ∈ Icc (-R) R, η_Q ≤ normSq2 (matApp B' (deriv (D'.Γ (j : ℤ)) s)))
    (hZ_ref : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref)‖ ≤ 1)
    (hZ'_ref : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D'.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D'.K_seq D'.z₀ i_ref)‖ ≤ 1)
    (hZ_diff_ref : ∀ w ∈ ball (0 : ℂ) (3 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖(D'.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D'.K_seq D'.z₀ i_ref)) -
          (D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref))‖ ≤
        C_DZ * Δ_jet * Real.exp ((830 / 1000) * χ₀ * (i_ref : ℝ)))
    {t : ℝ} (ht : t ∈ Icc (-R) R) :
    norm2 (C'.Γ 0 t - C.Γ 0 t) ≤ binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref * Δ_jet ∧
    norm2 (curveCompSeq B' C' 0 t - curveCompSeq B C 0 t) ≤
      binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref * Δ_jet ∧
    (∀ i < i_ref,
      |(curveShearStep B' C' i t - tay4 (curveShearStep B' C' i) t) -
          (curveShearStep B C i t - tay4 (curveShearStep B C i) t)| ≤
        binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref * Δ_jet) := by
  let c_seq : ℤ → ℝ := fun m => d.entry (i₀.val + m).natAbs
  have hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max := fun n => hd_bd _
  have hK_eq : D.K_seq = fun m => A * c_seq m := by rw [hD]; rfl
  have hK'_eq : D'.K_seq = fun m => A' * c_seq m := by rw [hD']; rfl
  have hz_eq : D.z₀ = z_lift ∧ D'.z₀ = z_lift' := ⟨by rw [hD]; rfl, by rw [hD']; rfl⟩
  have hΔ0_D : |A' - A| + norm2 (D'.z₀ - D.z₀) ≤ Δ_jet := by rw [hz_eq.1, hz_eq.2]; exact hΔ0
  have hA_le : |A' - A| ≤ Δ_jet := by
    have := Real.sqrt_nonneg (normSq2 (z_lift' - z_lift)); dsimp [norm2] at hΔ0; linarith
  set K_max := A_hi * d_max
  have hKm_nn : 0 ≤ K_max := mul_nonneg (by linarith) (by linarith)
  set M_pull := pullbackLipConst K_max i_ref
  set M_im := pullbackImBound K_max i_ref
  set C_dΓ := binCDGammaHead A_hi d_max χ₀ C_DZ i_ref
  set r_h := headRadius K_B K_max i_ref η_Q
  obtain ⟨hrh_pos, hrh_half⟩ := headRadius_pos hKB hKm_nn i_ref hη
  have hMp_ge1 := pullbackLipConst_ge_one hKm_nn i_ref
  have hCdΓ_nn := binCDGammaHead_nonneg hAhi hd1 χ₀ hCDZ i_ref
  have hg_vel := fun j hj => two_curve_head_gamma_and_vel D D' hAhi hd1 hR hCDZ hΔ hc_bd
    hA_pos.le hA_hi hA'_pos.le hA'_hi hK_eq hK'_eq hΔ0_D hR3 hZ_ref hZ'_ref hZ_diff_ref (j := j) hj
  have hquad := fun (j : ℕ) (hj : j ≤ i_ref) (s : ℝ) (hs : s ∈ Icc (-R) R)
      {w : ℂ} (hw : w ∈ closedBall (s : ℂ) r_h) =>
    single_curve_head_quad_lower D hKB hAhi hd1 hR hη hc_bd hA_pos.le hA_hi hK_eq
      hR3 hZ_ref hB_hi (hreal_Q j hj) hj hs hw
  have hquad' := fun (j : ℕ) (hj : j ≤ i_ref) (s : ℝ) (hs : s ∈ Icc (-R) R)
      {w : ℂ} (hw : w ∈ closedBall (s : ℂ) r_h) =>
    single_curve_head_quad_lower D' hKB hAhi hd1 hR hη hc_bd hA'_pos.le hA'_hi hK'_eq
      hR3 hZ'_ref hB'_hi (hreal'_Q j hj) hj hs hw
  have hreal_all := shearStepComplex_real_and_tay4 hA_pos hB_det
    (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr C
  have hreal'_all := shearStepComplex_real_and_tay4 hA'_pos hB'_det
    (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr' C'
  rw [← hD] at hreal_all
  rw [← hD'] at hreal'_all
  have ht_abs : |t| ≤ R := abs_le.mpr ht
  have ht_R3 : (t : ℂ) ∈ ball (0 : ℂ) (R + 3) := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  have ht_cb : (t : ℂ) ∈ closedBall (t : ℂ) r_h := mem_closedBall_self hrh_pos.le
  have ht_R2 : (t : ℂ) ∈ closedBall (0 : ℂ) (R + 2) := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  set M_c := compBoundConst K_B (10 * M_pull) ((1 / 4 : ℝ) * η_Q)
  set L_c := compLipConst K_B (10 * M_pull) (10 * C_dΓ) ((1 / 4 : ℝ) * η_Q)
  set C_U := shearBilinLipConst K_B K_max d_max M_c L_c (Real.exp M_im) (Real.exp M_im * C_dΓ)
  have hMc_nn := compBoundConst_nonneg (K_B := K_B) (M_v := 10 * M_pull) (η_Q := (1 / 4) * η_Q)
    (by linarith) (by positivity) (by positivity)
  have hLc_nn := compLipConst_nonneg (K_B := K_B) (M_v := 10 * M_pull) (C_dv := 10 * C_dΓ)
    (η_Q := (1 / 4) * η_Q) (by linarith) (by positivity) (by positivity) (by positivity)
  have hCU_nn := shearBilinLipConst_nonneg (K_B := K_B) (K_max := K_max) (d_max := d_max)
    (M_cos := Real.exp M_im) (C_dcos := Real.exp M_im * C_dΓ)
    (by linarith) (by dsimp [K_max]; positivity) (by linarith)
    hMc_nn hLc_nn (Real.exp_nonneg _) (by positivity)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range 5, (10 * R / r_h) ^ k :=
    Finset.sum_nonneg fun k _ => pow_nonneg (by positivity) k
  have hB_lip_Δ : ∀ z, ‖matAppC B' z - matAppC B z‖ ≤ K_B * Δ_jet * ‖z‖ :=
    fun z => (hB_lip z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (by linarith)) (norm_nonneg z))
  have hBi_lip_Δ : ∀ z, ‖matAppC B'⁻¹ z - matAppC B⁻¹ z‖ ≤ K_B * Δ_jet * ‖z‖ :=
    fun z => (hBi_lip z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (by linarith)) (norm_nonneg z))
  -- (1) `C'.Γ 0 t - C.Γ 0 t`
  have hC0_eq : C.Γ 0 t = D.Γ 0 t := by
    have := canonicalCurve_unique hA_pos hB_det (z := (i₀, radianLiftProj z_lift))
      rfl hreg hbr C (mkCanonicalCurve hA_pos hB_det rfl hreg hbr) 0 t
    rw [this]; change (mkRegularOrbitData _ _ _ _ _).Γ 0 t = _; rw [← hD]
  have hC0'_eq : C'.Γ 0 t = D'.Γ 0 t := by
    have := canonicalCurve_unique hA'_pos hB'_det (z := (i₀, radianLiftProj z_lift'))
      rfl hreg' hbr' C' (mkCanonicalCurve hA'_pos hB'_det rfl hreg' hbr') 0 t
    rw [this]; change (mkRegularOrbitData _ _ _ _ _).Γ 0 t = _; rw [← hD']
  have hpos_lip : norm2 (C'.Γ 0 t - C.Γ 0 t) ≤ 2 * C_dΓ * Δ_jet := by
    rw [hC0'_eq, hC0_eq]
    have hto : toC2 (D'.Γ 0 t - D.Γ 0 t) = D'.Γ_C 0 (t : ℂ) - D.Γ_C 0 (t : ℂ) := by
      rw [← D'.toC2_Γ 0 t, ← D.toC2_Γ 0 t]; ext <;> simp [toC2]
    calc norm2 (D'.Γ 0 t - D.Γ 0 t)
        ≤ 2 * ‖toC2 (D'.Γ 0 t - D.Γ 0 t)‖ := eucNorm2_le_two_mul_norm_toC2 _
      _ ≤ 2 * (C_dΓ * Δ_jet) := by
          rw [hto]
          exact mul_le_mul_of_nonneg_left ((hg_vel 0 (Nat.zero_le _)).1 (t : ℂ) ht_R3) (by norm_num)
      _ = 2 * C_dΓ * Δ_jet := by ring
  -- (2) `curveCompSeq B' C' 0 t - curveCompSeq B C 0 t`
  have hcomp_lip : norm2 (curveCompSeq B' C' 0 t - curveCompSeq B C 0 t) ≤ 2 * L_c * Δ_jet := by
    have hto : toC2 (curveCompSeq B' C' 0 t - curveCompSeq B C 0 t) =
        compComplex B' (D'.Γ_C 0) (t : ℂ) - compComplex B (D.Γ_C 0) (t : ℂ) := by
      rw [(hreal'_all.1 0 t).2.2, (hreal_all.1 0 t).2.2]; ext <;> simp [toC2]
    have hq0 := hquad 0 (Nat.zero_le _) t ht ht_cb
    have hq0' := hquad' 0 (Nat.zero_le _) t ht ht_cb
    have hdc := norm_vecCompC_sub_le (M_v := 10 * M_pull) (C_dv := 10 * C_dΓ)
      (η_Q := (1 / 4 : ℝ) * η_Q) hKB (by positivity) (by positivity) (by positivity) hΔ
      hq0.2.1 hq0'.2.1 ((hg_vel 0 (Nat.zero_le _)).2 (t : ℂ) ht_R2)
      hB_hi hB'_hi hBi_hi hB_lip_Δ hBi_lip_Δ hq0.2.2.1 hq0'.2.2.1
    calc norm2 (curveCompSeq B' C' 0 t - curveCompSeq B C 0 t)
        ≤ 2 * ‖toC2 (curveCompSeq B' C' 0 t - curveCompSeq B C 0 t)‖ :=
          eucNorm2_le_two_mul_norm_toC2 _
      _ ≤ 2 * (L_c * Δ_jet) := by rw [hto]; exact mul_le_mul_of_nonneg_left hdc (by norm_num)
      _ = 2 * L_c * Δ_jet := by ring
  refine ⟨hpos_lip.trans ?_, hcomp_lip.trans ?_, fun i hi => ?_⟩
  · apply mul_le_mul_of_nonneg_right _ hΔ
    dsimp [binCHeadLip]; nlinarith
  · apply mul_le_mul_of_nonneg_right _ hΔ
    dsimp [binCHeadLip]; nlinarith
  -- (3) Head shear step + `tay4` for `i < i_ref`
  have hi_le : i ≤ i_ref := Nat.le_of_lt hi
  have hi1_le : i + 1 ≤ i_ref := hi
  have hcast1 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
  let U_C := shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))
  let U_C' := shearStepComplex B' D'.K_seq (i : ℤ) (D'.Γ_C (i : ℤ)) (D'.Γ_C ((i : ℤ) + 1))
  have hU_on_ball : ∀ s ∈ Icc (-R) R, ∀ w ∈ closedBall (s : ℂ) r_h,
      ‖U_C' w - U_C w‖ ≤ C_U * Δ_jet := by
    intro s hs w hw
    have hs_abs : |s| ≤ R := abs_le.mpr hs
    have hw_sub : ‖w - (s : ℂ)‖ ≤ r_h := by simpa [mem_closedBall, dist_eq_norm] using hw
    have htri : ‖w‖ ≤ ‖w - (s : ℂ)‖ + ‖(s : ℂ)‖ := by simpa using norm_add_le (w - (s : ℂ)) (s : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    have hw_R2 : w ∈ closedBall (0 : ℂ) (R + 2) := by
      rw [mem_closedBall, dist_zero_right]; linarith
    have hw_R3 : w ∈ ball (0 : ℂ) (R + 3) := by
      rw [mem_ball, dist_zero_right]; linarith
    have hqi := hquad i hi_le s hs hw
    have hqi' := hquad' i hi_le s hs hw
    have hqi1 := hquad (i + 1) hi1_le s hs hw
    have hqi1' := hquad' (i + 1) hi1_le s hs hw
    rw [hcast1] at hqi1 hqi1'
    have hdvi := (hg_vel i hi_le).2 w hw_R2
    have hdvi1 := (hg_vel (i + 1) hi1_le).2 w hw_R2
    rw [hcast1] at hdvi1
    have hdcos : ‖Complex.cos (D'.Γ_C (i : ℤ) w).1 - Complex.cos (D.Γ_C (i : ℤ) w).1‖ ≤
        (Real.exp M_im * C_dΓ) * Δ_jet := by
      calc ‖Complex.cos (D'.Γ_C (i : ℤ) w).1 - Complex.cos (D.Γ_C (i : ℤ) w).1‖
          ≤ Real.exp M_im * ‖(D'.Γ_C (i : ℤ) w - D.Γ_C (i : ℤ) w).1‖ :=
            norm_complex_cos_sub_le_strip hqi'.1 hqi.1
        _ ≤ Real.exp M_im * (C_dΓ * Δ_jet) :=
            mul_le_mul_of_nonneg_left
              ((le_max_left _ _).trans ((hg_vel i hi_le).1 w hw_R3)) (Real.exp_nonneg _)
        _ = _ := by ring
    have hc0 := norm_vecCompC_le (M_v := 10 * M_pull) (η_Q := (1 / 4 : ℝ) * η_Q)
      (by linarith) (by positivity) (by positivity) hqi.2.1 hB_hi hBi_hi hqi.2.2.1
    have hc0' := norm_vecCompC_le (M_v := 10 * M_pull) (η_Q := (1 / 4 : ℝ) * η_Q)
      (by linarith) (by positivity) (by positivity) hqi'.2.1 hB'_hi hBi'_hi hqi'.2.2.1
    have hc1 := norm_vecCompC_le (M_v := 10 * M_pull) (η_Q := (1 / 4 : ℝ) * η_Q)
      (by linarith) (by positivity) (by positivity) hqi1.2.1 hB_hi hBi_hi hqi1.2.2.1
    have hc1' := norm_vecCompC_le (M_v := 10 * M_pull) (η_Q := (1 / 4 : ℝ) * η_Q)
      (by linarith) (by positivity) (by positivity) hqi1'.2.1 hB'_hi hBi'_hi hqi1'.2.2.1
    have hdc0 := norm_vecCompC_sub_le (M_v := 10 * M_pull) (C_dv := 10 * C_dΓ)
      (η_Q := (1 / 4 : ℝ) * η_Q) hKB (by positivity) (by positivity) (by positivity) hΔ
      hqi.2.1 hqi'.2.1 hdvi hB_hi hB'_hi hBi_hi hB_lip_Δ hBi_lip_Δ hqi.2.2.1 hqi'.2.2.1
    have hdc1 := norm_vecCompC_sub_le (M_v := 10 * M_pull) (C_dv := 10 * C_dΓ)
      (η_Q := (1 / 4 : ℝ) * η_Q) hKB (by positivity) (by positivity) (by positivity) hΔ
      hqi1.2.1 hqi1'.2.1 hdvi1 hB_hi hB'_hi hBi_hi hB_lip_Δ hBi_lip_Δ hqi1.2.2.1 hqi1'.2.2.1
    have hKi_bd : |D.K_seq (i : ℤ)| ≤ K_max := by
      rw [hK_eq, abs_mul, abs_of_pos hA_pos]
      exact mul_le_mul hA_hi (hc_bd i) (abs_nonneg _) (by linarith)
    have hKi'_bd : |D'.K_seq (i : ℤ)| ≤ K_max := by
      rw [hK'_eq, abs_mul, abs_of_pos hA'_pos]
      exact mul_le_mul hA'_hi (hc_bd i) (abs_nonneg _) (by linarith)
    have hdKi : |D'.K_seq (i : ℤ) - D.K_seq (i : ℤ)| ≤ d_max * Δ_jet := by
      rw [hK'_eq, hK_eq, ← sub_mul, abs_mul]
      calc |A' - A| * |c_seq i| ≤ Δ_jet * d_max :=
            mul_le_mul hA_le (hc_bd i) (abs_nonneg _) hΔ
        _ = d_max * Δ_jet := by ring
    exact norm_shear_bilinear_sub_le (by linarith) (by dsimp [K_max]; positivity) (by linarith)
      hMc_nn hLc_nn (Real.exp_nonneg _) (by positivity) hΔ
      hd₀_hi (hBdet_lip.trans (mul_le_mul_of_nonneg_left hA_le (by linarith)))
      hKi_bd hKi'_bd hdKi
      (norm_complex_cos_le_exp_strip hqi.1) (norm_complex_cos_le_exp_strip hqi'.1) hdcos
      hc0 hc0' hdc0 hc1 hc1' hdc1
  have h0_Icc : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hhol_U : DifferentiableOn ℂ U_C (ball (0 : ℂ) r_h) :=
    (shearStepComplex_holo B D.K_seq (i : ℤ) (D.differentiable_Γ_C (i : ℤ))
      (D.differentiable_Γ_C ((i : ℤ) + 1))
      (fun w hw => (hquad i hi_le 0 h0_Icc (ball_subset_closedBall hw)).2.2.2)
      (fun w hw => by
        rw [← hcast1]
        exact (hquad (i + 1) hi1_le 0 h0_Icc (ball_subset_closedBall hw)).2.2.2)).2.2
  have hhol_U' : DifferentiableOn ℂ U_C' (ball (0 : ℂ) r_h) :=
    (shearStepComplex_holo B' D'.K_seq (i : ℤ) (D'.differentiable_Γ_C (i : ℤ))
      (D'.differentiable_Γ_C ((i : ℤ) + 1))
      (fun w hw => (hquad' i hi_le 0 h0_Icc (ball_subset_closedBall hw)).2.2.2)
      (fun w hw => by
        rw [← hcast1]
        exact (hquad' (i + 1) hi1_le 0 h0_Icc (ball_subset_closedBall hw)).2.2.2)).2.2
  have hpt_t : |curveShearStep B' C' i t - curveShearStep B C i t| ≤ C_U * Δ_jet := by
    have h1 := hU_on_ball t ht (t : ℂ) ht_cb
    dsimp [U_C', U_C] at h1
    rw [(hreal'_all.2 i t).1, (hreal_all.2 i t).1, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  have htay_t : |tay4 (curveShearStep B' C' i) t - tay4 (curveShearStep B C i) t| ≤
      (∑ k ∈ Finset.range 5, (10 * R / r_h) ^ k) * (C_U * Δ_jet) := by
    have h1 := norm_tay4C_le_of_ball (F := fun ζ => U_C' ζ - U_C ζ)
      hrh_pos (mul_nonneg hCU_nn hΔ) hR.le (hhol_U'.sub hhol_U)
      (fun ζ hζ => hU_on_ball 0 h0_Icc ζ (ball_subset_closedBall hζ))
      (w := (t : ℂ)) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht_abs)
    rw [tay4C_sub_on_ball hrh_pos hhol_U' hhol_U (t : ℂ)] at h1
    dsimp [U_C', U_C] at h1
    rw [(hreal'_all.2 i t).2, (hreal_all.2 i t).2, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  have hsplit : (curveShearStep B' C' i t - tay4 (curveShearStep B' C' i) t) -
      (curveShearStep B C i t - tay4 (curveShearStep B C i) t) =
      (curveShearStep B' C' i t - curveShearStep B C i t) -
        (tay4 (curveShearStep B' C' i) t - tay4 (curveShearStep B C i) t) := by ring
  rw [hsplit]
  refine (abs_sub _ _).trans ((add_le_add hpt_t htay_t).trans ?_)
  calc C_U * Δ_jet + (∑ k ∈ Finset.range 5, (10 * R / r_h) ^ k) * (C_U * Δ_jet)
      = ((1 + ∑ k ∈ Finset.range 5, (10 * R / r_h) ^ k) * C_U) * Δ_jet := by ring
    _ ≤ binCHeadLip K_B A_hi d_max χ₀ R C_DZ η_Q i_ref * Δ_jet := by
        apply mul_le_mul_of_nonneg_right _ hΔ
        dsimp [binCHeadLip]; nlinarith

attribute [irreducible] binCDGammaHead headRadius binCHeadLip

end SmallParameterStandardMap.Rigidity.R23
