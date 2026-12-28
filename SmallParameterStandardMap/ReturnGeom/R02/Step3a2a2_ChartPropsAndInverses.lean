module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3a2a1_BoxHoloAndCoordMaps

@[expose] public section

/-!
# `R02` Stage 3a2a2: Saddle Chart Core Properties, Explicit Inverses, and Cauchy Lipschitz Bounds

Establishes the per-`K` analytic properties of `psiChart` and its explicit local inverses
`psiChartInv`:
1. `depIdx`, `arrIdx`, and `psiChartInv` for `j = 0, 1, 2`.
2. `holo2_lipschitz_half_ball` (2D Cauchy-estimate Lipschitz bound on half-balls) and
   `sepLim_lip_half_ball` (`‖sepLim u₁ - sepLim u₂‖ ≤ 8 ‖u₁ - u₂‖` on `ball 0 (1 / 2)`).
3. `psiChart_core_props`: holomorphy, `det = 1`, uniform bounds, 1-step conjugacy, `slowRev` /
   `slowRevPi` symmetries, and realness on `ball 0 ρ₂`.
4. `psiChartInv1_props_of_sym`: holomorphy, `det = 1`, range inclusion, and two-sided inverse
   identities for `psiChartInv ... 1`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Chart indices, explicit `Ψ_j` inverses, and Lipschitz bounds -/

/-- Departure chart index: `1` for `sgn = 1` (`+`), `2` for `sgn = -1` (`-`). -/
noncomputable def depIdx (sgn : ℝ) : Fin 3 := if sgn = 1 then 1 else 2

/-- Arrival chart index: `2` for `sgn = 1` (`+`), `1` for `sgn = -1` (`-`). -/
noncomputable def arrIdx (sgn : ℝ) : Fin 3 := if sgn = 1 then 2 else 1

/-- Explicit local inverse of `psiChart K Φ_sym A_can j` for `j = 0, 1, 2`. -/
noncomputable def psiChartInv (K : ℝ) (Φ_sym_inv : ℂ × ℂ → ℂ × ℂ) (A_can : ℂ → ℂ) :
    Fin 3 → ℂ × ℂ → ℂ × ℂ
  | 0 => fun w => Φ_sym_inv (eigLinInv K w)
  | 1 => fun w =>
      sigmaCan (Splitting.R01.hSaddle K / 3) A_can
        (Φ_sym_inv (eigLinInv K (slowRev (slowStep K (slowRev w)))))
  | 2 => fun w =>
      Prod.swap (sigmaCan (Splitting.R01.hSaddle K / 3) A_can
        (Φ_sym_inv (eigLinInv K (slowRev (slowStep K (slowRev (slowRevPi w)))))))

/-- Mean-value Lipschitz bound for a holomorphic map `f : ℂ × ℂ → ℂ × ℂ` bounded by `M` on `ball c (2 r)`. -/
lemma holo2_lipschitz_half_ball {f : ℂ × ℂ → ℂ × ℂ} {c : ℂ × ℂ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (ball c (2 * r)))
    (hbd : ∀ z ∈ ball c (2 * r), ‖f z‖ ≤ M) :
    ∀ z₁ ∈ ball c r, ∀ z₂ ∈ ball c r, ‖f z₁ - f z₂‖ ≤ (4 * M / r) * ‖z₁ - z₂‖ := by
  have hfd_le : ∀ z ∈ ball c r, ‖fderiv ℂ f z‖ ≤ 4 * M / r := fun z hz => by
    have hsub : closedBall z (r / 2) ⊆ ball c (2 * r) := fun w hw => by
      rw [mem_ball, dist_eq_norm]; rw [mem_closedBall, dist_eq_norm] at hw
      have hz' : ‖z - c‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
      have htri := norm_add_le (w - z) (z - c); rw [sub_add_sub_cancel] at htri; linarith
    have hsub_ball : ball z r ⊆ ball c (2 * r) := fun w hw => by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have hz' : ‖z - c‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
      have htri := norm_add_le (w - z) (z - c); rw [sub_add_sub_cancel] at htri; linarith
    have h1 : ∀ u : ℂ × ℂ, ‖u‖ ≤ 1 → ‖fderiv ℂ f z u‖ ≤ 4 * M / r := fun u hu => by
      let g : ℂ → ℂ × ℂ := fun ζ => f (z + ζ • u)
      have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) (r / 2)) := fun ζ hζ => by
        have hin : z + ζ • u ∈ ball c (2 * r) := hsub (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
          have hζn : ‖ζ‖ ≤ r / 2 := mem_closedBall_zero_iff.mp hζ
          nlinarith [norm_nonneg ζ, norm_nonneg u])
        exact ((hf.differentiableAt (isOpen_ball.mem_nhds hin)).comp ζ
          ((differentiableAt_const z).add (differentiableAt_id.smul_const u))).differentiableWithinAt
      have hg_bd : ∀ ζ ∈ closedBall (0 : ℂ) (r / 2), ‖g ζ‖ ≤ M := fun ζ hζ => by
        refine hbd _ (hsub ?_)
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
        have hζn : ‖ζ‖ ≤ r / 2 := mem_closedBall_zero_iff.mp hζ
        nlinarith [norm_nonneg ζ, norm_nonneg u]
      have hg_der : HasDerivAt g (fderiv ℂ f z u) 0 := by
        have hlin : HasDerivAt (fun τ : ℂ => z + τ • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add z
        have hfz := (hf.differentiableAt (isOpen_ball.mem_nhds (hsub_ball (mem_ball_self hr)))).hasFDerivAt
        have h0 : z + (0 : ℂ) • u = z := by simp
        rw [← h0] at hfz
        exact (hfz.comp_hasDerivAt (f := fun τ : ℂ => z + τ • u) (0 : ℂ) hlin).congr_deriv (by rw [h0])
      have hc := norm_deriv_le_of_closedBall hg_diff (by positivity : 0 < r / 2) Subset.rfl hg_bd
      rw [hg_der.deriv] at hc
      calc ‖fderiv ℂ f z u‖ ≤ M / (r / 2) := hc
        _ = 2 * M / r := by ring
        _ ≤ 4 * M / r := by gcongr; linarith
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
      by_cases hu : u = 0
      · subst hu; simp
      · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have h1' := h1 ((‖u‖ : ℂ)⁻¹ • u) (by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at h1'
        rw [inv_mul_le_iff₀ hpos] at h1'; linarith
  intro z₁ hz₁ z₂ hz₂
  exact (convex_ball c r).norm_image_sub_le_of_norm_fderivWithin_le
    (fun z hz => (hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))).differentiableWithinAt)
    (fun z hz => by
      rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hz)
        (hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz)))]
      exact hfd_le z hz) hz₂ hz₁

/-- Lipschitz bound `‖sepLim u₁ - sepLim u₂‖ ≤ 8 ‖u₁ - u₂‖` on `ball 0 (1 / 2)`. -/
lemma sepLim_lip_half_ball {u₁ u₂ : ℂ} (hu₁ : ‖u₁‖ < 1 / 2) (hu₂ : ‖u₂‖ < 1 / 2) :
    ‖sepLim u₁ - sepLim u₂‖ ≤ 8 * ‖u₁ - u₂‖ := by
  refine (convex_ball (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (sepLim_hasDerivAt_and_ode (by linarith [mem_ball_zero_iff.mp hz])).1.differentiableAt)
    (fun z hz => ?_) (mem_ball_zero_iff.mpr hu₂) (mem_ball_zero_iff.mpr hu₁)
  have hzn : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
  rw [(sepLim_hasDerivAt_and_ode (by linarith)).1.deriv, Prod.norm_def]
  have hc := cSep_bounds
  have hcu : ‖(cSep : ℂ) * z‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc.1]; nlinarith [norm_nonneg z]
  have hden : 1 / 2 ≤ ‖1 + ((cSep : ℂ) * z) ^ 2‖ := by
    have ht := norm_sub_norm_le (1 : ℂ) (-(((cSep : ℂ) * z) ^ 2))
    simp only [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at ht; nlinarith [norm_nonneg ((cSep : ℂ) * z)]
  have hsq2 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h1s : ‖(1 : ℂ) / (Real.sqrt 2 : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact div_le_one_of_le₀ hsq2 (by linarith)
  refine max_le ?_ ?_
  · rw [norm_div]; exact (div_le_div₀ (by norm_num) h1s (by norm_num) hden).trans (by norm_num)
  · rw [norm_div, norm_mul, norm_pow]
    have hnum : ‖1 - ((cSep : ℂ) * z) ^ 2‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) (((cSep : ℂ) * z) ^ 2); rw [norm_one, norm_pow] at this
      nlinarith [norm_nonneg ((cSep : ℂ) * z)]
    have hmul : ‖(1 : ℂ) / (Real.sqrt 2 : ℂ)‖ * ‖1 - ((cSep : ℂ) * z) ^ 2‖ ≤ 2 := by nlinarith [norm_nonneg ((1 : ℂ) / (Real.sqrt 2 : ℂ))]
    have hden2 : 1 / 4 ≤ ‖1 + ((cSep : ℂ) * z) ^ 2‖ ^ 2 := by nlinarith
    exact (div_le_div₀ (by norm_num) hmul (by norm_num) hden2).trans (by norm_num)

/-- Jacobian and determinant of `slowRev`. -/
lemma det_jacMat_slowRev (z : ℂ × ℂ) :
    DifferentiableAt ℂ slowRev z ∧ (jacMat slowRev z).det = -1 := by
  have hfd : HasFDerivAt slowRev
      ((-ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)) z :=
    ((hasFDerivAt_fst (𝕜 := ℂ) (p := z)).neg.prodMk (hasFDerivAt_snd (𝕜 := ℂ) (p := z))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  refine ⟨hfd.differentiableAt, ?_⟩
  have hJ : jacMat slowRev z = !![(-1 : ℂ), 0; 0, 1] :=
    jacMat_eq_of_hasFDerivAt hfd (by ext <;> simp) (by ext <;> simp)
  rw [hJ, Matrix.det_fin_two]; simp

/-- Jacobian and determinant of `slowRevPi`. -/
lemma det_jacMat_slowRevPi (z : ℂ × ℂ) :
    DifferentiableAt ℂ slowRevPi z ∧ (jacMat slowRevPi z).det = -1 := by
  have hfd : HasFDerivAt slowRevPi
      ((-ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)) z := by
    have h0 := (((hasFDerivAt_const (2 * (Real.pi : ℂ)) z).sub (hasFDerivAt_fst (𝕜 := ℂ) (p := z))).prodMk
      (hasFDerivAt_snd (𝕜 := ℂ) (p := z))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have heq : (0 - ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ) =
        (-ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ) := by
      ext <;> simp
    exact heq ▸ h0
  refine ⟨hfd.differentiableAt, ?_⟩
  have hJ : jacMat slowRevPi z = !![(-1 : ℂ), 0; 0, 1] :=
    jacMat_eq_of_hasFDerivAt hfd (by ext <;> simp) (by ext <;> simp)
  rw [hJ, Matrix.det_fin_two]; simp

/-- Jacobian and determinant of `Prod.swap` on `ℂ × ℂ`. -/
lemma det_jacMat_swap' (z : ℂ × ℂ) :
    DifferentiableAt ℂ (Prod.swap : ℂ × ℂ → ℂ × ℂ) z ∧ (jacMat (Prod.swap : ℂ × ℂ → ℂ × ℂ) z).det = -1 := by
  have hfd : HasFDerivAt (Prod.swap : ℂ × ℂ → ℂ × ℂ)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) z :=
    (hasFDerivAt_snd (𝕜 := ℂ) (p := z)).prodMk (hasFDerivAt_fst (𝕜 := ℂ) (p := z))
  refine ⟨hfd.differentiableAt, ?_⟩
  have hJ : jacMat (Prod.swap : ℂ × ℂ → ℂ × ℂ) z = !![0, 1; 1, 0] :=
    jacMat_eq_of_hasFDerivAt hfd (by ext <;> simp) (by ext <;> simp)
  rw [hJ, Matrix.det_fin_two]; simp

private lemma eigLinInv_hasFDerivAt_det {K : ℝ} (hs_pos : 0 < saddleScale K) (z : ℂ × ℂ) :
    DifferentiableAt ℂ (eigLinInv K) z ∧ (jacMat (eigLinInv K) z).det = 1 := by
  obtain ⟨heig_det, _, _, _, heig_inv, _⟩ := eigMat_props_of_pos hs_pos
  have hfd : HasFDerivAt (eigLinInv K)
      (((eigMatInv K 0 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (eigMatInv K 0 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
       ((eigMatInv K 1 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (eigMatInv K 1 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)) z := by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := z)).const_mul (eigMatInv K 0 0 : ℂ)).add
      ((hasFDerivAt_snd (𝕜 := ℂ) (p := z)).const_mul (eigMatInv K 0 1 : ℂ))
    have h2 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := z)).const_mul (eigMatInv K 1 0 : ℂ)).add
      ((hasFDerivAt_snd (𝕜 := ℂ) (p := z)).const_mul (eigMatInv K 1 1 : ℂ))
    exact (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  refine ⟨hfd.differentiableAt, ?_⟩
  have hcomp : eigLin K ∘ eigLinInv K = id := funext heig_inv
  have he := eigLin_hasFDerivAt K (eigLinInv K z)
  have hmul : jacMat (eigLin K) (eigLinInv K z) * jacMat (eigLinInv K) z = 1 := by
    rw [← jacMat_comp he.1 hfd.differentiableAt, hcomp, jacMat_id]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, he.2, Matrix.det_one,
    show ((eigMat K).map Complex.ofReal).det = ((eigMat K).det : ℂ) by simp [Matrix.det_fin_two],
    heig_det, Complex.ofReal_one, one_mul] at hdet
  exact hdet

private lemma im_add_step_le {q q' : ℂ} {c : ℝ} (hstep : ‖q' - (q + (ω : ℂ))‖ ≤ 1 / 4)
    (hq : |q.im| < c) : |q'.im| < c + 1 / 4 := by
  have hi : |(q' - (q + (ω : ℂ))).im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans hstep
  calc |q'.im| = |(q' - (q + (ω : ℂ))).im + q.im| := by simp
    _ ≤ |(q' - (q + (ω : ℂ))).im| + |q.im| := abs_add_le _ _
    _ < c + 1 / 4 := by linarith

/-! ## 2. Per-`K` core properties of `Ψ_j` and `Ψinv_1` -/

/-- Core holomorphy, `det = 1`, uniform bounds, 1-step conjugacy, reversibility, and realness
for `psiChart K Φ_sym A_can`. -/
lemma psiChart_core_props {K ρ₂ RA : ℝ} (hK0 : 0 < K) (hρ₂ : 0 < ρ₂) (hρ₂_sq : ρ₂ ^ 2 ≤ RA)
    (hKinv5 : |K| ≤ kMaxInv 5) (hs1 : 4 / 5 ≤ saddleScale K) (hs2 : saddleScale K ≤ 5 / 4)
    (hs_pos : 0 < saddleScale K)
    (hh0 : 0 < Splitting.R01.hSaddle K) (hh1 : Splitting.R01.hSaddle K ≤ 1 / 2)
    (hstep : ∀ z : ℂ × ℂ, |z.1.im| < 2 → ‖z.2‖ ≤ 3 →
      ‖(slowStep K z).1 - (z.1 + (ω : ℂ))‖ ≤ 1 / 4 ∧ ‖(slowStep K z).2 - z.2‖ ≤ 1 / 4 ∧
      |(radianStepC K (slowToRad K z)).1.im| < 4 ∧
      DifferentiableAt ℂ (slowStep K) z ∧ (jacMat (slowStep K) z).det = 1)
    {A_can : ℂ → ℂ} {Φ_sym : ℂ × ℂ → ℂ × ℂ}
    (hA_diff : DifferentiableOn ℂ A_can (ball (0 : ℂ) RA)) (hA0 : A_can 0 = 1)
    (hA_bd : ∀ I ∈ ball (0 : ℂ) RA, ‖A_can I - 1‖ ≤ 1 / 8)
    (hA_real : ∀ x : ℝ, |x| ≤ RA → (A_can (x : ℂ)).im = 0)
    (hΦ_diff : DifferentiableOn ℂ Φ_sym (ball (0 : ℂ × ℂ) (12 * ρ₂)))
    (hΦ_props : ∀ z ∈ ball (0 : ℂ × ℂ) (12 * ρ₂),
      ‖(Φ_sym z).1‖ ≤ 1 / 12 ∧ ‖(Φ_sym z).2‖ ≤ 1 / 12 ∧ (jacMat Φ_sym z).det = 1 ∧
      Φ_sym (Prod.swap z) = Prod.swap (Φ_sym z) ∧
      saddleConjugated K (Φ_sym z) = Φ_sym (sigmaCan (Splitting.R01.hSaddle K) A_can z))
    (hΦ_real : ∀ x y : ℝ, |x| < 12 * ρ₂ → |y| < 12 * ρ₂ →
      (Φ_sym (x, y)).1.im = 0 ∧ (Φ_sym (x, y)).2.im = 0) :
    let Ψ := psiChart K Φ_sym A_can
    let h := Splitting.R01.hSaddle K
    (∀ j : Fin 3, ∀ z ∈ ball (0 : ℂ × ℂ) ρ₂,
      DifferentiableAt ℂ (Ψ j) z ∧ (jacMat (Ψ j) z).det = 1 ∧ ‖Ψ j z‖ ≤ 8 ∧
      |(Ψ j z).1.im| < 2 ∧ ‖(Ψ j z).2‖ ≤ 3) ∧
    (∀ z ∈ ball (0 : ℂ × ℂ) ρ₂,
      slowStep K (Ψ 0 z) = Ψ 1 (sigmaCan (h / 3) A_can z) ∧
      slowStep K (Ψ 1 z) = Ψ 2 (sigmaCan (h / 3) A_can z) ∧
      slowStep K (Ψ 2 z) =
        ((Ψ 0 (sigmaCan (h / 3) A_can z)).1 + 2 * (Real.pi : ℂ),
         (Ψ 0 (sigmaCan (h / 3) A_can z)).2) ∧
      slowRev (Ψ 0 z) = Ψ 0 (Prod.swap z) ∧
      slowRevPi (Ψ 1 z) = Ψ 2 (Prod.swap z) ∧
      slowRevPi (Ψ 2 z) = Ψ 1 (Prod.swap z)) ∧
    (∀ j : Fin 3, ∀ x y : ℝ, |x| < ρ₂ → |y| < ρ₂ →
      (Ψ j (x, y)).1.im = 0 ∧ (Ψ j (x, y)).2.im = 0) := by
  obtain ⟨heig_det, _, _, _, heig_inv, heig_rev⟩ := eigMat_props_of_pos hs_pos
  set h := Splitting.R01.hSaddle K
  set Ψ := psiChart K Φ_sym A_can
  have hsig_in : ∀ (τ : ℝ), |τ| ≤ 1 / 2 → ∀ z ∈ ball (0 : ℂ × ℂ) ρ₂,
      sigmaCan τ A_can z ∈ ball (0 : ℂ × ℂ) (12 * ρ₂) := fun τ hτ z hz =>
    sigmaCan_maps_ball hρ₂_sq (by linarith) hτ hA_bd hz
  have hΨ0_bd : ∀ w ∈ ball (0 : ℂ × ℂ) (12 * ρ₂), ‖Ψ 0 w‖ ≤ 1 / 6 := fun w hw => by
    have hΦn : ‖Φ_sym w‖ ≤ 1 / 12 := max_le (hΦ_props w hw).1 (hΦ_props w hw).2.1
    exact (eigLin_norm_le hs1 hs2 _).1.trans (by linarith)
  have hΨ0_diff_det : ∀ w ∈ ball (0 : ℂ × ℂ) (12 * ρ₂),
      DifferentiableAt ℂ (Ψ 0) w ∧ (jacMat (Ψ 0) w).det = 1 := fun w hw => by
    have h1 := hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hw)
    have h2 := eigLin_hasFDerivAt K (Φ_sym w)
    refine ⟨h2.1.comp w h1, ?_⟩
    change (jacMat (eigLin K ∘ Φ_sym) w).det = 1
    rw [jacMat_comp h2.1 h1, Matrix.det_mul, h2.2, (hΦ_props w hw).2.2.1, mul_one,
      show ((eigMat K).map Complex.ofReal).det = ((eigMat K).det : ℂ) by simp [Matrix.det_fin_two], heig_det]; simp
  have hstep_from_0 : ∀ w ∈ ball (0 : ℂ × ℂ) (12 * ρ₂),
      let z0 := Ψ 0 w; let z1 := slowStep K z0; let z2 := slowStep K z1
      |z0.1.im| < 1 / 2 ∧ ‖z0.2‖ ≤ 1 / 2 ∧ |z1.1.im| < 1 ∧ ‖z1.2‖ ≤ 1 ∧ |z2.1.im| < 3 / 2 ∧ ‖z2.2‖ ≤ 3 / 2 ∧
      |(radianStepC K (slowToRad K z0)).1.im| < 4 ∧ |(radianStepC K (slowToRad K z1)).1.im| < 4 ∧
      DifferentiableAt ℂ (slowStep K) z0 ∧ (jacMat (slowStep K) z0).det = 1 ∧
      DifferentiableAt ℂ (slowStep K) z1 ∧ (jacMat (slowStep K) z1).det = 1 ∧
      ‖z1‖ ≤ 4 ∧ ‖z2‖ ≤ 8 := by
    intro w hw
    have hn0 := hΨ0_bd w hw; rw [Prod.norm_def] at hn0
    have hq0 : |(Ψ 0 w).1.im| < 1 / 2 :=
      (Complex.abs_im_le_norm _).trans_lt ((le_max_left ‖(Ψ 0 w).1‖ ‖(Ψ 0 w).2‖).trans_lt (by linarith))
    have hY0 : ‖(Ψ 0 w).2‖ ≤ 1 / 2 := (le_max_right ‖(Ψ 0 w).1‖ ‖(Ψ 0 w).2‖).trans (by linarith)
    obtain ⟨dq1, dY1, hr0, hd0, hdet0⟩ := hstep (Ψ 0 w) (by linarith) (by linarith)
    set z1 := slowStep K (Ψ 0 w)
    have hq1 : |z1.1.im| < 1 := (im_add_step_le dq1 hq0).trans_le (by norm_num)
    have hY1 : ‖z1.2‖ ≤ 1 := by have h' := norm_add_le (z1.2 - (Ψ 0 w).2) (Ψ 0 w).2; rw [sub_add_cancel] at h'; linarith
    have hω_le : ‖(ω : ℂ)‖ ≤ 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold SmallParameterStandardMap.ω; positivity)]
      unfold SmallParameterStandardMap.ω; linarith [Real.pi_lt_four]
    have hz1_n : ‖z1‖ ≤ 4 := by
      rw [Prod.norm_def]; refine max_le ?_ (by linarith)
      have t1 := norm_add_le (z1.1 - ((Ψ 0 w).1 + (ω : ℂ))) ((Ψ 0 w).1 + (ω : ℂ))
      rw [sub_add_cancel] at t1
      have t2 := norm_add_le (Ψ 0 w).1 (ω : ℂ)
      have h1' : ‖(Ψ 0 w).1‖ ≤ 1 / 6 := (le_max_left _ _).trans hn0
      linarith
    obtain ⟨dq2, dY2, hr1, hd1, hdet1⟩ := hstep z1 (by linarith) (by linarith)
    set z2 := slowStep K z1
    have hq2 : |z2.1.im| < 3 / 2 := (im_add_step_le dq2 hq1).trans_le (by norm_num)
    have hY2 : ‖z2.2‖ ≤ 3 / 2 := by have h' := norm_add_le (z2.2 - z1.2) z1.2; rw [sub_add_cancel] at h'; linarith
    have hz2_n : ‖z2‖ ≤ 8 := by
      rw [Prod.norm_def]; refine max_le ?_ (by linarith)
      have t1 := norm_add_le (z2.1 - (z1.1 + (ω : ℂ))) (z1.1 + (ω : ℂ))
      rw [sub_add_cancel] at t1
      have t2 := norm_add_le z1.1 (ω : ℂ)
      have h1' : ‖z1.1‖ ≤ 4 := (le_max_left _ _).trans hz1_n
      linarith
    exact ⟨hq0, hY0, hq1, hY1, hq2, hY2, hr0, hr1, hd0, hdet0, hd1, hdet1, hz1_n, hz2_n⟩
  have hdiff_det : ∀ j : Fin 3, ∀ z ∈ ball (0 : ℂ × ℂ) ρ₂,
      DifferentiableAt ℂ (Ψ j) z ∧ (jacMat (Ψ j) z).det = 1 ∧ ‖Ψ j z‖ ≤ 8 ∧
      |(Ψ j z).1.im| < 2 ∧ ‖(Ψ j z).2‖ ≤ 3 := by
    intro j z hz; fin_cases j
    · have hw := ball_subset_ball (by linarith : ρ₂ ≤ 12 * ρ₂) hz
      obtain ⟨hq0, hY0, _⟩ := hstep_from_0 z hw
      exact ⟨(hΨ0_diff_det z hw).1, (hΨ0_diff_det z hw).2, (hΨ0_bd z hw).trans (by norm_num),
        hq0.trans (by norm_num), hY0.trans (by norm_num)⟩
    · obtain ⟨hsd, hsdet⟩ := sigmaCan_diff_and_det hρ₂ hρ₂_sq (-(h / 3)) hA_diff hA0
      have hw := hsig_in (-(h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) z hz
      have hds := hsd.differentiableAt (isOpen_ball.mem_nhds hz)
      obtain ⟨hd0, hdet0⟩ := hΨ0_diff_det _ hw
      obtain ⟨_, _, hq1, hY1, _, _, _, _, hds1, hdet1, _, _, hz1_n, _⟩ := hstep_from_0 _ hw
      have hc0 := hd0.comp z hds
      refine ⟨?_, ?_, hz1_n.trans (by norm_num), hq1.trans (by norm_num), hY1.trans (by norm_num)⟩
      · change DifferentiableAt ℂ (slowStep K ∘ (Ψ 0 ∘ sigmaCan (-(h / 3)) A_can)) z
        exact hds1.comp z hc0
      change (jacMat (slowStep K ∘ (Ψ 0 ∘ sigmaCan (-(h / 3)) A_can)) z).det = 1
      rw [jacMat_comp (g := slowStep K) (f := Ψ 0 ∘ sigmaCan (-(h / 3)) A_can) hds1 hc0,
        jacMat_comp (g := Ψ 0) (f := sigmaCan (-(h / 3)) A_can) hd0 hds, Matrix.det_mul, Matrix.det_mul]
      dsimp only [Function.comp_apply]; rw [hdet1, hdet0, hsdet z hz]; ring
    · obtain ⟨hsd, hsdet⟩ := sigmaCan_diff_and_det hρ₂ hρ₂_sq (-(2 * h / 3)) hA_diff hA0
      have hw := hsig_in (-(2 * h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) z hz
      have hds := hsd.differentiableAt (isOpen_ball.mem_nhds hz)
      obtain ⟨hd0, hdet0⟩ := hΨ0_diff_det _ hw
      obtain ⟨_, _, _, _, hq2, hY2, _, _, hds1, hdet1, hds2, hdet2, _, hz2_n⟩ := hstep_from_0 _ hw
      have hc0 := hd0.comp z hds; have hc1 := hds1.comp z hc0
      refine ⟨?_, ?_, hz2_n, hq2.trans (by norm_num), hY2.trans (by norm_num)⟩
      · change DifferentiableAt ℂ (slowStep K ∘ (slowStep K ∘ (Ψ 0 ∘ sigmaCan (-(2 * h / 3)) A_can))) z
        exact hds2.comp z hc1
      change (jacMat (slowStep K ∘ (slowStep K ∘ (Ψ 0 ∘ sigmaCan (-(2 * h / 3)) A_can))) z).det = 1
      rw [jacMat_comp (g := slowStep K) (f := slowStep K ∘ (Ψ 0 ∘ sigmaCan (-(2 * h / 3)) A_can)) hds2 hc1,
        jacMat_comp (g := slowStep K) (f := Ψ 0 ∘ sigmaCan (-(2 * h / 3)) A_can) hds1 hc0,
        jacMat_comp (g := Ψ 0) (f := sigmaCan (-(2 * h / 3)) A_can) hd0 hds,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      dsimp only [Function.comp_apply]; rw [hdet2, hdet1, hdet0, hsdet z hz]; ring
  have h1step : ∀ z ∈ ball (0 : ℂ × ℂ) ρ₂,
      slowStep K (Ψ 0 z) = Ψ 1 (sigmaCan (h / 3) A_can z) ∧
      slowStep K (Ψ 1 z) = Ψ 2 (sigmaCan (h / 3) A_can z) ∧
      slowStep K (Ψ 2 z) =
        ((Ψ 0 (sigmaCan (h / 3) A_can z)).1 + 2 * (Real.pi : ℂ),
         (Ψ 0 (sigmaCan (h / 3) A_can z)).2) := fun z hz => by
    refine ⟨?_, ?_, ?_⟩
    · change slowStep K (Ψ 0 z) = slowStep K (Ψ 0 (sigmaCan (-(h / 3)) A_can (sigmaCan (h / 3) A_can z)))
      rw [sigmaCan_add, neg_add_cancel, sigmaCan_zero_time]
    · change slowStep K (slowStep K (Ψ 0 (sigmaCan (-(h / 3)) A_can z))) =
        slowStep K (slowStep K (Ψ 0 (sigmaCan (-(2 * h / 3)) A_can (sigmaCan (h / 3) A_can z))))
      rw [sigmaCan_add, show -(2 * h / 3) + h / 3 = -(h / 3) by ring]
    · set w := sigmaCan (-(2 * h / 3)) A_can z
      have hw := hsig_in (-(2 * h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) z hz
      have hconj_w : slowStep3 K (Ψ 0 w) = Ψ 0 (sigmaCan (h / 3) A_can z) := by
        have h3 := congrArg (eigLin K) (hΦ_props w hw).2.2.2.2
        change eigLin K (eigLinInv K (slowStep3 K (Ψ 0 w))) = Ψ 0 (sigmaCan h A_can w) at h3
        rw [heig_inv] at h3; rw [h3]; dsimp only [w]; rw [sigmaCan_add, show h + -(2 * h / 3) = h / 3 by ring]
      have h3_eq : slowStep K (Ψ 2 z) = ((slowStep3 K (Ψ 0 w)).1 + 2 * (Real.pi : ℂ), (slowStep3 K (Ψ 0 w)).2) := by
        change slowStep K (slowStep K (slowStep K (Ψ 0 w))) = _; unfold slowStep3; dsimp only; exact Prod.ext (by simp) rfl
      rw [h3_eq, hconj_w]
  have hrev_all : ∀ z ∈ ball (0 : ℂ × ℂ) ρ₂,
      slowRev (Ψ 0 z) = Ψ 0 (Prod.swap z) ∧
      slowRevPi (Ψ 1 z) = Ψ 2 (Prod.swap z) ∧ slowRevPi (Ψ 2 z) = Ψ 1 (Prod.swap z) := by
    have hrev0 : ∀ w ∈ ball (0 : ℂ × ℂ) (12 * ρ₂), slowRev (Ψ 0 w) = Ψ 0 (Prod.swap w) := fun w hw => by
      change slowRev (eigLin K (Φ_sym w)) = eigLin K (Φ_sym (Prod.swap w))
      rw [(hΦ_props w hw).2.2.2.1]; exact (heig_rev (Φ_sym w)).symm
    have h12_all : ∀ z ∈ ball (0 : ℂ × ℂ) ρ₂, slowRevPi (Ψ 1 z) = Ψ 2 (Prod.swap z) := by
      intro z hz
      have hswap_z : Prod.swap z ∈ ball (0 : ℂ × ℂ) ρ₂ := by
        rw [mem_ball_zero_iff, Prod.norm_def] at hz ⊢; simpa [Prod.swap, max_comm] using hz
      set w := sigmaCan (-(h / 3)) A_can z
      have hw := hsig_in (-(h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) z hz
      obtain ⟨hq0, _, hq1, hY1, _, _, hr0, _, _, _, _, _, _, _⟩ := hstep_from_0 w hw
      have hsz1_im : |(slowRev (Ψ 1 z)).1.im| < 1 := by
        change |-(slowStep K (Ψ 0 w)).1.im| < 1; rw [abs_neg]; exact hq1
      obtain ⟨dq', _, hr', _, _⟩ := hstep (slowRev (Ψ 1 z)) (by linarith) (hY1.trans (by norm_num))
      have hq2' : |(slowStep K (slowRev (Ψ 1 z))).1.im| < 2 := (im_add_step_le dq' hsz1_im).trans_le (by norm_num)
      have hinvol := slowStep_rev_invol hK0 hKinv5 (z := Ψ 0 w) (by linarith) (by linarith) hr0.le hr'.le hq2'
      have hstep_rev1 : slowStep K (slowRev (Ψ 1 z)) = Ψ 0 (sigmaCan (h / 3) A_can (Prod.swap z)) := by
        have h1 := congrArg slowRev hinvol; rw [slowRev_invol, hrev0 w hw] at h1
        change slowStep K (slowRev (Ψ 1 z)) = Ψ 0 (Prod.swap w) at h1
        rw [h1]; dsimp only [w]; rw [sigmaCan_swap, neg_neg]
      set w2 := sigmaCan (-(2 * h / 3)) A_can (Prod.swap z)
      have hw2 := hsig_in (-(2 * h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
        (Prod.swap z) hswap_z
      obtain ⟨_, _, _, _, hq2s, hY2s, _, _, _, _, _, _, _, _⟩ := hstep_from_0 w2 hw2
      change |(Ψ 2 (Prod.swap z)).1.im| < 3 / 2 at hq2s
      change ‖(Ψ 2 (Prod.swap z)).2‖ ≤ 3 / 2 at hY2s
      have hsh_im : |((Ψ 2 (Prod.swap z)).1 - 2 * (Real.pi : ℂ), (Ψ 2 (Prod.swap z)).2).1.im| < 2 := by
        dsimp only; simpa using hq2s.trans (by norm_num : (3 / 2 : ℝ) < 2)
      obtain ⟨_, _, hr2_sh, _, _⟩ := hstep ((Ψ 2 (Prod.swap z)).1 - 2 * (Real.pi : ℂ), (Ψ 2 (Prod.swap z)).2)
        hsh_im (by dsimp only; linarith)
      have hstep_sub : slowStep K ((Ψ 2 (Prod.swap z)).1 - 2 * (Real.pi : ℂ), (Ψ 2 (Prod.swap z)).2) =
          Ψ 0 (sigmaCan (h / 3) A_can (Prod.swap z)) := by
        rw [slowStep_sub_two_pi hKinv5 (by linarith) hr2_sh.le, (h1step (Prod.swap z) hswap_z).2.2]
        exact Prod.ext (by simp) rfl
      have hrad_eq : slowToRad K (slowRev (Ψ 1 z)) =
          slowToRad K ((Ψ 2 (Prod.swap z)).1 - 2 * (Real.pi : ℂ), (Ψ 2 (Prod.swap z)).2) := by
        have hKinv4 : |K| ≤ kMaxInv 4 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
        have h1 : radianStepC K (slowToRad K (slowRev (Ψ 1 z))) =
            radianStepC K (slowToRad K ((Ψ 2 (Prod.swap z)).1 - 2 * (Real.pi : ℂ), (Ψ 2 (Prod.swap z)).2)) := by
          rw [← slowToRad_radToSlow (ρ := 4) (by norm_num) hK0 hr'.le hKinv4,
            ← slowToRad_radToSlow (ρ := 4) (by norm_num) hK0 hr2_sh.le hKinv4]
          exact congrArg (slowToRad K) (hstep_rev1.trans hstep_sub.symm)
        have hinv_rad : ∀ u v : ℂ × ℂ, radianStepC K u = radianStepC K v → u = v := fun ⟨x1, y1⟩ ⟨x2, y2⟩ huv => by
          unfold radianStepC at huv; dsimp only at huv
          have hx : x1 = x2 := by linear_combination congrArg Prod.fst huv - congrArg Prod.snd huv
          subst hx; exact Prod.ext rfl (by linear_combination congrArg Prod.snd huv)
        exact hinv_rad _ _ h1
      have hKinv3 : |K| ≤ kMaxInv (2 + 1) := by
        have h' : |K| ≤ kMaxInv 3 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
        norm_num; exact h'
      have hrev1_eq : slowRev (Ψ 1 z) = ((Ψ 2 (Prod.swap z)).1 - 2 * (Real.pi : ℂ), (Ψ 2 (Prod.swap z)).2) := by
        have := congrArg (radToSlow K) hrad_eq
        rwa [radToSlow_slowToRad (ρ := 2) (by norm_num) hK0 (by linarith) hKinv3,
          radToSlow_slowToRad (ρ := 2) (by norm_num) hK0 hsh_im.le hKinv3] at this
      rw [slowRevPi_eq_add_two_pi, hrev1_eq]; exact Prod.ext (by simp) rfl
    intro z hz
    have hswap_z : Prod.swap z ∈ ball (0 : ℂ × ℂ) ρ₂ := by
      rw [mem_ball_zero_iff, Prod.norm_def] at hz ⊢; simpa [Prod.swap, max_comm] using hz
    refine ⟨hrev0 z (ball_subset_ball (by linarith) hz), h12_all z hz, ?_⟩
    have hsw := h12_all (Prod.swap z) hswap_z; rw [Prod.swap_swap] at hsw; rw [← hsw, slowRevPi_invol]
  have hreal_all : ∀ j : Fin 3, ∀ x y : ℝ, |x| < ρ₂ → |y| < ρ₂ →
      (Ψ j (x, y)).1.im = 0 ∧ (Ψ j (x, y)).2.im = 0 := by
    intro j x y hx hy
    have hz_in : ((x : ℂ), (y : ℂ)) ∈ ball (0 : ℂ × ℂ) ρ₂ := by
      rw [mem_ball_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]; exact max_lt hx hy
    have hxy_RA : |x * y| ≤ RA := by
      rw [abs_mul]; calc |x| * |y| ≤ ρ₂ * ρ₂ := mul_le_mul hx.le hy.le (abs_nonneg _) hρ₂.le
        _ = ρ₂ ^ 2 := (sq ρ₂).symm
        _ ≤ RA := hρ₂_sq
    have hΨ0_real : ∀ a b : ℝ, |a| < 12 * ρ₂ → |b| < 12 * ρ₂ → (Ψ 0 (a, b)).1.im = 0 ∧ (Ψ 0 (a, b)).2.im = 0 := by
      intro a b ha hb; obtain ⟨h1, h2⟩ := hΦ_real a b ha hb
      unfold Ψ psiChart eigLin; dsimp only; simp [Complex.add_im, Complex.mul_im, h1, h2]
    have hstep_real : ∀ w : ℂ × ℂ, w.1.im = 0 → w.2.im = 0 →
        (slowStep K w).1.im = 0 ∧ (slowStep K w).2.im = 0 := fun w hw1 hw2 => by
      have hw_eq : w = ((w.1.re : ℂ), (w.2.re : ℂ)) := Prod.ext (Complex.ext rfl hw1) (Complex.ext rfl hw2)
      rw [hw_eq]; exact slowStep_real_im hKinv5 w.1.re w.2.re
    fin_cases j <;> dsimp only
    · exact hΨ0_real x y (by linarith) (by linarith)
    · have hw := hsig_in (-(h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) _ hz_in
      obtain ⟨hs1, hs2⟩ := sigmaCan_real (-(h / 3)) hA_real hxy_RA
      set s := sigmaCan (-(h / 3)) A_can ((x : ℂ), (y : ℂ))
      have hs_eq : s = ((s.1.re : ℂ), (s.2.re : ℂ)) := Prod.ext (Complex.ext rfl hs1) (Complex.ext rfl hs2)
      have hs_bd := mem_ball_zero_iff.mp hw
      rw [hs_eq, Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hs_bd
      have h0r := hΨ0_real s.1.re s.2.re ((le_max_left _ _).trans_lt hs_bd) ((le_max_right _ _).trans_lt hs_bd)
      change (slowStep K (Ψ 0 s)).1.im = 0 ∧ (slowStep K (Ψ 0 s)).2.im = 0
      rw [hs_eq]; exact hstep_real _ h0r.1 h0r.2
    · have hw := hsig_in (-(2 * h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) _ hz_in
      obtain ⟨hs1, hs2⟩ := sigmaCan_real (-(2 * h / 3)) hA_real hxy_RA
      set s := sigmaCan (-(2 * h / 3)) A_can ((x : ℂ), (y : ℂ))
      have hs_eq : s = ((s.1.re : ℂ), (s.2.re : ℂ)) := Prod.ext (Complex.ext rfl hs1) (Complex.ext rfl hs2)
      have hs_bd := mem_ball_zero_iff.mp hw
      rw [hs_eq, Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hs_bd
      have h0r := hΨ0_real s.1.re s.2.re ((le_max_left _ _).trans_lt hs_bd) ((le_max_right _ _).trans_lt hs_bd)
      have h1r := hstep_real _ h0r.1 h0r.2
      change (slowStep K (slowStep K (Ψ 0 s))).1.im = 0 ∧ (slowStep K (slowStep K (Ψ 0 s))).2.im = 0
      rw [hs_eq]; exact hstep_real _ h1r.1 h1r.2
  exact ⟨hdiff_det, fun z hz => ⟨(h1step z hz).1, (h1step z hz).2.1, (h1step z hz).2.2,
    (hrev_all z hz).1, (hrev_all z hz).2.1, (hrev_all z hz).2.2⟩, hreal_all⟩

/-- Holomorphy, `det = 1`, range inclusion, and two-sided inverse properties for `psiChartInv ... 1`. -/
lemma psiChartInv1_props_of_sym {K ρ₂ ρ_inv RA r_inv : ℝ}
    (hK0 : 0 < K) (hρ₂ : 0 < ρ₂) (hρinv : 0 < ρ_inv) (hρ₂_sq : ρ₂ ^ 2 ≤ RA)
    (hr_inv1 : r_inv ≤ ρ_inv / 64) (hr_inv2 : r_inv ≤ ρ₂ / 512) (hr_inv3 : r_inv ≤ 1 / 64)
    (hKinv1 : K ≤ kMaxInv 1) (hKinv5 : |K| ≤ kMaxInv 5)
    (hs1 : 4 / 5 ≤ saddleScale K) (hs2 : saddleScale K ≤ 5 / 4) (hs_pos : 0 < saddleScale K)
    (hh0 : 0 < Splitting.R01.hSaddle K) (hh1 : Splitting.R01.hSaddle K ≤ 1 / 2)
    (hstep : ∀ z : ℂ × ℂ, |z.1.im| < 2 → ‖z.2‖ ≤ 3 →
      ‖(slowStep K z).1 - (z.1 + (ω : ℂ))‖ ≤ 1 / 4 ∧ ‖(slowStep K z).2 - z.2‖ ≤ 1 / 4 ∧
      |(radianStepC K (slowToRad K z)).1.im| < 4 ∧
      DifferentiableAt ℂ (slowStep K) z ∧ (jacMat (slowStep K) z).det = 1)
    {A_can : ℂ → ℂ} {Φ_sym Φ_sym_inv : ℂ × ℂ → ℂ × ℂ}
    (hA_diff : DifferentiableOn ℂ A_can (ball (0 : ℂ) RA)) (hA0 : A_can 0 = 1)
    (hA_bd : ∀ I ∈ ball (0 : ℂ) RA, ‖A_can I - 1‖ ≤ 1 / 8)
    (hΦ_diff : DifferentiableOn ℂ Φ_sym (ball (0 : ℂ × ℂ) (12 * ρ₂)))
    (hΦ_props : ∀ z ∈ ball (0 : ℂ × ℂ) (12 * ρ₂),
      ‖(Φ_sym z).1‖ ≤ 1 / 12 ∧ ‖(Φ_sym z).2‖ ≤ 1 / 12 ∧ (jacMat Φ_sym z).det = 1 ∧
      Φ_sym (Prod.swap z) = Prod.swap (Φ_sym z) ∧
      saddleConjugated K (Φ_sym z) = Φ_sym (sigmaCan (Splitting.R01.hSaddle K) A_can z))
    (hinv_diff : DifferentiableOn ℂ Φ_sym_inv (ball (0 : ℂ × ℂ) ρ_inv))
    (hinv0 : Φ_sym_inv 0 = 0)
    (hinv_maps : ∀ w ∈ ball (0 : ℂ × ℂ) ρ_inv,
      Φ_sym_inv w ∈ ball (0 : ℂ × ℂ) (2 * ρ_inv) ∧ Φ_sym (Φ_sym_inv w) = w)
    (hinv_lip : ∀ w₁ ∈ ball (0 : ℂ × ℂ) ρ_inv, ∀ w₂ ∈ ball (0 : ℂ × ℂ) ρ_inv,
      ‖Φ_sym_inv w₁ - Φ_sym_inv w₂‖ ≤ 2 * ‖w₁ - w₂‖)
    (hinv_left : ∀ z ∈ ball (0 : ℂ × ℂ) (ρ_inv / 2), Φ_sym_inv (Φ_sym z) = z) :
    let Ψ := psiChart K Φ_sym A_can
    let Ψinv := psiChartInv K Φ_sym_inv A_can
    (∀ w ∈ ball (((ω : ℂ), (0 : ℂ))) r_inv,
      DifferentiableAt ℂ (Ψinv 1) w ∧ (jacMat (Ψinv 1) w).det = 1 ∧
      Ψinv 1 w ∈ ball (0 : ℂ × ℂ) (ρ₂ / 2) ∧ Ψ 1 (Ψinv 1 w) = w) ∧
    (∀ z ∈ ball (0 : ℂ × ℂ) (r_inv / 32), Ψinv 1 (Ψ 1 z) = z) := by
  obtain ⟨_, _, _, heig_left, heig_inv, _⟩ := eigMat_props_of_pos hs_pos
  set h := Splitting.R01.hSaddle K
  let g : ℂ × ℂ → ℂ × ℂ := fun u => slowRev (slowStep K (slowRev u))
  have hsub_g : ∀ u ∈ ball (((ω : ℂ), (0 : ℂ))) (1 / 2),
      |(slowRev u).1.im| < 2 ∧ ‖(slowRev u).2‖ ≤ 3 := fun u hu => by
    rw [mem_ball, dist_eq_norm, Prod.norm_def] at hu
    have h1 : ‖u.1 - (ω : ℂ)‖ < 1 / 2 := (le_max_left _ _).trans_lt hu
    have h2 : ‖u.2‖ < 1 / 2 := by simpa using (le_max_right _ _).trans_lt hu
    have him : |u.1.im| < 1 / 2 := by have := (Complex.abs_im_le_norm _).trans_lt h1; simpa using this
    exact ⟨by change |-u.1.im| < 2; rw [abs_neg]; linarith, by change ‖u.2‖ ≤ 3; linarith⟩
  have hg_at_ω : g ((ω : ℂ), (0 : ℂ)) = (0, 0) := by
    have hcyc := (slowStep_zero_cycle hK0 hKinv1).1
    obtain ⟨_, _, hr0, _, _⟩ := hstep (0, 0) (by norm_num) (by norm_num)
    obtain ⟨dq', _, hr', _, _⟩ := hstep (slowRev ((ω : ℂ), (0 : ℂ))) (by simp [slowRev]) (by simp [slowRev])
    have hq2' : |(slowStep K (slowRev ((ω : ℂ), (0 : ℂ)))).1.im| < 2 :=
      (im_add_step_le dq' (by simp [slowRev] : |(slowRev ((ω : ℂ), (0 : ℂ))).1.im| < 1)).trans_le (by norm_num)
    have hinvol := slowStep_rev_invol hK0 hKinv5 (z := (0, 0)) (by norm_num)
      (by rw [hcyc]; simp) hr0.le (by rw [hcyc]; exact hr'.le) (by rw [hcyc]; exact hq2')
    rwa [hcyc] at hinvol
  have hg_diff_bd : DifferentiableOn ℂ g (ball (((ω : ℂ), (0 : ℂ))) (1 / 2)) ∧
      ∀ u ∈ ball (((ω : ℂ), (0 : ℂ))) (1 / 2), ‖g u‖ ≤ 1 := by
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨_, _, _, hd, _⟩ := hstep (slowRev u) (hsub_g u hu).1 (hsub_g u hu).2
      exact ((det_jacMat_slowRev _).1.comp u (hd.comp u (det_jacMat_slowRev u).1)).differentiableWithinAt
    · obtain ⟨dq, dY, _, _, _⟩ := hstep (slowRev u) (hsub_g u hu).1 (hsub_g u hu).2
      rw [mem_ball, dist_eq_norm, Prod.norm_def] at hu
      have h1 : ‖u.1 - (ω : ℂ)‖ < 1 / 2 := (le_max_left _ _).trans_lt hu
      have h2 : ‖u.2‖ < 1 / 2 := by simpa using (le_max_right _ _).trans_lt hu
      change ‖(-(slowStep K (slowRev u)).1, (slowStep K (slowRev u)).2)‖ ≤ 1
      rw [Prod.norm_def]; refine max_le ?_ ?_
      · dsimp only; rw [norm_neg]
        have t1 := norm_add_le ((slowStep K (slowRev u)).1 - ((slowRev u).1 + (ω : ℂ))) ((slowRev u).1 + (ω : ℂ))
        rw [sub_add_cancel] at t1
        have t2 : ‖(slowRev u).1 + (ω : ℂ)‖ = ‖u.1 - (ω : ℂ)‖ := by
          rw [show (slowRev u).1 + (ω : ℂ) = -(u.1 - (ω : ℂ)) by unfold slowRev; dsimp only; ring, norm_neg]
        linarith
      · dsimp only
        have t1 := norm_add_le ((slowStep K (slowRev u)).2 - (slowRev u).2) (slowRev u).2
        rw [sub_add_cancel] at t1
        have h2' : ‖(slowRev u).2‖ < 1 / 2 := h2
        linarith
  refine ⟨?_, ?_⟩
  · intro w hw
    have hw_quarter : w ∈ ball (((ω : ℂ), (0 : ℂ))) (1 / 4) := ball_subset_ball (by linarith) hw
    have hg_norm : ‖g w‖ ≤ 16 * ‖w - ((ω : ℂ), (0 : ℂ))‖ := by
      have h24 : 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
      have hlip := holo2_lipschitz_half_ball (c := ((ω : ℂ), (0 : ℂ))) (r := 1 / 4) (M := 1)
        (by norm_num) (by norm_num) (h24.symm ▸ hg_diff_bd.1) (h24.symm ▸ hg_diff_bd.2)
        w hw_quarter ((ω : ℂ), (0 : ℂ)) (mem_ball_self (by norm_num))
      rw [hg_at_ω, show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, sub_zero] at hlip
      linarith
    have hw_dist : ‖w - ((ω : ℂ), (0 : ℂ))‖ < r_inv := by simpa [mem_ball, dist_eq_norm] using hw
    have heig_in : eigLinInv K (g w) ∈ ball (0 : ℂ × ℂ) (ρ_inv / 2) := by
      rw [mem_ball_zero_iff]
      have h1 : ‖eigLinInv K (g w)‖ ≤ 2 * ‖g w‖ := (eigLin_norm_le hs1 hs2 _).2
      linarith
    have hΦinv_in : Φ_sym_inv (eigLinInv K (g w)) ∈ ball (0 : ℂ × ℂ) (ρ₂ / 6) := by
      rw [mem_ball_zero_iff]
      have h1 := hinv_lip (eigLinInv K (g w)) (ball_subset_ball (by linarith) heig_in) 0 (mem_ball_self hρinv)
      rw [hinv0, sub_zero, sub_zero] at h1
      have h2 : ‖eigLinInv K (g w)‖ ≤ 2 * ‖g w‖ := (eigLin_norm_le hs1 hs2 _).2
      linarith
    have hsig_in : sigmaCan (h / 3) A_can (Φ_sym_inv (eigLinInv K (g w))) ∈ ball (0 : ℂ × ℂ) (ρ₂ / 2) :=
      sigmaCan_maps_ball (by nlinarith [hρ₂_sq, hρ₂]) (by linarith)
        (by rw [abs_of_pos (by positivity)]; linarith) hA_bd hΦinv_in
    have hw_half : w ∈ ball (((ω : ℂ), (0 : ℂ))) (1 / 2) := ball_subset_ball (by linarith) hw
    obtain ⟨_, _, _, hd_st, hdet_st⟩ := hstep (slowRev w) (hsub_g w hw_half).1 (hsub_g w hw_half).2
    have hg_diff_det : DifferentiableAt ℂ g w ∧ (jacMat g w).det = 1 := by
      have hc1 := hd_st.comp w (det_jacMat_slowRev w).1
      refine ⟨(det_jacMat_slowRev _).1.comp w hc1, ?_⟩
      change (jacMat (slowRev ∘ (slowStep K ∘ slowRev)) w).det = 1
      rw [jacMat_comp (g := slowRev) (f := slowStep K ∘ slowRev) (det_jacMat_slowRev _).1 hc1,
        jacMat_comp (g := slowStep K) (f := slowRev) hd_st (det_jacMat_slowRev w).1,
        Matrix.det_mul, Matrix.det_mul]
      dsimp only [Function.comp_apply]
      rw [(det_jacMat_slowRev _).2, hdet_st, (det_jacMat_slowRev w).2]; ring
    have heig_dd := eigLinInv_hasFDerivAt_det hs_pos (g w)
    have hΦinv_d := hinv_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) heig_in))
    have hΦinv_det : (jacMat Φ_sym_inv (eigLinInv K (g w))).det = 1 := by
      have hev : Φ_sym ∘ Φ_sym_inv =ᶠ[𝓝 (eigLinInv K (g w))] id := by
        filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by linarith : ρ_inv / 2 ≤ ρ_inv) heig_in)] with u hu
        exact (hinv_maps u hu).2
      have hΦ_d := hΦ_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hΦinv_in))
      have hmul : jacMat Φ_sym (Φ_sym_inv (eigLinInv K (g w))) * jacMat Φ_sym_inv (eigLinInv K (g w)) = 1 := by
        rw [← jacMat_comp hΦ_d hΦinv_d, jacMat_congr_nhds hev, jacMat_id]
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, (hΦ_props _ (ball_subset_ball (by linarith) hΦinv_in)).2.2.1, one_mul, Matrix.det_one] at hd
      exact hd
    obtain ⟨hsd, hsdet⟩ := sigmaCan_diff_and_det (by positivity : 0 < ρ₂ / 6) (by nlinarith [hρ₂_sq, hρ₂])
      (h / 3) hA_diff hA0
    have hsig_d := hsd.differentiableAt (isOpen_ball.mem_nhds hΦinv_in)
    have h1 := heig_dd.1.comp w hg_diff_det.1
    have h2 := hΦinv_d.comp w h1
    have hdiff : DifferentiableAt ℂ (psiChartInv K Φ_sym_inv A_can 1) w := hsig_d.comp w h2
    have hdet : (jacMat (psiChartInv K Φ_sym_inv A_can 1) w).det = 1 := by
      change (jacMat (sigmaCan (h / 3) A_can ∘ (Φ_sym_inv ∘ (eigLinInv K ∘ g))) w).det = 1
      rw [jacMat_comp (g := sigmaCan (h / 3) A_can) (f := Φ_sym_inv ∘ (eigLinInv K ∘ g)) hsig_d h2,
        jacMat_comp (g := Φ_sym_inv) (f := eigLinInv K ∘ g) hΦinv_d h1,
        jacMat_comp (g := eigLinInv K) (f := g) heig_dd.1 hg_diff_det.1,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      dsimp only [Function.comp_apply]
      rw [hsdet _ hΦinv_in, hΦinv_det, heig_dd.2, hg_diff_det.2]; ring
    have hright : psiChart K Φ_sym A_can 1 (psiChartInv K Φ_sym_inv A_can 1 w) = w := by
      change slowStep K (eigLin K (Φ_sym (sigmaCan (-(h / 3)) A_can (sigmaCan (h / 3) A_can
        (Φ_sym_inv (eigLinInv K (g w))))))) = w
      rw [sigmaCan_add, neg_add_cancel, sigmaCan_zero_time,
        (hinv_maps _ (ball_subset_ball (by linarith) heig_in)).2, heig_inv]
      change slowStep K (slowRev (slowStep K (slowRev w))) = w
      have hsrw := hsub_g w hw_half
      obtain ⟨_, _, hr1, _, _⟩ := hstep (slowRev w) hsrw.1 hsrw.2
      have hgw_n : ‖g w‖ < 1 / 4 := by linarith
      have hgw_im : |(g w).1.im| < 1 / 4 := (Complex.abs_im_le_norm (g w).1).trans_lt ((le_max_left _ _).trans_lt hgw_n)
      have hq1 : |(slowStep K (slowRev w)).1.im| < 2 := by
        change |-(slowStep K (slowRev w)).1.im| < 1 / 4 at hgw_im; rw [abs_neg] at hgw_im; linarith
      have hY1 : ‖(slowStep K (slowRev w)).2‖ ≤ 3 := by
        have := (le_max_right _ _).trans_lt hgw_n; change ‖(slowStep K (slowRev w)).2‖ < 1 / 4 at this; linarith
      obtain ⟨dq2, _, hr2, _, _⟩ := hstep (g w) (by linarith) hY1
      have hq2 : |(slowStep K (g w)).1.im| < 2 := (im_add_step_le dq2 hgw_im).trans_le (by norm_num)
      have hinvol := slowStep_rev_invol hK0 hKinv5 hsrw.1 hq1 hr1.le hr2.le hq2
      have hrev := congrArg slowRev hinvol; rwa [slowRev_invol, slowRev_invol] at hrev
    exact ⟨hdiff, hdet, hsig_in, hright⟩
  · intro z hz
    set w := sigmaCan (-(h / 3)) A_can z
    have hr32_pos : 0 < r_inv / 32 := by
      have hz0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
      have hzb : ‖z‖ < r_inv / 32 := mem_ball_zero_iff.mp hz
      linarith
    have hw_3 : w ∈ ball (0 : ℂ × ℂ) (3 * (r_inv / 32)) :=
      sigmaCan_maps_ball (by nlinarith [hρ₂_sq, hρ₂, hr_inv2, hr32_pos]) (le_refl _)
        (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) hA_bd hz
    have hw_in : w ∈ ball (0 : ℂ × ℂ) (ρ_inv / 2) := ball_subset_ball (by linarith) hw_3
    have hw_12 : w ∈ ball (0 : ℂ × ℂ) (12 * ρ₂) := ball_subset_ball (by linarith) hw_3
    have hΦn : ‖Φ_sym w‖ ≤ 1 / 12 := max_le (hΦ_props w hw_12).1 (hΦ_props w hw_12).2.1
    have hΨ0n : ‖eigLin K (Φ_sym w)‖ ≤ 1 / 6 := (eigLin_norm_le hs1 hs2 _).1.trans (by linarith)
    rw [Prod.norm_def] at hΨ0n
    have h0im : |(eigLin K (Φ_sym w)).1.im| < 1 / 2 :=
      (Complex.abs_im_le_norm _).trans_lt ((le_max_left ‖(eigLin K (Φ_sym w)).1‖ ‖(eigLin K (Φ_sym w)).2‖).trans_lt (by linarith))
    have h0Y : ‖(eigLin K (Φ_sym w)).2‖ ≤ 1 / 2 := (le_max_right ‖(eigLin K (Φ_sym w)).1‖ ‖(eigLin K (Φ_sym w)).2‖).trans (by linarith)
    obtain ⟨dq1, dY1, hr1, _, _⟩ := hstep (eigLin K (Φ_sym w)) (by linarith) (by linarith)
    have hq1 : |(slowStep K (eigLin K (Φ_sym w))).1.im| < 1 := (im_add_step_le dq1 h0im).trans_le (by norm_num)
    have hY1 : ‖(slowStep K (eigLin K (Φ_sym w))).2‖ ≤ 3 := by
      have ht := norm_add_le ((slowStep K (eigLin K (Φ_sym w))).2 - (eigLin K (Φ_sym w)).2) (eigLin K (Φ_sym w)).2
      rw [sub_add_cancel] at ht; linarith
    have h1im : |(slowRev (slowStep K (eigLin K (Φ_sym w)))).1.im| < 1 := by
      change |-(slowStep K (eigLin K (Φ_sym w))).1.im| < 1; rw [abs_neg]; exact hq1
    obtain ⟨dq2, _, hr2, _, _⟩ := hstep (slowRev (slowStep K (eigLin K (Φ_sym w)))) (by linarith) hY1
    have hq2 : |(slowStep K (slowRev (slowStep K (eigLin K (Φ_sym w))))).1.im| < 2 :=
      (im_add_step_le dq2 h1im).trans_le (by norm_num)
    have hinvol := slowStep_rev_invol hK0 hKinv5 (by linarith) (by linarith) hr1.le hr2.le hq2
    change sigmaCan (h / 3) A_can (Φ_sym_inv (eigLinInv K (slowRev (slowStep K (slowRev (slowStep K (eigLin K (Φ_sym w)))))))) = z
    rw [hinvol, heig_left, hinv_left w hw_in]
    dsimp only [w]; rw [sigmaCan_add, add_neg_cancel, sigmaCan_zero_time]

end SmallParameterStandardMap.ReturnGeom.R02
