module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5a1a_KAMFrameAndTaylor
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-!
# `R02` Stage 5b1a1: Holomorphy of Jacobian Entries and Mixed-Partial Symmetry

Proves `holo_partial_diff_and_symm`: for any holomorphic map `F : ℂ × ℂ → ℂ × ℂ` on an open set
`Ω`, every Jacobian entry `p ↦ jacMat F p row col` is holomorphic on `Ω`, `fderiv ℂ F` is
`ℂ`-differentiable on `Ω`, and mixed second partials of `F₁` agree (`∂₁(∂₂ F₁) = ∂₂(∂₁ F₁)`).
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- 1D quadratic Taylor bound on `‖h‖ ≤ r / 4` from a sup bound `M` on `ball c r`. -/
private lemma complex_taylor_quad_1d {f : ℂ → ℂ} {c : ℂ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hf : DifferentiableOn ℂ f (ball c r))
    (hbd : ∀ z ∈ ball c r, ‖f z‖ ≤ M) {h : ℂ} (hh : ‖h‖ ≤ r / 4) :
    ‖f (c + h) - f c - deriv f c * h‖ ≤ (16 * M / r ^ 2) * ‖h‖ ^ 2 := by
  have hd_bd : ∀ w ∈ ball c (3 * r / 4), ‖deriv f w‖ ≤ 4 * M / r := fun w hw => by
    have hsub : closedBall w (r / 4) ⊆ ball c r := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hw ⊢; rw [mem_closedBall, dist_eq_norm] at hz
      have htri := norm_add_le (z - w) (w - c); rw [sub_add_sub_cancel] at htri; linarith
    have h1 := norm_deriv_le_of_closedBall (hf.mono hsub) (by positivity : 0 < r / 4) Subset.rfl
      (fun z hz => hbd z (hsub hz))
    exact h1.trans_eq (by field_simp [hr.ne'])
  have hd_diff : DifferentiableOn ℂ (deriv f) (ball c (3 * r / 4)) :=
    (hf.mono (ball_subset_ball (by linarith))).deriv isOpen_ball
  have hd2_bd : ∀ w ∈ closedBall c (r / 4), ‖deriv (deriv f) w‖ ≤ 16 * M / r ^ 2 := fun w hw => by
    have hsub : closedBall w (r / 4) ⊆ ball c (3 * r / 4) := fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hw hz; rw [mem_ball, dist_eq_norm]
      have htri := norm_add_le (z - w) (w - c); rw [sub_add_sub_cancel] at htri; linarith
    have h1 := norm_deriv_le_of_closedBall (hd_diff.mono hsub) (by positivity : 0 < r / 4) Subset.rfl
      (fun z hz => hd_bd z (hsub hz))
    exact h1.trans_eq (by field_simp [hr.ne']; ring)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, c + (t : ℂ) * h ∈ closedBall c (r / 4) := fun t ht => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hh
  have hd_lip : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv f (c + (t : ℂ) * h) - deriv f c‖ ≤ (16 * M / r ^ 2) * ‖h‖ := by
    intro t ht
    let ψ : ℝ → ℂ := fun s => deriv f (c + (s : ℂ) * h)
    have hψ : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt ψ (deriv (deriv f) (c + (s : ℂ) * h) * h) (Icc 0 t) s := by
      intro s hs
      have hmem : c + (s : ℂ) * h ∈ ball c (3 * r / 4) :=
        closedBall_subset_ball (by linarith) (hseg s ⟨hs.1, hs.2.trans ht.2⟩)
      have h1 := (hd_diff.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ => c + (u : ℂ) * h) h s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const h |>.const_add c
      exact (h1.comp s h2).hasDerivWithinAt
    have hbm : ∀ s ∈ Icc (0 : ℝ) t, ‖deriv (deriv f) (c + (s : ℂ) * h) * h‖ ≤ (16 * M / r ^ 2) * ‖h‖ := fun s hs => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hd2_bd _ (hseg s ⟨hs.1, hs.2.trans ht.2⟩)) (norm_nonneg _)
    have hmvt := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hψ hbm
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    have ht_le : ‖t - 0‖ ≤ 1 := by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    simpa [ψ] using hmvt.trans (mul_le_of_le_one_right (by positivity) ht_le)
  let φ : ℝ → ℂ := fun t => f (c + (t : ℂ) * h) - (t : ℂ) * (deriv f c * h)
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ ((deriv f (c + (t : ℂ) * h) - deriv f c) * h) (Icc 0 1) t := by
    intro t ht
    have hmem : c + (t : ℂ) * h ∈ ball c r := closedBall_subset_ball (by linarith) (hseg t ht)
    have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ => c + (u : ℂ) * h) h t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const h |>.const_add c
    have h3 : HasDerivAt (fun u : ℝ => (u : ℂ) * (deriv f c * h)) (deriv f c * h) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (deriv f c * h)
    exact (((h1.comp t h2).sub h3).congr_deriv (by ring)).hasDerivWithinAt
  have hbm : ∀ t ∈ Icc (0 : ℝ) 1, ‖(deriv f (c + (t : ℂ) * h) - deriv f c) * h‖ ≤ (16 * M / r ^ 2) * ‖h‖ ^ 2 := by
    intro t ht
    rw [norm_mul, pow_two ‖h‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd_lip t ht) (norm_nonneg _)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbm
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have heq : φ 1 - φ 0 = f (c + h) - f c - deriv f c * h := by dsimp [φ]; simp; ring
  rw [heq, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

/-- Bounded separately holomorphic functions on a polydisk are totally `ℂ`-differentiable. -/
private lemma hasFDerivAt_of_separately_holo_bounded {g : ℂ × ℂ → ℂ} {a₁ a₂ : ℂ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (h1 : ∀ z₂ ∈ ball a₂ r, DifferentiableOn ℂ (fun z₁ => g (z₁, z₂)) (ball a₁ r))
    (h2 : ∀ z₁ ∈ ball a₁ r, DifferentiableOn ℂ (fun z₂ => g (z₁, z₂)) (ball a₂ r))
    (hbd : ∀ z₁ ∈ ball a₁ r, ∀ z₂ ∈ ball a₂ r, ‖g (z₁, z₂)‖ ≤ M) :
    DifferentiableAt ℂ g (a₁, a₂) := by
  let d₁ : ℂ := deriv (fun z₁ => g (z₁, a₂)) a₁
  let d₂ : ℂ := deriv (fun z₂ => g (a₁, z₂)) a₂
  let L : (ℂ × ℂ) →L[ℂ] ℂ := d₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + d₂ • ContinuousLinearMap.snd ℂ ℂ ℂ
  have hL : HasFDerivAt g L (a₁, a₂) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    set ρ : ℝ := min (r / 4) (ε / (50 * (M + 1) / r ^ 2))
    have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) hρ] with h hh
    rw [mem_ball_zero_iff] at hh
    have hh1 : ‖h.1‖ ≤ r / 4 := ((le_max_left _ _).trans hh.le).trans (min_le_left _ _)
    have hh2 : ‖h.2‖ ≤ r / 4 := ((le_max_right _ _).trans hh.le).trans (min_le_left _ _)
    have ha₂h : a₂ + h.2 ∈ ball a₂ r := by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    have ht1 : ‖g (a₁ + h.1, a₂ + h.2) - g (a₁, a₂ + h.2) -
        deriv (fun z₁ => g (z₁, a₂ + h.2)) a₁ * h.1‖ ≤ (16 * M / r ^ 2) * ‖h.1‖ ^ 2 :=
      complex_taylor_quad_1d hr hM (h1 (a₂ + h.2) ha₂h) (fun z₁ hz₁ => hbd z₁ hz₁ _ ha₂h) hh1
    have ht3 : ‖g (a₁, a₂ + h.2) - g (a₁, a₂) - d₂ * h.2‖ ≤ (16 * M / r ^ 2) * ‖h.2‖ ^ 2 :=
      complex_taylor_quad_1d hr hM (h2 a₁ (mem_ball_self hr)) (fun z₂ hz₂ => hbd a₁ (mem_ball_self hr) z₂ hz₂) hh2
    have ht2 : ‖(deriv (fun z₁ => g (z₁, a₂ + h.2)) a₁ - d₁) * h.1‖ ≤ (8 * M / r ^ 2) * ‖h.2‖ * ‖h.1‖ := by
      have hdiff_z₁ : ∀ z₁ ∈ closedBall a₁ (r / 2), ‖g (z₁, a₂ + h.2) - g (z₁, a₂)‖ ≤ (4 * M / r) * ‖h.2‖ := by
        intro z₁ hz₁
        have hz₁' : z₁ ∈ ball a₁ r := closedBall_subset_ball (by linarith) hz₁
        let ψ : ℝ → ℂ := fun t => g (z₁, a₂ + (t : ℂ) * h.2)
        have hψ : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt ψ (deriv (fun z₂ => g (z₁, z₂)) (a₂ + (t : ℂ) * h.2) * h.2) (Icc 0 1) t := by
          intro t ht
          have hmem : a₂ + (t : ℂ) * h.2 ∈ ball a₂ r := by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ht.1]
            have := (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hh2; linarith
          have hd := ((h2 z₁ hz₁').differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
          have hlin : HasDerivAt (fun u : ℝ => a₂ + (u : ℂ) * h.2) h.2 t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const h.2 |>.const_add a₂
          exact (hd.comp t hlin).hasDerivWithinAt
        have hbm : ∀ t ∈ Icc (0 : ℝ) 1,
            ‖deriv (fun z₂ => g (z₁, z₂)) (a₂ + (t : ℂ) * h.2) * h.2‖ ≤ (4 * M / r) * ‖h.2‖ := by
          intro t ht; rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hsub : closedBall (a₂ + (t : ℂ) * h.2) (r / 4) ⊆ ball a₂ r := fun z hz => by
            rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball, dist_eq_norm]
            have hth : ‖(t : ℂ) * h.2‖ ≤ r / 4 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
              exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hh2
            have htri := norm_add_le (z - (a₂ + (t : ℂ) * h.2)) ((t : ℂ) * h.2)
            rw [show z - (a₂ + (t : ℂ) * h.2) + (t : ℂ) * h.2 = z - a₂ by ring] at htri; linarith
          exact (norm_deriv_le_of_closedBall ((h2 z₁ hz₁').mono hsub) (by positivity : 0 < r / 4) Subset.rfl
            (fun z hz => hbd z₁ hz₁' z (hsub hz))).trans_eq (by field_simp [hr.ne'])
        have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hψ hbm
          (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        simpa [ψ] using hmvt
      have hsub_d : deriv ((fun z₁ => g (z₁, a₂ + h.2)) - fun z₁ => g (z₁, a₂)) a₁ =
          deriv (fun z₁ => g (z₁, a₂ + h.2)) a₁ - d₁ := by
        have hd1 := ((h1 _ ha₂h).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
        have hd2 := ((h1 _ (mem_ball_self hr)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
        exact (hd1.sub hd2).deriv
      have hcb_sub : closedBall a₁ (r / 2) ⊆ ball a₁ r := closedBall_subset_ball (by linarith)
      have hcauchy := norm_deriv_le_of_closedBall
        (((h1 _ ha₂h).mono hcb_sub).sub ((h1 _ (mem_ball_self hr)).mono hcb_sub))
        (by positivity : 0 < r / 2) Subset.rfl hdiff_z₁
      rw [hsub_d] at hcauchy
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact hcauchy.trans_eq (by field_simp [hr.ne']; ring)
    have hsplit : g ((a₁, a₂) + h) - g (a₁, a₂) - L h =
        (g (a₁ + h.1, a₂ + h.2) - g (a₁, a₂ + h.2) - deriv (fun z₁ => g (z₁, a₂ + h.2)) a₁ * h.1) +
        (deriv (fun z₁ => g (z₁, a₂ + h.2)) a₁ - d₁) * h.1 +
        (g (a₁, a₂ + h.2) - g (a₁, a₂) - d₂ * h.2) := by
      change g (a₁ + h.1, a₂ + h.2) - g (a₁, a₂) - (d₁ * h.1 + d₂ * h.2) = _
      ring
    rw [hsplit]
    have h1n : ‖h.1‖ ≤ ‖h‖ := le_max_left _ _
    have h2n : ‖h.2‖ ≤ ‖h‖ := le_max_right _ _
    have hsq : ‖g (a₁ + h.1, a₂ + h.2) - g (a₁, a₂ + h.2) - deriv (fun z₁ => g (z₁, a₂ + h.2)) a₁ * h.1‖ +
        ‖(deriv (fun z₁ => g (z₁, a₂ + h.2)) a₁ - d₁) * h.1‖ +
        ‖g (a₁, a₂ + h.2) - g (a₁, a₂) - d₂ * h.2‖ ≤ (50 * (M + 1) / r ^ 2) * ‖h‖ ^ 2 := by
      have ha : ‖h.1‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1n 2
      have hb : ‖h.2‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2n 2
      have hc : ‖h.2‖ * ‖h.1‖ ≤ ‖h‖ ^ 2 := by rw [sq]; exact mul_le_mul h2n h1n (norm_nonneg _) (norm_nonneg _)
      have h1' : (16 * M / r ^ 2) * ‖h.1‖ ^ 2 ≤ (16 * M / r ^ 2) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left ha (by positivity)
      have h2' : (8 * M / r ^ 2) * ‖h.2‖ * ‖h.1‖ ≤ (8 * M / r ^ 2) * ‖h‖ ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc (by positivity)
      have h3' : (16 * M / r ^ 2) * ‖h.2‖ ^ 2 ≤ (16 * M / r ^ 2) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left hb (by positivity)
      have hM_le : 40 * (M / r ^ 2) * ‖h‖ ^ 2 ≤ 50 * ((M + 1) / r ^ 2) * ‖h‖ ^ 2 := by
        have hpos : 0 ≤ (1 / r ^ 2) * ‖h‖ ^ 2 := by positivity
        nlinarith [show 40 * (M / r ^ 2) * ‖h‖ ^ 2 = 40 * M * ((1 / r ^ 2) * ‖h‖ ^ 2) by ring,
          show 50 * ((M + 1) / r ^ 2) * ‖h‖ ^ 2 = 50 * (M + 1) * ((1 / r ^ 2) * ‖h‖ ^ 2) by ring]
      linarith [show (16 * M / r ^ 2) * ‖h‖ ^ 2 + (8 * M / r ^ 2) * ‖h‖ ^ 2 + (16 * M / r ^ 2) * ‖h‖ ^ 2 =
          40 * (M / r ^ 2) * ‖h‖ ^ 2 by ring,
        show (50 * (M + 1) / r ^ 2) * ‖h‖ ^ 2 = 50 * ((M + 1) / r ^ 2) * ‖h‖ ^ 2 by ring]
    have hρ_le : (50 * (M + 1) / r ^ 2) * ‖h‖ ≤ ε := by
      have hlt : ‖h‖ ≤ ε / (50 * (M + 1) / r ^ 2) := hh.le.trans (min_le_right _ _)
      have hpos : 0 < 50 * (M + 1) / r ^ 2 := by positivity
      exact (mul_le_mul_of_nonneg_left hlt hpos.le).trans_eq (mul_div_cancel₀ ε hpos.ne')
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    exact hsq.trans (by rw [pow_two ‖h‖, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hρ_le (norm_nonneg _))
  exact hL.differentiableAt

/-- For any holomorphic `F : ℂ × ℂ → ℂ × ℂ` on an open set `Ω`, every Jacobian entry
`p ↦ jacMat F p row col` is holomorphic on `Ω`, `fderiv ℂ F` is `ℂ`-differentiable on `Ω`,
and mixed second partials of `F₁` agree: `∂₁(∂₂ F₁) = ∂₂(∂₁ F₁)`. -/
theorem holo_partial_diff_and_symm {F : ℂ × ℂ → ℂ × ℂ} {Ω : Set (ℂ × ℂ)}
    (hΩ : IsOpen Ω) (hF : DifferentiableOn ℂ F Ω) {p : ℂ × ℂ} (hp : p ∈ Ω) :
    (∀ row col : Fin 2, DifferentiableAt ℂ (fun q => jacMat F q row col) p) ∧
    deriv (fun u : ℂ => jacMat F (u, p.2) 0 1) p.1 =
      deriv (fun v : ℂ => jacMat F (p.1, v) 0 0) p.2 := by
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ p hp
  set r : ℝ := R / 4
  have hr : 0 < r := by positivity
  have hcb_sub : closedBall p (3 * r) ⊆ Ω := (closedBall_subset_ball (by dsimp [r]; linarith)).trans hR_sub
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall p (3 * r)).exists_bound_of_continuousOn
    (hF.continuousOn.mono hcb_sub)
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hF_bd : ∀ q ∈ closedBall p (3 * r), ‖F q‖ ≤ M := fun q hq => (hM₀ q hq).trans (le_max_left _ _)
  have hF_ball : ∀ z₁ ∈ ball p.1 (3 * r), ∀ z₂ ∈ ball p.2 (3 * r),
      DifferentiableAt ℂ F (z₁, z₂) ∧ ‖F (z₁, z₂)‖ ≤ M := fun z₁ hz₁ z₂ hz₂ => by
    have hmem : (z₁, z₂) ∈ closedBall p (3 * r) := by
      rw [mem_closedBall, Prod.dist_eq]; exact max_le (mem_ball.mp hz₁).le (mem_ball.mp hz₂).le
    exact ⟨hF.differentiableAt (hΩ.mem_nhds (hcb_sub hmem)), hF_bd _ hmem⟩
  -- Each Jacobian entry is separately holomorphic and bounded on `ball p.1 r ×ˢ ball p.2 r`
  have hJ_diff_at : ∀ row col : Fin 2, DifferentiableAt ℂ (fun q => jacMat F q row col) p := fun row col => by
    let compF : ℂ × ℂ → ℂ := fun q => if row = 0 then (F q).1 else (F q).2
    have hcomp_diff : ∀ z₁ ∈ ball p.1 (3 * r), ∀ z₂ ∈ ball p.2 (3 * r),
        DifferentiableAt ℂ compF (z₁, z₂) ∧ ‖compF (z₁, z₂)‖ ≤ M := fun z₁ hz₁ z₂ hz₂ => by
      obtain ⟨hd, hb⟩ := hF_ball z₁ hz₁ z₂ hz₂
      fin_cases row
      · dsimp [compF]; exact ⟨hd.fst, (le_max_left _ _).trans hb⟩
      · dsimp [compF]; exact ⟨hd.snd, (le_max_right _ _).trans hb⟩
    have hJ_eq0 : ∀ z₁ ∈ ball p.1 (2 * r), ∀ z₂ ∈ ball p.2 (2 * r),
        jacMat F (z₁, z₂) row 0 = deriv (fun u => compF (u, z₂)) z₁ := fun z₁ hz₁ z₂ hz₂ => by
      have hd := (hF_ball z₁ (ball_subset_ball (by linarith) hz₁) z₂ (ball_subset_ball (by linarith) hz₂)).1
      have hinj : HasFDerivAt (fun u : ℂ => (u, z₂))
          ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) z₁ :=
        (hasFDerivAt_id (𝕜 := ℂ) z₁).prodMk (hasFDerivAt_const z₂ z₁)
      have hcomp := hd.hasFDerivAt.comp z₁ hinj
      fin_cases row
      · exact (((hasFDerivAt_fst (𝕜 := ℂ)).comp z₁ hcomp).hasDerivAt.deriv).symm
      · exact (((hasFDerivAt_snd (𝕜 := ℂ)).comp z₁ hcomp).hasDerivAt.deriv).symm
    have hJ_eq1 : ∀ z₁ ∈ ball p.1 (2 * r), ∀ z₂ ∈ ball p.2 (2 * r),
        jacMat F (z₁, z₂) row 1 = deriv (fun v => compF (z₁, v)) z₂ := fun z₁ hz₁ z₂ hz₂ => by
      have hd := (hF_ball z₁ (ball_subset_ball (by linarith) hz₁) z₂ (ball_subset_ball (by linarith) hz₂)).1
      have hinj : HasFDerivAt (fun v : ℂ => (z₁, v))
          ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) z₂ :=
        (hasFDerivAt_const z₁ z₂).prodMk (hasFDerivAt_id (𝕜 := ℂ) z₂)
      have hcomp := hd.hasFDerivAt.comp z₂ hinj
      fin_cases row
      · exact (((hasFDerivAt_fst (𝕜 := ℂ)).comp z₂ hcomp).hasDerivAt.deriv).symm
      · exact (((hasFDerivAt_snd (𝕜 := ℂ)).comp z₂ hcomp).hasDerivAt.deriv).symm
    have hslice1 : ∀ z₂ ∈ ball p.2 (2 * r), DifferentiableOn ℂ (fun u => compF (u, z₂)) (ball p.1 (3 * r)) :=
      fun z₂ hz₂ u hu => by
        simpa [Function.comp_def] using
          ((hcomp_diff u hu z₂ (ball_subset_ball (by linarith) hz₂)).1.comp u
            ((differentiableAt_id.prodMk (differentiableAt_const z₂)) : DifferentiableAt ℂ (fun u : ℂ => (u, z₂)) u)).differentiableWithinAt
    have hslice2 : ∀ z₁ ∈ ball p.1 (2 * r), DifferentiableOn ℂ (fun v => compF (z₁, v)) (ball p.2 (3 * r)) :=
      fun z₁ hz₁ v hv => by
        simpa [Function.comp_def] using
          ((hcomp_diff z₁ (ball_subset_ball (by linarith) hz₁) v hv).1.comp v
            (((differentiableAt_const z₁).prodMk differentiableAt_id) : DifferentiableAt ℂ (fun v : ℂ => (z₁, v)) v)).differentiableWithinAt
    fin_cases col
    · dsimp only
      change DifferentiableAt ℂ (fun q => jacMat F q row 0) p
      refine hasFDerivAt_of_separately_holo_bounded hr (by positivity : 0 ≤ M / r) ?_ ?_ ?_
      · intro z₂ hz₂
        have hd := ((hslice1 z₂ (ball_subset_ball (by linarith) hz₂)).deriv isOpen_ball).mono
          (ball_subset_ball (by linarith) : ball p.1 r ⊆ ball p.1 (3 * r))
        exact hd.congr fun z₁ hz₁ => hJ_eq0 z₁ (ball_subset_ball (by linarith) hz₁) z₂ (ball_subset_ball (by linarith) hz₂)
      · intro z₁ hz₁
        let s : ℕ → ℂ := fun n => (((r / 4) / ((n : ℝ) + 1) : ℝ) : ℂ)
        have hs_norm : ∀ n, ‖s n‖ = (r / 4) / ((n : ℝ) + 1) := fun n => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hs_ne : ∀ n, s n ≠ 0 := fun n => Complex.ofReal_ne_zero.mpr (by positivity)
        let qn : ℕ → ℂ → ℂ := fun n z₂ => (compF (z₁ + s n, z₂) - compF (z₁, z₂)) / s n
        have hqn_diff : ∀ n, DifferentiableOn ℂ (qn n) (ball p.2 r) := fun n => by
          have hz1s : z₁ + s n ∈ ball p.1 (2 * r) := by
            rw [mem_ball, dist_eq_norm] at hz₁ ⊢
            have hsn : ‖s n‖ ≤ r / 4 := by
              rw [hs_norm]; exact div_le_self (by positivity) (by linarith)
            have htri := norm_add_le (z₁ - p.1) (s n); rw [show z₁ - p.1 + s n = z₁ + s n - p.1 by ring] at htri; linarith
          exact (((hslice2 _ hz1s).mono (ball_subset_ball (by linarith))).sub
            ((hslice2 z₁ (ball_subset_ball (by linarith) hz₁)).mono (ball_subset_ball (by linarith)))).div_const (s n)
        have hunif : TendstoUniformlyOn qn (fun z₂ => jacMat F (z₁, z₂) row 0) atTop (ball p.2 r) := by
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt ((16 * M / r ^ 2) * (r / 4) / ε)
          refine Filter.eventually_atTop.mpr ⟨N, fun n hn z₂ hz₂ => ?_⟩
          rw [dist_comm, dist_eq_norm, hJ_eq0 z₁ (ball_subset_ball (by linarith) hz₁) z₂ (ball_subset_ball (by linarith) hz₂)]
          have hsub_ball : ball z₁ r ⊆ ball p.1 (3 * r) := fun u hu => by
            rw [mem_ball, dist_eq_norm] at hu hz₁ ⊢
            have htri := norm_add_le (u - z₁) (z₁ - p.1); rw [sub_add_sub_cancel] at htri; linarith
          have hsn_le : ‖s n‖ ≤ r / 4 := by rw [hs_norm]; exact div_le_self (by positivity) (by linarith)
          have ht := complex_taylor_quad_1d hr hM ((hslice1 z₂ (ball_subset_ball (by linarith) hz₂)).mono hsub_ball)
            (fun u hu => (hcomp_diff u (hsub_ball hu) z₂ (ball_subset_ball (by linarith) hz₂)).2) hsn_le
          have hdiv : qn n z₂ - deriv (fun u => compF (u, z₂)) z₁ =
              (compF (z₁ + s n, z₂) - compF (z₁, z₂) - deriv (fun u => compF (u, z₂)) z₁ * s n) / s n := by
            dsimp [qn]; field_simp [hs_ne n]
          rw [hdiv, norm_div]
          have h1 : ‖compF (z₁ + s n, z₂) - compF (z₁, z₂) - deriv (fun u => compF (u, z₂)) z₁ * s n‖ / ‖s n‖ ≤
              (16 * M / r ^ 2) * ‖s n‖ := by
            rw [div_le_iff₀ (norm_pos_iff.mpr (hs_ne n))]; simpa [sq, mul_assoc] using ht
          refine h1.trans_lt ?_
          rw [hs_norm, ← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have hN_lt : (16 * M / r ^ 2) * (r / 4) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        exact hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hqn_diff) isOpen_ball
      · intro z₁ hz₁ z₂ hz₂
        rw [hJ_eq0 z₁ (ball_subset_ball (by linarith) hz₁) z₂ (ball_subset_ball (by linarith) hz₂)]
        have hsub : closedBall z₁ r ⊆ ball p.1 (3 * r) := fun u hu => by
          rw [mem_closedBall, dist_eq_norm] at hu; rw [mem_ball, dist_eq_norm] at hz₁ ⊢
          have htri := norm_add_le (u - z₁) (z₁ - p.1); rw [sub_add_sub_cancel] at htri; linarith
        exact norm_deriv_le_of_closedBall ((hslice1 z₂ (ball_subset_ball (by linarith) hz₂)).mono hsub) hr Subset.rfl
          (fun u hu => (hcomp_diff u (hsub hu) z₂ (ball_subset_ball (by linarith) hz₂)).2)
    · dsimp only
      change DifferentiableAt ℂ (fun q => jacMat F q row 1) p
      refine hasFDerivAt_of_separately_holo_bounded hr (by positivity : 0 ≤ M / r) ?_ ?_ ?_
      · intro z₂ hz₂
        let s : ℕ → ℂ := fun n => (((r / 4) / ((n : ℝ) + 1) : ℝ) : ℂ)
        have hs_norm : ∀ n, ‖s n‖ = (r / 4) / ((n : ℝ) + 1) := fun n => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hs_ne : ∀ n, s n ≠ 0 := fun n => Complex.ofReal_ne_zero.mpr (by positivity)
        let qn : ℕ → ℂ → ℂ := fun n z₁ => (compF (z₁, z₂ + s n) - compF (z₁, z₂)) / s n
        have hqn_diff : ∀ n, DifferentiableOn ℂ (qn n) (ball p.1 r) := fun n => by
          have hz2s : z₂ + s n ∈ ball p.2 (2 * r) := by
            rw [mem_ball, dist_eq_norm] at hz₂ ⊢
            have hsn : ‖s n‖ ≤ r / 4 := by
              rw [hs_norm]; exact div_le_self (by positivity) (by linarith)
            have htri := norm_add_le (z₂ - p.2) (s n); rw [show z₂ - p.2 + s n = z₂ + s n - p.2 by ring] at htri; linarith
          exact (((hslice1 _ hz2s).mono (ball_subset_ball (by linarith))).sub
            ((hslice1 z₂ (ball_subset_ball (by linarith) hz₂)).mono (ball_subset_ball (by linarith)))).div_const (s n)
        have hunif : TendstoUniformlyOn qn (fun z₁ => jacMat F (z₁, z₂) row 1) atTop (ball p.1 r) := by
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt ((16 * M / r ^ 2) * (r / 4) / ε)
          refine Filter.eventually_atTop.mpr ⟨N, fun n hn z₁ hz₁ => ?_⟩
          rw [dist_comm, dist_eq_norm, hJ_eq1 z₁ (ball_subset_ball (by linarith) hz₁) z₂ (ball_subset_ball (by linarith) hz₂)]
          have hsub_ball : ball z₂ r ⊆ ball p.2 (3 * r) := fun v hv => by
            rw [mem_ball, dist_eq_norm] at hv hz₂ ⊢
            have htri := norm_add_le (v - z₂) (z₂ - p.2); rw [sub_add_sub_cancel] at htri; linarith
          have hsn_le : ‖s n‖ ≤ r / 4 := by rw [hs_norm]; exact div_le_self (by positivity) (by linarith)
          have ht := complex_taylor_quad_1d hr hM ((hslice2 z₁ (ball_subset_ball (by linarith) hz₁)).mono hsub_ball)
            (fun v hv => (hcomp_diff z₁ (ball_subset_ball (by linarith) hz₁) v (hsub_ball hv)).2) hsn_le
          have hdiv : qn n z₁ - deriv (fun v => compF (z₁, v)) z₂ =
              (compF (z₁, z₂ + s n) - compF (z₁, z₂) - deriv (fun v => compF (z₁, v)) z₂ * s n) / s n := by
            dsimp [qn]; field_simp [hs_ne n]
          rw [hdiv, norm_div]
          have h1 : ‖compF (z₁, z₂ + s n) - compF (z₁, z₂) - deriv (fun v => compF (z₁, v)) z₂ * s n‖ / ‖s n‖ ≤
              (16 * M / r ^ 2) * ‖s n‖ := by
            rw [div_le_iff₀ (norm_pos_iff.mpr (hs_ne n))]; simpa [sq, mul_assoc] using ht
          refine h1.trans_lt ?_
          rw [hs_norm, ← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have hN_lt : (16 * M / r ^ 2) * (r / 4) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        exact hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hqn_diff) isOpen_ball
      · intro z₁ hz₁
        have hd := ((hslice2 z₁ (ball_subset_ball (by linarith) hz₁)).deriv isOpen_ball).mono
          (ball_subset_ball (by linarith) : ball p.2 r ⊆ ball p.2 (3 * r))
        exact hd.congr fun z₂ hz₂ => hJ_eq1 z₁ (ball_subset_ball (by linarith) hz₁) z₂ (ball_subset_ball (by linarith) hz₂)
      · intro z₁ hz₁ z₂ hz₂
        rw [hJ_eq1 z₁ (ball_subset_ball (by linarith) hz₁) z₂ (ball_subset_ball (by linarith) hz₂)]
        have hsub : closedBall z₂ r ⊆ ball p.2 (3 * r) := fun v hv => by
          rw [mem_closedBall, dist_eq_norm] at hv; rw [mem_ball, dist_eq_norm] at hz₂ ⊢
          have htri := norm_add_le (v - z₂) (z₂ - p.2); rw [sub_add_sub_cancel] at htri; linarith
        exact norm_deriv_le_of_closedBall ((hslice2 z₁ (ball_subset_ball (by linarith) hz₁)).mono hsub) hr Subset.rfl
          (fun v hv => (hcomp_diff z₁ (ball_subset_ball (by linarith) hz₁) v (hsub hv)).2)
  refine ⟨hJ_diff_at, ?_⟩
  -- Deduce `DifferentiableAt ℂ (fderiv ℂ F) p` from the 4 basis entries and apply Schwarz symmetry
  let e00 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (0 : (ℂ × ℂ) →L[ℂ] ℂ)
  let e01 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (0 : (ℂ × ℂ) →L[ℂ] ℂ)
  let e10 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)
  let e11 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hfd_eq : fderiv ℂ F = fun q =>
      jacMat F q 0 0 • e00 + jacMat F q 0 1 • e01 + jacMat F q 1 0 • e10 + jacMat F q 1 1 • e11 := by
    funext q; apply ContinuousLinearMap.ext; intro ⟨u, v⟩; apply Prod.ext
    · have h := congrArg Prod.fst (matAppC_jacMat (F := F) (p := q) (u, v))
      simpa [matAppC, e00, e01, e10, e11, mul_comm] using h.symm
    · have h := congrArg Prod.snd (matAppC_jacMat (F := F) (p := q) (u, v))
      simpa [matAppC, e00, e01, e10, e11, mul_comm] using h.symm
  have hfd_diff : DifferentiableAt ℂ (fderiv ℂ F) p := by
    rw [hfd_eq]
    exact ((((hJ_diff_at 0 0).smul_const e00).add ((hJ_diff_at 0 1).smul_const e01)).add
      ((hJ_diff_at 1 0).smul_const e10)).add ((hJ_diff_at 1 1).smul_const e11)
  have hsymm := second_derivative_symmetric_of_eventually
    (Eventually.mono (hΩ.mem_nhds hp) fun q hq => (hF.differentiableAt (hΩ.mem_nhds hq)).hasFDerivAt)
    hfd_diff.hasFDerivAt (1, 0) (0, 1)
  have hev1 : HasDerivAt (fun u : ℂ => jacMat F (u, p.2) 0 1) ((fderiv ℂ (fderiv ℂ F) p (1, 0)) (0, 1)).1 p.1 := by
    let ev : ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.apply ℂ (ℂ × ℂ) ((0 : ℂ), (1 : ℂ)))
    have hinj : HasFDerivAt (fun u : ℂ => (u, p.2))
        ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) p.1 :=
      (hasFDerivAt_id (𝕜 := ℂ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
    simpa [ev, jacMat, Function.comp_def] using (ev.hasFDerivAt.comp p.1 (hfd_diff.hasFDerivAt.comp p.1 hinj)).hasDerivAt
  have hev2 : HasDerivAt (fun v : ℂ => jacMat F (p.1, v) 0 0) ((fderiv ℂ (fderiv ℂ F) p (0, 1)) (1, 0)).1 p.2 := by
    let ev : ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.apply ℂ (ℂ × ℂ) ((1 : ℂ), (0 : ℂ)))
    have hinj : HasFDerivAt (fun v : ℂ => (p.1, v))
        ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) p.2)
    simpa [ev, jacMat, Function.comp_def] using (ev.hasFDerivAt.comp p.2 (hfd_diff.hasFDerivAt.comp p.2 hinj)).hasDerivAt
  rw [hev1.deriv, hev2.deriv, hsymm]

end SmallParameterStandardMap.ReturnGeom.R02
