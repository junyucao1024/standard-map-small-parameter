module

public import SmallParameterStandardMap.Convergence.R27.Step3a_PolyMeasurable
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section

/-!
# R27 Step 4a (`R25` Part 2 Complex & Polynomial Compactness): Montel Box Limits & Tight Polynomials

Self-contained complex-analytic normal-families / Cauchy compactness helpers on convex complex boxes
around `[-R, R]` (`openComplexBox`, `complexBox`, `holomorphic_box_subseq_limit`,
`holomorphic_box_secant_tendsto_of_rat_limits`) and polynomial coefficient tightness on `(a, b)`
(`poly_coeffs_bounded_of_tight_on_Ioo`), without importing `SmallParameterStandardMap.Defs`.
-/

namespace SmallParameterStandardMap.R27.Step4

open Filter Set Metric Topology MeasureTheory Polynomial
open scoped BigOperators NNReal ENNReal
open SmallParameterStandardMap.R27.Step3

/-! ## 1. Convex complex boxes around `[-R, R]` -/

/-- Open convex complex neighborhood `{ w : ℂ | |w.re| < R + r ∧ |w.im| < r }` of `[-R, R]`. -/
def openComplexBox (R r : ℝ) : Set ℂ :=
  { w : ℂ | |w.re| < R + r ∧ |w.im| < r }

/-- Compact convex complex box `{ w : ℂ | |w.re| ≤ R + r ∧ |w.im| ≤ r }` containing `[-R, R]`. -/
def complexBox (R r : ℝ) : Set ℂ :=
  { w : ℂ | |w.re| ≤ R + r ∧ |w.im| ≤ r }

lemma isOpen_openComplexBox (R r : ℝ) : IsOpen (openComplexBox R r) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

lemma isClosed_complexBox (R r : ℝ) : IsClosed (complexBox R r) :=
  (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)

lemma isCompact_complexBox (R r : ℝ) : IsCompact (complexBox R r) := by
  refine (isCompact_closedBall (0 : ℂ) (|R + r| + |r|)).of_isClosed_subset
    (isClosed_complexBox R r) fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    _ ≤ (R + r) + r := add_le_add hw.1 hw.2
    _ ≤ |R + r| + |r| := add_le_add (le_abs_self _) (le_abs_self _)

lemma convex_openComplexBox (R r : ℝ) : Convex ℝ (openComplexBox R r) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  have hre : (a • w₁ + b • w₂).re = a * w₁.re + b * w₂.re := by simp
  have him : (a • w₁ + b • w₂).im = a * w₁.im + b * w₂.im := by simp
  refine ⟨?_, ?_⟩
  · rw [hre]
    calc |a * w₁.re + b * w₂.re|
        ≤ |a * w₁.re| + |b * w₂.re| := abs_add_le _ _
      _ = a * |w₁.re| + b * |w₂.re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * (R + r) + b * (R + r) := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_mul, zero_add] at hab ⊢
            subst hab; simpa using hw₂.1
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hw₁.1 ha_pos)
              (mul_le_mul_of_nonneg_left hw₂.1.le hb)
      _ = (a + b) * (R + r) := by ring
      _ = R + r := by rw [hab, one_mul]
  · rw [him]
    calc |a * w₁.im + b * w₂.im|
        ≤ |a * w₁.im| + |b * w₂.im| := abs_add_le _ _
      _ = a * |w₁.im| + b * |w₂.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * r + b * r := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_mul, zero_add] at hab ⊢
            subst hab; simpa using hw₂.2
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hw₁.2 ha_pos)
              (mul_le_mul_of_nonneg_left hw₂.2.le hb)
      _ = (a + b) * r := by ring
      _ = r := by rw [hab, one_mul]

lemma isPreconnected_openComplexBox (R r : ℝ) : IsPreconnected (openComplexBox R r) :=
  (convex_openComplexBox R r).isPreconnected

lemma zero_mem_openComplexBox {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (0 : ℂ) ∈ openComplexBox R r :=
  ⟨by simp; linarith, by simp [hr]⟩

lemma complexBox_subset_openComplexBox {R r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    complexBox R r₁ ⊆ openComplexBox R r₂ :=
  fun _ ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩

lemma complexBox_mono {R r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    complexBox R r₁ ⊆ complexBox R r₂ :=
  fun _ ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩

lemma ofReal_mem_openComplexBox {R r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo (-R - r) (R + r)) :
    (x : ℂ) ∈ openComplexBox R r :=
  ⟨by simp only [Complex.ofReal_re, abs_lt]; exact ⟨by linarith [hx.1], hx.2⟩,
    by simp [hr]⟩

lemma ofReal_mem_complexBox {R r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ Icc (-R) R) :
    (x : ℂ) ∈ complexBox R r :=
  ⟨by simp only [Complex.ofReal_re, abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    by simp [hr]⟩

lemma closedBall_subset_openComplexBox {R r₁ r₂ δ : ℝ} {w : ℂ}
    (hw : w ∈ openComplexBox R r₁) (hrr : r₁ + δ ≤ r₂) :
    closedBall w δ ⊆ openComplexBox R r₂ := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have hre : |z.re - w.re| ≤ δ := (Complex.abs_re_le_norm (z - w)).trans hz
  have him : |z.im - w.im| ≤ δ := (Complex.abs_im_le_norm (z - w)).trans hz
  refine ⟨?_, ?_⟩
  · calc |z.re| = |(z.re - w.re) + w.re| := by ring_nf
      _ ≤ |z.re - w.re| + |w.re| := abs_add_le _ _
      _ < δ + (R + r₁) := add_lt_add_of_le_of_lt hre hw.1
      _ ≤ R + r₂ := by linarith
  · calc |z.im| = |(z.im - w.im) + w.im| := by ring_nf
      _ ≤ |z.im - w.im| + |w.im| := abs_add_le _ _
      _ < δ + r₁ := add_lt_add_of_le_of_lt him hw.2
      _ ≤ r₂ := by linarith

/-- Any `g : ℂ → ℂ` complex-differentiable on `openComplexBox R r` (`0 < r`) has real-analytic
real part `t ↦ (g (t : ℂ)).re` on `Ioo (-R - r) (R + r)` with derivative `(deriv g (t : ℂ)).re`. -/
theorem analyticOnNhd_re_of_differentiableOn_box {R r : ℝ} (hr : 0 < r)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (openComplexBox R r)) :
    AnalyticOnNhd ℝ (fun t : ℝ => (g (t : ℂ)).re) (Ioo (-R - r) (R + r)) ∧
      ∀ t ∈ Ioo (-R - r) (R + r),
        deriv (fun s : ℝ => (g (s : ℂ)).re) t = (deriv g (t : ℂ)).re := by
  have hAnC : AnalyticOnNhd ℂ g (openComplexBox R r) :=
    hg.analyticOnNhd (isOpen_openComplexBox R r)
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have hC : AnalyticAt ℂ g (t : ℂ) := hAnC (t : ℂ) (ofReal_mem_openComplexBox hr ht)
    exact (Complex.reCLM.analyticAt _).comp
      (hC.restrictScalars.comp (Complex.ofRealCLM.analyticAt t))
  · have ht_mem : (t : ℂ) ∈ openComplexBox R r := ofReal_mem_openComplexBox hr ht
    have hdC : HasDerivAt g (deriv g (t : ℂ)) (t : ℂ) :=
      (hg.differentiableAt ((isOpen_openComplexBox R r).mem_nhds ht_mem)).hasDerivAt
    have hdR : HasDerivAt (fun s : ℝ => g (s : ℂ)) (deriv g (t : ℂ)) t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
      rw [Asymptotics.isLittleO_iff] at hdC ⊢
      intro ε hε
      have hlim : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) :=
        Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)
      filter_upwards [hlim.eventually (hdC hε)] with h hh
      simpa [Complex.coe_smul] using hh
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdR).deriv

/-! ## 2. Montel subsequential compactness on `openComplexBox R r` -/

/-- **Montel Subsequential Compactness on `openComplexBox R r` (`R25` Proof L110 & L130)**:
Any sequence `Φ : ℕ → ℂ → (Fin d → ℂ)` of holomorphic maps uniformly bounded by `M ≥ 0` on
`openComplexBox R r` (`0 < R`, `0 < r`) has a strictly increasing subsequence `φ : ℕ → ℕ`
converging uniformly on `complexBox R (r / 2)` to a holomorphic limit `Ψ` on
`openComplexBox R (r / 2)`, with `deriv` and `deriv ∘ deriv` converging uniformly on
`complexBox R (r / 3)`. -/
theorem holomorphic_box_subseq_limit {R r M : ℝ} {d : ℕ}
    (_hR : 0 < R) (hr : 0 < r) (hM : 0 ≤ M)
    {Φ : ℕ → ℂ → (Fin d → ℂ)}
    (hdiff : ∀ n, DifferentiableOn ℂ (Φ n) (openComplexBox R r))
    (hbound : ∀ n, ∀ w ∈ openComplexBox R r, ‖Φ n w‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (Ψ : ℂ → (Fin d → ℂ)),
      StrictMono φ ∧
      DifferentiableOn ℂ Ψ (openComplexBox R (r / 2)) ∧
      (∀ w ∈ complexBox R (r / 2), ‖Ψ w‖ ≤ M) ∧
      TendstoUniformlyOn (Φ ∘ φ) Ψ atTop (complexBox R (r / 2)) ∧
      TendstoUniformlyOn (fun n => deriv (Φ (φ n))) (deriv Ψ) atTop (complexBox R (r / 3)) ∧
      TendstoUniformlyOn (fun n => deriv (deriv (Φ (φ n)))) (deriv (deriv Ψ)) atTop
        (complexBox R (r / 3)) := by
  let L_lip : ℝ := M / (r / 4)
  have hL_nn : 0 ≤ L_lip := div_nonneg hM (by linarith)
  have hderiv_bd : ∀ n, ∀ w ∈ openComplexBox R (2 * r / 3), ‖deriv (Φ n) w‖ ≤ L_lip := by
    intro n w hw
    have hcb : closedBall w (r / 4) ⊆ openComplexBox R r :=
      closedBall_subset_openComplexBox hw (by linarith)
    rw [← Complex.cderiv_eq_deriv (isOpen_openComplexBox R r) (hdiff n) (by linarith) hcb]
    exact Complex.norm_cderiv_le (by linarith) fun z hz =>
      hbound n z (hcb (sphere_subset_closedBall hz))
  have hlip_box : ∀ n, ∀ w₁ ∈ complexBox R (r / 2), ∀ w₂ ∈ complexBox R (r / 2),
      ‖Φ n w₂ - Φ n w₁‖ ≤ L_lip * ‖w₂ - w₁‖ := by
    intro n w₁ hw₁ w₂ hw₂
    have hsub : complexBox R (r / 2) ⊆ openComplexBox R (2 * r / 3) :=
      complexBox_subset_openComplexBox (by linarith)
    have hdiff_at : ∀ z ∈ openComplexBox R (2 * r / 3), DifferentiableAt ℂ (Φ n) z :=
      fun z hz => (hdiff n).differentiableAt
        ((isOpen_openComplexBox R r).mem_nhds
          ((complexBox_subset_openComplexBox (by linarith)) ⟨hz.1.le, hz.2.le⟩))
    exact Convex.norm_image_sub_le_of_norm_deriv_le hdiff_at (hderiv_bd n)
      (convex_openComplexBox R (2 * r / 3)) (hsub hw₁) (hsub hw₂)
  let K_sub := ↥(complexBox R (r / 2))
  have : CompactSpace K_sub := isCompact_iff_compactSpace.mp (isCompact_complexBox R (r / 2))
  have hK_in_U : complexBox R (r / 2) ⊆ openComplexBox R r :=
    complexBox_subset_openComplexBox (by linarith)
  let g : ℕ → BoundedContinuousFunction K_sub (Fin d → ℂ) := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun z : K_sub => Φ n z.1,
        ((hdiff n).continuousOn.mono hK_in_U).comp_continuous continuous_subtypeVal fun z => z.2⟩
  have h_in_ball : ∀ (f : BoundedContinuousFunction K_sub (Fin d → ℂ)) (z : K_sub),
      f ∈ Set.range g → f z ∈ closedBall (0 : Fin d → ℂ) M := by
    rintro _ z ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact hbound n z.1 (hK_in_U z.2)
  have h_equi : Equicontinuous ((↑) : Set.range g → K_sub → (Fin d → ℂ)) := by
    intro z₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (L_lip + 1), div_pos hε (by linarith), fun z hz ⟨_, n, rfl⟩ => ?_⟩
    change dist (Φ n z₀.1) (Φ n z.1) < ε
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖Φ n z.1 - Φ n z₀.1‖
        ≤ L_lip * ‖z.1 - z₀.1‖ := hlip_box n z₀.1 z₀.2 z.1 z.2
      _ ≤ (L_lip + 1) * dist z z₀ := by
          rw [Subtype.dist_eq, dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_lip + 1) * (ε / (L_lip + 1)) := mul_lt_mul_of_pos_left hz (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hcomp_cl : IsCompact (closure (Set.range g)) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Fin d → ℂ) M)
      (isCompact_closedBall _ _) (Set.range g) h_in_ball h_equi
  obtain ⟨g_lim, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp_cl.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  classical
  let Ψ : ℂ → (Fin d → ℂ) := fun w =>
    if hw : w ∈ complexBox R (r / 2) then g_lim ⟨w, hw⟩ else 0
  have hΨ_on_K : ∀ w (hw : w ∈ complexBox R (r / 2)), Ψ w = g_lim ⟨w, hw⟩ :=
    fun w hw => by simp [Ψ, hw]
  have hunif_K : TendstoUniformlyOn (Φ ∘ φ) Ψ atTop (complexBox R (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.tendsto_nhds] at hφ_tend
    filter_upwards [hφ_tend ε hε] with n hn w hw
    rw [hΨ_on_K w hw, dist_comm]
    exact lt_of_le_of_lt
      (BoundedContinuousFunction.dist_coe_le_dist (f := g (φ n)) (g := g_lim) (⟨w, hw⟩ : K_sub)) hn
  have hΨ_bd : ∀ w ∈ complexBox R (r / 2), ‖Ψ w‖ ≤ M := by
    intro w hw
    exact le_of_tendsto' (hunif_K.tendsto_at hw).norm fun n => hbound (φ n) w (hK_in_U hw)
  have hU2_sub : openComplexBox R (r / 2) ⊆ complexBox R (r / 2) :=
    fun _ ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩
  have hloc_U2 : TendstoLocallyUniformlyOn (Φ ∘ φ) Ψ atTop (openComplexBox R (r / 2)) :=
    (hunif_K.mono hU2_sub).tendstoLocallyUniformlyOn
  have hdiff_sub : ∀ᶠ n in atTop, DifferentiableOn ℂ (Φ (φ n)) (openComplexBox R (r / 2)) :=
    Eventually.of_forall fun n => (hdiff (φ n)).mono (hU2_sub.trans hK_in_U)
  have hU2_open := isOpen_openComplexBox R (r / 2)
  have hΨ_diff : DifferentiableOn ℂ Ψ (openComplexBox R (r / 2)) :=
    hloc_U2.differentiableOn hdiff_sub hU2_open
  have hloc_d1 : TendstoLocallyUniformlyOn (fun n => deriv (Φ (φ n))) (deriv Ψ) atTop
      (openComplexBox R (r / 2)) :=
    hloc_U2.deriv hdiff_sub hU2_open
  have hdiff_d1 : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (deriv (Φ (φ n))) (openComplexBox R (r / 2)) :=
    Eventually.of_forall fun n =>
      ((hdiff (φ n)).analyticOnNhd (isOpen_openComplexBox R r)).deriv.differentiableOn.mono
        (hU2_sub.trans hK_in_U)
  have hloc_d2 : TendstoLocallyUniformlyOn (fun n => deriv (deriv (Φ (φ n))))
      (deriv (deriv Ψ)) atTop (openComplexBox R (r / 2)) :=
    hloc_d1.deriv hdiff_d1 hU2_open
  have hK3_sub : complexBox R (r / 3) ⊆ openComplexBox R (r / 2) :=
    complexBox_subset_openComplexBox (by linarith)
  have hK3_comp := isCompact_complexBox R (r / 3)
  exact ⟨φ, Ψ, hφ_mono, hΨ_diff, hΨ_bd, hunif_K,
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU2_open).mp hloc_d1 _ hK3_sub hK3_comp,
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU2_open).mp hloc_d2 _ hK3_sub hK3_comp⟩

/-! ## 3. Unique holomorphic secant limit along a good position set from rational evaluations -/

private lemma frequently_rat_in_Icc_nhdsNE_zero {R : ℝ} (hR : 0 < R)
    {P : ℝ → Prop} (hP : ∀ q : ℚ, (q : ℝ) ∈ Icc (-R) R → P (q : ℝ)) :
    ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), ∃ x : ℝ, z = (x : ℂ) ∧ P x := by
  rw [Filter.frequently_iff]
  intro V hV
  rw [mem_nhdsWithin] at hV
  obtain ⟨U, hU_open, h0U, hUV⟩ := hV
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / min δ R)
  have hmin_pos : 0 < min δ R := lt_min hδ hR
  let q : ℚ := ((n : ℚ) + 1)⁻¹
  have hq_cast : (q : ℝ) = ((n : ℝ) + 1)⁻¹ := by dsimp [q]; push_cast; rfl
  have hq_pos : 0 < (q : ℝ) := by rw [hq_cast]; positivity
  have hq_lt : (q : ℝ) < min δ R := by
    rw [hq_cast, inv_lt_comm₀ (by positivity) hmin_pos]
    exact lt_trans (by simpa [one_div] using hn) (by linarith)
  have hq_Icc : (q : ℝ) ∈ Icc (-R) R :=
    ⟨by linarith [lt_of_lt_of_le hq_lt (min_le_right δ R)],
      (lt_of_lt_of_le hq_lt (min_le_right δ R)).le⟩
  refine ⟨((q : ℝ) : ℂ), hUV ⟨hball ?_, ?_⟩, (q : ℝ), rfl, hP q hq_Icc⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
    exact lt_of_lt_of_le hq_lt (min_le_left δ R)
  · exact Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr hq_pos.ne')

/-- **Holomorphic Secant Convergence from Rational Evaluations (`R25` Proof L130–131)**:
If `s ↦ Φ s : ℂ → (Fin d → ℂ)` is holomorphic on `openComplexBox R r` and `L`-Lipschitz in
`s ∈ S`, and at a non-isolated point `s₀ ∈ S` (`(𝓝[S \ {s₀}] s₀).NeBot`) the difference quotients
at every rational `q ∈ ℚ ∩ [-R, R]` converge along `𝓝[S \ {s₀}] s₀`, then there is a holomorphic
`Ψ` on `openComplexBox R (r / 2)` (`‖Ψ w‖ ≤ L` on `complexBox R (r / 2)`) such that both the
difference quotients and their `ℂ`-derivatives converge uniformly on `complexBox R (r / 3)` along
`𝓝[S \ {s₀}] s₀`. -/
theorem holomorphic_box_secant_tendsto_of_rat_limits {R r L : ℝ} {d : ℕ}
    (hR : 0 < R) (hr : 0 < r) (hL : 0 ≤ L)
    {S : Set ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ S) (hne : (𝓝[S \ {s₀}] s₀).NeBot)
    {Φ : ℝ → ℂ → (Fin d → ℂ)}
    (hdiff : ∀ s ∈ S, DifferentiableOn ℂ (Φ s) (openComplexBox R r))
    (hlip : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ w ∈ openComplexBox R r,
      ‖Φ s₂ w - Φ s₁ w‖ ≤ L * |s₂ - s₁|)
    (hrat : ∀ q : ℚ, (q : ℝ) ∈ Icc (-R) R →
      ∃ v_q : Fin d → ℂ,
        Tendsto (fun s : ℝ => ((s - s₀ : ℝ) : ℂ)⁻¹ • (Φ s (q : ℂ) - Φ s₀ (q : ℂ)))
          (𝓝[S \ {s₀}] s₀) (𝓝 v_q)) :
    ∃ Ψ : ℂ → (Fin d → ℂ),
      DifferentiableOn ℂ Ψ (openComplexBox R (r / 2)) ∧
      (∀ w ∈ complexBox R (r / 2), ‖Ψ w‖ ≤ L) ∧
      TendstoUniformlyOn
        (fun (s : ℝ) (w : ℂ) => ((s - s₀ : ℝ) : ℂ)⁻¹ • (Φ s w - Φ s₀ w))
        Ψ (𝓝[S \ {s₀}] s₀) (complexBox R (r / 3)) ∧
      TendstoUniformlyOn
        (fun (s : ℝ) (w : ℂ) => ((s - s₀ : ℝ) : ℂ)⁻¹ • (deriv (Φ s) w - deriv (Φ s₀) w))
        (deriv Ψ) (𝓝[S \ {s₀}] s₀) (complexBox R (r / 3)) := by
  let Q_sec : ℝ → ℂ → (Fin d → ℂ) := fun s w =>
    ((s - s₀ : ℝ) : ℂ)⁻¹ • (Φ s w - Φ s₀ w)
  have hQ_diff : ∀ s ∈ S \ {s₀}, DifferentiableOn ℂ (Q_sec s) (openComplexBox R r) :=
    fun s hs => ((hdiff s hs.1).sub (hdiff s₀ hs₀)).const_smul (((s - s₀ : ℝ) : ℂ)⁻¹)
  have hQ_bd : ∀ s ∈ S \ {s₀}, ∀ w ∈ openComplexBox R r, ‖Q_sec s w‖ ≤ L := by
    intro s hs w hw
    have hne0 : |s - s₀| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hs.2)
    dsimp [Q_sec]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    calc |s - s₀|⁻¹ * ‖Φ s w - Φ s₀ w‖
        ≤ |s - s₀|⁻¹ * (L * |s - s₀|) :=
          mul_le_mul_of_nonneg_left (hlip s₀ hs₀ s hs.1 w hw) (inv_nonneg.mpr (abs_nonneg _))
      _ = L := by field_simp
  -- Helper: any sequence `s_seq : ℕ → ℝ` in `S \ {s₀}` with `s_seq → s₀` has a subsequence along
  -- which `Q_sec ∘ s_seq` and `deriv (Q_sec ∘ s_seq)` converge uniformly on `complexBox R (r / 3)`
  -- to a holomorphic `Ψ` on `openComplexBox R (r / 2)` matching `hrat` at all rationals in `[-R, R]`,
  -- and any two such holomorphic `Ψ`'s agree on `openComplexBox R (r / 2)`.
  have hex_seq : ∀ P : ℝ → Prop, (∃ᶠ s in 𝓝[S \ {s₀}] s₀, P s) →
      ∃ s_seq : ℕ → ℝ, (∀ n, s_seq n ∈ S \ {s₀} ∧ P (s_seq n)) ∧
        Tendsto s_seq atTop (𝓝[S \ {s₀}] s₀) := by
    intro P hfreq
    have hstep : ∀ n : ℕ, ∃ s : ℝ, (s ∈ S \ {s₀} ∧ P s) ∧ dist s s₀ < 1 / (n + 1 : ℝ) := by
      intro n
      rw [Filter.frequently_iff] at hfreq
      have hmem : Metric.ball s₀ (1 / ((n : ℝ) + 1)) ∩ (S \ {s₀}) ∈ 𝓝[S \ {s₀}] s₀ :=
        Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ (by positivity)))
          self_mem_nhdsWithin
      obtain ⟨s, ⟨hs_ball, hs_S⟩, hPs⟩ := hfreq hmem
      exact ⟨s, ⟨hs_S, hPs⟩, mem_ball.mp hs_ball⟩
    choose s_seq hs_prop hs_dist using hstep
    refine ⟨s_seq, hs_prop, tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun ε hε => ?_,
      Eventually.of_forall fun n => (hs_prop n).1⟩⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (hs_dist n).trans ?_
    have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt : 1 / ε < (n : ℝ) + 1 := lt_trans hN (by linarith)
    have h1 := (div_lt_iff₀ hε).mp hlt
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hfreq_true : ∃ᶠ _s in 𝓝[S \ {s₀}] s₀, True := by
    rw [Filter.frequently_iff]; intro V hV; obtain ⟨s, hs⟩ := hne.nonempty_of_mem hV
    exact ⟨s, hs, trivial⟩
  obtain ⟨s_ref, hs_ref_mem, hs_ref_tend⟩ := hex_seq (fun _ => True) hfreq_true
  obtain ⟨φ₀, Ψ, hφ₀_mono, hΨ_diff, hΨ_bd, hunif₀, _, _⟩ :=
    holomorphic_box_subseq_limit hR hr hL (fun n => hQ_diff _ (hs_ref_mem n).1)
      (fun n => hQ_bd _ (hs_ref_mem n).1)
  have hΨ_rat : ∀ q : ℚ, (q : ℝ) ∈ Icc (-R) R →
      Tendsto (fun s : ℝ => Q_sec s (q : ℂ)) (𝓝[S \ {s₀}] s₀) (𝓝 (Ψ (q : ℂ))) := by
    intro q hq
    obtain ⟨v_q, hv_q⟩ := hrat q hq
    have h1 := hv_q.comp (hs_ref_tend.comp hφ₀_mono.tendsto_atTop)
    have h2 : Tendsto ((fun s => Q_sec s (q : ℂ)) ∘ (s_ref ∘ φ₀)) atTop (𝓝 (Ψ (q : ℂ))) := by
      simpa only [Function.comp_def, Complex.ofReal_ratCast] using
        hunif₀.tendsto_at (ofReal_mem_complexBox (by positivity) hq)
    rwa [tendsto_nhds_unique h2 h1]
  have huniq : ∀ Ψ' : ℂ → (Fin d → ℂ),
      DifferentiableOn ℂ Ψ' (openComplexBox R (r / 2)) →
      (∀ q : ℚ, (q : ℝ) ∈ Icc (-R) R → Ψ' (q : ℂ) = Ψ (q : ℂ)) →
      EqOn Ψ' Ψ (openComplexBox R (r / 2)) := by
    intro Ψ' hΨ'_diff hqq
    have hU2_open := isOpen_openComplexBox R (r / 2)
    have hAn' : AnalyticOnNhd ℂ Ψ' (openComplexBox R (r / 2)) := hΨ'_diff.analyticOnNhd hU2_open
    have hAn : AnalyticOnNhd ℂ Ψ (openComplexBox R (r / 2)) := hΨ_diff.analyticOnNhd hU2_open
    have hfreq0 : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), Ψ' z = Ψ z :=
      (frequently_rat_in_Icc_nhdsNE_zero (P := fun x : ℝ => Ψ' (x : ℂ) = Ψ (x : ℂ)) hR
        (fun q hq => by simpa only [Complex.ofReal_ratCast] using hqq q hq)).mono
        fun _ ⟨_, hzx, h⟩ => by rw [hzx]; exact h
    exact hAn'.eqOn_of_preconnected_of_frequently_eq hAn
      (isPreconnected_openComplexBox R (r / 2))
      (zero_mem_openComplexBox hR (by positivity)) hfreq0
  have hK3_sub_K2 : complexBox R (r / 3) ⊆ complexBox R (r / 2) :=
    complexBox_mono (by linarith)
  have hK3_sub_U2 : complexBox R (r / 3) ⊆ openComplexBox R (r / 2) :=
    complexBox_subset_openComplexBox (by linarith)
  refine ⟨Ψ, hΨ_diff, hΨ_bd, ?_, ?_⟩
  · by_contra hnot
    rw [Metric.tendstoUniformlyOn_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq_bad⟩ := hnot
    obtain ⟨s_bad, hs_bad_prop, hs_bad_tend⟩ := hex_seq _ hfreq_bad
    obtain ⟨φ, Ψ', hφ_mono, hΨ'_diff, _, hunif', _, _⟩ :=
      holomorphic_box_subseq_limit hR hr hL (fun n => hQ_diff _ (hs_bad_prop n).1)
        (fun n => hQ_bd _ (hs_bad_prop n).1)
    have heq_Ψ : EqOn Ψ' Ψ (openComplexBox R (r / 2)) :=
      huniq Ψ' hΨ'_diff fun q hq => tendsto_nhds_unique
        (by simpa only [Function.comp_def, Complex.ofReal_ratCast] using
          hunif'.tendsto_at (ofReal_mem_complexBox (by positivity) hq))
        ((hΨ_rat q hq).comp (hs_bad_tend.comp hφ_mono.tendsto_atTop))
    rw [Metric.tendstoUniformlyOn_iff] at hunif'
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif' ε hε)
    obtain ⟨w, hw_K3, hge⟩ := (hs_bad_prop (φ N)).2
    have hlt := hN N le_rfl w (hK3_sub_K2 hw_K3)
    rw [heq_Ψ (hK3_sub_U2 hw_K3)] at hlt
    exact not_lt_of_ge hge hlt
  · by_contra hnot
    rw [Metric.tendstoUniformlyOn_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq_bad⟩ := hnot
    obtain ⟨s_bad, hs_bad_prop, hs_bad_tend⟩ := hex_seq _ hfreq_bad
    obtain ⟨φ, Ψ', hφ_mono, hΨ'_diff, _, hunif', hunif_d1', _⟩ :=
      holomorphic_box_subseq_limit hR hr hL (fun n => hQ_diff _ (hs_bad_prop n).1)
        (fun n => hQ_bd _ (hs_bad_prop n).1)
    have heq_Ψ : EqOn Ψ' Ψ (openComplexBox R (r / 2)) :=
      huniq Ψ' hΨ'_diff fun q hq => tendsto_nhds_unique
        (by simpa only [Function.comp_def, Complex.ofReal_ratCast] using
          hunif'.tendsto_at (ofReal_mem_complexBox (by positivity) hq))
        ((hΨ_rat q hq).comp (hs_bad_tend.comp hφ_mono.tendsto_atTop))
    have heq_dΨ : EqOn (deriv Ψ') (deriv Ψ) (openComplexBox R (r / 2)) :=
      heq_Ψ.deriv (isOpen_openComplexBox R (r / 2))
    rw [Metric.tendstoUniformlyOn_iff] at hunif_d1'
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_d1' ε hε)
    obtain ⟨w, hw_K3, hge⟩ := (hs_bad_prop (φ N)).2
    have hlt := hN N le_rfl w hw_K3
    have hw_U : w ∈ openComplexBox R r :=
      (complexBox_subset_openComplexBox (by linarith)) hw_K3
    have hd1 := (hdiff (s_bad (φ N)) (hs_bad_prop (φ N)).1.1).differentiableAt
      ((isOpen_openComplexBox R r).mem_nhds hw_U)
    have hd0 := (hdiff s₀ hs₀).differentiableAt ((isOpen_openComplexBox R r).mem_nhds hw_U)
    have hQ_d : deriv (Q_sec (s_bad (φ N))) w =
        ((s_bad (φ N) - s₀ : ℝ) : ℂ)⁻¹ • (deriv (Φ (s_bad (φ N))) w - deriv (Φ s₀) w) :=
      ((hd1.hasDerivAt.fun_sub hd0.hasDerivAt).const_smul (((s_bad (φ N) - s₀ : ℝ) : ℂ)⁻¹)).deriv
    rw [heq_dΨ (hK3_sub_U2 hw_K3), hQ_d] at hlt
    exact not_lt_of_ge hge hlt

/-! ## 4. Polynomial coefficient tightness from tightness in measure on `(a, b)` -/

/-- **Polynomial Coefficient Tightness on `(a, b)` (`R25` Proof L112)**:
If a sequence `P : ℕ → Polynomial ℝ` of polynomials of degree `≤ q` is tight in Lebesgue measure on
`Ioo a b` (`a < b`), i.e., for every `ε > 0` there is `C_ε` such that
`(volume { t ∈ Ioo a b | C_ε < |(P n).eval t| }).toReal ≤ ε` for all `n`, then the coefficient
vectors `coeffsOfPoly q (P n)` are uniformly bounded in norm. -/
theorem poly_coeffs_bounded_of_tight_on_Ioo {q : ℕ} {a b : ℝ} (hab : a < b)
    {P : ℕ → Polynomial ℝ} (hdeg : ∀ n, (P n).natDegree ≤ q)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
      (volume { t ∈ Ioo a b | C_ε < |(P n).eval t| }).toReal ≤ ε) :
    ∃ B : ℝ, ∀ n : ℕ, ‖coeffsOfPoly q (P n)‖ ≤ B := by
  by_contra hnot
  push Not at hnot
  choose idx hidx using fun m : ℕ => hnot (m + 1 : ℝ)
  let c_vec : ℕ → Fin (q + 1) → ℝ := fun m => coeffsOfPoly q (P (idx m))
  have hc_pos : ∀ m : ℕ, 0 < ‖c_vec m‖ := fun m => lt_trans (by positivity) (hidx m)
  let u_vec : ℕ → Fin (q + 1) → ℝ := fun m => (‖c_vec m‖)⁻¹ • c_vec m
  have hu_norm : ∀ m : ℕ, ‖u_vec m‖ = 1 := fun m => by
    dsimp [u_vec]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hc_pos m).ne']
  have hcomp_sph : IsCompact (Metric.sphere (0 : Fin (q + 1) → ℝ) 1) := isCompact_sphere _ _
  obtain ⟨u_lim, hu_sph, ψ, hψ_mono, hψ_tend⟩ :=
    hcomp_sph.tendsto_subseq (fun m => by rw [mem_sphere_zero_iff_norm]; exact hu_norm m)
  have hu_lim_norm : ‖u_lim‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hu_sph
  have hP_lim_ne : polyOfCoeffs u_lim ≠ 0 := by
    intro h0
    have hcoeff0 : u_lim = 0 := by
      ext k
      have hk := congrArg (fun Q : Polynomial ℝ => Q.coeff k.val) h0
      simp only [polyOfCoeffs, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hk
      rw [Finset.sum_eq_single k] at hk
      · simpa using hk
      · intro l _ hl
        have hne : k.val ≠ l.val := fun h => hl (Fin.ext h.symm)
        simp [hne]
      · intro habs; exact False.elim (habs (Finset.mem_univ k))
    rw [hcoeff0, norm_zero] at hu_lim_norm
    exact zero_ne_one hu_lim_norm
  -- On `Ioo a b`, `polyOfCoeffs u_lim` vanishes Lebesgue-a.e.
  let M_ab : ℝ := max |a| |b| + 1
  have hM_pos : 1 ≤ M_ab := by dsimp [M_ab]; linarith [le_max_left |a| |b|, abs_nonneg a]
  let S_pow : ℝ := ∑ k : Fin (q + 1), M_ab ^ k.val
  have hS_pos : 0 < S_pow := by
    refine Finset.sum_pos (fun k _ => pow_pos (by linarith) k.val) ⟨0, Finset.mem_univ 0⟩
  have h_eval_diff : ∀ (v w : Fin (q + 1) → ℝ), ∀ t ∈ Ioo a b,
      |(polyOfCoeffs v).eval t - (polyOfCoeffs w).eval t| ≤ S_pow * ‖v - w‖ := by
    intro v w t ht
    have ht_abs : |t| ≤ M_ab := by
      dsimp [M_ab]
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0]; linarith [ht.2, le_abs_self b, le_max_right |a| |b|]
      · rw [abs_of_neg h0]; linarith [ht.1, neg_le_abs a, le_max_left |a| |b|]
    simp only [eval_polyOfCoeffs, ← Finset.sum_sub_distrib, ← sub_mul]
    calc |∑ k : Fin (q + 1), (v k - w k) * t ^ k.val|
        ≤ ∑ k : Fin (q + 1), |(v k - w k) * t ^ k.val| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (q + 1), ‖v - w‖ * M_ab ^ k.val := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_pow]
          exact mul_le_mul (norm_le_pi_norm (v - w) k)
            (pow_le_pow_left₀ (abs_nonneg t) ht_abs k.val) (pow_nonneg (abs_nonneg t) _)
            (norm_nonneg _)
      _ = S_pow * ‖v - w‖ := by rw [← Finset.mul_sum, mul_comm]
  have hvol_small : ∀ (δ ε : ℝ), 0 < δ → 0 < ε →
      (volume { t ∈ Ioo a b | δ ≤ |(polyOfCoeffs u_lim).eval t| }).toReal ≤ ε := by
    intro δ ε hδ hε
    obtain ⟨C_ε, hC_ε⟩ := htight ε hε
    rw [Metric.tendsto_nhds] at hψ_tend
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hψ_tend ((δ / 2) / S_pow) (div_pos (half_pos hδ) hS_pos))
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (|C_ε| / (δ / 2))
    let K := max K₁ K₂
    have hdist_K : ‖u_vec (ψ K) - u_lim‖ < (δ / 2) / S_pow := by
      simpa [dist_eq_norm] using hK₁ K (le_max_left K₁ K₂)
    have hnorm_ge : ((K₂ + 1 : ℕ) : ℝ) < ‖c_vec (ψ K)‖ := by
      have hle : K₂ ≤ ψ K := le_trans (le_max_right K₁ K₂) (hψ_mono.id_le K)
      exact lt_of_le_of_lt (by exact_mod_cast Nat.succ_le_succ hle) (hidx (ψ K))
    have hC_div : |C_ε| / ‖c_vec (ψ K)‖ < δ / 2 := by
      have h1 : |C_ε| / (δ / 2) < ‖c_vec (ψ K)‖ :=
        lt_trans (lt_trans hK₂ (by exact_mod_cast Nat.lt_succ_self K₂)) hnorm_ge
      rw [div_lt_iff₀ (hc_pos (ψ K))]
      have h2 := (div_lt_iff₀ (half_pos hδ)).mp h1
      linarith
    have hsub : { t ∈ Ioo a b | δ ≤ |(polyOfCoeffs u_lim).eval t| } ⊆
        { t ∈ Ioo a b | C_ε < |(P (idx (ψ K))).eval t| } := by
      intro t ⟨ht_Ioo, ht_δ⟩
      refine ⟨ht_Ioo, ?_⟩
      have hdiff_t : |(polyOfCoeffs (u_vec (ψ K))).eval t - (polyOfCoeffs u_lim).eval t| < δ / 2 :=
        lt_of_le_of_lt (h_eval_diff _ _ t ht_Ioo)
          (by simpa [mul_div_cancel₀ _ hS_pos.ne'] using
            mul_lt_mul_of_pos_left hdist_K hS_pos)
      have hu_eval : (polyOfCoeffs (u_vec (ψ K))).eval t =
          (‖c_vec (ψ K)‖)⁻¹ * (P (idx (ψ K))).eval t := by
        have hP_eq := polyOfCoeffs_coeffsOfPoly (hdeg (idx (ψ K)))
        change (polyOfCoeffs ((‖c_vec (ψ K)‖)⁻¹ • c_vec (ψ K))).eval t = _
        simp only [eval_polyOfCoeffs, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        rw [← eval_polyOfCoeffs, hP_eq]
      have hu_gt : δ / 2 < |(polyOfCoeffs (u_vec (ψ K))).eval t| := by
        have htri := abs_sub_abs_le_abs_sub ((polyOfCoeffs u_lim).eval t)
          ((polyOfCoeffs (u_vec (ψ K))).eval t)
        rw [abs_sub_comm] at htri
        linarith
      rw [hu_eval, abs_mul, abs_inv, abs_norm] at hu_gt
      have hgt_C : |C_ε| < |(P (idx (ψ K))).eval t| := by
        have hmul := mul_lt_mul_of_pos_left (lt_trans hC_div hu_gt) (hc_pos (ψ K))
        rwa [mul_div_cancel₀ _ (hc_pos (ψ K)).ne', mul_inv_cancel_left₀ (hc_pos (ψ K)).ne'] at hmul
      exact lt_of_le_of_lt (le_abs_self C_ε) hgt_C
    have hfin : volume { t ∈ Ioo a b | C_ε < |(P (idx (ψ K))).eval t| } ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1)
    exact (ENNReal.toReal_mono hfin (measure_mono hsub)).trans (hC_ε (idx (ψ K)))
  -- Yet `Ioo a b \ (polyOfCoeffs u_lim).roots.toFinset` has positive volume `b - a > 0`,
  -- so some `{ t ∈ Ioo a b | 1 / (m + 1) ≤ |(polyOfCoeffs u_lim).eval t| }` has positive volume!
  let Z_set : Set ℝ := { t ∈ Ioo a b | (polyOfCoeffs u_lim).eval t = 0 }
  have hZ_sub : Z_set ⊆ ↑((polyOfCoeffs u_lim).roots.toFinset) := by
    intro t ⟨_, ht0⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_lim_ne]
    exact ht0
  have hZ_null : volume Z_set = 0 :=
    measure_mono_null hZ_sub ((polyOfCoeffs u_lim).roots.toFinset.finite_toSet.measure_zero volume)
  have hcov : Ioo a b ⊆ Z_set ∪
      ⋃ m : ℕ, { t ∈ Ioo a b | 1 / (m + 1 : ℝ) ≤ |(polyOfCoeffs u_lim).eval t| } := by
    intro t ht
    by_cases h0 : (polyOfCoeffs u_lim).eval t = 0
    · exact Or.inl ⟨ht, h0⟩
    · refine Or.inr (Set.mem_iUnion.mpr ?_)
      have hpos : 0 < |(polyOfCoeffs u_lim).eval t| := abs_pos.mpr h0
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / |(polyOfCoeffs u_lim).eval t|)
      refine ⟨m, ht, ?_⟩
      have hlt : 1 / |(polyOfCoeffs u_lim).eval t| < (m : ℝ) + 1 :=
        lt_trans hm (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hpos).mp hlt
      linarith
  have h_each_null : ∀ m : ℕ,
      volume { t ∈ Ioo a b | 1 / (m + 1 : ℝ) ≤ |(polyOfCoeffs u_lim).eval t| } = 0 := by
    intro m
    let Sm := { t ∈ Ioo a b | 1 / (m + 1 : ℝ) ≤ |(polyOfCoeffs u_lim).eval t| }
    have hSm_fin : volume Sm ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1)
    have hto0 : (volume Sm).toReal = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε => by
        rw [zero_add]; exact hvol_small (1 / (m + 1 : ℝ)) ε (by positivity) hε)
        ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (volume Sm)).mp hto0 |>.resolve_right hSm_fin
  have hIoo_null : volume (Ioo a b) = 0 :=
    measure_mono_null hcov (measure_union_null hZ_null (measure_iUnion_null h_each_null))
  rw [Real.volume_Ioo] at hIoo_null
  have hab_pos : 0 < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (by linarith)
  exact hab_pos.ne' hIoo_null

end SmallParameterStandardMap.R27.Step4
