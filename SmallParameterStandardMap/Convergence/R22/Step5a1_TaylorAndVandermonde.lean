module

public import SmallParameterStandardMap.Convergence.R19
public import SmallParameterStandardMap.Convergence.R20

@[expose] public section

/-!
# R22 Step 5a1: Holomorphic Taylor Bounds & Uniform Node Inversion

Core analytic and algebraic primitives for `R20` (`Step5a2` and `Step5b`):
1. Algebraic & real-symmetry properties of `iteratedDslope` and `taylorRemZero` (`R19`),
   plus Cauchy first-derivative estimates on concentric complex closed balls.
2. Uniform univariate Vandermonde inversion (`vandermonde_inv_uniform_bound`) and
   uniform curved-grid bivariate interpolation (`bivariate_curved_interp_uniform`) for
   converging distinct nodes (`R20` L114, L126, L131).
-/

namespace SmallParameterStandardMap.R22.Step5

open Set Metric Real Filter
open scoped BigOperators Topology Matrix Classical

/-! ## 1. Holomorphic Taylor Coefficients, Real Symmetry & Cauchy Derivative Bounds -/

lemma dslope_add_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω) (z : ℂ) :
    dslope (fun w => f w + g w) 0 z = dslope f 0 z + dslope g 0 z := by
  by_cases hz : z = 0
  · subst hz
    rw [dslope_same, dslope_same, dslope_same]
    have hfa := hf.differentiableAt (hΩ.mem_nhds h0)
    have hga := hg.differentiableAt (hΩ.mem_nhds h0)
    exact (hfa.hasDerivAt.add hga.hasDerivAt).deriv
  · rw [dslope_of_ne _ hz, dslope_of_ne _ hz, dslope_of_ne _ hz]
    simp only [slope_def_field, sub_zero]
    ring

lemma dslope_sub_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω) (z : ℂ) :
    dslope (fun w => f w - g w) 0 z = dslope f 0 z - dslope g 0 z := by
  by_cases hz : z = 0
  · subst hz
    rw [dslope_same, dslope_same, dslope_same]
    have hfa := hf.differentiableAt (hΩ.mem_nhds h0)
    have hga := hg.differentiableAt (hΩ.mem_nhds h0)
    exact (hfa.hasDerivAt.sub hga.hasDerivAt).deriv
  · rw [dslope_of_ne _ hz, dslope_of_ne _ hz, dslope_of_ne _ hz]
    simp only [slope_def_field, sub_zero]
    ring

lemma dslope_const_mul_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (c z : ℂ) :
    dslope (fun w => c * f w) 0 z = c * dslope f 0 z := by
  by_cases hz : z = 0
  · subst hz
    rw [dslope_same, dslope_same]
    have hfa := hf.differentiableAt (hΩ.mem_nhds h0)
    exact (hfa.hasDerivAt.const_mul c).deriv
  · rw [dslope_of_ne _ hz, dslope_of_ne _ hz]
    simp only [slope_def_field, sub_zero]
    ring

lemma iteratedDslope_add {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω) :
    ∀ k z, iteratedDslope (fun w => f w + g w) k z =
      iteratedDslope f k z + iteratedDslope g k z
  | 0, _ => rfl
  | k + 1, z => by
    change dslope (iteratedDslope (fun w => f w + g w) k) 0 z =
      dslope (iteratedDslope f k) 0 z + dslope (iteratedDslope g k) 0 z
    have hfun : iteratedDslope (fun w => f w + g w) k =
        fun w => iteratedDslope f k w + iteratedDslope g k w :=
      funext (iteratedDslope_add hΩ h0 hf hg k)
    rw [hfun]
    exact dslope_add_zero hΩ h0 (differentiableOn_iteratedDslope hΩ h0 hf k)
      (differentiableOn_iteratedDslope hΩ h0 hg k) z

lemma iteratedDslope_sub {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω) :
    ∀ k z, iteratedDslope (fun w => f w - g w) k z =
      iteratedDslope f k z - iteratedDslope g k z
  | 0, _ => rfl
  | k + 1, z => by
    change dslope (iteratedDslope (fun w => f w - g w) k) 0 z =
      dslope (iteratedDslope f k) 0 z - dslope (iteratedDslope g k) 0 z
    have hfun : iteratedDslope (fun w => f w - g w) k =
        fun w => iteratedDslope f k w - iteratedDslope g k w :=
      funext (iteratedDslope_sub hΩ h0 hf hg k)
    rw [hfun]
    exact dslope_sub_zero hΩ h0 (differentiableOn_iteratedDslope hΩ h0 hf k)
      (differentiableOn_iteratedDslope hΩ h0 hg k) z

lemma iteratedDslope_const_mul {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (c : ℂ) :
    ∀ k z, iteratedDslope (fun w => c * f w) k z = c * iteratedDslope f k z
  | 0, _ => rfl
  | k + 1, z => by
    change dslope (iteratedDslope (fun w => c * f w) k) 0 z = c * dslope (iteratedDslope f k) 0 z
    have hfun : iteratedDslope (fun w => c * f w) k = fun w => c * iteratedDslope f k w :=
      funext (iteratedDslope_const_mul hΩ h0 hf c k)
    rw [hfun]
    exact dslope_const_mul_zero hΩ h0 (differentiableOn_iteratedDslope hΩ h0 hf k) c z

lemma iteratedDslope_finset_sum {ι : Type*} {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) Ω) (k : ℕ) (z : ℂ) :
    iteratedDslope (fun w => ∑ i ∈ s, f i w) k z = ∑ i ∈ s, iteratedDslope (f i) k z := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    clear hf
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      change dslope (iteratedDslope (fun _ => (0 : ℂ)) k) 0 z = 0
      have h0fn : iteratedDslope (fun _ => (0 : ℂ)) k = fun _ => 0 := funext ih
      rw [h0fn]
      by_cases hz : z = 0
      · subst hz; rw [dslope_same]; exact deriv_const 0 0
      · rw [dslope_of_ne _ hz, slope_def_field]; simp
  | cons a s ha ih =>
    have hfa : DifferentiableOn ℂ (f a) Ω := hf a (Finset.mem_cons_self a s)
    have hfs : DifferentiableOn ℂ (fun w => ∑ i ∈ s, f i w) Ω :=
      DifferentiableOn.fun_sum fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hsum_eq : (fun w => ∑ i ∈ Finset.cons a s ha, f i w) =
        fun w => f a w + ∑ i ∈ s, f i w := by
      funext w; exact Finset.sum_cons ha
    rw [hsum_eq, iteratedDslope_add hΩ h0 hfa hfs k z, Finset.sum_cons,
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))]

lemma iteratedDslope_pow_eq : ∀ (k m : ℕ) (z : ℂ),
    iteratedDslope (fun w : ℂ => w ^ m) k z = if k ≤ m then z ^ (m - k) else 0
  | 0, m, z => by simp [iteratedDslope]
  | k + 1, m, z => by
    change dslope (iteratedDslope (fun w : ℂ => w ^ m) k) 0 z = _
    have hfun : iteratedDslope (fun w : ℂ => w ^ m) k =
        fun w => if k ≤ m then w ^ (m - k) else 0 := funext fun w => iteratedDslope_pow_eq k m w
    rw [hfun]
    by_cases hkm : k ≤ m
    · simp only [hkm, ↓reduceIte]
      rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
      · have hnot : ¬ (k + 1 ≤ k) := by omega
        simp only [Nat.sub_self, pow_zero, hnot, ↓reduceIte]
        by_cases hz : z = 0
        · subst hz; rw [dslope_same]; exact deriv_const 0 1
        · rw [dslope_of_ne _ hz, slope_def_field]; simp
      · have hle : k + 1 ≤ m := hlt
        simp only [hle, ↓reduceIte]
        have hpos : 1 ≤ m - k := by omega
        have hsub : m - k = (m - (k + 1)) + 1 := by omega
        by_cases hz : z = 0
        · subst hz
          rw [dslope_same, hsub]
          have hd : deriv (fun w : ℂ => w ^ (m - (k + 1) + 1)) 0 =
              ((m - (k + 1) + 1 : ℕ) : ℂ) * (0 : ℂ) ^ (m - (k + 1)) := by
            have := (hasDerivAt_pow (m - (k + 1) + 1) (0 : ℂ)).deriv
            simp [this]
          rw [hd]
          cases h : m - (k + 1) with
          | zero => simp
          | succ r => simp
        · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, hsub, zero_pow (Nat.succ_ne_zero _),
            sub_zero, pow_succ, mul_div_cancel_right₀ _ hz]
    · have hnot : ¬ (k + 1 ≤ m) := by omega
      simp only [hkm, hnot, ↓reduceIte]
      by_cases hz : z = 0
      · subst hz; rw [dslope_same]; exact deriv_const 0 0
      · rw [dslope_of_ne _ hz, slope_def_field]; simp

lemma iteratedDslope_poly_zero {n : ℕ} (c : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    iteratedDslope (fun w => ∑ j : Fin (n + 1), c j * w ^ j.val) k.val 0 = c k := by
  have hp : ∀ m : ℕ, DifferentiableOn ℂ (fun w : ℂ => w ^ m) univ := fun m => differentiableOn_id.pow m
  rw [iteratedDslope_finset_sum isOpen_univ (mem_univ 0) Finset.univ
    (fun j w => c j * w ^ j.val)
    (fun j _ => (differentiableOn_const (c j)).mul (hp j.val))]
  rw [Finset.sum_eq_single k]
  · rw [iteratedDslope_const_mul isOpen_univ (mem_univ 0) (hp k.val),
      iteratedDslope_pow_eq]
    simp
  · intro j _ hjk
    rw [iteratedDslope_const_mul isOpen_univ (mem_univ 0) (hp j.val),
      iteratedDslope_pow_eq]
    by_cases hle : k.val ≤ j.val
    · have hpos : 0 < j.val - k.val := by
        have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        omega
      simp [hle, zero_pow hpos.ne']
    · simp [hle]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- If `U` is holomorphic on an open neighborhood of `closedBall 0 R` (`R > 0`) and real-valued on
`[-R, R]`, then every `iteratedDslope U k` is real-valued on `[-R, R]`. -/
lemma iteratedDslope_real_im_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) {R : ℝ} (hR : 0 < R)
    (hsub : closedBall (0 : ℂ) R ⊆ Ω) {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U Ω)
    (hreal : ∀ x : ℝ, |x| ≤ R → (U x).im = 0) :
    ∀ (k : ℕ) (x : ℝ), |x| ≤ R → (iteratedDslope U k x).im = 0
  | 0, x, hx => hreal x hx
  | k + 1, x, hx => by
    have h0_mem : (0 : ℂ) ∈ Ω := hsub (mem_closedBall_self hR.le)
    have hih : ∀ y : ℝ, |y| ≤ R → (iteratedDslope U k y).im = 0 :=
      iteratedDslope_real_im_zero hΩ hR hsub hU hreal k
    have hdiff_k1 : DifferentiableOn ℂ (iteratedDslope U (k + 1)) Ω :=
      differentiableOn_iteratedDslope hΩ h0_mem hU (k + 1)
    by_cases hx0 : x = 0
    · subst hx0
      have hcont : ContinuousAt (fun y : ℝ => (iteratedDslope U (k + 1) (y : ℂ)).im) 0 := by
        have hc : ContinuousAt (iteratedDslope U (k + 1)) ((0 : ℝ) : ℂ) := by
          simpa using (hdiff_k1.differentiableAt (hΩ.mem_nhds h0_mem)).continuousAt
        have hre_cont : ContinuousAt (fun y : ℝ => (y : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
        exact Complex.continuous_im.continuousAt.comp (hc.comp hre_cont)
      have hseq : Tendsto (fun m : ℕ => R / (m + 1 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim := hcont.tendsto.comp hseq
      have hih0 : (iteratedDslope U k 0).im = 0 := by simpa using hih 0 (by simpa using hR.le)
      have hev : ∀ m : ℕ, (iteratedDslope U (k + 1) ((R / (m + 1 : ℝ) : ℝ) : ℂ)).im = 0 := by
        intro m
        have hm_pos : 0 < R / (m + 1 : ℝ) := div_pos hR (by positivity)
        have hm_le : |R / (m + 1 : ℝ)| ≤ R := by
          rw [abs_of_pos hm_pos, div_le_iff₀ (by positivity)]
          nlinarith
        have hne : ((R / (m + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
        change (dslope (iteratedDslope U k) 0 ((R / (m + 1 : ℝ) : ℝ) : ℂ)).im = 0
        rw [dslope_of_ne _ hne, slope_def_field, sub_zero, Complex.div_ofReal_im, Complex.sub_im,
          hih _ hm_le, hih0, sub_self, zero_div]
      simp only [Function.comp_def, hev] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
      have hih0 : (iteratedDslope U k 0).im = 0 := by simpa using hih 0 (by simpa using hR.le)
      change (dslope (iteratedDslope U k) 0 (x : ℂ)).im = 0
      rw [dslope_of_ne _ hne, slope_def_field, sub_zero, Complex.div_ofReal_im, Complex.sub_im,
        hih x hx, hih0, sub_self, zero_div]

/-- Cauchy derivative estimate on concentric closed balls for scalar holomorphic `f : ℂ → ℂ`. -/
lemma norm_deriv_le_of_closedBall {Ω : Set ℂ} (hΩ : IsOpen Ω) {R₁ R₂ B : ℝ}
    (_hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ < R₂) (_hB : 0 ≤ B)
    (hsub : closedBall (0 : ℂ) R₂ ⊆ Ω)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hbd : ∀ w ∈ closedBall (0 : ℂ) R₂, ‖f w‖ ≤ B) :
    ∀ z ∈ closedBall (0 : ℂ) R₁, ‖deriv f z‖ ≤ B / (R₂ - R₁) := by
  intro z hz
  have hr_pos : 0 < R₂ - R₁ := by linarith
  have hcb : closedBall z (R₂ - R₁) ⊆ closedBall (0 : ℂ) R₂ := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ (R₂ - R₁) + R₁ := add_le_add hw hz
      _ = R₂ := by ring
  have hcderiv : Complex.cderiv (R₂ - R₁) f z = deriv f z :=
    Complex.cderiv_eq_deriv hΩ hf hr_pos (hcb.trans hsub)
  rw [← hcderiv]
  exact Complex.norm_cderiv_le hr_pos fun w hw => hbd w (hcb (sphere_subset_closedBall hw))

/-- Cauchy derivative estimate for the degree-`q` Taylor remainder `[U]_q` on `closedBall 0 T`
when `T + 1 ≤ R`. -/
lemma norm_deriv_taylorRemZero_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {R M T : ℝ}
    (hR : 0 < R) (hT : 0 ≤ T) (hTR : T + 1 ≤ R)
    (hsub : closedBall (0 : ℂ) R ⊆ Ω)
    {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U Ω)
    (hM : ∀ w ∈ closedBall (0 : ℂ) R, ‖U w‖ ≤ M) (q : ℕ) :
    ∀ z ∈ closedBall (0 : ℂ) T,
      ‖deriv (taylorRemZero U q) z‖ ≤ M * (2 / R) ^ (q + 1) * (T + 1) ^ (q + 1) := by
  have h0_mem : (0 : ℂ) ∈ Ω := hsub (mem_closedBall_self hR.le)
  have hM0 : 0 ≤ M := (norm_nonneg (U 0)).trans (hM 0 (mem_closedBall_self hR.le))
  have hdiff : DifferentiableOn ℂ (taylorRemZero U q) Ω :=
    differentiableOn_taylorRemZero hΩ h0_mem hU q
  have hbd : ∀ w ∈ closedBall (0 : ℂ) (T + 1),
      ‖taylorRemZero U q w‖ ≤ M * (2 / R) ^ (q + 1) * (T + 1) ^ (q + 1) := by
    intro w hw
    have hwR : w ∈ closedBall (0 : ℂ) R := closedBall_subset_closedBall hTR hw
    have h1 := norm_taylorRemZero_le_of_closedBall hΩ hR hsub hU hM q hwR
    have hwn : ‖w‖ ≤ T + 1 := mem_closedBall_zero_iff.mp hw
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg w) hwn _) (by positivity))
  intro z hz
  have h1 := norm_deriv_le_of_closedBall hΩ hT (by linarith : T < T + 1) (by positivity)
    ((closedBall_subset_closedBall hTR).trans hsub) hdiff hbd z hz
  simpa using h1

/-! ## 2. Uniform Univariate & Curved-Bivariate Node Inversion (`R20` L114, L126) -/

/-- Uniform invertibility and entrywise inverse bound for a converging sequence of invertible
matrices over any `Fintype` index set `ι`. -/
lemma matrix_inv_uniform_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A_lim : Matrix ι ι ℝ} (hdet : A_lim.det ≠ 0)
    (A : ℕ → Matrix ι ι ℝ) (hlim : ∀ i j, Tendsto (fun N => A N i j) atTop (𝓝 (A_lim i j))) :
    ∃ C > 0, ∀ᶠ N in atTop,
      IsUnit (A N).det ∧
      ∀ (x : ι → ℝ) (B : ℝ), 0 ≤ B →
        (∀ i, |(A N).mulVec x i| ≤ B) → ∀ j, |x j| ≤ C * B := by
  have hA_tend : Tendsto A atTop (𝓝 A_lim) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hlim i j
  have hdet_tend : Tendsto (fun N => (A N).det) atTop (𝓝 A_lim.det) :=
    (continuous_id.matrix_det.tendsto A_lim).comp hA_tend
  have hadj_tend : Tendsto (fun N => (A N).adjugate) atTop (𝓝 A_lim.adjugate) :=
    (continuous_id.matrix_adjugate.tendsto A_lim).comp hA_tend
  have hdet_ev : ∀ᶠ N in atTop, |A_lim.det| / 2 ≤ |(A N).det| := by
    have hpos : 0 < |A_lim.det| / 2 := by positivity
    filter_upwards [Metric.tendsto_nhds.mp hdet_tend (|A_lim.det| / 2) hpos] with N hN
    rw [Real.dist_eq] at hN
    have htri := abs_sub_abs_le_abs_sub A_lim.det (A N).det
    rw [abs_sub_comm] at htri
    linarith
  have hadj_ev : ∀ᶠ N in atTop, ∀ j i, |(A N).adjugate j i| ≤ |(A_lim.adjugate j i)| + 1 := by
    have h1 : ∀ j i, ∀ᶠ N in atTop, |(A N).adjugate j i| ≤ |(A_lim.adjugate j i)| + 1 := by
      intro j i
      have hji : Tendsto (fun N => (A N).adjugate j i) atTop (𝓝 (A_lim.adjugate j i)) :=
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hadj_tend j)) i
      filter_upwards [Metric.tendsto_nhds.mp hji 1 zero_lt_one] with N hN
      rw [Real.dist_eq] at hN
      have htri := abs_sub_abs_le_abs_sub ((A N).adjugate j i) (A_lim.adjugate j i)
      linarith
    exact Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun i => h1 j i
  set M_adj : ℝ := ∑ j : ι, ∑ i : ι, (|A_lim.adjugate j i| + 1)
  have hM_nn : 0 ≤ M_adj := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => by positivity
  let C : ℝ := (2 / |A_lim.det|) * (M_adj + 1)
  have hC_pos : 0 < C := mul_pos (div_pos (by norm_num) (abs_pos.mpr hdet)) (by linarith)
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hdet_ev, hadj_ev] with N hdetN hadjN
  have hdet_ne : (A N).det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdetN; linarith [abs_pos.mpr hdet]
  have hunit : IsUnit (A N).det := isUnit_iff_ne_zero.mpr hdet_ne
  refine ⟨hunit, fun x B hB hAx j => ?_⟩
  have hx_eq : x = (A N)⁻¹.mulVec ((A N).mulVec x) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  rw [hx_eq]
  have hinv : (A N)⁻¹ = ((A N).det)⁻¹ • (A N).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv, Matrix.mulVec, dotProduct]
  have hrow_sum : ∑ i : ι, |(A N).adjugate j i| ≤ M_adj := by
    have h1 : ∑ i : ι, |(A N).adjugate j i| ≤ ∑ i : ι, (|A_lim.adjugate j i| + 1) :=
      Finset.sum_le_sum fun i _ => hadjN j i
    exact h1.trans (Finset.single_le_sum (f := fun j' => ∑ i : ι, (|A_lim.adjugate j' i| + 1))
      (fun j' _ => Finset.sum_nonneg fun i _ => by positivity) (Finset.mem_univ j))
  have hinv_le : |((A N).det)⁻¹| ≤ 2 / |A_lim.det| := by
    rw [abs_inv, ← one_div, div_le_div_iff₀ (abs_pos.mpr hdet_ne) (abs_pos.mpr hdet)]
    linarith
  calc |∑ i : ι, (((A N).det)⁻¹ • (A N).adjugate) j i * (A N).mulVec x i|
      ≤ ∑ i : ι, |(((A N).det)⁻¹ • (A N).adjugate) j i * (A N).mulVec x i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |((A N).det)⁻¹| * |(A N).adjugate j i| * |(A N).mulVec x i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Matrix.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    _ ≤ ∑ i : ι, (2 / |A_lim.det|) * |(A N).adjugate j i| * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul ?_ (hAx i) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
    _ = (2 / |A_lim.det|) * (∑ i : ι, |(A N).adjugate j i|) * B := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (2 / |A_lim.det|) * (M_adj + 1) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = C * B := rfl

/-- Uniform univariate Vandermonde inversion for converging pairwise distinct nodes (`R20` L126, L131). -/
theorem vandermonde_inv_uniform_bound {n : ℕ} {a_lim : Fin (n + 1) → ℝ}
    (ha_inj : Function.Injective a_lim)
    (a : ℕ → Fin (n + 1) → ℝ) (ha_lim : ∀ i, Tendsto (fun N => a N i) atTop (𝓝 (a_lim i))) :
    ∃ C > 0, ∀ᶠ N in atTop,
      ∀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ i : Fin (n + 1), |∑ k : Fin (n + 1), c k * (a N i) ^ k.val| ≤ B) →
        ∀ k : Fin (n + 1), |c k| ≤ C * B := by
  have hdet : (Matrix.vandermonde a_lim).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr ha_inj
  have hlim : ∀ i k : Fin (n + 1),
      Tendsto (fun N => Matrix.vandermonde (a N) i k) atTop (𝓝 (Matrix.vandermonde a_lim i k)) := by
    intro i k
    simpa [Matrix.vandermonde_apply] using (ha_lim i).pow k.val
  obtain ⟨C, hC, hev⟩ := matrix_inv_uniform_bound hdet (fun N => Matrix.vandermonde (a N)) hlim
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with N hN c B hB hbd k
  refine hN.2 c B hB (fun i => ?_) k
  have heq : (Matrix.vandermonde (a N)).mulVec c i = ∑ j : Fin (n + 1), c j * (a N i) ^ j.val := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [heq]; exact hbd i

/-- Evaluation matrix on `Fin (n + 1) × Fin (n + 1)` for curved bivariate nodes `y i j`. -/
def curvedBivariateMat (n : ℕ) (y : Fin (n + 1) → Fin (n + 1) → ℝ × ℝ) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℝ :=
  fun p q => (y p.1 p.2).1 ^ q.1.val * (y p.1 p.2).2 ^ q.2.val

/-- **Uniform curved-grid bivariate interpolation (`R20` L114):**
For curved nodes `y N i j → (t_lim j, s_lim i)` with `t_lim`, `s_lim` injective, eventually there
exists a unique bivariate polynomial `S` of coordinate degrees `≤ n` interpolating `f i j` at
`y N i j`, with uniform coefficient bound `|S k l| ≤ C * B` whenever `|f i j| ≤ B`. -/
theorem bivariate_curved_interp_uniform {n : ℕ}
    {s_lim t_lim : Fin (n + 1) → ℝ}
    (hs_inj : Function.Injective s_lim) (ht_inj : Function.Injective t_lim)
    (y : ℕ → Fin (n + 1) → Fin (n + 1) → ℝ × ℝ)
    (hy_lim : ∀ i j, Tendsto (fun N => y N i j) atTop (𝓝 (t_lim j, s_lim i))) :
    ∃ C > 0, ∀ᶠ N in atTop,
      IsUnit (curvedBivariateMat n (y N)).det ∧
      ∀ (f : Fin (n + 1) → Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ i j, |f i j| ≤ B) →
        ∃! S : Fin (n + 1) → Fin (n + 1) → ℝ,
          (∀ i j, bivariateEval n S (y N i j) = f i j) ∧
          (∀ k l, |S k l| ≤ C * B) := by
  let y_lim : Fin (n + 1) → Fin (n + 1) → ℝ × ℝ := fun i j => (t_lim j, s_lim i)
  have hdet_lim : (curvedBivariateMat n y_lim).det ≠ 0 := by
    intro hzero
    have hnot : ¬ Function.Injective (curvedBivariateMat n y_lim).mulVec := by
      intro hinj
      exact ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hzero
    apply hnot
    intro v₁ v₂ hEq
    have h0 : ∀ i j : Fin (n + 1),
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          (v₁ (k, l) - v₂ (k, l)) * (t_lim j) ^ k.val * (s_lim i) ^ l.val = 0 := by
      intro i j
      have hij := congrFun hEq (i, j)
      have hexp : ∀ v : Fin (n + 1) × Fin (n + 1) → ℝ,
          (curvedBivariateMat n y_lim).mulVec v (i, j) =
            ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), v (k, l) * (t_lim j) ^ k.val * (s_lim i) ^ l.val := by
        intro v
        simp only [Matrix.mulVec, dotProduct, curvedBivariateMat, y_lim, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [hexp v₁, hexp v₂] at hij
      have hsub : ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            (v₁ (k, l) - v₂ (k, l)) * (t_lim j) ^ k.val * (s_lim i) ^ l.val =
          (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), v₁ (k, l) * (t_lim j) ^ k.val * (s_lim i) ^ l.val) -
          (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), v₂ (k, l) * (t_lim j) ^ k.val * (s_lim i) ^ l.val) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsub, hij, sub_self]
    have huniq := existsUnique_bivariate_interpolant n t_lim s_lim (fun _ _ => 0) ht_inj hs_inj
    have hEq0 : (fun k l => v₁ (k, l) - v₂ (k, l)) = (fun _ _ => (0 : ℝ)) :=
      huniq.unique h0 (fun _ _ => by simp)
    funext ⟨k, l⟩
    exact sub_eq_zero.mp (congrFun (congrFun hEq0 k) l)
  have hlim_mat : ∀ p q : Fin (n + 1) × Fin (n + 1),
      Tendsto (fun N => curvedBivariateMat n (y N) p q) atTop
        (𝓝 (curvedBivariateMat n y_lim p q)) := by
    intro ⟨i, j⟩ ⟨k, l⟩
    have h1 := ((continuous_fst.continuousAt.tendsto.comp (hy_lim i j)).pow k.val)
    have h2 := ((continuous_snd.continuousAt.tendsto.comp (hy_lim i j)).pow l.val)
    simpa [curvedBivariateMat, y_lim] using h1.mul h2
  obtain ⟨C, hC, hev⟩ := matrix_inv_uniform_bound hdet_lim (fun N => curvedBivariateMat n (y N)) hlim_mat
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with N ⟨hunit, hbd_inv⟩
  refine ⟨hunit, fun f B hB hfB => ?_⟩
  let A := curvedBivariateMat n (y N)
  let fvec : Fin (n + 1) × Fin (n + 1) → ℝ := fun p => f p.1 p.2
  let svec : Fin (n + 1) × Fin (n + 1) → ℝ := A⁻¹.mulVec fvec
  let S₀ : Fin (n + 1) → Fin (n + 1) → ℝ := fun k l => svec (k, l)
  have hmulVec_eq : ∀ (S : Fin (n + 1) → Fin (n + 1) → ℝ) (i j : Fin (n + 1)),
      A.mulVec (fun q => S q.1 q.2) (i, j) = bivariateEval n S (y N i j) := by
    intro S i j
    simp only [Matrix.mulVec, dotProduct, A, curvedBivariateMat, bivariateEval, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hS₀_interp : ∀ i j, bivariateEval n S₀ (y N i j) = f i j := by
    intro i j
    rw [← hmulVec_eq]
    have h1 : A.mulVec svec = fvec := by
      dsimp [svec]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
    exact congrFun h1 (i, j)
  have hS₀_bd : ∀ k l, |S₀ k l| ≤ C * B := fun k l =>
    hbd_inv svec B hB (fun ⟨i, j⟩ => by
      change |A.mulVec (fun q => S₀ q.1 q.2) (i, j)| ≤ B
      rw [hmulVec_eq, hS₀_interp]; exact hfB i j) (k, l)
  refine ⟨S₀, ⟨hS₀_interp, hS₀_bd⟩, fun S ⟨hS_int, _⟩ => ?_⟩
  have hEq_vec : A.mulVec (fun q => S q.1 q.2) = A.mulVec svec := by
    funext ⟨i, j⟩
    rw [hmulVec_eq, hS_int]
    change f i j = A.mulVec (fun q => S₀ q.1 q.2) (i, j)
    rw [hmulVec_eq, hS₀_interp]
  have hvec : (fun q => S q.1 q.2) = svec := by
    have := congrArg A⁻¹.mulVec hEq_vec
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit] using this
  funext k l
  exact congrFun hvec (k, l)

end SmallParameterStandardMap.R22.Step5
