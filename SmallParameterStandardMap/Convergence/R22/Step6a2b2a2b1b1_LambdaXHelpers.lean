module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2b1a_XArmSubseq

@[expose] public section

/-!
# R22 Step 6a2b2a2b1b1: Analytic & Chain Helpers for `λ_X` Assembly

Modular helper library for `Step6a2b2a2b1b2_LambdaXAssembly`:
1. `holo_arm_eq_on_ball`: identity-theorem uniqueness for two holomorphic arms satisfying the same
   one-step `centeredSectionLiftStep` recursion and matching at `J_start`.
2. `taylorRemZero_sub_add3`, `norm_taylorRemZero_scale_le`, `norm_taylorRemZero_of_openBox_bound`:
   linearity, Schwarz rescaling bound `O(s^(q-1))`, and `openBox` remainder bound for `taylorRemZero`.
3. `eucCompC_on_openBox_of_real_lb`: constructs uniform strip width `r_X > 0` and bounds
   `eucCompC ∘ V` on `openBox R r_X` from a real-axis lower bound and uniform `C^1` bounds.
4. `norm2C_fderiv_le_of_ball`: coordinate-wise Cauchy bound on `norm2C (fderiv ℂ Φ ζ₀ v)` for
   holomorphic `Φ : ℂ × ℂ → ℂ × ℂ` on `ball 0 R_in`.
5. `terminal_psi_fderiv_chain`: exact `blockCompCLM` chain relation for `fderiv ℂ (Ψ 0) ζ₀` across
   `K_fix` terminal steps.
6. `deep_steps_blockCompCLM_data`: holomorphicity, `det = 1`, velocity transport, and uniform
   norm bound for `blockCompCLM` across finitely many deep steps (`[s_sh, s_last]`).
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Universal Holomorphic Arm Matching -/

/-- Two holomorphic arms `u₁, u₂ : ℤ → ℂ → ℂ × ℂ` on `ball 0 R` that vanish at `0`, agree at
`J_start`, and satisfy `u (i + 1) w = centeredSectionLiftStep F k (orb i) (u i w)` on
`[min J_start J_end, max J_start J_end]` agree everywhere on `ball 0 R` for every date in that
interval (using local injectivity of `centeredSectionLiftStep` near `0` when stepping backward). -/
lemma holo_arm_eq_on_ball {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {J_start J_end : ℤ} {R : ℝ} (hR : 0 < R)
    {u₁ u₂ : ℤ → ℂ → ℂ × ℂ}
    (hdiff₁ : ∀ t ∈ Set.Icc (min J_start J_end) (max J_start J_end), DifferentiableOn ℂ (u₁ t) (ball (0 : ℂ) R))
    (hdiff₂ : ∀ t ∈ Set.Icc (min J_start J_end) (max J_start J_end), DifferentiableOn ℂ (u₂ t) (ball (0 : ℂ) R))
    (hzero₁ : ∀ t ∈ Set.Icc (min J_start J_end) (max J_start J_end), u₁ t 0 = (0, 0))
    (hzero₂ : ∀ t ∈ Set.Icc (min J_start J_end) (max J_start J_end), u₂ t 0 = (0, 0))
    (hstart : ∀ w ∈ ball (0 : ℂ) R, u₁ J_start w = u₂ J_start w)
    (hstep₁ : ∀ i : ℤ, min J_start J_end ≤ i → i < max J_start J_end → ∀ w ∈ ball (0 : ℂ) R,
      u₁ (i + 1) w = centeredSectionLiftStep F k (orb i) (u₁ i w))
    (hstep₂ : ∀ i : ℤ, min J_start J_end ≤ i → i < max J_start J_end → ∀ w ∈ ball (0 : ℂ) R,
      u₂ (i + 1) w = centeredSectionLiftStep F k (orb i) (u₂ i w))
    (hinj : ∀ i : ℤ, min J_start J_end ≤ i → i < max J_start J_end →
      ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ, ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 →
        ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
        centeredSectionLiftStep F k (orb i) ζ₁ = centeredSectionLiftStep F k (orb i) ζ₂ → ζ₁ = ζ₂) :
    ∀ t ∈ Set.Icc (min J_start J_end) (max J_start J_end), ∀ w ∈ ball (0 : ℂ) R, u₁ t w = u₂ t w := by
  rcases le_total J_start J_end with hle | hle
  · have hind : ∀ m : ℕ, J_start + (m : ℤ) ≤ J_end → ∀ w ∈ ball (0 : ℂ) R,
        u₁ (J_start + (m : ℤ)) w = u₂ (J_start + (m : ℤ)) w := fun m => by
      induction m with
      | zero => intro _ w hw; simpa using hstart w hw
      | succ m ih =>
        intro hm w hw
        have h1 := hstep₁ (J_start + (m : ℤ)) (by omega) (by omega) w hw
        have h2 := hstep₂ (J_start + (m : ℤ)) (by omega) (by omega) w hw
        rw [show J_start + ((m + 1 : ℕ) : ℤ) = J_start + (m : ℤ) + 1 by push_cast; ring,
          h1, h2, ih (by omega) w hw]
    intro t ht w hw; simp only [Set.mem_Icc, min_eq_left hle, max_eq_right hle] at ht
    have h := hind (t - J_start).toNat (by omega) w hw
    rwa [show J_start + ((t - J_start).toNat : ℤ) = t by omega] at h
  · have hind : ∀ m : ℕ, J_end ≤ J_start - (m : ℤ) → ∀ w ∈ ball (0 : ℂ) R,
        u₁ (J_start - (m : ℤ)) w = u₂ (J_start - (m : ℤ)) w := fun m => by
      induction m with
      | zero => intro _ w hw; simpa using hstart w hw
      | succ m ih =>
        intro hm
        set i : ℤ := J_start - ((m + 1 : ℕ) : ℤ)
        have hi_mem : i ∈ Set.Icc (min J_start J_end) (max J_start J_end) := by
          simp only [Set.mem_Icc, min_eq_right hle, max_eq_left hle, i]; omega
        have hi1 : i + 1 = J_start - (m : ℤ) := by dsimp only [i]; push_cast; ring
        obtain ⟨r₂, hr₂, hinj_i⟩ := hinj i (by simp only [min_eq_right hle, i]; omega) (by simp only [max_eq_left hle, i]; omega)
        have h0_in : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
        have hc₁ : ContinuousAt (u₁ i) 0 := ((hdiff₁ i hi_mem).continuousOn).continuousAt (isOpen_ball.mem_nhds h0_in)
        have hc₂ : ContinuousAt (u₂ i) 0 := ((hdiff₂ i hi_mem).continuousOn).continuousAt (isOpen_ball.mem_nhds h0_in)
        have hU_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r₂ ^ 2 } :=
          isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
        have hU_nhds : { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r₂ ^ 2 } ∈ 𝓝 ((0 : ℂ), (0 : ℂ)) :=
          hU_open.mem_nhds (by simp [sq_pos_of_pos hr₂])
        have hev_eq : u₁ i =ᶠ[𝓝 (0 : ℂ)] u₂ i := by
          filter_upwards [isOpen_ball.mem_nhds h0_in, hc₁.eventually ((hzero₁ i hi_mem).symm ▸ hU_nhds),
            hc₂.eventually ((hzero₂ i hi_mem).symm ▸ hU_nhds)] with w hw h1in h2in
          have hst1 := hstep₁ i (by simp only [min_eq_right hle, i]; omega) (by simp only [max_eq_left hle, i]; omega) w hw
          have hst2 := hstep₂ i (by simp only [min_eq_right hle, i]; omega) (by simp only [max_eq_left hle, i]; omega) w hw
          have hnext : u₁ (i + 1) w = u₂ (i + 1) w := by rw [hi1]; exact ih (by omega) w hw
          exact hinj_i (u₁ i w) (u₂ i w) h1in h2in (by rw [← hst1, ← hst2, hnext])
        have ha₁ : AnalyticOnNhd ℂ (u₁ i) (ball (0 : ℂ) R) := (hdiff₁ i hi_mem).analyticOnNhd isOpen_ball
        have ha₂ : AnalyticOnNhd ℂ (u₂ i) (ball (0 : ℂ) R) := (hdiff₂ i hi_mem).analyticOnNhd isOpen_ball
        exact fun w hw => ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂ (convex_ball (0 : ℂ) R).isPreconnected h0_in hev_eq hw
    intro t ht w hw; simp only [Set.mem_Icc, min_eq_right hle, max_eq_left hle] at ht
    have h := hind (J_start - t).toNat (by omega) w hw
    rwa [show J_start - ((J_start - t).toNat : ℤ) = t by omega] at h

/-! ## 2. `taylorRemZero` Linearity, Rescaling & `openBox` Bounds -/

lemma taylorRemZero_sub_add3 {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f g₁ g₂ g₃ : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hg₁ : DifferentiableOn ℂ g₁ Ω)
    (hg₂ : DifferentiableOn ℂ g₂ Ω) (hg₃ : DifferentiableOn ℂ g₃ Ω) (q : ℕ) (z : ℂ) :
    taylorRemZero (fun w => f w - (g₁ w + g₂ w + g₃ w)) q z =
      taylorRemZero f q z - (taylorRemZero g₁ q z + taylorRemZero g₂ q z + taylorRemZero g₃ q z) := by
  have hg12 : DifferentiableOn ℂ (fun w => g₁ w + g₂ w) Ω := hg₁.add hg₂
  have hg123 : DifferentiableOn ℂ (fun w => g₁ w + g₂ w + g₃ w) Ω := hg12.add hg₃
  unfold taylorRemZero taylorPolyZero
  simp_rw [iteratedDslope_sub hΩ h0 hf hg123, iteratedDslope_add hΩ h0 hg12 hg₃,
    iteratedDslope_add hΩ h0 hg₁ hg₂, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private lemma norm2C_le_sqrt2_norm (z : ℂ × ℂ) : norm2C z ≤ Real.sqrt 2 * ‖z‖ := by
  have h1 : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have h2 : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
  unfold norm2C
  calc Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ≤ Real.sqrt (‖z‖ ^ 2 + ‖z‖ ^ 2) := Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2))
    _ = Real.sqrt (2 * ‖z‖ ^ 2) := by ring_nf
    _ = Real.sqrt 2 * ‖z‖ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg z)]

private lemma iteratedDslope_comp_const_mul {f : ℂ → ℂ} {s : ℂ} {R : ℝ}
    (hR : 0 < R) (hs : s ≠ 0) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) :
    ∀ (k : ℕ) (w : ℂ), ‖s * w‖ < R → iteratedDslope (fun z => f (s * z)) k w = s ^ k * iteratedDslope f k (s * w) := by
  intro k; induction k with
  | zero => intro w _; simp [iteratedDslope]
  | succ k ih =>
    intro w hw
    have hdiff_k : DifferentiableOn ℂ (iteratedDslope f k) (ball (0 : ℂ) R) :=
      differentiableOn_iteratedDslope isOpen_ball (mem_ball_self hR) hf k
    have hrew : iteratedDslope (fun u => f (s * u)) k =ᶠ[𝓝 w] fun z => s ^ k * iteratedDslope f k (s * z) := by
      have hopen : IsOpen { z : ℂ | ‖s * z‖ < R } := isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_id)) continuous_const
      exact Filter.eventually_of_mem (hopen.mem_nhds hw) fun z hz => ih z hz
    change dslope (iteratedDslope (fun u => f (s * u)) k) 0 w = s ^ (k + 1) * dslope (iteratedDslope f k) 0 (s * w)
    by_cases hw0 : w = 0
    · subst hw0
      rw [dslope_same, mul_zero, dslope_same, hrew.deriv_eq]
      have hda : DifferentiableAt ℂ (iteratedDslope f k) 0 := hdiff_k.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))
      have hlin : HasDerivAt (fun z : ℂ => s * z) s 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul s
      have hcomp : HasDerivAt (fun z : ℂ => iteratedDslope f k (s * z)) (deriv (iteratedDslope f k) 0 * s) 0 :=
        (by simpa using hda.hasDerivAt : HasDerivAt (iteratedDslope f k) (deriv (iteratedDslope f k) 0) (s * 0)).comp (0 : ℂ) hlin
      rw [deriv_const_mul_field']; dsimp only; rw [hcomp.deriv, pow_succ]; ring
    · have hsw : s * w ≠ 0 := mul_ne_zero hs hw0
      rw [dslope_of_ne _ hw0, dslope_of_ne _ hsw, slope_def_field, slope_def_field,
        ih w hw, ih 0 (by simpa using hR)]
      simp only [mul_zero, sub_zero, pow_succ]
      field_simp [hs, hw0]

/-- Schwarz-style scaling bound for `taylorRemZero` of `w ↦ s⁻² * f (s * w)`. -/
lemma norm_taylorRemZero_scale_le {f : ℂ → ℂ} {M s R : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hM : 0 ≤ M) (hs_pos : 0 < s) (_hR : 1 ≤ R) (hsR : s * R ≤ 1)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 2))
    (hrem_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖taylorRemZero f q z‖ ≤ M) :
    let g : ℂ → ℂ := fun w => ((s ^ 2 : ℝ)⁻¹ : ℂ) * f ((s : ℂ) * w)
    (∀ w : ℂ, taylorRemZero g q w = ((s ^ 2 : ℝ)⁻¹ : ℂ) * taylorRemZero f q ((s : ℂ) * w)) ∧
    (∀ w ∈ closedBall (0 : ℂ) R, ‖taylorRemZero g q w‖ ≤ M * (2 * R) ^ (q + 1) * s ^ (q - 1)) := by
  intro g
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hsc : ∀ w : ℂ, taylorRemZero g q w = ((s ^ 2 : ℝ)⁻¹ : ℂ) * taylorRemZero f q ((s : ℂ) * w) := fun w => by
    unfold taylorRemZero taylorPolyZero
    have hcoeff : ∀ k : ℕ, iteratedDslope g k 0 = ((s ^ 2 : ℝ)⁻¹ : ℂ) * ((s : ℂ) ^ k * iteratedDslope f k 0) := fun k => by
      have h1 : iteratedDslope g k 0 = ((s ^ 2 : ℝ)⁻¹ : ℂ) * iteratedDslope (fun z => f ((s : ℂ) * z)) k 0 := by
        have hopen : IsOpen (ball (0 : ℂ) (2 / s)) := isOpen_ball
        have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (2 / s) := mem_ball_self (by positivity)
        have hcomp : DifferentiableOn ℂ (fun z => f ((s : ℂ) * z)) (ball (0 : ℂ) (2 / s)) :=
          hf.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz => by
            rw [mem_ball, dist_zero_right] at hz ⊢
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
            exact (mul_lt_mul_of_pos_left hz hs_pos).trans_eq (mul_div_cancel₀ 2 hs_pos.ne')
        exact iteratedDslope_const_mul hopen h0 hcomp ((s ^ 2 : ℝ)⁻¹ : ℂ) k 0
      rw [h1, iteratedDslope_comp_const_mul zero_lt_two hs_ne hf k 0 (by simp), mul_zero]
    simp_rw [hcoeff]
    dsimp only [g]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← mul_sub]
    congr 2; refine Finset.sum_congr rfl fun k _ => ?_; rw [mul_pow]; ring
  refine ⟨hsc, fun w hw => ?_⟩
  rw [hsc w, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s)]
  have hrem_diff : DifferentiableOn ℂ (taylorRemZero f q) (ball (0 : ℂ) 2) :=
    differentiableOn_taylorRemZero isOpen_ball (mem_ball_self zero_lt_two) hf q
  have hrem_idem : ∀ z : ℂ, taylorRemZero (taylorRemZero f q) q z = taylorRemZero f q z := fun z => by
    have hvan : ∀ k ∈ Finset.range (q + 1), iteratedDslope (taylorRemZero f q) k 0 = 0 := fun k hk => by
      unfold taylorRemZero taylorPolyZero
      have hpoly_d : DifferentiableOn ℂ (fun u => ∑ j ∈ Finset.range (q + 1), iteratedDslope f j 0 * u ^ j) (ball (0 : ℂ) 2) :=
        DifferentiableOn.fun_sum fun j _ => (differentiableOn_const _).mul (differentiableOn_id.pow j)
      rw [iteratedDslope_sub isOpen_ball (mem_ball_self zero_lt_two) hf hpoly_d k 0]
      have hfin : (fun u : ℂ => ∑ j ∈ Finset.range (q + 1), iteratedDslope f j 0 * u ^ j) =
          fun u => ∑ j : Fin (q + 1), iteratedDslope f j.val 0 * u ^ j.val :=
        funext fun u => (Fin.sum_univ_eq_sum_range (fun j => iteratedDslope f j 0 * u ^ j) (q + 1)).symm
      rw [hfin, iteratedDslope_poly_zero (fun j : Fin (q + 1) => iteratedDslope f j.val 0) ⟨k, Finset.mem_range.mp hk⟩, sub_self]
    change taylorRemZero f q z - ∑ k ∈ Finset.range (q + 1), iteratedDslope (taylorRemZero f q) k 0 * z ^ k = taylorRemZero f q z
    rw [Finset.sum_eq_zero fun k hk => by rw [hvan k hk, zero_mul], sub_zero]
  have hsw_mem : (s : ℂ) * w ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    exact (mul_le_mul_of_nonneg_left hw hs_pos.le).trans hsR
  have hbd := norm_taylorRemZero_le_of_closedBall isOpen_ball zero_lt_one
    (closedBall_subset_ball one_lt_two) hrem_diff hrem_bd q hsw_mem
  rw [hrem_idem, div_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le] at hbd
  have hw_le : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw
  have hpow : (s * ‖w‖) ^ (q + 1) ≤ (s * R) ^ (q + 1) := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hw_le hs_pos.le) _
  calc (s ^ 2)⁻¹ * ‖taylorRemZero f q ((s : ℂ) * w)‖
      ≤ (s ^ 2)⁻¹ * (M * 2 ^ (q + 1) * (s * R) ^ (q + 1)) :=
        mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (by positivity)
    _ = M * (2 * R) ^ (q + 1) * ((s ^ 2)⁻¹ * s ^ (q + 1)) := by rw [mul_pow, mul_pow]; ring
    _ = M * (2 * R) ^ (q + 1) * s ^ (q - 1) := by
        congr 1; rw [show q + 1 = 2 + (q - 1) by omega, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs_pos.ne'), one_mul]

/-- Uniform `openBox R (r / 2)` bound on `taylorRemZero U q` from a bound on `openBox R r`. -/
lemma norm_taylorRemZero_of_openBox_bound {U : ℂ → ℂ} {R r M : ℝ} {q : ℕ}
    (hR : 1 ≤ R) (hr : 0 < r) (hr1 : r ≤ 1) (hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ U (openBox R r))
    (hbd : ∀ w ∈ openBox R r, ‖U w‖ ≤ M) :
    ∀ w ∈ openBox R (r / 2),
      ‖taylorRemZero U q w‖ ≤ M * (1 + ((q + 1 : ℕ) : ℝ) * (4 / r) ^ q * (R + 1) ^ q) := fun w hw => by
  have hball_sub : closedBall (0 : ℂ) (r / 2) ⊆ openBox R r := fun z hz => by
    have hle : ‖z‖ ≤ r / 2 := by simpa [mem_closedBall, dist_zero_right] using hz
    exact ⟨(Complex.abs_re_le_norm z).trans_lt (by linarith), (Complex.abs_im_le_norm z).trans_lt (by linarith)⟩
  have hopen_sub : openBox R (r / 2) ⊆ openBox R r := fun z hz => ⟨lt_trans hz.1 (by linarith), lt_trans hz.2 (by linarith)⟩
  have hw_norm : ‖w‖ ≤ R + 1 := (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith [hw.1, hw.2])
  have h4r_ge1 : (1 : ℝ) ≤ 4 / r := by rw [one_le_div hr]; linarith
  have hR1_ge1 : (1 : ℝ) ≤ R + 1 := by linarith
  have hcoeff : ∀ k ≤ q, ‖iteratedDslope U k 0‖ ≤ M * (4 / r) ^ q := fun k hk => by
    have hc := norm_iteratedDslope_le_of_closedBall (isOpen_openBox R r) (half_pos hr) hball_sub hdiff
      (fun z hz => hbd z (hball_sub hz)) k 0 (mem_closedBall_self (half_pos hr).le)
    rw [show (2 : ℝ) / (r / 2) = 4 / r by field_simp [hr.ne']; ring] at hc
    calc ‖iteratedDslope U k 0‖ ≤ M * (4 / r) ^ k := by linarith
      _ ≤ M * (4 / r) ^ q := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h4r_ge1 hk) hM
  unfold taylorRemZero taylorPolyZero
  calc ‖U w - ∑ k ∈ Finset.range (q + 1), iteratedDslope U k 0 * w ^ k‖
      ≤ ‖U w‖ + ‖∑ k ∈ Finset.range (q + 1), iteratedDslope U k 0 * w ^ k‖ := norm_sub_le _ _
    _ ≤ M + ∑ k ∈ Finset.range (q + 1), ‖iteratedDslope U k 0 * w ^ k‖ :=
        add_le_add (hbd w (hopen_sub hw)) (norm_sum_le _ _)
    _ ≤ M + ∑ _k ∈ Finset.range (q + 1), M * (4 / r) ^ q * (R + 1) ^ q := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
        have hkle : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul, norm_pow]
        calc ‖iteratedDslope U k 0‖ * ‖w‖ ^ k
            ≤ (M * (4 / r) ^ q) * (R + 1) ^ k :=
              mul_le_mul (hcoeff k hkle) (pow_le_pow_left₀ (norm_nonneg w) hw_norm k) (pow_nonneg (norm_nonneg w) k) (by positivity)
          _ ≤ (M * (4 / r) ^ q) * (R + 1) ^ q :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1_ge1 hkle) (by positivity)
    _ = M * (1 + ((q + 1 : ℕ) : ℝ) * (4 / r) ^ q * (R + 1) ^ q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ## 3. Euclidean Complement on a Real-Axis Immersion Strip `openBox R r_X` -/

lemma eucCompC_on_openBox_of_real_lb {V : ℂ → ℂ × ℂ} {R M_V M_V' c_min : ℝ}
    (hR : 1 ≤ R) (hMV : 1 ≤ M_V) (hMV' : 1 ≤ M_V') (hc : 0 < c_min)
    (hdiff : DifferentiableOn ℂ V (ball (0 : ℂ) (R + 1)))
    (hreal : ∀ x : ℝ, |x| < R + 1 → (V x).1.im = 0 ∧ (V x).2.im = 0)
    (hV_bd : ∀ w ∈ closedBall (0 : ℂ) (R + 1 / 2), norm2C (V w) ≤ M_V)
    (hV'_bd : ∀ w ∈ closedBall (0 : ℂ) (R + 1 / 2), norm2C (deriv V w) ≤ M_V')
    (hreal_lb : ∀ y ∈ Set.Icc (-R) R, c_min ≤ norm2C (V y)) :
    let r_X : ℝ := min (1 / 4) (c_min ^ 2 / (16 * M_V * M_V'))
    0 < r_X ∧ r_X ≤ 1 / 4 ∧
    DifferentiableOn ℂ (fun w => eucCompC (V w)) (openBox R r_X) ∧
    (∀ x : ℝ, |x| < R + r_X → (eucCompC (V x)).1.im = 0 ∧ (eucCompC (V x)).2.im = 0) ∧
    (∀ w ∈ openBox R r_X,
      (V w).1 ^ 2 + (V w).2 ^ 2 ≠ 0 ∧
      Step3.det2C (eucCompC (V w)) (V w) = 1 ∧
      norm2C (eucCompC (V w)) ≤ 2 * M_V / c_min ^ 2) := by
  intro r_X
  have hrX_pos : 0 < r_X := lt_min (by norm_num) (by positivity)
  have hrX_le : r_X ≤ 1 / 4 := min_le_left _ _
  have hsub_cb : openBox R r_X ⊆ closedBall (0 : ℂ) (R + 1 / 2) := fun w hw => by
    rw [mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith [hw.1, hw.2, hrX_le])
  have hsub_ball : openBox R r_X ⊆ ball (0 : ℂ) (R + 1) :=
    hsub_cb.trans (closedBall_subset_ball (by linarith))
  have h1d : DifferentiableOn ℂ (fun w => (V w).1) (ball (0 : ℂ) (R + 1)) := differentiable_fst.comp_differentiableOn hdiff
  have h2d : DifferentiableOn ℂ (fun w => (V w).2) (ball (0 : ℂ) (R + 1)) := differentiable_snd.comp_differentiableOn hdiff
  have hden_diff : DifferentiableOn ℂ (fun w => (V w).1 ^ 2 + (V w).2 ^ 2) (ball (0 : ℂ) (R + 1)) :=
    (h1d.pow 2).add (h2d.pow 2)
  have hden_lb : ∀ w ∈ openBox R r_X, c_min ^ 2 / 2 ≤ ‖(V w).1 ^ 2 + (V w).2 ^ 2‖ := fun w hw => by
    let y : ℝ := max (-R) (min R w.re)
    have hy_mem : y ∈ Set.Icc (-R) R := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hwy : ‖w - (y : ℂ)‖ ≤ 2 * r_X := by
      have hre : |w.re - y| ≤ r_X := by
        dsimp only [y]
        rcases le_total w.re (-R) with h1 | h1
        · rw [min_eq_right (by linarith), max_eq_left h1, abs_le]; constructor <;> linarith [(abs_le.mp hw.1.le).1]
        · rcases le_total w.re R with h2 | h2
          · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact hrX_pos.le
          · rw [min_eq_left h2, max_eq_right (by linarith : -R ≤ R), abs_le]; constructor <;> linarith [(abs_le.mp hw.1.le).2]
      calc ‖w - (y : ℂ)‖ ≤ |(w - (y : ℂ)).re| + |(w - (y : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |w.re - y| + |w.im| := by simp
        _ ≤ r_X + r_X := add_le_add hre hw.2.le
        _ = 2 * r_X := by ring
    have hy_cb : (y : ℂ) ∈ closedBall (0 : ℂ) (R + 1 / 2) := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_le.mpr hy_mem]
    have hderiv_bd : ∀ z ∈ closedBall (0 : ℂ) (R + 1 / 2), ‖deriv (fun u => (V u).1 ^ 2 + (V u).2 ^ 2) z‖ ≤ 4 * M_V * M_V' := fun z hz => by
      have hzb : z ∈ ball (0 : ℂ) (R + 1) := closedBall_subset_ball (by linarith) hz
      have hda := hdiff.differentiableAt (isOpen_ball.mem_nhds hzb)
      have hd1 : HasDerivAt (fun u => (V u).1) (deriv V z).1 z :=
        (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z hda.hasDerivAt
      have hd2 : HasDerivAt (fun u => (V u).2) (deriv V z).2 z :=
        (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z hda.hasDerivAt
      have hds := (hd1.fun_pow 2).fun_add (hd2.fun_pow 2)
      rw [hds.deriv]
      have h1_le : ‖(V z).1‖ ≤ M_V := ((le_max_left _ _).trans ((Prod.norm_def (V z)).symm ▸ Step2.norm_le_norm2C (V z))).trans (hV_bd z hz)
      have h2_le : ‖(V z).2‖ ≤ M_V := ((le_max_right _ _).trans ((Prod.norm_def (V z)).symm ▸ Step2.norm_le_norm2C (V z))).trans (hV_bd z hz)
      have h1'_le : ‖(deriv V z).1‖ ≤ M_V' := ((le_max_left _ _).trans ((Prod.norm_def (deriv V z)).symm ▸ Step2.norm_le_norm2C (deriv V z))).trans (hV'_bd z hz)
      have h2'_le : ‖(deriv V z).2‖ ≤ M_V' := ((le_max_right _ _).trans ((Prod.norm_def (deriv V z)).symm ▸ Step2.norm_le_norm2C (deriv V z))).trans (hV'_bd z hz)
      calc ‖((2 : ℕ) : ℂ) * (V z).1 ^ (2 - 1) * (deriv V z).1 + ((2 : ℕ) : ℂ) * (V z).2 ^ (2 - 1) * (deriv V z).2‖
          ≤ ‖(2 : ℂ) * (V z).1 * (deriv V z).1‖ + ‖(2 : ℂ) * (V z).2 * (deriv V z).2‖ := by
              simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using norm_add_le _ _
        _ = 2 * ‖(V z).1‖ * ‖(deriv V z).1‖ + 2 * ‖(V z).2‖ * ‖(deriv V z).2‖ := by simp
        _ ≤ 2 * M_V * M_V' + 2 * M_V * M_V' := by nlinarith [norm_nonneg (V z).1, norm_nonneg (V z).2, norm_nonneg (deriv V z).1, norm_nonneg (deriv V z).2]
        _ = 4 * M_V * M_V' := by ring
    have hmv := (convex_closedBall (0 : ℂ) (R + 1 / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hden_diff.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hz)))
      hderiv_bd hy_cb (hsub_cb hw)
    have hdiff_le : ‖((V w).1 ^ 2 + (V w).2 ^ 2) - ((V (y : ℂ)).1 ^ 2 + (V (y : ℂ)).2 ^ 2)‖ ≤ c_min ^ 2 / 2 := by
      have hle2 : r_X ≤ c_min ^ 2 / (16 * M_V * M_V') := min_le_right _ _
      calc _ ≤ 4 * M_V * M_V' * ‖w - (y : ℂ)‖ := hmv
        _ ≤ 4 * M_V * M_V' * (2 * r_X) := mul_le_mul_of_nonneg_left hwy (by positivity)
        _ ≤ 4 * M_V * M_V' * (2 * (c_min ^ 2 / (16 * M_V * M_V'))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle2 zero_le_two) (by positivity)
        _ = c_min ^ 2 / 2 := by field_simp [(by positivity : (0 : ℝ) < M_V).ne', (by positivity : (0 : ℝ) < M_V').ne']; ring
    have hy_norm : ‖(V (y : ℂ)).1 ^ 2 + (V (y : ℂ)).2 ^ 2‖ = norm2C (V (y : ℂ)) ^ 2 := by
      have hre := hreal y (by linarith [abs_le.mpr hy_mem])
      have hv1 : (V (y : ℂ)).1 = ((V (y : ℂ)).1.re : ℂ) := Complex.ext rfl hre.1
      have hv2 : (V (y : ℂ)).2 = ((V (y : ℂ)).2.re : ℂ) := Complex.ext rfl hre.2
      unfold norm2C
      rw [hv1, hv2, show (((V (y : ℂ)).1.re : ℂ) ^ 2 + ((V (y : ℂ)).2.re : ℂ) ^ 2) =
          (((V (y : ℂ)).1.re ^ 2 + (V (y : ℂ)).2.re ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.sq_sqrt (by positivity)]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hy_ge : c_min ^ 2 ≤ ‖(V (y : ℂ)).1 ^ 2 + (V (y : ℂ)).2 ^ 2‖ := by
      rw [hy_norm]; exact pow_le_pow_left₀ hc.le (hreal_lb y hy_mem) 2
    have htri := norm_sub_norm_le ((V (y : ℂ)).1 ^ 2 + (V (y : ℂ)).2 ^ 2) ((V w).1 ^ 2 + (V w).2 ^ 2)
    rw [norm_sub_rev] at htri; linarith
  have hden_ne : ∀ w ∈ openBox R r_X, (V w).1 ^ 2 + (V w).2 ^ 2 ≠ 0 := fun w hw h0 => by
    have := hden_lb w hw; rw [h0, norm_zero] at this; linarith [sq_pos_of_pos hc]
  refine ⟨hrX_pos, hrX_le, ((h2d.mono hsub_ball).div (hden_diff.mono hsub_ball) hden_ne).prodMk
    (((h1d.mono hsub_ball).neg).div (hden_diff.mono hsub_ball) hden_ne), fun x hx => ?_, fun w hw => ?_⟩
  · have hre := hreal x (by linarith)
    set a := (V (x : ℂ)).1.re; set b := (V (x : ℂ)).2.re
    have hv1 : (V (x : ℂ)).1 = (a : ℂ) := Complex.ext rfl hre.1
    have hv2 : (V (x : ℂ)).2 = (b : ℂ) := Complex.ext rfl hre.2
    unfold eucCompC; rw [hv1, hv2, show (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_div]
    exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩
  · refine ⟨hden_ne w hw, det2C_eucCompC_self (hden_ne w hw), ?_⟩
    have hd_pos : 0 < ‖(V w).1 ^ 2 + (V w).2 ^ 2‖ := norm_pos_iff.mpr (hden_ne w hw)
    have hnorm_euc : norm2C (eucCompC (V w)) = norm2C (V w) / ‖(V w).1 ^ 2 + (V w).2 ^ 2‖ := by
      unfold norm2C eucCompC; simp only [norm_div, norm_neg]
      rw [show (‖(V w).2‖ / ‖(V w).1 ^ 2 + (V w).2 ^ 2‖) ^ 2 + (‖(V w).1‖ / ‖(V w).1 ^ 2 + (V w).2 ^ 2‖) ^ 2 =
          (‖(V w).1‖ ^ 2 + ‖(V w).2‖ ^ 2) / ‖(V w).1 ^ 2 + (V w).2 ^ 2‖ ^ 2 by field_simp [hd_pos.ne']; ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq hd_pos.le]
    rw [hnorm_euc]
    calc norm2C (V w) / ‖(V w).1 ^ 2 + (V w).2 ^ 2‖
        ≤ M_V / (c_min ^ 2 / 2) := div_le_div₀ (by positivity) (hV_bd w (hsub_cb hw)) (by positivity) (hden_lb w hw)
      _ = 2 * M_V / c_min ^ 2 := by field_simp [(sq_pos_of_pos hc).ne']

/-! ## 4. Cauchy `fderiv` Bound on `ball 0 R_in` & Terminal `Ψ` Chain -/

/-- If `Φ : ℂ × ℂ → ℂ × ℂ` is holomorphic on an open set `U`, then `ζ ↦ fderiv ℂ Φ ζ e` is
holomorphic on `U` for any fixed vector `e : ℂ × ℂ`. -/
lemma differentiableOn_fderiv_apply_pair {Φ : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) (e : ℂ × ℂ) :
    DifferentiableOn ℂ (fun ζ => fderiv ℂ Φ ζ e) U := by
  have h1 := SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod hU (differentiable_fst.comp_differentiableOn hΦ) e
  have h2 := SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod hU (differentiable_snd.comp_differentiableOn hΦ) e
  refine (h1.prodMk h2).congr fun ζ hζ => ?_
  have ha := hΦ.differentiableAt (hU.mem_nhds hζ)
  have hf1 : fderiv ℂ (Prod.fst ∘ Φ) ζ = (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ Φ ζ) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
  have hf2 : fderiv ℂ (Prod.snd ∘ Φ) ζ = (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ Φ ζ) :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
  exact Prod.ext (by simp [hf1]) (by simp [hf2])

/-- Coordinate-wise Cauchy bound for `fderiv ℂ Φ ζ₀` when `Φ : ℂ × ℂ → ℂ × ℂ` is holomorphic and
bounded by `M` on `ball 0 R_in` and `norm2C ζ₀ < R_in / 2`. -/
lemma norm2C_fderiv_le_of_ball {Φ : ℂ × ℂ → ℂ × ℂ} {R_in M : ℝ}
    (hRin : 0 < R_in) (_hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ Φ (ball ((0 : ℂ), (0 : ℂ)) R_in))
    (hbd : ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in, ‖Φ ζ‖ ≤ M)
    {ζ₀ : ℂ × ℂ} (hζ₀ : norm2C ζ₀ < R_in / 2) (v : ℂ × ℂ) :
    norm2C (fderiv ℂ Φ ζ₀ v) ≤ (32 * M / R_in) * norm2C v := by
  have hζ₀_norm : ‖ζ₀‖ < R_in / 2 := (Step2.norm_le_norm2C ζ₀).trans_lt hζ₀
  have hdir : ∀ e : ℂ × ℂ, ‖e‖ = 1 → norm2C (fderiv ℂ Φ ζ₀ e) ≤ 16 * M / R_in := fun e he => by
    let g : ℂ → ℂ × ℂ := fun t => Φ (ζ₀ + t • e)
    have hg_sub : ∀ t ∈ ball (0 : ℂ) (R_in / 2), ζ₀ + t • e ∈ ball ((0 : ℂ), (0 : ℂ)) R_in := fun t ht => by
      rw [mem_ball, dist_zero_right] at ht
      show dist (ζ₀ + t • e) (0 : ℂ × ℂ) < R_in
      rw [dist_zero_right]
      exact (norm_add_le _ _).trans_lt (by rw [norm_smul, he, mul_one]; linarith)
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) (R_in / 2)) :=
      hdiff.comp ((differentiableOn_const _).add (differentiableOn_id.smul_const e)) hg_sub
    have hg_bd : ∀ t ∈ closedBall (0 : ℂ) (R_in / 4), norm2C (g t) ≤ Real.sqrt 2 * M := fun t ht => by
      have htb : t ∈ ball (0 : ℂ) (R_in / 2) := closedBall_subset_ball (by linarith) ht
      exact (norm2C_le_sqrt2_norm (g t)).trans (mul_le_mul_of_nonneg_left (hbd _ (hg_sub t htb)) (Real.sqrt_nonneg 2))
    have hd_eq : deriv g 0 = fderiv ℂ Φ ζ₀ e := by
      have hΦda : DifferentiableAt ℂ Φ ζ₀ := hdiff.differentiableAt (isOpen_ball.mem_nhds (by
        show dist ζ₀ (0 : ℂ × ℂ) < R_in; rw [dist_zero_right]; linarith))
      have hlin : HasDerivAt (fun t : ℂ => ζ₀ + t • e) e 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) ζ₀).fun_add ((hasDerivAt_id (0 : ℂ)).smul_const e)
      have hc := (by simpa using hΦda.hasFDerivAt : HasFDerivAt Φ (fderiv ℂ Φ ζ₀) (ζ₀ + (0 : ℂ) • e)).comp_hasDerivAt (0 : ℂ) hlin
      exact hc.deriv
    have hcoord : ∀ (proj : (ℂ × ℂ) →L[ℂ] ℂ), (∀ z : ℂ × ℂ, ‖proj z‖ ≤ ‖z‖) →
        ‖proj (deriv g 0)‖ ≤ 8 * M / R_in := fun proj hproj => by
      have hpg_diff : DifferentiableOn ℂ (fun t => proj (g t)) (ball (0 : ℂ) (R_in / 2)) :=
        proj.differentiable.comp_differentiableOn hg_diff
      have hpg_bd : ∀ t ∈ closedBall (0 : ℂ) (R_in / 4), ‖proj (g t)‖ ≤ M := fun t ht =>
        (hproj _).trans (hbd _ (hg_sub t (closedBall_subset_ball (by linarith) ht)))
      have h1 := norm_iteratedDslope_le_of_closedBall isOpen_ball (by linarith : 0 < R_in / 4)
        (closedBall_subset_ball (by linarith : R_in / 4 < R_in / 2)) hpg_diff hpg_bd 1 0 (mem_closedBall_self (by linarith))
      have hderiv_eq : iteratedDslope (fun t => proj (g t)) 1 0 = proj (deriv g 0) := by
        change dslope (fun t => proj (g t)) 0 0 = proj (deriv g 0)
        rw [dslope_same]
        have hgda : DifferentiableAt ℂ g 0 := hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))
        exact (proj.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hgda.hasDerivAt).deriv
      rw [hderiv_eq, pow_one] at h1
      calc ‖proj (deriv g 0)‖ ≤ (2 / (R_in / 4)) * M := by linarith
        _ = 8 * M / R_in := by field_simp [hRin.ne']; ring
    have hc1 := hcoord (ContinuousLinearMap.fst ℂ ℂ ℂ) (fun z => le_max_left _ _)
    have hc2 := hcoord (ContinuousLinearMap.snd ℂ ℂ ℂ) (fun z => le_max_right _ _)
    rw [hd_eq] at hc1 hc2
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
    have hnorm_le : ‖fderiv ℂ Φ ζ₀ e‖ ≤ 8 * M / R_in := by
      rw [Prod.norm_def]; exact max_le hc1 hc2
    calc norm2C (fderiv ℂ Φ ζ₀ e) ≤ Real.sqrt 2 * ‖fderiv ℂ Φ ζ₀ e‖ := norm2C_le_sqrt2_norm _
      _ ≤ 2 * (8 * M / R_in) := mul_le_mul hsq2 hnorm_le (norm_nonneg _) zero_le_two
      _ = 16 * M / R_in := by ring
  have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  have h1 : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  have h2 : ‖((0 : ℂ), (1 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  have hv1 : ‖v.1‖ ≤ norm2C v := (le_max_left _ _).trans ((Prod.norm_def v).symm ▸ Step2.norm_le_norm2C v)
  have hv2 : ‖v.2‖ ≤ norm2C v := (le_max_right _ _).trans ((Prod.norm_def v).symm ▸ Step2.norm_le_norm2C v)
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  calc norm2C (v.1 • fderiv ℂ Φ ζ₀ (1, 0) + v.2 • fderiv ℂ Φ ζ₀ (0, 1))
      ≤ norm2C (v.1 • fderiv ℂ Φ ζ₀ (1, 0)) + norm2C (v.2 • fderiv ℂ Φ ζ₀ (0, 1)) := norm2C_add_le _ _
    _ = ‖v.1‖ * norm2C (fderiv ℂ Φ ζ₀ (1, 0)) + ‖v.2‖ * norm2C (fderiv ℂ Φ ζ₀ (0, 1)) := by
        rw [norm2C_smul, norm2C_smul]
    _ ≤ norm2C v * (16 * M / R_in) + norm2C v * (16 * M / R_in) :=
        add_le_add (mul_le_mul hv1 (hdir _ h1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_le_mul hv2 (hdir _ h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (32 * M / R_in) * norm2C v := by ring

/-- Exact `blockCompCLM` chain relation for `fderiv ℂ (Ψ 0) ζ₀` across `K` terminal steps. -/
lemma terminal_psi_fderiv_chain {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {a_ext : ℤ} {goNeg : Bool} {K : ℕ} {R_in : ℝ} {R_out : ℕ → ℝ}
    {Ψ : ℕ → ℂ × ℂ → ℂ × ℂ} {ζ₀ : ℂ × ℂ}
    (hζ₀ : ζ₀ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in)
    (hΨ_id : Ψ K = id)
    (hΨ_diff : ∀ j ≤ K, DifferentiableOn ℂ (Ψ j) (ball ((0 : ℂ), (0 : ℂ)) R_in))
    (hΨ_bd : ∀ j ≤ K, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ j ζ‖ < R_out j)
    (hF_diff : ∀ j < K, DifferentiableOn ℂ (centeredSectionLiftStep F k
      (orb (if goNeg then inwardDate a_ext true j else inwardDate a_ext false (j + 1))))
      (ball ((0 : ℂ), (0 : ℂ)) (R_out (if goNeg then j else j + 1) + 1)))
    (hΨ_step : ∀ j < K, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in,
      if goNeg then
        centeredSectionLiftStep F k (orb (inwardDate a_ext true j)) (Ψ j ζ) = Ψ (j + 1) ζ
      else
        Ψ j ζ = centeredSectionLiftStep F k (orb (inwardDate a_ext false (j + 1))) (Ψ (j + 1) ζ)) :
    if goNeg then
      (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a_ext + (s : ℤ)))) (Ψ s ζ₀)) K).comp
        (fderiv ℂ (Ψ 0) ζ₀) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
    else
      fderiv ℂ (Ψ 0) ζ₀ = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k
        (orb (inwardDate a_ext false K + (s : ℤ)))) (Ψ (K - s) ζ₀)) K := by
  have hζ_nhds : ball ((0 : ℂ), (0 : ℂ)) R_in ∈ 𝓝 ζ₀ := isOpen_ball.mem_nhds hζ₀
  have hfd_id : fderiv ℂ (Ψ K) ζ₀ = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by rw [hΨ_id, fderiv_id]
  cases goNeg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hF_diff hΨ_step ⊢
    have hind : ∀ s ≤ K, fderiv ℂ (Ψ (K - s)) ζ₀ =
        blockCompCLM (fun r => fderiv ℂ (centeredSectionLiftStep F k
          (orb (inwardDate a_ext false K + (r : ℤ)))) (Ψ (K - r) ζ₀)) s := fun s => by
      induction s with
      | zero => intro _; simpa [blockCompCLM] using hfd_id
      | succ s ih =>
        intro hs
        rw [blockCompCLM, ← ih (by omega)]
        set j : ℕ := K - (s + 1)
        have hj_lt : j < K := by omega
        have hj1 : j + 1 = K - s := by omega
        have hFda : DifferentiableAt ℂ (centeredSectionLiftStep F k (orb (inwardDate a_ext false (j + 1)))) (Ψ (j + 1) ζ₀) :=
          (hF_diff j hj_lt).differentiableAt (isOpen_ball.mem_nhds (by
            show dist (Ψ (j + 1) ζ₀) (0 : ℂ × ℂ) < R_out (j + 1) + 1; rw [dist_zero_right]; linarith [hΨ_bd (j + 1) (by omega) ζ₀ hζ₀]))
        have hΨda : DifferentiableAt ℂ (Ψ (j + 1)) ζ₀ := (hΨ_diff (j + 1) (by omega)).differentiableAt hζ_nhds
        have hcomp := hFda.hasFDerivAt.comp ζ₀ hΨda.hasFDerivAt
        have hev : Ψ j =ᶠ[𝓝 ζ₀] centeredSectionLiftStep F k (orb (inwardDate a_ext false (j + 1))) ∘ Ψ (j + 1) :=
          Filter.eventually_of_mem hζ_nhds fun ζ hζ => hΨ_step j hj_lt ζ hζ
        have hdate : inwardDate a_ext false (j + 1) = inwardDate a_ext false K + (s : ℤ) := by
          simp only [inwardDate, Bool.false_eq_true, ↓reduceIte]; omega
        rw [hev.fderiv_eq, hcomp.fderiv, hdate, hj1]
    simpa [Nat.sub_self] using hind K le_rfl
  · simp only [↓reduceIte] at hF_diff hΨ_step ⊢
    have hind : ∀ s ≤ K,
        (blockCompCLM (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (a_ext + (r : ℤ)))) (Ψ r ζ₀)) s).comp
          (fderiv ℂ (Ψ 0) ζ₀) = fderiv ℂ (Ψ s) ζ₀ := fun s => by
      induction s with
      | zero => intro _; simp [blockCompCLM]
      | succ s ih =>
        intro hs
        rw [blockCompCLM, ContinuousLinearMap.comp_assoc, ih (by omega)]
        have hFda : DifferentiableAt ℂ (centeredSectionLiftStep F k (orb (inwardDate a_ext true s))) (Ψ s ζ₀) :=
          (hF_diff s (by omega)).differentiableAt (isOpen_ball.mem_nhds (by
            show dist (Ψ s ζ₀) (0 : ℂ × ℂ) < R_out s + 1; rw [dist_zero_right]; linarith [hΨ_bd s (by omega) ζ₀ hζ₀]))
        have hΨda : DifferentiableAt ℂ (Ψ s) ζ₀ := (hΨ_diff s (by omega)).differentiableAt hζ_nhds
        have hcomp := hFda.hasFDerivAt.comp ζ₀ hΨda.hasFDerivAt
        have hev : centeredSectionLiftStep F k (orb (inwardDate a_ext true s)) ∘ Ψ s =ᶠ[𝓝 ζ₀] Ψ (s + 1) :=
          Filter.eventually_of_mem hζ_nhds fun ζ hζ => hΨ_step s (by omega) ζ hζ
        have hdate : inwardDate a_ext true s = a_ext + (s : ℤ) := by simp [inwardDate]
        rw [← hdate, ← hcomp.fderiv, hev.fderiv_eq]
    rw [hind K le_rfl, hfd_id]

/-! ## 5. Finitely Many Deep Steps (`[s_sh, s_last]`) `blockCompCLM` Data -/

/-- Across `m` consecutive deep steps `[u_lo, u_lo + m]` where `u_arm` stays strictly inside each
step's germ disk (`norm2C < B_i⁻¹`) with uniform step bound `B_i ≤ B_hi`, the forward
`blockCompCLM` has `det = 1`, maps `deriv (u_arm u_lo) w ↦ deriv (u_arm (u_lo + m)) w`, has
holomorphic coordinate entries, is real on `ℝ`, and has uniform bound `(4 * B_hi) ^ m`. -/
lemma deep_steps_blockCompCLM_data {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k R B_hi : ℝ} {orb : ℤ → Torus}
    {u_arm : ℤ → ℂ → ℂ × ℂ} {u_lo : ℤ} {m : ℕ}
    (hBhi : 1 ≤ B_hi)
    (hgerm : ∀ s < m,
      let Bz := (F.sec k).stepBound (orb (u_lo + (s : ℤ)))
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      Bz ≤ B_hi ∧ 0 < Bz ∧
      DifferentiableOn ℂ (centeredSectionLiftStep F k (orb (u_lo + (s : ℤ)))) U_r ∧
      (∀ ζ ∈ U_r, cJacDet (centeredSectionLiftStep F k (orb (u_lo + (s : ℤ)))) ζ = 1) ∧
      (∀ ζ ∈ U_r, ‖fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (s : ℤ)))) ζ‖ ≤ Bz))
    (hu_diff : ∀ s ≤ m, DifferentiableOn ℂ (u_arm (u_lo + (s : ℤ))) (ball (0 : ℂ) R))
    (hu_in : ∀ s < m, ∀ w ∈ ball (0 : ℂ) R,
      norm2C (u_arm (u_lo + (s : ℤ)) w) < ((F.sec k).stepBound (orb (u_lo + (s : ℤ))))⁻¹)
    (hu_step : ∀ s < m, ∀ w ∈ ball (0 : ℂ) R,
      u_arm (u_lo + ((s + 1 : ℕ) : ℤ)) w = centeredSectionLiftStep F k (orb (u_lo + (s : ℤ))) (u_arm (u_lo + (s : ℤ)) w)) :
    let L : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w =>
      blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (s : ℤ)))) (u_arm (u_lo + (s : ℤ)) w)) m
    DifferentiableOn ℂ (fun w => L w (1, 0)) (ball (0 : ℂ) R) ∧
    DifferentiableOn ℂ (fun w => L w (0, 1)) (ball (0 : ℂ) R) ∧
    (∀ w ∈ ball (0 : ℂ) R,
      Step3.det2C (L w (1, 0)) (L w (0, 1)) = 1 ∧
      L w (deriv (u_arm u_lo) w) = deriv (u_arm (u_lo + (m : ℤ))) w ∧
      ∀ v : ℂ × ℂ, norm2C (L w v) ≤ (2 * B_hi) ^ m * norm2C v) := by
  intro L
  have hstep_props : ∀ s < m,
      let f_s := centeredSectionLiftStep F k (orb (u_lo + (s : ℤ)))
      let L_s : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w => fderiv ℂ f_s (u_arm (u_lo + (s : ℤ)) w)
      DifferentiableOn ℂ (fun w => L_s w (1, 0)) (ball (0 : ℂ) R) ∧
      DifferentiableOn ℂ (fun w => L_s w (0, 1)) (ball (0 : ℂ) R) ∧
      (∀ w ∈ ball (0 : ℂ) R,
        Step3.det2C (L_s w (1, 0)) (L_s w (0, 1)) = 1 ∧
        L_s w (deriv (u_arm (u_lo + (s : ℤ))) w) = deriv (u_arm (u_lo + ((s + 1 : ℕ) : ℤ))) w ∧
        ∀ v : ℂ × ℂ, norm2C (L_s w v) ≤ (2 * B_hi) * norm2C v) := fun s hs => by
    obtain ⟨hBz_le, hBz_pos, hF_diff, hF_det, hF_norm⟩ := hgerm s hs
    set f_s := centeredSectionLiftStep F k (orb (u_lo + (s : ℤ)))
    set U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb (u_lo + (s : ℤ))))⁻¹ ^ 2 }
    have hUr_open : IsOpen U_r :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    have hu_mem : ∀ w ∈ ball (0 : ℂ) R, u_arm (u_lo + (s : ℤ)) w ∈ U_r := fun w hw => by
      have h := hu_in s hs w hw
      have hsq := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) two_ne_zero
      rwa [norm2C, Real.sq_sqrt (by positivity)] at hsq
    refine ⟨(differentiableOn_fderiv_apply_pair hUr_open hF_diff (1, 0)).comp (hu_diff s (by omega)) hu_mem,
      (differentiableOn_fderiv_apply_pair hUr_open hF_diff (0, 1)).comp (hu_diff s (by omega)) hu_mem, fun w hw => ?_⟩
    have hmem := hu_mem w hw
    have hdet : Step3.det2C (fderiv ℂ f_s (u_arm (u_lo + (s : ℤ)) w) (1, 0))
        (fderiv ℂ f_s (u_arm (u_lo + (s : ℤ)) w) (0, 1)) = 1 := by
      have h1 := hF_det _ hmem; unfold cJacDet at h1; unfold Step3.det2C; linear_combination h1
    have hvel : fderiv ℂ f_s (u_arm (u_lo + (s : ℤ)) w) (deriv (u_arm (u_lo + (s : ℤ))) w) =
        deriv (u_arm (u_lo + ((s + 1 : ℕ) : ℤ))) w := by
      have hFda : DifferentiableAt ℂ f_s (u_arm (u_lo + (s : ℤ)) w) := hF_diff.differentiableAt (hUr_open.mem_nhds hmem)
      have huda : DifferentiableAt ℂ (u_arm (u_lo + (s : ℤ))) w := (hu_diff s (by omega)).differentiableAt (isOpen_ball.mem_nhds hw)
      have hcomp := hFda.hasFDerivAt.comp_hasDerivAt w huda.hasDerivAt
      have hev : f_s ∘ u_arm (u_lo + (s : ℤ)) =ᶠ[𝓝 w] u_arm (u_lo + ((s + 1 : ℕ) : ℤ)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz => (hu_step s hs z hz).symm
      rw [← hcomp.deriv, hev.deriv_eq]
    have hnbd : ∀ v : ℂ × ℂ, norm2C (fderiv ℂ f_s (u_arm (u_lo + (s : ℤ)) w) v) ≤ (2 * B_hi) * norm2C v := fun v => by
      have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
      calc norm2C (fderiv ℂ f_s (u_arm (u_lo + (s : ℤ)) w) v)
          ≤ Real.sqrt 2 * ‖fderiv ℂ f_s (u_arm (u_lo + (s : ℤ)) w) v‖ := norm2C_le_sqrt2_norm _
        _ ≤ Real.sqrt 2 * (‖fderiv ℂ f_s (u_arm (u_lo + (s : ℤ)) w)‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (Real.sqrt_nonneg 2)
        _ ≤ 2 * (B_hi * norm2C v) :=
            mul_le_mul hsq2 (mul_le_mul ((hF_norm _ hmem).trans hBz_le) (Step2.norm_le_norm2C v) (norm_nonneg v) (by positivity))
              (by positivity) zero_le_two
        _ = (2 * B_hi) * norm2C v := by ring
    exact ⟨hdet, hvel, hnbd⟩
  -- Induct on `s ≤ m` for `blockCompCLM`
  have hind : ∀ s ≤ m,
      let L_s : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w =>
        blockCompCLM (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (r : ℤ)))) (u_arm (u_lo + (r : ℤ)) w)) s
      DifferentiableOn ℂ (fun w => L_s w (1, 0)) (ball (0 : ℂ) R) ∧
      DifferentiableOn ℂ (fun w => L_s w (0, 1)) (ball (0 : ℂ) R) ∧
      (∀ w ∈ ball (0 : ℂ) R,
        Step3.det2C (L_s w (1, 0)) (L_s w (0, 1)) = 1 ∧
        L_s w (deriv (u_arm u_lo) w) = deriv (u_arm (u_lo + (s : ℤ))) w ∧
        ∀ v : ℂ × ℂ, norm2C (L_s w v) ≤ (2 * B_hi) ^ s * norm2C v) := fun s => by
    induction s with
    | zero =>
      intro _
      refine ⟨differentiableOn_const _, differentiableOn_const _, fun w _ =>
        ⟨by simp [blockCompCLM, Step3.det2C], by simp [blockCompCLM], fun v => by simp [blockCompCLM]⟩⟩
    | succ s ih =>
      intro hs
      obtain ⟨h1_prev, h2_prev, hpt_prev⟩ := ih (by omega)
      obtain ⟨h1_st, h2_st, hpt_st⟩ := hstep_props s (by omega)
      have hcomp_diff : ∀ e : ℂ × ℂ, DifferentiableOn ℂ (fun w =>
          blockCompCLM (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (r : ℤ)))) (u_arm (u_lo + (r : ℤ)) w)) s e) (ball (0 : ℂ) R) →
          DifferentiableOn ℂ (fun w =>
            blockCompCLM (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (r : ℤ)))) (u_arm (u_lo + (r : ℤ)) w)) (s + 1) e) (ball (0 : ℂ) R) := by
        intro e he
        have hrew : (fun w => blockCompCLM (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (r : ℤ)))) (u_arm (u_lo + (r : ℤ)) w)) (s + 1) e) =
            fun w =>
              ((blockCompCLM (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (r : ℤ)))) (u_arm (u_lo + (r : ℤ)) w)) s e).1 •
                fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (s : ℤ)))) (u_arm (u_lo + (s : ℤ)) w) (1, 0)) +
              ((blockCompCLM (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (r : ℤ)))) (u_arm (u_lo + (r : ℤ)) w)) s e).2 •
                fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (s : ℤ)))) (u_arm (u_lo + (s : ℤ)) w) (0, 1)) := by
          funext w; simp only [blockCompCLM, ContinuousLinearMap.comp_apply]
          set u := blockCompCLM (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (r : ℤ)))) (u_arm (u_lo + (r : ℤ)) w)) s e
          have hu : u = u.1 • ((1 : ℂ), (0 : ℂ)) + u.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
          conv_lhs => rw [hu]
          rw [map_add, map_smul, map_smul]
        rw [hrew]
        exact ((differentiable_fst.comp_differentiableOn he).smul h1_st).add
          ((differentiable_snd.comp_differentiableOn he).smul h2_st)
      refine ⟨hcomp_diff (1, 0) h1_prev, hcomp_diff (0, 1) h2_prev, fun w hw => ?_⟩
      obtain ⟨hd1, hv1, hn1⟩ := hpt_prev w hw
      obtain ⟨hd2, hv2, hn2⟩ := hpt_st w hw
      refine ⟨?_, ?_, fun v => ?_⟩
      · simp only [blockCompCLM, ContinuousLinearMap.comp_apply]
        rw [det2C_clm_apply, hd1, mul_one]; unfold Step3.det2C at hd2; linear_combination hd2
      · simp only [blockCompCLM, ContinuousLinearMap.comp_apply]; rw [hv1, hv2]
      · simp only [blockCompCLM, ContinuousLinearMap.comp_apply]
        calc norm2C _ ≤ (2 * B_hi) * norm2C _ := hn2 _
          _ ≤ (2 * B_hi) * ((2 * B_hi) ^ s * norm2C v) := mul_le_mul_of_nonneg_left (hn1 v) (by positivity)
          _ = (2 * B_hi) ^ (s + 1) * norm2C v := by rw [pow_succ]; ring
  exact hind m le_rfl

end

end SmallParameterStandardMap.R22.Step6
