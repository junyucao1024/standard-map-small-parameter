module

public import SmallParameterStandardMap.Rigidity.R23.StableCurve

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix

namespace SmallParameterStandardMap.Rigidity.R23

open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 3. Holomorphic shear tail bounds and global real-analyticity of `curveShearSeries` -/

/-- Complex degree-4 Taylor polynomial at `0`: `∑_{k=0}^4 (iteratedDeriv k F 0 / k!) * w ^ k`. -/
noncomputable def tay4C (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 5, (iteratedDeriv k F 0 / (Nat.factorial k : ℂ)) * w ^ k

/-- Matching real and complex `iteratedDeriv` when a holomorphic function `F` on `ball (t₀ : ℂ) δ`
is real-valued on `Ioo (t₀ - δ) (t₀ + δ)`. -/
lemma iteratedDeriv_real_of_holo {F : ℂ → ℂ} {f : ℝ → ℝ} {t₀ δ : ℝ} (_hδ : 0 < δ)
    (hF : DifferentiableOn ℂ F (ball (t₀ : ℂ) δ))
    (him : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), (F (s : ℂ)).im = 0)
    (hre : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), f s = (F (s : ℂ)).re) :
    ∀ k : ℕ,
      DifferentiableOn ℂ (iteratedDeriv k F) (ball (t₀ : ℂ) δ) ∧
      (∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), (iteratedDeriv k F (s : ℂ)).im = 0) ∧
      (∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), iteratedDeriv k f s = (iteratedDeriv k F (s : ℂ)).re) := by
  intro k
  induction k with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ⟨hF, him, hre⟩
  | succ k ih =>
    rcases ih with ⟨hFk, himk, hrek⟩
    have hFk1 : DifferentiableOn ℂ (iteratedDeriv (k + 1) F) (ball (t₀ : ℂ) δ) := by
      rw [iteratedDeriv_succ]
      exact hFk.deriv isOpen_ball
    refine ⟨hFk1, ?_, ?_⟩
    · intro s hs
      rw [iteratedDeriv_succ]
      have hs_ball : (s : ℂ) ∈ ball (t₀ : ℂ) δ := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdC : HasDerivAt (iteratedDeriv k F) (deriv (iteratedDeriv k F) (s : ℂ)) (s : ℂ) :=
        (hFk.differentiableAt (isOpen_ball.mem_nhds hs_ball)).hasDerivAt
      have hdR : HasDerivAt (fun u : ℝ => iteratedDeriv k F (u : ℂ))
          (deriv (iteratedDeriv k F) (s : ℂ)) s := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
        rw [Asymptotics.isLittleO_iff] at hdC ⊢
        intro ε hε
        have hlim : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) :=
          Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)
        filter_upwards [hlim.eventually (hdC hε)] with h hh
        have hcast : ((s + h : ℝ) : ℂ) = (s : ℂ) + (h : ℂ) := by push_cast; rfl
        rw [hcast]
        simpa [Complex.coe_smul] using hh
      have hdIm : HasDerivAt (fun u : ℝ => (iteratedDeriv k F (u : ℂ)).im)
          (deriv (iteratedDeriv k F) (s : ℂ)).im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hdR
      have hev0 : (fun u : ℝ => (iteratedDeriv k F (u : ℂ)).im) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
        exact himk u hu
      exact (hdIm.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const s 0)
    · intro s hs
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hs_ball : (s : ℂ) ∈ ball (t₀ : ℂ) δ := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdC : HasDerivAt (iteratedDeriv k F) (deriv (iteratedDeriv k F) (s : ℂ)) (s : ℂ) :=
        (hFk.differentiableAt (isOpen_ball.mem_nhds hs_ball)).hasDerivAt
      have hdR : HasDerivAt (fun u : ℝ => iteratedDeriv k F (u : ℂ))
          (deriv (iteratedDeriv k F) (s : ℂ)) s := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
        rw [Asymptotics.isLittleO_iff] at hdC ⊢
        intro ε hε
        have hlim : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) :=
          Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)
        filter_upwards [hlim.eventually (hdC hε)] with h hh
        have hcast : ((s + h : ℝ) : ℂ) = (s : ℂ) + (h : ℂ) := by push_cast; rfl
        rw [hcast]
        simpa [Complex.coe_smul] using hh
      have hdRe : HasDerivAt (fun u : ℝ => (iteratedDeriv k F (u : ℂ)).re)
          (deriv (iteratedDeriv k F) (s : ℂ)).re s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hdR
      have hev : iteratedDeriv k f =ᶠ[𝓝 s] fun u : ℝ => (iteratedDeriv k F (u : ℂ)).re := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
        exact hrek u hu
      exact (hdRe.congr_of_eventuallyEq hev).deriv

/-- Iterated Cauchy bound: if `F : ℂ → E` is holomorphic on `ball 0 R` (`0 < R`) with `‖F ζ‖ ≤ M`,
then on `ball 0 (R - k * (R / 10))` (`k ≤ 5`), `‖iteratedDeriv k F ζ‖ ≤ (10 / R) ^ k * M`. -/
lemma norm_iteratedDeriv_le_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ → E} {R M : ℝ} (hR : 0 < R) (_hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) R))
    (hbd : ∀ ζ ∈ ball (0 : ℂ) R, ‖F ζ‖ ≤ M) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k F) (ball (0 : ℂ) R) ∧
    (k ≤ 5 → ∀ ζ ∈ ball (0 : ℂ) (R - (k : ℝ) * (R / 10)),
      ‖iteratedDeriv k F ζ‖ ≤ (10 / R) ^ k * M) := by
  induction k with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_mul, sub_zero, pow_zero, one_mul]
    exact ⟨hF, fun _ ζ hζ => hbd ζ hζ⟩
  | succ k ih =>
    rcases ih with ⟨hFk, hbdk⟩
    have hFk1 : DifferentiableOn ℂ (iteratedDeriv (k + 1) F) (ball (0 : ℂ) R) := by
      rw [iteratedDeriv_succ]
      exact hFk.deriv isOpen_ball
    refine ⟨hFk1, fun hk1 ζ hζ => ?_⟩
    have hk5 : k ≤ 5 := Nat.le_of_succ_le hk1
    have hcb : closedBall ζ (R / 10) ⊆ ball (0 : ℂ) (R - (k : ℝ) * (R / 10)) := by
      intro u hu
      rw [mem_ball, dist_zero_right] at hζ ⊢
      rw [mem_closedBall, dist_eq_norm] at hu
      calc ‖u‖ = ‖(u - ζ) + ζ‖ := by abel_nf
        _ ≤ ‖u - ζ‖ + ‖ζ‖ := norm_add_le _ _
        _ < R / 10 + (R - ((k + 1 : ℕ) : ℝ) * (R / 10)) := add_lt_add_of_le_of_lt hu hζ
        _ = R - (k : ℝ) * (R / 10) := by push_cast; ring
    have hcb_R : closedBall ζ (R / 10) ⊆ ball (0 : ℂ) R := by
      refine hcb.trans (ball_subset_ball ?_)
      have : (0 : ℝ) ≤ (k : ℝ) * (R / 10) := mul_nonneg (Nat.cast_nonneg k) (by positivity)
      linarith
    rw [iteratedDeriv_succ]
    have hc := SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall hFk (by positivity : 0 < R / 10)
      hcb_R (fun u hu => hbdk hk5 u (hcb hu))
    refine hc.trans (le_of_eq ?_)
    rw [pow_succ]
    field_simp [hR.ne']

/-- Degree-4 Taylor remainder bound on `ball 0 (R / 2)` for `F : ℂ → ℂ` bounded by `M` on `ball 0 R`:
`‖F w - tay4C F w‖ ≤ 5000 * M * (‖w‖ / R) ^ 5`. -/
lemma norm_sub_tay4C_le {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) R))
    (hbd : ∀ ζ ∈ ball (0 : ℂ) R, ‖F ζ‖ ≤ M)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) (R / 2)) :
    ‖F w - tay4C F w‖ ≤ (5000 * M) * (‖w‖ / R) ^ 5 := by
  have hw_lt : ‖w‖ < R / 2 := by simpa using hw
  let Φ : ℝ → ℂ := fun s =>
    F ((s : ℂ) * w) +
    ((1 - s : ℝ) : ℂ) * w * iteratedDeriv 1 F ((s : ℂ) * w) +
    (((1 - s : ℝ) : ℂ) ^ 2 / 2) * w ^ 2 * iteratedDeriv 2 F ((s : ℂ) * w) +
    (((1 - s : ℝ) : ℂ) ^ 3 / 6) * w ^ 3 * iteratedDeriv 3 F ((s : ℂ) * w) +
    (((1 - s : ℝ) : ℂ) ^ 4 / 24) * w ^ 4 * iteratedDeriv 4 F ((s : ℂ) * w)
  have hΦ1 : Φ 1 = F w := by simp [Φ]
  have hΦ0 : Φ 0 = tay4C F w := by
    simp [Φ, tay4C, Finset.sum_range_succ, Nat.factorial]
    ring
  have hsw_ball : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * w ∈ ball (0 : ℂ) (R / 2) := by
    intro s hs
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    calc s * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg w)
      _ < R / 2 := by simpa using hw_lt
  have hder_k : ∀ (k : ℕ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun u : ℝ => iteratedDeriv k F ((u : ℂ) * w))
        (w * iteratedDeriv (k + 1) F ((s : ℂ) * w)) s := by
    intro k s hs
    have hFk := (norm_iteratedDeriv_le_of_ball hR hM hF hbd k).1
    have hsb : (s : ℂ) * w ∈ ball (0 : ℂ) R :=
      (ball_subset_ball (by linarith)) (hsw_ball s hs)
    have hdC : HasDerivAt (iteratedDeriv k F)
        (deriv (iteratedDeriv k F) ((s : ℂ) * w)) ((s : ℂ) * w) :=
      (hFk.differentiableAt (isOpen_ball.mem_nhds hsb)).hasDerivAt
    rw [← iteratedDeriv_succ] at hdC
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
    rw [Asymptotics.isLittleO_iff] at hdC ⊢
    intro ε hε
    by_cases hw0 : w = 0
    · refine Eventually.of_forall fun h => ?_
      simp [hw0]
      exact mul_nonneg hε.le (abs_nonneg h)
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hlim : Tendsto (fun h : ℝ => (h : ℂ) * w) (𝓝 0) (𝓝 0) := by
        simpa using (Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)).mul_const w
      filter_upwards [hlim.eventually (hdC (div_pos hε hw_pos))] with h hh
      have hpt : ((s + h : ℝ) : ℂ) * w = (s : ℂ) * w + (h : ℂ) * w := by push_cast; ring
      have hsm : h • (w * iteratedDeriv (k + 1) F ((s : ℂ) * w)) =
          ((h : ℂ) * w) • iteratedDeriv (k + 1) F ((s : ℂ) * w) := by
        rw [← Complex.coe_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
      rw [hpt, hsm]
      refine hh.trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      field_simp [hw_pos.ne']
  have h1ms : ∀ (m : ℕ) (s : ℝ),
      HasDerivAt (fun u : ℝ => ((1 - u : ℝ) : ℂ) ^ (m + 1))
        (-((m + 1 : ℕ) : ℂ) * ((1 - s : ℝ) : ℂ) ^ m) s := by
    intro m s
    have hbase : HasDerivAt (fun u : ℝ => ((1 - u : ℝ) : ℂ)) (-1 : ℂ) s := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      refine Eventually.of_forall fun h => ?_
      have h0 : ((1 - (s + h) : ℝ) : ℂ) - ((1 - s : ℝ) : ℂ) - h • (-1 : ℂ) = 0 := by
        rw [← Complex.coe_smul]; push_cast; ring
      rw [h0, norm_zero]
      exact mul_nonneg hε.le (norm_nonneg h)
    have hpow : HasDerivAt (fun z : ℂ => z ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * ((1 - s : ℝ) : ℂ) ^ m) ((1 - s : ℝ) : ℂ) := by
      simpa using hasDerivAt_pow (m + 1) ((1 - s : ℝ) : ℂ)
    have hc := hpow.scomp s hbase
    have hfun : (fun u : ℝ => ((1 - u : ℝ) : ℂ) ^ (m + 1)) =
        (fun z : ℂ => z ^ (m + 1)) ∘ fun u : ℝ => ((1 - u : ℝ) : ℂ) := rfl
    rw [hfun]
    convert hc using 1
    rw [smul_eq_mul]
    ring
  have hΦ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt Φ ((((1 - s : ℝ) : ℂ) ^ 4 / 24) * w ^ 5 *
        iteratedDeriv 5 F ((s : ℂ) * w)) s := by
    intro s hs
    have hd0 := hder_k 0 s hs
    simp only [iteratedDeriv_zero] at hd0
    have hd1 := ((h1ms 0 s).mul_const w).mul (hder_k 1 s hs)
    have hd2 := (((h1ms 1 s).div_const (2 : ℂ)).mul_const (w ^ 2)).mul (hder_k 2 s hs)
    have hd3 := (((h1ms 2 s).div_const (6 : ℂ)).mul_const (w ^ 3)).mul (hder_k 3 s hs)
    have hd4 := (((h1ms 3 s).div_const (24 : ℂ)).mul_const (w ^ 4)).mul (hder_k 4 s hs)
    have hsum := (((hd0.add hd1).add hd2).add hd3).add hd4
    have hF_eq : Φ = fun u : ℝ =>
        F ((u : ℂ) * w) +
        (((1 - u : ℝ) : ℂ) ^ 1 * w) * iteratedDeriv 1 F ((u : ℂ) * w) +
        ((((1 - u : ℝ) : ℂ) ^ 2 / 2) * w ^ 2) * iteratedDeriv 2 F ((u : ℂ) * w) +
        ((((1 - u : ℝ) : ℂ) ^ 3 / 6) * w ^ 3) * iteratedDeriv 3 F ((u : ℂ) * w) +
        ((((1 - u : ℝ) : ℂ) ^ 4 / 24) * w ^ 4) * iteratedDeriv 4 F ((u : ℂ) * w) := by
      funext u; dsimp [Φ]; ring
    rw [hF_eq]
    convert hsum using 1
    push_cast
    ring
  have hΦ_bd : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(((1 - s : ℝ) : ℂ) ^ 4 / 24) * w ^ 5 * iteratedDeriv 5 F ((s : ℂ) * w)‖ ≤
        (5000 * M) * (‖w‖ / R) ^ 5 := by
    intro s hs
    have h5_bd : ‖iteratedDeriv 5 F ((s : ℂ) * w)‖ ≤ (10 / R) ^ 5 * M := by
      have h5 := (norm_iteratedDeriv_le_of_ball hR hM hF hbd 5).2 (le_refl 5) ((s : ℂ) * w)
      have hrad : R - ((5 : ℕ) : ℝ) * (R / 10) = R / 2 := by push_cast; ring
      rw [hrad] at h5
      exact h5 (hsw_ball s hs)
    have h1s_le : ‖((1 - s : ℝ) : ℂ) ^ 4 / 24‖ ≤ (1 / 24 : ℝ) := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      have h1 : (1 - s) ^ 4 ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
      have h24 : ‖(24 : ℂ)‖ = 24 := by norm_num
      rw [h24]
      linarith
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖((1 - s : ℝ) : ℂ) ^ 4 / 24‖ * ‖w‖ ^ 5 * ‖iteratedDeriv 5 F ((s : ℂ) * w)‖
        ≤ (1 / 24 : ℝ) * ‖w‖ ^ 5 * ((10 / R) ^ 5 * M) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h1s_le (pow_nonneg (norm_nonneg w) 5))
            h5_bd (norm_nonneg _) (by positivity)
      _ = ((10 ^ 5 / 24 : ℝ) * M) * (‖w‖ / R) ^ 5 := by
          rw [div_pow, div_pow]; ring
      _ ≤ (5000 * M) * (‖w‖ / R) ^ 5 := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (div_nonneg (norm_nonneg w) hR.le) 5)
          apply mul_le_mul_of_nonneg_right (by norm_num) hM
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hΦ_deriv s hs).hasDerivWithinAt) hΦ_bd (convex_Icc 0 1)
    (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
  rw [hΦ1, hΦ0] at hmv
  simpa using hmv

lemma toC2_matApp (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    toC2 (matApp M v) = matAppC M (toC2 v) :=
  (matAppC_toC2 M v).symm

/-- Lower bound `norm2 (matApp B y) ≥ c_B * norm2 y` for invertible `B`. -/
lemma exists_frame_lower_bound {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    ∃ c_B C_B : ℝ, 0 < c_B ∧ 0 < C_B ∧
      (∀ y : ℝ × ℝ, c_B * norm2 y ≤ norm2 (matApp B y)) ∧
      (∀ w : ℂ × ℂ, ‖matAppC B w‖ ≤ C_B * ‖w‖) ∧
      (∀ w : ℂ × ℂ, ‖matAppC B⁻¹ w‖ ≤ C_B * ‖w‖) := by
  let M_norm (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
    2 * (1 + max (max |M 0 0| |M 0 1|) (max |M 1 0| |M 1 1|))
  set C_B := max (M_norm B) (M_norm B⁻¹)
  have hCB_pos : 0 < C_B := by
    have : 0 < M_norm B := by dsimp [M_norm]; positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hM_appC : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (w : ℂ × ℂ),
      ‖matAppC M w‖ ≤ M_norm M * ‖w‖ := by
    intro M w
    set b := 1 + max (max |M 0 0| |M 0 1|) (max |M 1 0| |M 1 1|)
    have hb0 : 0 ≤ b := by dsimp [b]; positivity
    have h00 : |M 0 0| ≤ b := by dsimp [b]; linarith [le_trans (le_max_left |M 0 0| |M 0 1|) (le_max_left _ (max |M 1 0| |M 1 1|))]
    have h01 : |M 0 1| ≤ b := by dsimp [b]; linarith [le_trans (le_max_right |M 0 0| |M 0 1|) (le_max_left _ (max |M 1 0| |M 1 1|))]
    have h10 : |M 1 0| ≤ b := by dsimp [b]; linarith [le_trans (le_max_left |M 1 0| |M 1 1|) (le_max_right (max |M 0 0| |M 0 1|) _)]
    have h11 : |M 1 1| ≤ b := by dsimp [b]; linarith [le_trans (le_max_right |M 1 0| |M 1 1|) (le_max_right (max |M 0 0| |M 0 1|) _)]
    have hw1 : ‖w.1‖ ≤ ‖w‖ := le_max_left _ _
    have hw2 : ‖w.2‖ ≤ ‖w‖ := le_max_right _ _
    rw [Prod.norm_def]
    apply max_le
    · calc ‖(M 0 0 : ℂ) * w.1 + (M 0 1 : ℂ) * w.2‖
          ≤ ‖(M 0 0 : ℂ) * w.1‖ + ‖(M 0 1 : ℂ) * w.2‖ := norm_add_le _ _
        _ = |M 0 0| * ‖w.1‖ + |M 0 1| * ‖w.2‖ := by simp [Complex.norm_real]
        _ ≤ b * ‖w‖ + b * ‖w‖ := add_le_add (mul_le_mul h00 hw1 (norm_nonneg _) hb0)
            (mul_le_mul h01 hw2 (norm_nonneg _) hb0)
        _ = M_norm M * ‖w‖ := by dsimp [M_norm, b]; ring
    · calc ‖(M 1 0 : ℂ) * w.1 + (M 1 1 : ℂ) * w.2‖
          ≤ ‖(M 1 0 : ℂ) * w.1‖ + ‖(M 1 1 : ℂ) * w.2‖ := norm_add_le _ _
        _ = |M 1 0| * ‖w.1‖ + |M 1 1| * ‖w.2‖ := by simp [Complex.norm_real]
        _ ≤ b * ‖w‖ + b * ‖w‖ := add_le_add (mul_le_mul h10 hw1 (norm_nonneg _) hb0)
            (mul_le_mul h11 hw2 (norm_nonneg _) hb0)
        _ = M_norm M * ‖w‖ := by dsimp [M_norm, b]; ring
  refine ⟨(2 * C_B)⁻¹, C_B, by positivity, hCB_pos, ?_, ?_, ?_⟩
  · intro y
    have hy : y = matApp B⁻¹ (matApp B y) := (matApp_inv_matApp hB y).symm
    have h1 : norm2 y ≤ 2 * ‖toC2 (matApp B⁻¹ (matApp B y))‖ := by
      conv_lhs => rw [hy]
      exact eucNorm2_le_two_mul_norm_toC2 _
    have h2 : ‖toC2 (matApp B⁻¹ (matApp B y))‖ ≤ C_B * norm2 (matApp B y) := by
      rw [toC2_matApp]
      calc ‖matAppC B⁻¹ (toC2 (matApp B y))‖
          ≤ M_norm B⁻¹ * ‖toC2 (matApp B y)‖ := hM_appC B⁻¹ _
        _ ≤ C_B * norm2 (matApp B y) :=
            mul_le_mul (le_max_right _ _) (norm_toC2_le_eucNorm2 _) (norm_nonneg _) hCB_pos.le
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  · intro w
    exact (hM_appC B w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w))
  · intro w
    exact (hM_appC B⁻¹ w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w))

/-- Complex quadratic sum-of-squares perturbation bound: if `v : ℝ × ℝ` and `w : ℂ × ℂ`
satisfy `‖w - toC2 v‖ ≤ (1 / 8) * norm2 v`, then `‖w.1 ^ 2 + w.2 ^ 2‖ ≥ (1 / 4) * normSq2 v`. -/
lemma norm_quad_ge_of_close {v : ℝ × ℝ} {w : ℂ × ℂ}
    (hclose : ‖w - toC2 v‖ ≤ (1 / 8) * norm2 v) :
    (1 / 4) * normSq2 v ≤ ‖w.1 ^ 2 + w.2 ^ 2‖ := by
  let δ : ℂ × ℂ := w - toC2 v
  have hw_eq : w = toC2 v + δ := by dsimp [δ]; abel
  have hδ1 : ‖δ.1‖ ≤ (1 / 8) * norm2 v := (le_max_left _ _).trans hclose
  have hδ2 : ‖δ.2‖ ≤ (1 / 8) * norm2 v := (le_max_right _ _).trans hclose
  have hv1 : |v.1| ≤ norm2 v := by
    rw [norm2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg v.2])
  have hv2 : |v.2| ≤ norm2 v := by
    rw [norm2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg v.1])
  have hq : w.1 ^ 2 + w.2 ^ 2 = (normSq2 v : ℂ) +
      (2 * (v.1 : ℂ) * δ.1 + 2 * (v.2 : ℂ) * δ.2 + δ.1 ^ 2 + δ.2 ^ 2) := by
    rw [hw_eq]
    simp [toC2, normSq2]
    ring
  have herr : ‖2 * (v.1 : ℂ) * δ.1 + 2 * (v.2 : ℂ) * δ.2 + δ.1 ^ 2 + δ.2 ^ 2‖ ≤
      (9 / 16) * normSq2 v := by
    have hsq_v : (norm2 v) ^ 2 = normSq2 v := sq_norm2 v
    have h1 : ‖2 * (v.1 : ℂ) * δ.1‖ ≤ (1 / 4) * normSq2 v := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      calc 2 * |v.1| * ‖δ.1‖ ≤ 2 * norm2 v * ((1 / 8) * norm2 v) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv1 (by norm_num)) hδ1
              (norm_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        _ = (1 / 4) * (norm2 v) ^ 2 := by ring
        _ = (1 / 4) * normSq2 v := by rw [hsq_v]
    have h2 : ‖2 * (v.2 : ℂ) * δ.2‖ ≤ (1 / 4) * normSq2 v := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      calc 2 * |v.2| * ‖δ.2‖ ≤ 2 * norm2 v * ((1 / 8) * norm2 v) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv2 (by norm_num)) hδ2
              (norm_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        _ = (1 / 4) * (norm2 v) ^ 2 := by ring
        _ = (1 / 4) * normSq2 v := by rw [hsq_v]
    have h3 : ‖δ.1 ^ 2‖ ≤ (1 / 64) * normSq2 v := by
      rw [norm_pow]
      calc ‖δ.1‖ ^ 2 ≤ ((1 / 8) * norm2 v) ^ 2 := by
            rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) hδ1
        _ = (1 / 64) * (norm2 v) ^ 2 := by ring
        _ = (1 / 64) * normSq2 v := by rw [hsq_v]
    have h4 : ‖δ.2 ^ 2‖ ≤ (1 / 64) * normSq2 v := by
      rw [norm_pow]
      calc ‖δ.2‖ ^ 2 ≤ ((1 / 8) * norm2 v) ^ 2 := by
            rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) hδ2
        _ = (1 / 64) * (norm2 v) ^ 2 := by ring
        _ = (1 / 64) * normSq2 v := by rw [hsq_v]
    have htri1 := norm_add_le (2 * (v.1 : ℂ) * δ.1 + 2 * (v.2 : ℂ) * δ.2 + δ.1 ^ 2) (δ.2 ^ 2)
    have htri2 := norm_add_le (2 * (v.1 : ℂ) * δ.1 + 2 * (v.2 : ℂ) * δ.2) (δ.1 ^ 2)
    have htri3 := norm_add_le (2 * (v.1 : ℂ) * δ.1) (2 * (v.2 : ℂ) * δ.2)
    have : 0 ≤ normSq2 v := by dsimp [normSq2]; positivity
    linarith
  have hmain : ‖(normSq2 v : ℂ)‖ ≤
      ‖w.1 ^ 2 + w.2 ^ 2‖ + ‖2 * (v.1 : ℂ) * δ.1 + 2 * (v.2 : ℂ) * δ.2 + δ.1 ^ 2 + δ.2 ^ 2‖ := by
    have hsplit : (normSq2 v : ℂ) = (w.1 ^ 2 + w.2 ^ 2) -
        (2 * (v.1 : ℂ) * δ.1 + 2 * (v.2 : ℂ) * δ.2 + δ.1 ^ 2 + δ.2 ^ 2) := by
      rw [hq]; ring
    conv_lhs => rw [hsplit]
    exact norm_sub_le _ _
  have hns : ‖(normSq2 v : ℂ)‖ = normSq2 v := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by dsimp [normSq2]; positivity)]
  rw [hns] at hmain
  have : 0 ≤ normSq2 v := by dsimp [normSq2]; positivity
  linarith

/-- Scalar (`ℂ`-valued) infinite series version of `differentiableOn_ball_tsum`. -/
lemma differentiableOn_ball_tsum_C {R : ℝ} (hR : 0 < R) {h : ℕ → ℂ → ℂ} {u : ℕ → ℝ}
    (hh : ∀ m, DifferentiableOn ℂ (h m) (ball (0 : ℂ) R))
    (hu : Summable u)
    (hbound : ∀ m, ∀ z ∈ ball (0 : ℂ) R, ‖h m z‖ ≤ u m) :
    DifferentiableOn ℂ (fun z => ∑' m, h m z) (ball (0 : ℂ) R) := by
  let H : ℕ → ℂ → ℂ × ℂ := fun m z => (h m z, 0)
  have hH_diff : ∀ m, DifferentiableOn ℂ (H m) (ball (0 : ℂ) R) := fun m =>
    (hh m).prodMk (differentiableOn_const 0)
  have hH_bd : ∀ m, ∀ z ∈ ball (0 : ℂ) R, ‖H m z‖ ≤ u m := by
    intro m z hz
    simpa [H, Prod.norm_def] using hbound m z hz
  have hpair := (differentiableOn_ball_tsum hR hH_diff hu hH_bd).1
  have hfst := (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hpair
  refine hfst.congr fun z hz => ?_
  have hsum : Summable (fun m => h m z) :=
    Summable.of_norm_bounded hu (fun m => hbound m z hz)
  have hH_sum : HasSum (fun m => H m z) (∑' m, h m z, (0 : ℂ)) :=
    hsum.hasSum.prodMk hasSum_zero
  dsimp [Function.comp]
  rw [hH_sum.tsum_eq]

lemma norm_complex_cos_le_exp_one {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖Complex.cos z‖ ≤ Real.exp 1 := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    have hre : (z * Complex.I).re = -z.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans hz)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    have hre : (-z * Complex.I).re = z.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hz)
  calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
      = ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (Real.exp 1 + Real.exp 1) / 2 := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = Real.exp 1 := by ring

lemma sum_range_add_tsum_nat_add {G : Type*} [NormedAddCommGroup G]
    {f : ℕ → G} (hf : Summable f) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) + (∑' m : ℕ, f (m + k)) = ∑' i : ℕ, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsk : Summable (fun m : ℕ => f (m + k)) := (summable_nat_add_iff k).mpr hf
    rw [Finset.sum_range_succ, ← ih, hsk.tsum_eq_zero_add, zero_add]
    have hsh : (fun m : ℕ => f (m + 1 + k)) = fun m : ℕ => f (m + (k + 1)) := by
      funext m; congr 1; omega
    rw [hsh]
    abel

lemma deriv_Γ_all_ne_zero (D : RegularOrbitData) (j : ℤ) (t : ℝ) :
    deriv (D.Γ j) t ≠ 0 := by
  have hstep_iff : ∀ (j : ℤ) (t : ℝ),
      deriv (D.Γ_C (j + 1)) (t : ℂ) = 0 ↔ deriv (D.Γ_C j) (t : ℂ) = 0 := by
    intro j t
    have hd_j : HasDerivAt (D.Γ_C j) (deriv (D.Γ_C j) (t : ℂ)) (t : ℂ) :=
      (D.differentiable_Γ_C j (t : ℂ)).hasDerivAt
    have hd_s := hasDerivAt_comp_sineStepC D.K_seq j hd_j
    have hfun : D.Γ_C (j + 1) = fun w => sineStepC D.K_seq j (D.Γ_C j w) :=
      funext (D.Γ_C_step j)
    rw [hfun, hd_s.deriv]
    exact sineDerivAppC_eq_zero_iff D.K_seq j _ _
  intro hzero
  have hzeroC : deriv (D.Γ_C j) (t : ℂ) = 0 := by
    rw [← D.toC2_deriv_Γ j t, hzero]; simp [toC2]
  clear hzero
  have h0C : deriv (D.Γ_C 0) (t : ℂ) = 0 := by
    cases j with
    | ofNat n =>
      induction n with
      | zero => exact hzeroC
      | succ n ih =>
        apply ih
        have hcast : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
        rw [hcast] at hzeroC
        exact (hstep_iff (Int.ofNat n) t).mp hzeroC
    | negSucc k =>
      induction k with
      | zero =>
        have : Int.negSucc 0 + 1 = (0 : ℤ) := rfl
        have h1 := (hstep_iff (Int.negSucc 0) t).mpr hzeroC
        rwa [this] at h1
      | succ k ih =>
        apply ih
        have : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
        have h1 := (hstep_iff (Int.negSucc (k + 1)) t).mpr hzeroC
        rwa [this] at h1
  apply D.deriv_Γ_ne_zero t
  rw [D.deriv_Γ_eq_re2 0 t, h0C]
  rfl

/-- Normal convergence and global real-analyticity of `curveShearSeries B C` (`R23` Parts 1 & 2). -/
theorem curveShearSeries_summable_and_analytic {A : ℝ} {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A) (hB : B.det ≠ 0)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : B.det * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det) :
    (∀ t : ℝ, deriv (C.Γ 0) t ≠ 0 ∧
      Summable (fun i : ℕ => curveShearStep B C i t - tay4 (curveShearStep B C i) t)) ∧
    AnalyticOnNhd ℝ (curveShearSeries B C) univ := by
  let D := mkRegularOrbitData hA hB hz hreg hbr
  have hC_eq : ∀ i t, C.Γ i t = D.Γ i t :=
    canonicalCurve_unique hA hB hz hreg hbr C (mkCanonicalCurve hA hB hz hreg hbr)
  have hC_fun : ∀ i, C.Γ i = D.Γ i := fun i => funext (hC_eq i)
  -- Nonvanishing real velocity at all dates `j : ℤ` and all `t : ℝ`
  have hvel0_ne : ∀ t : ℝ, deriv (C.Γ 0) t ≠ 0 := by
    intro t; rw [hC_fun 0]; exact D.deriv_Γ_ne_zero t
  have hvel_all_ne : ∀ (j : ℤ) (t : ℝ), deriv (D.Γ j) t ≠ 0 := deriv_Γ_all_ne_zero D
  -- Define complexified velocity, quadratic form, complement, and shear step
  let u_C : ℤ → ℂ → ℂ × ℂ := fun j w => matAppC B (deriv (D.Γ_C j) w)
  let Q_C : ℤ → ℂ → ℂ := fun j w => (u_C j w).1 ^ 2 + (u_C j w).2 ^ 2
  let comp_C : ℤ → ℂ → ℂ × ℂ := fun j w =>
    matAppC B⁻¹ ((u_C j w).2 / Q_C j w, -(u_C j w).1 / Q_C j w)
  let U_C : ℕ → ℂ → ℂ := fun i w =>
    (B.det : ℂ) * det2C (comp_C ((i : ℤ) + 1) w)
      (sineDerivAppC D.K_seq (i : ℤ) (D.Γ_C (i : ℤ) w) (comp_C (i : ℤ) w))
  -- Entire holomorphy of `deriv (D.Γ_C j)`, `u_C j`, `Q_C j`
  have hdiff_dΓ : ∀ j : ℤ, Differentiable ℂ (deriv (D.Γ_C j)) := fun j =>
    differentiableOn_univ.mp ((D.differentiable_Γ_C j).differentiableOn.deriv isOpen_univ)
  have hdiff_u : ∀ j : ℤ, Differentiable ℂ (u_C j) := fun j =>
    (matAppCLM B).differentiable.comp (hdiff_dΓ j)
  have hdiff_Q : ∀ j : ℤ, Differentiable ℂ (Q_C j) := fun j => by
    have h1 : Differentiable ℂ (fun w => (u_C j w).1) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp (hdiff_u j)
    have h2 : Differentiable ℂ (fun w => (u_C j w).2) :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp (hdiff_u j)
    exact (h1.pow 2).add (h2.pow 2)
  have hdiff_comp : ∀ (j : ℤ) {S : Set ℂ},
      (∀ w ∈ S, Q_C j w ≠ 0) → DifferentiableOn ℂ (comp_C j) S := by
    intro j S hQ
    have h1 : DifferentiableOn ℂ (fun w => (u_C j w).1) S :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp (hdiff_u j)).differentiableOn
    have h2 : DifferentiableOn ℂ (fun w => (u_C j w).2) S :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp (hdiff_u j)).differentiableOn
    have hpair : DifferentiableOn ℂ (fun w => ((u_C j w).2 / Q_C j w, -(u_C j w).1 / Q_C j w)) S :=
      (h2.div (hdiff_Q j).differentiableOn hQ).prodMk
        (h1.neg.div (hdiff_Q j).differentiableOn hQ)
    exact (matAppCLM B⁻¹).differentiable.comp_differentiableOn hpair
  have hdiff_UC : ∀ (i : ℕ) {S : Set ℂ},
      (∀ w ∈ S, Q_C (i : ℤ) w ≠ 0) → (∀ w ∈ S, Q_C ((i : ℤ) + 1) w ≠ 0) →
      DifferentiableOn ℂ (U_C i) S := by
    intro i S hQ0 hQ1
    have hc0 := hdiff_comp (i : ℤ) hQ0
    have hc1 := hdiff_comp ((i : ℤ) + 1) hQ1
    have hΓ1 : DifferentiableOn ℂ (fun w => (D.Γ_C (i : ℤ) w).1) S :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp (D.differentiable_Γ_C (i : ℤ))).differentiableOn
    have hcos : DifferentiableOn ℂ (fun w => Complex.cos (D.Γ_C (i : ℤ) w).1) S :=
      Complex.differentiable_cos.comp_differentiableOn hΓ1
    have hc0_1 : DifferentiableOn ℂ (fun w => (comp_C (i : ℤ) w).1) S :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hc0
    have hc0_2 : DifferentiableOn ℂ (fun w => (comp_C (i : ℤ) w).2) S :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hc0
    have hc1_1 : DifferentiableOn ℂ (fun w => (comp_C ((i : ℤ) + 1) w).1) S :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hc1
    have hc1_2 : DifferentiableOn ℂ (fun w => (comp_C ((i : ℤ) + 1) w).2) S :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hc1
    have happ_1 : DifferentiableOn ℂ
        (fun w => (2 + (D.K_seq (i : ℤ) : ℂ) * Complex.cos (D.Γ_C (i : ℤ) w).1) *
          (comp_C (i : ℤ) w).1 - (comp_C (i : ℤ) w).2) S :=
      (((differentiableOn_const 2).add (hcos.const_mul _)).mul hc0_1).sub hc0_2
    have hdet : DifferentiableOn ℂ (fun w =>
        det2C (comp_C ((i : ℤ) + 1) w)
          (sineDerivAppC D.K_seq (i : ℤ) (D.Γ_C (i : ℤ) w) (comp_C (i : ℤ) w))) S :=
      (hc1_1.mul hc0_1).sub (hc1_2.mul happ_1)
    exact hdet.const_mul (B.det : ℂ)
  -- Real-axis agreement `U_C i (s : ℂ) = (curveShearStep B C i s : ℂ)` and `Q_C j (s : ℂ) ≠ 0`
  have hQ_real_ne : ∀ (j : ℤ) (s : ℝ), Q_C j (s : ℂ) ≠ 0 := by
    intro j s
    have hu_eq : u_C j (s : ℂ) = toC2 (matApp B (deriv (D.Γ j) s)) := by
      dsimp [u_C]; rw [← D.toC2_deriv_Γ j s, ← toC2_matApp]
    have hQ_eq : Q_C j (s : ℂ) = (normSq2 (matApp B (deriv (D.Γ j) s)) : ℂ) := by
      dsimp [Q_C]; rw [hu_eq]; simp [toC2, normSq2]
    rw [hQ_eq, Complex.ofReal_ne_zero]
    have hBy_ne : matApp B (deriv (D.Γ j) s) ≠ 0 := by
      intro h0
      apply hvel_all_ne j s
      rw [← matApp_inv_matApp hB (deriv (D.Γ j) s), h0]
      simp [matApp]
    exact (normSq2_pos_of_ne_zero hBy_ne).ne'
  have hUC_real : ∀ (i : ℕ) (s : ℝ), U_C i (s : ℂ) = (curveShearStep B C i s : ℂ) := by
    intro i s
    have hcomp_eq : ∀ j : ℤ, comp_C j (s : ℂ) = toC2 (curveCompSeq B C j s) := by
      intro j
      have hu_eq : u_C j (s : ℂ) = toC2 (matApp B (deriv (C.Γ j) s)) := by
        dsimp [u_C]; rw [hC_fun j, ← D.toC2_deriv_Γ j s, ← toC2_matApp]
      have hQ_eq : Q_C j (s : ℂ) = (normSq2 (matApp B (deriv (C.Γ j) s)) : ℂ) := by
        dsimp [Q_C]; rw [hu_eq]; simp [toC2, normSq2]
      dsimp [comp_C, curveCompSeq, frameComp, eucComp]
      rw [hu_eq, hQ_eq]
      apply Prod.ext <;> simp [matAppC, matApp, toC2]
    dsimp [U_C, curveShearStep]
    rw [hcomp_eq ((i : ℤ) + 1), hcomp_eq (i : ℤ), ← D.toC2_Γ (i : ℤ) s, ← hC_eq (i : ℤ) s]
    apply Complex.ext <;>
      simp [det2C, det2, sineDerivAppC, matApp, scheduleLiftDeriv, toC2, D, mkRegularOrbitData,
        scheduleKickSeq, ← Complex.ofReal_cos, sub_eq_add_neg]
  have htay4_eq : ∀ (i : ℕ) (w : ℂ),
      (∀ ζ ∈ ball (0 : ℂ) (1 / 2), Q_C (i : ℤ) ζ ≠ 0 ∧ Q_C ((i : ℤ) + 1) ζ ≠ 0) →
      tay4C (U_C i) w =
        ∑ k ∈ Finset.range 5,
          (((iteratedDeriv k (curveShearStep B C i) 0 : ℝ) : ℂ) / (Nat.factorial k : ℂ)) * w ^ k := by
    -- Actually, for EVERY `i : ℕ`, `Q_C (i : ℤ) 0 ≠ 0` and `Q_C (i + 1) 0 ≠ 0`, so `U_C i` IS
    -- holomorphic on SOME small `ball 0 δ_i`, hence `iteratedDeriv k (U_C i) 0 = (iteratedDeriv k (curveShearStep B C i) 0 : ℂ)` ALWAYS!
    intro i w _
    have hopen : IsOpen {ζ : ℂ | Q_C (i : ℤ) ζ ≠ 0 ∧ Q_C ((i : ℤ) + 1) ζ ≠ 0} :=
      ((isOpen_compl_singleton.preimage (hdiff_Q (i : ℤ)).continuous).inter
        (isOpen_compl_singleton.preimage (hdiff_Q ((i : ℤ) + 1)).continuous))
    have h0_mem : (0 : ℂ) ∈ {ζ : ℂ | Q_C (i : ℤ) ζ ≠ 0 ∧ Q_C ((i : ℤ) + 1) ζ ≠ 0} := by
      simpa using ⟨hQ_real_ne (i : ℤ) 0, hQ_real_ne ((i : ℤ) + 1) 0⟩
    obtain ⟨δ_i, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
    have hhol_i : DifferentiableOn ℂ (U_C i) (ball (0 : ℂ) δ_i) :=
      hdiff_UC i (fun ζ hζ => (hball_sub hζ).1) (fun ζ hζ => (hball_sub hζ).2)
    have him_i : ∀ s ∈ Ioo ((0 : ℝ) - δ_i) (0 + δ_i), (U_C i (s : ℂ)).im = 0 := by
      intro s _; rw [hUC_real]; simp
    have hre_i : ∀ s ∈ Ioo ((0 : ℝ) - δ_i) (0 + δ_i),
        curveShearStep B C i s = (U_C i (s : ℂ)).re := by
      intro s _; rw [hUC_real]; simp
    have hiter := iteratedDeriv_real_of_holo hδ_pos hhol_i him_i hre_i
    dsimp [tay4C]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0_in : (0 : ℝ) ∈ Ioo ((0 : ℝ) - δ_i) (0 + δ_i) := ⟨by linarith, by linarith⟩
    have hkeq : ((iteratedDeriv k (curveShearStep B C i) 0 : ℝ) : ℂ) = iteratedDeriv k (U_C i) 0 := by
      rw [(hiter k).2.2 0 h0_in]
      apply Complex.ext
      · simp
      · simpa using ((hiter k).2.1 0 h0_in).symm
    rw [hkeq]
  -- Growing-disk tail estimate for `U_C i` (`i ≥ N_tail`) on `ball 0 R_i`, `R_i = exp (0.80 χ i)`!
  obtain ⟨N_g, C_g, hCg0, hgrow⟩ := D.growing_disk_deriv_bound
  obtain ⟨c_B, C_B, hcB_pos, hCB_pos, hB_lo, hB_hi, hBinv_hi⟩ := exists_frame_lower_bound hB
  have hlim_close : Tendsto (fun i : ℕ =>
      (C_B * C_g) * Real.exp (-(13 / 100) * D.χ * (i : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (13 / 100) * D.χ)
      (by linarith [D.χ_pos])).const_mul (C_B * C_g)
  have hlim_im : Tendsto (fun i : ℕ =>
      (D.K₀ + C_g) * Real.exp (-(19 / 100) * D.χ * (i : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (19 / 100) * D.χ)
      (by linarith [D.χ_pos])).const_mul (D.K₀ + C_g)
  obtain ⟨N_c, hN_c⟩ := Filter.eventually_atTop.mp
    (hlim_close.eventually (gt_mem_nhds (by
      have := D.one_le_K₀; positivity : 0 < (1 / 8) * c_B * D.K₀⁻¹)))
  obtain ⟨N_im, hN_im⟩ := Filter.eventually_atTop.mp
    (hlim_im.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  set N_tail := max (max N_g N_c) N_im
  -- Bound `Q_C j w ≠ 0` and `‖comp_C j w‖ ≤ C_comp * exp (1.01 χ j)` for `j ≥ N_tail` on `ball 0 R_j`
  set C_comp := (8 * C_B ^ 2 * D.K₀) / (c_B ^ 2 * D.K₀⁻¹ ^ 2)
  have hcomp_tail : ∀ j ≥ N_tail,
      let R_j := Real.exp ((80 / 100) * D.χ * (j : ℝ))
      ∀ w ∈ ball (0 : ℂ) R_j,
        Q_C (j : ℤ) w ≠ 0 ∧
        ‖comp_C (j : ℤ) w‖ ≤ C_comp * Real.exp ((103 / 100) * D.χ * (j : ℝ)) := by
    intro j hj R_j w hw
    have hj_g : N_g ≤ j := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hj)
    have hj_c : N_c ≤ j := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hj)
    have herr_d := hgrow j hj_g w hw
    have herr_u : ‖u_C (j : ℤ) w - toC2 (matApp B (D.Y_seq j))‖ ≤
        (1 / 8) * norm2 (matApp B (D.Y_seq j)) := by
      have hu_sub : u_C (j : ℤ) w - toC2 (matApp B (D.Y_seq j)) =
          matAppC B (deriv (D.Γ_C (j : ℤ)) w - toC2 (D.Y_seq j)) := by
        dsimp [u_C]; rw [toC2_matApp, ← matAppC_sub]
      rw [hu_sub]
      have h1 : ‖matAppC B (deriv (D.Γ_C (j : ℤ)) w - toC2 (D.Y_seq j))‖ ≤
          (C_B * C_g) * Real.exp (-(114 / 100) * D.χ * (j : ℝ)) := by
        calc ‖matAppC B (deriv (D.Γ_C (j : ℤ)) w - toC2 (D.Y_seq j))‖
            ≤ C_B * ‖deriv (D.Γ_C (j : ℤ)) w - toC2 (D.Y_seq j)‖ := hB_hi _
          _ ≤ C_B * (C_g * Real.exp (-(114 / 100) * D.χ * (j : ℝ))) :=
              mul_le_mul_of_nonneg_left herr_d hCB_pos.le
          _ = _ := by ring
      have h2 : (C_B * C_g) * Real.exp (-(114 / 100) * D.χ * (j : ℝ)) =
          ((C_B * C_g) * Real.exp (-(13 / 100) * D.χ * (j : ℝ))) *
          Real.exp ((-D.χ - D.eps) * (j : ℝ)) := by
        rw [show -(114 / 100) * D.χ * (j : ℝ) =
          -(13 / 100) * D.χ * (j : ℝ) + (-D.χ - D.eps) * (j : ℝ) by
          dsimp [RegularOrbitData.eps]; ring, Real.exp_add]
        ring
      have h3 : ((1 / 8) * c_B * D.K₀⁻¹) * Real.exp ((-D.χ - D.eps) * (j : ℝ)) ≤
          (1 / 8) * norm2 (matApp B (D.Y_seq j)) := by
        calc ((1 / 8) * c_B * D.K₀⁻¹) * Real.exp ((-D.χ - D.eps) * (j : ℝ))
            = (1 / 8) * (c_B * (D.K₀⁻¹ * Real.exp ((-D.χ - D.eps) * (j : ℝ)))) := by ring
          _ ≤ (1 / 8) * (c_B * norm2 (D.Y_seq j)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (D.Y_seq_ge j) hcB_pos.le)
                (by norm_num)
          _ ≤ (1 / 8) * norm2 (matApp B (D.Y_seq j)) :=
              mul_le_mul_of_nonneg_left (hB_lo (D.Y_seq j)) (by norm_num)
      refine h1.trans ?_
      rw [h2]
      exact (mul_le_mul_of_nonneg_right (hN_c j hj_c).le (Real.exp_nonneg _)).trans h3
    have hQ_lo := norm_quad_ge_of_close herr_u
    have hBy_lo : c_B * D.K₀⁻¹ * Real.exp (-(101 / 100) * D.χ * (j : ℝ)) ≤
        norm2 (matApp B (D.Y_seq j)) := by
      have hexp_eq : (-D.χ - D.eps) * (j : ℝ) = -(101 / 100) * D.χ * (j : ℝ) := by
        dsimp [RegularOrbitData.eps]; ring
      calc c_B * D.K₀⁻¹ * Real.exp (-(101 / 100) * D.χ * (j : ℝ))
          = c_B * (D.K₀⁻¹ * Real.exp ((-D.χ - D.eps) * (j : ℝ))) := by rw [hexp_eq]; ring
        _ ≤ c_B * norm2 (D.Y_seq j) := mul_le_mul_of_nonneg_left (D.Y_seq_ge j) hcB_pos.le
        _ ≤ norm2 (matApp B (D.Y_seq j)) := hB_lo _
    have hQ_pos_lo : (1 / 4) * (c_B ^ 2 * D.K₀⁻¹ ^ 2) *
        Real.exp (-(202 / 100) * D.χ * (j : ℝ)) ≤ ‖Q_C (j : ℤ) w‖ := by
      have hsq : (c_B * D.K₀⁻¹ * Real.exp (-(101 / 100) * D.χ * (j : ℝ))) ^ 2 ≤
          normSq2 (matApp B (D.Y_seq j)) := by
        rw [← sq_norm2]
        rw [sq, sq]
        exact mul_self_le_mul_self (by have := D.one_le_K₀; positivity) hBy_lo
      have hexp2 : (c_B * D.K₀⁻¹ * Real.exp (-(101 / 100) * D.χ * (j : ℝ))) ^ 2 =
          (c_B ^ 2 * D.K₀⁻¹ ^ 2) * Real.exp (-(202 / 100) * D.χ * (j : ℝ)) := by
        rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]; congr 1; push_cast; ring_nf
      rw [hexp2] at hsq
      refine (le_trans ?_ hQ_lo)
      linarith
    have hQ_ne : Q_C (j : ℤ) w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hQ_pos_lo
      have : 0 < (1 / 4) * (c_B ^ 2 * D.K₀⁻¹ ^ 2) * Real.exp (-(202 / 100) * D.χ * (j : ℝ)) := by
        have := D.one_le_K₀; positivity
      linarith
    refine ⟨hQ_ne, ?_⟩
    have hu_hi : ‖u_C (j : ℤ) w‖ ≤ 2 * C_B * D.K₀ * Real.exp (-(99 / 100) * D.χ * (j : ℝ)) := by
      have hBy_hi : norm2 (matApp B (D.Y_seq j)) ≤
          2 * C_B * D.K₀ * Real.exp (-(99 / 100) * D.χ * (j : ℝ)) := by
        have h1 : norm2 (matApp B (D.Y_seq j)) ≤ 2 * ‖toC2 (matApp B (D.Y_seq j))‖ :=
          eucNorm2_le_two_mul_norm_toC2 _
        have h2 : ‖toC2 (matApp B (D.Y_seq j))‖ ≤ C_B * norm2 (D.Y_seq j) := by
          rw [toC2_matApp]
          exact (hB_hi _).trans (mul_le_mul_of_nonneg_left (norm_toC2_le_eucNorm2 _) hCB_pos.le)
        have hexp_eq : (-D.χ + D.eps) * (j : ℝ) = -(99 / 100) * D.χ * (j : ℝ) := by
          dsimp [RegularOrbitData.eps]; ring
        calc norm2 (matApp B (D.Y_seq j)) ≤ 2 * (C_B * norm2 (D.Y_seq j)) := by linarith
          _ ≤ 2 * (C_B * (D.K₀ * Real.exp ((-D.χ + D.eps) * (j : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (D.Y_seq_le j) hCB_pos.le)
                (by norm_num)
          _ = _ := by rw [hexp_eq]; ring
      have htri : ‖u_C (j : ℤ) w‖ ≤
          ‖u_C (j : ℤ) w - toC2 (matApp B (D.Y_seq j))‖ + ‖toC2 (matApp B (D.Y_seq j))‖ := by
        simpa using norm_add_le (u_C (j : ℤ) w - toC2 (matApp B (D.Y_seq j)))
          (toC2 (matApp B (D.Y_seq j)))
      have htoC_tight : ‖toC2 (matApp B (D.Y_seq j))‖ ≤
          C_B * D.K₀ * Real.exp (-(99 / 100) * D.χ * (j : ℝ)) := by
        rw [toC2_matApp]
        have hexp_eq : (-D.χ + D.eps) * (j : ℝ) = -(99 / 100) * D.χ * (j : ℝ) := by
          dsimp [RegularOrbitData.eps]; ring
        calc ‖matAppC B (toC2 (D.Y_seq j))‖ ≤ C_B * ‖toC2 (D.Y_seq j)‖ := hB_hi _
          _ ≤ C_B * norm2 (D.Y_seq j) :=
              mul_le_mul_of_nonneg_left (norm_toC2_le_eucNorm2 _) hCB_pos.le
          _ ≤ C_B * (D.K₀ * Real.exp ((-D.χ + D.eps) * (j : ℝ))) :=
              mul_le_mul_of_nonneg_left (D.Y_seq_le j) hCB_pos.le
          _ = _ := by rw [hexp_eq]; ring
      have : 0 ≤ C_B * D.K₀ * Real.exp (-(99 / 100) * D.χ * (j : ℝ)) := by
        have := D.one_le_K₀; positivity
      linarith
    have hpair_bd : ‖((u_C (j : ℤ) w).2 / Q_C (j : ℤ) w, -(u_C (j : ℤ) w).1 / Q_C (j : ℤ) w)‖ ≤
        ‖u_C (j : ℤ) w‖ / ‖Q_C (j : ℤ) w‖ := by
      rw [Prod.norm_def]
      apply max_le
      · rw [norm_div]; exact div_le_div_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      · rw [norm_div, norm_neg]; exact div_le_div_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hden_pos : 0 < (1 / 4) * (c_B ^ 2 * D.K₀⁻¹ ^ 2) *
        Real.exp (-(202 / 100) * D.χ * (j : ℝ)) := by
      have := D.one_le_K₀; positivity
    calc ‖comp_C (j : ℤ) w‖
        ≤ C_B * (‖u_C (j : ℤ) w‖ / ‖Q_C (j : ℤ) w‖) :=
          (hBinv_hi _).trans (mul_le_mul_of_nonneg_left hpair_bd hCB_pos.le)
      _ ≤ C_B * ((2 * C_B * D.K₀ * Real.exp (-(99 / 100) * D.χ * (j : ℝ))) /
            ((1 / 4) * (c_B ^ 2 * D.K₀⁻¹ ^ 2) * Real.exp (-(202 / 100) * D.χ * (j : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ hCB_pos.le
          exact div_le_div₀ (by have := D.one_le_K₀; positivity) hu_hi hden_pos hQ_pos_lo
      _ = (C_comp * Real.exp (-(99 / 100) * D.χ * (j : ℝ))) /
            Real.exp (-(202 / 100) * D.χ * (j : ℝ)) := by
          dsimp [C_comp]
          have hcB_ne : c_B ≠ 0 := hcB_pos.ne'
          have hK_ne : D.K₀⁻¹ ≠ 0 := inv_ne_zero (lt_of_lt_of_le zero_lt_one D.one_le_K₀).ne'
          field_simp [hcB_ne, hK_ne]
          ring
      _ = C_comp * Real.exp ((103 / 100) * D.χ * (j : ℝ)) := by
          rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  -- Bound `U_C i` on `ball 0 R_i` for `i ≥ N_tail`
  set C_U := 2 * |B.det| * (3 + D.K_max * Real.exp 1) * C_comp ^ 2 *
    Real.exp ((103 / 100) * D.χ)
  have hCU_nn : 0 ≤ C_U := by
    have := D.one_le_K₀; have := D.K_max_nonneg
    dsimp [C_U, C_comp]; positivity
  have hUC_tail : ∀ i ≥ N_tail,
      let R_i := Real.exp ((80 / 100) * D.χ * (i : ℝ))
      DifferentiableOn ℂ (U_C i) (ball (0 : ℂ) R_i) ∧
      ∀ w ∈ ball (0 : ℂ) R_i,
        ‖U_C i w‖ ≤ C_U * Real.exp ((206 / 100) * D.χ * (i : ℝ)) := by
    intro i hi R_i
    have hi1 : N_tail ≤ i + 1 := le_trans hi (Nat.le_succ i)
    have hRi_le_next : R_i ≤ Real.exp ((80 / 100) * D.χ * ((i + 1 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [D.χ_pos]
    have hcast1 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; rfl
    have hQ0 : ∀ w ∈ ball (0 : ℂ) R_i, Q_C (i : ℤ) w ≠ 0 :=
      fun w hw => (hcomp_tail i hi w hw).1
    have hQ1 : ∀ w ∈ ball (0 : ℂ) R_i, Q_C ((i : ℤ) + 1) w ≠ 0 := by
      intro w hw
      rw [← hcast1]
      exact (hcomp_tail (i + 1) hi1 w (ball_subset_ball hRi_le_next hw)).1
    refine ⟨hdiff_UC i hQ0 hQ1, fun w hw => ?_⟩
    -- Bound `‖Complex.cos (D.Γ_C i w).1‖ ≤ Real.exp 1` by integrating `deriv (D.Γ_C i)` on `[0, 1]`!
    have hcos_le : ‖Complex.cos (D.Γ_C (i : ℤ) w).1‖ ≤ Real.exp 1 := by
      have hi_g : N_g ≤ i := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hi)
      have hi_im : N_im ≤ i := le_trans (le_max_right _ _) hi
      have hder_seg : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => D.Γ_C (i : ℤ) ((u : ℂ) * w))
            (w • deriv (D.Γ_C (i : ℤ)) ((s : ℂ) * w)) s ∧
          ‖w • deriv (D.Γ_C (i : ℤ)) ((s : ℂ) * w)‖ ≤
            R_i * ((D.K₀ + C_g) * Real.exp (-(99 / 100) * D.χ * (i : ℝ))) := by
        intro s hs
        have hsw : (s : ℂ) * w ∈ ball (0 : ℂ) R_i := by
          rw [mem_ball, dist_zero_right] at hw ⊢
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
          have hRi_pos : 0 < R_i := Real.exp_pos _
          calc s * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg w)
            _ < R_i := by simpa using hw
        have hdC : HasDerivAt (D.Γ_C (i : ℤ)) (deriv (D.Γ_C (i : ℤ)) ((s : ℂ) * w)) ((s : ℂ) * w) :=
          (D.differentiable_Γ_C (i : ℤ) _).hasDerivAt
        have hdR : HasDerivAt (fun u : ℝ => D.Γ_C (i : ℤ) ((u : ℂ) * w))
            (w • deriv (D.Γ_C (i : ℤ)) ((s : ℂ) * w)) s := by
          rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
          rw [Asymptotics.isLittleO_iff] at hdC ⊢
          intro ε hε
          by_cases hw0 : w = 0
          · refine Eventually.of_forall fun h => ?_
            simp [hw0]
            exact mul_nonneg hε.le (abs_nonneg h)
          · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
            have hlim : Tendsto (fun h : ℝ => (h : ℂ) * w) (𝓝 0) (𝓝 0) := by
              simpa using (Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)).mul_const w
            filter_upwards [hlim.eventually (hdC (div_pos hε hw_pos))] with h hh
            have hpt : ((s + h : ℝ) : ℂ) * w = (s : ℂ) * w + (h : ℂ) * w := by push_cast; ring
            have hsm : h • (w • deriv (D.Γ_C (i : ℤ)) ((s : ℂ) * w)) =
                ((h : ℂ) * w) • deriv (D.Γ_C (i : ℤ)) ((s : ℂ) * w) := by
              rw [← Complex.coe_smul, smul_smul]
            rw [hpt, hsm]
            refine hh.trans (le_of_eq ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            field_simp [hw_pos.ne']
        refine ⟨hdR, ?_⟩
        rw [norm_smul]
        have hw_le : ‖w‖ ≤ R_i := (mem_ball.mp hw |> fun h => by simpa using h.le)
        have h1 := hgrow i hi_g ((s : ℂ) * w) hsw
        have h2 : ‖toC2 (D.Y_seq i)‖ ≤ D.K₀ * Real.exp (-(99 / 100) * D.χ * (i : ℝ)) := by
          have hexp_eq : (-D.χ + D.eps) * (i : ℝ) = -(99 / 100) * D.χ * (i : ℝ) := by
            dsimp [RegularOrbitData.eps]; ring
          exact (norm_toC2_le_eucNorm2 _).trans ((D.Y_seq_le i).trans (le_of_eq (by rw [hexp_eq])))
        have h3 : Real.exp (-(114 / 100) * D.χ * (i : ℝ)) ≤
            Real.exp (-(99 / 100) * D.χ * (i : ℝ)) :=
          Real.exp_le_exp.mpr (by have := Nat.cast_nonneg (α := ℝ) i; nlinarith [D.χ_pos])
        have hder_le : ‖deriv (D.Γ_C (i : ℤ)) ((s : ℂ) * w)‖ ≤
            (D.K₀ + C_g) * Real.exp (-(99 / 100) * D.χ * (i : ℝ)) := by
          have htri : ‖deriv (D.Γ_C (i : ℤ)) ((s : ℂ) * w)‖ ≤
              ‖deriv (D.Γ_C (i : ℤ)) ((s : ℂ) * w) - toC2 (D.Y_seq i)‖ + ‖toC2 (D.Y_seq i)‖ := by
            simpa using norm_add_le (deriv (D.Γ_C (i : ℤ)) ((s : ℂ) * w) - toC2 (D.Y_seq i))
              (toC2 (D.Y_seq i))
          have h1' : ‖deriv (D.Γ_C (i : ℤ)) ((s : ℂ) * w) - toC2 (D.Y_seq i)‖ ≤
              C_g * Real.exp (-(99 / 100) * D.χ * (i : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left h3 hCg0)
          linarith
        exact mul_le_mul hw_le hder_le (norm_nonneg _) (Real.exp_nonneg _)
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => (hder_seg s hs).1.hasDerivWithinAt)
        (fun s hs => (hder_seg s hs).2) (convex_Icc 0 1)
        (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
      have hdisp1 : ‖D.Γ_C (i : ℤ) w - D.Γ_C (i : ℤ) 0‖ ≤ 1 := by
        have hm1 : ‖D.Γ_C (i : ℤ) ((1 : ℂ) * w) - D.Γ_C (i : ℤ) ((0 : ℂ) * w)‖ ≤
            (D.K₀ + C_g) * Real.exp (-(19 / 100) * D.χ * (i : ℝ)) := by
          refine hmv.trans (le_of_eq ?_)
          have hnorm1 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
          rw [hnorm1, mul_one]
          dsimp [R_i]
          rw [show Real.exp ((80 / 100) * D.χ * (i : ℝ)) *
              ((D.K₀ + C_g) * Real.exp (-(99 / 100) * D.χ * (i : ℝ))) =
              (D.K₀ + C_g) * (Real.exp ((80 / 100) * D.χ * (i : ℝ)) *
                Real.exp (-(99 / 100) * D.χ * (i : ℝ))) by ring, ← Real.exp_add]
          congr 2; ring
        rw [one_mul, zero_mul] at hm1
        exact hm1.trans (hN_im i hi_im).le
      have him_le1 : |(D.Γ_C (i : ℤ) w).1.im| ≤ 1 := by
        have h0_im : (D.Γ_C (i : ℤ) 0).1.im = 0 := by
          simpa using (D.Γ_C_im_zero (i : ℤ) 0).1
        calc |(D.Γ_C (i : ℤ) w).1.im|
            = |((D.Γ_C (i : ℤ) w - D.Γ_C (i : ℤ) 0).1).im| := by simp [h0_im]
          _ ≤ ‖(D.Γ_C (i : ℤ) w - D.Γ_C (i : ℤ) 0).1‖ := Complex.abs_im_le_norm _
          _ ≤ ‖D.Γ_C (i : ℤ) w - D.Γ_C (i : ℤ) 0‖ := le_max_left _ _
          _ ≤ 1 := hdisp1
      exact norm_complex_cos_le_exp_one him_le1
    -- Bound `‖sineDerivAppC ... (comp_C i w)‖` and `‖det2C ...‖`
    have hc0_bd := (hcomp_tail i hi w hw).2
    have hc1_bd : ‖comp_C ((i : ℤ) + 1) w‖ ≤
        (C_comp * Real.exp ((103 / 100) * D.χ)) * Real.exp ((103 / 100) * D.χ * (i : ℝ)) := by
      rw [← hcast1]
      refine ((hcomp_tail (i + 1) hi1 w (ball_subset_ball hRi_le_next hw)).2).trans (le_of_eq ?_)
      push_cast
      rw [show (103 / 100) * D.χ * ((i : ℝ) + 1) =
        (103 / 100) * D.χ + (103 / 100) * D.χ * (i : ℝ) by ring, Real.exp_add]
      ring
    have happ_bd : ‖sineDerivAppC D.K_seq (i : ℤ) (D.Γ_C (i : ℤ) w) (comp_C (i : ℤ) w)‖ ≤
        (3 + D.K_max * Real.exp 1) * ‖comp_C (i : ℤ) w‖ := by
      set v := comp_C (i : ℤ) w
      have hv1 : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
      have hv2 : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
      rw [Prod.norm_def]
      apply max_le
      · have hK : ‖(D.K_seq (i : ℤ) : ℂ)‖ ≤ D.K_max := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact D.K_bound i
        have hcoef : ‖(2 : ℂ) + (D.K_seq (i : ℤ) : ℂ) * Complex.cos (D.Γ_C (i : ℤ) w).1‖ ≤
            2 + D.K_max * Real.exp 1 := by
          calc ‖(2 : ℂ) + (D.K_seq (i : ℤ) : ℂ) * Complex.cos (D.Γ_C (i : ℤ) w).1‖
              ≤ ‖(2 : ℂ)‖ + ‖(D.K_seq (i : ℤ) : ℂ) * Complex.cos (D.Γ_C (i : ℤ) w).1‖ := norm_add_le _ _
            _ ≤ 2 + D.K_max * Real.exp 1 := by
                rw [Complex.norm_ofNat, norm_mul]
                linarith [mul_le_mul hK hcos_le (norm_nonneg _) D.K_max_nonneg]
        calc ‖((2 : ℂ) + (D.K_seq (i : ℤ) : ℂ) * Complex.cos (D.Γ_C (i : ℤ) w).1) * v.1 - v.2‖
            ≤ ‖((2 : ℂ) + (D.K_seq (i : ℤ) : ℂ) * Complex.cos (D.Γ_C (i : ℤ) w).1) * v.1‖ + ‖v.2‖ :=
              norm_sub_le _ _
          _ ≤ (2 + D.K_max * Real.exp 1) * ‖v‖ + ‖v‖ := by
              rw [norm_mul]
              exact add_le_add (mul_le_mul hcoef hv1 (norm_nonneg _)
                (by have := D.K_max_nonneg; positivity)) hv2
          _ = (3 + D.K_max * Real.exp 1) * ‖v‖ := by ring
      · calc ‖v.1‖ ≤ 1 * ‖v‖ := by simpa using hv1
          _ ≤ (3 + D.K_max * Real.exp 1) * ‖v‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
              have := D.K_max_nonneg; linarith [mul_nonneg this (Real.exp_nonneg 1)]
    have hdetC_le : ∀ a b : ℂ × ℂ, ‖det2C a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
      intro a b
      have ha1 : ‖a.1‖ ≤ ‖a‖ := le_max_left _ _
      have ha2 : ‖a.2‖ ≤ ‖a‖ := le_max_right _ _
      have hb1 : ‖b.1‖ ≤ ‖b‖ := le_max_left _ _
      have hb2 : ‖b.2‖ ≤ ‖b‖ := le_max_right _ _
      dsimp [det2C]
      calc ‖a.1 * b.2 - a.2 * b.1‖
          ≤ ‖a.1 * b.2‖ + ‖a.2 * b.1‖ := norm_sub_le _ _
        _ = ‖a.1‖ * ‖b.2‖ + ‖a.2‖ * ‖b.1‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ := add_le_add
            (mul_le_mul ha1 hb2 (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul ha2 hb1 (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖a‖ * ‖b‖ := by ring
    dsimp [U_C]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hCC0 : 0 ≤ C_comp := by have := D.one_le_K₀; dsimp [C_comp]; positivity
    calc |B.det| * ‖det2C (comp_C ((i : ℤ) + 1) w)
            (sineDerivAppC D.K_seq (i : ℤ) (D.Γ_C (i : ℤ) w) (comp_C (i : ℤ) w))‖
        ≤ |B.det| * (2 * ‖comp_C ((i : ℤ) + 1) w‖ *
            ((3 + D.K_max * Real.exp 1) * ‖comp_C (i : ℤ) w‖)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (hdetC_le _ _).trans (mul_le_mul_of_nonneg_left happ_bd (by positivity))
      _ ≤ |B.det| * (2 * ((C_comp * Real.exp ((103 / 100) * D.χ)) *
              Real.exp ((103 / 100) * D.χ * (i : ℝ))) *
            ((3 + D.K_max * Real.exp 1) * (C_comp * Real.exp ((103 / 100) * D.χ * (i : ℝ))))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have h3_nn : 0 ≤ 3 + D.K_max * Real.exp 1 := by
            have := D.K_max_nonneg; positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hc1_bd (by norm_num))
            (mul_le_mul_of_nonneg_left hc0_bd h3_nn) (by positivity) (by positivity)
      _ = C_U * (Real.exp ((103 / 100) * D.χ * (i : ℝ)) *
            Real.exp ((103 / 100) * D.χ * (i : ℝ))) := by dsimp [C_U]; ring
      _ = C_U * Real.exp ((206 / 100) * D.χ * (i : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
  -- Complex Taylor-corrected summand `g_C i w`
  let g_C : ℕ → ℂ → ℂ := fun i w =>
    U_C i w - ∑ k ∈ Finset.range 5,
      (((iteratedDeriv k (curveShearStep B C i) 0 : ℝ) : ℂ) / (Nat.factorial k : ℂ)) * w ^ k
  have hgC_real : ∀ (i : ℕ) (s : ℝ),
      g_C i (s : ℂ) = ((curveShearStep B C i s - tay4 (curveShearStep B C i) s : ℝ) : ℂ) := by
    intro i s
    dsimp [g_C, tay4]
    rw [hUC_real]
    push_cast
    rfl
  -- Uniform exponential tail bound for `g_C i` on any fixed ball `ball 0 r` (`r > 0`)!
  have hgC_tail_ball : ∀ (r : ℝ), 0 < r →
      ∃ N_r : ℕ, ∀ i ≥ N_r, ∀ w ∈ ball (0 : ℂ) r,
        DifferentiableOn ℂ (g_C i) (ball (0 : ℂ) r) ∧
        ‖g_C i w‖ ≤ (5000 * C_U * r ^ 5) * Real.exp (-(194 / 100) * D.χ * (i : ℝ)) := by
    intro r hr
    have hR_grow : Tendsto (fun i : ℕ =>
        Real.exp ((80 / 100) * D.χ * (i : ℝ)) / 2) atTop atTop := by
      have h1 : Tendsto (fun i : ℕ => (80 / 100) * D.χ * (i : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith [D.χ_pos])
      exact (Real.tendsto_exp_atTop.comp h1).atTop_div_const (by norm_num)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hR_grow.eventually_ge_atTop (max r 1))
    refine ⟨max N_tail N₁, fun i hi w hw => ?_⟩
    have hi_t : N_tail ≤ i := le_trans (le_max_left _ _) hi
    have hi_1 : N₁ ≤ i := le_trans (le_max_right _ _) hi
    set R_i := Real.exp ((80 / 100) * D.χ * (i : ℝ))
    have hr_le : r ≤ R_i / 2 := (le_max_left r 1).trans (hN₁ i hi_1)
    have h1_le : 1 ≤ R_i / 2 := (le_max_right r 1).trans (hN₁ i hi_1)
    have hUC_i := hUC_tail i hi_t
    have hUC_1 : DifferentiableOn ℂ (U_C i) (ball (0 : ℂ) R_i) := hUC_i.1
    have hpoly_diff : DifferentiableOn ℂ
        (fun ζ : ℂ => ∑ k ∈ Finset.range 5,
          (((iteratedDeriv k (curveShearStep B C i) 0 : ℝ) : ℂ) / (Nat.factorial k : ℂ)) * ζ ^ k)
        (ball (0 : ℂ) r) := by
      have hfn : (fun ζ : ℂ => ∑ k ∈ Finset.range 5,
          (((iteratedDeriv k (curveShearStep B C i) 0 : ℝ) : ℂ) / (Nat.factorial k : ℂ)) * ζ ^ k) =
          ∑ k ∈ Finset.range 5, fun ζ : ℂ =>
            (((iteratedDeriv k (curveShearStep B C i) 0 : ℝ) : ℂ) / (Nat.factorial k : ℂ)) * ζ ^ k := by
        ext ζ; simp
      rw [hfn]
      refine DifferentiableOn.sum fun k _ => ?_
      exact ((differentiable_id.pow k).const_mul _).differentiableOn
    have hg_diff : DifferentiableOn ℂ (g_C i) (ball (0 : ℂ) r) :=
      (hUC_1.mono (ball_subset_ball (by linarith))).sub hpoly_diff
    refine ⟨hg_diff, ?_⟩
    have hhalf_sub : ball (0 : ℂ) (1 / 2) ⊆ ball (0 : ℂ) R_i :=
      ball_subset_ball (by linarith)
    have htay_eq := htay4_eq i w fun ζ hζ =>
      ⟨(hcomp_tail i hi_t ζ (hhalf_sub hζ)).1, by
        have hcast1 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; rfl
        have hRi_next : R_i ≤ Real.exp ((80 / 100) * D.χ * ((i + 1 : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by push_cast; nlinarith [D.χ_pos])
        rw [← hcast1]
        exact (hcomp_tail (i + 1) (le_trans hi_t (Nat.le_succ i)) ζ
          (ball_subset_ball hRi_next (hhalf_sub hζ))).1⟩
    have hg_eq : g_C i w = U_C i w - tay4C (U_C i) w := by
      dsimp [g_C]; rw [htay_eq]
    rw [hg_eq]
    have hbd_tay := norm_sub_tay4C_le (Real.exp_pos _)
      (mul_nonneg hCU_nn (Real.exp_nonneg _)) hUC_i.1 hUC_i.2
      (ball_subset_ball hr_le hw)
    have hw_r : ‖w‖ ≤ r := (mem_ball.mp hw |> fun h => by simpa using h.le)
    calc ‖U_C i w - tay4C (U_C i) w‖
        ≤ (5000 * (C_U * Real.exp ((206 / 100) * D.χ * (i : ℝ)))) * (‖w‖ / R_i) ^ 5 := hbd_tay
      _ ≤ (5000 * (C_U * Real.exp ((206 / 100) * D.χ * (i : ℝ)))) * (r / R_i) ^ 5 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (div_nonneg (norm_nonneg w) (Real.exp_nonneg _))
            (div_le_div_of_nonneg_right hw_r (Real.exp_nonneg _)) 5
      _ = (5000 * C_U * r ^ 5) *
            (Real.exp ((206 / 100) * D.χ * (i : ℝ)) / R_i ^ 5) := by
          rw [div_pow]; ring
      _ = (5000 * C_U * r ^ 5) * Real.exp (-(194 / 100) * D.χ * (i : ℝ)) := by
          dsimp [R_i]
          rw [← Real.exp_natCast_mul, ← Real.exp_sub]
          congr 2; push_cast; ring
  -- Deduce Part (a): `deriv (C.Γ 0) t ≠ 0` and `Summable` at every `t : ℝ`,
  -- and Part (b): `AnalyticOnNhd ℝ (curveShearSeries B C) univ`!
  have hsum_real : ∀ t : ℝ,
      Summable (fun i : ℕ => curveShearStep B C i t - tay4 (curveShearStep B C i) t) := by
    intro t
    set r := |t| + 1
    have hr : 0 < r := by dsimp [r]; positivity
    have ht_b : (t : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp [r]; linarith
    obtain ⟨N_r, hN_r⟩ := hgC_tail_ball r hr
    rw [← summable_nat_add_iff N_r]
    have hexp_sum : Summable (fun m : ℕ =>
        (5000 * C_U * r ^ 5) *
          Real.exp (-(194 / 100) * D.χ * ((m + N_r : ℕ) : ℝ))) := by
      have hbase : Summable (fun m : ℕ => Real.exp (-((194 / 100) * D.χ) * (m : ℝ))) := by
        have hlt1 : Real.exp (-((194 / 100) * D.χ)) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith [D.χ_pos])
        have hconv : (fun m : ℕ => Real.exp (-((194 / 100) * D.χ) * (m : ℝ))) =
            fun m : ℕ => (Real.exp (-((194 / 100) * D.χ))) ^ m := by
          funext m; rw [← Real.exp_natCast_mul]; ring_nf
        rw [hconv]
        exact summable_geometric_of_lt_one (Real.exp_nonneg _) hlt1
      have hshift := (summable_nat_add_iff N_r).mpr hbase
      refine (hshift.mul_left (5000 * C_U * r ^ 5)).congr fun m => ?_
      ring_nf
    refine Summable.of_norm_bounded hexp_sum fun m => ?_
    have h1 := (hN_r (m + N_r) (Nat.le_add_left N_r m) (t : ℂ) ht_b).2
    rw [hgC_real, Complex.norm_real] at h1
    exact h1
  refine ⟨fun t => ⟨hvel0_ne t, hsum_real t⟩, ?_⟩
  -- Prove `AnalyticAt ℝ (curveShearSeries B C) t₀` for every `t₀ ∈ univ`!
  intro t₀ _
  set r := |t₀| + 2
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨N_r, hN_r⟩ := hgC_tail_ball r hr
  -- Find common radius `δ ∈ (0, 1)` around `(t₀ : ℂ)` where `Q_C i w ≠ 0` and `Q_C (i + 1) w ≠ 0` for all `i < N_r`
  have hopen_fin : IsOpen {w : ℂ | ∀ i ∈ Finset.range N_r,
      Q_C (i : ℤ) w ≠ 0 ∧ Q_C ((i : ℤ) + 1) w ≠ 0} := by
    have hopen_m : ∀ m : ℕ, IsOpen {w : ℂ | ∀ i ∈ Finset.range m,
        Q_C (i : ℤ) w ≠ 0 ∧ Q_C ((i : ℤ) + 1) w ≠ 0} := by
      intro m
      induction m with
      | zero =>
        simp
      | succ m ihm =>
        have hEq : {w : ℂ | ∀ i ∈ Finset.range (m + 1),
            Q_C (i : ℤ) w ≠ 0 ∧ Q_C ((i : ℤ) + 1) w ≠ 0} =
            {w : ℂ | ∀ i ∈ Finset.range m, Q_C (i : ℤ) w ≠ 0 ∧ Q_C ((i : ℤ) + 1) w ≠ 0} ∩
            ({w : ℂ | Q_C (m : ℤ) w ≠ 0} ∩ {w : ℂ | Q_C ((m : ℤ) + 1) w ≠ 0}) := by
          ext w
          simp only [Finset.mem_range, mem_inter_iff, Nat.lt_succ_iff_lt_or_eq]
          change (∀ i, i < m ∨ i = m → Q_C (i : ℤ) w ≠ 0 ∧ Q_C ((i : ℤ) + 1) w ≠ 0) ↔
            (∀ i < m, Q_C (i : ℤ) w ≠ 0 ∧ Q_C ((i : ℤ) + 1) w ≠ 0) ∧
            (Q_C (m : ℤ) w ≠ 0 ∧ Q_C ((m : ℤ) + 1) w ≠ 0)
          constructor
          · intro h; exact ⟨fun i hi => h i (Or.inl hi), h m (Or.inr rfl)⟩
          · rintro ⟨h1, h2⟩ i (hi | hEq_i)
            · exact h1 i hi
            · subst hEq_i; exact h2
        rw [hEq]
        exact ihm.inter ((isOpen_compl_singleton.preimage (hdiff_Q (m : ℤ)).continuous).inter
          (isOpen_compl_singleton.preimage (hdiff_Q ((m : ℤ) + 1)).continuous))
    exact hopen_m N_r
  have ht₀_mem : (t₀ : ℂ) ∈ {w : ℂ | ∀ i ∈ Finset.range N_r,
      Q_C (i : ℤ) w ≠ 0 ∧ Q_C ((i : ℤ) + 1) w ≠ 0} :=
    fun i _ => ⟨hQ_real_ne (i : ℤ) t₀, hQ_real_ne ((i : ℤ) + 1) t₀⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hopen_fin (t₀ : ℂ) ht₀_mem
  set δ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  have hball_in_r : ∀ z ∈ ball (0 : ℂ) δ, (t₀ : ℂ) + z ∈ ball (0 : ℂ) r := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz ⊢
    calc ‖(t₀ : ℂ) + z‖ ≤ ‖(t₀ : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ < |t₀| + 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          linarith [lt_of_lt_of_le hz (min_le_right δ₀ 1)]
      _ < r := by dsimp [r]; linarith
  -- Split `curveShearSeries` into finite sum `< N_r` + tail `≥ N_r` translated by `(t₀ : ℂ)`!
  let F_fin : ℂ → ℂ := fun z => ∑ i ∈ Finset.range N_r, g_C i ((t₀ : ℂ) + z)
  let F_tail : ℂ → ℂ := fun z => ∑' m : ℕ, g_C (m + N_r) ((t₀ : ℂ) + z)
  have hF_fin_diff : DifferentiableOn ℂ F_fin (ball (0 : ℂ) δ) := by
    have hfn_fin : F_fin = ∑ i ∈ Finset.range N_r, fun z : ℂ => g_C i ((t₀ : ℂ) + z) := by
      ext z; simp [F_fin]
    rw [hfn_fin]
    refine DifferentiableOn.sum fun i hi => ?_
    have hshift : Differentiable ℂ (fun z : ℂ => (t₀ : ℂ) + z) :=
      (differentiable_const (t₀ : ℂ)).add differentiable_id
    have hmaps : MapsTo (fun z : ℂ => (t₀ : ℂ) + z) (ball (0 : ℂ) δ) (ball (t₀ : ℂ) δ₀) := by
      intro z hz
      rw [mem_ball, dist_zero_right] at hz
      rw [mem_ball, dist_self_add_left]
      exact lt_of_lt_of_le hz (min_le_left δ₀ 1)
    have hUC_loc : DifferentiableOn ℂ (U_C i) (ball (t₀ : ℂ) δ₀) :=
      hdiff_UC i (fun w hw => (hδ₀_sub hw i hi).1) (fun w hw => (hδ₀_sub hw i hi).2)
    have hpoly_loc : DifferentiableOn ℂ
        (fun w : ℂ => ∑ k ∈ Finset.range 5,
          (((iteratedDeriv k (curveShearStep B C i) 0 : ℝ) : ℂ) / (Nat.factorial k : ℂ)) * w ^ k)
        (ball (t₀ : ℂ) δ₀) := by
      have hfn_p : (fun w : ℂ => ∑ k ∈ Finset.range 5,
          (((iteratedDeriv k (curveShearStep B C i) 0 : ℝ) : ℂ) / (Nat.factorial k : ℂ)) * w ^ k) =
          ∑ k ∈ Finset.range 5, fun w : ℂ =>
            (((iteratedDeriv k (curveShearStep B C i) 0 : ℝ) : ℂ) / (Nat.factorial k : ℂ)) * w ^ k := by
        ext w; simp
      rw [hfn_p]
      exact DifferentiableOn.sum fun k _ => ((differentiable_id.pow k).const_mul _).differentiableOn
    exact (hUC_loc.sub hpoly_loc).comp hshift.differentiableOn hmaps
  have hF_tail_diff : DifferentiableOn ℂ F_tail (ball (0 : ℂ) δ) := by
    have hu_sum : Summable (fun m : ℕ =>
        (5000 * C_U * r ^ 5) *
          Real.exp (-(194 / 100) * D.χ * ((m + N_r : ℕ) : ℝ))) := by
      have hbase : Summable (fun m : ℕ => Real.exp (-((194 / 100) * D.χ) * (m : ℝ))) := by
        have hlt1 : Real.exp (-((194 / 100) * D.χ)) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith [D.χ_pos])
        have hconv : (fun m : ℕ => Real.exp (-((194 / 100) * D.χ) * (m : ℝ))) =
            fun m : ℕ => (Real.exp (-((194 / 100) * D.χ))) ^ m := by
          funext m; rw [← Real.exp_natCast_mul]; ring_nf
        rw [hconv]
        exact summable_geometric_of_lt_one (Real.exp_nonneg _) hlt1
      have hshift := (summable_nat_add_iff N_r).mpr hbase
      refine (hshift.mul_left (5000 * C_U * r ^ 5)).congr fun m => ?_
      ring_nf
    exact differentiableOn_ball_tsum_C hδ_pos
      (h := fun m z => g_C (m + N_r) ((t₀ : ℂ) + z))
      (fun m => by
        have hshift : Differentiable ℂ (fun z : ℂ => (t₀ : ℂ) + z) :=
          (differentiable_const (t₀ : ℂ)).add differentiable_id
        have hg_m := (hN_r (m + N_r) (Nat.le_add_left N_r m) 0 (mem_ball_self hr)).1
        exact hg_m.comp hshift.differentiableOn hball_in_r)
      hu_sum
      (fun m z hz => (hN_r (m + N_r) (Nat.le_add_left N_r m) ((t₀ : ℂ) + z) (hball_in_r z hz)).2)
  have htot_anaC : AnalyticAt ℂ (fun z => F_fin z + F_tail z) 0 :=
    ((hF_fin_diff.add hF_tail_diff).analyticAt (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)))
  -- Restrict `z = (s : ℂ) - (t₀ : ℂ)` and take `.re`!
  let sh : ℝ → ℂ := fun s => (s : ℂ) - (t₀ : ℂ)
  have hshift_anaR : AnalyticAt ℝ sh t₀ :=
    (Complex.ofRealCLM.analyticAt t₀).sub (analyticAt_const (v := (t₀ : ℂ)))
  have hcomp_anaR : AnalyticAt ℝ (fun s : ℝ => (F_fin (sh s) + F_tail (sh s)).re) t₀ := by
    have h0_eq : sh t₀ = 0 := sub_self _
    have h1 : AnalyticAt ℝ (fun z : ℂ => F_fin z + F_tail z) (sh t₀) := by
      rw [h0_eq]; exact htot_anaC.restrictScalars
    exact (Complex.reCLM.analyticAt _).comp (h1.comp hshift_anaR)
  refine hcomp_anaR.congr (Eventually.of_forall fun s => ?_)
  -- For every `s : ℝ`, `(F_fin (s - t₀) + F_tail (s - t₀)).re = curveShearSeries B C s`!
  have hpt : (t₀ : ℂ) + sh s = (s : ℂ) := by dsimp [sh]; ring
  dsimp [F_fin, F_tail, curveShearSeries]
  simp_rw [hpt, hgC_real]
  have hsum_s := hsum_real s
  have hre_fin : (∑ i ∈ Finset.range N_r,
      ((curveShearStep B C i s - tay4 (curveShearStep B C i) s : ℝ) : ℂ)).re =
      ∑ i ∈ Finset.range N_r, (curveShearStep B C i s - tay4 (curveShearStep B C i) s) := by
    simp
  have hre_tail : (∑' m : ℕ,
      ((curveShearStep B C (m + N_r) s - tay4 (curveShearStep B C (m + N_r)) s : ℝ) : ℂ)).re =
      ∑' m : ℕ, (curveShearStep B C (m + N_r) s - tay4 (curveShearStep B C (m + N_r)) s) := by
    have hst := (summable_nat_add_iff N_r).mpr hsum_s
    have hC_hs : HasSum (fun m : ℕ =>
        ((curveShearStep B C (m + N_r) s - tay4 (curveShearStep B C (m + N_r)) s : ℝ) : ℂ))
        ((∑' m : ℕ, (curveShearStep B C (m + N_r) s -
          tay4 (curveShearStep B C (m + N_r)) s) : ℝ) : ℂ) :=
      Complex.ofRealCLM.hasSum hst.hasSum
    rw [hC_hs.tsum_eq]
    simp
  rw [hre_fin, hre_tail, sum_range_add_tsum_nat_add hsum_s N_r]

/-! ### 4. Absolute convergence and linearity of `scheduleSignedSecant` -/

/-- Exact backward `SL(2, ℝ)` matrix inverse of `scheduleLiftDeriv` (`det = 1`). -/
lemma det_scheduleLiftDeriv (A : ℝ) (d : SineSchedule) (j : ℤ) (z : ℝ × ℝ) :
    (scheduleLiftDeriv A d j z).det = 1 := by
  simp [scheduleLiftDeriv, Matrix.det_fin_two]

lemma scheduleLiftDeriv_inv_eq_sl2Inv (A : ℝ) (d : SineSchedule) (j : ℤ) (z : ℝ × ℝ) :
    (scheduleLiftDeriv A d j z)⁻¹ = sl2Inv (scheduleLiftDeriv A d j z) := by
  rw [inv_eq_matInv2 (by rw [det_scheduleLiftDeriv]; exact one_ne_zero)]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [matInv2, sl2Inv, det_scheduleLiftDeriv]

/-- Linearity of `scheduleVarPast` in `(V₀, a)`. -/
lemma scheduleVarPast_linear (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ)
    (V₁ V₂ : ℝ × ℝ) (a₁ a₂ c₁ c₂ : ℝ) (k : ℕ) :
    scheduleVarPast A d i₀ z₀ (c₁ • V₁ + c₂ • V₂) (c₁ * a₁ + c₂ * a₂) k =
      c₁ • scheduleVarPast A d i₀ z₀ V₁ a₁ k +
      c₂ • scheduleVarPast A d i₀ z₀ V₂ a₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scheduleVarPast, ih]
    set M_inv := (scheduleLiftDeriv A d (i₀ + -((k + 1 : ℕ) : ℤ))
      (scheduleTwoSidedOrb A d i₀ z₀ (-((k + 1 : ℕ) : ℤ))))⁻¹
    apply Prod.ext <;> (simp [matApp]; ring)

/-- Linearity of `scheduleSecantTerm` in `(V₀, a)`. -/
lemma scheduleSecantTerm_linear (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ e₀ : ℝ × ℝ)
    (V₁ V₂ : ℝ × ℝ) (a₁ a₂ c₁ c₂ : ℝ) (k : ℕ) :
    scheduleSecantTerm A d i₀ z₀ e₀ (c₁ • V₁ + c₂ • V₂) (c₁ * a₁ + c₂ * a₂) k =
      c₁ * scheduleSecantTerm A d i₀ z₀ e₀ V₁ a₁ k +
      c₂ * scheduleSecantTerm A d i₀ z₀ e₀ V₂ a₂ k := by
  simp only [scheduleSecantTerm, scheduleVarPast_linear]
  simp [scheduleLiftDeriv2, det2]
  ring

/-- Past frame bounds, `scheduleVarPast` growth, absolute convergence, and linearity of
`scheduleSignedSecant` at any regular point (`R23` Part 3). -/
theorem scheduleSignedSecant_summable_and_linear {A : ℝ} {d : SineSchedule}
    (hA : 0 < A) {i₀ : Fin d.period} {z_x e_x y_x : ℝ × ℝ} {χ_x d₀ : ℝ}
    (hd₀ : d₀ ≠ 0)
    (hreg_x : IsScheduleRegular A d (i₀, radianLiftProj z_x) e_x y_x χ_x)
    (hbr_x : d₀ * det2 e_x y_x = 1) :
    (∀ (V : ℝ × ℝ) (a : ℝ),
      Summable (scheduleSecantTerm A d i₀.val z_x e_x V a)) ∧
    (∀ (V₁ V₂ : ℝ × ℝ) (a₁ a₂ c₁ c₂ : ℝ),
      scheduleSignedSecant A d i₀.val z_x e_x (c₁ • V₁ + c₂ • V₂) (c₁ * a₁ + c₂ * a₂) =
        c₁ * scheduleSignedSecant A d i₀.val z_x e_x V₁ a₁ +
        c₂ * scheduleSignedSecant A d i₀.val z_x e_x V₂ a₂) := by
  -- Extract past exponential bounds for `e_{-k}` (rate `-χ_x`) and `y_{-k}` (rate `+χ_x`)
  set ε := χ_x / 100
  have hχ_pos : 0 < χ_x := hreg_x.1
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let e_past : ℕ → ℝ × ℝ := scheduleVecPast A d i₀.val z_x e_x
  let y_past : ℕ → ℝ × ℝ := scheduleVecPast A d i₀.val z_x y_x
  have hdet_past : ∀ k : ℕ, d₀ * det2 (e_past k) (y_past k) = 1 := by
    intro k
    induction k with
    | zero => exact hbr_x
    | succ k ih =>
      dsimp [e_past, y_past, scheduleVecPast]
      rw [det2_matApp, det_inv_of_det_ne_zero (by rw [det_scheduleLiftDeriv]; exact one_ne_zero),
        det_scheduleLiftDeriv, inv_one, one_mul]
      exact ih
  have he_rate : Tendsto (fun k : ℕ => Real.log (norm2 (e_past k)) / (k : ℝ))
      atTop (𝓝 (-χ_x)) := by
    have h := hreg_x.2.2.2.2.1
    refine h.congr fun k => ?_
    rw [cocycleProdGen_inv_eq_scheduleVecPast A d (i₀, radianLiftProj z_x) z_x e_x rfl k]
  have hy_rate : Tendsto (fun k : ℕ => Real.log (norm2 (y_past k)) / (k : ℝ))
      atTop (𝓝 χ_x) := by
    have h := hreg_x.2.2.2.2.2
    refine h.congr fun k => ?_
    rw [cocycleProdGen_inv_eq_scheduleVecPast A d (i₀, radianLiftProj z_x) z_x y_x rfl k]
  -- Build uniform constant `K ≥ 1` with `norm2 (e_past k) ≤ K * exp ((-0.99 χ_x) k)`
  -- and `norm2 (y_past k) ≤ K * exp ((1.01 χ_x) k)`
  have he_ev := Filter.eventually_atTop.mp (he_rate.eventually (gt_mem_nhds (by linarith : -χ_x < -χ_x + ε)))
  have hy_ev := Filter.eventually_atTop.mp (hy_rate.eventually (gt_mem_nhds (by linarith : χ_x < χ_x + ε)))
  obtain ⟨N₁, hN₁⟩ := he_ev
  obtain ⟨N₂, hN₂⟩ := hy_ev
  set N := max (max N₁ N₂) 1
  let pterm : ℕ → ℝ := fun m =>
    norm2 (e_past m) * Real.exp (-((-χ_x + ε) * (m : ℝ))) +
    norm2 (y_past m) * Real.exp (-((χ_x + ε) * (m : ℝ)))
  have hpt_nn : ∀ m, 0 ≤ pterm m := fun m =>
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
  set K := 1 + ∑ m ∈ Finset.range N, pterm m
  have hK1 : 1 ≤ K := by
    have : 0 ≤ ∑ m ∈ Finset.range N, pterm m := Finset.sum_nonneg fun m _ => hpt_nn m
    dsimp [K]; linarith
  have he_le : ∀ k : ℕ, norm2 (e_past k) ≤ K * Real.exp (-(99 / 100) * χ_x * (k : ℝ)) := by
    intro k
    have hexp_eq : (-χ_x + ε) * (k : ℝ) = -(99 / 100) * χ_x * (k : ℝ) := by dsimp [ε]; ring
    rw [← hexp_eq]
    by_cases hk : k < N
    · have hs := Finset.single_le_sum (fun m _ => hpt_nn m) (Finset.mem_range.mpr hk)
      have h1 : norm2 (e_past k) * Real.exp (-((-χ_x + ε) * (k : ℝ))) ≤ K := by
        have : 0 ≤ norm2 (y_past k) * Real.exp (-((χ_x + ε) * (k : ℝ))) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
        dsimp [K, pterm] at hs ⊢; linarith
      calc norm2 (e_past k)
          = (norm2 (e_past k) * Real.exp (-((-χ_x + ε) * (k : ℝ)))) *
              Real.exp ((-χ_x + ε) * (k : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ K * Real.exp ((-χ_x + ε) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    · have hkN : N ≤ k := not_lt.mp hk
      have hk1 : N₁ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hkN)
      have hpos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hkN))
      have he_ne : e_past k ≠ 0 := by
        intro h0; have := hdet_past k; simp [h0, det2] at this
      have hlt := (div_lt_iff₀ hpos).mp (hN₁ k hk1)
      have hexp : norm2 (e_past k) ≤ Real.exp ((-χ_x + ε) * (k : ℝ)) := by
        rw [← Real.exp_log (norm2_pos_of_ne_zero he_ne)]
        exact Real.exp_le_exp.mpr hlt.le
      calc norm2 (e_past k) ≤ 1 * Real.exp ((-χ_x + ε) * (k : ℝ)) := by simpa using hexp
        _ ≤ K * Real.exp ((-χ_x + ε) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hK1 (Real.exp_nonneg _)
  have hy_le : ∀ k : ℕ, norm2 (y_past k) ≤ K * Real.exp ((101 / 100) * χ_x * (k : ℝ)) := by
    intro k
    have hexp_eq : (χ_x + ε) * (k : ℝ) = (101 / 100) * χ_x * (k : ℝ) := by dsimp [ε]; ring
    rw [← hexp_eq]
    by_cases hk : k < N
    · have hs := Finset.single_le_sum (fun m _ => hpt_nn m) (Finset.mem_range.mpr hk)
      have h1 : norm2 (y_past k) * Real.exp (-((χ_x + ε) * (k : ℝ))) ≤ K := by
        have : 0 ≤ norm2 (e_past k) * Real.exp (-((-χ_x + ε) * (k : ℝ))) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
        dsimp [K, pterm] at hs ⊢; linarith
      calc norm2 (y_past k)
          = (norm2 (y_past k) * Real.exp (-((χ_x + ε) * (k : ℝ)))) *
              Real.exp ((χ_x + ε) * (k : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ K * Real.exp ((χ_x + ε) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    · have hkN : N ≤ k := not_lt.mp hk
      have hk2 : N₂ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hkN)
      have hpos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hkN))
      have hy_ne : y_past k ≠ 0 := by
        intro h0; have := hdet_past k; simp [h0, det2] at this
      have hlt := (div_lt_iff₀ hpos).mp (hN₂ k hk2)
      have hexp : norm2 (y_past k) ≤ Real.exp ((χ_x + ε) * (k : ℝ)) := by
        rw [← Real.exp_log (norm2_pos_of_ne_zero hy_ne)]
        exact Real.exp_le_exp.mpr hlt.le
      calc norm2 (y_past k) ≤ 1 * Real.exp ((χ_x + ε) * (k : ℝ)) := by simpa using hexp
        _ ≤ K * Real.exp ((χ_x + ε) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hK1 (Real.exp_nonneg _)
  -- Prove summability of `scheduleSecantTerm A d i₀.val z_x e_x V a` for any `(V, a)`!
  obtain ⟨d_max, hd1, hd_bd⟩ := entry_bound d
  have hsum_all : ∀ (V : ℝ × ℝ) (a : ℝ),
      Summable (scheduleSecantTerm A d i₀.val z_x e_x V a) := by
    intro V a
    let V_past : ℕ → ℝ × ℝ := scheduleVarPast A d i₀.val z_x V a
    -- Resolve `V_past k` in `(e_past k, y_past k)`!
    let α_V : ℕ → ℝ := fun k => d₀ * det2 (V_past k) (y_past k)
    let β_V : ℕ → ℝ := fun k => d₀ * det2 (e_past k) (V_past k)
    have hV_cramer : ∀ k : ℕ, V_past k = (α_V k) • e_past k + (β_V k) • y_past k := by
      intro k
      have hbr_k := hdet_past k
      apply Prod.ext
      · have : α_V k * (e_past k).1 + β_V k * (y_past k).1 =
            (V_past k).1 * (d₀ * det2 (e_past k) (y_past k)) := by
          dsimp [α_V, β_V, det2]; ring
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [this, hbr_k, mul_one]
      · have : α_V k * (e_past k).2 + β_V k * (y_past k).2 =
            (V_past k).2 * (d₀ * det2 (e_past k) (y_past k)) := by
          dsimp [α_V, β_V, det2]; ring
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [this, hbr_k, mul_one]
    -- One-step recurrence for `α_V` and `β_V`:
    -- `V_{k+1} = M⁻¹ (V_k - b_k)`, `e_{k+1} = M⁻¹ e_k`, `y_{k+1} = M⁻¹ y_k`, `det M⁻¹ = 1`,
    -- so `α_V (k + 1) = α_V k - d₀ * det2 b_k (y_past k)` and `β_V (k + 1) = β_V k - d₀ * det2 (e_past k) b_k`!
    set B_force := |a| * A * d_max
    have hα_bd : ∀ k : ℕ,
        |α_V k| ≤ 2 * |d₀| * K * norm2 V +
          (2 * |d₀| * K * B_force) * ∑ j ∈ Finset.range k, Real.exp ((101 / 100) * χ_x * (j : ℝ)) := by
      intro k
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        dsimp [α_V, V_past, scheduleVarPast]
        rw [abs_mul]
        calc |d₀| * |det2 V (y_past 0)|
            ≤ |d₀| * (2 * norm2 V * norm2 (y_past 0)) :=
              mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
          _ ≤ |d₀| * (2 * norm2 V * K) := by
              have hV_nn : 0 ≤ norm2 V := Real.sqrt_nonneg _
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              exact mul_le_mul_of_nonneg_left (by simpa using hy_le 0) (by positivity)
          _ = 2 * |d₀| * K * norm2 V := by ring
      | succ k ih =>
        let j : ℤ := -((k + 1 : ℕ) : ℤ)
        let zj := scheduleTwoSidedOrb A d i₀.val z_x j
        let b_j : ℝ × ℝ := (a * A * d.entry (i₀.val + j).natAbs * Real.sin zj.1, 0)
        have hstep_α : α_V (k + 1) = α_V k - d₀ * det2 b_j (y_past k) := by
          dsimp [α_V, V_past, y_past, scheduleVarPast, scheduleVecPast]
          have hdet_inv : ((scheduleLiftDeriv A d (i₀.val + j) zj)⁻¹).det = 1 := by
            rw [det_inv_of_det_ne_zero (by rw [det_scheduleLiftDeriv]; exact one_ne_zero),
              det_scheduleLiftDeriv, inv_one]
          have h1 := det2_matApp ((scheduleLiftDeriv A d (i₀.val + j) zj)⁻¹)
            (scheduleVarPast A d i₀.val z_x V a k - b_j)
            (scheduleVecPast A d i₀.val z_x y_x k)
          dsimp [j, zj, b_j] at hdet_inv h1 ⊢
          rw [h1, hdet_inv, one_mul]
          simp [det2]; ring
        have hbj_le : norm2 b_j ≤ B_force := by
          dsimp [b_j, B_force]
          simp only [norm2, normSq2, sq, zero_mul, add_zero, Real.sqrt_mul_self_eq_abs,
            abs_mul, abs_of_pos hA]
          have hsin1 : |Real.sin zj.1| ≤ 1 := Real.abs_sin_le_one _
          calc |a| * A * |d.entry (i₀.val + j).natAbs| * |Real.sin zj.1|
              ≤ |a| * A * d_max * 1 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (hd_bd _) (by positivity))
                  hsin1 (abs_nonneg _) (by positivity)
            _ = |a| * A * d_max := mul_one _
        have hterm_k : |d₀ * det2 b_j (y_past k)| ≤
            (2 * |d₀| * K * B_force) * Real.exp ((101 / 100) * χ_x * (k : ℝ)) := by
          rw [abs_mul]
          calc |d₀| * |det2 b_j (y_past k)|
              ≤ |d₀| * (2 * norm2 b_j * norm2 (y_past k)) :=
                mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
            _ ≤ |d₀| * (2 * B_force * (K * Real.exp ((101 / 100) * χ_x * (k : ℝ)))) := by
                apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                exact mul_le_mul (mul_le_mul_of_nonneg_left hbj_le (by norm_num)) (hy_le k)
                  (Real.sqrt_nonneg _) (by dsimp [B_force]; positivity)
            _ = _ := by ring
        rw [hstep_α, Finset.sum_range_succ]
        calc |α_V k - d₀ * det2 b_j (y_past k)|
            ≤ |α_V k| + |d₀ * det2 b_j (y_past k)| := abs_sub _ _
          _ ≤ _ := by linarith
    have hβ_bd : ∀ k : ℕ,
        |β_V k| ≤ 2 * |d₀| * K * norm2 V +
          (2 * |d₀| * K * B_force) * (1 - Real.exp (-(99 / 100) * χ_x))⁻¹ := by
      have hrat_lt : Real.exp (-(99 / 100) * χ_x) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      have hβ_ind : ∀ k : ℕ,
          |β_V k| ≤ 2 * |d₀| * K * norm2 V +
            (2 * |d₀| * K * B_force) * ∑ j ∈ Finset.range k, (Real.exp (-(99 / 100) * χ_x)) ^ j := by
        intro k
        induction k with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
          dsimp [β_V, V_past, scheduleVarPast]
          rw [abs_mul]
          calc |d₀| * |det2 (e_past 0) V|
              ≤ |d₀| * (2 * norm2 (e_past 0) * norm2 V) :=
                mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
            _ ≤ |d₀| * (2 * K * norm2 V) := by
                apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (by simpa using he_le 0) (by norm_num))
                  (Real.sqrt_nonneg _)
            _ = 2 * |d₀| * K * norm2 V := by ring
        | succ k ih =>
          let j : ℤ := -((k + 1 : ℕ) : ℤ)
          let zj := scheduleTwoSidedOrb A d i₀.val z_x j
          let b_j : ℝ × ℝ := (a * A * d.entry (i₀.val + j).natAbs * Real.sin zj.1, 0)
          have hstep_β : β_V (k + 1) = β_V k - d₀ * det2 (e_past k) b_j := by
            dsimp [β_V, V_past, e_past, scheduleVarPast, scheduleVecPast]
            have hdet_inv : ((scheduleLiftDeriv A d (i₀.val + j) zj)⁻¹).det = 1 := by
              rw [det_inv_of_det_ne_zero (by rw [det_scheduleLiftDeriv]; exact one_ne_zero),
                det_scheduleLiftDeriv, inv_one]
            have h1 := det2_matApp ((scheduleLiftDeriv A d (i₀.val + j) zj)⁻¹)
              (scheduleVecPast A d i₀.val z_x e_x k)
              (scheduleVarPast A d i₀.val z_x V a k - b_j)
            dsimp [j, zj, b_j] at hdet_inv h1 ⊢
            rw [h1, hdet_inv, one_mul]
            simp [det2]; ring
          have hbj_le : norm2 b_j ≤ B_force := by
            dsimp [b_j, B_force]
            simp only [norm2, normSq2, sq, zero_mul, add_zero, Real.sqrt_mul_self_eq_abs,
              abs_mul, abs_of_pos hA]
            calc |a| * A * |d.entry (i₀.val + j).natAbs| * |Real.sin zj.1|
                ≤ |a| * A * d_max * 1 := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left (hd_bd _) (by positivity))
                    (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
              _ = |a| * A * d_max := mul_one _
          have hterm_k : |d₀ * det2 (e_past k) b_j| ≤
              (2 * |d₀| * K * B_force) * (Real.exp (-(99 / 100) * χ_x)) ^ k := by
            have hexp_pow : Real.exp (-(99 / 100) * χ_x * (k : ℝ)) =
                (Real.exp (-(99 / 100) * χ_x)) ^ k := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
            rw [abs_mul, ← hexp_pow]
            calc |d₀| * |det2 (e_past k) b_j|
                ≤ |d₀| * (2 * norm2 (e_past k) * norm2 b_j) :=
                  mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
              _ ≤ |d₀| * (2 * (K * Real.exp (-(99 / 100) * χ_x * (k : ℝ))) * B_force) := by
                  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (he_le k) (by norm_num)) hbj_le
                    (Real.sqrt_nonneg _) (by positivity)
              _ = _ := by ring
          rw [hstep_β, Finset.sum_range_succ]
          calc |β_V k - d₀ * det2 (e_past k) b_j|
              ≤ |β_V k| + |d₀ * det2 (e_past k) b_j| := abs_sub _ _
            _ ≤ _ := by linarith
      intro k
      refine (hβ_ind k).trans ?_
      have hgeom : ∑ j ∈ Finset.range k, (Real.exp (-(99 / 100) * χ_x)) ^ j ≤
          (1 - Real.exp (-(99 / 100) * χ_x))⁻¹ := by
        rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat_lt]
        exact Summable.sum_le_tsum (Finset.range k) (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)
          (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat_lt)
      have hBf0 : 0 ≤ 2 * |d₀| * K * B_force := by dsimp [B_force]; positivity
      linarith [mul_le_mul_of_nonneg_left hgeom hBf0]
    -- Combine `hV_cramer`, `hα_bd`, `hβ_bd` to get `norm2 (V_past k) ≤ C_V * exp (1.01 χ_x k)`!
    set C_V := (2 * |d₀| * K ^ 2 * norm2 V) +
      (2 * |d₀| * K ^ 2 * B_force) * (Real.exp ((101 / 100) * χ_x) - 1)⁻¹ +
      (2 * |d₀| * K ^ 2 * norm2 V +
        (2 * |d₀| * K ^ 2 * B_force) * (1 - Real.exp (-(99 / 100) * χ_x))⁻¹)
    have hV_bd : ∀ k : ℕ, norm2 (V_past k) ≤ C_V * Real.exp ((101 / 100) * χ_x * (k : ℝ)) := by
      intro k
      rw [hV_cramer k]
      refine (norm2_add_le _ _).trans ?_
      rw [norm2_smul, norm2_smul]
      -- Bound `∑_{j < k} exp (1.01 χ_x j) ≤ (exp (1.01 χ_x) - 1)⁻¹ * exp (1.01 χ_x k)`
      have hq1 : 1 < Real.exp ((101 / 100) * χ_x) :=
        Real.one_lt_exp_iff.mpr (by linarith)
      have hsum_grow : ∑ j ∈ Finset.range k, Real.exp ((101 / 100) * χ_x * (j : ℝ)) ≤
          (Real.exp ((101 / 100) * χ_x) - 1)⁻¹ * Real.exp ((101 / 100) * χ_x * (k : ℝ)) := by
        have hpow_eq : ∀ j : ℕ, Real.exp ((101 / 100) * χ_x * (j : ℝ)) =
            (Real.exp ((101 / 100) * χ_x)) ^ j := fun j => by
          rw [← Real.exp_natCast_mul]; congr 1; ring
        simp_rw [hpow_eq]
        rw [geom_sum_eq hq1.ne', div_eq_mul_inv, mul_comm _ (_ - 1)⁻¹]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))
        rw [← hpow_eq k]
        linarith
      have h1 : |α_V k| * norm2 (e_past k) ≤
          ((2 * |d₀| * K ^ 2 * norm2 V) +
            (2 * |d₀| * K ^ 2 * B_force) * (Real.exp ((101 / 100) * χ_x) - 1)⁻¹) *
            Real.exp ((101 / 100) * χ_x * (k : ℝ)) := by
        have he_1 : norm2 (e_past k) ≤ K := by
          have : Real.exp (-(99 / 100) * χ_x * (k : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by have := Nat.cast_nonneg (α := ℝ) k; nlinarith)
          exact (he_le k).trans (mul_le_of_le_one_right (by linarith) this)
        have hα_k : |α_V k| ≤ 2 * |d₀| * K * norm2 V +
            (2 * |d₀| * K * B_force) *
              ((Real.exp ((101 / 100) * χ_x) - 1)⁻¹ * Real.exp ((101 / 100) * χ_x * (k : ℝ))) := by
          have hBf0 : 0 ≤ 2 * |d₀| * K * B_force := by dsimp [B_force]; positivity
          linarith [hα_bd k, mul_le_mul_of_nonneg_left hsum_grow hBf0]
        have hexp_ge1 : 1 ≤ Real.exp ((101 / 100) * χ_x * (k : ℝ)) :=
          Real.one_le_exp_iff.mpr (by have := Nat.cast_nonneg (α := ℝ) k; nlinarith)
        have hV_nn : 0 ≤ norm2 V := Real.sqrt_nonneg _
        have hV0 : 0 ≤ 2 * |d₀| * K ^ 2 * norm2 V := by positivity
        calc |α_V k| * norm2 (e_past k)
            ≤ (2 * |d₀| * K * norm2 V +
                (2 * |d₀| * K * B_force) *
                  ((Real.exp ((101 / 100) * χ_x) - 1)⁻¹ *
                    Real.exp ((101 / 100) * χ_x * (k : ℝ)))) * K :=
              mul_le_mul hα_k he_1 (Real.sqrt_nonneg _) (le_trans (abs_nonneg _) hα_k)
          _ = (2 * |d₀| * K ^ 2 * norm2 V) * 1 +
              ((2 * |d₀| * K ^ 2 * B_force) * (Real.exp ((101 / 100) * χ_x) - 1)⁻¹) *
                Real.exp ((101 / 100) * χ_x * (k : ℝ)) := by ring
          _ ≤ (2 * |d₀| * K ^ 2 * norm2 V) * Real.exp ((101 / 100) * χ_x * (k : ℝ)) +
              ((2 * |d₀| * K ^ 2 * B_force) * (Real.exp ((101 / 100) * χ_x) - 1)⁻¹) *
                Real.exp ((101 / 100) * χ_x * (k : ℝ)) := by
              linarith [mul_le_mul_of_nonneg_left hexp_ge1 hV0]
          _ = _ := by ring
      have h2 : |β_V k| * norm2 (y_past k) ≤
          (2 * |d₀| * K ^ 2 * norm2 V +
            (2 * |d₀| * K ^ 2 * B_force) * (1 - Real.exp (-(99 / 100) * χ_x))⁻¹) *
            Real.exp ((101 / 100) * χ_x * (k : ℝ)) := by
        calc |β_V k| * norm2 (y_past k)
            ≤ (2 * |d₀| * K * norm2 V +
                (2 * |d₀| * K * B_force) * (1 - Real.exp (-(99 / 100) * χ_x))⁻¹) *
                (K * Real.exp ((101 / 100) * χ_x * (k : ℝ))) :=
              mul_le_mul (hβ_bd k) (hy_le k) (Real.sqrt_nonneg _)
                (le_trans (abs_nonneg _) (hβ_bd k))
          _ = _ := by ring
      dsimp [C_V]; linarith
    -- Now bound `|scheduleSecantTerm A d i₀.val z_x e_x V a k| ≤ C_sec * exp (-0.97 χ_x k)`!
    set C_sec := 2 * K ^ 2 * ((A * d_max * C_V + B_force) * Real.exp ((2 / 100) * χ_x))
    have hsec_bd : ∀ k : ℕ,
        ‖scheduleSecantTerm A d i₀.val z_x e_x V a k‖ ≤
          C_sec * (Real.exp (-(97 / 100) * χ_x)) ^ k := by
      intro k
      rw [Real.norm_eq_abs]
      dsimp [scheduleSecantTerm]
      set j : ℤ := -((k + 1 : ℕ) : ℤ)
      set zj := scheduleTwoSidedOrb A d i₀.val z_x j
      set d2 := scheduleLiftDeriv2 A d (i₀.val + j) zj (V_past (k + 1)) (e_past (k + 1))
      set dA : ℝ × ℝ := (a * A * d.entry (i₀.val + j).natAbs * Real.cos zj.1 * (e_past (k + 1)).1, 0)
      have hd2_le : norm2 d2 ≤
          (A * d_max * C_V * K * Real.exp ((2 / 100) * χ_x)) *
            Real.exp ((2 / 100) * χ_x * (k : ℝ)) := by
        have hv1 : |(V_past (k + 1)).1| ≤ norm2 (V_past (k + 1)) := by
          rw [norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (V_past (k + 1)).2])
        have he1 : |(e_past (k + 1)).1| ≤ norm2 (e_past (k + 1)) := by
          rw [norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (e_past (k + 1)).2])
        have hCV0 : 0 ≤ C_V := by
          have := hV_bd 0; simp at this; exact le_trans (Real.sqrt_nonneg _) this
        have hVp_nn : 0 ≤ norm2 (V_past (k + 1)) := Real.sqrt_nonneg _
        dsimp [d2, scheduleLiftDeriv2]
        simp only [norm2, normSq2, sq, zero_mul, add_zero, Real.sqrt_mul_self_eq_abs,
          abs_neg, abs_mul, abs_of_pos hA]
        calc A * |d.entry (i₀.val + j).natAbs| * |Real.sin zj.1| *
              |(V_past (k + 1)).1| * |(e_past (k + 1)).1|
            ≤ A * d_max * 1 * norm2 (V_past (k + 1)) * norm2 (e_past (k + 1)) := by
              have h1 : A * |d.entry (i₀.val + j).natAbs| * |Real.sin zj.1| ≤ A * d_max * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hd_bd _) hA.le)
                  (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
              have h2 := mul_le_mul h1 hv1 (abs_nonneg _) (by positivity)
              exact mul_le_mul h2 he1 (abs_nonneg _) (by positivity)
          _ ≤ (A * d_max) * (C_V * Real.exp ((101 / 100) * χ_x * ((k + 1 : ℕ) : ℝ))) *
                (K * Real.exp (-(99 / 100) * χ_x * ((k + 1 : ℕ) : ℝ))) := by
              have hAd0 : 0 ≤ A * d_max := by positivity
              have h3 := mul_le_mul_of_nonneg_left (hV_bd (k + 1)) hAd0
              rw [mul_one]
              exact mul_le_mul h3 (he_le (k + 1)) (Real.sqrt_nonneg _) (by positivity)
          _ = (A * d_max * C_V * K) *
                (Real.exp ((101 / 100) * χ_x * ((k + 1 : ℕ) : ℝ)) *
                  Real.exp (-(99 / 100) * χ_x * ((k + 1 : ℕ) : ℝ))) := by ring
          _ = (A * d_max * C_V * K * Real.exp ((2 / 100) * χ_x)) *
                Real.exp ((2 / 100) * χ_x * (k : ℝ)) := by
              rw [← Real.exp_add]
              push_cast
              rw [show (101 / 100) * χ_x * ((k : ℝ) + 1) + -(99 / 100) * χ_x * ((k : ℝ) + 1) =
                (2 / 100) * χ_x + (2 / 100) * χ_x * (k : ℝ) by ring, Real.exp_add]
              ring
      have hdA_le : norm2 dA ≤
          (B_force * K * Real.exp ((2 / 100) * χ_x)) *
            Real.exp ((2 / 100) * χ_x * (k : ℝ)) := by
        have he1 : |(e_past (k + 1)).1| ≤ norm2 (e_past (k + 1)) := by
          rw [norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (e_past (k + 1)).2])
        dsimp [dA]
        simp only [norm2, normSq2, sq, zero_mul, add_zero, Real.sqrt_mul_self_eq_abs,
          abs_mul, abs_of_pos hA]
        have hexp_le : Real.exp (-(99 / 100) * χ_x * ((k + 1 : ℕ) : ℝ)) ≤
            Real.exp ((2 / 100) * χ_x) * Real.exp ((2 / 100) * χ_x * (k : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        calc |a| * A * |d.entry (i₀.val + j).natAbs| * |Real.cos zj.1| * |(e_past (k + 1)).1|
            ≤ B_force * 1 * norm2 (e_past (k + 1)) := by
              dsimp [B_force]
              have h1 : |a| * A * |d.entry (i₀.val + j).natAbs| * |Real.cos zj.1| ≤
                  |a| * A * d_max * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hd_bd _) (by positivity))
                  (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
              exact mul_le_mul h1 he1 (abs_nonneg _) (by positivity)
          _ ≤ B_force * (K * Real.exp (-(99 / 100) * χ_x * ((k + 1 : ℕ) : ℝ))) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (he_le (k + 1)) (by dsimp [B_force]; positivity)
          _ ≤ B_force * (K * (Real.exp ((2 / 100) * χ_x) *
                Real.exp ((2 / 100) * χ_x * (k : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by linarith))
                (by dsimp [B_force]; positivity)
          _ = _ := by ring
      have hsum_d : norm2 (d2 + dA) ≤
          ((A * d_max * C_V + B_force) * K * Real.exp ((2 / 100) * χ_x)) *
            Real.exp ((2 / 100) * χ_x * (k : ℝ)) := by
        refine (norm2_add_le d2 dA).trans ?_
        linarith
      have hCV0 : 0 ≤ C_V := by
        have := hV_bd 0; simp at this; exact le_trans (Real.sqrt_nonneg _) this
      have hBf_nn : 0 ≤ B_force := by dsimp [B_force]; positivity
      calc |det2 (e_past k) (d2 + dA)|
          ≤ 2 * norm2 (e_past k) * norm2 (d2 + dA) := abs_det2R_le _ _
        _ ≤ 2 * (K * Real.exp (-(99 / 100) * χ_x * (k : ℝ))) *
              (((A * d_max * C_V + B_force) * K * Real.exp ((2 / 100) * χ_x)) *
                Real.exp ((2 / 100) * χ_x * (k : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (he_le k) (by norm_num)) hsum_d
              (Real.sqrt_nonneg _) (by positivity)
        _ = C_sec * (Real.exp (-(99 / 100) * χ_x * (k : ℝ)) *
              Real.exp ((2 / 100) * χ_x * (k : ℝ))) := by dsimp [C_sec]; ring
        _ = C_sec * (Real.exp (-(97 / 100) * χ_x)) ^ k := by
            rw [← Real.exp_add, ← Real.exp_natCast_mul]
            congr 2; ring
    have hgeom : Summable (fun k : ℕ => C_sec * (Real.exp (-(97 / 100) * χ_x)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C_sec
    exact Summable.of_norm_bounded hgeom hsec_bd
  refine ⟨hsum_all, fun V₁ V₂ a₁ a₂ c₁ c₂ => ?_⟩
  dsimp [scheduleSignedSecant]
  simp_rw [scheduleSecantTerm_linear]
  have hs1 := (hsum_all V₁ a₁).hasSum.mul_left c₁
  have hs2 := (hsum_all V₂ a₂).hasSum.mul_left c₂
  exact (hs1.add hs2).tsum_eq

end SmallParameterStandardMap.Rigidity.R23
