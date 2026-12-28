module

public import SmallParameterStandardMap.Convergence.R22.Step2b2b1_TerminalPropagation
public import SmallParameterStandardMap.Convergence.R22.Step4a1_GermTaylorBounds

@[expose] public section

/-!
# R22 Step 3b: Spatial Derivative on a Shifted Short Outer Segment (`R22` L117–120)

Proves the deterministic analytic bounds for a resampled column anchor (`R22` L117–120):
1. `shortOuter_peak_perturbation_bounds`: from `HasScaleTransferDisks` at `Q` with initial
   displacement `‖ζ₀‖ ≤ δ_0` (`≤ e^{-100 D}`) and transfer bound `M_Q` (`≤ e^{8 D + o(D)}`),
   obtains position displacement `≤ 2 M_Q δ_0` (`≤ e^{-92 D + o(D)}`), Jacobian change
   `≤ 4 M_Q^2 exp(m^{9/10}) δ_0` (`≤ e^{-84 D + o(D)}`), and lower bound on the actual
   velocity at the anchor date `a` from the reference `X`-motion velocity.
2. `shortOuter_deriv_and_d2_bounds`: from `HasScaleTransferDisks` on `[a, o]` with transfer
   bound `M_oa` (`≤ e^{2.5 d}`), disk radius `rad = exp(-m^{9/10}) / M_oa`, and starting offset
   `‖ζ_o‖ ≤ rad / 4`, proves the first-derivative bound `eucOpNorm (Df_{oa}) ≤ 2 M_oa`
   (`≤ e^{10 d}`) and second-derivative Cauchy bound `‖D²f_{oa}‖ ≤ 64 M_oa / rad` (`≤ e^{31 d}`).
-/

namespace SmallParameterStandardMap.R22.Step3

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step4a
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Peak-to-Anchor Perturbation & Velocity Comparison (`R22` L117) -/

/-- Complex `2 × 2` matrix entrywise bound from `HasScaleTransferDisks` implies Euclidean operator
norm bound on the real slice `DΦ_re - T`. -/
lemma eucOpNorm_realMat_sub_le_of_entry_bound {D_C : Matrix (Fin 2) (Fin 2) ℂ}
    {T : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hent : ∀ p q : Fin 2, ‖D_C p q - (T p q : ℂ)‖ ≤ B) :
    eucOpNorm (Matrix.of (fun p q => (D_C p q).re) - T) ≤ 4 * B := by
  refine (eucOpNorm_le_sum_abs_entries _).trans ?_
  have h1 : ∀ p q : Fin 2, |(Matrix.of (fun p q => (D_C p q).re) - T) p q| ≤ B := fun p q => by
    simp only [Matrix.sub_apply, Matrix.of_apply]
    have hre : (D_C p q).re - T p q = (D_C p q - (T p q : ℂ)).re := by simp
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans (hent p q)
  linarith [h1 0 0, h1 0 1, h1 1 0, h1 1 1]

/-- Mean-value position bound for a holomorphic transfer map `Φ` on a complex Euclidean disk
`U_disk = { ζ | ‖ζ.1‖² + ‖ζ.2‖² < rad² }` with `Φ (0, 0) = (0, 0)` and derivative matrix `DΦ`
satisfying `‖DΦ ζ p q - T p q‖ ≤ B_err` on `U_disk`. -/
lemma disk_position_bound_of_deriv_close {Φ : ℂ × ℂ → ℂ × ℂ}
    {DΦ : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} {T : Matrix (Fin 2) (Fin 2) ℝ}
    {rad M_T : ℝ} (hrad : 0 < rad) (hMT : 1 ≤ M_T)
    (hT : eucOpNorm T ≤ M_T) (hΦ0 : Φ (0, 0) = (0, 0))
    (hdiff : DifferentiableOn ℂ Φ { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 })
    (_hreal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 } →
      (Φ (x, y)).1.im = 0 ∧ (Φ (x, y)).2.im = 0)
    (hmat : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → ∀ w : ℂ × ℂ,
      fderiv ℂ Φ ζ w =
        (DΦ ζ 0 0 * w.1 + DΦ ζ 0 1 * w.2, DΦ ζ 1 0 * w.1 + DΦ ζ 1 1 * w.2))
    (hclose : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → ∀ p q : Fin 2,
      ‖DΦ ζ p q - (T p q : ℂ)‖ ≤ M_T / 4)
    {p : ℝ × ℝ} (hp : norm2 p < rad) :
    norm2 ((Φ (p.1, p.2)).1.re, (Φ (p.1, p.2)).2.re) ≤ 2 * M_T * norm2 p := by
  let U_disk : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
  have hU_open : IsOpen U_disk :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
      ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  let γ : ℝ → ℝ × ℝ := fun s => ((Φ ((s * p.1 : ℝ), (s * p.2 : ℝ))).1.re,
    (Φ ((s * p.1 : ℝ), (s * p.2 : ℝ))).2.re)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (((s * p.1 : ℝ) : ℂ), ((s * p.2 : ℝ) : ℂ)) ∈ U_disk := fun s hs => by
    show ‖((s * p.1 : ℝ) : ℂ)‖ ^ 2 + ‖((s * p.2 : ℝ) : ℂ)‖ ^ 2 < rad ^ 2
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hp2 : p.1 ^ 2 + p.2 ^ 2 < rad ^ 2 := by
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ p.1 ^ 2 + p.2 ^ 2 by positivity)
      have h1 : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < rad := hp
      nlinarith [Real.sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2)]
    calc (s * p.1) ^ 2 + (s * p.2) ^ 2 = s ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by ring
      _ ≤ 1 * (p.1 ^ 2 + p.2 ^ 2) := mul_le_mul_of_nonneg_right hs2 (by positivity)
      _ < rad ^ 2 := by linarith
  -- Along `s ∈ [0, 1]`, `γ' s = matApp DΦ_re(s • p) p` has `norm2 ≤ 2 * M_T * norm2 p`
  have hγ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      let ζ := (((s * p.1 : ℝ) : ℂ), ((s * p.2 : ℝ) : ℂ))
      let M_s : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun a b => (DΦ ζ a b).re)
      HasDerivAt γ (matApp M_s p) s := by
    intro s hs ζ M_s
    have hda : HasFDerivAt Φ (fderiv ℂ Φ ζ) ζ :=
      (hdiff.differentiableAt (hU_open.mem_nhds (hmem s hs))).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (((t * p.1 : ℝ) : ℂ), ((t * p.2 : ℝ) : ℂ)))
        ((p.1 : ℂ), (p.2 : ℂ)) s := by
      have h1 : HasDerivAt (fun t : ℝ => ((t * p.1 : ℝ) : ℂ)) (p.1 : ℂ) s := by
        simpa [Function.comp_def, one_mul] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).mul_const p.1)
      have h2 : HasDerivAt (fun t : ℝ => ((t * p.2 : ℝ) : ℂ)) (p.2 : ℂ) s := by
        simpa [Function.comp_def, one_mul] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).mul_const p.2)
      exact h1.prodMk h2
    have hcomp := (hda.restrictScalars ℝ).comp_hasDerivAt s hline
    have hval : fderiv ℂ Φ ζ ((p.1 : ℂ), (p.2 : ℂ)) =
        (DΦ ζ 0 0 * (p.1 : ℂ) + DΦ ζ 0 1 * (p.2 : ℂ),
         DΦ ζ 1 0 * (p.1 : ℂ) + DΦ ζ 1 1 * (p.2 : ℂ)) := hmat ζ (hmem s hs) _
    have hre1 : ((fderiv ℂ Φ ζ ((p.1 : ℂ), (p.2 : ℂ))).1).re = (matApp M_s p).1 := by
      rw [hval]; simp [M_s, matApp]
    have hre2 : ((fderiv ℂ Φ ζ ((p.1 : ℂ), (p.2 : ℂ))).2).re = (matApp M_s p).2 := by
      rw [hval]; simp [M_s, matApp]
    have hd1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hcomp)
    have hd2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hcomp)
    have hd1' : HasDerivAt (fun t : ℝ => (γ t).1) (matApp M_s p).1 s := by
      have hrew : ((ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ Φ ζ)) ((p.1 : ℂ), (p.2 : ℂ))).1.re =
          (matApp M_s p).1 := hre1
      simpa only [Function.comp_def, Complex.reCLM_apply, ContinuousLinearMap.coe_fst', hrew] using hd1
    have hd2' : HasDerivAt (fun t : ℝ => (γ t).2) (matApp M_s p).2 s := by
      have hrew : ((ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ Φ ζ)) ((p.1 : ℂ), (p.2 : ℂ))).2.re =
          (matApp M_s p).2 := hre2
      simpa only [Function.comp_def, Complex.reCLM_apply, ContinuousLinearMap.coe_snd', hrew] using hd2
    exact hd1'.prodMk hd2'
  -- Bound `norm2 (γ 1 - γ 0)` via `EuclideanSpace ℝ (Fin 2)` MVT
  let e : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) := fun v => WithLp.toLp 2 ![v.1, v.2]
  have he_norm : ∀ v : ℝ × ℝ, ‖e v‖ = norm2 v := fun v => by
    rw [EuclideanSpace.norm_eq]; unfold norm2 normSq2
    simp [e, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  let e_clm : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e (1, 0)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e (0, 1))
  have he_eq : ∀ v : ℝ × ℝ, e_clm v = e v := fun v => by
    ext i; fin_cases i <;> simp [e_clm, e]
  have hγ_e_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      let ζ := (((s * p.1 : ℝ) : ℂ), ((s * p.2 : ℝ) : ℂ))
      let M_s : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun a b => (DΦ ζ a b).re)
      HasDerivWithinAt (fun t => e (γ t)) (e (matApp M_s p)) (Icc 0 1) s := fun s hs => by
    have h1 := (e_clm.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s hs)).hasDerivWithinAt (s := Icc 0 1)
    simpa only [Function.comp_def, he_eq] using h1
  have hbd_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      let ζ := (((s * p.1 : ℝ) : ℂ), ((s * p.2 : ℝ) : ℂ))
      let M_s : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun a b => (DΦ ζ a b).re)
      ‖e (matApp M_s p)‖ ≤ 2 * M_T * norm2 p := fun s hs => by
    dsimp only
    rw [he_norm]
    have hdiff_op : eucOpNorm (Matrix.of (fun a b => (DΦ (((s * p.1 : ℝ) : ℂ), ((s * p.2 : ℝ) : ℂ)) a b).re) - T) ≤
        M_T := by
      have h := eucOpNorm_realMat_sub_le_of_entry_bound (by positivity) (hclose _ (hmem s hs))
      linarith
    have hM_op : eucOpNorm (Matrix.of (fun a b => (DΦ (((s * p.1 : ℝ) : ℂ), ((s * p.2 : ℝ) : ℂ)) a b).re)) ≤
        2 * M_T := by
      have htri := eucOpNorm_add_le
        (Matrix.of (fun a b => (DΦ (((s * p.1 : ℝ) : ℂ), ((s * p.2 : ℝ) : ℂ)) a b).re) - T) T
      rw [sub_add_cancel] at htri; linarith
    exact (norm2_matApp_le_eucOpNorm _ _).trans (mul_le_mul_of_nonneg_right hM_op (Real.sqrt_nonneg _))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => hγ_e_deriv s hs) (fun s hs => hbd_deriv s hs) (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = (0, 0) := by simp [γ, hΦ0]
  have hγ1 : γ 1 = ((Φ (p.1, p.2)).1.re, (Φ (p.1, p.2)).2.re) := by simp [γ]
  have hsub_e : e (γ 1) - e (γ 0) = e (γ 1) := by
    have he0 : e (0, 0) = 0 := by ext i; fin_cases i <;> simp [e]
    rw [hγ0, he0, sub_zero]
  rw [hsub_e, he_norm, hγ1, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

/-- **Peak-to-anchor perturbation & velocity comparison (`R22` L117):**
given `HasScaleTransferDisks` at `Q` covering `i ∈ {a, o}` with transfer bound `M_Q`,
initial perturbation `p₀` (`norm2 p₀ < rad_Q`), and `v_ref = matApp DΦ_re(a, p₀) (α • v_peak_act)`,
obtains:
1. position displacement `≤ 2 M_Q norm2 p₀`,
2. Jacobian matrix difference `eucOpNorm (DΦ_re - T) ≤ 4 M_Q * (exp(m^{9/10}) M_Q norm2 p₀)`,
3. velocity comparison `norm2 (v_ref - α • matApp T_Qa v_peak_act) ≤ 4 M_Q² exp(m^{9/10}) norm2 p₀ * |α| * norm2 v_peak_act`. -/
theorem shortOuter_peak_perturbation_bounds
    {Φ : ℂ × ℂ → ℂ × ℂ} {DΦ : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {T : Matrix (Fin 2) (Fin 2) ℝ} {m_Q M_Q : ℝ}
    (_hmQ : 0 ≤ m_Q) (hMQ : 1 ≤ M_Q) (hT : eucOpNorm T ≤ M_Q)
    (hΦ0 : Φ (0, 0) = (0, 0))
    (hdiff : DifferentiableOn ℂ Φ { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-(m_Q ^ (9 / 10 : ℝ))) / M_Q) ^ 2 })
    (hreal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈
        { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-(m_Q ^ (9 / 10 : ℝ))) / M_Q) ^ 2 } →
      (Φ (x, y)).1.im = 0 ∧ (Φ (x, y)).2.im = 0)
    (hmat : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-(m_Q ^ (9 / 10 : ℝ))) / M_Q) ^ 2 →
      ∀ w : ℂ × ℂ, fderiv ℂ Φ ζ w =
        (DΦ ζ 0 0 * w.1 + DΦ ζ 0 1 * w.2, DΦ ζ 1 0 * w.1 + DΦ ζ 1 1 * w.2))
    (herr : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-(m_Q ^ (9 / 10 : ℝ))) / M_Q) ^ 2 →
      ∀ p q : Fin 2, ‖DΦ ζ p q - (T p q : ℂ)‖ ≤
        eucOpNorm T * (Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2)))
    {p₀ : ℝ × ℝ} (hp₀ : norm2 p₀ < Real.exp (-(m_Q ^ (9 / 10 : ℝ))) / (4 * M_Q)) :
    let D_re : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun a b => (DΦ (p₀.1, p₀.2) a b).re)
    norm2 ((Φ (p₀.1, p₀.2)).1.re, (Φ (p₀.1, p₀.2)).2.re) ≤ 2 * M_Q * norm2 p₀ ∧
    eucOpNorm (D_re - T) ≤ 4 * M_Q ^ 2 * Real.exp (m_Q ^ (9 / 10 : ℝ)) * norm2 p₀ ∧
    ∀ (α : ℝ) (v_peak : ℝ × ℝ),
      norm2 (matApp D_re (α • v_peak) - α • matApp T v_peak) ≤
        4 * M_Q ^ 2 * Real.exp (m_Q ^ (9 / 10 : ℝ)) * norm2 p₀ * (|α| * norm2 v_peak) := by
  intro D_re
  let rad_Q := Real.exp (-(m_Q ^ (9 / 10 : ℝ))) / M_Q
  have hrad_pos : 0 < rad_Q := div_pos (Real.exp_pos _) (by linarith)
  have hsmall_rad : Real.exp (-(m_Q ^ (9 / 10 : ℝ))) / (4 * M_Q) = rad_Q / 4 := by
    dsimp only [rad_Q]; ring
  have hp_in_rad : norm2 p₀ < rad_Q / 4 := by rwa [← hsmall_rad]
  have hp_in : ‖(p₀.1 : ℂ)‖ ^ 2 + ‖(p₀.2 : ℂ)‖ ^ 2 < (rad_Q / 4) ^ 2 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 : Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2) < rad_Q / 4 := hp_in_rad
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ p₀.1 ^ 2 + p₀.2 ^ 2 by positivity),
      Real.sqrt_nonneg (p₀.1 ^ 2 + p₀.2 ^ 2)]
  have hclose_all : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (rad_Q / 4) ^ 2 → ∀ p q : Fin 2,
      ‖DΦ ζ p q - (T p q : ℂ)‖ ≤ M_Q / 4 := fun ζ hζ p q => by
    have hζ_rad : ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_Q ^ 2 := by nlinarith
    have hrt : Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2) ≤ rad_Q / 4 := by
      rw [Real.sqrt_le_left (by positivity)]; exact hζ.le
    have h1 := herr ζ hζ_rad p q
    have hcancel : Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * (rad_Q / 4) = 1 / 4 := by
      dsimp only [rad_Q]
      rw [Real.exp_neg]
      have hexp : Real.exp (m_Q ^ (9 / 10 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have hM : M_Q ≠ 0 := by linarith
      field_simp
    calc ‖DΦ ζ p q - (T p q : ℂ)‖
        ≤ eucOpNorm T * (Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2)) := h1
      _ ≤ M_Q * (Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * (rad_Q / 4)) :=
          mul_le_mul hT (mul_le_mul_of_nonneg_left hrt (by positivity))
            (by positivity) (by linarith)
      _ = M_Q / 4 := by rw [hcancel]; ring
  have hpos := disk_position_bound_of_deriv_close (rad := rad_Q / 4) (M_T := M_Q)
    (by positivity) hMQ hT hΦ0
    (hdiff.mono fun ζ hζ => by show ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_Q ^ 2; nlinarith [show ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (rad_Q / 4) ^ 2 from hζ])
    (fun x y hxy => hreal x y (by show ‖(x : ℂ)‖ ^ 2 + ‖(y : ℂ)‖ ^ 2 < rad_Q ^ 2; nlinarith [show ‖(x : ℂ)‖ ^ 2 + ‖(y : ℂ)‖ ^ 2 < (rad_Q / 4) ^ 2 from hxy]))
    (fun ζ hζ => hmat ζ (by nlinarith)) hclose_all hp_in_rad
  have hmat_err : eucOpNorm (D_re - T) ≤ 4 * M_Q ^ 2 * Real.exp (m_Q ^ (9 / 10 : ℝ)) * norm2 p₀ := by
    have hent : ∀ p q : Fin 2, ‖DΦ (p₀.1, p₀.2) p q - (T p q : ℂ)‖ ≤
        M_Q ^ 2 * Real.exp (m_Q ^ (9 / 10 : ℝ)) * norm2 p₀ := fun p q => by
      have h1 := herr (p₀.1, p₀.2) (by nlinarith) p q
      have hrt : Real.sqrt (‖(p₀.1 : ℂ)‖ ^ 2 + ‖(p₀.2 : ℂ)‖ ^ 2) = norm2 p₀ := by
        simp [norm2, normSq2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hrt] at h1
      calc ‖DΦ (p₀.1, p₀.2) p q - (T p q : ℂ)‖
          ≤ eucOpNorm T * (Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * norm2 p₀) := h1
        _ ≤ M_Q * (Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * norm2 p₀) :=
            mul_le_mul_of_nonneg_right hT (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (Real.sqrt_nonneg _))
        _ = M_Q ^ 2 * Real.exp (m_Q ^ (9 / 10 : ℝ)) * norm2 p₀ := by ring
    exact (eucOpNorm_realMat_sub_le_of_entry_bound
      (mul_nonneg (mul_nonneg (sq_nonneg M_Q) (Real.exp_pos _).le) (Real.sqrt_nonneg _)) hent).trans_eq
      (by unfold norm2; ring)
  refine ⟨hpos, hmat_err, fun α v_peak => ?_⟩
  have hrew : matApp D_re (α • v_peak) - α • matApp T v_peak = matApp (D_re - T) (α • v_peak) := by
    ext <;> simp [matApp, Matrix.sub_apply] <;> ring
  rw [hrew]
  calc norm2 (matApp (D_re - T) (α • v_peak))
      ≤ eucOpNorm (D_re - T) * norm2 (α • v_peak) := norm2_matApp_le_eucOpNorm _ _
    _ = eucOpNorm (D_re - T) * (|α| * norm2 v_peak) := by rw [norm2_smul]
    _ ≤ 4 * M_Q ^ 2 * Real.exp (m_Q ^ (9 / 10 : ℝ)) * norm2 p₀ * (|α| * norm2 v_peak) :=
        mul_le_mul_of_nonneg_right hmat_err (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

/-! ## 2. First & Second Spatial Derivative Bounds on the Short Outer Segment (`R22` L119–120) -/

private lemma deriv_mat_entry_lip {D_ab : ℂ × ℂ → ℂ} {rad B : ℝ}
    (hrad : 0 < rad) (hB : 0 ≤ B)
    (hdiff : DifferentiableOn ℂ D_ab { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 })
    (hbd : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (3 * rad / 4) ^ 2 → ‖D_ab ζ‖ ≤ B)
    {p₀ q : ℝ × ℝ} (hp₀ : norm2 p₀ < rad / 4) (hq : norm2 (q - p₀) < rad / 4) :
    |(D_ab (q.1, q.2)).re - (D_ab (p₀.1, p₀.2)).re| ≤ (8 * B / rad) * norm2 (q - p₀) := by
  set v := q - p₀
  by_cases hv0 : norm2 v = 0
  · have hqp : q = p₀ := by
      have hsq : v.1 ^ 2 + v.2 ^ 2 = 0 := by
        have := congrArg (· ^ 2) hv0
        rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), zero_pow (by norm_num)] at this
      have hv1 : v.1 = 0 := by nlinarith
      have hv2 : v.2 = 0 := by nlinarith
      exact eq_of_sub_eq_zero (Prod.ext hv1 hv2)
    rw [hqp, sub_self, abs_zero]
    exact mul_nonneg (div_nonneg (by linarith) hrad.le) (Real.sqrt_nonneg _)
  have hv_pos : 0 < norm2 v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv0)
  let dir : ℝ × ℝ := (norm2 v)⁻¹ • v
  have hdir_norm : norm2 dir = 1 := by
    rw [norm2_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  have hdir_sq : dir.1 ^ 2 + dir.2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hdir_norm
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
  have hline_in : ∀ w ∈ ball (0 : ℂ) (rad / 2),
      ‖(p₀.1 : ℂ) + w * (dir.1 : ℂ)‖ ^ 2 + ‖(p₀.2 : ℂ) + w * (dir.2 : ℂ)‖ ^ 2 < (3 * rad / 4) ^ 2 := fun w hw => by
    rw [mem_ball, dist_zero_right] at hw
    have htri := norm2C_add_le ((p₀.1 : ℂ), (p₀.2 : ℂ)) (w * (dir.1 : ℂ), w * (dir.2 : ℂ))
    have hp0_2c : norm2C ((p₀.1 : ℂ), (p₀.2 : ℂ)) = norm2 p₀ := by
      simp [norm2C, norm2, normSq2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hwd_2c : norm2C (w * (dir.1 : ℂ), w * (dir.2 : ℂ)) = ‖w‖ := by
      unfold norm2C
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc Real.sqrt ((‖w‖ * |dir.1|) ^ 2 + (‖w‖ * |dir.2|) ^ 2)
          = Real.sqrt (‖w‖ ^ 2 * (dir.1 ^ 2 + dir.2 ^ 2)) := by
            congr 1; rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
        _ = ‖w‖ := by rw [hdir_sq, mul_one, Real.sqrt_sq (norm_nonneg w)]
    simp only [Prod.mk_add_mk] at htri
    have hlt : norm2C ((p₀.1 : ℂ) + w * (dir.1 : ℂ), (p₀.2 : ℂ) + w * (dir.2 : ℂ)) < 3 * rad / 4 := by
      linarith
    unfold norm2C at hlt
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ ‖(p₀.1 : ℂ) + w * (dir.1 : ℂ)‖ ^ 2 +
      ‖(p₀.2 : ℂ) + w * (dir.2 : ℂ)‖ ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg (‖(p₀.1 : ℂ) + w * (dir.1 : ℂ)‖ ^ 2 + ‖(p₀.2 : ℂ) + w * (dir.2 : ℂ)‖ ^ 2)]
  let ψ : ℂ → ℂ := fun w => D_ab ((p₀.1 : ℂ) + w * (dir.1 : ℂ), (p₀.2 : ℂ) + w * (dir.2 : ℂ))
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) (rad / 2)) :=
    hdiff.comp (((differentiable_const _).add (differentiable_id.mul_const _)).prodMk
      ((differentiable_const _).add (differentiable_id.mul_const _))).differentiableOn
      fun w hw => by
        show ‖(p₀.1 : ℂ) + w * (dir.1 : ℂ)‖ ^ 2 + ‖(p₀.2 : ℂ) + w * (dir.2 : ℂ)‖ ^ 2 < rad ^ 2
        nlinarith [hline_in w hw]
  have hψ_bd : ∀ w ∈ closedBall (0 : ℂ) (3 * rad / 8), ‖ψ w‖ ≤ B := fun w hw =>
    hbd _ (hline_in w (closedBall_subset_ball (by linarith) hw))
  have hψ_lip := norm_taylorRemZero_le_of_closedBall (Ω := ball 0 (rad / 2)) isOpen_ball
    (R := 3 * rad / 8) (M := B) (by positivity)
    (closedBall_subset_ball (by linarith)) hψ_diff hψ_bd 0
    (z := ((norm2 v : ℝ) : ℂ)) (by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos]
      linarith)
  simp only [Nat.zero_add, taylorRemZero, taylorPolyZero, Finset.range_one, Finset.sum_singleton,
    iteratedDslope, pow_zero, mul_one, pow_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hv_pos] at hψ_lip
  have hq_eq : ((p₀.1 : ℂ) + ((norm2 v : ℝ) : ℂ) * (dir.1 : ℂ),
      (p₀.2 : ℂ) + ((norm2 v : ℝ) : ℂ) * (dir.2 : ℂ)) = ((q.1 : ℂ), (q.2 : ℂ)) := by
    have hne : norm2 (q - p₀) ≠ 0 := hv_pos.ne'
    have h1 : p₀.1 + norm2 v * dir.1 = q.1 := by
      simp only [dir, v, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      field_simp [hne]; ring
    have h2 : p₀.2 + norm2 v * dir.2 = q.2 := by
      simp only [dir, v, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp [hne]; ring
    ext <;> simp [← Complex.ofReal_mul, ← Complex.ofReal_add, h1, h2]
  have hψ_at_v : ψ ((norm2 v : ℝ) : ℂ) = D_ab (q.1, q.2) := by dsimp only [ψ]; rw [hq_eq]
  have hψ_at_0 : ψ 0 = D_ab (p₀.1, p₀.2) := by simp [ψ]
  rw [hψ_at_v, hψ_at_0] at hψ_lip
  have hfac : B * (2 / (3 * rad / 8)) * norm2 v ≤ (8 * B / rad) * norm2 v := by
    have h1 : B * (2 / (3 * rad / 8)) = (16 / 3) * (B / rad) := by field_simp [hrad.ne']; ring
    have h2 : 8 * B / rad = 8 * (B / rad) := by ring
    rw [h1, h2]
    have hBr : 0 ≤ B / rad := div_nonneg hB hrad.le
    nlinarith [hv_pos]
  have hre : (D_ab (q.1, q.2)).re - (D_ab (p₀.1, p₀.2)).re =
      (D_ab (q.1, q.2) - D_ab (p₀.1, p₀.2)).re := by simp
  rw [hre]; exact (Complex.abs_re_le_norm _).trans (hψ_lip.trans hfac)

/-- **Short outer segment `Df_{oa}` and `D²f_{oa}` bounds (`R22` L119–120):**
given `HasScaleTransferDisks` at `o` covering `a` with transfer bound `M_oa ≥ 1`, disk radius
`rad = exp(-m^{9/10}) / M_oa`, and starting offset `p₀` well inside (`norm2 p₀ < rad / 4`),
proves:
1. `eucOpNorm (Df_{oa}(p₀)) ≤ 2 * M_oa`,
2. For every `q` with `norm2 (q - p₀) < rad / 4`,
   `eucOpNorm (Df_{oa}(q) - Df_{oa}(p₀)) ≤ (64 * M_oa / rad) * norm2 (q - p₀)`. -/
theorem shortOuter_deriv_and_d2_bounds
    {Φ : ℂ × ℂ → ℂ × ℂ} {DΦ : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {T : Matrix (Fin 2) (Fin 2) ℝ} {m_o M_oa : ℝ}
    (_hm : 0 ≤ m_o) (hM : 1 ≤ M_oa) (hT : eucOpNorm T ≤ M_oa)
    (hdiff : DifferentiableOn ℂ Φ { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-(m_o ^ (9 / 10 : ℝ))) / M_oa) ^ 2 })
    (hmat : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-(m_o ^ (9 / 10 : ℝ))) / M_oa) ^ 2 →
      ∀ w : ℂ × ℂ, fderiv ℂ Φ ζ w =
        (DΦ ζ 0 0 * w.1 + DΦ ζ 0 1 * w.2, DΦ ζ 1 0 * w.1 + DΦ ζ 1 1 * w.2))
    (herr : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Real.exp (-(m_o ^ (9 / 10 : ℝ))) / M_oa) ^ 2 →
      ∀ p q : Fin 2, ‖DΦ ζ p q - (T p q : ℂ)‖ ≤
        eucOpNorm T * (Real.exp (m_o ^ (9 / 10 : ℝ)) * M_oa * Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2)))
    {p₀ : ℝ × ℝ} (hp₀ : norm2 p₀ < Real.exp (-(m_o ^ (9 / 10 : ℝ))) / (4 * M_oa)) :
    let rad := Real.exp (-(m_o ^ (9 / 10 : ℝ))) / M_oa
    let D_re (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun a b => (DΦ (q.1, q.2) a b).re)
    eucOpNorm (D_re p₀) ≤ 2 * M_oa ∧
    (∀ q : ℝ × ℝ, norm2 (q - p₀) < rad / 4 →
      eucOpNorm (D_re q - D_re p₀) ≤ (64 * M_oa / rad) * norm2 (q - p₀)) := by
  intro rad D_re
  have hrad_pos : 0 < rad := div_pos (Real.exp_pos _) (by linarith)
  have hrad4 : Real.exp (-(m_o ^ (9 / 10 : ℝ))) / (4 * M_oa) = rad / 4 := by dsimp only [rad]; ring
  have hp₀_lt : norm2 p₀ < rad / 4 := by rwa [← hrad4]
  let U_disk : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
  have hU_open : IsOpen U_disk :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
      ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  have hD_bd : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (3 * rad / 4) ^ 2 → ∀ a b : Fin 2,
      ‖DΦ ζ a b‖ ≤ 2 * M_oa := fun ζ hζ a b => by
    have hζ_in : ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 := by nlinarith
    have hrt : Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2) ≤ 3 * rad / 4 := by
      rw [Real.sqrt_le_left (by positivity)]; exact hζ.le
    have h1 := herr ζ hζ_in a b
    have hcancel : Real.exp (m_o ^ (9 / 10 : ℝ)) * M_oa * (3 * rad / 4) = 3 / 4 := by
      dsimp only [rad]; rw [Real.exp_neg]
      have hexp : Real.exp (m_o ^ (9 / 10 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have hMn : M_oa ≠ 0 := by linarith
      field_simp
    have herr_le : ‖DΦ ζ a b - (T a b : ℂ)‖ ≤ M_oa := by
      calc ‖DΦ ζ a b - (T a b : ℂ)‖
          ≤ eucOpNorm T * (Real.exp (m_o ^ (9 / 10 : ℝ)) * M_oa * Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2)) := h1
        _ ≤ M_oa * (Real.exp (m_o ^ (9 / 10 : ℝ)) * M_oa * (3 * rad / 4)) :=
            mul_le_mul hT (mul_le_mul_of_nonneg_left hrt (by positivity)) (by positivity) (by linarith)
        _ = (3 / 4) * M_oa := by rw [hcancel]; ring
        _ ≤ M_oa := by linarith
    have hTab : ‖(T a b : ℂ)‖ ≤ M_oa := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hvec : |T a b| ≤ eucOpNorm T := by
        let eb : ℝ × ℝ := if b = 0 then (1, 0) else (0, 1)
        have heb : norm2 eb = 1 := by fin_cases b <;> simp [eb, norm2, normSq2]
        have hle := norm2_matApp_le_eucOpNorm T eb
        rw [heb, mul_one] at hle
        have hfst : ∀ u : ℝ × ℝ, |u.1| ≤ norm2 u := fun u =>
          Real.abs_le_sqrt (by unfold normSq2; linarith [sq_nonneg u.2])
        have hsnd : ∀ u : ℝ × ℝ, |u.2| ≤ norm2 u := fun u =>
          Real.abs_le_sqrt (by unfold normSq2; linarith [sq_nonneg u.1])
        fin_cases a <;> fin_cases b
        · exact (hfst _).trans (by simpa [eb, matApp] using hle)
        · exact (hfst _).trans (by simpa [eb, matApp] using hle)
        · exact (hsnd _).trans (by simpa [eb, matApp] using hle)
        · exact (hsnd _).trans (by simpa [eb, matApp] using hle)
      exact hvec.trans hT
    calc ‖DΦ ζ a b‖ = ‖(DΦ ζ a b - (T a b : ℂ)) + (T a b : ℂ)‖ := by abel_nf
      _ ≤ ‖DΦ ζ a b - (T a b : ℂ)‖ + ‖(T a b : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * M_oa := by linarith
  have hp₀_close : ∀ a b : Fin 2, ‖DΦ (p₀.1, p₀.2) a b - (T a b : ℂ)‖ ≤ M_oa / 4 := fun a b => by
    have hζ_in : ‖(p₀.1 : ℂ)‖ ^ 2 + ‖(p₀.2 : ℂ)‖ ^ 2 < rad ^ 2 := by
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ p₀.1 ^ 2 + p₀.2 ^ 2 by positivity),
        Real.sqrt_nonneg (p₀.1 ^ 2 + p₀.2 ^ 2), show Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2) < rad / 4 from hp₀_lt]
    have hrt : Real.sqrt (‖(p₀.1 : ℂ)‖ ^ 2 + ‖(p₀.2 : ℂ)‖ ^ 2) = norm2 p₀ := by
      simp [norm2, normSq2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcancel : Real.exp (m_o ^ (9 / 10 : ℝ)) * M_oa * (rad / 4) = 1 / 4 := by
      dsimp only [rad]; rw [Real.exp_neg]
      have hexp : Real.exp (m_o ^ (9 / 10 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have hMn : M_oa ≠ 0 := by linarith
      field_simp
    calc ‖DΦ (p₀.1, p₀.2) a b - (T a b : ℂ)‖
        ≤ eucOpNorm T * (Real.exp (m_o ^ (9 / 10 : ℝ)) * M_oa * Real.sqrt (‖(p₀.1 : ℂ)‖ ^ 2 + ‖(p₀.2 : ℂ)‖ ^ 2)) :=
          herr _ hζ_in a b
      _ ≤ M_oa * (Real.exp (m_o ^ (9 / 10 : ℝ)) * M_oa * (rad / 4)) := by
          rw [hrt]
          exact mul_le_mul hT (mul_le_mul_of_nonneg_left hp₀_lt.le (by positivity))
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (Real.sqrt_nonneg _)) (by linarith)
      _ = M_oa / 4 := by rw [hcancel]; ring
  have hD0_op : eucOpNorm (D_re p₀) ≤ 2 * M_oa := by
    have hdiff_op := eucOpNorm_realMat_sub_le_of_entry_bound (by positivity) hp₀_close
    have htri := eucOpNorm_add_le (D_re p₀ - T) T
    rw [sub_add_cancel] at htri; linarith
  have hD_diff_U : ∀ a b : Fin 2, DifferentiableOn ℂ (fun ζ => DΦ ζ a b) U_disk := fun a b => by
    have hdiff_U : DifferentiableOn ℂ Φ U_disk := hdiff
    have h1 : DifferentiableOn ℂ (fun ζ => (Φ ζ).1) U_disk := differentiable_fst.comp_differentiableOn hdiff_U
    have h2 : DifferentiableOn ℂ (fun ζ => (Φ ζ).2) U_disk := differentiable_snd.comp_differentiableOn hdiff_U
    let v : ℂ × ℂ := if b = 0 then (1, 0) else (0, 1)
    have hcomp : DifferentiableOn ℂ (fun ζ => if a = 0 then fderiv ℂ (fun w => (Φ w).1) ζ v
        else fderiv ℂ (fun w => (Φ w).2) ζ v) U_disk := by
      fin_cases a
      · exact SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod hU_open h1 v
      · exact SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod hU_open h2 v
    refine hcomp.congr fun ζ hζ => ?_
    have hda : HasFDerivAt Φ (fderiv ℂ Φ ζ) ζ := (hdiff_U.differentiableAt (hU_open.mem_nhds hζ)).hasFDerivAt
    have hd1 : fderiv ℂ (fun w => (Φ w).1) ζ v = (fderiv ℂ Φ ζ v).1 := by
      have := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ζ hda).fderiv
      exact congrArg (fun L => L v) this
    have hd2 : fderiv ℂ (fun w => (Φ w).2) ζ v = (fderiv ℂ Φ ζ v).2 := by
      have := ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp ζ hda).fderiv
      exact congrArg (fun L => L v) this
    fin_cases a
    · simp only [Fin.isValue, hd1]; fin_cases b <;> simp [v, hmat ζ hζ]
    · simp only [Fin.isValue, hd2]; fin_cases b <;> simp [v, hmat ζ hζ]
  refine ⟨hD0_op, fun q hq => ?_⟩
  have hent : ∀ a b : Fin 2, |(D_re q - D_re p₀) a b| ≤ (16 * M_oa / rad) * norm2 (q - p₀) := fun a b => by
    have h := deriv_mat_entry_lip hrad_pos (by linarith) (hD_diff_U a b) (fun ζ hζ => hD_bd ζ hζ a b) hp₀_lt hq
    simpa only [D_re, Matrix.sub_apply, Matrix.of_apply, show 8 * (2 * M_oa) / rad = 16 * M_oa / rad by ring] using h
  refine (eucOpNorm_le_sum_abs_entries _).trans ?_
  calc |(D_re q - D_re p₀) 0 0| + |(D_re q - D_re p₀) 0 1| +
        |(D_re q - D_re p₀) 1 0| + |(D_re q - D_re p₀) 1 1|
      ≤ 4 * ((16 * M_oa / rad) * norm2 (q - p₀)) := by
        linarith [hent 0 0, hent 0 1, hent 1 0, hent 1 1]
    _ = (64 * M_oa / rad) * norm2 (q - p₀) := by ring

end

end SmallParameterStandardMap.R22.Step3
