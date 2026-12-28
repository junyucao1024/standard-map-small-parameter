module

public import SmallParameterStandardMap.Convergence.R22.Step5a1_TaylorAndVandermonde
public import SmallParameterStandardMap.Convergence.R22.Step5a1b_BivariateArcBounds

@[expose] public section

/-!
# R22 Step 5a2a: Curved-Array Data, Univariate Taylor Extraction & Reference Interpolant

Foundation for `R20` (`Step5a2b` and `Step5b`):
1. `CurvedArrayScalarData`: packaged curved-array scalar hypotheses (`R20` L15–35).
2. `deriv_real_im_zero`, `univariate_taylor_poly_from_nodes`, and `covector_norm_le_of_basis_tendsto`.
3. `curvedArray_interp_and_arc_derivs`: eventual uniqueness of the reference `(n + 1) × (n + 1)`
   interpolant `S N` with `|S N k l| ≤ C_E * A0 N`, shift vanishing `S(yBar) - S(yPos) → 0` and
   `gradS(yBar) - gradS(yPos) → 0`, and arc derivative limits `Y_i'(t_{ij}) → (1, 0)` and
   `C_j'(s_{ij}) → (0, 1)` (`R20` L114, L141).
-/

namespace SmallParameterStandardMap.R22.Step5

open Set Metric Real Filter
open scoped BigOperators Topology Matrix Classical
open SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2

/-- Evaluate a real univariate polynomial of degree `≤ n` given by coefficients `p : Fin (n + 1) → ℝ`. -/
def polyEvalReal (n : ℕ) (p : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), p k * x ^ k.val

/-- Evaluate the derivative of `polyEvalReal n p` at `x : ℝ`. -/
def polyDerivEvalReal (n : ℕ) (p : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), (k.val : ℝ) * p k * x ^ (k.val - 1)

/-- Packaged curved-array scalar hypotheses of `R20` (`R20` L15–35). -/
structure CurvedArrayScalarData (n I J : ℕ) where
  hn : 1 ≤ n
  hI : n + 1 ≤ I
  hJ : n + 1 ≤ J
  s_lim : Fin I → ℝ
  t_lim : Fin J → ℝ
  hs_inj : Function.Injective s_lim
  ht_inj : Function.Injective t_lim
  R : ℕ → ℝ
  G : ℕ → ℝ
  hR_top : Tendsto R atTop atTop
  hG_ge1 : ∀ N, 1 ≤ G N
  hGR_zero : Tendsto (fun N => G N / (R N) ^ (n + 1)) atTop (𝓝 0)
  Ω_R : ℕ → Set ℂ
  hΩ_open : ∀ N, IsOpen (Ω_R N)
  hΩ_sub : ∀ᶠ N in atTop, closedBall (0 : ℂ) (R N) ⊆ Ω_R N
  s_hat : ℕ → Fin I → ℝ
  t_hat : ℕ → Fin J → ℝ
  hs_hat : ∀ i, Tendsto (fun N => s_hat N i) atTop (𝓝 (s_lim i))
  ht_hat : ∀ j, Tendsto (fun N => t_hat N j) atTop (𝓝 (t_lim j))
  Y : ℕ → Fin I → ℂ → ℂ × ℂ
  C_arc : ℕ → Fin J → ℂ → ℂ × ℂ
  hY_diff : ∀ᶠ N in atTop, ∀ i, DifferentiableOn ℂ (Y N i) (Ω_R N)
  hC_diff : ∀ᶠ N in atTop, ∀ j, DifferentiableOn ℂ (C_arc N j) (Ω_R N)
  hY_real : ∀ᶠ N in atTop, ∀ i (x : ℝ), |x| ≤ R N → (Y N i x).1.im = 0 ∧ (Y N i x).2.im = 0
  hC_real : ∀ᶠ N in atTop, ∀ j (x : ℝ), |x| ≤ R N → (C_arc N j x).1.im = 0 ∧ (C_arc N j x).2.im = 0
  ε_arc : ℕ → ℝ
  δ_arc : ℕ → ℝ
  hε_nn : ∀ N, 0 ≤ ε_arc N
  hδ_nn : ∀ N, 0 ≤ δ_arc N
  hε_zero : Tendsto ε_arc atTop (𝓝 0)
  hδ_zero : Tendsto δ_arc atTop (𝓝 0)
  hY_approx : ∀ᶠ N in atTop, ∀ i (t : ℂ), t ∈ closedBall (0 : ℂ) (R N) →
    ‖(Y N i t).1 - t‖ ≤ ε_arc N * R N ∧ ‖(Y N i t).2 - (s_hat N i : ℂ)‖ ≤ δ_arc N
  hC_approx : ∀ᶠ N in atTop, ∀ j (s : ℂ), s ∈ closedBall (0 : ℂ) (R N) →
    ‖(C_arc N j s).1 - (t_hat N j : ℂ)‖ ≤ δ_arc N ∧ ‖(C_arc N j s).2 - s‖ ≤ ε_arc N * R N
  t_par : ℕ → Fin I → Fin J → ℝ
  s_par : ℕ → Fin I → Fin J → ℝ
  ht_par : ∀ i j, Tendsto (fun N => t_par N i j) atTop (𝓝 (t_lim j))
  hs_par : ∀ i j, Tendsto (fun N => s_par N i j) atTop (𝓝 (s_lim i))
  hyPos_lim : ∀ i j, Tendsto (fun N => ((Y N i (t_par N i j)).1.re, (Y N i (t_par N i j)).2.re))
    atTop (𝓝 (t_lim j, s_lim i))
  hyBar_lim : ∀ i j, Tendsto (fun N => ((C_arc N j (s_par N i j)).1.re, (C_arc N j (s_par N i j)).2.re))
    atTop (𝓝 (t_lim j, s_lim i))
  g : ℕ → Fin I → ℂ → ℂ
  k : ℕ → Fin J → ℂ → ℂ
  hg_diff : ∀ᶠ N in atTop, ∀ i, DifferentiableOn ℂ (g N i) (Ω_R N)
  hk_diff : ∀ᶠ N in atTop, ∀ j, DifferentiableOn ℂ (k N j) (Ω_R N)
  hg_real : ∀ᶠ N in atTop, ∀ i (x : ℝ), |x| ≤ R N → (g N i x).im = 0
  hk_real : ∀ᶠ N in atTop, ∀ j (x : ℝ), |x| ≤ R N → (k N j x).im = 0
  C_gk : ℝ
  hC_gk_pos : 0 < C_gk
  hg_bd : ∀ᶠ N in atTop, ∀ i (w : ℂ), w ∈ closedBall (0 : ℂ) (R N) → ‖g N i w‖ ≤ C_gk * G N
  hk_bd : ∀ᶠ N in atTop, ∀ j (w : ℂ), w ∈ closedBall (0 : ℂ) (R N) → ‖k N j w‖ ≤ C_gk * G N
  f_val : ℕ → Fin I → Fin J → ℝ
  Q_bar : ℕ → Fin I → Fin J → ℝ
  H_P : ℕ → Fin I → Fin J → ℝ
  H_Q : ℕ → Fin I → Fin J → ℝ
  C_H : ℝ
  hC_H_pos : 0 < C_H
  hHP_bd : ∀ᶠ N in atTop, ∀ i j, |H_P N i j| ≤ C_H
  hHQ_bd : ∀ᶠ N in atTop, ∀ i j, |H_Q N i j| ≤ C_H
  hf_jet : ∀ i j, Tendsto (fun N => f_val N i j - ((g N i (t_par N i j)).re + H_P N i j)) atTop (𝓝 0)
  hQ_jet : ∀ i j, Tendsto (fun N => Q_bar N i j - ((k N j (s_par N i j)).re + H_Q N i j)) atTop (𝓝 0)
  hA0_shift : ∀ i j, Tendsto (fun N =>
    (1 + Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin (n + 1) × Fin (n + 1) =>
        |f_val N (Fin.castLE hI p.1) (Fin.castLE hJ p.2)|)) *
      norm2 (((C_arc N j (s_par N i j)).1.re, (C_arc N j (s_par N i j)).2.re) -
             ((Y N i (t_par N i j)).1.re, (Y N i (t_par N i j)).2.re)) +
      |Q_bar N i j - f_val N i j|) atTop (𝓝 0)

namespace CurvedArrayScalarData

/-- Actual sample position `y_{ij} = Y_i(t_{ij}) ∈ ℝ²`. -/
def yPos {n I J : ℕ} (D : CurvedArrayScalarData n I J) (N : ℕ) (i : Fin I) (j : Fin J) : ℝ × ℝ :=
  ((D.Y N i (D.t_par N i j)).1.re, (D.Y N i (D.t_par N i j)).2.re)

/-- Corrected sample position `ȳ_{ij} = C_j(s_{ij}) ∈ ℝ²`. -/
def yBar {n I J : ℕ} (D : CurvedArrayScalarData n I J) (N : ℕ) (i : Fin I) (j : Fin J) : ℝ × ℝ :=
  ((D.C_arc N j (D.s_par N i j)).1.re, (D.C_arc N j (D.s_par N i j)).2.re)

/-- Reference grid amplitude `A₀ = 1 + max_{i,j ≤ n} |f_{ij}|`. -/
noncomputable def A0 {n I J : ℕ} (D : CurvedArrayScalarData n I J) (N : ℕ) : ℝ :=
  1 + Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin (n + 1) × Fin (n + 1) =>
      |D.f_val N (Fin.castLE D.hI p.1) (Fin.castLE D.hJ p.2)|)

lemma A0_nonneg {n I J : ℕ} (D : CurvedArrayScalarData n I J) (N : ℕ) : 0 ≤ D.A0 N := by
  unfold A0
  have hle := Finset.le_sup' (f := fun p : Fin (n + 1) × Fin (n + 1) =>
    |D.f_val N (Fin.castLE D.hI p.1) (Fin.castLE D.hJ p.2)|) (Finset.mem_univ (0, 0))
  linarith [abs_nonneg (D.f_val N (Fin.castLE D.hI 0) (Fin.castLE D.hJ 0))]

end CurvedArrayScalarData

/-! ## 1. Real-Axis Derivative, Univariate Taylor Extraction & Covector Bounds -/

lemma deriv_real_im_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) {R : ℝ}
    (hsub : closedBall (0 : ℂ) R ⊆ Ω) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hreal : ∀ x : ℝ, |x| ≤ R → (f x).im = 0) {x : ℝ} (hx : |x| < R) :
    (deriv f (x : ℂ)).im = 0 := by
  have hx_mem : (x : ℂ) ∈ Ω :=
    hsub (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx.le)
  have hd : HasDerivAt f (deriv f (x : ℂ)) (x : ℂ) := (hf.differentiableAt (hΩ.mem_nhds hx_mem)).hasDerivAt
  have hlim : Tendsto (fun m : ℕ => ((f ((x + (R - |x|) / (2 * (m + 1 : ℝ)) : ℝ) : ℂ) - f (x : ℂ)) /
      (((R - |x|) / (2 * (m + 1 : ℝ)) : ℝ) : ℂ)).im) atTop (𝓝 (deriv f (x : ℂ)).im) := by
    have hseq : Tendsto (fun m : ℕ => (x + (R - |x|) / (2 * (m + 1 : ℝ)) : ℝ)) atTop (𝓝 x) := by
      have h0 : Tendsto (fun m : ℕ => (R - |x|) / (2 * (m + 1 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
        simpa using tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      simpa using tendsto_const_nhds.add h0
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hseq)
        (Filter.Eventually.of_forall fun m => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Function.comp_def, Complex.ofReal_inj]
          have hpos : 0 < (R - |x|) / (2 * (m + 1 : ℝ)) := div_pos (by linarith) (by positivity)
          linarith))
    have h1 := Complex.continuous_im.continuousAt.tendsto.comp hslope
    refine h1.congr fun m => ?_
    simp only [Function.comp_def, slope_def_field, ← Complex.ofReal_sub, add_sub_cancel_left]
  have hzero : ∀ m : ℕ, ((f ((x + (R - |x|) / (2 * (m + 1 : ℝ)) : ℝ) : ℂ) - f (x : ℂ)) /
      (((R - |x|) / (2 * (m + 1 : ℝ)) : ℝ) : ℂ)).im = 0 := by
    intro m
    have hpos : 0 < (R - |x|) / (2 * (m + 1 : ℝ)) := div_pos (by linarith) (by positivity)
    have hle : |x + (R - |x|) / (2 * (m + 1 : ℝ))| ≤ R := by
      have h1 : (R - |x|) / (2 * (m + 1 : ℝ)) ≤ (R - |x|) / 2 := by
        refine div_le_div_of_nonneg_left (by linarith) (by norm_num) ?_
        have : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith
        nlinarith
      calc |x + (R - |x|) / (2 * (m + 1 : ℝ))|
          ≤ |x| + |(R - |x|) / (2 * (m + 1 : ℝ))| := abs_add_le _ _
        _ = |x| + (R - |x|) / (2 * (m + 1 : ℝ)) := by rw [abs_of_pos hpos]
        _ ≤ |x| + (R - |x|) / 2 := by linarith
        _ ≤ R := by linarith
    rw [Complex.div_ofReal_im, Complex.sub_im, hreal _ hle, hreal x hx.le, sub_self, zero_div]
  simp only [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Univariate real Taylor polynomial extraction from a holomorphic real-valued function `u`
bounded by `B_disk` on `closedBall 0 R`, bounded by `B_val` at `n + 1` real nodes `a` in `[-T, T]`
with Vandermonde inverse constant `C_V`. -/
lemma univariate_taylor_poly_from_nodes {n : ℕ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {R T B_disk B_val C_V : ℝ} (hT : 1 ≤ T) (hTR : T + 1 ≤ R) (hBd : 0 ≤ B_disk) (hBv : 0 ≤ B_val)
    (_hCV : 0 < C_V) (hsub : closedBall (0 : ℂ) R ⊆ Ω)
    {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u Ω)
    (hreal : ∀ x : ℝ, |x| ≤ R → (u x).im = 0)
    (hbd : ∀ w ∈ closedBall (0 : ℂ) R, ‖u w‖ ≤ B_disk)
    {a : Fin (n + 1) → ℝ} (haT : ∀ j, |a j| ≤ T)
    (hV : ∀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
      (∀ j : Fin (n + 1), |∑ k : Fin (n + 1), c k * (a j) ^ k.val| ≤ B) →
      ∀ k : Fin (n + 1), |c k| ≤ C_V * B)
    (hval : ∀ j : Fin (n + 1), |(u (a j)).re| ≤ B_val) :
    let c : Fin (n + 1) → ℝ := fun k => (iteratedDslope u k.val 0).re
    (∀ k : Fin (n + 1), |c k| ≤ C_V * (B_val + B_disk * (2 * T / R) ^ (n + 1))) ∧
    (∀ x : ℝ, |x| ≤ T →
      |(u x).re - polyEvalReal n c x| ≤ B_disk * (2 * T / R) ^ (n + 1) ∧
      |(deriv u x).re - polyDerivEvalReal n c x| ≤ B_disk * (2 * (T + 1) / R) ^ (n + 1)) := by
  intro c
  have hR_pos : 0 < R := by linarith
  have hcoeff_im : ∀ k : Fin (n + 1), (iteratedDslope u k.val 0).im = 0 := fun k => by
    simpa using iteratedDslope_real_im_zero hΩ hR_pos hsub hu hreal k.val 0 (by simpa using hR_pos.le)
  have hpoly_re : ∀ x : ℝ, (taylorPolyZero u n (x : ℂ)).re = polyEvalReal n c x := by
    intro x; unfold taylorPolyZero polyEvalReal
    rw [Fin.sum_univ_eq_sum_range (fun k => (iteratedDslope u k 0).re * x ^ k) (n + 1), Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hpoly_deriv_re : ∀ x : ℝ, (deriv (taylorPolyZero u n) (x : ℂ)).re = polyDerivEvalReal n c x := by
    intro x
    have hhd : HasDerivAt (taylorPolyZero u n)
        (∑ k ∈ Finset.range (n + 1), iteratedDslope u k 0 * ((k : ℂ) * (x : ℂ) ^ (k - 1))) (x : ℂ) := by
      unfold taylorPolyZero
      refine HasDerivAt.fun_sum fun k _ => ?_
      simpa using (hasDerivAt_pow k (x : ℂ)).const_mul (iteratedDslope u k 0)
    rw [hhd.deriv, Complex.re_sum]
    unfold polyDerivEvalReal
    rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) * (iteratedDslope u k 0).re * x ^ (k - 1)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have him : (iteratedDslope u k 0).im = 0 := hcoeff_im ⟨k, Finset.mem_range.mp hk⟩
    have hcoeff_eq : iteratedDslope u k 0 = ((iteratedDslope u k 0).re : ℂ) := Complex.ext rfl him
    rw [hcoeff_eq, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
    ring
  have hrem_x : ∀ x : ℝ, |x| ≤ T →
      |(u x).re - polyEvalReal n c x| ≤ B_disk * (2 * T / R) ^ (n + 1) ∧
      |(deriv u x).re - polyDerivEvalReal n c x| ≤ B_disk * (2 * (T + 1) / R) ^ (n + 1) := by
    intro x hx
    have hx_cbT : (x : ℂ) ∈ closedBall (0 : ℂ) T := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx
    have hx_cbR : (x : ℂ) ∈ closedBall (0 : ℂ) R := closedBall_subset_closedBall (by linarith) hx_cbT
    constructor
    · have h1 := norm_taylorRemZero_le_of_closedBall hΩ hR_pos hsub hu hbd n hx_cbR
      have hre : (taylorRemZero u n (x : ℂ)).re = (u x).re - polyEvalReal n c x := by
        unfold taylorRemZero; rw [Complex.sub_re, hpoly_re]
      rw [← hre]
      calc |(taylorRemZero u n (x : ℂ)).re| ≤ ‖taylorRemZero u n (x : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ B_disk * (2 / R) ^ (n + 1) * ‖(x : ℂ)‖ ^ (n + 1) := h1
        _ ≤ B_disk * (2 / R) ^ (n + 1) * T ^ (n + 1) := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity)
            rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
        _ = B_disk * (2 * T / R) ^ (n + 1) := by rw [mul_assoc, ← mul_pow]; congr 2; ring
    · have h1 := norm_deriv_taylorRemZero_le hΩ hR_pos (by linarith) hTR hsub hu hbd n (x : ℂ) hx_cbT
      have hu_at : DifferentiableAt ℂ u (x : ℂ) := hu.differentiableAt (hΩ.mem_nhds (hsub hx_cbR))
      have hp_at : DifferentiableAt ℂ (taylorPolyZero u n) (x : ℂ) := by
        unfold taylorPolyZero
        exact DifferentiableAt.fun_sum fun k _ => (differentiableAt_const _).mul (differentiableAt_id.pow k)
      have hderiv_rem : deriv (taylorRemZero u n) (x : ℂ) = deriv u (x : ℂ) - deriv (taylorPolyZero u n) (x : ℂ) :=
        (hu_at.hasDerivAt.sub hp_at.hasDerivAt).deriv
      have hre : (deriv (taylorRemZero u n) (x : ℂ)).re = (deriv u x).re - polyDerivEvalReal n c x := by
        rw [hderiv_rem, Complex.sub_re, hpoly_deriv_re]
      rw [← hre]
      calc |(deriv (taylorRemZero u n) (x : ℂ)).re| ≤ ‖deriv (taylorRemZero u n) (x : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ B_disk * (2 / R) ^ (n + 1) * (T + 1) ^ (n + 1) := h1
        _ = B_disk * (2 * (T + 1) / R) ^ (n + 1) := by rw [mul_assoc, ← mul_pow]; congr 2; ring
  refine ⟨?_, hrem_x⟩
  refine hV c (B_val + B_disk * (2 * T / R) ^ (n + 1)) (by positivity) fun j => ?_
  have h1 := (hrem_x (a j) (haT j)).1
  have h2 := hval j
  have htri : |polyEvalReal n c (a j)| ≤ |(u (a j)).re| + |(u (a j)).re - polyEvalReal n c (a j)| := by
    have h := abs_sub_le (polyEvalReal n c (a j)) (u (a j)).re 0
    rw [sub_zero, sub_zero, abs_sub_comm (polyEvalReal n c (a j)) (u (a j)).re] at h
    linarith
  exact htri.trans (add_le_add h2 h1)

/-- Covector norm bound from two directions converging to the standard basis `(1, 0)` and `(0, 1)`. -/
lemma covector_norm_le_of_basis_tendsto {v₁ v₂ : ℕ → ℝ × ℝ}
    (hv₁ : Tendsto v₁ atTop (𝓝 (1, 0))) (hv₂ : Tendsto v₂ atTop (𝓝 (0, 1))) :
    ∀ᶠ N in atTop, ∀ ξ : ℝ × ℝ, norm2 ξ ≤ 4 * (|dot2 ξ (v₁ N)| + |dot2 ξ (v₂ N)|) := by
  have h1 : ∀ᶠ N in atTop, |1 - (v₁ N).1| ≤ 1 / 4 ∧ |(v₁ N).2| ≤ 1 / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp (continuous_fst.continuousAt.tendsto.comp hv₁) (1 / 4) (by norm_num),
      Metric.tendsto_nhds.mp (continuous_snd.continuousAt.tendsto.comp hv₁) (1 / 4) (by norm_num)] with N ha hb
    rw [Real.dist_eq, abs_sub_comm] at ha; rw [Real.dist_eq, sub_zero] at hb
    exact ⟨ha.le, hb.le⟩
  have h2 : ∀ᶠ N in atTop, |(v₂ N).1| ≤ 1 / 4 ∧ |1 - (v₂ N).2| ≤ 1 / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp (continuous_fst.continuousAt.tendsto.comp hv₂) (1 / 4) (by norm_num),
      Metric.tendsto_nhds.mp (continuous_snd.continuousAt.tendsto.comp hv₂) (1 / 4) (by norm_num)] with N ha hb
    rw [Real.dist_eq, sub_zero] at ha; rw [Real.dist_eq, abs_sub_comm] at hb
    exact ⟨ha.le, hb.le⟩
  filter_upwards [h1, h2] with N ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ξ
  have hξ1 : |ξ.1| - (1 / 4) * |ξ.1| - (1 / 4) * |ξ.2| ≤ |dot2 ξ (v₁ N)| := by
    have hsp : ξ.1 = dot2 ξ (v₁ N) + (ξ.1 * (1 - (v₁ N).1) - ξ.2 * (v₁ N).2) := by unfold dot2; ring
    have htri : |ξ.1| ≤ |dot2 ξ (v₁ N)| + |ξ.1| * |1 - (v₁ N).1| + |ξ.2| * |(v₁ N).2| := by
      calc |ξ.1| = |dot2 ξ (v₁ N) + (ξ.1 * (1 - (v₁ N).1) - ξ.2 * (v₁ N).2)| := by congr 1
        _ ≤ |dot2 ξ (v₁ N)| + |ξ.1 * (1 - (v₁ N).1) - ξ.2 * (v₁ N).2| := abs_add_le _ _
        _ ≤ |dot2 ξ (v₁ N)| + (|ξ.1 * (1 - (v₁ N).1)| + |ξ.2 * (v₁ N).2|) :=
            add_le_add le_rfl (abs_sub _ _)
        _ = |dot2 ξ (v₁ N)| + |ξ.1| * |1 - (v₁ N).1| + |ξ.2| * |(v₁ N).2| := by
            rw [abs_mul, abs_mul]; ring
    nlinarith [abs_nonneg ξ.1, abs_nonneg ξ.2]
  have hξ2 : |ξ.2| - (1 / 4) * |ξ.1| - (1 / 4) * |ξ.2| ≤ |dot2 ξ (v₂ N)| := by
    have hsp : ξ.2 = dot2 ξ (v₂ N) + (ξ.2 * (1 - (v₂ N).2) - ξ.1 * (v₂ N).1) := by unfold dot2; ring
    have htri : |ξ.2| ≤ |dot2 ξ (v₂ N)| + |ξ.1| * |(v₂ N).1| + |ξ.2| * |1 - (v₂ N).2| := by
      calc |ξ.2| = |dot2 ξ (v₂ N) + (ξ.2 * (1 - (v₂ N).2) - ξ.1 * (v₂ N).1)| := by congr 1
        _ ≤ |dot2 ξ (v₂ N)| + |ξ.2 * (1 - (v₂ N).2) - ξ.1 * (v₂ N).1| := abs_add_le _ _
        _ ≤ |dot2 ξ (v₂ N)| + (|ξ.2 * (1 - (v₂ N).2)| + |ξ.1 * (v₂ N).1|) :=
            add_le_add le_rfl (abs_sub _ _)
        _ = |dot2 ξ (v₂ N)| + |ξ.1| * |(v₂ N).1| + |ξ.2| * |1 - (v₂ N).2| := by
            rw [abs_mul, abs_mul]; ring
    nlinarith [abs_nonneg ξ.1, abs_nonneg ξ.2]
  have hnorm_le : norm2 ξ ≤ |ξ.1| + |ξ.2| := by
    have hsq : (norm2 ξ) ^ 2 ≤ (|ξ.1| + |ξ.2|) ^ 2 := by
      rw [norm2, Real.sq_sqrt (normSq2_nonneg ξ)]; unfold normSq2
      nlinarith [sq_abs ξ.1, sq_abs ξ.2, abs_nonneg ξ.1, abs_nonneg ξ.2]
    exact le_of_sq_le_sq hsq (by positivity)
  linarith [abs_nonneg (dot2 ξ (v₁ N)), abs_nonneg (dot2 ξ (v₂ N))]

/-! ## 2. Reference Interpolant, Shift Vanishing & Arc Derivative Limits (`R20` L114, L141) -/

/-- Produces the unique reference `(n + 1) × (n + 1)` bivariate interpolant `S N`, its `O(A₀)`
coefficient bound, position-shift vanishing for `S` and `gradBivariate`, and arc derivative limits
`Y_i'(t_{ij}) → (1, 0)` and `C_j'(s_{ij}) → (0, 1)`. -/
theorem curvedArray_interp_and_arc_derivs {n I J : ℕ} (D : CurvedArrayScalarData n I J) :
    ∃ (S : ℕ → Fin (n + 1) → Fin (n + 1) → ℝ) (C_E : ℝ),
      0 < C_E ∧
      (∀ᶠ N in atTop,
        (∀ i₀ j₀ : Fin (n + 1),
          bivariateEval n (S N) (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) =
            D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) ∧
        (∀ S' : Fin (n + 1) → Fin (n + 1) → ℝ,
          (∀ i₀ j₀ : Fin (n + 1),
            bivariateEval n S' (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) =
              D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) → S' = S N) ∧
        (∀ k l : Fin (n + 1), |S N k l| ≤ C_E * D.A0 N)) ∧
      (∀ i j,
        Tendsto (fun N => bivariateEval n (S N) (D.yBar N i j) - bivariateEval n (S N) (D.yPos N i j))
          atTop (𝓝 0) ∧
        Tendsto (fun N => gradBivariate n (S N) (D.yBar N i j) - gradBivariate n (S N) (D.yPos N i j))
          atTop (𝓝 (0, 0)) ∧
        Tendsto (fun N => ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re))
          atTop (𝓝 (1, 0)) ∧
        Tendsto (fun N => ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re))
          atTop (𝓝 (0, 1))) := by
  have : Nonempty (Fin I) := ⟨⟨0, lt_of_lt_of_le (Nat.succ_pos n) D.hI⟩⟩
  have : Nonempty (Fin J) := ⟨⟨0, lt_of_lt_of_le (Nat.succ_pos n) D.hJ⟩⟩
  have hs_ref_inj : Function.Injective (fun i₀ : Fin (n + 1) => D.s_lim (Fin.castLE D.hI i₀)) :=
    D.hs_inj.comp (Fin.castLE_injective D.hI)
  have ht_ref_inj : Function.Injective (fun j₀ : Fin (n + 1) => D.t_lim (Fin.castLE D.hJ j₀)) :=
    D.ht_inj.comp (Fin.castLE_injective D.hJ)
  obtain ⟨C_E, hCE_pos, hinterp_ev⟩ := bivariate_curved_interp_uniform hs_ref_inj ht_ref_inj
    (fun N i₀ j₀ => D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀))
    (fun i₀ j₀ => D.hyPos_lim (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀))
  let S : ℕ → Fin (n + 1) → Fin (n + 1) → ℝ := fun N =>
    if h : ∃! S₀ : Fin (n + 1) → Fin (n + 1) → ℝ,
      (∀ i₀ j₀ : Fin (n + 1),
        bivariateEval n S₀ (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) =
          D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) ∧
      (∀ k l, |S₀ k l| ≤ C_E * D.A0 N)
    then h.choose else fun _ _ => 0
  have hS_spec : ∀ᶠ N in atTop,
      (∀ i₀ j₀ : Fin (n + 1),
        bivariateEval n (S N) (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) =
          D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) ∧
      (∀ S' : Fin (n + 1) → Fin (n + 1) → ℝ,
        (∀ i₀ j₀ : Fin (n + 1),
          bivariateEval n S' (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) =
            D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) → S' = S N) ∧
      (∀ k l, |S N k l| ≤ C_E * D.A0 N) := by
    filter_upwards [hinterp_ev] with N ⟨hunit, hfun⟩
    have hf_le : ∀ i₀ j₀ : Fin (n + 1), |D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)| ≤ D.A0 N := by
      intro i₀ j₀; unfold CurvedArrayScalarData.A0
      have hle := Finset.le_sup' (f := fun p : Fin (n + 1) × Fin (n + 1) =>
        |D.f_val N (Fin.castLE D.hI p.1) (Fin.castLE D.hJ p.2)|) (Finset.mem_univ (i₀, j₀))
      linarith
    have hex := hfun (fun i₀ j₀ => D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) (D.A0 N) (D.A0_nonneg N) hf_le
    have hSN : S N = hex.choose := by simp only [S, hex, ↓reduceDIte]
    rw [hSN]
    refine ⟨hex.choose_spec.1.1, fun S' hS' => ?_, hex.choose_spec.1.2⟩
    let A := curvedBivariateMat n (fun i₀ j₀ => D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀))
    have hmv : A.mulVec (fun q => S' q.1 q.2) = A.mulVec (fun q => hex.choose q.1 q.2) := by
      funext ⟨i₀, j₀⟩
      simp only [Matrix.mulVec, dotProduct, A, curvedBivariateMat, Fintype.sum_prod_type]
      have h1 : ∀ S₀ : Fin (n + 1) → Fin (n + 1) → ℝ,
          ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)).1 ^ k.val *
            (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)).2 ^ l.val * S₀ k l =
            bivariateEval n S₀ (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) := fun S₀ => by
        unfold bivariateEval; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h1 S', h1 hex.choose, hS' i₀ j₀, hex.choose_spec.1.1 i₀ j₀]
    have hvec := congrArg A⁻¹.mulVec hmv
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec] at hvec
    funext k l; exact congrFun hvec (k, l)
  set B_s : ℝ := 2 + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin I => |D.s_lim i|)
  set B_t : ℝ := 2 + Finset.univ.sup' Finset.univ_nonempty (fun j : Fin J => |D.t_lim j|)
  set T_box : ℝ := max B_s B_t
  set B_box : ℝ := 2 + T_box + T_box
  have hBs_ge2 : 2 ≤ B_s := by
    have := Finset.le_sup' (f := fun i : Fin I => |D.s_lim i|) (Finset.mem_univ (Classical.arbitrary (Fin I)))
    linarith [abs_nonneg (D.s_lim (Classical.arbitrary (Fin I)))]
  have hT_ge2 : 2 ≤ T_box := le_trans hBs_ge2 (le_max_left _ _)
  have hBbox_ge1 : 1 ≤ B_box := by linarith
  have hbox_ev : ∀ᶠ N in atTop, ∀ i j,
      |D.t_par N i j| ≤ T_box ∧ |D.s_par N i j| ≤ T_box ∧
      norm2 (D.yPos N i j) ≤ B_box ∧ norm2 (D.yBar N i j) ≤ B_box := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    filter_upwards [Metric.tendsto_nhds.mp (D.ht_par i j) 1 zero_lt_one,
      Metric.tendsto_nhds.mp (D.hs_par i j) 1 zero_lt_one,
      Metric.tendsto_nhds.mp (continuous_fst.continuousAt.tendsto.comp (D.hyPos_lim i j)) 1 zero_lt_one,
      Metric.tendsto_nhds.mp (continuous_snd.continuousAt.tendsto.comp (D.hyPos_lim i j)) 1 zero_lt_one,
      Metric.tendsto_nhds.mp (continuous_fst.continuousAt.tendsto.comp (D.hyBar_lim i j)) 1 zero_lt_one,
      Metric.tendsto_nhds.mp (continuous_snd.continuousAt.tendsto.comp (D.hyBar_lim i j)) 1 zero_lt_one] with
        N ht hs hyp1 hyp2 hyb1 hyb2
    simp only [Function.comp_def, Real.dist_eq] at ht hs hyp1 hyp2 hyb1 hyb2
    have hsup_s := Finset.le_sup' (f := fun i' : Fin I => |D.s_lim i'|) (Finset.mem_univ i)
    have hsup_t := Finset.le_sup' (f := fun j' : Fin J => |D.t_lim j'|) (Finset.mem_univ j)
    have htri2 : ∀ u : ℝ × ℝ, norm2 u ≤ |u.1| + |u.2| := fun u => by
      have hsq : (norm2 u) ^ 2 ≤ (|u.1| + |u.2|) ^ 2 := by
        rw [norm2, Real.sq_sqrt (normSq2_nonneg u)]; unfold normSq2
        nlinarith [sq_abs u.1, sq_abs u.2, abs_nonneg u.1, abs_nonneg u.2]
      exact le_of_sq_le_sq hsq (by positivity)
    refine ⟨by have := abs_sub_abs_le_abs_sub (D.t_par N i j) (D.t_lim j); linarith [le_max_right B_s B_t],
      by have := abs_sub_abs_le_abs_sub (D.s_par N i j) (D.s_lim i); linarith [le_max_left B_s B_t],
      (htri2 _).trans ?_, (htri2 _).trans ?_⟩
    · dsimp only [CurvedArrayScalarData.yPos]
      have h1 := abs_sub_abs_le_abs_sub (D.Y N i (D.t_par N i j)).1.re (D.t_lim j)
      have h2 := abs_sub_abs_le_abs_sub (D.Y N i (D.t_par N i j)).2.re (D.s_lim i)
      linarith [le_max_left B_s B_t, le_max_right B_s B_t]
    · dsimp only [CurvedArrayScalarData.yBar]
      have h1 := abs_sub_abs_le_abs_sub (D.C_arc N j (D.s_par N i j)).1.re (D.t_lim j)
      have h2 := abs_sub_abs_le_abs_sub (D.C_arc N j (D.s_par N i j)).2.re (D.s_lim i)
      linarith [le_max_left B_s B_t, le_max_right B_s B_t]
  refine ⟨S, C_E, hCE_pos, hS_spec, fun i j => ?_⟩
  have hA0_shift_ij : Tendsto (fun N => D.A0 N * norm2 (D.yBar N i j - D.yPos N i j)) atTop (𝓝 0) :=
    squeeze_zero (fun N => mul_nonneg (D.A0_nonneg N) (Real.sqrt_nonneg _))
      (fun N => le_add_of_nonneg_right (abs_nonneg _)) (D.hA0_shift i j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hA0_shift_ij.const_mul (2 * ((n + 1 : ℝ) ^ 3 * B_box ^ (2 * n)) * C_E))
    filter_upwards [hS_spec, hbox_ev] with N ⟨_, _, hSbd⟩ hbx
    have hlip := (bivariateEval_and_grad_sub_le_on_box (S N) (mul_nonneg hCE_pos.le (D.A0_nonneg N))
      hBbox_ge1 hSbd (hbx i j).2.2.2 (hbx i j).2.2.1).1
    rw [Real.norm_eq_abs]
    calc |bivariateEval n (S N) (D.yBar N i j) - bivariateEval n (S N) (D.yPos N i j)|
        ≤ 2 * ((n + 1 : ℝ) ^ 3 * B_box ^ (2 * n)) * (C_E * D.A0 N) * norm2 (D.yBar N i j - D.yPos N i j) := hlip
      _ = 2 * ((n + 1 : ℝ) ^ 3 * B_box ^ (2 * n)) * C_E * (D.A0 N * norm2 (D.yBar N i j - D.yPos N i j)) := by ring
  · change Tendsto _ atTop (𝓝 (0 : ℝ × ℝ))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hA0_shift_ij.const_mul (4 * ((n + 1 : ℝ) ^ 4 * B_box ^ (2 * n)) * C_E))
    filter_upwards [hS_spec, hbox_ev] with N ⟨_, _, hSbd⟩ hbx
    have hlip := (bivariateEval_and_grad_sub_le_on_box (S N) (mul_nonneg hCE_pos.le (D.A0_nonneg N))
      hBbox_ge1 hSbd (hbx i j).2.2.2 (hbx i j).2.2.1).2
    have hnorm_le : ‖gradBivariate n (S N) (D.yBar N i j) - gradBivariate n (S N) (D.yPos N i j)‖ ≤
        norm2 (gradBivariate n (S N) (D.yBar N i j) - gradBivariate n (S N) (D.yPos N i j)) := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      apply max_le
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith [sq_nonneg (gradBivariate n (S N) (D.yBar N i j) - gradBivariate n (S N) (D.yPos N i j)).2])
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith [sq_nonneg (gradBivariate n (S N) (D.yBar N i j) - gradBivariate n (S N) (D.yPos N i j)).1])
    exact hnorm_le.trans (by
      calc norm2 (gradBivariate n (S N) (D.yBar N i j) - gradBivariate n (S N) (D.yPos N i j))
          ≤ 4 * ((n + 1 : ℝ) ^ 4 * B_box ^ (2 * n)) * (C_E * D.A0 N) * norm2 (D.yBar N i j - D.yPos N i j) := hlip
        _ = 4 * ((n + 1 : ℝ) ^ 4 * B_box ^ (2 * n)) * C_E * (D.A0 N * norm2 (D.yBar N i j - D.yPos N i j)) := by ring)
  · have h1 : Tendsto (fun N => (deriv (D.Y N i) (D.t_par N i j)).1.re - 1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using D.hε_zero.const_mul 2)
      filter_upwards [D.hΩ_sub, D.hY_diff, D.hY_approx, hbox_ev,
        D.hR_top.eventually (Filter.eventually_ge_atTop (2 * T_box + 2))] with N hΩs hYd hYa hbx hRbig
      let φ : ℂ → ℂ := fun t => (D.Y N i t).1 - t
      have hφ_diff : DifferentiableOn ℂ φ (D.Ω_R N) :=
        (differentiableOn_fst.comp (hYd i) (mapsTo_image _ _)).sub differentiableOn_id
      have ht_cb : (D.t_par N i j : ℂ) ∈ closedBall (0 : ℂ) T_box := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (hbx i j).1
      have hderiv_φ := norm_deriv_le_of_closedBall (D.hΩ_open N) (by linarith) (by linarith : T_box < D.R N)
        (mul_nonneg (D.hε_nn N) (by linarith)) hΩs hφ_diff (fun w hw => (hYa i w hw).1) _ ht_cb
      have hY_at : DifferentiableAt ℂ (D.Y N i) (D.t_par N i j : ℂ) :=
        (hYd i).differentiableAt ((D.hΩ_open N).mem_nhds (hΩs (closedBall_subset_closedBall (by linarith) ht_cb)))
      have h1_at : HasDerivAt (fun t => (D.Y N i t).1) (deriv (D.Y N i) (D.t_par N i j : ℂ)).1 (D.t_par N i j : ℂ) :=
        (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hY_at.hasDerivAt
      have hφ_d : deriv φ (D.t_par N i j : ℂ) = (deriv (D.Y N i) (D.t_par N i j : ℂ)).1 - 1 :=
        (h1_at.sub (hasDerivAt_id _)).deriv
      rw [hφ_d] at hderiv_φ
      rw [Real.norm_eq_abs]
      calc |(deriv (D.Y N i) (D.t_par N i j : ℂ)).1.re - 1|
          = |((deriv (D.Y N i) (D.t_par N i j : ℂ)).1 - 1).re| := by simp
        _ ≤ ‖(deriv (D.Y N i) (D.t_par N i j : ℂ)).1 - 1‖ := Complex.abs_re_le_norm _
        _ ≤ D.ε_arc N * D.R N / (D.R N - T_box) := hderiv_φ
        _ ≤ D.ε_arc N * D.R N / (D.R N / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (D.hε_nn N) (by linarith)) (by linarith) (by linarith)
        _ = 2 * D.ε_arc N := by field_simp [(by linarith : D.R N ≠ 0)]
    have h2 : Tendsto (fun N => (deriv (D.Y N i) (D.t_par N i j)).2.re) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ D.hδ_zero
      filter_upwards [D.hΩ_sub, D.hY_diff, D.hY_approx, hbox_ev,
        D.hR_top.eventually (Filter.eventually_ge_atTop (2 * T_box + 2))] with N hΩs hYd hYa hbx hRbig
      let φ : ℂ → ℂ := fun t => (D.Y N i t).2 - (D.s_hat N i : ℂ)
      have hφ_diff : DifferentiableOn ℂ φ (D.Ω_R N) :=
        (differentiableOn_snd.comp (hYd i) (mapsTo_image _ _)).sub (differentiableOn_const _)
      have ht_cb : (D.t_par N i j : ℂ) ∈ closedBall (0 : ℂ) T_box := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (hbx i j).1
      have hderiv_φ := norm_deriv_le_of_closedBall (D.hΩ_open N) (by linarith) (by linarith : T_box < D.R N)
        (D.hδ_nn N) hΩs hφ_diff (fun w hw => (hYa i w hw).2) _ ht_cb
      have hY_at : DifferentiableAt ℂ (D.Y N i) (D.t_par N i j : ℂ) :=
        (hYd i).differentiableAt ((D.hΩ_open N).mem_nhds (hΩs (closedBall_subset_closedBall (by linarith) ht_cb)))
      have h2_at : HasDerivAt (fun t => (D.Y N i t).2) (deriv (D.Y N i) (D.t_par N i j : ℂ)).2 (D.t_par N i j : ℂ) :=
        (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hY_at.hasDerivAt
      have hφ_d : deriv φ (D.t_par N i j : ℂ) = (deriv (D.Y N i) (D.t_par N i j : ℂ)).2 :=
        (h2_at.sub_const (D.s_hat N i : ℂ)).deriv
      rw [hφ_d] at hderiv_φ
      rw [Real.norm_eq_abs]
      calc |(deriv (D.Y N i) (D.t_par N i j : ℂ)).2.re|
          ≤ ‖(deriv (D.Y N i) (D.t_par N i j : ℂ)).2‖ := Complex.abs_re_le_norm _
        _ ≤ D.δ_arc N / (D.R N - T_box) := hderiv_φ
        _ ≤ D.δ_arc N / 1 := div_le_div_of_nonneg_left (D.hδ_nn N) zero_lt_one (by linarith)
        _ = D.δ_arc N := div_one _
    have h1' : Tendsto (fun N => (deriv (D.Y N i) (D.t_par N i j)).1.re) atTop (𝓝 1) := by
      simpa using h1.add_const (1 : ℝ)
    exact h1'.prodMk_nhds h2
  · have h1 : Tendsto (fun N => (deriv (D.C_arc N j) (D.s_par N i j)).1.re) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ D.hδ_zero
      filter_upwards [D.hΩ_sub, D.hC_diff, D.hC_approx, hbox_ev,
        D.hR_top.eventually (Filter.eventually_ge_atTop (2 * T_box + 2))] with N hΩs hCd hCa hbx hRbig
      let φ : ℂ → ℂ := fun s => (D.C_arc N j s).1 - (D.t_hat N j : ℂ)
      have hφ_diff : DifferentiableOn ℂ φ (D.Ω_R N) :=
        (differentiableOn_fst.comp (hCd j) (mapsTo_image _ _)).sub (differentiableOn_const _)
      have hs_cb : (D.s_par N i j : ℂ) ∈ closedBall (0 : ℂ) T_box := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (hbx i j).2.1
      have hderiv_φ := norm_deriv_le_of_closedBall (D.hΩ_open N) (by linarith) (by linarith : T_box < D.R N)
        (D.hδ_nn N) hΩs hφ_diff (fun w hw => (hCa j w hw).1) _ hs_cb
      have hC_at : DifferentiableAt ℂ (D.C_arc N j) (D.s_par N i j : ℂ) :=
        (hCd j).differentiableAt ((D.hΩ_open N).mem_nhds (hΩs (closedBall_subset_closedBall (by linarith) hs_cb)))
      have h1_at : HasDerivAt (fun s => (D.C_arc N j s).1) (deriv (D.C_arc N j) (D.s_par N i j : ℂ)).1 (D.s_par N i j : ℂ) :=
        (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hC_at.hasDerivAt
      have hφ_d : deriv φ (D.s_par N i j : ℂ) = (deriv (D.C_arc N j) (D.s_par N i j : ℂ)).1 :=
        (h1_at.sub_const (D.t_hat N j : ℂ)).deriv
      rw [hφ_d] at hderiv_φ
      rw [Real.norm_eq_abs]
      calc |(deriv (D.C_arc N j) (D.s_par N i j : ℂ)).1.re|
          ≤ ‖(deriv (D.C_arc N j) (D.s_par N i j : ℂ)).1‖ := Complex.abs_re_le_norm _
        _ ≤ D.δ_arc N / (D.R N - T_box) := hderiv_φ
        _ ≤ D.δ_arc N / 1 := div_le_div_of_nonneg_left (D.hδ_nn N) zero_lt_one (by linarith)
        _ = D.δ_arc N := div_one _
    have h2 : Tendsto (fun N => (deriv (D.C_arc N j) (D.s_par N i j)).2.re - 1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using D.hε_zero.const_mul 2)
      filter_upwards [D.hΩ_sub, D.hC_diff, D.hC_approx, hbox_ev,
        D.hR_top.eventually (Filter.eventually_ge_atTop (2 * T_box + 2))] with N hΩs hCd hCa hbx hRbig
      let φ : ℂ → ℂ := fun s => (D.C_arc N j s).2 - s
      have hφ_diff : DifferentiableOn ℂ φ (D.Ω_R N) :=
        (differentiableOn_snd.comp (hCd j) (mapsTo_image _ _)).sub differentiableOn_id
      have hs_cb : (D.s_par N i j : ℂ) ∈ closedBall (0 : ℂ) T_box := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (hbx i j).2.1
      have hderiv_φ := norm_deriv_le_of_closedBall (D.hΩ_open N) (by linarith) (by linarith : T_box < D.R N)
        (mul_nonneg (D.hε_nn N) (by linarith)) hΩs hφ_diff (fun w hw => (hCa j w hw).2) _ hs_cb
      have hC_at : DifferentiableAt ℂ (D.C_arc N j) (D.s_par N i j : ℂ) :=
        (hCd j).differentiableAt ((D.hΩ_open N).mem_nhds (hΩs (closedBall_subset_closedBall (by linarith) hs_cb)))
      have h2_at : HasDerivAt (fun s => (D.C_arc N j s).2) (deriv (D.C_arc N j) (D.s_par N i j : ℂ)).2 (D.s_par N i j : ℂ) :=
        (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hC_at.hasDerivAt
      have hφ_d : deriv φ (D.s_par N i j : ℂ) = (deriv (D.C_arc N j) (D.s_par N i j : ℂ)).2 - 1 :=
        (h2_at.sub (hasDerivAt_id _)).deriv
      rw [hφ_d] at hderiv_φ
      rw [Real.norm_eq_abs]
      calc |(deriv (D.C_arc N j) (D.s_par N i j : ℂ)).2.re - 1|
          = |((deriv (D.C_arc N j) (D.s_par N i j : ℂ)).2 - 1).re| := by simp
        _ ≤ ‖(deriv (D.C_arc N j) (D.s_par N i j : ℂ)).2 - 1‖ := Complex.abs_re_le_norm _
        _ ≤ D.ε_arc N * D.R N / (D.R N - T_box) := hderiv_φ
        _ ≤ D.ε_arc N * D.R N / (D.R N / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (D.hε_nn N) (by linarith)) (by linarith) (by linarith)
        _ = 2 * D.ε_arc N := by field_simp [(by linarith : D.R N ≠ 0)]
    have h2' : Tendsto (fun N => (deriv (D.C_arc N j) (D.s_par N i j)).2.re) atTop (𝓝 1) := by
      simpa using h2.add_const (1 : ℝ)
    exact h1.prodMk_nhds h2'

end SmallParameterStandardMap.R22.Step5
