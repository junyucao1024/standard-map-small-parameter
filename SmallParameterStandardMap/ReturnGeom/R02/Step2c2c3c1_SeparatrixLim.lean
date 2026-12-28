module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c2c2_SwapReversibleChart
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

/-!
# `R02` Stage 2c2c3c1: Limiting Pendulum Separatrix, Eigenbasis ODE & Truncation Bounds

Constructs the closed-form holomorphic limiting unstable separatrix `sepLim` on `ball (0 : ℂ) (3/2)`
and proves:
1. Exact pendulum ODE `d/dτ [sepLim (e^τ u)] = pendVec (sepLim (e^τ u))` and exact match with
   `SmallParameterStandardMap.Q_conn` / `SmallParameterStandardMap.Y_conn` on `ℝ`.
2. Eigenbasis ODE `d/dτ [sepEig (e^τ u)] = ((sepEig u).1, -(sepEig u).2) + saddlePertLim (sepEig u)`.
3. Uniform exponential Lipschitz bound `‖saddleConjugated K z₁ - saddleConjugated K z₂‖ ≤ e^{(5/4) h} ‖z₁ - z₂‖`
   on a fixed ball `ball (0 : ℂ × ℂ) r_lip` via `holo2_fderiv_close_id`.
4. Quadratic holomorphic Taylor bound `quadratic_bound_holo` and one-step truncation error
   `‖saddleConjugated K (sepEig w) - sepEig (e^h w)‖ ≤ h (‖saddlePert K - saddlePertLim‖ + 3000 h)`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Complex `atanC`, limiting separatrix `sepLim`, and `Q_conn` / `Y_conn` match -/

/-- Holomorphic `arctan` on `ball (0 : ℂ) 1` via principal logarithm:
`atanC w = (1 / (2 i)) * (log(1 + i w) - log(1 - i w))`. -/
noncomputable def atanC (w : ℂ) : ℂ :=
  (1 / (2 * Complex.I)) * (Complex.log (1 + Complex.I * w) - Complex.log (1 - Complex.I * w))

/-- Scaling constant `cSep = 3 / (4 √2)` normalizing `sepLim'(0) = (1/√2, 1/√2)`. -/
noncomputable def cSep : ℝ := 3 / (4 * Real.sqrt 2)

/-- Limiting pendulum vector field `V(q, Y) = (Y, sin(3 q) / 3)` (`R02` Sec 2–3). -/
noncomputable def pendVec (z : ℂ × ℂ) : ℂ × ℂ := (z.2, Complex.sin (3 * z.1) / 3)

/-- Limiting unstable separatrix `sepLim` in slow coordinates `(q, Y)` centered at `(0, 0)`. -/
noncomputable def sepLim (u : ℂ) : ℂ × ℂ :=
  ((4 / 3 : ℂ) * atanC ((cSep : ℂ) * u),
   (u / (Real.sqrt 2 : ℂ)) / (1 + ((cSep : ℂ) * u) ^ 2))

/-- Limiting (`K = 0`) eigenbasis linear map `eigLin0 (u, v) = ((u - v)/√2, (u + v)/√2)`. -/
noncomputable def eigLin0 (z : ℂ × ℂ) : ℂ × ℂ :=
  ((z.1 - z.2) / (Real.sqrt 2 : ℂ), (z.1 + z.2) / (Real.sqrt 2 : ℂ))

/-- Inverse of `eigLin0`: `(q, Y) ↦ ((q + Y)/√2, (Y - q)/√2)`. -/
noncomputable def eigLin0Inv (z : ℂ × ℂ) : ℂ × ℂ :=
  ((z.1 + z.2) / (Real.sqrt 2 : ℂ), (z.2 - z.1) / (Real.sqrt 2 : ℂ))

/-- Limiting unstable separatrix in eigenbasis coordinates `(u, v)`. -/
noncomputable def sepEig (u : ℂ) : ℂ × ℂ := eigLin0Inv (sepLim u)

lemma cSep_bounds : 0 < cSep ∧ cSep < 3 / 5 := by
  have hs2 : (1.4 : ℝ) < Real.sqrt 2 := by
    calc (1.4 : ℝ) = Real.sqrt ((1.4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  refine ⟨by unfold cSep; positivity, ?_⟩
  unfold cSep; rw [div_lt_iff₀ (by positivity)]; linarith

lemma atanC_slit {w : ℂ} (hw : ‖w‖ < 1) :
    1 + Complex.I * w ∈ Complex.slitPlane ∧ 1 - Complex.I * w ∈ Complex.slitPlane := by
  have h1 : 0 < (1 + Complex.I * w).re := by
    have hi : |w.im| < 1 := (Complex.abs_im_le_norm w).trans_lt hw
    rw [Complex.add_re, Complex.one_re, Complex.I_mul_re]; linarith [(abs_lt.mp hi).2]
  have h2 : 0 < (1 - Complex.I * w).re := by
    have hi : |w.im| < 1 := (Complex.abs_im_le_norm w).trans_lt hw
    rw [Complex.sub_re, Complex.one_re, Complex.I_mul_re]; linarith [(abs_lt.mp hi).1]
  exact ⟨Or.inl h1, Or.inl h2⟩

lemma atanC_hasDerivAt {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt atanC ((1 + w ^ 2)⁻¹) w := by
  obtain ⟨hs1, hs2⟩ := atanC_slit hw
  have hne1 : 1 + Complex.I * w ≠ 0 := Complex.slitPlane_ne_zero hs1
  have hne2 : 1 - Complex.I * w ≠ 0 := Complex.slitPlane_ne_zero hs2
  have hd1 : HasDerivAt (fun z => Complex.log (1 + Complex.I * z)) (Complex.I / (1 + Complex.I * w)) w := by
    have ha : HasDerivAt (fun z => 1 + Complex.I * z) Complex.I w :=
      (((hasDerivAt_id w).const_mul Complex.I).const_add 1).congr_deriv (by ring)
    refine ((Complex.hasDerivAt_log hs1).comp w ha).congr_deriv ?_; ring
  have hd2 : HasDerivAt (fun z => Complex.log (1 - Complex.I * z)) (-Complex.I / (1 - Complex.I * w)) w := by
    have ha : HasDerivAt (fun z => 1 - Complex.I * z) (-Complex.I) w :=
      ((hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul Complex.I)).congr_deriv (by ring)
    refine ((Complex.hasDerivAt_log hs2).comp w ha).congr_deriv ?_; ring
  have hden : 1 + w ^ 2 = (1 + Complex.I * w) * (1 - Complex.I * w) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination w ^ 2 * hI2
  refine ((hd1.sub hd2).const_mul (1 / (2 * Complex.I))).congr_deriv ?_
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  rw [hden]; field_simp [hI, hne1, hne2]; ring

lemma atanC_zero : atanC 0 = 0 := by simp [atanC]

lemma atanC_neg (w : ℂ) : atanC (-w) = -atanC w := by
  unfold atanC; rw [mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]; ring

lemma atanC_real_eq_arctan {x : ℝ} (hx : |x| < 1) : atanC (x : ℂ) = (Real.arctan x : ℂ) := by
  let g : ℝ → ℂ := fun t => atanC (t : ℂ) - (Real.arctan t : ℂ)
  have hgd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt g 0 t := fun t ht => by
    have ht1 : ‖(t : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht
    have h1 : HasDerivAt (fun s : ℝ => atanC (s : ℂ)) ((1 + (t : ℂ) ^ 2)⁻¹) t := by
      simpa using (atanC_hasDerivAt ht1).comp_ofReal
    have h2 : HasDerivAt (fun s : ℝ => (Real.arctan s : ℂ)) (((1 / (1 + t ^ 2) : ℝ) : ℂ)) t :=
      (Real.hasDerivAt_arctan t).ofReal_comp
    refine (h1.sub h2).congr_deriv ?_; push_cast; ring
  have hconst := (convex_Ioo (-1 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hgd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt ht) (hgd t ht).differentiableAt,
        (hgd t ht).hasFDerivAt.fderiv]; ext; simp)
    (abs_lt.mp hx) (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [Complex.ofReal_zero, atanC_zero, Real.arctan_zero, Complex.ofReal_zero, sub_self]
  exact sub_eq_zero.mp (hconst.trans hg0)

lemma sin_four_atanC {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.sin (4 * atanC w) = 4 * w * (1 - w ^ 2) / (1 + w ^ 2) ^ 2 := by
  obtain ⟨hs1, hs2⟩ := atanC_slit hw
  have hne1 : 1 + Complex.I * w ≠ 0 := Complex.slitPlane_ne_zero hs1
  have hne2 : 1 - Complex.I * w ≠ 0 := Complex.slitPlane_ne_zero hs2
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h2I : 2 * Complex.I * atanC w = Complex.log (1 + Complex.I * w) - Complex.log (1 - Complex.I * w) := by
    unfold atanC; field_simp [hI]
  have he2 : Complex.exp (2 * Complex.I * atanC w) = (1 + Complex.I * w) / (1 - Complex.I * w) := by
    rw [h2I, Complex.exp_sub, Complex.exp_log hne1, Complex.exp_log hne2]
  have hem2 : Complex.exp (-(2 * Complex.I * atanC w)) = (1 - Complex.I * w) / (1 + Complex.I * w) := by
    rw [Complex.exp_neg, he2, inv_div]
  have he4 : Complex.exp (4 * atanC w * Complex.I) = ((1 + Complex.I * w) / (1 - Complex.I * w)) ^ 2 := by
    rw [show 4 * atanC w * Complex.I = 2 * Complex.I * atanC w + 2 * Complex.I * atanC w by ring,
      Complex.exp_add, he2, sq]
  have hem4 : Complex.exp (-(4 * atanC w) * Complex.I) = ((1 - Complex.I * w) / (1 + Complex.I * w)) ^ 2 := by
    rw [show -(4 * atanC w) * Complex.I = -(2 * Complex.I * atanC w) + -(2 * Complex.I * atanC w) by ring,
      Complex.exp_add, hem2, sq]
  have hden : 1 + w ^ 2 = (1 + Complex.I * w) * (1 - Complex.I * w) := by linear_combination w ^ 2 * hI2
  rw [Complex.sin, hem4, he4, hden]
  field_simp [hI, hne1, hne2]
  linear_combination (-8 * w - 8 * w ^ 3 * (Complex.I ^ 2 - 1)) * hI2

lemma sepLim_hasDerivAt_and_ode {u : ℂ} (hu : ‖u‖ < 3 / 2) :
    HasDerivAt sepLim
      ((1 / (Real.sqrt 2 : ℂ)) / (1 + ((cSep : ℂ) * u) ^ 2),
       (1 / (Real.sqrt 2 : ℂ)) * (1 - ((cSep : ℂ) * u) ^ 2) / (1 + ((cSep : ℂ) * u) ^ 2) ^ 2) u ∧
    HasDerivAt (fun τ : ℂ => sepLim (Complex.exp τ * u)) (pendVec (sepLim u)) 0 := by
  have hc := cSep_bounds
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcu : ‖(cSep : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc.1]; nlinarith [norm_nonneg u]
  have hden_ne : 1 + ((cSep : ℂ) * u) ^ 2 ≠ 0 := by
    intro h0
    have hnorm : ‖((cSep : ℂ) * u) ^ 2‖ = 1 := by
      have : ((cSep : ℂ) * u) ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    rw [norm_pow] at hnorm; nlinarith [norm_nonneg ((cSep : ℂ) * u)]
  have h43 : (4 / 3 : ℂ) * (cSep : ℂ) = 1 / (Real.sqrt 2 : ℂ) := by
    unfold cSep; push_cast; field_simp [hsq2]
  have hd1 : HasDerivAt (fun z => (sepLim z).1) ((1 / (Real.sqrt 2 : ℂ)) / (1 + ((cSep : ℂ) * u) ^ 2)) u := by
    have h1 := ((atanC_hasDerivAt hcu).comp u ((hasDerivAt_id u).const_mul (cSep : ℂ))).const_mul (4 / 3 : ℂ)
    refine h1.congr_deriv ?_
    calc (4 / 3 : ℂ) * ((1 + ((cSep : ℂ) * u) ^ 2)⁻¹ * ((cSep : ℂ) * 1))
        = ((4 / 3 : ℂ) * (cSep : ℂ)) / (1 + ((cSep : ℂ) * u) ^ 2) := by ring
      _ = (1 / (Real.sqrt 2 : ℂ)) / (1 + ((cSep : ℂ) * u) ^ 2) := by rw [h43]
  have hd2 : HasDerivAt (fun z => (sepLim z).2)
      ((1 / (Real.sqrt 2 : ℂ)) * (1 - ((cSep : ℂ) * u) ^ 2) / (1 + ((cSep : ℂ) * u) ^ 2) ^ 2) u := by
    have hnum : HasDerivAt (fun z : ℂ => z / (Real.sqrt 2 : ℂ)) (1 / (Real.sqrt 2 : ℂ)) u :=
      (hasDerivAt_id u).div_const (Real.sqrt 2 : ℂ)
    have hden : HasDerivAt (fun z : ℂ => 1 + ((cSep : ℂ) * z) ^ 2) (2 * (cSep : ℂ) ^ 2 * u) u := by
      have ha : HasDerivAt (fun z : ℂ => (cSep : ℂ) * z) (cSep : ℂ) u :=
        ((hasDerivAt_id u).const_mul (cSep : ℂ)).congr_deriv (by ring)
      exact ((ha.pow 2).const_add 1).congr_deriv (by ring)
    refine (hnum.div hden hden_ne).congr_deriv ?_; field_simp [hsq2, hden_ne]; ring
  set dsep : ℂ × ℂ := ((1 / (Real.sqrt 2 : ℂ)) / (1 + ((cSep : ℂ) * u) ^ 2),
      (1 / (Real.sqrt 2 : ℂ)) * (1 - ((cSep : ℂ) * u) ^ 2) / (1 + ((cSep : ℂ) * u) ^ 2) ^ 2)
  have hd : HasDerivAt sepLim dsep u := hd1.prodMk hd2
  refine ⟨hd, ?_⟩
  have hexp : HasDerivAt (fun τ : ℂ => Complex.exp τ * u) u (0 : ℂ) := by
    simpa using (Complex.hasDerivAt_exp (0 : ℂ)).mul_const u
  have hd0 : HasDerivAt sepLim dsep (Complex.exp (0 : ℂ) * u) := by rwa [Complex.exp_zero, one_mul]
  have hcomp := hd0.scomp (0 : ℂ) hexp
  refine hcomp.congr_deriv ?_
  unfold pendVec sepLim; dsimp only [dsep]
  have h3q : 3 * ((4 / 3 : ℂ) * atanC ((cSep : ℂ) * u)) = 4 * atanC ((cSep : ℂ) * u) := by ring
  rw [h3q, sin_four_atanC hcu]
  refine Prod.ext (by simp [smul_eq_mul]; ring) ?_
  simp only [Prod.smul_snd, smul_eq_mul]
  calc u * ((1 / (Real.sqrt 2 : ℂ)) * (1 - ((cSep : ℂ) * u) ^ 2) / (1 + ((cSep : ℂ) * u) ^ 2) ^ 2)
      = ((4 / 3 : ℂ) * (cSep : ℂ)) * u * (1 - ((cSep : ℂ) * u) ^ 2) / (1 + ((cSep : ℂ) * u) ^ 2) ^ 2 := by rw [h43]; ring
    _ = 4 * ((cSep : ℂ) * u) * (1 - ((cSep : ℂ) * u) ^ 2) / (1 + ((cSep : ℂ) * u) ^ 2) ^ 2 / 3 := by ring

lemma sepLim_matches_conn {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {ξ : ℝ} (hξ : ξ < 0) :
    let u : ℝ := sgn * (4 * Real.sqrt 2 / 3) * Real.exp ξ
    ((if sgn = 1 then ω else 2 * ω) + (sepLim (u : ℂ)).1.re = Q_conn sgn ξ) ∧
    (sepLim (u : ℂ)).2.re = Y_conn sgn ξ ∧
    (sepLim (u : ℂ)).1.im = 0 ∧ (sepLim (u : ℂ)).2.im = 0 := by
  intro u
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcu : cSep * u = sgn * Real.exp ξ := by dsimp [u, cSep]; field_simp [hsq2_ne]
  have hcu_lt : |cSep * u| < 1 := by
    rw [hcu, abs_mul, abs_of_pos (Real.exp_pos ξ)]
    rcases hsgn with rfl | rfl <;> simpa [Real.exp_lt_one_iff] using hξ
  have hatan : atanC ((cSep : ℂ) * (u : ℂ)) = (Real.arctan (sgn * Real.exp ξ) : ℂ) := by
    rw [← Complex.ofReal_mul, hcu]; exact atanC_real_eq_arctan (by rwa [← hcu])
  have h1 : (sepLim (u : ℂ)).1 = (((4 / 3 : ℝ) * Real.arctan (sgn * Real.exp ξ) : ℝ) : ℂ) := by
    unfold sepLim; dsimp only; rw [hatan]; push_cast; rfl
  have h2 : (sepLim (u : ℂ)).2 = ((Y_conn sgn ξ : ℝ) : ℂ) := by
    unfold sepLim Y_conn; dsimp only
    rw [← Complex.ofReal_mul, hcu, ← Complex.ofReal_div, ← Complex.ofReal_pow,
      ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div]
    congr 1; dsimp only [u]
    have hsq : (sgn * Real.exp ξ) ^ 2 = Real.exp (2 * ξ) := by
      rw [mul_pow, show Real.exp ξ ^ 2 = Real.exp (2 * ξ) by rw [sq, ← Real.exp_add]; ring_nf]
      rcases hsgn with rfl | rfl <;> norm_num
    rw [hsq]; field_simp [hsq2_ne]
  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold Q_conn SmallParameterStandardMap.ω
  rcases hsgn with rfl | rfl
  · simp; ring
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_mul, one_mul, Real.arctan_neg]; ring

/-! ## 2. Eigenbasis ODE for `sepEig` and uniform Lipschitz bound for `saddleConjugated K` -/

lemma eigLin0_inv (z : ℂ × ℂ) : eigLin0 (eigLin0Inv z) = z ∧ eigLin0Inv (eigLin0 z) = z := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  rcases z with ⟨a, b⟩; unfold eigLin0 eigLin0Inv; dsimp only
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · field_simp [hsq2_ne]; linear_combination -a * hsq2
  · field_simp [hsq2_ne]; linear_combination -b * hsq2
  · field_simp [hsq2_ne]; linear_combination -a * hsq2
  · field_simp [hsq2_ne]; linear_combination -b * hsq2

lemma sepEig_hasDerivAt_ode {u : ℂ} (hu : ‖u‖ < 3 / 2) :
    HasDerivAt (fun τ : ℂ => sepEig (Complex.exp τ * u))
      (((sepEig u).1 + (saddlePertLim (sepEig u)).1,
        -(sepEig u).2 + (saddlePertLim (sepEig u)).2)) 0 := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hode := (sepLim_hasDerivAt_and_ode hu).2
  have hlin : HasFDerivAt eigLin0Inv
      (((1 / (Real.sqrt 2 : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          (1 / (Real.sqrt 2 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
        ((-(1 / (Real.sqrt 2 : ℂ))) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          (1 / (Real.sqrt 2 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ)) (sepLim (Complex.exp (0 : ℂ) * u)) := by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := sepLim (Complex.exp (0 : ℂ) * u))).add
      (hasFDerivAt_snd (𝕜 := ℂ) (p := sepLim (Complex.exp (0 : ℂ) * u)))).const_mul (1 / (Real.sqrt 2 : ℂ))
    have h2 := ((hasFDerivAt_snd (𝕜 := ℂ) (p := sepLim (Complex.exp (0 : ℂ) * u))).sub
      (hasFDerivAt_fst (𝕜 := ℂ) (p := sepLim (Complex.exp (0 : ℂ) * u)))).const_mul (1 / (Real.sqrt 2 : ℂ))
    refine ((h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun z => by
      unfold eigLin0Inv; dsimp only [Pi.add_apply, Pi.sub_apply]
      exact Prod.ext (by ring) (by ring))).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp [Prod.ext_iff]; ring
  have hcomp : HasDerivAt (fun τ : ℂ => sepEig (Complex.exp τ * u)) (eigLin0Inv (pendVec (sepLim u))) 0 := by
    have hc := hlin.comp_hasDerivAt (0 : ℂ) hode
    refine hc.congr_deriv ?_; unfold eigLin0Inv; simp [Prod.ext_iff]; constructor <;> ring
  refine hcomp.congr_deriv ?_
  have hback : eigLin0 (sepEig u) = sepLim u := (eigLin0_inv (sepLim u)).1
  set z := sepEig u
  have hq : (sepLim u).1 = (z.1 - z.2) / (Real.sqrt 2 : ℂ) := by rw [← hback]; rfl
  have hY : (sepLim u).2 = (z.1 + z.2) / (Real.sqrt 2 : ℂ) := by rw [← hback]; rfl
  unfold eigLin0Inv pendVec saddlePertLim; dsimp only
  rw [hq, hY, show 3 * ((z.1 - z.2) / (Real.sqrt 2 : ℂ)) = 3 * (z.1 - z.2) / (Real.sqrt 2 : ℂ) by ring]
  refine Prod.ext ?_ ?_
  · field_simp [hsq2_ne]; linear_combination -3 * z.1 * hsq2
  · field_simp [hsq2_ne]; linear_combination 3 * z.2 * hsq2

lemma saddleConjugated_exp_lipschitz :
    ∃ K₀ r_lip : ℝ, 0 < K₀ ∧ 0 < r_lip ∧ r_lip ≤ 1 / 20 ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        let h := Splitting.R01.hSaddle K
        ∀ z₁ ∈ ball (0 : ℂ × ℂ) r_lip, ∀ z₂ ∈ ball (0 : ℂ × ℂ) r_lip,
          ‖saddleConjugated K z₁ - saddleConjugated K z₂‖ ≤ Real.exp ((5 / 4 : ℝ) * h) * ‖z₁ - z₂‖ := by
  obtain ⟨K_c, hKc, hconj⟩ := saddleConjugated_local_props
  obtain ⟨K_p, hKp, hpert, _⟩ := saddlePert_uniform_and_limit
  set R : ℝ := 1 / 5
  set r_lip : ℝ := min (1 / 20) (min (R / 8) (R ^ 2 / (2048 * (21 + R))))
  refine ⟨min K_c K_p, r_lip, by positivity, by dsimp [r_lip, R]; positivity, min_le_left _ _, ?_⟩
  intro K hK0 hKK
  obtain ⟨hh0, hh1, _, _, _, _, _, _⟩ := hconj hK0 (hKK.trans (min_le_left _ _))
  obtain ⟨hdiff_p, hbd_p, _, ⟨hd1u, hd1v⟩, ⟨hd2u, hd2v⟩, _⟩ := hpert hK0 (hKK.trans (min_le_right _ _))
  set h := Splitting.R01.hSaddle K
  let F : ℂ × ℂ → ℂ × ℂ := fun z => z + (4 : ℂ) • saddlePert K z
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ × ℂ) R) :=
    differentiableOn_id.add (hdiff_p.const_smul (4 : ℂ))
  have hF_bd : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖F z‖ ≤ 21 := fun z hz => by
    have hzn : ‖z‖ < 1 / 5 := mem_ball_zero_iff.mp hz
    have hp : ‖saddlePert K z‖ ≤ 5 := max_le (hbd_p z hz).1 (hbd_p z hz).2
    calc ‖z + (4 : ℂ) • saddlePert K z‖ ≤ ‖z‖ + ‖(4 : ℂ) • saddlePert K z‖ := norm_add_le _ _
      _ = ‖z‖ + 4 * ‖saddlePert K z‖ := by rw [norm_smul, Complex.norm_ofNat]
      _ ≤ 21 := by linarith
  have hP0_fderiv : fderiv ℂ (saddlePert K) 0 = 0 := by
    have hd0 := hdiff_p.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by dsimp [R]; positivity)))
    have hgu : HasDerivAt (fun u : ℂ => (u, (0 : ℂ))) ((1 : ℂ), (0 : ℂ)) 0 :=
      (hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ))
    have hgv : HasDerivAt (fun v : ℂ => ((0 : ℂ), v)) ((0 : ℂ), (1 : ℂ)) 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk (hasDerivAt_id' (0 : ℂ))
    have hcu := hd0.hasFDerivAt.comp_hasDerivAt (f := fun u : ℂ => (u, (0 : ℂ))) (0 : ℂ) hgu
    have hcv := hd0.hasFDerivAt.comp_hasDerivAt (f := fun v : ℂ => ((0 : ℂ), v)) (0 : ℂ) hgv
    have hf10 : (fderiv ℂ (saddlePert K) 0 (1, 0)).1 = 0 := by
      have := ((hasFDerivAt_fst (𝕜 := ℂ) (p := saddlePert K 0)).comp_hasDerivAt 0 hcu).deriv
      simpa [Function.comp_def, hd1u] using this.symm
    have hf20 : (fderiv ℂ (saddlePert K) 0 (1, 0)).2 = 0 := by
      have := ((hasFDerivAt_snd (𝕜 := ℂ) (p := saddlePert K 0)).comp_hasDerivAt 0 hcu).deriv
      simpa [Function.comp_def, hd2u] using this.symm
    have hf01 : (fderiv ℂ (saddlePert K) 0 (0, 1)).1 = 0 := by
      have := ((hasFDerivAt_fst (𝕜 := ℂ) (p := saddlePert K 0)).comp_hasDerivAt 0 hcv).deriv
      simpa [Function.comp_def, hd1v] using this.symm
    have hf02 : (fderiv ℂ (saddlePert K) 0 (0, 1)).2 = 0 := by
      have := ((hasFDerivAt_snd (𝕜 := ℂ) (p := saddlePert K 0)).comp_hasDerivAt 0 hcv).deriv
      simpa [Function.comp_def, hd2v] using this.symm
    have h10_z : fderiv ℂ (saddlePert K) 0 (1, 0) = (0, 0) := Prod.ext hf10 hf20
    have h01_z : fderiv ℂ (saddlePert K) 0 (0, 1) = (0, 0) := Prod.ext hf01 hf02
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    have hdec : (a, b) = a • ((1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    rw [hdec, map_add, map_smul, map_smul, h10_z, h01_z]; simp
  have hF_J0 : jacMat F 0 = 1 := by
    have hd0 := hdiff_p.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by dsimp [R]; positivity)))
    have hfd : HasFDerivAt F (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
      have h1 := (hasFDerivAt_id (0 : ℂ × ℂ)).add (hd0.hasFDerivAt.const_smul (4 : ℂ))
      have hz : (4 : ℂ) • (0 : (ℂ × ℂ) →L[ℂ] ℂ × ℂ) = 0 := by ext <;> simp
      rwa [hP0_fderiv, hz, add_zero] at h1
    exact jacMat_eq_of_hasFDerivAt (M := 1) hfd (by simp) (by simp)
  have hclose := holo2_fderiv_close_id (by dsimp [R]; positivity) (by norm_num : (1 : ℝ) ≤ 21) hF_diff hF_J0 hF_bd
  have hP_lip : ∀ z ∈ ball (0 : ℂ × ℂ) r_lip, ‖fderiv ℂ (saddlePert K) z‖ ≤ 1 / 8 := fun z hz => by
    have hz' : z ∈ ball (0 : ℂ × ℂ) (min (R / 8) (R ^ 2 / (2048 * (21 + R)))) :=
      ball_subset_ball (min_le_right _ _) hz
    have hzR : z ∈ ball (0 : ℂ × ℂ) R := ball_subset_ball ((min_le_left _ _).trans (by dsimp [R]; norm_num)) hz'
    have hd := hdiff_p.differentiableAt (isOpen_ball.mem_nhds hzR)
    have hfd : fderiv ℂ F z - ContinuousLinearMap.id ℂ (ℂ × ℂ) = (4 : ℂ) • fderiv ℂ (saddlePert K) z := by
      have hF_fd : HasFDerivAt F (ContinuousLinearMap.id ℂ (ℂ × ℂ) + (4 : ℂ) • fderiv ℂ (saddlePert K) z) z :=
        (hasFDerivAt_id z).add (hd.hasFDerivAt.const_smul (4 : ℂ))
      rw [hF_fd.fderiv]; abel
    have hc := hclose z hz'; rw [hfd, norm_smul, Complex.norm_ofNat] at hc; linarith
  have hP_mvt : ∀ z₁ ∈ ball (0 : ℂ × ℂ) r_lip, ∀ z₂ ∈ ball (0 : ℂ × ℂ) r_lip,
      ‖saddlePert K z₁ - saddlePert K z₂‖ ≤ (1 / 8 : ℝ) * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ => by
    have hsub : ball (0 : ℂ × ℂ) r_lip ⊆ ball (0 : ℂ × ℂ) R :=
      ball_subset_ball ((min_le_left _ _).trans (by dsimp [R]; norm_num))
    exact (convex_ball (0 : ℂ × ℂ) r_lip).norm_image_sub_le_of_norm_fderivWithin_le
      (fun z hz => (hdiff_p.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hz)
          (hdiff_p.differentiableAt (isOpen_ball.mem_nhds (hsub hz)))]
        exact hP_lip z hz) hz₂ hz₁
  dsimp only
  intro z₁ hz₁ z₂ hz₂
  have hdecomp : saddleConjugated K z₁ - saddleConjugated K z₂ =
      (Complex.exp (h : ℂ) * (z₁.1 - z₂.1), Complex.exp (-(h : ℂ)) * (z₁.2 - z₂.2)) +
      (h : ℂ) • (saddlePert K z₁ - saddlePert K z₂) := by
    unfold saddlePert; have hhne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
    change _ = (_, _) + (h : ℂ) • ((_, _) - (_, _))
    have hh_eq : Splitting.R01.hSaddle K = h := rfl
    rw [hh_eq]
    refine Prod.ext ?_ ?_ <;> (dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub]; field_simp [hhne]; ring)
  rw [hdecomp]
  have hlin_bd : ‖(Complex.exp (h : ℂ) * (z₁.1 - z₂.1), Complex.exp (-(h : ℂ)) * (z₁.2 - z₂.2))‖ ≤
      Real.exp h * ‖z₁ - z₂‖ := by
    rw [Prod.norm_def]
    have he1 : ‖Complex.exp (h : ℂ)‖ = Real.exp h := by rw [Complex.norm_exp, Complex.ofReal_re]
    have he2 : ‖Complex.exp (-(h : ℂ))‖ ≤ Real.exp h := by
      rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]; exact Real.exp_le_exp.mpr (by linarith)
    refine max_le ?_ ?_
    · rw [norm_mul, he1]; exact mul_le_mul_of_nonneg_left (le_max_left ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖) (Real.exp_pos h).le
    · rw [norm_mul]; exact mul_le_mul he2 (le_max_right ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖) (norm_nonneg _) (Real.exp_pos h).le
  have hp_bd : ‖(h : ℂ) • (saddlePert K z₁ - saddlePert K z₂)‖ ≤ (h / 8) * ‖z₁ - z₂‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
    have := hP_mvt z₁ hz₁ z₂ hz₂; nlinarith
  have hexp_ge : Real.exp h + h / 8 ≤ Real.exp ((5 / 4 : ℝ) * h) := by
    have h1 : 1 + h / 4 ≤ Real.exp (h / 4) := by linarith [Real.add_one_le_exp (h / 4)]
    have h2 : Real.exp h * Real.exp (h / 4) = Real.exp ((5 / 4 : ℝ) * h) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : 1 ≤ Real.exp h := Real.one_le_exp hh0.le
    nlinarith [Real.exp_pos h]
  calc ‖_ + _‖ ≤ Real.exp h * ‖z₁ - z₂‖ + (h / 8) * ‖z₁ - z₂‖ := (norm_add_le _ _).trans (add_le_add hlin_bd hp_bd)
    _ = (Real.exp h + h / 8) * ‖z₁ - z₂‖ := by ring
    _ ≤ Real.exp ((5 / 4 : ℝ) * h) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hexp_ge (norm_nonneg _)

/-! ## 3. Quadratic holomorphic Taylor bound & one-step truncation error for `sepEig` -/

lemma quadratic_bound_holo {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) {f : ℂ → ℂ × ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) (2 * ρ)))
    (hbd : ∀ w ∈ ball (0 : ℂ) (2 * ρ), ‖f w‖ ≤ M) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0) :
    ∀ w ∈ ball (0 : ℂ) ρ, ‖f w‖ ≤ (16 * M / ρ ^ 2) * ‖w‖ ^ 2 := by
  have hcomp : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 (2 * ρ)) → (∀ w ∈ ball 0 (2 * ρ), ‖g w‖ ≤ M) →
      g 0 = 0 → deriv g 0 = 0 → ∀ w ∈ ball (0 : ℂ) ρ, ‖g w‖ ≤ (16 * M / ρ ^ 2) * ‖w‖ ^ 2 := by
    intro g hg hg_bd hg0 hdg0 w hw
    have h1 : ∀ z ∈ ball (0 : ℂ) (3 / 2 * ρ), ‖deriv g z‖ ≤ 4 * M / ρ := fun z hz => by
      have hsub : ball z (ρ / 2) ⊆ ball (0 : ℂ) (2 * ρ) := fun ζ hζ => by
        rw [mem_ball, dist_eq_norm] at hζ; rw [mem_ball_zero_iff] at hz ⊢
        have htri := norm_add_le (ζ - z) z; rw [sub_add_cancel] at htri; linarith
      have hsh : DifferentiableOn ℂ (fun ζ => g (z + ζ)) (ball 0 (ρ / 2)) :=
        hg.comp ((differentiableOn_const z).add differentiableOn_id)
          (fun ζ hζ => hsub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hζ))
      have hbd_sh : ∀ ζ ∈ closedBall (0 : ℂ) (ρ / 4), ‖g (z + ζ)‖ ≤ M := fun ζ hζ =>
        hg_bd _ (hsub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (mem_closedBall_zero_iff.mp hζ).trans_lt (by linarith)))
      have hd_eq : deriv (fun ζ => g (z + ζ)) 0 = deriv g z := by
        simpa [add_comm] using deriv_comp_add_const g z 0
      have hc := norm_deriv_le_of_closedBall hsh (by positivity : 0 < ρ / 4) (closedBall_subset_ball (by linarith)) hbd_sh
      rw [hd_eq] at hc; linarith [show M / (ρ / 4) = 4 * M / ρ by ring]
    have hdg_diff : DifferentiableOn ℂ (deriv g) (ball 0 (3 / 2 * ρ)) :=
      ((hg.analyticOnNhd isOpen_ball).deriv.differentiableOn).mono (ball_subset_ball (by linarith))
    have h2 : ∀ z ∈ ball (0 : ℂ) ρ, ‖deriv (deriv g) z‖ ≤ 16 * M / ρ ^ 2 := fun z hz => by
      have hsub : ball z (ρ / 2) ⊆ ball (0 : ℂ) (3 / 2 * ρ) := fun ζ hζ => by
        rw [mem_ball, dist_eq_norm] at hζ; rw [mem_ball_zero_iff] at hz ⊢
        have htri := norm_add_le (ζ - z) z; rw [sub_add_cancel] at htri; linarith
      have hsh : DifferentiableOn ℂ (fun ζ => deriv g (z + ζ)) (ball 0 (ρ / 2)) :=
        hdg_diff.comp ((differentiableOn_const z).add differentiableOn_id)
          (fun ζ hζ => hsub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hζ))
      have hbd_sh : ∀ ζ ∈ closedBall (0 : ℂ) (ρ / 4), ‖deriv g (z + ζ)‖ ≤ 4 * M / ρ := fun ζ hζ =>
        h1 _ (hsub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (mem_closedBall_zero_iff.mp hζ).trans_lt (by linarith)))
      have hd_eq : deriv (fun ζ => deriv g (z + ζ)) 0 = deriv (deriv g) z := by
        simpa [add_comm] using deriv_comp_add_const (deriv g) z 0
      have hc := norm_deriv_le_of_closedBall hsh (by positivity : 0 < ρ / 4) (closedBall_subset_ball (by linarith)) hbd_sh
      rw [hd_eq] at hc; linarith [show (4 * M / ρ) / (ρ / 4) = 16 * M / ρ ^ 2 by field_simp [hρ.ne']; ring]
    have hdg_lin : ∀ z ∈ ball (0 : ℂ) ρ, ‖deriv g z‖ ≤ (16 * M / ρ ^ 2) * ‖z‖ := fun z hz => by
      have hm := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
        (fun u hu => hdg_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hu)))
        h2 (mem_ball_self hρ) hz
      simpa [hdg0] using hm
    have hsub_w : closedBall (0 : ℂ) ‖w‖ ⊆ ball (0 : ℂ) ρ := fun z hz => by
      rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff] at hw ⊢; linarith
    have hm2 := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hg.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) (hsub_w hz))))
      (fun z hz => (hdg_lin z (hsub_w hz)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (by positivity)))
      (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
    simpa [hg0, sq, mul_assoc] using hm2
  have hdf_at := hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  have hd1 : deriv (fun z => (f z).1) 0 = 0 := by
    have := ((hasFDerivAt_fst (𝕜 := ℂ) (p := f 0)).comp_hasDerivAt 0 hdf_at.hasDerivAt).deriv
    change deriv (fun z => (f z).1) 0 = (deriv f 0).1 at this; rw [this, hdf0]; rfl
  have hd2 : deriv (fun z => (f z).2) 0 = 0 := by
    have := ((hasFDerivAt_snd (𝕜 := ℂ) (p := f 0)).comp_hasDerivAt 0 hdf_at.hasDerivAt).deriv
    change deriv (fun z => (f z).2) 0 = (deriv f 0).2 at this; rw [this, hdf0]; rfl
  intro w hw; rw [Prod.norm_def]
  exact max_le
    (hcomp _ (differentiable_fst.comp_differentiableOn hf) (fun z hz => (le_max_left _ _).trans (hbd z hz))
      (congrArg Prod.fst hf0) hd1 w hw)
    (hcomp _ (differentiable_snd.comp_differentiableOn hf) (fun z hz => (le_max_right _ _).trans (hbd z hz))
      (congrArg Prod.snd hf0) hd2 w hw)

lemma sepEig_norm_and_bounds {u : ℂ} (hu : ‖u‖ < 1) :
    ‖sepLim u‖ ≤ 3 * ‖u‖ ∧ ‖sepEig u‖ ≤ 6 * ‖u‖ := by
  have hc := cSep_bounds
  have hs2 : (1.4 : ℝ) < Real.sqrt 2 := by
    calc (1.4 : ℝ) = Real.sqrt ((1.4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hcu_bd : ∀ z : ℂ, ‖z‖ < 1 → 1 / 2 ≤ ‖1 + ((cSep : ℂ) * z) ^ 2‖ := fun z hz => by
    have hcz : ‖((cSep : ℂ) * z) ^ 2‖ ≤ 9 / 25 := by
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc.1]
      have h1 : cSep * ‖z‖ ≤ 3 / 5 := by nlinarith [norm_nonneg z]
      nlinarith [mul_nonneg hc.1.le (norm_nonneg z)]
    have htri := norm_sub_norm_le (1 : ℂ) (-((cSep : ℂ) * z) ^ 2)
    simp only [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith
  have h1 : ‖(sepLim u).1‖ ≤ 3 * ‖u‖ := by
    have hdiff : ∀ z ∈ closedBall (0 : ℂ) ‖u‖, HasDerivAt (fun w => (sepLim w).1)
        ((1 / (Real.sqrt 2 : ℂ)) / (1 + ((cSep : ℂ) * z) ^ 2)) z := fun z hz => by
      have hz1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.mp hz).trans_lt hu
      exact (hasFDerivAt_fst (𝕜 := ℂ) (p := sepLim z)).comp_hasDerivAt z (sepLim_hasDerivAt_and_ode (by linarith)).1
    have hder_bd : ∀ z ∈ closedBall (0 : ℂ) ‖u‖, ‖deriv (fun w => (sepLim w).1) z‖ ≤ 3 := fun z hz => by
      rw [(hdiff z hz).deriv, norm_div, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hd := hcu_bd z ((mem_closedBall_zero_iff.mp hz).trans_lt hu)
      rw [div_le_iff₀ (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    have hm := (convex_closedBall (0 : ℂ) ‖u‖).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hdiff z hz).differentiableAt) hder_bd
      (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
    have h0 : (sepLim 0).1 = 0 := by simp [sepLim, atanC_zero]
    simpa [h0] using hm
  have h2 : ‖(sepLim u).2‖ ≤ 3 * ‖u‖ := by
    unfold sepLim; dsimp only
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hd := hcu_bd u hu
    have hden : 1 / 2 * 1.4 ≤ ‖1 + ((cSep : ℂ) * u) ^ 2‖ * Real.sqrt 2 := by nlinarith
    rw [div_le_iff₀ (by linarith), div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg u]
  refine ⟨max_le h1 h2, ?_⟩
  unfold sepEig eigLin0Inv; rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [norm_add_le (sepLim u).1 (sepLim u).2, norm_nonneg u]
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [norm_sub_le (sepLim u).2 (sepLim u).1, norm_nonneg u]

lemma sepEig_step_truncation {K : ℝ} {w : ℂ} (hh0 : 0 < Splitting.R01.hSaddle K)
    (hh1 : Splitting.R01.hSaddle K ≤ 1 / 2) (hw : ‖w‖ < 1 / 8) :
    let h := Splitting.R01.hSaddle K
    ‖saddleConjugated K (sepEig w) - sepEig (Complex.exp (h : ℂ) * w)‖ ≤
      h * (‖saddlePert K (sepEig w) - saddlePertLim (sepEig w)‖ + 3000 * h) := by
  dsimp only
  set h := Splitting.R01.hSaddle K
  let φ : ℂ → ℂ × ℂ := fun τ => sepEig (Complex.exp τ * w)
  let v0 : ℂ × ℂ := ((sepEig w).1 + (saddlePertLim (sepEig w)).1, -(sepEig w).2 + (saddlePertLim (sepEig w)).2)
  let ψ : ℂ → ℂ × ℂ := fun τ => φ τ - φ 0 - τ • v0
  have he_lt : ∀ τ ∈ ball (0 : ℂ) (6 / 5), ‖Complex.exp τ * w‖ < 1 / 2 := fun τ hτ => by
    have hre : τ.re < 6 / 5 := (Complex.re_le_norm τ).trans_lt (mem_ball_zero_iff.mp hτ)
    have he : Real.exp (6 / 5 : ℝ) < 4 := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have hp5 : Real.exp (6 / 5 : ℝ) ^ 5 = Real.exp 1 ^ 6 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
      have h6 : Real.exp 1 ^ 6 < 420 := by
        have ha : Real.exp 1 ^ 2 < 7.4 := by nlinarith [Real.exp_pos 1]
        have hb : Real.exp 1 ^ 4 < 55 := by nlinarith [sq_nonneg (Real.exp 1 ^ 2)]
        nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1 ^ 2)]
      by_contra hge; push Not at hge
      have : (4 : ℝ) ^ 5 ≤ Real.exp (6 / 5 : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5
      norm_num at this; linarith
    rw [norm_mul, Complex.norm_exp]
    have hlt : Real.exp τ.re < 4 := (Real.exp_lt_exp.mpr hre).trans he
    nlinarith [Real.exp_pos τ.re, norm_nonneg w]
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) (6 / 5)) := fun τ hτ => by
    have h1 := he_lt τ hτ
    have hd_sep : DifferentiableAt ℂ sepLim (Complex.exp τ * w) :=
      (sepLim_hasDerivAt_and_ode (by linarith)).1.differentiableAt
    have hd_eig : DifferentiableAt ℂ eigLin0Inv (sepLim (Complex.exp τ * w)) := by
      have hfa := ((hasFDerivAt_fst (𝕜 := ℂ) (p := sepLim (Complex.exp τ * w))).add
        (hasFDerivAt_snd (𝕜 := ℂ) (p := sepLim (Complex.exp τ * w)))).const_mul (1 / (Real.sqrt 2 : ℂ))
      have hfb := ((hasFDerivAt_snd (𝕜 := ℂ) (p := sepLim (Complex.exp τ * w))).sub
        (hasFDerivAt_fst (𝕜 := ℂ) (p := sepLim (Complex.exp τ * w)))).const_mul (1 / (Real.sqrt 2 : ℂ))
      exact ((hfa.prodMk hfb).congr_of_eventuallyEq (Eventually.of_forall fun z => by
        unfold eigLin0Inv; dsimp only [Pi.add_apply, Pi.sub_apply]
        exact Prod.ext (by ring) (by ring))).differentiableAt
    exact ((hd_eig.comp _ hd_sep).comp τ (Complex.differentiableAt_exp.mul_const w)).differentiableWithinAt
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) (6 / 5)) :=
    (hφ_diff.sub (differentiableOn_const _)).sub (differentiableOn_id.smul_const v0)
  have hsepw : ‖sepEig w‖ ≤ 3 / 4 := by have := (sepEig_norm_and_bounds (by linarith)).2; linarith
  have hplim_bd : ‖saddlePertLim (sepEig w)‖ ≤ 20 := by
    unfold saddlePertLim; dsimp only
    have hs2 : (1.4 : ℝ) < Real.sqrt 2 := by
      calc (1.4 : ℝ) = Real.sqrt ((1.4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hz1 : ‖(sepEig w).1‖ ≤ 3 / 4 := (le_max_left _ _).trans hsepw
    have hz2 : ‖(sepEig w).2‖ ≤ 3 / 4 := (le_max_right _ _).trans hsepw
    have hw_n : ‖3 * ((sepEig w).1 - (sepEig w).2) / (Real.sqrt 2 : ℂ)‖ ≤ 4 := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        div_le_iff₀ (by linarith)]
      linarith [norm_sub_le (sepEig w).1 (sepEig w).2]
    have hsin : ‖Complex.sin (3 * ((sepEig w).1 - (sepEig w).2) / (Real.sqrt 2 : ℂ))‖ ≤ 60 := by
      have h1 : ‖Complex.sin (3 * ((sepEig w).1 - (sepEig w).2) / (Real.sqrt 2 : ℂ))‖ ≤ Real.exp 4 :=
        (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ((Complex.abs_im_le_norm _).trans hw_n))
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
      have hsq : Real.exp 1 ^ 2 < 7.4 := by nlinarith [Real.exp_pos 1]
      rw [h4] at h1; nlinarith [sq_nonneg (Real.exp 1 ^ 2)]
    have h1 : ‖(Complex.sin (3 * ((sepEig w).1 - (sepEig w).2) / (Real.sqrt 2 : ℂ)) -
        3 * ((sepEig w).1 - (sepEig w).2) / (Real.sqrt 2 : ℂ)) / (3 * (Real.sqrt 2 : ℂ))‖ ≤ 20 := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        div_le_iff₀ (by positivity)]
      linarith [norm_sub_le (Complex.sin (3 * ((sepEig w).1 - (sepEig w).2) / (Real.sqrt 2 : ℂ)))
        (3 * ((sepEig w).1 - (sepEig w).2) / (Real.sqrt 2 : ℂ))]
    exact max_le h1 h1
  have hv0_bd : ‖v0‖ ≤ 21 := by
    rw [Prod.norm_def] at hsepw hplim_bd
    have h1 : ‖v0.1‖ ≤ 21 := by
      dsimp only [v0]
      have := norm_add_le (sepEig w).1 (saddlePertLim (sepEig w)).1
      linarith [le_max_left ‖(sepEig w).1‖ ‖(sepEig w).2‖, le_max_left ‖(saddlePertLim (sepEig w)).1‖ ‖(saddlePertLim (sepEig w)).2‖]
    have h2 : ‖v0.2‖ ≤ 21 := by
      dsimp only [v0]
      have := norm_add_le (-(sepEig w).2) (saddlePertLim (sepEig w)).2
      rw [norm_neg] at this
      linarith [le_max_right ‖(sepEig w).1‖ ‖(sepEig w).2‖, le_max_right ‖(saddlePertLim (sepEig w)).1‖ ‖(saddlePertLim (sepEig w)).2‖]
    exact max_le h1 h2
  have hψ_bd : ∀ τ ∈ ball (0 : ℂ) (2 * (3 / 5)), ‖ψ τ‖ ≤ 40 := fun τ hτ => by
    have hτ' : τ ∈ ball (0 : ℂ) (6 / 5) := by simpa [show (2 : ℝ) * (3 / 5) = 6 / 5 by norm_num] using hτ
    have hφτ : ‖φ τ‖ ≤ 3 := by
      have h1 := (sepEig_norm_and_bounds ((he_lt τ hτ').trans (by norm_num : (1 / 2 : ℝ) < 1))).2
      linarith [he_lt τ hτ']
    have hφ0 : ‖φ 0‖ ≤ 3 := by simpa [φ] using hsepw.trans (by norm_num)
    have hτn : ‖τ‖ < 6 / 5 := mem_ball_zero_iff.mp hτ'
    have hsm : ‖τ • v0‖ ≤ 26 := by rw [norm_smul]; nlinarith [norm_nonneg τ, norm_nonneg v0]
    have ht1 := norm_sub_le (φ τ - φ 0) (τ • v0)
    have ht2 := norm_sub_le (φ τ) (φ 0)
    linarith
  have hdψ0 : deriv ψ 0 = 0 := by
    have h1 := sepEig_hasDerivAt_ode (by linarith : ‖w‖ < 3 / 2)
    have h2 : HasDerivAt (fun τ : ℂ => τ • v0) v0 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v0
    exact ((h1.sub_const (φ 0)).sub h2).deriv.trans (sub_self v0)
  have hquad := quadratic_bound_holo (ρ := 3 / 5) (M := 40) (by norm_num) (by norm_num)
    (by simpa [show (2 : ℝ) * (3 / 5) = 6 / 5 by norm_num] using hψ_diff) hψ_bd (by simp [ψ]) hdψ0
    (h : ℂ) (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]; linarith)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0] at hquad
  have hq_le : ‖ψ (h : ℂ)‖ ≤ 2000 * h ^ 2 := by
    have : 16 * (40 : ℝ) / (3 / 5 : ℝ) ^ 2 ≤ 2000 := by norm_num
    nlinarith [sq_nonneg h]
  have hexp_err : |Real.exp h - 1 - h| ≤ 2 * h ^ 2 ∧ |Real.exp (-h) - 1 + h| ≤ 2 * h ^ 2 := by
    have h1 : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
    have h2 : 1 - h ≤ Real.exp (-h) := by linarith [Real.add_one_le_exp (-h)]
    have hprod : Real.exp h * Real.exp (-h) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have ha : Real.exp h ≤ 1 + h + 2 * h ^ 2 := by
      have : Real.exp h * (1 - h) ≤ 1 := (mul_le_mul_of_nonneg_left h2 (Real.exp_pos h).le).trans_eq hprod
      nlinarith
    have hb : Real.exp (-h) ≤ 1 - h + 2 * h ^ 2 := by
      have : Real.exp (-h) * (1 + h) ≤ 1 := (mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-h)).le).trans_eq (by rw [mul_comm, hprod])
      nlinarith
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hlin_diff : ‖saddleConjugated K (sepEig w) - (sepEig w + (h : ℂ) • v0)‖ ≤
      h * ‖saddlePert K (sepEig w) - saddlePertLim (sepEig w)‖ + 2 * h ^ 2 := by
    have hdecomp : saddleConjugated K (sepEig w) - (sepEig w + (h : ℂ) • v0) =
        (((Real.exp h - 1 - h : ℝ) : ℂ) * (sepEig w).1, ((Real.exp (-h) - 1 + h : ℝ) : ℂ) * (sepEig w).2) +
        (h : ℂ) • (saddlePert K (sepEig w) - saddlePertLim (sepEig w)) := by
      unfold saddlePert v0; have hhne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
      have hh_eq : Splitting.R01.hSaddle K = h := rfl
      rw [hh_eq]
      refine Prod.ext ?_ ?_ <;> (dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; field_simp [hhne]; ring)
    rw [hdecomp]
    have hrem : ‖(((Real.exp h - 1 - h : ℝ) : ℂ) * (sepEig w).1,
        ((Real.exp (-h) - 1 + h : ℝ) : ℂ) * (sepEig w).2)‖ ≤ 2 * h ^ 2 := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hz1 : ‖(sepEig w).1‖ ≤ 3 / 4 := (le_max_left _ _).trans hsepw
        nlinarith [hexp_err.1, norm_nonneg (sepEig w).1, sq_nonneg h]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hz2 : ‖(sepEig w).2‖ ≤ 3 / 4 := (le_max_right _ _).trans hsepw
        nlinarith [hexp_err.2, norm_nonneg (sepEig w).2, sq_nonneg h]
    have hsm : ‖(h : ℂ) • (saddlePert K (sepEig w) - saddlePertLim (sepEig w))‖ =
        h * ‖saddlePert K (sepEig w) - saddlePertLim (sepEig w)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
    linarith [norm_add_le (((Real.exp h - 1 - h : ℝ) : ℂ) * (sepEig w).1,
      ((Real.exp (-h) - 1 + h : ℝ) : ℂ) * (sepEig w).2)
      ((h : ℂ) • (saddlePert K (sepEig w) - saddlePertLim (sepEig w)))]
  have hrew : saddleConjugated K (sepEig w) - sepEig (Complex.exp (h : ℂ) * w) =
      (saddleConjugated K (sepEig w) - (sepEig w + (h : ℂ) • v0)) - ψ (h : ℂ) := by
    dsimp only [ψ, φ]; rw [Complex.exp_zero, one_mul]; abel
  rw [hrew]
  have htri := norm_sub_le (saddleConjugated K (sepEig w) - (sepEig w + (h : ℂ) • v0)) (ψ (h : ℂ))
  nlinarith

end SmallParameterStandardMap.ReturnGeom.R02
