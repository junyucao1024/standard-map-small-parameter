module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c3b_PeriodicCharts
public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c3c1_SeparatrixLim

@[expose] public section

/-!
# `R02` Stage 3a1: Complex Limiting Pendulum Connection & Compact-Segment Flow Shadowing

1. Defines the complex limiting pendulum connection `connLim sgn ξ = (Q_conn_C sgn ξ, Y_conn_C sgn ξ)`
   on the full strip `{|Im ξ| < π / 2}` using `atanC ((exp ξ - 1) / (exp ξ + 1))`.
2. Proves exact real restriction `(Q_conn sgn ξ, Y_conn sgn ξ)`, exact `slowRevPi` symmetry
   `connLim sgn (-ξ) = slowRevPi (connLim sgn ξ)`, exact pendulum ODE `connLim' = pendVec ∘ connLim`,
   and exact algebraic matching with `sepLim` on both half-strips `{Re ξ < 0}` and `{Re ξ > 0}`.
3. Proves uniform compact-segment shadowing of `connLim sgn (ξ + n h)` by `(slowStep3 K)^[n]`
   over `O(1/h)` steps (`0 ≤ n h ≤ T_max`) via discrete Grönwall from `slowStep3_asymp`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Complex limiting pendulum connection `connLim` on `|Im ξ| < π / 2` -/

/-- Möbius-shifted argument `tanh(ξ / 2) = (e^ξ - 1) / (e^ξ + 1)` mapping `{|Im ξ| < π/2}` into `ball 0 1`. -/
noncomputable def tanhHalfC (ξ : ℂ) : ℂ := (Complex.exp ξ - 1) / (Complex.exp ξ + 1)

/-- Complex limiting pendulum connection angle `Q_sgn(ξ)` on `{|Im ξ| < π/2}`. -/
noncomputable def Q_conn_C (sgn : ℝ) (ξ : ℂ) : ℂ :=
  (Real.pi : ℂ) + (sgn : ℂ) * (4 / 3 : ℂ) * atanC (tanhHalfC ξ)

/-- Complex limiting pendulum connection velocity `Y_sgn(ξ)` on `{|Im ξ| < π/2}`. -/
noncomputable def Y_conn_C (sgn : ℝ) (ξ : ℂ) : ℂ :=
  (sgn : ℂ) * (4 / 3 : ℂ) * (Complex.exp ξ / (1 + Complex.exp (2 * ξ)))

/-- Full complex limiting pendulum connection `(Q_sgn(ξ), Y_sgn(ξ))` on `{|Im ξ| < π/2}`. -/
noncomputable def connLim (sgn : ℝ) (ξ : ℂ) : ℂ × ℂ := (Q_conn_C sgn ξ, Y_conn_C sgn ξ)

lemma exp_add_one_ne_zero_of_strip {ξ : ℂ} (hξ : |ξ.im| < Real.pi / 2) :
    Complex.exp ξ + 1 ≠ 0 ∧ 1 + Complex.exp (2 * ξ) ≠ 0 ∧ ‖tanhHalfC ξ‖ < 1 := by
  have hcos : 0 < Real.cos ξ.im := Real.cos_pos_of_mem_Ioo (abs_lt.mp hξ)
  have hre_pos : 0 < (Complex.exp ξ).re := by
    rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) hcos
  have hne1 : Complex.exp ξ + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hre; linarith
  have hnorm_lt : ‖Complex.exp ξ - 1‖ < ‖Complex.exp ξ + 1‖ := by
    have hsq : ‖Complex.exp ξ - 1‖ ^ 2 < ‖Complex.exp ξ + 1‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      nlinarith
    nlinarith [norm_nonneg (Complex.exp ξ - 1), norm_nonneg (Complex.exp ξ + 1)]
  have htanh : ‖tanhHalfC ξ‖ < 1 := by
    unfold tanhHalfC; rw [norm_div, div_lt_one (norm_pos_iff.mpr hne1)]; exact hnorm_lt
  have hne2 : 1 + Complex.exp (2 * ξ) ≠ 0 := by
    intro h0
    have hsq : 1 + tanhHalfC ξ ^ 2 = 2 * (1 + Complex.exp (2 * ξ)) / (Complex.exp ξ + 1) ^ 2 := by
      unfold tanhHalfC
      have h2 : Complex.exp (2 * ξ) = Complex.exp ξ ^ 2 := by
        rw [show (2 : ℂ) * ξ = ξ + ξ by ring, Complex.exp_add, sq]
      rw [h2]; field_simp [hne1]; ring
    have h1 : ‖tanhHalfC ξ ^ 2‖ < 1 := by
      rw [norm_pow]; nlinarith [norm_nonneg (tanhHalfC ξ)]
    have hne_lhs : 1 + tanhHalfC ξ ^ 2 ≠ 0 := by
      intro hz; have : tanhHalfC ξ ^ 2 = -1 := eq_neg_of_add_eq_zero_right hz
      rw [this, norm_neg, norm_one] at h1; linarith
    rw [h0, mul_zero, zero_div] at hsq; exact hne_lhs hsq
  exact ⟨hne1, hne2, htanh⟩

lemma tanhHalfC_neg (ξ : ℂ) : tanhHalfC (-ξ) = -tanhHalfC ξ := by
  unfold tanhHalfC
  have he : Complex.exp ξ ≠ 0 := Complex.exp_ne_zero ξ
  rw [Complex.exp_neg]
  by_cases h1 : Complex.exp ξ + 1 = 0
  · have h2 : (Complex.exp ξ)⁻¹ + 1 = 0 := by
      have : Complex.exp ξ = -1 := eq_neg_of_add_eq_zero_left h1
      rw [this]; norm_num
    rw [h1, h2, div_zero, div_zero, neg_zero]
  · have h1' : 1 + Complex.exp ξ ≠ 0 := by rwa [add_comm]
    have h2 : (Complex.exp ξ)⁻¹ + 1 ≠ 0 := by
      intro hz; apply h1
      have := congrArg (Complex.exp ξ * ·) hz
      rw [mul_add, mul_inv_cancel₀ he, mul_one, mul_zero] at this; linear_combination this
    field_simp [he, h1, h1', h2]; ring

lemma connLim_revPi (sgn : ℝ) (ξ : ℂ) : connLim sgn (-ξ) = slowRevPi (connLim sgn ξ) := by
  unfold connLim slowRevPi Q_conn_C Y_conn_C; dsimp only
  rw [tanhHalfC_neg, atanC_neg]
  refine Prod.ext (by dsimp only; ring) ?_
  dsimp only
  have he : Complex.exp ξ ≠ 0 := Complex.exp_ne_zero ξ
  have he2 : Complex.exp (2 * ξ) = Complex.exp ξ ^ 2 := by
    rw [show (2 : ℂ) * ξ = ξ + ξ by ring, Complex.exp_add, sq]
  have hem2 : Complex.exp (2 * -ξ) = (Complex.exp ξ ^ 2)⁻¹ := by
    rw [show (2 : ℂ) * -ξ = -(2 * ξ) by ring, Complex.exp_neg, he2]
  rw [Complex.exp_neg, he2, hem2]
  by_cases h1 : 1 + Complex.exp ξ ^ 2 = 0
  · have h2 : 1 + (Complex.exp ξ ^ 2)⁻¹ = 0 := by
      have : Complex.exp ξ ^ 2 = -1 := eq_neg_of_add_eq_zero_right h1
      rw [this]; norm_num
    rw [h1, h2, div_zero, div_zero]
  · have h2 : 1 + (Complex.exp ξ ^ 2)⁻¹ ≠ 0 := by
      intro hz; apply h1
      have := congrArg (Complex.exp ξ ^ 2 * ·) hz
      rw [mul_add, mul_one, mul_inv_cancel₀ (pow_ne_zero 2 he), mul_zero] at this; linear_combination this
    congr 1
    rw [div_eq_div_iff h2 h1]
    calc (Complex.exp ξ)⁻¹ * (1 + Complex.exp ξ ^ 2)
        = (Complex.exp ξ)⁻¹ + Complex.exp ξ := by field_simp [he]
      _ = Complex.exp ξ * (1 + (Complex.exp ξ ^ 2)⁻¹) := by field_simp [he]; ring

lemma connLim_hasDerivAt_ode {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {ξ : ℂ} (hξ : |ξ.im| < Real.pi / 2) :
    HasDerivAt (connLim sgn) (pendVec (connLim sgn ξ)) ξ := by
  obtain ⟨hne1, hne2, htanh⟩ := exp_add_one_ne_zero_of_strip hξ
  have he2 : Complex.exp (2 * ξ) = Complex.exp ξ ^ 2 := by
    rw [show (2 : ℂ) * ξ = ξ + ξ by ring, Complex.exp_add, sq]
  have h1t2 : 1 + tanhHalfC ξ ^ 2 = 2 * (1 + Complex.exp (2 * ξ)) / (Complex.exp ξ + 1) ^ 2 := by
    unfold tanhHalfC; rw [he2]; field_simp [hne1]; ring
  have hdtanh : HasDerivAt tanhHalfC (2 * Complex.exp ξ / (Complex.exp ξ + 1) ^ 2) ξ := by
    unfold tanhHalfC
    have hnum : HasDerivAt (fun z => Complex.exp z - 1) (Complex.exp ξ) ξ :=
      (Complex.hasDerivAt_exp ξ).sub_const 1
    have hden : HasDerivAt (fun z => Complex.exp z + 1) (Complex.exp ξ) ξ :=
      (Complex.hasDerivAt_exp ξ).add_const 1
    exact (hnum.div hden hne1).congr_deriv (by field_simp [hne1]; ring)
  have hdQ : HasDerivAt (Q_conn_C sgn) (Y_conn_C sgn ξ) ξ := by
    unfold Q_conn_C Y_conn_C
    have hc := ((atanC_hasDerivAt htanh).comp ξ hdtanh).const_mul ((sgn : ℂ) * (4 / 3 : ℂ))
    have ha := hc.const_add (Real.pi : ℂ)
    refine ha.congr_deriv ?_
    rw [h1t2]; field_simp [hne1, hne2]
  have hdY : HasDerivAt (Y_conn_C sgn) (Complex.sin (3 * Q_conn_C sgn ξ) / 3) ξ := by
    unfold Y_conn_C
    have h2 : HasDerivAt (fun z => 1 + Complex.exp (2 * z)) (2 * Complex.exp (2 * ξ)) ξ := by
      have ha : HasDerivAt (fun z : ℂ => 2 * z) 2 ξ := by simpa using (hasDerivAt_id ξ).const_mul (2 : ℂ)
      exact (((Complex.hasDerivAt_exp (2 * ξ)).comp ξ ha).const_add 1).congr_deriv (by ring)
    have hdiv := ((Complex.hasDerivAt_exp ξ).div h2 hne2).const_mul ((sgn : ℂ) * (4 / 3 : ℂ))
    refine hdiv.congr_deriv ?_
    have hsin3 : Complex.sin (3 * Q_conn_C sgn ξ) =
        -(sgn : ℂ) * Complex.sin (4 * atanC (tanhHalfC ξ)) := by
      unfold Q_conn_C
      have h3pi : 3 * ((Real.pi : ℂ) + (sgn : ℂ) * (4 / 3 : ℂ) * atanC (tanhHalfC ξ)) =
          (sgn : ℂ) * (4 * atanC (tanhHalfC ξ)) + (Real.pi : ℂ) + 2 * (Real.pi : ℂ) := by ring
      rw [h3pi, Complex.sin_add_two_pi, Complex.sin_add_pi]
      rcases hsgn with rfl | rfl
      · simp
      · simp [Complex.sin_neg]
    rw [hsin3, sin_four_atanC htanh, h1t2]
    unfold tanhHalfC; rw [he2] at hne2 ⊢
    field_simp [hne1, hne2]; ring
  exact hdQ.prodMk hdY

lemma connLim_real_eq {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (ξ : ℝ) :
    connLim sgn (ξ : ℂ) = (((Q_conn sgn ξ : ℝ) : ℂ), ((Y_conn sgn ξ : ℝ) : ℂ)) := by
  have hY : Y_conn_C sgn (ξ : ℂ) = (Y_conn sgn ξ : ℂ) := by
    unfold Y_conn_C Y_conn; push_cast
    rw [← Complex.ofReal_exp, show (2 : ℂ) * (ξ : ℂ) = ((2 * ξ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
  refine Prod.ext ?_ hY
  let g : ℝ → ℂ := fun t => Q_conn_C sgn (t : ℂ) - (Q_conn sgn t : ℂ)
  have hgd : ∀ t : ℝ, HasDerivAt g 0 t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => Q_conn_C sgn (s : ℂ)) (Y_conn_C sgn (t : ℂ)) t := by
      have hd := (hasFDerivAt_fst (𝕜 := ℂ) (p := connLim sgn (t : ℂ))).comp_hasDerivAt (t : ℂ)
        (connLim_hasDerivAt_ode hsgn (by simp [Real.pi_pos]))
      simpa [Function.comp_def, pendVec, connLim] using hd.comp_ofReal
    have h2 : HasDerivAt (fun s : ℝ => (Q_conn sgn s : ℂ)) ((Y_conn sgn t : ℝ) : ℂ) t := by
      have hR : HasDerivAt (Q_conn sgn) (Y_conn sgn t) t := by
        unfold Q_conn Y_conn
        have hat := (Real.hasDerivAt_arctan (Real.exp t)).comp t (Real.hasDerivAt_exp t)
        have hmul := ((((hat.const_mul 4).sub_const Real.pi).const_mul sgn).div_const 3).const_add Real.pi
        refine hmul.congr_deriv ?_
        rw [show Real.exp (2 * t) = Real.exp t ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]; ring
      exact hR.ofReal_comp
    refine (h1.sub h2).congr_deriv ?_
    have hYt : Y_conn_C sgn (t : ℂ) = (Y_conn sgn t : ℂ) := by
      unfold Y_conn_C Y_conn; push_cast
      rw [← Complex.ofReal_exp, show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
    rw [hYt, sub_self]
  have hconst := is_const_of_deriv_eq_zero (fun t => (hgd t).differentiableAt) (fun t => (hgd t).deriv) ξ 0
  have hg0 : g 0 = 0 := by
    dsimp [g, Q_conn_C, Q_conn, tanhHalfC]
    rw [Complex.exp_zero, Real.exp_zero, Real.arctan_one, sub_self, zero_div, atanC_zero]
    push_cast; ring
  exact sub_eq_zero.mp (hconst.trans hg0)

lemma connLim_matches_sepLim_neg {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {ξ : ℂ}
    (hre : ξ.re < 0) (him : |ξ.im| < Real.pi / 2) :
    let u : ℂ := (sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp ξ
    connLim sgn ξ = (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2) := by
  intro u
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcu : (cSep : ℂ) * u = (sgn : ℂ) * Complex.exp ξ := by
    dsimp only [u]; unfold cSep; push_cast; field_simp [hsq2_ne]
  have hsgn_sq : (sgn : ℂ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hY : Y_conn_C sgn ξ = (sepLim u).2 := by
    unfold Y_conn_C sepLim; dsimp only; rw [hcu, mul_pow, hsgn_sq, one_mul,
      show Complex.exp (2 * ξ) = Complex.exp ξ ^ 2 by rw [show (2 : ℂ) * ξ = ξ + ξ by ring, Complex.exp_add, sq]]
    dsimp only [u]; push_cast; field_simp [hsq2_ne]
  refine Prod.ext ?_ hY
  let S : Set ℂ := {z : ℂ | z.re < 0 ∧ |z.im| < Real.pi / 2}
  have hS_open : IsOpen S :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hS_conv : Convex ℝ S := by
    intro a ha b hb s t hs ht hst
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases lt_or_eq_of_le hs with hs' | rfl
      · nlinarith [ha.1, hb.1]
      · simp at hst; subst hst; simpa using hb.1
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      calc |s * a.im + t * b.im| ≤ |s * a.im| + |t * b.im| := abs_add_le _ _
        _ = s * |a.im| + t * |b.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ < s * (Real.pi / 2) + t * (Real.pi / 2) := by
            rcases lt_or_eq_of_le hs with hs' | rfl
            · nlinarith [ha.2, hb.2]
            · simp at hst; subst hst; simpa using hb.2
        _ = Real.pi / 2 := by rw [← add_mul, hst, one_mul]
  let g : ℂ → ℂ := fun z =>
    Q_conn_C sgn z - ((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) +
      (sepLim ((sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp z)).1)
  have hgd : ∀ z ∈ S, HasDerivAt g 0 z := fun z hz => by
    have h1 : HasDerivAt (Q_conn_C sgn) (Y_conn_C sgn z) z := by
      have hd := (hasFDerivAt_fst (𝕜 := ℂ) (p := connLim sgn z)).comp_hasDerivAt z (connLim_hasDerivAt_ode hsgn hz.2)
      simpa [Function.comp_def, pendVec, connLim] using hd
    have he_lt : ‖Complex.exp z‖ < 1 := by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hz.1
    have hc_z : (cSep : ℂ) * ((sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp z) = (sgn : ℂ) * Complex.exp z := by
      unfold cSep; push_cast; field_simp [hsq2_ne]
    have hcu_lt : ‖(sgn : ℂ) * Complex.exp z‖ < 1 := by
      rw [norm_mul]; rcases hsgn with rfl | rfl <;> simpa using he_lt
    have hd_at : HasDerivAt (fun w => (sepLim ((sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp w)).1)
        (Y_conn_C sgn z) z := by
      have heq : (fun w => (sepLim ((sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp w)).1) =
          (fun w => (4 / 3 : ℂ) * atanC ((sgn : ℂ) * Complex.exp w)) := by
        funext w; unfold sepLim; dsimp only
        rw [show (cSep : ℂ) * ((sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp w) = (sgn : ℂ) * Complex.exp w by
          unfold cSep; push_cast; field_simp [hsq2_ne]]
      rw [heq]
      have ha := ((atanC_hasDerivAt hcu_lt).comp z ((Complex.hasDerivAt_exp z).const_mul (sgn : ℂ))).const_mul (4 / 3 : ℂ)
      refine ha.congr_deriv ?_; unfold Y_conn_C
      rw [mul_pow, hsgn_sq, one_mul,
        show Complex.exp (2 * z) = Complex.exp z ^ 2 by rw [show (2 : ℂ) * z = z + z by ring, Complex.exp_add, sq]]
      ring
    exact (h1.sub (hd_at.const_add _)).congr_deriv (sub_self _)
  have hconst := hS_conv.is_const_of_fderivWithin_eq_zero
    (fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      rw [fderivWithin_eq_fderiv (hS_open.uniqueDiffWithinAt hz) (hgd z hz).differentiableAt,
        (hgd z hz).hasFDerivAt.fderiv]; ext; simp)
    (⟨hre, him⟩ : ξ ∈ S) (show (-1 : ℂ) ∈ S by simp [S, Real.pi_pos])
  have hg_neg1 : g (-1) = 0 := by
    have hr1 := congrArg Prod.fst (connLim_real_eq hsgn (-1))
    have hr2 := sepLim_matches_conn hsgn (ξ := -1) (by norm_num)
    dsimp only [g, connLim] at hr1 ⊢
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, hr1]
    have hu_eq : (sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp ((-1 : ℝ) : ℂ) =
        ((sgn * (4 * Real.sqrt 2 / 3) * Real.exp (-1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]; push_cast; rfl
    rw [hu_eq]
    have hsep_re : (sepLim ((sgn * (4 * Real.sqrt 2 / 3) * Real.exp (-1) : ℝ) : ℂ)).1 =
        (((sepLim ((sgn * (4 * Real.sqrt 2 / 3) * Real.exp (-1) : ℝ) : ℂ)).1.re : ℝ) : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact hr2.2.2.1)
    rw [hsep_re]
    have hif : (if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) = (((if sgn = 1 then ω else 2 * ω : ℝ) : ℂ)) := by
      split_ifs <;> push_cast <;> rfl
    rw [hif, ← Complex.ofReal_add, hr2.1, sub_self]
  exact sub_eq_zero.mp (hconst.trans hg_neg1)

lemma connLim_matches_sepLim_pos {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {ξ : ℂ}
    (hre : 0 < ξ.re) (him : |ξ.im| < Real.pi / 2) :
    let v : ℂ := (sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp (-ξ)
    connLim sgn ξ = (((if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ)) - (sepLim v).1), (sepLim v).2) := by
  have h1 := connLim_matches_sepLim_neg hsgn (ξ := -ξ) (by simpa using hre) (by simpa using him)
  have h2 := congrArg slowRevPi (connLim_revPi sgn ξ)
  rw [slowRevPi_invol] at h2; rw [← h2, h1]
  unfold slowRevPi SmallParameterStandardMap.ω; dsimp only
  refine Prod.ext ?_ rfl
  rcases hsgn with rfl | rfl
  · simp; ring
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; push_cast; ring

/-! ## 2. Compact-segment shadowing of `connLim` by `(slowStep3 K)^[n]` -/

private lemma pendVec_lip {ρ_s : ℝ} (z₁ z₂ : ℂ × ℂ) (h1 : |z₁.1.im| ≤ ρ_s) (h2 : |z₂.1.im| ≤ ρ_s) :
    ‖pendVec z₁ - pendVec z₂‖ ≤ (Real.exp (3 * (ρ_s + 1)) + 1) * ‖z₁ - z₂‖ := by
  have hsin_lip : ‖Complex.sin (3 * z₁.1) - Complex.sin (3 * z₂.1)‖ ≤
      3 * Real.exp (3 * (ρ_s + 1)) * ‖z₁.1 - z₂.1‖ := by
    have hconv : Convex ℝ {u : ℂ | |u.im| ≤ ρ_s} := by
      intro a ha b hb s t hs ht hst
      change |a.im| ≤ ρ_s at ha; change |b.im| ≤ ρ_s at hb
      change |(s • a + t • b).im| ≤ ρ_s
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      calc |s * a.im + t * b.im| ≤ |s * a.im| + |t * b.im| := abs_add_le _ _
        _ = s * |a.im| + t * |b.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ ≤ s * ρ_s + t * ρ_s := by nlinarith
        _ = ρ_s := by rw [← add_mul, hst, one_mul]
    have hder : ∀ u : ℂ, |u.im| ≤ ρ_s →
        ‖deriv (fun w => Complex.sin (3 * w)) u‖ ≤ 3 * Real.exp (3 * (ρ_s + 1)) := fun u hu => by
      have hd : HasDerivAt (fun w => Complex.sin (3 * w)) (Complex.cos (3 * u) * 3) u :=
        (Complex.hasDerivAt_sin (3 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul (3 : ℂ))
      rw [hd.deriv, norm_mul, Complex.norm_ofNat, mul_comm]
      have hcos : ‖Complex.cos (3 * u)‖ ≤ Real.exp (3 * (ρ_s + 1)) := by
        refine (norm_ccos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
        have h3 : |(3 * u).im| = 3 * |u.im| := by simp [abs_mul]
        rw [h3]; linarith
      nlinarith
    exact hconv.norm_image_sub_le_of_norm_deriv_le (f := fun w => Complex.sin (3 * w))
      (fun u _ => ((Complex.hasDerivAt_sin (3 * u)).comp u
        (by simpa using (hasDerivAt_id u).const_mul (3 : ℂ))).differentiableAt)
      hder h2 h1
  unfold pendVec; rw [Prod.norm_def]; refine max_le ?_ ?_
  · calc ‖z₁.2 - z₂.2‖ ≤ ‖z₁ - z₂‖ := le_max_right _ _
      _ ≤ (Real.exp (3 * (ρ_s + 1)) + 1) * ‖z₁ - z₂‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.exp_pos (3 * (ρ_s + 1))])
  · dsimp only [Prod.snd_sub]
    rw [← sub_div, norm_div, Complex.norm_ofNat]
    have h1' : ‖z₁.1 - z₂.1‖ ≤ ‖z₁ - z₂‖ := le_max_left _ _
    calc ‖Complex.sin (3 * z₁.1) - Complex.sin (3 * z₂.1)‖ / 3
        ≤ (3 * Real.exp (3 * (ρ_s + 1)) * ‖z₁.1 - z₂.1‖) / 3 := by gcongr
      _ = Real.exp (3 * (ρ_s + 1)) * ‖z₁.1 - z₂.1‖ := by ring
      _ ≤ (Real.exp (3 * (ρ_s + 1)) + 1) * ‖z₁ - z₂‖ := by
        nlinarith [Real.exp_pos (3 * (ρ_s + 1)), norm_nonneg (z₁ - z₂)]

private lemma connLim_euler_trunc {H ρ₂ ρ₃ M_c : ℝ} (hρ₃_gt : ρ₂ < ρ₃) (hρ₃_lt : ρ₃ < Real.pi / 2)
    (hMc1 : 1 ≤ M_c)
    (hMc : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ ξ : ℂ, |ξ.re| ≤ 3 * H + 4 → |ξ.im| ≤ ρ₃ →
      |(connLim sgn ξ).1.im| ≤ M_c ∧ ‖(connLim sgn ξ).2‖ ≤ M_c)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {ξ : ℂ} (hre : |ξ.re| ≤ 3 * H + 3) (him : |ξ.im| ≤ ρ₂)
    {h : ℝ} (hh0 : 0 < h) (hhd : h < min (1 / 2) ((ρ₃ - ρ₂) / 2)) :
    ‖connLim sgn (ξ + (h : ℂ)) - connLim sgn ξ - (h : ℂ) • pendVec (connLim sgn ξ)‖ ≤
      (16 * (2 * M_c + 2 * Real.exp (3 * M_c) + 4) / (min (1 / 2) ((ρ₃ - ρ₂) / 2)) ^ 2) * h ^ 2 := by
  set δ_ξ : ℝ := min (1 / 2) ((ρ₃ - ρ₂) / 2)
  have hδξ_pos : 0 < δ_ξ := by dsimp [δ_ξ]; exact lt_min (by norm_num) (by linarith)
  let f : ℂ → ℂ × ℂ := fun τ => connLim sgn (ξ + τ) - connLim sgn ξ - τ • pendVec (connLim sgn ξ)
  have hsub : ∀ τ ∈ ball (0 : ℂ) (2 * δ_ξ), |(ξ + τ).re| ≤ 3 * H + 4 ∧ |(ξ + τ).im| ≤ ρ₃ := fun τ hτ => by
    have hτn : ‖τ‖ < 2 * δ_ξ := mem_ball_zero_iff.mp hτ
    have h1 : |τ.re| < 1 := (Complex.abs_re_le_norm τ).trans_lt
      (hτn.trans_le (by have := min_le_left (1 / 2) ((ρ₃ - ρ₂) / 2); linarith))
    have h2 : |τ.im| < ρ₃ - ρ₂ := (Complex.abs_im_le_norm τ).trans_lt
      (hτn.trans_le (by have := min_le_right (1 / 2) ((ρ₃ - ρ₂) / 2); linarith))
    exact ⟨by rw [Complex.add_re]; linarith [abs_add_le ξ.re τ.re],
      by rw [Complex.add_im]; linarith [abs_add_le ξ.im τ.im]⟩
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) (2 * δ_ξ)) := by
    have h1 : DifferentiableOn ℂ (fun τ => connLim sgn (ξ + τ)) (ball 0 (2 * δ_ξ)) := fun τ hτ =>
      ((connLim_hasDerivAt_ode hsgn ((hsub τ hτ).2.trans_lt hρ₃_lt)).differentiableAt.comp τ
        ((differentiableAt_const ξ).add differentiableAt_id)).differentiableWithinAt
    exact (h1.sub (differentiableOn_const _)).sub (differentiableOn_id.smul_const _)
  have hpv_at : ∀ z : ℂ, |z.re| ≤ 3 * H + 4 → |z.im| ≤ ρ₃ →
      ‖pendVec (connLim sgn z)‖ ≤ M_c + Real.exp (3 * M_c) := fun z hz1 hz2 => by
    have hm := hMc sgn hsgn z hz1 hz2
    unfold pendVec; rw [Prod.norm_def]
    refine max_le (by linarith [Real.exp_pos (3 * M_c)]) ?_
    rw [norm_div, Complex.norm_ofNat]
    have hsin : ‖Complex.sin (3 * (connLim sgn z).1)‖ ≤ Real.exp (3 * M_c) := by
      refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
      have h3 : |(3 * (connLim sgn z).1).im| = 3 * |(connLim sgn z).1.im| := by simp [abs_mul]
      rw [h3]; linarith
    linarith [hMc1, Real.exp_pos (3 * M_c)]
  have hpv_bd := hpv_at ξ (by linarith) (by linarith)
  have hf_bd : ∀ τ ∈ ball (0 : ℂ) (2 * δ_ξ), ‖f τ‖ ≤ 2 * M_c + 2 * Real.exp (3 * M_c) + 4 := fun τ hτ => by
    have hτ1 : ‖τ‖ < 1 := (mem_ball_zero_iff.mp hτ).trans_le
      (by have := min_le_left (1 / 2) ((ρ₃ - ρ₂) / 2); linarith)
    have hmv : ‖connLim sgn (ξ + τ) - connLim sgn ξ‖ ≤ (M_c + Real.exp (3 * M_c)) * ‖τ‖ := by
      have hz_box : ∀ z ∈ closedBall ξ ‖τ‖, |z.re| ≤ 3 * H + 4 ∧ |z.im| ≤ ρ₃ := fun z hz => by
        have hd : ‖z - ξ‖ ≤ ‖τ‖ := by simpa [mem_closedBall, dist_eq_norm] using hz
        have h1 : |(z - ξ).re| < 1 := (Complex.abs_re_le_norm _).trans_lt (hd.trans_lt hτ1)
        have h2 : |(z - ξ).im| < ρ₃ - ρ₂ := (Complex.abs_im_le_norm _).trans_lt
          (hd.trans_lt ((mem_ball_zero_iff.mp hτ).trans_le
            (by have := min_le_right (1 / 2) ((ρ₃ - ρ₂) / 2); linarith)))
        exact ⟨by calc |z.re| = |(z - ξ).re + ξ.re| := by simp
          _ ≤ |(z - ξ).re| + |ξ.re| := abs_add_le _ _
          _ ≤ 3 * H + 4 := by linarith,
          by calc |z.im| = |(z - ξ).im + ξ.im| := by simp
            _ ≤ |(z - ξ).im| + |ξ.im| := abs_add_le _ _
            _ ≤ ρ₃ := by linarith⟩
      simpa using (convex_closedBall ξ ‖τ‖).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (connLim_hasDerivAt_ode hsgn ((hz_box z hz).2.trans_lt hρ₃_lt)).differentiableAt)
        (fun z hz => by
          rw [(connLim_hasDerivAt_ode hsgn ((hz_box z hz).2.trans_lt hρ₃_lt)).deriv]
          exact hpv_at z (hz_box z hz).1 (hz_box z hz).2)
        (mem_closedBall_self (norm_nonneg _)) (show ξ + τ ∈ closedBall ξ ‖τ‖ by simp [mem_closedBall])
    have hsm : ‖τ • pendVec (connLim sgn ξ)‖ ≤ M_c + Real.exp (3 * M_c) := by
      rw [norm_smul]; nlinarith [norm_nonneg τ, norm_nonneg (pendVec (connLim sgn ξ))]
    have htri := norm_sub_le (connLim sgn (ξ + τ) - connLim sgn ξ) (τ • pendVec (connLim sgn ξ))
    change ‖connLim sgn (ξ + τ) - connLim sgn ξ - τ • pendVec (connLim sgn ξ)‖ ≤ _
    nlinarith [norm_nonneg τ, hMc1, Real.exp_pos (3 * M_c)]
  have hdf0 : deriv f 0 = 0 := by
    have h1 : HasDerivAt (fun τ => connLim sgn (ξ + τ)) (pendVec (connLim sgn ξ)) 0 := by
      have ha : HasDerivAt (fun τ : ℂ => ξ + τ) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add ξ
      have hc : HasDerivAt (connLim sgn) (pendVec (connLim sgn ξ)) (ξ + 0) := by
        rw [add_zero]; exact connLim_hasDerivAt_ode hsgn (him.trans_lt (hρ₃_gt.trans hρ₃_lt))
      exact (hc.scomp (0 : ℂ) ha).congr_deriv (by simp)
    have h2 : HasDerivAt (fun τ : ℂ => τ • pendVec (connLim sgn ξ)) (pendVec (connLim sgn ξ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (pendVec (connLim sgn ξ))
    exact ((h1.sub_const _).sub h2).deriv.trans (sub_self _)
  have hq := quadratic_bound_holo hδξ_pos (by positivity) hf_diff hf_bd (by simp [f]) hdf0
    (h : ℂ) (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]; exact hhd)
  simpa [f, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0] using hq

private lemma slowStep3_shadow_ind {H ρ₂ M_c ρ_s R_s C_L h ε : ℝ}
    (hMc1 : 1 ≤ M_c) (hρs : ρ_s = M_c + 2) (hRs : R_s = M_c + 2)
    (hCL_pos : 0 < C_L) (hCL_ge : 2 * (Real.exp (3 * (ρ_s + 1)) + 1) ≤ C_L)
    (hh0 : 0 < h) (hε : 0 < ε)
    {K : ℝ} (ha0 : 0 < aOfK K) (h3a_le : 3 * aOfK K ≤ 2 * h)
    {M_pv : ℝ} (hMpv_pos : 0 < M_pv) (hMpv_ge : M_c + Real.exp (3 * M_c) ≤ M_pv)
    (h3a_sub_h : |3 * aOfK K - h| ≤ (ε / (4 * M_pv)) * h)
    (hMc : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ ξ : ℂ, |ξ.re| ≤ 3 * H + 3 → |ξ.im| ≤ ρ₂ →
      |(connLim sgn ξ).1.im| ≤ M_c ∧ ‖(connLim sgn ξ).2‖ ≤ M_c)
    (hstep3_err : ∀ z : ℂ × ℂ, |z.1.im| ≤ ρ_s → ‖z.2‖ ≤ R_s →
      ‖slowStep3 K z - (z + ((3 * aOfK K : ℝ) : ℂ) • pendVec z)‖ ≤ (ε / 4) * h)
    (hode_err : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ ξ : ℂ, |ξ.re| ≤ 3 * H + 3 → |ξ.im| ≤ ρ₂ →
      ‖connLim sgn (ξ + (h : ℂ)) - connLim sgn ξ - (h : ℂ) • pendVec (connLim sgn ξ)‖ ≤ (ε / 4) * h)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {ξ : ℂ} (hre : |ξ.re| ≤ H + 1) (him : |ξ.im| ≤ ρ₂)
    (z₀ : ℂ × ℂ) (n : ℕ) (hnh : (n : ℝ) * h ≤ 2 * H + 1)
    (hsmall : Real.exp (C_L * (2 * H + 1)) * (‖z₀ - connLim sgn ξ‖ + (2 * H + 1) * ε) ≤ 1 / 2) :
    ‖(slowStep3 K)^[n] z₀ - connLim sgn (ξ + ((n : ℝ) * h : ℂ))‖ ≤
      Real.exp (C_L * ((n : ℝ) * h)) * (‖z₀ - connLim sgn ξ‖ + ((n : ℝ) * h) * ε) := by
  have h3a_pos : 0 < 3 * aOfK K := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hnh_le : (n : ℝ) * h ≤ 2 * H + 1 := by
      have : (n : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith [hh0]
      linarith
    have ihn := ih hnh_le
    set ξn := ξ + ((n : ℝ) * h : ℂ)
    set zn := (slowStep3 K)^[n] z₀
    have hnhC : ((n : ℝ) * h : ℂ) = (((n : ℝ) * h : ℝ) : ℂ) := by push_cast; rfl
    have hξn_re : |ξn.re| ≤ 3 * H + 3 := by
      have hre_eq : ξn.re = ξ.re + (n : ℝ) * h := by
        dsimp only [ξn]; rw [hnhC, Complex.add_re, Complex.ofReal_re]
      rw [hre_eq]
      have : |(n : ℝ) * h| = (n : ℝ) * h := abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hh0.le)
      linarith [abs_add_le ξ.re ((n : ℝ) * h)]
    have hξn_im : |ξn.im| ≤ ρ₂ := by
      have him_eq : ξn.im = ξ.im := by
        dsimp only [ξn]; rw [hnhC, Complex.add_im, Complex.ofReal_im, add_zero]
      rwa [him_eq]
    have hcn := hMc sgn hsgn ξn hξn_re hξn_im
    have hzn_dist : ‖zn - connLim sgn ξn‖ ≤ 1 / 2 := by
      have h1 : Real.exp (C_L * ((n : ℝ) * h)) ≤ Real.exp (C_L * (2 * H + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnh_le hCL_pos.le)
      have h2 : ‖z₀ - connLim sgn ξ‖ + ((n : ℝ) * h) * ε ≤ ‖z₀ - connLim sgn ξ‖ + (2 * H + 1) * ε := by
        nlinarith [hnh_le, hε]
      have hnn : 0 ≤ ‖z₀ - connLim sgn ξ‖ + ((n : ℝ) * h) * ε :=
        add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hh0.le) hε.le)
      exact ihn.trans ((mul_le_mul h1 h2 hnn (Real.exp_pos _).le).trans hsmall)
    have hzn_q : |zn.1.im| ≤ ρ_s := by
      have hd1 : |zn.1.im - (connLim sgn ξn).1.im| ≤ 1 / 2 := by
        have := (Complex.abs_im_le_norm (zn.1 - (connLim sgn ξn).1)).trans ((le_max_left _ _).trans hzn_dist)
        rwa [Complex.sub_im] at this
      calc |zn.1.im| = |(zn.1.im - (connLim sgn ξn).1.im) + (connLim sgn ξn).1.im| := by ring_nf
        _ ≤ |zn.1.im - (connLim sgn ξn).1.im| + |(connLim sgn ξn).1.im| := abs_add_le _ _
        _ ≤ ρ_s := by linarith [hcn.1]
    have hzn_Y : ‖zn.2‖ ≤ R_s := by
      have hd2 : ‖zn.2 - (connLim sgn ξn).2‖ ≤ 1 / 2 := (le_max_right _ _).trans hzn_dist
      have htri := norm_add_le (zn.2 - (connLim sgn ξn).2) (connLim sgn ξn).2
      rw [sub_add_cancel] at htri; linarith [hcn.2]
    have hpv_n : ‖pendVec (connLim sgn ξn)‖ ≤ M_pv := by
      unfold pendVec; rw [Prod.norm_def]
      refine max_le (by linarith [hcn.2, Real.exp_pos (3 * M_c)]) ?_
      rw [norm_div, Complex.norm_ofNat]
      have hsin : ‖Complex.sin (3 * (connLim sgn ξn).1)‖ ≤ Real.exp (3 * M_c) := by
        refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
        have h3 : |(3 * (connLim sgn ξn).1).im| = 3 * |(connLim sgn ξn).1.im| := by simp [abs_mul]
        rw [h3]; linarith [hcn.1]
      linarith [hMc1, Real.exp_pos (3 * M_c)]
    have he1 := hstep3_err zn hzn_q hzn_Y
    have he2 := pendVec_lip zn (connLim sgn ξn) hzn_q (by linarith [hcn.1])
    have he3 : ‖(((3 * aOfK K - h : ℝ) : ℂ)) • pendVec (connLim sgn ξn)‖ ≤ (ε / 4) * h := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hcoef : 0 ≤ (ε / (4 * M_pv)) * h := mul_nonneg (div_nonneg hε.le (by linarith)) hh0.le
      calc |3 * aOfK K - h| * ‖pendVec (connLim sgn ξn)‖
          ≤ ((ε / (4 * M_pv)) * h) * M_pv := mul_le_mul h3a_sub_h hpv_n (norm_nonneg _) hcoef
        _ = (ε / 4) * h := by field_simp [hMpv_pos.ne']
    have he4 := hode_err sgn hsgn ξn hξn_re hξn_im
    have hsplit : (slowStep3 K)^[n + 1] z₀ - connLim sgn (ξ + (((n + 1 : ℕ) : ℝ) * h : ℂ)) =
        (slowStep3 K zn - (zn + ((3 * aOfK K : ℝ) : ℂ) • pendVec zn)) +
        ((zn - connLim sgn ξn) + ((3 * aOfK K : ℝ) : ℂ) • (pendVec zn - pendVec (connLim sgn ξn))) +
        (((3 * aOfK K - h : ℝ) : ℂ) • pendVec (connLim sgn ξn)) -
        (connLim sgn (ξn + (h : ℂ)) - connLim sgn ξn - (h : ℂ) • pendVec (connLim sgn ξn)) := by
      rw [Function.iterate_succ_apply',
        show ξ + (((n + 1 : ℕ) : ℝ) * h : ℂ) = ξn + (h : ℂ) by dsimp only [ξn]; push_cast; ring]
      apply Prod.ext <;> (dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring)
    have hmid : ‖(zn - connLim sgn ξn) + ((3 * aOfK K : ℝ) : ℂ) • (pendVec zn - pendVec (connLim sgn ξn))‖ ≤
        Real.exp (C_L * h) * ‖zn - connLim sgn ξn‖ := by
      have htri := norm_add_le (zn - connLim sgn ξn)
        (((3 * aOfK K : ℝ) : ℂ) • (pendVec zn - pendVec (connLim sgn ξn)))
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3a_pos] at htri
      have h1 : 3 * aOfK K * ‖pendVec zn - pendVec (connLim sgn ξn)‖ ≤
          (2 * h) * ((Real.exp (3 * (ρ_s + 1)) + 1) * ‖zn - connLim sgn ξn‖) :=
        mul_le_mul h3a_le he2 (norm_nonneg _) (by linarith)
      have h2 : 1 + C_L * h ≤ Real.exp (C_L * h) := by linarith [Real.add_one_le_exp (C_L * h)]
      have h3 : 2 * h * ((Real.exp (3 * (ρ_s + 1)) + 1) * ‖zn - connLim sgn ξn‖) ≤
          (C_L * h) * ‖zn - connLim sgn ξn‖ := by
        have hnn : 0 ≤ h * ‖zn - connLim sgn ξn‖ := mul_nonneg hh0.le (norm_nonneg _)
        nlinarith [hCL_ge]
      nlinarith [norm_nonneg (zn - connLim sgn ξn)]
    have hstep_all : ‖(slowStep3 K)^[n + 1] z₀ - connLim sgn (ξ + (((n + 1 : ℕ) : ℝ) * h : ℂ))‖ ≤
        Real.exp (C_L * h) * ‖zn - connLim sgn ξn‖ + h * ε := by
      rw [hsplit]
      have t1 := norm_sub_le ((slowStep3 K zn - (zn + ((3 * aOfK K : ℝ) : ℂ) • pendVec zn)) +
        ((zn - connLim sgn ξn) + ((3 * aOfK K : ℝ) : ℂ) • (pendVec zn - pendVec (connLim sgn ξn))) +
        (((3 * aOfK K - h : ℝ) : ℂ) • pendVec (connLim sgn ξn)))
        (connLim sgn (ξn + (h : ℂ)) - connLim sgn ξn - (h : ℂ) • pendVec (connLim sgn ξn))
      have t2 := norm_add_le ((slowStep3 K zn - (zn + ((3 * aOfK K : ℝ) : ℂ) • pendVec zn)) +
        ((zn - connLim sgn ξn) + ((3 * aOfK K : ℝ) : ℂ) • (pendVec zn - pendVec (connLim sgn ξn))))
        (((3 * aOfK K - h : ℝ) : ℂ) • pendVec (connLim sgn ξn))
      have t3 := norm_add_le (slowStep3 K zn - (zn + ((3 * aOfK K : ℝ) : ℂ) • pendVec zn))
        ((zn - connLim sgn ξn) + ((3 * aOfK K : ℝ) : ℂ) • (pendVec zn - pendVec (connLim sgn ξn)))
      have hhe : 0 ≤ ε * h := mul_nonneg hε.le hh0.le
      linarith
    have hprod_e : Real.exp (C_L * h) * Real.exp (C_L * ((n : ℝ) * h)) =
        Real.exp (C_L * (((n + 1 : ℕ) : ℝ) * h)) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    have ih_mul := mul_le_mul_of_nonneg_left ihn (Real.exp_pos (C_L * h)).le
    rw [← mul_assoc, hprod_e] at ih_mul
    have hge1 : 1 ≤ Real.exp (C_L * (((n + 1 : ℕ) : ℝ) * h)) :=
      Real.one_le_exp (mul_nonneg hCL_pos.le (mul_nonneg (Nat.cast_nonneg _) hh0.le))
    have hadd_t : h * ε ≤ Real.exp (C_L * (((n + 1 : ℕ) : ℝ) * h)) * (h * ε) :=
      le_mul_of_one_le_left (mul_nonneg hh0.le hε.le) hge1
    have hrhs : Real.exp (C_L * (((n + 1 : ℕ) : ℝ) * h)) * (‖z₀ - connLim sgn ξ‖ + ((n : ℝ) * h) * ε) +
        Real.exp (C_L * (((n + 1 : ℕ) : ℝ) * h)) * (h * ε) =
        Real.exp (C_L * (((n + 1 : ℕ) : ℝ) * h)) * (‖z₀ - connLim sgn ξ‖ + (((n + 1 : ℕ) : ℝ) * h) * ε) := by
      push_cast; ring
    linarith

/-- Uniform Lipschitz and 1-step Euler shadowing bound for `slowStep3 K` on any bounded strip
`{|Im q| ≤ ρ, ‖Y‖ ≤ R}`, proving that `(slowStep3 K)^[n] z₀` stays `O(e^{C_L n h} (‖z₀ - connLim ξ‖ + o(1)))`
close to `connLim sgn (ξ + n h)` uniformly on compact segments `|Re ξ| ≤ H + 1, |Im ξ| ≤ ρ₂ < π/2`. -/
theorem slowStep3_shadow_connLim {H ρ₂ : ℝ} (hρ₂_lt : ρ₂ < Real.pi / 2) :
    ∃ M_q M_Y C_L K₀ : ℝ, 0 < M_q ∧ 0 < M_Y ∧ 0 < C_L ∧ 0 < K₀ ∧
      (∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ ξ : ℂ, |ξ.re| ≤ 3 * H + 3 → |ξ.im| ≤ ρ₂ →
        |(connLim sgn ξ).1.im| ≤ M_q ∧ ‖(connLim sgn ξ).2‖ ≤ M_Y) ∧
      (∀ ε > 0, ∃ K_ε > 0, ∀ {K : ℝ}, 0 < K → K ≤ min K₀ K_ε →
        let h := Splitting.R01.hSaddle K
        ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
        ∀ (ξ : ℂ), |ξ.re| ≤ H + 1 → |ξ.im| ≤ ρ₂ →
        ∀ (z₀ : ℂ × ℂ) (n : ℕ), (n : ℝ) * h ≤ 2 * H + 1 →
        Real.exp (C_L * (2 * H + 1)) * (‖z₀ - connLim sgn ξ‖ + (2 * H + 1) * ε) ≤ 1 / 2 →
        ‖(slowStep3 K)^[n] z₀ - connLim sgn (ξ + ((n : ℝ) * h : ℂ))‖ ≤
          Real.exp (C_L * ((n : ℝ) * h)) * (‖z₀ - connLim sgn ξ‖ + ((n : ℝ) * h) * ε)) := by
  set ρ₃ : ℝ := (ρ₂ + Real.pi / 2) / 2
  have hρ₃_gt : ρ₂ < ρ₃ := by dsimp [ρ₃]; linarith
  have hρ₃_lt : ρ₃ < Real.pi / 2 := by dsimp [ρ₃]; linarith
  have hconn_bd : ∃ M_c : ℝ, 1 ≤ M_c ∧ ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∀ ξ : ℂ, |ξ.re| ≤ 3 * H + 4 → |ξ.im| ≤ ρ₃ →
        |(connLim sgn ξ).1.im| ≤ M_c ∧ ‖(connLim sgn ξ).2‖ ≤ M_c := by
    have hcomp : IsCompact (closedBall (0 : ℂ) (3 * H + 4 + ρ₃) ∩ {z : ℂ | |z.re| ≤ 3 * H + 4 ∧ |z.im| ≤ ρ₃}) := by
      refine (isCompact_closedBall (0 : ℂ) (3 * H + 4 + ρ₃)).inter_right ?_
      exact (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hcont : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ContinuousOn (connLim sgn) {z : ℂ | |z.re| ≤ 3 * H + 4 ∧ |z.im| ≤ ρ₃} :=
      fun sgn hsgn z hz => (connLim_hasDerivAt_ode hsgn (hz.2.trans_lt hρ₃_lt)).continuousAt.continuousWithinAt
    have hbd_one : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∃ M : ℝ, ∀ z : ℂ, |z.re| ≤ 3 * H + 4 → |z.im| ≤ ρ₃ → ‖connLim sgn z‖ ≤ M := by
      intro sgn hsgn
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn ((hcont sgn hsgn).mono Set.inter_subset_right)
      refine ⟨M, fun z hz1 hz2 => hM z ⟨?_, hz1, hz2⟩⟩
      rw [mem_closedBall_zero_iff]
      have htri := norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
      rw [Complex.re_add_im, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs] at htri
      linarith
    obtain ⟨M1, hM1⟩ := hbd_one 1 (Or.inl rfl)
    obtain ⟨M2, hM2⟩ := hbd_one (-1) (Or.inr rfl)
    refine ⟨max 1 (max M1 M2), le_max_left _ _, fun sgn hsgn ξ hre him => ?_⟩
    have hle : ‖connLim sgn ξ‖ ≤ max 1 (max M1 M2) := by
      rcases hsgn with rfl | rfl
      · exact (hM1 ξ hre him).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hM2 ξ hre him).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨(Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans hle), (le_max_right _ _).trans hle⟩
  obtain ⟨M_c, hMc1, hMc⟩ := hconn_bd
  set ρ_s : ℝ := M_c + 2
  set R_s : ℝ := M_c + 2
  obtain ⟨K₃, C₃, hK₃, hC₃, hstep3⟩ := slowStep3_asymp (ρ := ρ_s + 1) (R := R_s + 1) (by positivity) (by positivity)
  obtain ⟨K_h, hKh_pos, hKh⟩ := Metric.mem_nhdsWithin_iff.mp Splitting.R01.hSaddle_pos_and_exp_eq_trace
  obtain ⟨K_h2, hKh2_pos, hKh2⟩ := Metric.mem_nhdsWithin_iff.mp
    (Splitting.R01.tendsto_hSaddle_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨K_rat, hKrat_pos, hKrat⟩ := Metric.mem_nhdsWithin_iff.mp
    (Splitting.R01.tendsto_hSaddle_div_scale.eventually (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)))
  set C_L : ℝ := 4 * (Real.exp (3 * (ρ_s + 1)) + 2)
  set K₀ : ℝ := min (min K₃ (min (K_h / 2) (K_h2 / 2))) (min (K_rat / 2) (1 / (8 * (C₃ + 1))))
  refine ⟨M_c, M_c, C_L, K₀, by positivity, by positivity, by dsimp [C_L]; positivity, by dsimp [K₀]; positivity,
    fun sgn hsgn ξ hre him => hMc sgn hsgn ξ (by linarith) (by linarith), ?_⟩
  intro ε hε
  set δ_ξ : ℝ := min (1 / 2) ((ρ₃ - ρ₂) / 2)
  have hδξ_pos : 0 < δ_ξ := by dsimp [δ_ξ]; positivity
  set C_ode : ℝ := 16 * (2 * M_c + 2 * Real.exp (3 * M_c) + 4) / δ_ξ ^ 2
  have hCode_pos : 0 < C_ode := by dsimp [C_ode]; positivity
  set M_pv : ℝ := M_c + Real.exp (3 * M_c) + 1
  have hMpv_pos : 0 < M_pv := by dsimp [M_pv]; positivity
  obtain ⟨K_hε, hKhε, hhε⟩ := Metric.mem_nhdsWithin_iff.mp
    (Splitting.R01.tendsto_hSaddle_zero.eventually (Iio_mem_nhds (by positivity : 0 < min δ_ξ (ε / (4 * C_ode)))))
  obtain ⟨K_rε, hKrε, hrε⟩ := Metric.mem_nhdsWithin_iff.mp
    (Splitting.R01.tendsto_hSaddle_div_scale.eventually
      (Metric.ball_mem_nhds (1 : ℝ) (by positivity : 0 < min (1 / 2) (ε / (8 * M_pv)))))
  set K_ε : ℝ := min (min (K_hε / 2) (K_rε / 2)) (ε / (8 * (C₃ + 1)))
  refine ⟨K_ε, by dsimp [K_ε]; positivity, ?_⟩
  intro K hK0 hKK
  have hKK0 : K ≤ K₀ := hKK.trans (min_le_left _ _)
  have hKKε : K ≤ K_ε := hKK.trans (min_le_right _ _)
  have hKK3 : K ≤ K₃ := hKK0.trans ((min_le_left _ _).trans (min_le_left _ _))
  set h := Splitting.R01.hSaddle K
  have hK_lt_Kh : K < K_h := by have := hKK0.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)); linarith
  have hh0 : 0 < h := (hKh ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hK_lt_Kh, hK0⟩).1
  have hK_lt_Khε : K < K_hε := by have := hKKε.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have hh_sm := hhε ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hK_lt_Khε, hK0⟩
  have hh_lt_δ : h < δ_ξ := hh_sm.trans_le (min_le_left _ _)
  have hh_ode : C_ode * h ≤ ε / 4 := by
    have : h ≤ ε / (4 * C_ode) := hh_sm.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hK_lt_Krε : K < K_rε := by have := hKKε.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hrat_sm : |h / (3 * aOfK K) - 1| < min (1 / 2) (ε / (8 * M_pv)) := by
    have hr' : dist (h / (3 * (K ^ 3 / 8) ^ ((1 : ℝ) / 2))) 1 < min (1 / 2) (ε / (8 * M_pv)) :=
      hrε ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hK_lt_Krε, hK0⟩
    rwa [Real.dist_eq] at hr'
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have h3a_pos : 0 < 3 * aOfK K := by linarith
  have h3a_le : 3 * aOfK K ≤ 2 * h := by
    have h1 : |h / (3 * aOfK K) - 1| < 1 / 2 := hrat_sm.trans_le (min_le_left _ _)
    have h2 : 1 / 2 < h / (3 * aOfK K) := by linarith [(abs_lt.mp h1).1]
    rw [lt_div_iff₀ h3a_pos] at h2; linarith
  have h3a_sub_h : |3 * aOfK K - h| ≤ (ε / (4 * M_pv)) * h := by
    have h1 : |h / (3 * aOfK K) - 1| ≤ ε / (8 * M_pv) := hrat_sm.le.trans (min_le_right _ _)
    have heq : |3 * aOfK K - h| = 3 * aOfK K * |h / (3 * aOfK K) - 1| := by
      rw [show h / (3 * aOfK K) - 1 = -(3 * aOfK K - h) / (3 * aOfK K) by field_simp [ha0.ne']; ring,
        abs_div, abs_neg, abs_of_pos h3a_pos, mul_div_cancel₀ _ h3a_pos.ne']
    rw [heq]
    calc 3 * aOfK K * |h / (3 * aOfK K) - 1|
        ≤ (2 * h) * (ε / (8 * M_pv)) := mul_le_mul h3a_le h1 (abs_nonneg _) (by positivity)
      _ = (ε / (4 * M_pv)) * h := by field_simp [hMpv_pos.ne']; ring
  have hC3K : C₃ * K * aOfK K ≤ (ε / 4) * h := by
    have hKε : K ≤ ε / (8 * (C₃ + 1)) := hKKε.trans (min_le_right _ _)
    have hCK : C₃ * K ≤ ε / 8 := by rw [le_div_iff₀ (by positivity)] at hKε; nlinarith [hK0]
    nlinarith [h3a_le, ha0]
  have hstep3_err : ∀ z : ℂ × ℂ, |z.1.im| ≤ ρ_s → ‖z.2‖ ≤ R_s →
      ‖slowStep3 K z - (z + ((3 * aOfK K : ℝ) : ℂ) • pendVec z)‖ ≤ (ε / 4) * h := fun z hq hY => by
    obtain ⟨h1, h2⟩ := hstep3 hK0 hKK3 (by linarith) (by linarith)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · simpa [pendVec, smul_eq_mul, mul_assoc] using h1.trans hC3K
    · have h2' : ‖(slowStep3 K z).2 - (z.2 + (aOfK K : ℂ) * Complex.sin (3 * z.1))‖ ≤ (ε / 4) * h := h2.trans hC3K
      have heq : (slowStep3 K z).2 - (z.2 + ((3 * aOfK K : ℝ) : ℂ) * (Complex.sin (3 * z.1) / 3)) =
          (slowStep3 K z).2 - (z.2 + (aOfK K : ℂ) * Complex.sin (3 * z.1)) := by push_cast; ring
      dsimp only [pendVec, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rwa [heq]
  dsimp only
  intro sgn hsgn ξ hre him z₀ n hnh hsmall
  have hCL_pos : 0 < C_L := by dsimp [C_L]; positivity
  have hCL_ge : 2 * (Real.exp (3 * (ρ_s + 1)) + 1) ≤ C_L := by
    dsimp [C_L]; linarith [Real.exp_pos (3 * (ρ_s + 1))]
  exact slowStep3_shadow_ind hMc1 rfl rfl hCL_pos hCL_ge hh0 hε ha0 h3a_le hMpv_pos
    (by dsimp [M_pv]; linarith) h3a_sub_h
    (fun s hs z hz1 hz2 => hMc s hs z (by linarith) (by linarith)) hstep3_err
    (fun s hs z hz1 hz2 => by
      have hq := connLim_euler_trunc hρ₃_gt hρ₃_lt hMc1 hMc hs hz1 hz2 hh0 hh_lt_δ
      dsimp only [C_ode, δ_ξ] at hh_ode; nlinarith [hh0])
    hsgn hre him z₀ n hnh hsmall

end SmallParameterStandardMap.ReturnGeom.R02
