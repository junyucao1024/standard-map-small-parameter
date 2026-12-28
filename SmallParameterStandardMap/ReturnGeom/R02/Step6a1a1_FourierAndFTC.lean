module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b2b2b_PreLimitReturnGeom
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-!
# `R02` Stage 6a1a1: Elementary FTC Oscillatory Bounds and 2D Fourier Approximation on `RadianTorus`

Provides the Fourier and oscillatory-integral building blocks for Stage 6a1:
1. `norm_integral_cexp_neg_mul_log_pos_le`: `‖∫ s in a..b, cexp (-I λ log s)‖ ≤ (a + b) / |λ|`.
2. `integral_cexp_two_pi_int_eq` and `norm_cexp_I_sub_le`.
3. `fourier2`, `fourier2_mk`, `norm_fourier2`, `exists_trigPoly2_approx` (Stone–Weierstrass on
   `RadianTorus`).
4. `radianHaar_univ`, `radianArea_univ`, `integral_fourier_radianHaar`, `integral_fourier2_radianArea`,
   and the `shearedQP` helper.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix ENNReal ComplexConjugate

/-! ## 1. Elementary FTC oscillatory integral bounds -/

lemma norm_integral_cexp_neg_mul_log_pos_le {a b lam : ℝ} (ha : 0 < a) (hab : a ≤ b) (hlam : lam ≠ 0) :
    ‖∫ s in a..b, Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log s : ℂ)))‖ ≤ (a + b) / |lam| := by
  let c : ℂ := 1 - Complex.I * (lam : ℂ)
  have hc_ne : c ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [c] at this
  let F : ℝ → ℂ := fun s => (s : ℂ) * Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log s : ℂ))) / c
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt F (Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log s : ℂ)))) s := fun s hs => by
    have hs_pos : 0 < s := lt_of_lt_of_le ha (by rw [uIcc_of_le hab] at hs; exact hs.1)
    have hlog : HasDerivAt (fun t : ℝ => -(Complex.I * (lam : ℂ) * (Real.log t : ℂ)))
        (-(Complex.I * (lam : ℂ) * ((s⁻¹ : ℝ) : ℂ))) s := by
      have h1 : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((s⁻¹ : ℝ) : ℂ) s :=
        (Real.hasDerivAt_log hs_pos.ne').ofReal_comp
      exact (h1.const_mul (Complex.I * (lam : ℂ))).neg
    have hprod := (Complex.ofRealCLM.hasDerivAt (x := s)).mul hlog.cexp
    have hdiv := hprod.div_const c
    refine hdiv.congr_deriv ?_
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hsimp : (1 : ℂ) * Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log s : ℂ))) +
        (s : ℂ) * (Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log s : ℂ))) *
          -(Complex.I * (lam : ℂ) * ((s⁻¹ : ℝ) : ℂ))) =
        c * Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log s : ℂ))) := by
      push_cast; dsimp [c]; field_simp [hs_c]; ring
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] at hdiv ⊢
    rw [hsimp, mul_div_cancel_left₀ _ hc_ne]
  have hint : IntervalIntegrable (fun s : ℝ => Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log s : ℂ))))
      volume a b := by
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    have hs_pos : 0 < s := lt_of_lt_of_le ha (by rw [uIcc_of_le hab] at hs; exact hs.1)
    have hc_log : ContinuousAt (fun t : ℝ => -(Complex.I * (lam : ℂ) * (Real.log t : ℂ))) s :=
      ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hs_pos.ne')).const_mul _).neg
    exact (Complex.continuous_exp.continuousAt.comp hc_log).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hnorm_e : ∀ r : ℝ, ‖Complex.exp (-(Complex.I * (lam : ℂ) * (r : ℂ)))‖ = 1 := fun r => by
    rw [Complex.norm_exp]; simp
  have hnorm_c : |lam| ≤ ‖c‖ := by simpa [c, abs_neg] using Complex.abs_im_le_norm c
  have hsub : ‖F b - F a‖ ≤ (a + b) / ‖c‖ := by
    dsimp [F]; rw [← sub_div, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg c)
    calc ‖(b : ℂ) * Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log b : ℂ))) -
            (a : ℂ) * Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log a : ℂ)))‖
        ≤ ‖(b : ℂ) * Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log b : ℂ)))‖ +
          ‖(a : ℂ) * Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log a : ℂ)))‖ := norm_sub_le _ _
      _ = b + a := by
          rw [norm_mul, norm_mul, hnorm_e, hnorm_e, mul_one, mul_one, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (lt_of_lt_of_le ha hab), abs_of_pos ha]
      _ = a + b := add_comm _ _
  exact hsub.trans (div_le_div_of_nonneg_left (by linarith) (abs_pos.mpr hlam) hnorm_c)

lemma integral_cexp_two_pi_int_eq (m : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (x : ℂ)))) =
      if m = 0 then 1 else 0 := by
  split_ifs with hm
  · simp [hm]
  · let c : ℂ := Complex.I * (m : ℂ) * (2 * Real.pi)
    have hc_ne : c ≠ 0 := by
      dsimp [c]; exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm))
        (by exact_mod_cast Real.two_pi_pos.ne')
    let F : ℝ → ℂ := fun x => Complex.exp (c * (x : ℂ)) / c
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (x : ℂ)))) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      refine (h1.cexp.div_const c).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc_ne]; congr 1; dsimp [c]; ring
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (x : ℂ))))
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have he1 : Complex.exp c = 1 := by
      rw [show c = (m : ℂ) * (2 * Real.pi * Complex.I) by dsimp [c]; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [F, he1]

lemma norm_cexp_I_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
  have hder : ∀ t : ℝ, HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)))
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    exact h1.cexp
  have hbd : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ)) * Complex.I‖ ≤ 1 := fun t => by
    rw [norm_mul, Complex.norm_exp, Complex.norm_I, mul_one]; simp
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => Complex.exp (Complex.I * (r : ℂ))) (s := univ)
    (fun t _ => (hder t).hasDerivWithinAt) (fun t _ => hbd t) convex_univ (mem_univ θ₂) (mem_univ θ₁)
  simpa [Real.norm_eq_abs, one_mul] using hlip

/-! ## 2. 2D Fourier trigonometric polynomial approximation on `RadianTorus` -/

/-- Basic 2D Fourier character `(q, p) ↦ e^{i (m q + l p)}` on `RadianTorus`. -/
noncomputable def fourier2 (mn : ℤ × ℤ) : C(SmallParameterStandardMap.RadianTorus, ℂ) where
  toFun z := AddCircle.fourier (T := 2 * Real.pi) mn.1 z.1 * AddCircle.fourier (T := 2 * Real.pi) mn.2 z.2
  continuous_toFun :=
    ((AddCircle.fourier (T := 2 * Real.pi) mn.1).continuous.comp continuous_fst).mul
      ((AddCircle.fourier (T := 2 * Real.pi) mn.2).continuous.comp continuous_snd)

lemma fourier2_mk (m l : ℤ) (q p : ℝ) :
    fourier2 (m, l) ((q : SmallParameterStandardMap.RadianCircle), (p : SmallParameterStandardMap.RadianCircle)) =
      Complex.exp (Complex.I * (m : ℂ) * (q : ℂ)) * Complex.exp (Complex.I * (l : ℂ) * (p : ℂ)) := by
  have h1 : ∀ (n : ℤ) (r : ℝ),
      AddCircle.fourier (T := 2 * Real.pi) n (r : SmallParameterStandardMap.RadianCircle) = Complex.exp (Complex.I * (n : ℂ) * (r : ℂ)) := fun n r => by
    rw [AddCircle.fourier_coe_apply]; congr 1
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast; field_simp [h2pi]
  exact congrArg₂ (· * ·) (h1 m q) (h1 l p)

lemma norm_fourier2 (mn : ℤ × ℤ) (qp : SmallParameterStandardMap.RadianTorus) : ‖fourier2 mn qp‖ = 1 := by
  rcases qp with ⟨q, p⟩
  induction q using QuotientAddGroup.induction_on
  induction p using QuotientAddGroup.induction_on
  rw [fourier2_mk, norm_mul, Complex.norm_exp, Complex.norm_exp]; simp

lemma exists_trigPoly2_approx (g : C(SmallParameterStandardMap.RadianTorus, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ),
      ∀ z : SmallParameterStandardMap.RadianTorus, ‖g z - ∑ mn ∈ S, c mn * fourier2 mn z‖ < ε := by
  let A : StarSubalgebra ℂ C(SmallParameterStandardMap.RadianTorus, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (range fourier2)
      star_mem' := by
        change Algebra.adjoin ℂ (range fourier2) ≤ star (Algebra.adjoin ℂ (range fourier2))
        refine Algebra.adjoin_le ?_
        rintro - ⟨⟨m, l⟩, rfl⟩
        refine Algebra.subset_adjoin ⟨(-m, -l), ?_⟩
        ext ⟨q, p⟩
        simp only [ContinuousMap.star_apply, star_mul', fourier2, ContinuousMap.coe_mk,
          Complex.star_def, ← AddCircle.fourier_neg] }
  have hA_span : Subalgebra.toSubmodule A.toSubalgebra = Submodule.span ℂ (range fourier2) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Subset.trans ?_ Submodule.subset_span
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨(0, 0), ?_⟩ ?_ hx
    · ext ⟨q, p⟩; simp [fourier2]
    · rintro - - - - ⟨⟨m₁, l₁⟩, rfl⟩ ⟨⟨m₂, l₂⟩, rfl⟩
      refine ⟨(m₁ + m₂, l₁ + l₂), ?_⟩
      ext ⟨q, p⟩; simp only [ContinuousMap.mul_apply, fourier2, ContinuousMap.coe_mk, AddCircle.fourier_add]
      ring
  have hsep : A.SeparatesPoints := by
    intro ⟨q₁, p₁⟩ ⟨q₂, p₂⟩ hne
    by_cases hq : q₁ ≠ q₂
    · refine ⟨_, ⟨fourier2 (1, 0), Algebra.subset_adjoin ⟨(1, 0), rfl⟩, rfl⟩, ?_⟩
      dsimp only [fourier2, ContinuousMap.coe_mk]
      rw [AddCircle.fourier_zero, AddCircle.fourier_zero, mul_one, mul_one, AddCircle.fourier_one, AddCircle.fourier_one]
      intro h; exact hq (AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext h))
    · push Not at hq
      have hp : p₁ ≠ p₂ := fun hp => hne (Prod.ext hq hp)
      refine ⟨_, ⟨fourier2 (0, 1), Algebra.subset_adjoin ⟨(0, 1), rfl⟩, rfl⟩, ?_⟩
      dsimp only [fourier2, ContinuousMap.coe_mk]
      rw [AddCircle.fourier_zero, AddCircle.fourier_zero, one_mul, one_mul, AddCircle.fourier_one, AddCircle.fourier_one]
      intro h; exact hp (AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext h))
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hg_mem : g ∈ closure (A : Set C(SmallParameterStandardMap.RadianTorus, ℂ)) := by
    have htop : g ∈ A.topologicalClosure := hdense.symm ▸ trivial
    exact htop
  rw [Metric.mem_closure_iff] at hg_mem
  obtain ⟨h, hhA, hdist⟩ := hg_mem ε hε
  have hh_span : h ∈ Submodule.span ℂ (range fourier2) := by rw [← hA_span]; exact hhA
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hh_span
  obtain ⟨f, rfl⟩ := hh_span
  refine ⟨f.support, fun mn => f mn, fun z => ?_⟩
  have hle : ‖g z - (f.sum fun mn a => a • fourier2 mn) z‖ ≤ ‖g - f.sum fun mn a => a • fourier2 mn‖ :=
    ContinuousMap.norm_coe_le_norm (g - f.sum fun mn a => a • fourier2 mn) z
  have hsum : (f.sum fun mn a => a • fourier2 mn) z = ∑ mn ∈ f.support, f mn * fourier2 mn z := by
    simp [Finsupp.sum]
  rw [← hsum]
  exact hle.trans_lt (by simpa [dist_eq_norm] using hdist)

lemma radianHaar_univ : SmallParameterStandardMap.radianHaar univ = 1 := by
  unfold SmallParameterStandardMap.radianHaar
  rw [Measure.smul_apply, AddCircle.measure_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top]

lemma isFiniteMeasure_radianHaar : IsFiniteMeasure SmallParameterStandardMap.radianHaar :=
  ⟨by rw [radianHaar_univ]; exact ENNReal.one_lt_top⟩

lemma radianArea_univ : SmallParameterStandardMap.radianArea univ = 1 := by
  have := isFiniteMeasure_radianHaar
  unfold SmallParameterStandardMap.radianArea
  rw [← univ_prod_univ, Measure.prod_prod, radianHaar_univ, mul_one]

lemma isFiniteMeasure_radianArea : IsFiniteMeasure SmallParameterStandardMap.radianArea :=
  ⟨by rw [radianArea_univ]; exact ENNReal.one_lt_top⟩

lemma integral_fourier_radianHaar (m : ℤ) :
    (∫ q : SmallParameterStandardMap.RadianCircle, AddCircle.fourier (T := 2 * Real.pi) m q ∂SmallParameterStandardMap.radianHaar) =
      if m = 0 then 1 else 0 := by
  have h1 : (∫ q : SmallParameterStandardMap.RadianCircle, AddCircle.fourier (T := 2 * Real.pi) m q ∂SmallParameterStandardMap.radianHaar) =
      (2 * Real.pi)⁻¹ • ∫ q in (0 : ℝ)..(2 * Real.pi),
        AddCircle.fourier (T := 2 * Real.pi) m (q : SmallParameterStandardMap.RadianCircle) := by
    unfold SmallParameterStandardMap.radianHaar
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le]
    congr 1
    simpa [zero_add] using (AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun q : SmallParameterStandardMap.RadianCircle => AddCircle.fourier (T := 2 * Real.pi) m q)).symm
  rw [h1]
  have hsub : (∫ q in (0 : ℝ)..(2 * Real.pi), AddCircle.fourier (T := 2 * Real.pi) m (q : SmallParameterStandardMap.RadianCircle)) =
      (2 * Real.pi) • ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (x : ℂ))) := by
    have hch := intervalIntegral.integral_comp_mul_left
      (f := fun q : ℝ => Complex.exp (Complex.I * (m : ℂ) * (q : ℂ))) (a := (0 : ℝ)) (b := 1) (c := 2 * Real.pi)
      Real.two_pi_pos.ne'
    rw [mul_zero, mul_one] at hch
    have hcongr : (∫ q in (0 : ℝ)..(2 * Real.pi), AddCircle.fourier (T := 2 * Real.pi) m (q : SmallParameterStandardMap.RadianCircle)) =
        ∫ q in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (q : ℂ)) := by
      refine intervalIntegral.integral_congr fun q _ => ?_
      rw [AddCircle.fourier_coe_apply]; congr 1
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast; field_simp [h2pi]
    rw [← hcongr, eq_inv_smul_iff₀ Real.two_pi_pos.ne'] at hch
    simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using hch.symm
  rw [hsub, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul, integral_cexp_two_pi_int_eq]

lemma integral_fourier2_radianArea (mn : ℤ × ℤ) :
    (∫ z : SmallParameterStandardMap.RadianTorus, fourier2 mn z ∂SmallParameterStandardMap.radianArea) =
      if mn = (0, 0) then 1 else 0 := by
  have := isFiniteMeasure_radianHaar
  unfold SmallParameterStandardMap.radianArea
  change (∫ z : SmallParameterStandardMap.RadianCircle × SmallParameterStandardMap.RadianCircle,
    AddCircle.fourier (T := 2 * Real.pi) mn.1 z.1 * AddCircle.fourier (T := 2 * Real.pi) mn.2 z.2
    ∂SmallParameterStandardMap.radianHaar.prod SmallParameterStandardMap.radianHaar) = _
  rw [integral_prod_mul, integral_fourier_radianHaar mn.1, integral_fourier_radianHaar mn.2]
  rcases mn with ⟨m, l⟩
  by_cases hm : m = 0 <;> by_cases hl : l = 0 <;> simp [hm, hl]

/-- Sheared angle pair `(2π(x + 1_{s<0}/2), 2π(x + 1_{s<0}/2) - 2π P(s))` on `RadianTorus`. -/
noncomputable def shearedQP (P : ℝ → ℝ) (s x : ℝ) : SmallParameterStandardMap.RadianTorus :=
  (((2 * Real.pi * (x + if s < 0 then (1 / 2 : ℝ) else 0) : ℝ) : SmallParameterStandardMap.RadianCircle),
   ((2 * Real.pi * (x + if s < 0 then (1 / 2 : ℝ) else 0) - 2 * Real.pi * P s : ℝ) :
     SmallParameterStandardMap.RadianCircle))

lemma measurable_shearedQP {P : ℝ → ℝ} (hP : Measurable P) :
    Measurable (fun p : ℝ × ℝ => shearedQP P p.1 p.2) := by
  have hsh : Measurable (fun s : ℝ => if s < 0 then (1 / 2 : ℝ) else 0) :=
    Measurable.ite (isOpen_lt continuous_id continuous_const).measurableSet measurable_const measurable_const
  have hq : Measurable (fun p : ℝ × ℝ =>
      ((2 * Real.pi * (p.2 + if p.1 < 0 then (1 / 2 : ℝ) else 0) : ℝ) : SmallParameterStandardMap.RadianCircle)) :=
    QuotientAddGroup.continuous_mk.measurable.comp (measurable_const.mul (measurable_snd.add (hsh.comp measurable_fst)))
  have hp : Measurable (fun p : ℝ × ℝ =>
      ((2 * Real.pi * (p.2 + if p.1 < 0 then (1 / 2 : ℝ) else 0) - 2 * Real.pi * P p.1 : ℝ) :
        SmallParameterStandardMap.RadianCircle)) :=
    QuotientAddGroup.continuous_mk.measurable.comp
      ((measurable_const.mul (measurable_snd.add (hsh.comp measurable_fst))).sub
        (measurable_const.mul (hP.comp measurable_fst)))
  exact hq.prodMk hp

lemma continuous_shearedQP_right (P : ℝ → ℝ) (s : ℝ) :
    Continuous (fun x : ℝ => shearedQP P s x) :=
  (QuotientAddGroup.continuous_mk.comp (continuous_const.mul (continuous_id.add continuous_const))).prodMk
    (QuotientAddGroup.continuous_mk.comp
      ((continuous_const.mul (continuous_id.add continuous_const)).sub continuous_const))

end SmallParameterStandardMap.ReturnGeom.R02
