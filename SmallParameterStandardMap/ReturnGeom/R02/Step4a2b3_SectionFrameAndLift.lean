module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4a2b2_ReturnTimeAndFrame

@[expose] public section

/-!
# `R02` Stage 4a2b3: Section Lift Uniqueness and Chart Localization

Builds on `Step4a2b2_ReturnTimeAndFrame` to prove the core geometric lemmas for first-return
minimality:
1. `standardMap_injective`: injectivity of `SmallParameterStandardMap.standardMap k`.
2. `radianToTorus_slowToRad_eq_iff`: torus equality of two bounded real slow points forces
   exact `Y`-equality and `2π ℤ`-periodicity in `q`.
3. `abs_Y_conn_bounds`: sharp `Y_conn_C` upper bound `(6/5) d` on the section vs lower bound
   `2 d` on the middle outside flight.
4. `sigmaCan_add_local`, `psiChart_loc_and_eq_sectionEmb`, and `depUV_eq_imp_same_sheet_and_time`:
   uniform chart localization around `(j ω, 0)` and exact chart-coordinate identification on the section.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Injectivity of `standardMap`, torus-slow lifting, and `Y_conn_C` bounds -/

lemma standardMap_injective (k : ℝ) : Function.Injective (SmallParameterStandardMap.standardMap k) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have h1 : x₁ + y₁ + ((k * SmallParameterStandardMap.sine x₁ : ℝ) : SmallParameterStandardMap.Circle) =
      x₂ + y₂ + ((k * SmallParameterStandardMap.sine x₂ : ℝ) : SmallParameterStandardMap.Circle) := congrArg Prod.fst h
  have h2 : y₁ + ((k * SmallParameterStandardMap.sine x₁ : ℝ) : SmallParameterStandardMap.Circle) =
      y₂ + ((k * SmallParameterStandardMap.sine x₂ : ℝ) : SmallParameterStandardMap.Circle) := congrArg Prod.snd h
  have hx : x₁ = x₂ := by
    rw [add_assoc, add_assoc] at h1
    exact add_right_cancel (h1.trans (congrArg (x₂ + ·) h2.symm))
  subst hx
  exact Prod.ext rfl (add_right_cancel h2)

lemma radianToTorus_slowToRad_eq_iff {K R : ℝ} (hK0 : 0 < K) (hK64 : K ≤ 1 / 64)
    (hKinv1 : |K| ≤ kMaxInv 1) (haR : 2 * aOfK K * R < 1)
    {z₁ z₂ : ℂ × ℂ} (hz₁ : z₁.1.im = 0 ∧ z₁.2.im = 0) (hz₂ : z₂.1.im = 0 ∧ z₂.2.im = 0)
    (hY₁ : ‖z₁.2‖ ≤ R) (hY₂ : ‖z₂.2‖ ≤ R)
    (heq : SmallParameterStandardMap.radianToTorus ((slowToRad K z₁).1.re, (slowToRad K z₁).2.re) =
      SmallParameterStandardMap.radianToTorus ((slowToRad K z₂).1.re, (slowToRad K z₂).2.re)) :
    z₁.2 = z₂.2 ∧ ∃ n : ℤ, z₁.1.re = z₂.1.re + (n : ℝ) * (2 * Real.pi) := by
  have hKinv0 : |K| ≤ kMaxInv 0 := hKinv1.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKs1 : |K| ≤ kMaxSlow 1 :=
    (hKinv1.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 1))).trans (by unfold kMaxSlow; gcongr; norm_num)
  have hp_close : ∀ z : ℂ × ℂ, z.1.im = 0 → ‖z.2‖ ≤ R → |(slowToRad K z).2.re - ω| < 2 := by
    intro z hzim hYR
    have hξ : ‖ξSlow K z.1‖ ≤ 1 / 4 :=
      norm_ξSlow_le_quarter (ρ := 0) le_rfl (by rw [hzim, abs_zero]; norm_num) hKinv0
    have hL_sym := LSlow_eq_symm (ρ := 1) (q := z.1) (by rw [hzim, abs_zero]; norm_num) hKs1
    have hL_sub : ‖LSlow K z.1 - (ω : ℂ)‖ ≤ 3 / 8 := by
      rw [hL_sym]; unfold φSlow
      have hrew : ((z.1 + (ω : ℂ) + ξSlow K (z.1 + (ω : ℂ))) - (z.1 - (ω : ℂ) + ξSlow K (z.1 - (ω : ℂ))) -
          (K : ℂ) * Complex.sin (z.1 + ξSlow K z.1)) / 2 - (ω : ℂ) =
          (ξSlow K (z.1 + (ω : ℂ)) - ξSlow K (z.1 - (ω : ℂ)) - (K : ℂ) * Complex.sin (z.1 + ξSlow K z.1)) / 2 := by ring
      rw [hrew, norm_div, Complex.norm_ofNat]
      have hξ1 : ‖ξSlow K (z.1 + (ω : ℂ))‖ ≤ 1 / 4 :=
        norm_ξSlow_le_quarter (ρ := 0) le_rfl (by simp [hzim]) hKinv0
      have hξ2 : ‖ξSlow K (z.1 - (ω : ℂ))‖ ≤ 1 / 4 :=
        norm_ξSlow_le_quarter (ρ := 0) le_rfl (by simp [hzim]) hKinv0
      have hsin : ‖Complex.sin (z.1 + ξSlow K z.1)‖ ≤ 2 := by
        refine (norm_csin_le_exp_abs_im _).trans ?_
        have him : |(z.1 + ξSlow K z.1).im| ≤ 1 / 4 := by
          rw [Complex.add_im, hzim, zero_add]; exact (Complex.abs_im_le_norm _).trans hξ
        calc Real.exp |(z.1 + ξSlow K z.1).im| ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 2 := by
            have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
            have hlt : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
            nlinarith [Real.exp_pos (1 / 2)]
      have hKsin : ‖(K : ℂ) * Complex.sin (z.1 + ξSlow K z.1)‖ ≤ 1 / 32 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK0]; nlinarith [hK64, hsin]
      have ht1 := norm_sub_le (ξSlow K (z.1 + (ω : ℂ)) - ξSlow K (z.1 - (ω : ℂ)))
        ((K : ℂ) * Complex.sin (z.1 + ξSlow K z.1))
      have ht2 := norm_sub_le (ξSlow K (z.1 + (ω : ℂ))) (ξSlow K (z.1 - (ω : ℂ)))
      linarith
    have hφ'_ge : 1 / 2 ≤ ‖deriv (φSlow K) z.1‖ := by
      have h1 := norm_deriv_φSlow_sub_one_le (ρ := 0) le_rfl (by rw [hzim, abs_zero]; norm_num) hKinv0
      have ht := norm_sub_norm_le (1 : ℂ) (-(deriv (φSlow K) z.1 - 1))
      simp only [sub_neg_eq_add, norm_one, norm_neg] at ht
      rw [show (1 : ℂ) + (deriv (φSlow K) z.1 - 1) = deriv (φSlow K) z.1 by ring] at ht; linarith
    have hY_term : ‖(aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1‖ < 1 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (aOfK_pos hK0),
        div_lt_one (by linarith)]
      have h1 : aOfK K * ‖z.2‖ ≤ aOfK K * R := mul_le_mul_of_nonneg_left hYR (aOfK_pos hK0).le
      linarith
    have ht := norm_add_le (LSlow K z.1 - (ω : ℂ)) ((aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1)
    have hre := (Complex.abs_re_le_norm _).trans ht
    change |(LSlow K z.1 + (aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).re - ω| < 2
    have hrew : (LSlow K z.1 - (ω : ℂ) + (aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).re =
        (LSlow K z.1 + (aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).re - ω := by simp; ring
    rw [hrew] at hre; linarith
  have h1 : (((slowToRad K z₁).1.re / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) =
      (((slowToRad K z₂).1.re / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) := congrArg Prod.fst heq
  have h2 : (((slowToRad K z₁).2.re / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) =
      (((slowToRad K z₂).2.re / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) := congrArg Prod.snd heq
  obtain ⟨n₁, hn1⟩ := QuotientAddGroup.eq.mp h1.symm
  obtain ⟨n₂, hn2⟩ := QuotientAddGroup.eq.mp h2.symm
  simp only [zsmul_eq_mul, mul_one] at hn1 hn2
  have hX_eq : (slowToRad K z₁).1.re - (slowToRad K z₂).1.re = (n₁ : ℝ) * (2 * Real.pi) := by
    have : (slowToRad K z₁).1.re / (2 * Real.pi) - (slowToRad K z₂).1.re / (2 * Real.pi) = (n₁ : ℝ) := by linarith
    rw [← sub_div, div_eq_iff Real.two_pi_pos.ne'] at this; exact this
  have hp_eq : (slowToRad K z₁).2.re - (slowToRad K z₂).2.re = (n₂ : ℝ) * (2 * Real.pi) := by
    have : (slowToRad K z₁).2.re / (2 * Real.pi) - (slowToRad K z₂).2.re / (2 * Real.pi) = (n₂ : ℝ) := by linarith
    rw [← sub_div, div_eq_iff Real.two_pi_pos.ne'] at this; exact this
  have hn2_zero : n₂ = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ |(n₂ : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hp1 := hp_close z₁ hz₁.1 hY₁
    have hp2 := hp_close z₂ hz₂.1 hY₂
    have hdiff : |(slowToRad K z₁).2.re - (slowToRad K z₂).2.re| < 4 := by
      have := abs_sub ((slowToRad K z₁).2.re - ω) ((slowToRad K z₂).2.re - ω)
      rw [show (slowToRad K z₁).2.re - ω - ((slowToRad K z₂).2.re - ω) = (slowToRad K z₁).2.re - (slowToRad K z₂).2.re by ring] at this
      linarith
    rw [hp_eq, abs_mul, abs_of_pos Real.two_pi_pos] at hdiff
    nlinarith [Real.pi_gt_three]
  rw [hn2_zero, Int.cast_zero, zero_mul] at hp_eq
  have hrad_im₁ : (slowToRad K z₁).1.im = 0 ∧ (slowToRad K z₁).2.im = 0 := by
    rw [show z₁ = ((z₁.1.re : ℂ), (z₁.2.re : ℂ)) from Prod.ext (Complex.ext rfl hz₁.1) (Complex.ext rfl hz₁.2)]
    exact slowToRad_real_im hKs1
  have hrad_im₂ : (slowToRad K z₂).1.im = 0 ∧ (slowToRad K z₂).2.im = 0 := by
    rw [show z₂ = ((z₂.1.re : ℂ), (z₂.2.re : ℂ)) from Prod.ext (Complex.ext rfl hz₂.1) (Complex.ext rfl hz₂.2)]
    exact slowToRad_real_im hKs1
  have hX_c : (slowToRad K z₁).1 = (slowToRad K z₂).1 + (((n₁ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re]; linarith
    · rw [Complex.add_im, Complex.ofReal_im, add_zero, hrad_im₁.1, hrad_im₂.1]
  have hp_c : (slowToRad K z₁).2 = (slowToRad K z₂).2 :=
    Complex.ext (by linarith) (by rw [hrad_im₁.2, hrad_im₂.2])
  have hshift_z : ∀ m : ℤ, ∀ w : ℂ × ℂ, w.1.im = 0 →
      slowToRad K (w.1 + (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ), w.2) =
        ((slowToRad K w).1 + (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ), (slowToRad K w).2) := fun m w hw => by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h1 : (w.1 + ((((k + 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ), w.2) =
          ((w.1 + ((((k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ), w.2).1 + 2 * (Real.pi : ℂ),
            (w.1 + ((((k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ), w.2).2) :=
        Prod.ext (by push_cast; ring) rfl
      rw [h1, slowToRad_add_two_pi_fst (z := (w.1 + ((((k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ), w.2))
        (by dsimp only; rw [Complex.add_im, Complex.ofReal_im, hw, add_zero, abs_zero]; norm_num) hKs1, ih]
      exact Prod.ext (by push_cast; ring) rfl
    | pred k ih =>
      have h1 : (w.1 + ((((-k - 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ), w.2) =
          ((w.1 + ((((-k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ), w.2).1 - 2 * (Real.pi : ℂ),
            (w.1 + ((((-k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ), w.2).2) :=
        Prod.ext (by push_cast; ring) rfl
      rw [h1, slowToRad_sub_two_pi_fst (z := (w.1 + ((((-k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ), w.2))
        (by dsimp only; rw [Complex.add_im, Complex.ofReal_im, hw, add_zero, abs_zero]; norm_num) hKs1, ih]
      exact Prod.ext (by push_cast; ring) rfl
  set z₂' : ℂ × ℂ := (z₂.1 + (((n₁ : ℝ) * (2 * Real.pi) : ℝ) : ℂ), z₂.2)
  have hrad_eq : slowToRad K z₁ = slowToRad K z₂' := by
    rw [hshift_z n₁ z₂ hz₂.1]; exact Prod.ext hX_c hp_c
  have hz₁_eq : radToSlow K (slowToRad K z₁) = z₁ :=
    radToSlow_slowToRad (ρ := 0) le_rfl hK0 (by rw [hz₁.1, abs_zero]) (by simpa using hKinv1)
  have hz₂'_eq : radToSlow K (slowToRad K z₂') = z₂' :=
    radToSlow_slowToRad (ρ := 0) le_rfl hK0 (by dsimp [z₂']; simp [hz₂.1]) (by simpa using hKinv1)
  have hzz : z₁ = z₂' := by rw [← hz₁_eq, hrad_eq, hz₂'_eq]
  refine ⟨by simpa [z₂'] using congrArg Prod.snd hzz, n₁, ?_⟩
  have := congrArg (fun p : ℂ × ℂ => p.1.re) hzz
  simpa [z₂'] using this

lemma abs_Y_conn_bounds {d H sgn : ℝ} (hd_pos : 0 < d) (hH_eq : H = Real.log ((4 * Real.sqrt 2 / 3) / d))
    (hH_ge : 4 ≤ H) (hsgn : sgn = 1 ∨ sgn = -1) :
    (∀ t' : ℝ, |t'| < 1 / 2 → |(Y_conn_C sgn ((t' - H : ℝ) : ℂ)).re| ≤ (6 / 5) * d) ∧
    (∀ ξ : ℝ, |ξ| ≤ H - 5 / 4 → 2 * d ≤ |(Y_conn_C sgn (ξ : ℂ)).re|) := by
  have hexpH : Real.exp H = (4 * Real.sqrt 2 / 3) / d := by
    rw [hH_eq, Real.exp_log (by positivity)]
  have hexp_negH : (4 / 3 : ℝ) * Real.exp (-H) = d / Real.sqrt 2 := by
    rw [Real.exp_neg, hexpH]
    field_simp [hd_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hY_re : ∀ u : ℝ, |(Y_conn_C sgn (u : ℂ)).re| = (4 / 3) * (Real.exp u / (1 + Real.exp (2 * u))) := by
    intro u
    unfold Y_conn_C
    have hc : (sgn : ℂ) * (4 / 3 : ℂ) * (Complex.exp (u : ℂ) / (1 + Complex.exp (2 * (u : ℂ)))) =
        ((sgn * (4 / 3) * (Real.exp u / (1 + Real.exp (2 * u))) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, show (2 : ℂ) * (u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]; push_cast; rfl
    rw [hc, Complex.ofReal_re, abs_mul, abs_mul]
    have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    rw [hs1, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / 3),
      abs_of_pos (div_pos (Real.exp_pos u) (by positivity))]
  have he_lt : Real.exp (1 / 2) / Real.sqrt 2 ≤ 6 / 5 := by
    have hsq : (Real.exp (1 / 2) / Real.sqrt 2) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq, ← Real.exp_add]
      have h1 : Real.exp (1 / 2 + 1 / 2) < 2.72 := by norm_num; linarith [Real.exp_one_lt_d9]
      linarith
    nlinarith [div_pos (Real.exp_pos (1 / 2)) (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  have he_gt : 12 / 5 ≤ Real.exp (5 / 4) / Real.sqrt 2 := by
    have hpos : 0 < Real.exp (5 / 4) / Real.sqrt 2 := by positivity
    have h4 : (12 / 5 : ℝ) ^ 4 ≤ (Real.exp (5 / 4) / Real.sqrt 2) ^ 4 := by
      rw [div_pow, div_pow]
      have hsq2 : (Real.sqrt 2) ^ 4 = 4 := by
        calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
          _ = 4 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have he4 : (Real.exp (5 / 4)) ^ 4 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; norm_num
      rw [hsq2, he4]
      have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h5 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
      norm_num at h5 ⊢; linarith
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt hpos.le (by norm_num : 4 ≠ 0); linarith
  constructor
  · intro t' ht'
    rw [hY_re]
    have h1 : Real.exp (t' - H) / (1 + Real.exp (2 * (t' - H))) ≤ Real.exp (t' - H) :=
      div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (2 * (t' - H))])
    have h2 : Real.exp (t' - H) ≤ Real.exp (1 / 2) * Real.exp (-H) := by
      rw [sub_eq_add_neg, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(abs_lt.mp ht').2])) (Real.exp_pos _).le
    calc (4 / 3) * (Real.exp (t' - H) / (1 + Real.exp (2 * (t' - H))))
        ≤ (4 / 3) * (Real.exp (1 / 2) * Real.exp (-H)) := by linarith
      _ = Real.exp (1 / 2) * ((4 / 3) * Real.exp (-H)) := by ring
      _ = (Real.exp (1 / 2) / Real.sqrt 2) * d := by rw [hexp_negH]; ring
      _ ≤ (6 / 5) * d := mul_le_mul_of_nonneg_right he_lt hd_pos.le
  · intro ξ hξ
    rw [hY_re]
    have hrew : Real.exp ξ / (1 + Real.exp (2 * ξ)) = 1 / (Real.exp (-ξ) + Real.exp ξ) := by
      have hp1 : 0 < 1 + Real.exp (2 * ξ) := by positivity
      have hp2 : 0 < Real.exp (-ξ) + Real.exp ξ := by positivity
      rw [div_eq_div_iff hp1.ne' hp2.ne', one_mul, mul_add, ← Real.exp_add, ← Real.exp_add]
      rw [show ξ + -ξ = 0 by ring, show ξ + ξ = 2 * ξ by ring, Real.exp_zero]
    rw [hrew]
    have hden_le : Real.exp (-ξ) + Real.exp ξ ≤ (11 / 10) * Real.exp (H - 5 / 4) := by
      have h_abs : Real.exp (-ξ) + Real.exp ξ = Real.exp (-|ξ|) + Real.exp |ξ| := by
        rcases le_or_gt 0 ξ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, neg_neg, add_comm]
      rw [h_abs]
      have h1 : Real.exp |ξ| ≤ Real.exp (H - 5 / 4) := Real.exp_le_exp.mpr hξ
      have h2 : Real.exp (-|ξ|) ≤ (1 / 10) * Real.exp (H - 5 / 4) := by
        have h3 : Real.exp (-|ξ|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
        have h4 : (10 : ℝ) ≤ Real.exp (H - 5 / 4) := by
          have : (5 / 2 : ℝ) ≤ H - 5 / 4 := by linarith
          have he25 : (10 : ℝ) ≤ Real.exp (5 / 2) := by
            have hsq : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
              rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; norm_num
            have h5 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
            rw [← hsq] at h5; norm_num at h5; nlinarith [Real.exp_pos (5 / 2)]
          exact he25.trans (Real.exp_le_exp.mpr this)
        linarith
      linarith
    have hinv : 1 / ((11 / 10) * Real.exp (H - 5 / 4)) ≤ 1 / (Real.exp (-ξ) + Real.exp ξ) :=
      one_div_le_one_div_of_le (by positivity) hden_le
    have hsimp : (4 / 3) * (1 / ((11 / 10) * Real.exp (H - 5 / 4))) =
        (10 / 11) * (Real.exp (5 / 4) / Real.sqrt 2) * d := by
      rw [sub_eq_add_neg, Real.exp_add, show Real.exp (-(5 / 4 : ℝ)) = (Real.exp (5 / 4))⁻¹ from Real.exp_neg _,
        hexpH]
      field_simp [hd_pos.ne', (Real.exp_pos (5 / 4)).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    calc 2 * d ≤ (10 / 11) * (12 / 5) * d := by nlinarith [hd_pos]
      _ ≤ (10 / 11) * (Real.exp (5 / 4) / Real.sqrt 2) * d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_gt (by positivity)) hd_pos.le
      _ = (4 / 3) * (1 / ((11 / 10) * Real.exp (H - 5 / 4))) := hsimp.symm
      _ ≤ (4 / 3) * (1 / (Real.exp (-ξ) + Real.exp ξ)) := mul_le_mul_of_nonneg_left hinv (by positivity)

/-! ## 2. Chart localization and section coordinate identification -/

lemma sigmaCan_add_local (τ₁ τ₂ : ℝ) (A : ℂ → ℂ) (z : ℂ × ℂ) :
    sigmaCan τ₁ A (sigmaCan τ₂ A z) = sigmaCan (τ₁ + τ₂) A z := by
  unfold sigmaCan; dsimp only
  have hprod : (Complex.exp ((τ₂ : ℂ) * A (z.1 * z.2)) * z.1) *
      (Complex.exp (-((τ₂ : ℂ) * A (z.1 * z.2))) * z.2) = z.1 * z.2 := by
    calc (Complex.exp ((τ₂ : ℂ) * A (z.1 * z.2)) * z.1) * (Complex.exp (-((τ₂ : ℂ) * A (z.1 * z.2))) * z.2)
        = (Complex.exp ((τ₂ : ℂ) * A (z.1 * z.2)) * Complex.exp (-((τ₂ : ℂ) * A (z.1 * z.2)))) * (z.1 * z.2) := by ring
      _ = z.1 * z.2 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [hprod]
  refine Prod.ext ?_ ?_
  · calc Complex.exp ((τ₁ : ℂ) * A (z.1 * z.2)) * (Complex.exp ((τ₂ : ℂ) * A (z.1 * z.2)) * z.1)
        = (Complex.exp ((τ₁ : ℂ) * A (z.1 * z.2)) * Complex.exp ((τ₂ : ℂ) * A (z.1 * z.2))) * z.1 := by ring
      _ = Complex.exp (((τ₁ + τ₂ : ℝ) : ℂ) * A (z.1 * z.2)) * z.1 := by rw [← Complex.exp_add]; congr 2; push_cast; ring
  · calc Complex.exp (-((τ₁ : ℂ) * A (z.1 * z.2))) * (Complex.exp (-((τ₂ : ℂ) * A (z.1 * z.2))) * z.2)
        = (Complex.exp (-((τ₁ : ℂ) * A (z.1 * z.2))) * Complex.exp (-((τ₂ : ℂ) * A (z.1 * z.2)))) * z.2 := by ring
      _ = Complex.exp (-(((τ₁ + τ₂ : ℝ) : ℂ) * A (z.1 * z.2))) * z.2 := by rw [← Complex.exp_add]; congr 2; push_cast; ring

private lemma psiChart_loc_12 {pack : SaddleChartsPack} {K r_min : ℝ}
    (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀)
    (hax : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ u ∈ ball (0 : ℂ) (pack.ρ₂ / 2),
      ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u, 0) -
        (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2)‖ ≤ 1 / 64 ∧
      ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn) (0, u) -
        (((if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ)) - (sepLim u).1), (sepLim u).2)‖ ≤ 1 / 64)
    (hr_ax : pack.L_fwd * (2 * Real.sqrt (2 * r_min)) ≤ 1 / 32)
    {k' : Fin 3} (hk' : k' = 1 ∨ k' = 2) {v : ℂ × ℂ}
    (hv_im : v.1.im = 0 ∧ v.2.im = 0) (hv_in : v ∈ ball (0 : ℂ × ℂ) (pack.ρ₂ / 2))
    (hv_prod : |v.1.re * v.2.re| ≤ 2 * r_min) :
    ‖psiChart K (pack.Φ_sym K) (pack.A_can K) k' v - (((k'.val : ℝ) * ω : ℂ), (0 : ℂ))‖ ≤ 3 / 8 := by
  have hvn : ‖v‖ < pack.ρ₂ / 2 := mem_ball_zero_iff.mp hv_in
  have hv1 : ‖v.1‖ < pack.ρ₂ / 2 := (le_max_left _ _).trans_lt hvn
  have hv2 : ‖v.2‖ < pack.ρ₂ / 2 := (le_max_right _ _).trans_lt hvn
  have hv1_eq : ‖v.1‖ = |v.1.re| := by
    conv_lhs => rw [show v.1 = (v.1.re : ℂ) from Complex.ext rfl hv_im.1]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hv2_eq : ‖v.2‖ = |v.2.re| := by
    conv_lhs => rw [show v.2 = (v.2.re : ℂ) from Complex.ext rfl hv_im.2]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hmin_le : min ‖v.1‖ ‖v.2‖ ≤ Real.sqrt (2 * r_min) := by
    rw [hv1_eq, hv2_eq]
    have hsq : (min |v.1.re| |v.2.re|) ^ 2 ≤ 2 * r_min := by
      calc (min |v.1.re| |v.2.re|) ^ 2 = min |v.1.re| |v.2.re| * min |v.1.re| |v.2.re| := sq _
        _ ≤ |v.1.re| * |v.2.re| := mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) (abs_nonneg _)
        _ = |v.1.re * v.2.re| := (abs_mul _ _).symm
        _ ≤ 2 * r_min := hv_prod
    have h2 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hsep_bd : ∀ w : ℂ, ‖w‖ < pack.ρ₂ / 2 → ‖sepLim w‖ ≤ 1 / 4 := fun w hw => by
    have hw4 : ‖w‖ ≤ 1 / 32 := hw.le.trans (by linarith [pack.hρ₂_le])
    have hl := sepLim_lip_half_ball (u₁ := w) (u₂ := 0) (by linarith) (by simp)
    have hs0 : sepLim 0 = (0, 0) := by unfold sepLim atanC; simp
    rw [hs0] at hl; change ‖sepLim w - 0‖ ≤ 8 * ‖w - 0‖ at hl
    rw [sub_zero, sub_zero] at hl; linarith
  have hctr_cast : (((k'.val : ℝ) * ω : ℂ), (0 : ℂ)) =
      (if k' = 1 then ((ω : ℂ), (0 : ℂ)) else (2 * (ω : ℂ), (0 : ℂ))) := by
    rcases hk' with rfl | rfl <;> simp
  rw [hctr_cast]
  rcases le_or_gt ‖v.2‖ ‖v.1‖ with h21 | h12
  · have hv2_sm : ‖v.2‖ ≤ Real.sqrt (2 * r_min) := by rwa [min_eq_right h21] at hmin_le
    have hlip := pack.Ψ_lip hK0 hKK₀ k' v hv_in (v.1, 0)
      (by rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact hv1)
    have hv_sub : ‖v - (v.1, 0)‖ = ‖v.2‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, sub_zero, norm_zero, max_eq_right (norm_nonneg _)]
    rw [hv_sub] at hlip
    have hlip_bd : pack.L_fwd * ‖v.2‖ ≤ 1 / 64 := by nlinarith [pack.hLfwd_pos, hv2_sm, hr_ax]
    have hax_v : ‖psiChart K (pack.Φ_sym K) (pack.A_can K) k' (v.1, 0) -
        ((if k' = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim v.1).1, (sepLim v.1).2)‖ ≤ 1 / 64 := by
      rcases hk' with rfl | rfl
      · simpa [depIdx] using (hax 1 (Or.inl rfl) v.1 (mem_ball_zero_iff.mpr hv1)).1
      · simpa [depIdx, show (-1 : ℝ) ≠ 1 by norm_num] using (hax (-1) (Or.inr rfl) v.1 (mem_ball_zero_iff.mpr hv1)).1
    have hsep := hsep_bd v.1 hv1
    have ht1 := norm_add_le (psiChart K (pack.Φ_sym K) (pack.A_can K) k' v -
        psiChart K (pack.Φ_sym K) (pack.A_can K) k' (v.1, 0))
      (psiChart K (pack.Φ_sym K) (pack.A_can K) k' (v.1, 0) -
        (if k' = 1 then ((ω : ℂ), (0 : ℂ)) else (2 * (ω : ℂ), (0 : ℂ))))
    rw [sub_add_sub_cancel] at ht1
    have ht2 := norm_add_le (psiChart K (pack.Φ_sym K) (pack.A_can K) k' (v.1, 0) -
        ((if k' = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim v.1).1, (sepLim v.1).2)) (sepLim v.1)
    have heq2 : (psiChart K (pack.Φ_sym K) (pack.A_can K) k' (v.1, 0) -
        ((if k' = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim v.1).1, (sepLim v.1).2)) + sepLim v.1 =
        psiChart K (pack.Φ_sym K) (pack.A_can K) k' (v.1, 0) -
          (if k' = 1 then ((ω : ℂ), (0 : ℂ)) else (2 * (ω : ℂ), (0 : ℂ))) := by
      rcases hk' with rfl | rfl <;>
        (ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, ↓reduceIte,
          show (2 : Fin 3) ≠ 1 by decide] <;> ring)
    rw [heq2] at ht2; linarith
  · have hv1_sm : ‖v.1‖ ≤ Real.sqrt (2 * r_min) := by rwa [min_eq_left h12.le] at hmin_le
    have hlip := pack.Ψ_lip hK0 hKK₀ k' v hv_in (0, v.2)
      (by rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]; exact hv2)
    have hv_sub : ‖v - (0, v.2)‖ = ‖v.1‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, sub_zero, norm_zero, max_eq_left (norm_nonneg _)]
    rw [hv_sub] at hlip
    have hlip_bd : pack.L_fwd * ‖v.1‖ ≤ 1 / 64 := by nlinarith [pack.hLfwd_pos, hv1_sm, hr_ax]
    have hax_v : ‖psiChart K (pack.Φ_sym K) (pack.A_can K) k' (0, v.2) -
        ((if k' = 1 then (ω : ℂ) else 2 * (ω : ℂ)) - (sepLim v.2).1, (sepLim v.2).2)‖ ≤ 1 / 64 := by
      rcases hk' with rfl | rfl
      · simpa [arrIdx, show (-1 : ℝ) ≠ 1 by norm_num] using (hax (-1) (Or.inr rfl) v.2 (mem_ball_zero_iff.mpr hv2)).2
      · simpa [arrIdx] using (hax 1 (Or.inl rfl) v.2 (mem_ball_zero_iff.mpr hv2)).2
    have hsep := hsep_bd v.2 hv2
    have ht1 := norm_add_le (psiChart K (pack.Φ_sym K) (pack.A_can K) k' v -
        psiChart K (pack.Φ_sym K) (pack.A_can K) k' (0, v.2))
      (psiChart K (pack.Φ_sym K) (pack.A_can K) k' (0, v.2) -
        (if k' = 1 then ((ω : ℂ), (0 : ℂ)) else (2 * (ω : ℂ), (0 : ℂ))))
    rw [sub_add_sub_cancel] at ht1
    have ht2 := norm_add_le (psiChart K (pack.Φ_sym K) (pack.A_can K) k' (0, v.2) -
        ((if k' = 1 then (ω : ℂ) else 2 * (ω : ℂ)) - (sepLim v.2).1, (sepLim v.2).2))
      (-(sepLim v.2).1, (sepLim v.2).2)
    have heq2 : (psiChart K (pack.Φ_sym K) (pack.A_can K) k' (0, v.2) -
        ((if k' = 1 then (ω : ℂ) else 2 * (ω : ℂ)) - (sepLim v.2).1, (sepLim v.2).2)) +
        (-(sepLim v.2).1, (sepLim v.2).2) =
        psiChart K (pack.Φ_sym K) (pack.A_can K) k' (0, v.2) -
          (if k' = 1 then ((ω : ℂ), (0 : ℂ)) else (2 * (ω : ℂ), (0 : ℂ))) := by
      rcases hk' with rfl | rfl <;>
        (ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, ↓reduceIte,
          show (2 : Fin 3) ≠ 1 by decide] <;> ring)
    have hns : ‖(-(sepLim v.2).1, (sepLim v.2).2)‖ = ‖sepLim v.2‖ := by
      rw [Prod.norm_def, Prod.norm_def, norm_neg]
    rw [heq2, hns] at ht2; linarith

private lemma psiChart_loc_all {pack : SaddleChartsPack} {K r_min C_step : ℝ}
    (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀) (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (hstep_sm : aOfK K * (3 / 8) + C_step * K * aOfK K ≤ 1 / 16 ∧ aOfK K / 3 + C_step * K * aOfK K ≤ 1 / 16)
    (hstep_asymp : ∀ q Y : ℂ, |q.im| ≤ 0 → ‖Y‖ ≤ 1 →
      ‖(slowStep K (q, Y)).1 - (q + (ω : ℂ) + (aOfK K : ℂ) * Y)‖ ≤ C_step * K * aOfK K ∧
      ‖(slowStep K (q, Y)).2 - (Y + ((aOfK K : ℂ) / 3) * Complex.sin (3 * q))‖ ≤ C_step * K * aOfK K)
    (hax : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ u ∈ ball (0 : ℂ) (pack.ρ₂ / 2),
      ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u, 0) -
        (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2)‖ ≤ 1 / 64 ∧
      ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn) (0, u) -
        (((if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ)) - (sepLim u).1), (sepLim u).2)‖ ≤ 1 / 64)
    (hr_ax : pack.L_fwd * (2 * Real.sqrt (2 * r_min)) ≤ 1 / 32)
    (k' : Fin 3) {v : ℂ × ℂ} (hv_im : v.1.im = 0 ∧ v.2.im = 0)
    (hv_in : v ∈ ball (0 : ℂ × ℂ) (pack.ρ₂ / 4)) (hv_prod : |v.1.re * v.2.re| ≤ 2 * r_min) :
    ‖psiChart K (pack.Φ_sym K) (pack.A_can K) k' v - (((k'.val : ℝ) * ω : ℂ), (0 : ℂ))‖ ≤ 1 / 2 := by
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  have hvn : ‖v‖ < pack.ρ₂ / 4 := mem_ball_zero_iff.mp hv_in
  by_cases hk0 : k' = 0
  · subst hk0
    have hv_prod_c : v.1 * v.2 = ((v.1.re * v.2.re : ℝ) : ℂ) := by
      rw [show v.1 = (v.1.re : ℂ) from Complex.ext rfl hv_im.1,
        show v.2 = (v.2.re : ℂ) from Complex.ext rfl hv_im.2]; push_cast; rfl
    have hpr_RA : |v.1.re * v.2.re| < pack.RA := by
      have h1 : |v.1.re| < pack.ρ₂ / 4 := by
        have := (le_max_left ‖v.1‖ ‖v.2‖).trans_lt hvn
        rwa [show v.1 = (v.1.re : ℂ) from Complex.ext rfl hv_im.1, Complex.norm_real, Real.norm_eq_abs] at this
      have h2 : |v.2.re| < pack.ρ₂ / 4 := by
        have := (le_max_right ‖v.1‖ ‖v.2‖).trans_lt hvn
        rwa [show v.2 = (v.2.re : ℂ) from Complex.ext rfl hv_im.2, Complex.norm_real, Real.norm_eq_abs] at this
      rw [abs_mul]; nlinarith [pack.hρ₂, pack.hρ₂_sq, abs_nonneg v.1.re, abs_nonneg v.2.re]
    have hA_im : (pack.A_can K (v.1 * v.2)).im = 0 := by rw [hv_prod_c]; exact pack.A_real hK0 hKK₀ _ hpr_RA.le
    set Av : ℝ := (pack.A_can K (v.1 * v.2)).re
    have hA_eq : pack.A_can K (v.1 * v.2) = (Av : ℂ) := Complex.ext rfl hA_im
    have hA_bd : |Av - 1| ≤ 1 / 8 := by
      have h1 := pack.A_bd hK0 hKK₀ (v.1 * v.2) (by rw [mem_ball_zero_iff, hv_prod_c, Complex.norm_real, Real.norm_eq_abs]; exact hpr_RA)
      simpa [Av] using (Complex.abs_re_le_norm _).trans h1
    set h := Splitting.R01.hSaddle K
    set τ : ℝ := -(h / 3)
    set v_prev := sigmaCan τ (pack.A_can K) v
    have hexp_le : Real.exp ((h / 3) * Av) ≤ 2 := by
      have h1 : (h / 3) * Av ≤ 1 / 2 := by nlinarith [(abs_le.mp hA_bd).2, hh14, hh0]
      calc Real.exp ((h / 3) * Av) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h1
        _ ≤ 2 := by
          have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
          have hlt : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
          nlinarith [Real.exp_pos (1 / 2)]
    have hvp_im : v_prev.1.im = 0 ∧ v_prev.2.im = 0 := by
      dsimp [v_prev, sigmaCan]; rw [hA_eq, show v.1 = (v.1.re : ℂ) from Complex.ext rfl hv_im.1,
        show v.2 = (v.2.re : ℂ) from Complex.ext rfl hv_im.2]
      have hc1 : Complex.exp ((τ : ℂ) * (Av : ℂ)) = ((Real.exp (τ * Av) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
      have hc2 : Complex.exp (-((τ : ℂ) * (Av : ℂ))) = ((Real.exp (-(τ * Av)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      rw [hc1, hc2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_im]
      exact ⟨rfl, rfl⟩
    have hvp_in : v_prev ∈ ball (0 : ℂ × ℂ) (pack.ρ₂ / 2) := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      dsimp [v_prev, sigmaCan]; rw [hA_eq, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : ((τ : ℂ) * (Av : ℂ)).re = -(h / 3) * Av := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      have hre2 : (-((τ : ℂ) * (Av : ℂ))).re = (h / 3) * Av := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]; dsimp [τ]; ring
      rw [hre1, hre2]
      have hneg_le : Real.exp (-(h / 3) * Av) ≤ 2 :=
        (Real.exp_le_one_iff.mpr (by nlinarith [hh0, (abs_le.mp hA_bd).1])).trans (by norm_num)
      refine max_lt ?_ ?_
      · calc Real.exp (-(h / 3) * Av) * ‖v.1‖ ≤ 2 * ‖v.1‖ := mul_le_mul_of_nonneg_right hneg_le (norm_nonneg _)
          _ < 2 * (pack.ρ₂ / 4) := by nlinarith [(le_max_left _ _).trans_lt hvn]
          _ = pack.ρ₂ / 2 := by ring
      · calc Real.exp ((h / 3) * Av) * ‖v.2‖ ≤ 2 * ‖v.2‖ := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
          _ < 2 * (pack.ρ₂ / 4) := by nlinarith [(le_max_right _ _).trans_lt hvn]
          _ = pack.ρ₂ / 2 := by ring
    have hvp_prod : |v_prev.1.re * v_prev.2.re| ≤ 2 * r_min := by
      have hpr : v_prev.1 * v_prev.2 = v.1 * v.2 := by
        dsimp [v_prev, sigmaCan]
        have h1 : Complex.exp ((τ : ℂ) * pack.A_can K (v.1 * v.2)) * v.1 *
            (Complex.exp (-((τ : ℂ) * pack.A_can K (v.1 * v.2))) * v.2) =
            (Complex.exp ((τ : ℂ) * pack.A_can K (v.1 * v.2)) *
              Complex.exp (-((τ : ℂ) * pack.A_can K (v.1 * v.2)))) * (v.1 * v.2) := by ring
        rw [h1, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      have hre : v_prev.1.re * v_prev.2.re = v.1.re * v.2.re := by
        have := congrArg Complex.re hpr
        simpa [Complex.mul_re, hvp_im.1, hvp_im.2, hv_im.1, hv_im.2] using this
      rw [hre]; exact hv_prod
    have h2_loc := psiChart_loc_12 hK0 hKK₀ hax hr_ax (Or.inr rfl) hvp_im hvp_in hvp_prod
    set z2 := psiChart K (pack.Φ_sym K) (pack.A_can K) 2 v_prev
    have hz2_im : z2.1.im = 0 ∧ z2.2.im = 0 := by
      have h1 : ‖v_prev‖ < pack.ρ₂ := (mem_ball_zero_iff.mp hvp_in).trans (by linarith [pack.hρ₂])
      rw [Prod.norm_def] at h1
      dsimp [z2]
      rw [show v_prev = ((v_prev.1.re : ℂ), (v_prev.2.re : ℂ)) from Prod.ext (Complex.ext rfl hvp_im.1) (Complex.ext rfl hvp_im.2)]
      exact pack.Ψ_real hK0 hKK₀ 2 _ _
        ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt h1))
        ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt h1))
    have hz2_Y : ‖z2.2‖ ≤ 3 / 8 := by have := (le_max_right _ _).trans h2_loc; simpa using this
    have hstep := hstep_asymp z2.1 z2.2 (by rw [hz2_im.1, abs_zero]) (hz2_Y.trans (by norm_num))
    have h1step := (pack.Ψ_one_step hK0 hKK₀ v_prev (ball_subset_ball (by linarith [pack.hρ₂]) hvp_in)).2.2
    have hsc_inv : sigmaCan (h / 3) (pack.A_can K) v_prev = v := by
      dsimp [v_prev, τ]; rw [sigmaCan_add_local, add_neg_cancel]; unfold sigmaCan; simp
    rw [hsc_inv] at h1step
    set z0 := psiChart K (pack.Φ_sym K) (pack.A_can K) 0 v
    have hz0_eq : z0 = ((slowStep K z2).1 - 2 * (Real.pi : ℂ), (slowStep K z2).2) := by
      apply Prod.ext
      · have := congrArg Prod.fst h1step; dsimp only at this; linear_combination -this
      · exact (congrArg Prod.snd h1step).symm
    rw [Prod.norm_def]
    have h3w : ((2 : ℝ) * ω : ℂ) + (ω : ℂ) - 2 * (Real.pi : ℂ) = 0 := by
      unfold SmallParameterStandardMap.ω; push_cast; ring
    refine max_le ?_ ?_
    · change ‖z0.1 - (((0 : ℕ) : ℝ) * ω : ℂ)‖ ≤ 1 / 2
      simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, sub_zero, hz0_eq]
      have hrew : (slowStep K z2).1 - 2 * (Real.pi : ℂ) =
          ((slowStep K z2).1 - (z2.1 + (ω : ℂ) + (aOfK K : ℂ) * z2.2)) +
          (z2.1 - (((2 : ℝ) * ω : ℝ) : ℂ)) + (aOfK K : ℂ) * z2.2 := by
        push_cast at h3w ⊢; linear_combination h3w
      rw [hrew]
      have t1 := norm_add_le (((slowStep K z2).1 - (z2.1 + (ω : ℂ) + (aOfK K : ℂ) * z2.2)) +
        (z2.1 - (((2 : ℝ) * ω : ℝ) : ℂ))) ((aOfK K : ℂ) * z2.2)
      have t2 := norm_add_le ((slowStep K z2).1 - (z2.1 + (ω : ℂ) + (aOfK K : ℂ) * z2.2))
        (z2.1 - (((2 : ℝ) * ω : ℝ) : ℂ))
      have hq2 : ‖z2.1 - (((2 : ℝ) * ω : ℝ) : ℂ)‖ ≤ 3 / 8 := by
        have := (le_max_left _ _).trans h2_loc; simpa using this
      have haY : ‖(aOfK K : ℂ) * z2.2‖ ≤ aOfK K * (3 / 8) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (aOfK_pos hK0)]
        exact mul_le_mul_of_nonneg_left hz2_Y (aOfK_pos hK0).le
      linarith [hstep.1, hstep_sm.1]
    · change ‖z0.2 - 0‖ ≤ 1 / 2
      rw [sub_zero, hz0_eq]
      have hrew : (slowStep K z2).2 =
          ((slowStep K z2).2 - (z2.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z2.1))) +
          z2.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z2.1) := by ring
      rw [hrew]
      have t1 := norm_add_le (((slowStep K z2).2 - (z2.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z2.1))) + z2.2)
        (((aOfK K : ℂ) / 3) * Complex.sin (3 * z2.1))
      have t2 := norm_add_le ((slowStep K z2).2 - (z2.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z2.1))) z2.2
      have hsin : ‖((aOfK K : ℂ) / 3) * Complex.sin (3 * z2.1)‖ ≤ aOfK K / 3 := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (aOfK_pos hK0), Complex.norm_ofNat]
        have hs : ‖Complex.sin (3 * z2.1)‖ ≤ 1 := by
          rw [show 3 * z2.1 = ((3 * z2.1.re : ℝ) : ℂ) by apply Complex.ext <;> simp [hz2_im.1],
            ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_sin_le_one _
        nlinarith [aOfK_pos hK0]
      linarith [hstep.2, hstep_sm.2]
  · have hk12 : k' = 1 ∨ k' = 2 := by fin_cases k' <;> simp_all
    exact (psiChart_loc_12 hK0 hKK₀ hax hr_ax hk12 hv_im (ball_subset_ball (by linarith [pack.hρ₂]) hv_in) hv_prod).trans (by norm_num)

theorem psiChart_loc_and_eq_sectionEmb {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s)
    {K b_k r_min C_step : ℝ} (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (hK64 : K ≤ 1 / 64) (hKinv1 : |K| ≤ kMaxInv 1)
    (ha_small : 2 * aOfK K * (loc.R_s + 2) < 1)
    (hstep_sm : aOfK K * (3 / 8) + C_step * K * aOfK K ≤ 1 / 16 ∧ aOfK K / 3 + C_step * K * aOfK K ≤ 1 / 16)
    (hstep_asymp : ∀ q Y : ℂ, |q.im| ≤ 0 → ‖Y‖ ≤ 1 →
      ‖(slowStep K (q, Y)).1 - (q + (ω : ℂ) + (aOfK K : ℂ) * Y)‖ ≤ C_step * K * aOfK K ∧
      ‖(slowStep K (q, Y)).2 - (Y + ((aOfK K : ℂ) / 3) * Complex.sin (3 * q))‖ ≤ C_step * K * aOfK K)
    (hax : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ u ∈ ball (0 : ℂ) (pack.ρ₂ / 2),
      ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u, 0) -
        (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2)‖ ≤ 1 / 64 ∧
      ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn) (0, u) -
        (((if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ)) - (sepLim u).1), (sepLim u).2)‖ ≤ 1 / 64)
    (hr_rE : r_min ≤ loc.r_E)
    (hr_ax : pack.L_fwd * (2 * Real.sqrt (2 * r_min)) ≤ 1 / 32)
    (ht₀ : ∀ s : Bool, |symCrossingTime pack ρ₂_s loc K (sheetSign s)| < 1 / 4)
    (j : Fin 3) {u : ℂ × ℂ} (hu_im : u.1.im = 0 ∧ u.2.im = 0)
    (hu_in : u ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 32)))
    (hu_prod : |u.1.re * u.2.re| ≤ 2 * r_min)
    (i' : Bool) {x' w'' : ℝ} (hx' : x' ∈ Ico (0 : ℝ) 1) (hbw'' : |b_k * w''| < r_min)
    (heq : SmallParameterStandardMap.radianToTorus ((slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) j u)).1.re,
        (slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) j u)).2.re) =
      sectionEmb pack ρ₂_s loc K b_k i' (x', w'')) :
    let h := Splitting.R01.hSaddle K
    let sgn' := sheetSign i'
    let t' := symCrossingTime pack ρ₂_s loc K sgn' + h * (x' - 1 / 2)
    j = depIdx sgn' ∧ u = depUV (pack.A_can K) (pack.I_of_E K) sgn' loc.d ((t' : ℂ), ((b_k * w'' : ℝ) : ℂ)) := by
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  set sgn' := sheetSign i'
  have hsgn' : sgn' = 1 ∨ sgn' = -1 := by cases i' <;> simp [sgn', sheetSign]
  set t' : ℝ := symCrossingTime pack ρ₂_s loc K sgn' + Splitting.R01.hSaddle K * (x' - 1 / 2)
  have ht'_lt : |t'| < 1 / 2 := (abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_of_pos hh0]
    have : |x' - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx'.1, hx'.2]
    nlinarith [ht₀ i', hh14])
  have hbw'_rE : |b_k * w''| < loc.r_E := hbw''.trans_le hr_rE
  have hloc' := loc.hloc hK0 hKK' sgn' hsgn' ((t' : ℂ), ((b_k * w'' : ℝ) : ℂ))
    (by simpa using ht'_lt.trans (by norm_num)) (by simpa using hρ_pos)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbw'_rE)
  set u' := depUV (pack.A_can K) (pack.I_of_E K) sgn' loc.d ((t' : ℂ), ((b_k * w'' : ℝ) : ℂ))
  have hu'_im : u'.1.im = 0 ∧ u'.2.im = 0 := depUV_real_im pack hK0 hKK₀ (hbw'_rE.le.trans loc.hrE_le)
  have hu'_in : u' ∈ ball (0 : ℂ × ℂ) (pack.ρ₂ / 4) := ball_subset_ball (min_le_left _ _) hloc'.1
  have hu'_prod : |u'.1.re * u'.2.re| ≤ 2 * r_min := by
    have hs2 : sgn' ^ 2 = 1 := by rcases hsgn' with h | h <;> rw [h] <;> norm_num
    have hpr : u'.1 * u'.2 = pack.I_of_E K ((b_k * w'' : ℝ) : ℂ) :=
      depUV_prod_eq (pack.A_can K) (pack.I_of_E K) hs2 loc.hd_pos.ne' _
    have hI := (pack.I_inv hK0 hKK₀ ((b_k * w'' : ℝ) : ℂ)
      (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hbw'_rE, loc.hrE_le, pack.hRA]))).2.1
    rw [Complex.norm_real, Real.norm_eq_abs] at hI
    have hre : ‖u'.1 * u'.2‖ = |u'.1.re * u'.2.re| := by
      conv_lhs => rw [show u'.1 = (u'.1.re : ℂ) from Complex.ext rfl hu'_im.1,
        show u'.2 = (u'.2.re : ℂ) from Complex.ext rfl hu'_im.2]
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← hre, hpr]; linarith
  have hsec'_eq : sectionEmb pack ρ₂_s loc K b_k i' (x', w'') =
      SmallParameterStandardMap.radianToTorus ((slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn') u')).1.re,
        (slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn') u')).2.re) := by
    unfold sectionEmb sectionEmbRaw sectionEmbHoloUnshifted
    have hfl : ⌊x'⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx'.1, hx'.2⟩
    simp only [hbw'_rE, ↓reduceIte, hfl, Int.cast_zero, sub_zero]
    have hte : (symCrossingTime pack ρ₂_s loc K sgn' : ℂ) + (Splitting.R01.hSaddle K : ℂ) * ((x' : ℂ) - 1 / 2) = (t' : ℂ) := by
      dsimp [t']; push_cast; ring
    have hwe : (b_k : ℂ) * (w'' : ℂ) = ((b_k * w'' : ℝ) : ℂ) := by push_cast; rfl
    change SmallParameterStandardMap.radianToTorus ((slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn')
        (depUV (pack.A_can K) (pack.I_of_E K) sgn' loc.d ((symCrossingTime pack ρ₂_s loc K sgn' : ℂ) +
          (Splitting.R01.hSaddle K : ℂ) * ((x' : ℂ) - 1 / 2), (b_k : ℂ) * (w'' : ℂ))))).1.re, _) = _
    rw [hte, hwe]
  rw [hsec'_eq] at heq
  have hz1_loc := psiChart_loc_all hK0 hKK₀ hh14 hstep_sm hstep_asymp hax hr_ax j hu_im
    (ball_subset_ball (min_le_left _ _) hu_in) hu_prod
  have hz2_loc := psiChart_loc_all hK0 hKK₀ hh14 hstep_sm hstep_asymp hax hr_ax (depIdx sgn') hu'_im hu'_in hu'_prod
  have hz1_im : (psiChart K (pack.Φ_sym K) (pack.A_can K) j u).1.im = 0 ∧
      (psiChart K (pack.Φ_sym K) (pack.A_can K) j u).2.im = 0 := by
    have hn : ‖u‖ < pack.ρ₂ :=
      (mem_ball_zero_iff.mp (ball_subset_ball (min_le_left _ _) hu_in)).trans (by linarith [pack.hρ₂])
    rw [Prod.norm_def] at hn
    rw [show u = ((u.1.re : ℂ), (u.2.re : ℂ)) from Prod.ext (Complex.ext rfl hu_im.1) (Complex.ext rfl hu_im.2)]
    exact pack.Ψ_real hK0 hKK₀ j _ _
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hn))
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hn))
  have hz2_im : (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn') u').1.im = 0 ∧
      (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn') u').2.im = 0 := by
    have hn : ‖u'‖ < pack.ρ₂ := (mem_ball_zero_iff.mp hu'_in).trans (by linarith [pack.hρ₂])
    rw [Prod.norm_def] at hn
    rw [show u' = ((u'.1.re : ℂ), (u'.2.re : ℂ)) from Prod.ext (Complex.ext rfl hu'_im.1) (Complex.ext rfl hu'_im.2)]
    exact pack.Ψ_real hK0 hKK₀ (depIdx sgn') _ _
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hn))
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hn))
  have hz1_Y : ‖(psiChart K (pack.Φ_sym K) (pack.A_can K) j u).2‖ ≤ loc.R_s + 2 := by
    have h1 := (le_max_right _ _).trans hz1_loc
    have h2 : ‖(psiChart K (pack.Φ_sym K) (pack.A_can K) j u).2‖ ≤ 1 / 2 := by simpa using h1
    linarith [loc.hRs]
  have hz2_Y : ‖(psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn') u').2‖ ≤ loc.R_s + 2 := by
    have h1 := (le_max_right _ _).trans hz2_loc
    have h2 : ‖(psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn') u').2‖ ≤ 1 / 2 := by simpa using h1
    linarith [loc.hRs]
  obtain ⟨hY_eq, n₁, hq_eq⟩ := radianToTorus_slowToRad_eq_iff hK0 hK64 hKinv1 ha_small hz1_im hz2_im hz1_Y hz2_Y heq
  have hdiff_ω : |((j.val : ℝ) - ((depIdx sgn').val : ℝ) - 3 * (n₁ : ℝ)) * ω| ≤ 1 := by
    have hq1 : |(psiChart K (pack.Φ_sym K) (pack.A_can K) j u).1.re - (j.val : ℝ) * ω| ≤ 1 / 2 := by
      have := (Complex.abs_re_le_norm _).trans ((le_max_left _ _).trans hz1_loc); simpa using this
    have hq2 : |(psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn') u').1.re - ((depIdx sgn').val : ℝ) * ω| ≤ 1 / 2 := by
      have := (Complex.abs_re_le_norm _).trans ((le_max_left _ _).trans hz2_loc); simpa using this
    have h2pi3 : 2 * Real.pi = 3 * ω := by unfold SmallParameterStandardMap.ω; ring
    have hrew : ((j.val : ℝ) - ((depIdx sgn').val : ℝ) - 3 * (n₁ : ℝ)) * ω =
        ((psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn') u').1.re - ((depIdx sgn').val : ℝ) * ω) -
        ((psiChart K (pack.Φ_sym K) (pack.A_can K) j u).1.re - (j.val : ℝ) * ω) := by
      rw [hq_eq, h2pi3]; ring
    rw [hrew]
    exact (abs_sub _ _).trans (by linarith)
  have hint_zero : (j.val : ℤ) - ((depIdx sgn').val : ℤ) - 3 * n₁ = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ |((j.val : ℤ) - ((depIdx sgn').val : ℤ) - 3 * n₁ : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    have hω_gt : (2 : ℝ) < ω := by unfold SmallParameterStandardMap.ω; linarith [Real.pi_gt_three]
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < ω)] at hdiff_ω
    push_cast at hge1; nlinarith
  have hj_eq : j = depIdx sgn' := by
    ext; have := j.isLt; have := (depIdx sgn').isLt; omega
  have hn1_zero : n₁ = 0 := by omega
  subst hj_eq
  rw [hn1_zero, Int.cast_zero, zero_mul, add_zero] at hq_eq
  have hz_eq : psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn') u =
      psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn') u' :=
    Prod.ext (Complex.ext hq_eq (by rw [hz1_im.1, hz2_im.1])) hY_eq
  have hu_rinv : u ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) := ball_subset_ball (min_le_right _ _) hu_in
  have hu'_rinv : u' ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) :=
    ball_subset_ball ((min_le_right _ _).trans (by linarith [pack.hr_inv])) hloc'.1
  refine ⟨rfl, ?_⟩
  rcases hsgn' with hs1 | hs1
  · simp only [depIdx, hs1, ↓reduceIte] at hz_eq
    have hl1 := (pack.Ψinv_left hK0 hKK₀ u hu_rinv).1
    have hl2 := (pack.Ψinv_left hK0 hKK₀ u' hu'_rinv).1
    rw [← hl1, hz_eq, hl2]
  · simp only [depIdx, hs1, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hz_eq
    have hl1 := (pack.Ψinv_left hK0 hKK₀ u hu_rinv).2
    have hl2 := (pack.Ψinv_left hK0 hKK₀ u' hu'_rinv).2
    rw [← hl1, hz_eq, hl2]

lemma depUV_eq_imp_same_sheet_and_time {pack : SaddleChartsPack}
    {K d t₁ t₂ e₁ e₂ : ℝ} (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀) (hd0 : 0 < d)
    (he₁ : |e₁| ≤ pack.RA / 32)
    (i₁ i₂ : Bool)
    (heq : depUV (pack.A_can K) (pack.I_of_E K) (sheetSign i₁) d ((t₁ : ℂ), (e₁ : ℂ)) =
      depUV (pack.A_can K) (pack.I_of_E K) (sheetSign i₂) d ((t₂ : ℂ), (e₂ : ℂ))) :
    i₁ = i₂ ∧ t₁ = t₂ := by
  have hs1' : sheetSign i₁ ^ 2 = 1 := by cases i₁ <;> norm_num [sheetSign]
  have hs2' : sheetSign i₂ ^ 2 = 1 := by cases i₂ <;> norm_num [sheetSign]
  have hpr : pack.I_of_E K (e₁ : ℂ) = pack.I_of_E K (e₂ : ℂ) := by
    have h1 := depUV_prod_eq (pack.A_can K) (pack.I_of_E K) hs1' hd0.ne' ((t₁ : ℂ), (e₁ : ℂ))
    have h2 := depUV_prod_eq (pack.A_can K) (pack.I_of_E K) hs2' hd0.ne' ((t₂ : ℂ), (e₂ : ℂ))
    rw [← h1, heq, h2]
  have hI_in := (pack.I_inv hK0 hKK₀ (e₁ : ℂ) (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [pack.hRA]))).1
  have hI_im := pack.I_real hK0 hKK₀ e₁ (by linarith [pack.hRA])
  have hA_im : (pack.A_can K (pack.I_of_E K (e₁ : ℂ))).im = 0 := by
    rw [show pack.I_of_E K (e₁ : ℂ) = ((pack.I_of_E K (e₁ : ℂ)).re : ℂ) from Complex.ext rfl hI_im]
    exact pack.A_real hK0 hKK₀ _ ((Complex.abs_re_le_norm _).trans ((mem_closedBall_zero_iff.mp hI_in).trans (by linarith [pack.hRA])))
  set Ar : ℝ := (pack.A_can K (pack.I_of_E K (e₁ : ℂ))).re
  have hA_eq : pack.A_can K (pack.I_of_E K (e₁ : ℂ)) = (Ar : ℂ) := Complex.ext rfl hA_im
  have hA_pos : 0 < Ar := by
    have hbd := pack.A_bd hK0 hKK₀ _ (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hI_in).trans_lt (by linarith [pack.hRA])))
    have hre := (Complex.abs_re_le_norm _).trans hbd; rw [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_le.mp hre).1]
  have h1_re : sheetSign i₁ * d * Real.exp (t₁ * Ar) = sheetSign i₂ * d * Real.exp (t₂ * Ar) := by
    have hfst := congrArg (fun p : ℂ × ℂ => p.1.re) heq
    unfold depUV at hfst; dsimp only at hfst
    rw [← hpr, hA_eq] at hfst
    have hL : (sheetSign i₁ : ℂ) * (d : ℂ) * Complex.exp ((t₁ : ℂ) * (Ar : ℂ)) =
        ((sheetSign i₁ * d * Real.exp (t₁ * Ar) : ℝ) : ℂ) := by
      rw [show (t₁ : ℂ) * (Ar : ℂ) = ((t₁ * Ar : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
      push_cast; rfl
    have hR : (sheetSign i₂ : ℂ) * (d : ℂ) * Complex.exp ((t₂ : ℂ) * (Ar : ℂ)) =
        ((sheetSign i₂ * d * Real.exp (t₂ * Ar) : ℝ) : ℂ) := by
      rw [show (t₂ : ℂ) * (Ar : ℂ) = ((t₂ * Ar : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
      push_cast; rfl
    rw [hL, hR, Complex.ofReal_re, Complex.ofReal_re] at hfst; exact hfst
  have hi : i₁ = i₂ := by
    cases i₁ <;> cases i₂
    · rfl
    · simp only [sheetSign, Bool.false_eq_true, ↓reduceIte] at h1_re
      nlinarith [mul_pos hd0 (Real.exp_pos (t₁ * Ar)), mul_pos hd0 (Real.exp_pos (t₂ * Ar))]
    · simp only [sheetSign, Bool.false_eq_true, ↓reduceIte] at h1_re
      nlinarith [mul_pos hd0 (Real.exp_pos (t₁ * Ar)), mul_pos hd0 (Real.exp_pos (t₂ * Ar))]
    · rfl
  subst hi
  have hs_ne : sheetSign i₁ ≠ 0 := by cases i₁ <;> simp [sheetSign]
  have hexp : Real.exp (t₁ * Ar) = Real.exp (t₂ * Ar) :=
    mul_left_cancel₀ (mul_ne_zero hs_ne hd0.ne') h1_re
  exact ⟨rfl, mul_right_cancel₀ hA_pos.ne' (Real.exp_injective hexp)⟩

end SmallParameterStandardMap.ReturnGeom.R02
