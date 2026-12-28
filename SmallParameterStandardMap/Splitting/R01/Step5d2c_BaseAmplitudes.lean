module

public import SmallParameterStandardMap.Splitting.R01.Step5d2b_Jet2Taylor

@[expose] public section

/-!
# `R01` Stage 5d (Part 2c): Base Modified-Equation Amplitudes `A(U)` and `B(U)` in `Jet2Spec`

Defines `expSignF`, `expSignU`, `ampA`, `ampB` and proves:
1. `expSignF_and_U_jet2`: `Jet2Spec` of order `2 / 3` for `expSignF` and order `0` for `expSignU`
   with universal constants independent of `(R_u, a, b)` whenever `R_u * b ^ (-4 / 3) ≤ 1`.
2. `ampA_ampB_jet2`: `Jet2Spec` of order `2 / 3` for `ampA a` and `ampB a` with exact `±∞` endpoint
   limits `a^{2/3} e^{±i π / 3}`.
3. `ampA_ampB_symmetries`: odd-reflection swap `A(-t) = B(t)`, `B(-t) = A(t)` and real-line
   conjugation swap `conj (A(x)) = B(x)` whenever `u` is odd and real on `ℝ`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

noncomputable def expSignF (σ a : ℝ) (t : ℂ) : ℂ :=
  ((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * Complex.I * fStrip a t)

noncomputable def expSignU (σ : ℝ) (U : UJet) (t : ℂ) : ℂ :=
  Complex.exp ((σ : ℂ) * Complex.I * U.1 t)

noncomputable def ampA (a : ℝ) (U : UJet) (t : ℂ) : ℂ := expSignF 1 a t * expSignU 1 U t
noncomputable def ampB (a : ℝ) (U : UJet) (t : ℂ) : ℂ := expSignF (-1) a t * expSignU (-1) U t

noncomputable def endExp (σ a : ℝ) : ℂ :=
  ((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 3 : ℂ))

theorem expSignF_and_U_jet2 {σ a b R_u : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hRu : 0 ≤ R_u) (hsmall : R_u * b ^ (-(4 : ℝ) / 3) ≤ 1) :
    let C_F0 : ℝ := 16 * 1200 * (8 : ℝ) ^ 8
    Jet2Spec a b R_u ((2 : ℝ) / 3) C_F0 (endExp σ a) (endExp (-σ) a)
      (fun _ t => expSignF σ a t)
      (fun _ t => ((σ : ℂ) * Complex.I * phiStrip a t) * expSignF σ a t)
      (fun _ t => ((σ : ℂ) * Complex.I * (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t)) -
        (phiStrip a t) ^ 2) * expSignF σ a t) ∧
    Jet2Spec a b R_u 0 32 1 1 (expSignU σ)
      (fun U t => ((σ : ℂ) * Complex.I * U.2.1 t) * expSignU σ U t)
      (fun U t => ((σ : ℂ) * Complex.I * U.2.2 t - (U.2.1 t) ^ 2) * expSignU σ U t) := by
  intro C_F0
  have hσ_norm : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσI_sq : ((σ : ℂ) * Complex.I) ^ 2 = -1 := by
    rcases hσ with rfl | rfl <;> (push_cast; rw [mul_pow, Complex.I_sq]; ring)
  obtain ⟨hexp_b, hexp_lip, _⟩ := complex_exp_bounds_taylor3
  have h16_le : (16 : ℝ) ^ ((2 : ℝ) / 3) ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one 16)
  have hE_norm : ∀ z ∈ stripS a b, ‖expSignF σ a z‖ ≤ 16 * (rhoS a z) ^ (-(2 : ℝ) / 3) := fun z hz => by
    have hb0 := base_separatrix_strip_bounds ha hb hab hz
    have hr_pos := rhoS_pos ha hb hab hz
    rcases hσ with rfl | rfl
    · have h1 : ‖expSignF 1 a z‖ ≤ (16 : ℝ) ^ ((2 : ℝ) / 3) * (rhoS a z) ^ (-(2 : ℝ) / 3) := by
        simpa [expSignF] using hb0.1
      exact h1.trans (mul_le_mul_of_nonneg_right h16_le (Real.rpow_nonneg hr_pos.le _))
    · have h1 : ‖expSignF (-1) a z‖ ≤ (16 : ℝ) ^ ((2 : ℝ) / 3) * (rhoS a z) ^ (-(2 : ℝ) / 3) := by
        simpa [expSignF] using hb0.2.1
      exact h1.trans (mul_le_mul_of_nonneg_right h16_le (Real.rpow_nonneg hr_pos.le _))
  constructor
  · have hCF0_ge1 : 1 ≤ C_F0 := by dsimp [C_F0]; norm_num
    have hend_n : ∀ s : ℝ, ‖endExp s a‖ ≤ C_F0 * a ^ ((2 : ℝ) / 3) := fun s => by
      unfold endExp
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
        show (s : ℂ) * Complex.I * (Real.pi / 3 : ℂ) = ((s * (Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact le_mul_of_one_le_left (Real.rpow_nonneg ha.le _) hCF0_ge1
    have hf_c : ContinuousOn (fStrip a) (stripS a b) := fun z hz =>
      (hasDerivAt_fStrip (stripS_im_lt ha hb hz)).continuousAt.continuousWithinAt
    have hp_c : ContinuousOn (phiStrip a) (stripS a b) := fun z hz =>
      (hasDerivAt_phiStrip (stripS_im_lt ha hb hz)).1.continuousAt.continuousWithinAt
    have hE_c : ContinuousOn (expSignF σ a) (stripS a b) :=
      continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hf_c))
    refine ⟨by dsimp [C_F0]; positivity, hend_n σ, hend_n (-σ),
      fun {_} _ => ⟨hE_c, (continuousOn_const.mul hp_c).mul hE_c,
        ((continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_sin.comp_continuousOn
          (continuousOn_const.mul hf_c)))).sub (hp_c.pow 2)).mul hE_c⟩,
      fun {_} _ z hz_o => ?_, fun {_} _ t ht => ?_, fun {_} _ t ht hat => ?_,
      fun {_} _ t ht hat => ?_, fun {_ _ _} _ _ hM _ t ht => ?_⟩
    · have hz := (openStripS_props ha hab).2.2.2.2 hz_o
      have hw := stripS_im_lt ha hb hz
      have hdE : HasDerivAt (expSignF σ a) (((σ : ℂ) * Complex.I * phiStrip a z) * expSignF σ a z) z := by
        unfold expSignF
        exact ((((hasDerivAt_fStrip hw).const_mul ((σ : ℂ) * Complex.I)).cexp).const_mul _).congr_deriv (by ring)
      refine ⟨hdE, ?_⟩
      have hd1 := ((hasDerivAt_phiStrip hw).1.const_mul ((σ : ℂ) * Complex.I)).mul hdE
      refine hd1.congr_deriv ?_
      calc ((σ : ℂ) * Complex.I * (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a z))) * expSignF σ a z +
            ((σ : ℂ) * Complex.I * phiStrip a z) * (((σ : ℂ) * Complex.I * phiStrip a z) * expSignF σ a z)
          = ((σ : ℂ) * Complex.I * (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a z)) +
              ((σ : ℂ) * Complex.I) ^ 2 * (phiStrip a z) ^ 2) * expSignF σ a z := by ring
        _ = _ := by rw [hσI_sq]; ring
    · have hr_pos := rhoS_pos ha hb hab ht; have ht_nn := (tailL_pos ha.le t).le
      obtain ⟨_, _, hp_star, hp'_star, _⟩ := phiStrip_amplitude_and_deriv_bounds ha hb hab ht
      have hp_ub := (base_separatrix_strip_bounds ha hb hab ht).2.2
      have hE := hE_norm t ht
      refine ⟨(hE.trans_eq (by rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring])).trans
          (mul_le_mul_of_nonneg_right (by dsimp [C_F0]; norm_num) (Real.rpow_nonneg hr_pos.le _)),
        ?_, ?_⟩
      · rw [norm_mul, norm_mul, norm_mul, hσ_norm, Complex.norm_I, one_mul, one_mul]
        calc ‖phiStrip a t‖ * ‖expSignF σ a t‖
            ≤ ((36 * (8 : ℝ) ^ 8) * (rhoS a t)⁻¹ * tailL a t) * (16 * (rhoS a t) ^ (-(2 : ℝ) / 3)) :=
              mul_le_mul hp_star hE (norm_nonneg _) (by positivity)
          _ = (16 * 36 * (8 : ℝ) ^ 8) * ((rhoS a t) ^ (-1 : ℝ) * (rhoS a t) ^ (-(2 : ℝ) / 3)) * tailL a t := by
              rw [Real.rpow_neg_one]; ring
          _ = (16 * 36 * (8 : ℝ) ^ 8) * (rhoS a t) ^ (-((2 : ℝ) / 3 + 1)) * tailL a t := by
              rw [← Real.rpow_add hr_pos]; congr 2; norm_num
          _ ≤ C_F0 * (rhoS a t) ^ (-((2 : ℝ) / 3 + 1)) * tailL a t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C_F0]; norm_num)
                (Real.rpow_nonneg hr_pos.le _)) ht_nn
      · rw [norm_mul]
        have hsq : ‖(phiStrip a t) ^ 2‖ ≤ (216 * (8 : ℝ) ^ 8) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := by
          rw [norm_pow, sq]
          calc ‖phiStrip a t‖ * ‖phiStrip a t‖
              ≤ (6 * (rhoS a t)⁻¹) * ((36 * (8 : ℝ) ^ 8) * (rhoS a t)⁻¹ * tailL a t) :=
                mul_le_mul hp_ub hp_star (norm_nonneg _) (by positivity)
            _ = (216 * (8 : ℝ) ^ 8) * ((rhoS a t) ^ (-1 : ℝ) * (rhoS a t) ^ (-1 : ℝ)) * tailL a t := by
                rw [Real.rpow_neg_one]; ring
            _ = _ := by rw [← Real.rpow_add hr_pos]; congr 2; norm_num
        have hsum_d : ‖(σ : ℂ) * Complex.I * (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t)) -
            (phiStrip a t) ^ 2‖ ≤ (1200 * (8 : ℝ) ^ 8) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, hσ_norm, Complex.norm_I, one_mul, one_mul]
          exact (add_le_add hp'_star hsq).trans
            (by nlinarith [mul_nonneg (Real.rpow_nonneg hr_pos.le (-(2 : ℝ))) ht_nn])
        calc _ ≤ ((1200 * (8 : ℝ) ^ 8) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t) * (16 * (rhoS a t) ^ (-(2 : ℝ) / 3)) :=
              mul_le_mul hsum_d hE (norm_nonneg _) (by positivity)
          _ = C_F0 * ((rhoS a t) ^ (-(2 : ℝ)) * (rhoS a t) ^ (-(2 : ℝ) / 3)) * tailL a t := by
              dsimp [C_F0]; ring
          _ = C_F0 * (rhoS a t) ^ (-((2 : ℝ) / 3 + 2)) * tailL a t := by
              rw [← Real.rpow_add hr_pos]; congr 2; norm_num
    · unfold endExp
      have htre_pos : 0 < t.re := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hat) ha.le
      rcases lt_or_ge (a * t.re) 5 with hat5 | hat5
      · have htl : 1 ≤ (6 : ℝ) ^ 8 * tailL a t := by
          unfold tailL; rw [abs_of_pos htre_pos]
          have hp : (1 + a * t.re) ^ 8 ≤ (6 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
          exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith)
        have hrho_eq : (rhoS a t) ^ (-(2 : ℝ) / 3) = a ^ ((2 : ℝ) / 3) := by
          rw [rhoS_eq_one_div_of_ge_one ha hb ht (by rw [abs_of_pos htre_pos]; exact hat),
            one_div, Real.inv_rpow ha.le, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring,
            Real.rpow_neg ha.le, inv_inv]
        have h1 : ‖expSignF σ a t - (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) *
            Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 3 : ℂ)))‖ ≤ 17 * a ^ ((2 : ℝ) / 3) := by
          refine (norm_sub_le _ _).trans ?_
          have he2 : ‖(((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) *
              Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 3 : ℂ)))‖ = a ^ ((2 : ℝ) / 3) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
              show (σ : ℂ) * Complex.I * (Real.pi / 3 : ℂ) = ((σ * (Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          linarith [(hE_norm t ht).trans_eq (by rw [hrho_eq]), he2]
        calc _ ≤ (17 * a ^ ((2 : ℝ) / 3)) * ((6 : ℝ) ^ 8 * tailL a t) :=
              h1.trans (le_mul_of_one_le_right (by positivity) htl)
          _ = (17 * (6 : ℝ) ^ 8) * a ^ ((2 : ℝ) / 3) * tailL a t := by ring
          _ ≤ C_F0 * a ^ ((2 : ℝ) / 3) * tailL a t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C_F0]; norm_num)
                (Real.rpow_nonneg ha.le _)) (tailL_pos ha.le t).le
      · have hft := (fStrip_tail_bound ha hb ht (by rw [abs_of_pos htre_pos]; exact hat5)).1 htre_pos.le
        have he5 : 16 * Real.exp (-a * t.re) ≤ 1 := by
          have h2 : (32 : ℝ) ≤ Real.exp (a * t.re) := by
            have hp : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) 5
            rw [← Real.exp_natCast_mul, show (5 : ℕ) * (1 : ℝ) = 5 by norm_num] at hp
            exact (by norm_num : (32 : ℝ) ≤ 2 ^ 5).trans (hp.trans (Real.exp_le_exp.mpr hat5))
          rw [show -a * t.re = -(a * t.re) by ring, Real.exp_neg]
          have : (Real.exp (a * t.re))⁻¹ ≤ 1 / 32 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
          linarith
        have harg : ‖(σ : ℂ) * Complex.I * (fStrip a t - (Real.pi / 3 : ℂ))‖ ≤ 1 := by
          rw [norm_mul, norm_mul, hσ_norm, Complex.norm_I, one_mul, one_mul]; exact hft.trans he5
        have hfac : expSignF σ a t - (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) *
            Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 3 : ℂ))) =
            (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * Complex.I * (Real.pi / 3 : ℂ))) *
            (Complex.exp ((σ : ℂ) * Complex.I * (fStrip a t - (Real.pi / 3 : ℂ))) - 1) := by
          unfold expSignF; symm; rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]; congr 3; ring
        rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
          show (σ : ℂ) * Complex.I * (Real.pi / 3 : ℂ) = ((σ * (Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.exp_zero]
        have hl := hexp_lip (z₂ := 0) harg (by simp)
        simp only [sub_zero, norm_mul, hσ_norm, Complex.norm_I, one_mul] at hl
        have hexp_t : Real.exp (-a * t.re) ≤ (8 : ℝ) ^ 8 * tailL a t := by
          rw [show -a * t.re = -(a * |t.re|) by rw [abs_of_pos htre_pos]; ring]
          exact exp_neg_le_tail_eight (by positivity)
        calc a ^ ((2 : ℝ) / 3) * ‖Complex.exp ((σ : ℂ) * Complex.I * (fStrip a t - (Real.pi / 3 : ℂ))) - Complex.exp 0‖
            ≤ a ^ ((2 : ℝ) / 3) * (4 * (16 * Real.exp (-a * t.re))) :=
              mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hft (by norm_num)))
                (Real.rpow_nonneg ha.le _)
          _ ≤ a ^ ((2 : ℝ) / 3) * (64 * ((8 : ℝ) ^ 8 * tailL a t)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ha.le _)
          _ ≤ C_F0 * a ^ ((2 : ℝ) / 3) * tailL a t := by
              have : 64 * (8 : ℝ) ^ 8 ≤ C_F0 := by dsimp [C_F0]; norm_num
              calc _ = (64 * (8 : ℝ) ^ 8) * (a ^ ((2 : ℝ) / 3) * tailL a t) := by ring
                _ ≤ C_F0 * (a ^ ((2 : ℝ) / 3) * tailL a t) :=
                  mul_le_mul_of_nonneg_right this (mul_nonneg (Real.rpow_nonneg ha.le _) (tailL_pos ha.le t).le)
                _ = _ := by ring
    · unfold endExp
      have hnt_mem : -t ∈ stripS a b := by simpa [stripS] using ht
      have hnt_re : 1 ≤ a * (-t).re := by rw [Complex.neg_re]; linarith
      have hsym_E : ∀ z ∈ stripS a b, expSignF σ a z = expSignF (-σ) a (-z) := fun z hz => by
        unfold expSignF; rw [fStrip_neg (stripS_im_lt ha hb hz)]; congr 2; push_cast; ring
      rw [hsym_E t ht, ← show tailL a (-t) = tailL a t by unfold tailL; simp]
      set w := -t
      have hw_pos : 0 < w.re := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hnt_re) ha.le
      have hEw_norm : ‖expSignF (-σ) a w‖ ≤ 16 * a ^ ((2 : ℝ) / 3) := by
        have hb0 := base_separatrix_strip_bounds ha hb hab hnt_mem
        have hrho_eq : (rhoS a w) ^ (-(2 : ℝ) / 3) = a ^ ((2 : ℝ) / 3) := by
          rw [rhoS_eq_one_div_of_ge_one ha hb hnt_mem (by rw [abs_of_pos hw_pos]; exact hnt_re),
            one_div, Real.inv_rpow ha.le, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring,
            Real.rpow_neg ha.le, inv_inv]
        have hrw_pos := rhoS_pos ha hb hab hnt_mem
        rcases hσ with rfl | rfl
        · have h1 : ‖expSignF (-1) a w‖ ≤ (16 : ℝ) ^ ((2 : ℝ) / 3) * (rhoS a w) ^ (-(2 : ℝ) / 3) := by
            simpa [expSignF] using hb0.2.1
          exact (h1.trans (mul_le_mul_of_nonneg_right h16_le (Real.rpow_nonneg hrw_pos.le _))).trans_eq (by rw [hrho_eq])
        · have h1 : ‖expSignF (-( -1)) a w‖ ≤ (16 : ℝ) ^ ((2 : ℝ) / 3) * (rhoS a w) ^ (-(2 : ℝ) / 3) := by
            simpa [expSignF] using hb0.1
          exact (h1.trans (mul_le_mul_of_nonneg_right h16_le (Real.rpow_nonneg hrw_pos.le _))).trans_eq (by rw [hrho_eq])
      rcases lt_or_ge (a * w.re) 5 with haw5 | haw5
      · have htl : 1 ≤ (6 : ℝ) ^ 8 * tailL a w := by
          unfold tailL; rw [abs_of_pos hw_pos]
          have hp : (1 + a * w.re) ^ 8 ≤ (6 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
          exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith)
        have h1 : ‖expSignF (-σ) a w - (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) *
            Complex.exp (((-σ : ℝ) : ℂ) * Complex.I * (Real.pi / 3 : ℂ)))‖ ≤ 17 * a ^ ((2 : ℝ) / 3) := by
          refine (norm_sub_le _ _).trans ?_
          have he2 : ‖(((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) *
              Complex.exp (((-σ : ℝ) : ℂ) * Complex.I * (Real.pi / 3 : ℂ)))‖ = a ^ ((2 : ℝ) / 3) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
              show ((-σ : ℝ) : ℂ) * Complex.I * (Real.pi / 3 : ℂ) = (((-σ) * (Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          linarith
        calc _ ≤ (17 * a ^ ((2 : ℝ) / 3)) * ((6 : ℝ) ^ 8 * tailL a w) :=
              h1.trans (le_mul_of_one_le_right (by positivity) htl)
          _ = (17 * (6 : ℝ) ^ 8) * a ^ ((2 : ℝ) / 3) * tailL a w := by ring
          _ ≤ C_F0 * a ^ ((2 : ℝ) / 3) * tailL a w :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C_F0]; norm_num)
                (Real.rpow_nonneg ha.le _)) (tailL_pos ha.le w).le
      · have hft := (fStrip_tail_bound ha hb hnt_mem (by rw [abs_of_pos hw_pos]; exact haw5)).1 hw_pos.le
        have he5 : 16 * Real.exp (-a * w.re) ≤ 1 := by
          have h2 : (32 : ℝ) ≤ Real.exp (a * w.re) := by
            have hp : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) 5
            rw [← Real.exp_natCast_mul, show (5 : ℕ) * (1 : ℝ) = 5 by norm_num] at hp
            exact (by norm_num : (32 : ℝ) ≤ 2 ^ 5).trans (hp.trans (Real.exp_le_exp.mpr haw5))
          rw [show -a * w.re = -(a * w.re) by ring, Real.exp_neg]
          have : (Real.exp (a * w.re))⁻¹ ≤ 1 / 32 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
          linarith
        have hnσ_norm : ‖((-σ : ℝ) : ℂ)‖ = 1 := by rw [Complex.ofReal_neg, norm_neg, hσ_norm]
        have harg : ‖((-σ : ℝ) : ℂ) * Complex.I * (fStrip a w - (Real.pi / 3 : ℂ))‖ ≤ 1 := by
          rw [norm_mul, norm_mul, hnσ_norm, Complex.norm_I, one_mul, one_mul]; exact hft.trans he5
        have hfac : expSignF (-σ) a w - (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) *
            Complex.exp (((-σ : ℝ) : ℂ) * Complex.I * (Real.pi / 3 : ℂ))) =
            (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.exp (((-σ : ℝ) : ℂ) * Complex.I * (Real.pi / 3 : ℂ))) *
            (Complex.exp (((-σ : ℝ) : ℂ) * Complex.I * (fStrip a w - (Real.pi / 3 : ℂ))) - 1) := by
          unfold expSignF; symm; rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]; congr 3; ring
        rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
          show ((-σ : ℝ) : ℂ) * Complex.I * (Real.pi / 3 : ℂ) = (((-σ) * (Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.exp_zero]
        have hl := hexp_lip (z₂ := 0) harg (by simp)
        simp only [sub_zero, norm_mul, hnσ_norm, Complex.norm_I, one_mul] at hl
        have hexp_t : Real.exp (-a * w.re) ≤ (8 : ℝ) ^ 8 * tailL a w := by
          rw [show -a * w.re = -(a * |w.re|) by rw [abs_of_pos hw_pos]; ring]
          exact exp_neg_le_tail_eight (by positivity)
        have h64 : 64 * (8 : ℝ) ^ 8 ≤ C_F0 := by dsimp [C_F0]; norm_num
        calc a ^ ((2 : ℝ) / 3) * ‖Complex.exp (((-σ : ℝ) : ℂ) * Complex.I * (fStrip a w - (Real.pi / 3 : ℂ))) - Complex.exp 0‖
            ≤ a ^ ((2 : ℝ) / 3) * (64 * ((8 : ℝ) ^ 8 * tailL a w)) :=
              mul_le_mul_of_nonneg_left
                ((hl.trans (mul_le_mul_of_nonneg_left hft (by norm_num))).trans (by linarith))
                (Real.rpow_nonneg ha.le _)
          _ = (64 * (8 : ℝ) ^ 8) * (a ^ ((2 : ℝ) / 3) * tailL a w) := by ring
          _ ≤ C_F0 * (a ^ ((2 : ℝ) / 3) * tailL a w) :=
            mul_le_mul_of_nonneg_right h64 (mul_nonneg (Real.rpow_nonneg ha.le _) (tailL_pos ha.le w).le)
          _ = C_F0 * a ^ ((2 : ℝ) / 3) * tailL a w := by ring
    · have hr_pos := rhoS_pos ha hb hab ht; have ht_nn := (tailL_pos ha.le t).le
      have hCF0_nn : 0 ≤ C_F0 := by dsimp [C_F0]; positivity
      exact ⟨by rw [sub_self, norm_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg hCF0_nn hM) (Real.rpow_nonneg hr_pos.le _)) ht_nn,
        by rw [sub_self, norm_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg hCF0_nn hM) (Real.rpow_nonneg hr_pos.le _)) ht_nn,
        by rw [sub_self, norm_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg hCF0_nn hM) (Real.rpow_nonneg hr_pos.le _)) ht_nn⟩
  · have hu_gain : ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b,
        ‖U.1 t‖ ≤ tailL a t ∧ ‖U.1 t‖ ≤ 1 ∧
        ‖U.2.1 t‖ ≤ (rhoS a t) ^ (-1 : ℝ) * tailL a t ∧
        ‖U.2.2 t‖ ≤ (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := fun {U} hU t ht => by
      obtain ⟨b0, b1, b2⟩ := hU.2.2.2.2 t ht
      have ht1 := tailL_le_one ha.le t; have ht_nn := (tailL_pos ha.le t).le
      have hr_pos := rhoS_pos ha hb hab ht
      have g0 := rhoS_rpow_gain ha hb hab ht 0 (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [zero_add, neg_zero, Real.rpow_zero, mul_one, show -((4 : ℝ) / 3) = -(4 : ℝ) / 3 by ring] at g0
      have g1 := rhoS_rpow_gain ha hb hab ht 1 (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [show -(1 + (4 : ℝ) / 3) = -(7 : ℝ) / 3 by norm_num,
        show -((4 : ℝ) / 3) = -(4 : ℝ) / 3 by ring] at g1
      have g2 := rhoS_rpow_gain ha hb hab ht 2 (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [show -(2 + (4 : ℝ) / 3) = -(10 : ℝ) / 3 by norm_num,
        show -((4 : ℝ) / 3) = -(4 : ℝ) / 3 by ring] at g2
      have u0 : ‖U.1 t‖ ≤ tailL a t :=
        b0.trans ((mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left g0 hRu).trans hsmall) ht_nn).trans_eq (one_mul _))
      refine ⟨u0, u0.trans ht1,
        b1.trans ((mul_le_mul_of_nonneg_right (by
          calc R_u * (rhoS a t) ^ (-(7 : ℝ) / 3) ≤ (R_u * b ^ (-(4 : ℝ) / 3)) * (rhoS a t) ^ (-1 : ℝ) := by
                have := mul_le_mul_of_nonneg_left g1 hRu; linarith
            _ ≤ 1 * (rhoS a t) ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hr_pos.le _)
            _ = _ := one_mul _) ht_nn)),
        b2.trans ((mul_le_mul_of_nonneg_right (by
          calc R_u * (rhoS a t) ^ (-(10 : ℝ) / 3) ≤ (R_u * b ^ (-(4 : ℝ) / 3)) * (rhoS a t) ^ (-(2 : ℝ)) := by
                have := mul_le_mul_of_nonneg_left g2 hRu; linarith
            _ ≤ 1 * (rhoS a t) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hr_pos.le _)
            _ = _ := one_mul _) ht_nn))⟩
    have hargU : ∀ {V}, MemUBall a b R_u V → ∀ t ∈ stripS a b, ‖(σ : ℂ) * Complex.I * V.1 t‖ ≤ 1 :=
      fun hV t ht => by
        rw [norm_mul, norm_mul, hσ_norm, Complex.norm_I, one_mul, one_mul]
        exact (hu_gain hV t ht).2.1
    refine ⟨by norm_num, by rw [Real.rpow_zero, norm_one]; norm_num,
      by rw [Real.rpow_zero, norm_one]; norm_num,
      fun {U} hU => ⟨Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hU.1),
        (continuousOn_const.mul hU.2.1).mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hU.1)),
        ((continuousOn_const.mul hU.2.2.1).sub (hU.2.1.pow 2)).mul
          (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hU.1))⟩,
      fun {U} hU z hz => ?_, fun {U} hU t ht => ?_, fun {U} hU t ht _ => ?_,
      fun {U} hU t ht _ => ?_, fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
    · obtain ⟨du1, du2⟩ := hU.2.2.2.1 z hz
      have hdE : HasDerivAt (expSignU σ U) (((σ : ℂ) * Complex.I * U.2.1 z) * expSignU σ U z) z := by
        unfold expSignU; exact ((du1.const_mul ((σ : ℂ) * Complex.I)).cexp).congr_deriv (by ring)
      refine ⟨hdE, ((du2.const_mul ((σ : ℂ) * Complex.I)).mul hdE).congr_deriv ?_⟩
      calc ((σ : ℂ) * Complex.I * U.2.2 z) * expSignU σ U z +
            ((σ : ℂ) * Complex.I * U.2.1 z) * (((σ : ℂ) * Complex.I * U.2.1 z) * expSignU σ U z)
          = ((σ : ℂ) * Complex.I * U.2.2 z + ((σ : ℂ) * Complex.I) ^ 2 * (U.2.1 z) ^ 2) * expSignU σ U z := by ring
        _ = _ := by rw [hσI_sq]; ring
    · obtain ⟨_, _, hu', hu''⟩ := hu_gain hU t ht
      have hr_pos := rhoS_pos ha hb hab ht; have ht1 := tailL_le_one ha.le t; have ht_nn := (tailL_pos ha.le t).le
      have hE4 : ‖expSignU σ U t‖ ≤ 4 := hexp_b (hargU hU t ht)
      refine ⟨by rw [neg_zero, Real.rpow_zero]; linarith, ?_, ?_⟩
      · rw [zero_add, norm_mul, norm_mul, norm_mul, hσ_norm, Complex.norm_I, one_mul, one_mul]
        calc ‖U.2.1 t‖ * ‖expSignU σ U t‖ ≤ ((rhoS a t) ^ (-1 : ℝ) * tailL a t) * 4 :=
              mul_le_mul hu' hE4 (norm_nonneg _) (by positivity)
          _ ≤ 32 * (rhoS a t) ^ (-1 : ℝ) * tailL a t :=
              by nlinarith [mul_nonneg (Real.rpow_nonneg hr_pos.le (-1 : ℝ)) ht_nn]
      · rw [zero_add, norm_mul]
        have hsq : ‖(U.2.1 t) ^ 2‖ ≤ (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := by
          rw [norm_pow, sq]
          calc ‖U.2.1 t‖ * ‖U.2.1 t‖ ≤ ((rhoS a t) ^ (-1 : ℝ) * 1) * ((rhoS a t) ^ (-1 : ℝ) * tailL a t) :=
                mul_le_mul (hu'.trans (mul_le_mul_of_nonneg_left ht1 (Real.rpow_nonneg hr_pos.le _)))
                  hu' (norm_nonneg _) (by positivity)
            _ = (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := by
                rw [mul_one, ← mul_assoc, ← Real.rpow_add hr_pos]; congr 2; norm_num
        have hsum : ‖(σ : ℂ) * Complex.I * U.2.2 t - (U.2.1 t) ^ 2‖ ≤ 2 * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, hσ_norm, Complex.norm_I, one_mul, one_mul]
          linarith
        calc _ ≤ (2 * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t) * 4 := mul_le_mul hsum hE4 (norm_nonneg _) (by positivity)
          _ ≤ 32 * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t :=
              by nlinarith [mul_nonneg (Real.rpow_nonneg hr_pos.le (-(2 : ℝ))) ht_nn]
    · obtain ⟨hut, _, _, _⟩ := hu_gain hU t ht
      rw [Real.rpow_zero, mul_one, ← Complex.exp_zero]; unfold expSignU
      have hl := hexp_lip (z₂ := 0) (hargU hU t ht) (by simp)
      simp only [sub_zero, norm_mul, hσ_norm, Complex.norm_I, one_mul] at hl
      linarith [tailL_pos ha.le t]
    · obtain ⟨hut, _, _, _⟩ := hu_gain hU t ht
      rw [Real.rpow_zero, mul_one, ← Complex.exp_zero]; unfold expSignU
      have hl := hexp_lip (z₂ := 0) (hargU hU t ht) (by simp)
      simp only [sub_zero, norm_mul, hσ_norm, Complex.norm_I, one_mul] at hl
      linarith [tailL_pos ha.le t]
    · obtain ⟨_, _, h1', _⟩ := hu_gain hU₁ t ht
      obtain ⟨_, _, h2', h2''⟩ := hu_gain hU₂ t ht
      obtain ⟨d0, d1, d2⟩ := hD t ht
      have hr_pos := rhoS_pos ha hb hab ht; have ht1 := tailL_le_one ha.le t; have ht_nn := (tailL_pos ha.le t).le
      have hE1 : ‖expSignU σ U₁ t‖ ≤ 4 := hexp_b (hargU hU₁ t ht)
      have hEd : ‖expSignU σ U₁ t - expSignU σ U₂ t‖ ≤ (4 * M) * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t := by
        have hl := hexp_lip (hargU hU₁ t ht) (hargU hU₂ t ht)
        rw [show (σ : ℂ) * Complex.I * U₁.1 t - (σ : ℂ) * Complex.I * U₂.1 t =
          (σ : ℂ) * Complex.I * (U₁.1 t - U₂.1 t) by ring,
          norm_mul, norm_mul, hσ_norm, Complex.norm_I, one_mul, one_mul] at hl
        exact (hl.trans (mul_le_mul_of_nonneg_left d0 (by norm_num))).trans_eq (by ring)
      refine ⟨?_, ?_, ?_⟩
      · rw [zero_add, show -((4 : ℝ) / 3) = -(4 : ℝ) / 3 by ring]
        exact hEd.trans (by nlinarith [mul_nonneg hM (mul_nonneg (Real.rpow_nonneg hr_pos.le (-(4 : ℝ) / 3)) ht_nn)])
      · rw [zero_add, show -((7 : ℝ) / 3) = -(7 : ℝ) / 3 by ring,
          show ((σ : ℂ) * Complex.I * U₁.2.1 t) * expSignU σ U₁ t - ((σ : ℂ) * Complex.I * U₂.2.1 t) * expSignU σ U₂ t =
            (σ : ℂ) * Complex.I * ((U₁.2.1 t - U₂.2.1 t) * expSignU σ U₁ t + U₂.2.1 t * (expSignU σ U₁ t - expSignU σ U₂ t)) by ring,
          norm_mul, norm_mul, hσ_norm, Complex.norm_I, one_mul, one_mul]
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
        have p1 : ‖U₁.2.1 t - U₂.2.1 t‖ * ‖expSignU σ U₁ t‖ ≤ (4 * M) * (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t :=
          (mul_le_mul d1 hE1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have p2 : ‖U₂.2.1 t‖ * ‖expSignU σ U₁ t - expSignU σ U₂ t‖ ≤ (4 * M) * (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t := by
          calc _ ≤ ((rhoS a t) ^ (-1 : ℝ) * 1) * ((4 * M) * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t) :=
                mul_le_mul (h2'.trans (mul_le_mul_of_nonneg_left ht1 (by positivity))) hEd (norm_nonneg _) (by positivity)
            _ = _ := by rw [mul_one, show (-(7 : ℝ) / 3) = (-1 : ℝ) + (-(4 : ℝ) / 3) by norm_num, Real.rpow_add hr_pos]; ring
        exact (add_le_add p1 p2).trans
          (by nlinarith [mul_nonneg hM (mul_nonneg (Real.rpow_nonneg hr_pos.le (-(7 : ℝ) / 3)) ht_nn)])
      · rw [zero_add, show -((10 : ℝ) / 3) = -(10 : ℝ) / 3 by ring,
          show ((σ : ℂ) * Complex.I * U₁.2.2 t - (U₁.2.1 t) ^ 2) * expSignU σ U₁ t -
              ((σ : ℂ) * Complex.I * U₂.2.2 t - (U₂.2.1 t) ^ 2) * expSignU σ U₂ t =
            ((σ : ℂ) * Complex.I * (U₁.2.2 t - U₂.2.2 t) - (U₁.2.1 t - U₂.2.1 t) * (U₁.2.1 t + U₂.2.1 t)) * expSignU σ U₁ t +
            ((σ : ℂ) * Complex.I * U₂.2.2 t - (U₂.2.1 t) ^ 2) * (expSignU σ U₁ t - expSignU σ U₂ t) by ring]
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
        have hsum12 : ‖U₁.2.1 t + U₂.2.1 t‖ ≤ 2 * (rhoS a t) ^ (-1 : ℝ) :=
          (norm_add_le _ _).trans ((add_le_add
            (h1'.trans ((mul_le_mul_of_nonneg_left ht1 (by positivity)).trans_eq (mul_one _)))
            (h2'.trans ((mul_le_mul_of_nonneg_left ht1 (by positivity)).trans_eq (mul_one _)))).trans_eq (by ring))
        have p1 : ‖(σ : ℂ) * Complex.I * (U₁.2.2 t - U₂.2.2 t) - (U₁.2.1 t - U₂.2.1 t) * (U₁.2.1 t + U₂.2.1 t)‖ *
            ‖expSignU σ U₁ t‖ ≤ (12 * M) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t := by
          have hb_l : ‖(σ : ℂ) * Complex.I * (U₁.2.2 t - U₂.2.2 t) - (U₁.2.1 t - U₂.2.1 t) * (U₁.2.1 t + U₂.2.1 t)‖ ≤
              (3 * M) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_mul, hσ_norm, Complex.norm_I, one_mul, one_mul, norm_mul]
            have q1 : ‖U₁.2.1 t - U₂.2.1 t‖ * ‖U₁.2.1 t + U₂.2.1 t‖ ≤
                (2 * M) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t := by
              calc _ ≤ (M * (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t) * (2 * (rhoS a t) ^ (-1 : ℝ)) :=
                    mul_le_mul d1 hsum12 (norm_nonneg _) (by positivity)
                _ = _ := by rw [show (-(10 : ℝ) / 3) = (-(7 : ℝ) / 3) + (-1 : ℝ) by norm_num, Real.rpow_add hr_pos]; ring
            exact (add_le_add d2 q1).trans_eq (by ring)
          exact (mul_le_mul hb_l hE1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have p2 : ‖(σ : ℂ) * Complex.I * U₂.2.2 t - (U₂.2.1 t) ^ 2‖ * ‖expSignU σ U₁ t - expSignU σ U₂ t‖ ≤
            (8 * M) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t := by
          have hb_l : ‖(σ : ℂ) * Complex.I * U₂.2.2 t - (U₂.2.1 t) ^ 2‖ ≤ 2 * (rhoS a t) ^ (-(2 : ℝ)) := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_mul, hσ_norm, Complex.norm_I, one_mul, one_mul, norm_pow, sq]
            have s1 : ‖U₂.2.2 t‖ ≤ (rhoS a t) ^ (-(2 : ℝ)) :=
              h2''.trans ((mul_le_mul_of_nonneg_left ht1 (by positivity)).trans_eq (mul_one _))
            have s2 : ‖U₂.2.1 t‖ * ‖U₂.2.1 t‖ ≤ (rhoS a t) ^ (-(2 : ℝ)) := by
              have h1 := h2'.trans ((mul_le_mul_of_nonneg_left ht1 (by positivity)).trans_eq (mul_one _))
              exact (mul_le_mul h1 h1 (norm_nonneg _) (by positivity)).trans_eq
                (by rw [← Real.rpow_add hr_pos]; congr 1; norm_num)
            linarith
          calc _ ≤ (2 * (rhoS a t) ^ (-(2 : ℝ))) * ((4 * M) * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t) :=
                mul_le_mul hb_l hEd (norm_nonneg _) (by positivity)
            _ = _ := by rw [show (-(10 : ℝ) / 3) = (-(2 : ℝ)) + (-(4 : ℝ) / 3) by norm_num, Real.rpow_add hr_pos]; ring
        exact (add_le_add p1 p2).trans
          (by nlinarith [mul_nonneg hM (mul_nonneg (Real.rpow_nonneg hr_pos.le (-(10 : ℝ) / 3)) ht_nn)])

noncomputable def C_amp : ℝ := 8 * (16 * 1200 * (8 : ℝ) ^ 8) * 32

noncomputable def ampADeriv1 (a : ℝ) (U : UJet) (t : ℂ) : ℂ :=
  (Complex.I * (phiStrip a t + U.2.1 t)) * ampA a U t

noncomputable def ampBDeriv1 (a : ℝ) (U : UJet) (t : ℂ) : ℂ :=
  (-Complex.I * (phiStrip a t + U.2.1 t)) * ampB a U t

noncomputable def ampADeriv2 (a : ℝ) (U : UJet) (t : ℂ) : ℂ :=
  (Complex.I * (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t) + U.2.2 t) -
    (phiStrip a t + U.2.1 t) ^ 2) * ampA a U t

noncomputable def ampBDeriv2 (a : ℝ) (U : UJet) (t : ℂ) : ℂ :=
  (-Complex.I * (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t) + U.2.2 t) -
    (phiStrip a t + U.2.1 t) ^ 2) * ampB a U t

theorem ampA_ampB_jet2 {a b R_u : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hRu : 0 ≤ R_u) (hsmall : R_u * b ^ (-(4 : ℝ) / 3) ≤ 1) :
    Jet2Spec a b R_u ((2 : ℝ) / 3) C_amp (endExp 1 a) (endExp (-1) a)
      (ampA a) (ampADeriv1 a) (ampADeriv2 a) ∧
    Jet2Spec a b R_u ((2 : ℝ) / 3) C_amp (endExp (-1) a) (endExp 1 a)
      (ampB a) (ampBDeriv1 a) (ampBDeriv2 a) := by
  obtain ⟨hFp, hUp⟩ := expSignF_and_U_jet2 (Or.inl rfl) ha hb hab hRu hsmall
  obtain ⟨hFm, hUm⟩ := expSignF_and_U_jet2 (Or.inr rfl) ha hb hab hRu hsmall
  have hA := hFp.mul ha hb hab hUp
  have hB := hFm.mul ha hb hab hUm
  rw [add_zero, mul_one, mul_one] at hA hB
  rw [neg_neg] at hB
  have hAe1 : (fun U t => ((1 : ℝ) : ℂ) * Complex.I * phiStrip a t * expSignF 1 a t * expSignU 1 U t +
      expSignF 1 a t * (((1 : ℝ) : ℂ) * Complex.I * U.2.1 t * expSignU 1 U t)) = ampADeriv1 a := by
    ext U t; unfold ampADeriv1 ampA; push_cast; ring
  have hAe2 : (fun U t => (((1 : ℝ) : ℂ) * Complex.I * (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t)) -
        phiStrip a t ^ 2) * expSignF 1 a t * expSignU 1 U t +
      2 * (((1 : ℝ) : ℂ) * Complex.I * phiStrip a t * expSignF 1 a t) *
        (((1 : ℝ) : ℂ) * Complex.I * U.2.1 t * expSignU 1 U t) +
      expSignF 1 a t * ((((1 : ℝ) : ℂ) * Complex.I * U.2.2 t - U.2.1 t ^ 2) * expSignU 1 U t)) =
      ampADeriv2 a := by
    ext U t; unfold ampADeriv2 ampA
    simp only [Complex.ofReal_one]
    calc _ = (Complex.I * (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t) + U.2.2 t) +
        (-(phiStrip a t ^ 2) + 2 * Complex.I ^ 2 * phiStrip a t * U.2.1 t - U.2.1 t ^ 2)) *
        (expSignF 1 a t * expSignU 1 U t) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hBe1 : (fun U t => ((-1 : ℝ) : ℂ) * Complex.I * phiStrip a t * expSignF (-1) a t * expSignU (-1) U t +
      expSignF (-1) a t * (((-1 : ℝ) : ℂ) * Complex.I * U.2.1 t * expSignU (-1) U t)) = ampBDeriv1 a := by
    ext U t; unfold ampBDeriv1 ampB; push_cast; ring
  have hBe2 : (fun U t => (((-1 : ℝ) : ℂ) * Complex.I * (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t)) -
        phiStrip a t ^ 2) * expSignF (-1) a t * expSignU (-1) U t +
      2 * (((-1 : ℝ) : ℂ) * Complex.I * phiStrip a t * expSignF (-1) a t) *
        (((-1 : ℝ) : ℂ) * Complex.I * U.2.1 t * expSignU (-1) U t) +
      expSignF (-1) a t * ((((-1 : ℝ) : ℂ) * Complex.I * U.2.2 t - U.2.1 t ^ 2) * expSignU (-1) U t)) =
      ampBDeriv2 a := by
    ext U t; unfold ampBDeriv2 ampB
    simp only [Complex.ofReal_one, Complex.ofReal_neg]
    calc _ = (-Complex.I * (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t) + U.2.2 t) +
        (-(phiStrip a t ^ 2) + 2 * Complex.I ^ 2 * phiStrip a t * U.2.1 t - U.2.1 t ^ 2)) *
        (expSignF (-1) a t * expSignU (-1) U t) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hAe1, hAe2] at hA; rw [hBe1, hBe2] at hB
  exact ⟨hA, hB⟩

lemma ampA_ampB_symmetries {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) {U : UJet} :
    (∀ z ∈ stripS a b, U.1 (-z) = -U.1 z) →
    (∀ x : ℝ, starRingEnd ℂ (U.1 (x : ℂ)) = U.1 (x : ℂ)) →
    (∀ z ∈ stripS a b, ampA a U (-z) = ampB a U z ∧ ampB a U (-z) = ampA a U z) ∧
    (∀ x : ℝ, starRingEnd ℂ (ampA a U (x : ℂ)) = ampB a U (x : ℂ) ∧
      starRingEnd ℂ (ampB a U (x : ℂ)) = ampA a U (x : ℂ)) ∧
    (∀ x : ℝ, ∀ r : ZMod 3, ∀ v : ℂ,
      forcePair (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r v =
      -((2 * a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) *
        Complex.sin (phase3 r (fStrip a (x : ℂ) + U.1 (x : ℂ)) + v)) := by
  intro hodd hreal
  refine ⟨fun z hz => ?_, fun x => ?_, fun x r v => ?_⟩
  · have hw := stripS_im_lt ha hb hz
    constructor
    · unfold ampA ampB expSignF expSignU
      rw [fStrip_neg hw, hodd z hz]
      congr 1
      · congr 2; push_cast; ring
      · congr 1; push_cast; ring
    · unfold ampA ampB expSignF expSignU
      rw [fStrip_neg hw, hodd z hz]
      congr 1
      · congr 2; push_cast; ring
      · congr 1; push_cast; ring
  · have hf_re : starRingEnd ℂ (fStrip a (x : ℂ)) = fStrip a (x : ℂ) := by
      rw [fStrip_ofReal a x]; exact Complex.conj_ofReal _
    constructor
    · unfold ampA ampB expSignF expSignU
      rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, hf_re, hreal x]
      congr 1
      · congr 2; push_cast; ring
      · congr 1; push_cast; ring
    · unfold ampA ampB expSignF expSignU
      rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, hf_re, hreal x]
      congr 1
      · congr 2; push_cast; ring
      · congr 1; push_cast; ring
  · unfold ampA ampB expSignF expSignU
    have h1 : (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.exp (((1 : ℝ) : ℂ) * Complex.I * fStrip a (x : ℂ))) *
        Complex.exp (((1 : ℝ) : ℂ) * Complex.I * U.1 (x : ℂ)) =
        ((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.exp (Complex.I * (fStrip a (x : ℂ) + U.1 (x : ℂ))) := by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have h2 : (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.exp (((-1 : ℝ) : ℂ) * Complex.I * fStrip a (x : ℂ))) *
        Complex.exp (((-1 : ℝ) : ℂ) * Complex.I * U.1 (x : ℂ)) =
        ((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.exp (-Complex.I * (fStrip a (x : ℂ) + U.1 (x : ℂ))) := by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [h1, h2]
    have hK2 : (2 * a ^ ((2 : ℝ) / 3)) / 2 = a ^ ((2 : ℝ) / 3) := by ring
    have hsim := forcePair_eq_neg_mul_sin (2 * a ^ ((2 : ℝ) / 3))
      (fStrip a (x : ℂ) + U.1 (x : ℂ)) v r
    rwa [hK2] at hsim

end R01
end Splitting
end SmallParameterStandardMap
