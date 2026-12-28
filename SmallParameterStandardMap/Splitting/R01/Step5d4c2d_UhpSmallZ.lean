module

public import SmallParameterStandardMap.Splitting.R01.Step5d4c2c_UhpDerivAndSymm

@[expose] public section

/-!
# `R01` Stage 5d (Part 4c2d): Small-`Z` Expansions (`R01` L161–163)

For fixed `P : ModifiedKernelPack eps`, proves `uhp_small_Z_expansions`:
1. `mode3 (G0Sol P b s) 1 = zPowUhp b s + O_2`
2. `I * mode3 (v0Sol P b (u0Sol P b) s) 1 = (1/3) * (zPowUhp b s - (2 * eps / (3 * sqrt 3)) * zPowUhp b s / zLim b s) + O_2`
3. `mode3 (G0Sol P b s) 2 = I * zPowUhp b s * mode3 (v0Sol P b (u0Sol P b) s) 1 + O_{8/3}`
4. `mode3 (G0Sol P b s) 2 = (1/3) * (zPowUhp b s)^2 - (2 * eps / (9 * sqrt 3)) * (zPowUhp b s)^2 / zLim b s + O_{8/3}`
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology

private lemma mode3_eMode3_mul (c : ZMod 3 → ℂ) (l : ZMod 3) :
    mode3 (fun r => eMode3 r * c r) l = mode3 c (l - 1) := by
  dsimp [mode3]
  have h1 : ∀ r : ZMod 3, eMode3 (-(l * r)) * (eMode3 r * c r) = eMode3 (-((l - 1) * r)) * c r := fun r => by
    rw [← mul_assoc]; congr 1
    revert l r; refine zmod3_cases _ ?_ ?_ ?_ <;> refine zmod3_cases _ ?_ ?_ ?_ <;>
      simp only [eMode3_vals, mul_zero, zero_mul, neg_zero, one_mul, mul_one,
        show (0 - 1 : ZMod 3) = 2 by decide, show (1 - 1 : ZMod 3) = 0 by decide,
        show (2 - 1 : ZMod 3) = 1 by decide, show (-(1 : ZMod 3)) = 2 by decide,
        show (-(2 : ZMod 3)) = 1 by decide, show (2 * 2 : ZMod 3) = 1 by decide] <;>
      (ring_nf; try rw [Complex.I_sq]; try rw [show ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 by exact_mod_cast Real.sq_sqrt (by norm_num)]; ring)
  rw [h1 0, h1 1, h1 2]

theorem uhp_small_Z_expansions {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ b_2 C_Z : ℝ, 1025 ≤ b_2 ∧ 0 ≤ C_Z ∧ ∀ {b : ℝ}, b_2 ≤ b → ∀ s ∈ uhp,
      ‖mode3 (G0Sol P b s) 1 - zPowUhp b s‖ ≤ C_Z * (rho0 b s) ^ (-(2 : ℝ)) ∧
      ‖Complex.I * mode3 (v0Sol P b (u0Sol P b) s) 1 -
          (1 / 3 : ℂ) * (zPowUhp b s - (2 * (eps : ℂ) / (3 * ((Real.sqrt 3 : ℝ) : ℂ))) * zPowUhp b s / zLim b s)‖ ≤
        C_Z * (rho0 b s) ^ (-(2 : ℝ)) ∧
      ‖mode3 (G0Sol P b s) 2 - Complex.I * zPowUhp b s * mode3 (v0Sol P b (u0Sol P b) s) 1‖ ≤
        C_Z * (rho0 b s) ^ (-((8 : ℝ) / 3)) ∧
      ‖mode3 (G0Sol P b s) 2 -
          ((1 / 3 : ℂ) * (zPowUhp b s) ^ 2 -
            (2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * (zPowUhp b s) ^ 2 / zLim b s)‖ ≤
        C_Z * (rho0 b s) ^ (-((8 : ℝ) / 3)) := by
  obtain ⟨b_1, C_u, C_v, _, _, _, hb1_1025, hCu1, hCv1, _, _, _, hode⟩ := uhp_sol_ode_and_bounds P
  obtain ⟨C_K1_2, hCK1_2_nn, hK1_2⟩ := opK_uhp_val_bound (P.rapid_B 1) (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨C_K2_43, hCK2_43_nn, hK2_43⟩ := opK_uhp_val_bound (P.rapid_B 2) (by norm_num : (0 : ℝ) ≤ 4 / 3)
  obtain ⟨C_zt1, hCzt1_nn, hzt1⟩ := opK_zPowUhp_taylor2 (P.rapid_B 1)
  -- Choose b_2 large enough so ‖u0Sol‖ ≤ 1/2 and ‖v0Sol‖ ≤ 1/2 on uhp
  let b_2 : ℝ := max b_1 (max (2 * C_u + 1) ((2 * C_v) ^ (2 : ℕ) + 1))
  have hb2_ge : b_1 ≤ b_2 := le_max_left _ _
  have hb2_1025 : 1025 ≤ b_2 := hb1_1025.trans hb2_ge
  let C_1 : ℝ := 4 * (C_u + 64 * (C_u + C_v) ^ 2)
  let C_2 : ℝ := C_K1_2 * C_1 + C_zt1
  let C_G20 : ℝ := 4 * (4 * (C_u + C_v))
  let C_v2 : ℝ := C_K2_43 * C_G20
  let C_3 : ℝ := 4 * (C_v2 ^ 2 / 2 + 5 * C_v ^ 3 + 4 * C_u * (C_v + C_v2 ^ 2 / 2 + 5 * C_v ^ 3))
  let C_4 : ℝ := C_3 + 4 * C_2
  let C_Z : ℝ := max (max C_1 C_2) (max C_3 C_4)
  refine ⟨b_2, C_Z, hb2_1025, le_trans (by positivity) ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro b hb
  have hb1 : b_1 ≤ b := hb2_ge.trans hb
  have hb_ge1 : 1 ≤ b := by linarith
  have hsol := (hode hb1).2.2.2.2.2.2
  have hu_le_half : ∀ w ∈ uhp, ‖u0Sol P b w‖ ≤ 1 / 2 := fun w hw => by
    have h1 := (hsol w hw).2.2.1
    have hrb : b ≤ rho0 b w := (rho0_bounds_norm_zLim hb_ge1 hw).1
    have hCu_b : 2 * C_u + 1 ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
    have hb_ge : 2 * C_u ≤ rho0 b w ^ ((4 : ℝ) / 3) := by
      have h2 : 2 * C_u ≤ rho0 b w := by linarith
      exact h2.trans (by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ rho0 b w) (by norm_num : (1 : ℝ) ≤ 4 / 3))
    rw [show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring, Real.rpow_neg (by linarith)] at h1
    have hpos : 0 < rho0 b w ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : C_u * (rho0 b w ^ ((4 : ℝ) / 3))⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
    exact h1.trans h2
  have hv_le_half : ∀ w ∈ uhp, ∀ r : ZMod 3, ‖v0Sol P b (u0Sol P b) w r‖ ≤ 1 / 2 := fun w hw r => by
    have h1 := ((hsol w hw).2.2.2.2.2 r).2.2.2.2.1
    have hrb : b ≤ rho0 b w := (rho0_bounds_norm_zLim hb_ge1 hw).1
    have hCv_b : (2 * C_v) ^ (2 : ℕ) + 1 ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
    have hCv3 : (2 * C_v) ^ (3 : ℕ) ≤ rho0 b w ^ (2 : ℕ) := by
      have : (2 * C_v) ^ 2 ≤ rho0 b w := by linarith
      nlinarith [hCv1, pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * C_v) 2]
    have hb_ge : 2 * C_v ≤ rho0 b w ^ ((2 : ℝ) / 3) := by
      have hpos : 0 < rho0 b w := by linarith
      have h3 : (2 * C_v) ^ (3 : ℝ) ≤ (rho0 b w ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul hpos.le, show ((2 : ℝ) / 3) * 3 = (2 : ℝ) by norm_num]
        exact_mod_cast hCv3
      exact (Real.rpow_le_rpow_iff (by linarith) (by positivity) (by norm_num : (0 : ℝ) < 3)).mp h3
    rw [Real.rpow_neg (by linarith)] at h1
    have hpos : 0 < rho0 b w ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : C_v * (rho0 b w ^ ((2 : ℝ) / 3))⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
    exact h1.trans h2
  -- (1) mode3 (G0Sol P b w) 1 - zPowUhp b w = O_2
  have hG1 : ∀ w ∈ uhp, ‖mode3 (G0Sol P b w) 1 - zPowUhp b w‖ ≤ C_1 * (rho0 b w) ^ (-(2 : ℝ)) := fun w hw => by
    have hr_pos : 0 < rho0 b w := lt_of_lt_of_le zero_lt_one (hb_ge1.trans (rho0_bounds_norm_zLim hb_ge1 hw).1)
    have hr1 : 1 ≤ rho0 b w := hb_ge1.trans (rho0_bounds_norm_zLim hb_ge1 hw).1
    have hG1_eq : mode3 (G0Sol P b w) 1 = zPowUhp b w * avg3 (fun r => Complex.exp (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r))) := by
      unfold G0Sol gLim0
      have hsc : mode3 (fun r => eMode3 r * zPowUhp b w * Complex.exp (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r))) 1 =
          zPowUhp b w * mode3 (fun r => eMode3 r * Complex.exp (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r))) 1 := by
        dsimp [mode3]; ring
      rw [hsc, mode3_eMode3_mul, show (1 - 1 : ZMod 3) = 0 by decide, (mode3_synth3_identities eps _ 0).1]
    have havg_eq : avg3 (fun r => Complex.exp (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r))) - 1 =
        Complex.I * u0Sol P b w + avg3 (fun r => expRem2 (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r))) := by
      have havg_v := (hsol w hw).2.2.2.2.1
      unfold avg3 at havg_v ⊢; unfold expRem2
      have hv0 : v0Sol P b (u0Sol P b) w 0 + v0Sol P b (u0Sol P b) w 1 + v0Sol P b (u0Sol P b) w 2 = 0 := by
        simpa [div_eq_zero_iff] using havg_v
      linear_combination (Complex.I / 3) * hv0
    have hrem : ∀ r : ZMod 3, ‖expRem2 (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r))‖ ≤
        64 * (C_u + C_v) ^ 2 * (rho0 b w) ^ (-((4 : ℝ) / 3)) := fun r => by
      have harg_le3 : ‖Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r)‖ ≤ 3 := by
        rw [norm_mul, Complex.norm_I, one_mul]; exact (norm_add_le _ _).trans (by linarith [hu_le_half w hw, hv_le_half w hw r])
      have harg_23 : ‖Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r)‖ ≤ (C_u + C_v) * (rho0 b w) ^ (-((2 : ℝ) / 3)) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        have hu23 : ‖u0Sol P b w‖ ≤ C_u * (rho0 b w) ^ (-((2 : ℝ) / 3)) :=
          (hsol w hw).2.2.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by linarith))
        exact (norm_add_le _ _).trans (by linarith [((hsol w hw).2.2.2.2.2 r).2.2.2.2.1])
      calc ‖expRem2 (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r))‖
          ≤ 64 * ‖Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r)‖ ^ 2 := expRem2_bounds_and_lip.1 harg_le3
        _ ≤ 64 * ((C_u + C_v) * (rho0 b w) ^ (-((2 : ℝ) / 3))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) harg_23 2) (by norm_num)
        _ = 64 * (C_u + C_v) ^ 2 * ((rho0 b w) ^ (-((2 : ℝ) / 3)) * (rho0 b w) ^ (-((2 : ℝ) / 3))) := by ring
        _ = 64 * (C_u + C_v) ^ 2 * (rho0 b w) ^ (-((4 : ℝ) / 3)) := by rw [← Real.rpow_add hr_pos]; congr 2; norm_num
    rw [hG1_eq, show zPowUhp b w * avg3 _ - zPowUhp b w = zPowUhp b w * (avg3 _ - 1) by ring, havg_eq, norm_mul]
    have hsum_b : ‖Complex.I * u0Sol P b w + avg3 (fun r => expRem2 (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r)))‖ ≤
        (C_u + 64 * (C_u + C_v) ^ 2) * (rho0 b w) ^ (-((4 : ℝ) / 3)) := by
      have h1 : ‖Complex.I * u0Sol P b w‖ ≤ C_u * (rho0 b w) ^ (-((4 : ℝ) / 3)) := by
        rw [norm_mul, Complex.norm_I, one_mul, show -((4 : ℝ) / 3) = -(4 : ℝ) / 3 by ring]; exact (hsol w hw).2.2.1
      have h2 : ‖avg3 (fun r => expRem2 (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r)))‖ ≤
          64 * (C_u + C_v) ^ 2 * (rho0 b w) ^ (-((4 : ℝ) / 3)) := by
        unfold avg3; rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
        linarith [norm_add3_le (expRem2 (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w 0)))
          (expRem2 (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w 1)))
          (expRem2 (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w 2))), hrem 0, hrem 1, hrem 2]
      exact (norm_add_le _ _).trans (by linarith)
    calc ‖zPowUhp b w‖ * ‖Complex.I * u0Sol P b w + avg3 _‖
        ≤ (4 * (rho0 b w) ^ (-((2 : ℝ) / 3))) * ((C_u + 64 * (C_u + C_v) ^ 2) * (rho0 b w) ^ (-((4 : ℝ) / 3))) :=
          mul_le_mul ((zPowUhp_bounds_and_derivs hb_ge1).1 w hw) hsum_b (norm_nonneg _)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hr_pos.le _))
      _ = C_1 * ((rho0 b w) ^ (-((2 : ℝ) / 3)) * (rho0 b w) ^ (-((4 : ℝ) / 3))) := by dsimp [C_1]; ring
      _ = C_1 * (rho0 b w) ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hr_pos]; congr 2; norm_num
  -- (2) I * mode3 (v0Sol) 1 expansion = O_2
  have hv1 : ∀ w ∈ uhp, ‖Complex.I * mode3 (v0Sol P b (u0Sol P b) w) 1 -
      (1 / 3 : ℂ) * (zPowUhp b w - (2 * (eps : ℂ) / (3 * ((Real.sqrt 3 : ℝ) : ℂ))) * zPowUhp b w / zLim b w)‖ ≤
      C_2 * (rho0 b w) ^ (-(2 : ℝ)) := fun w hw => by
    have hr1 : 1 ≤ rho0 b w := hb_ge1.trans (rho0_bounds_norm_zLim hb_ge1 hw).1
    have hmv : Complex.I * mode3 (v0Sol P b (u0Sol P b) w) 1 = opK (P.K_B 1) (fun z => mode3 (G0Sol P b z) 1) w := by
      have hv_fun : v0Sol P b (u0Sol P b) w = -opB P (fun z r' => Complex.I * G0Sol P b z r') w := by
        ext r; exact ((hsol w hw).2.2.2.2.2 r).2.2.1
      rw [hv_fun, show mode3 (-opB P (fun z r' => Complex.I * G0Sol P b z r') w) 1 =
          -mode3 (opB P (fun z r' => Complex.I * G0Sol P b z r') w) 1 by unfold mode3; simp; ring,
        (opB_props P _).1 w 1]
      have hm_I : (fun z => mode3 (fun r' => Complex.I * G0Sol P b z r') 1) =
          (fun z => Complex.I * mode3 (G0Sol P b z) 1) := by ext z; unfold mode3; ring
      rw [hm_I]; unfold opK
      have h1 : (∫ τ : ℝ, P.K_B 1 τ * (Complex.I * mode3 (G0Sol P b (w - (τ : ℂ))) 1)) =
          Complex.I * ∫ τ : ℝ, P.K_B 1 τ * mode3 (G0Sol P b (w - (τ : ℂ))) 1 := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun τ => by ring)
      rw [h1]; calc Complex.I * -(Complex.I * ∫ τ : ℝ, P.K_B 1 τ * mode3 (G0Sol P b (w - (τ : ℂ))) 1)
          = -(Complex.I ^ 2) * ∫ τ : ℝ, P.K_B 1 τ * mode3 (G0Sol P b (w - (τ : ℂ))) 1 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    have hdiff_opK : opK (P.K_B 1) (fun z => mode3 (G0Sol P b z) 1) w - opK (P.K_B 1) (zPowUhp b) w =
        opK (P.K_B 1) (fun z => mode3 (G0Sol P b z) 1 - zPowUhp b z) w := by
      have hKn : Integrable (fun τ : ℝ => ‖P.K_B 1 τ‖) volume := by
        simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow (P.rapid_B 1) le_rfl
      have h_int1 : Integrable (fun τ : ℝ => P.K_B 1 τ * mode3 (G0Sol P b (w - (τ : ℂ))) 1) volume := by
        have hm_c : ContinuousOn (fun z => mode3 (G0Sol P b z) 1) uhp := by
          have hcG := (hode hb1).2.2.2.2.1; unfold mode3
          exact ((((continuousOn_const.mul (hcG 0)).add (continuousOn_const.mul (hcG 1))).add
            (continuousOn_const.mul (hcG 2))).div_const (3 : ℂ))
        refine (hKn.const_mul (4 + C_1)).mono'
          (((P.rapid_B 1).1.mul (hm_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
            fun τ => by simpa [uhp] using hw)).aestronglyMeasurable) (Eventually.of_forall fun τ => ?_)
        have hwt : w - (τ : ℂ) ∈ uhp := by simpa [uhp] using hw
        have hr1' : 1 ≤ rho0 b (w - (τ : ℂ)) := hb_ge1.trans (rho0_bounds_norm_zLim hb_ge1 hwt).1
        have h1 := (hG1 _ hwt).trans (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hr1' (by norm_num)))
        have h2 := ((zPowUhp_bounds_and_derivs hb_ge1).1 _ hwt).trans
          (mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos hr1' (by norm_num)))
        have h3 : ‖mode3 (G0Sol P b (w - (τ : ℂ))) 1‖ ≤ 4 + C_1 := by
          have := norm_add_le (mode3 (G0Sol P b (w - (τ : ℂ))) 1 - zPowUhp b (w - (τ : ℂ))) (zPowUhp b (w - (τ : ℂ)))
          rw [sub_add_cancel] at this; linarith
        rw [norm_mul, mul_comm (4 + C_1)]; exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      have h_int2 : Integrable (fun τ : ℝ => P.K_B 1 τ * zPowUhp b (w - (τ : ℂ))) volume := by
        have hzc : ContinuousOn (zPowUhp b) uhp := fun z hz => ((zPowUhp_bounds_and_derivs hb_ge1).2.1 z hz).continuousAt.continuousWithinAt
        refine (hKn.const_mul 4).mono'
          (((P.rapid_B 1).1.mul (hzc.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
            fun τ => by simpa [uhp] using hw)).aestronglyMeasurable) (Eventually.of_forall fun τ => ?_)
        have hwt : w - (τ : ℂ) ∈ uhp := by simpa [uhp] using hw
        have hr1' : 1 ≤ rho0 b (w - (τ : ℂ)) := hb_ge1.trans (rho0_bounds_norm_zLim hb_ge1 hwt).1
        rw [norm_mul, mul_comm 4]
        exact mul_le_mul_of_nonneg_left (((zPowUhp_bounds_and_derivs hb_ge1).1 _ hwt).trans
          (mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos hr1' (by norm_num)))) (norm_nonneg _)
      unfold opK; rw [← integral_sub h_int1 h_int2]
      exact integral_congr_ae (Eventually.of_forall fun τ => by ring)
    have htay := hzt1 hb_ge1 hw
    rw [P.int_K_B 1, P.moment1_K_B 1] at htay
    have hp1 : pCoeff (1 : ZMod 3) = (1 / 3 : ℂ) := by unfold pCoeff; simp
    have hq1 : qCoeff eps (1 : ZMod 3) = (Complex.I * (eps : ℂ)) / (3 * ((Real.sqrt 3 : ℝ) : ℂ)) := by
      unfold qCoeff; simp
    rw [hp1, hq1] at htay
    have htay_alg : (1 / 3 : ℂ) * zPowUhp b w +
        (Complex.I * (eps : ℂ)) / (3 * ((Real.sqrt 3 : ℝ) : ℂ)) * ((2 * Complex.I / 3) * zPowUhp b w / zLim b w) =
        (1 / 3 : ℂ) * (zPowUhp b w - (2 * (eps : ℂ) / (3 * ((Real.sqrt 3 : ℝ) : ℂ))) * zPowUhp b w / zLim b w) := by
      calc (1 / 3 : ℂ) * zPowUhp b w +
            (Complex.I * (eps : ℂ)) / (3 * ((Real.sqrt 3 : ℝ) : ℂ)) * ((2 * Complex.I / 3) * zPowUhp b w / zLim b w)
          = (1 / 3 : ℂ) * zPowUhp b w +
            Complex.I ^ 2 * ((2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * zPowUhp b w / zLim b w) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    have htay' : ‖opK (P.K_B 1) (zPowUhp b) w -
        (1 / 3 : ℂ) * (zPowUhp b w - (2 * (eps : ℂ) / (3 * ((Real.sqrt 3 : ℝ) : ℂ))) * zPowUhp b w / zLim b w)‖ ≤
        C_zt1 * (rho0 b w) ^ (-(2 : ℝ)) := by
      rw [← htay_alg, ← sub_sub]
      exact htay.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : -((8 : ℝ) / 3) ≤ -(2 : ℝ))) hCzt1_nn)
    have hrem_b := hK1_2 hb_ge1 (by positivity) hw hG1
    rw [hmv]
    calc ‖opK (P.K_B 1) (fun z => mode3 (G0Sol P b z) 1) w - _‖
        ≤ ‖opK (P.K_B 1) (fun z => mode3 (G0Sol P b z) 1) w - opK (P.K_B 1) (zPowUhp b) w‖ +
          ‖opK (P.K_B 1) (zPowUhp b) w - _‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (C_K1_2 * C_1) * (rho0 b w) ^ (-(2 : ℝ)) + C_zt1 * (rho0 b w) ^ (-(2 : ℝ)) := by
          rw [hdiff_opK]; linarith
      _ = C_2 * (rho0 b w) ^ (-(2 : ℝ)) := by dsimp [C_2]; ring
  -- (3) Preliminary mode3 (G0Sol) 2 = O_{4/3} -> mode3 (v0Sol) 2 = O_{4/3}
  have hG2_43 : ∀ w ∈ uhp, ‖mode3 (G0Sol P b w) 2‖ ≤ C_G20 * (rho0 b w) ^ (-((4 : ℝ) / 3)) := fun w hw => by
    have hr_pos : 0 < rho0 b w := lt_of_lt_of_le zero_lt_one (hb_ge1.trans (rho0_bounds_norm_zLim hb_ge1 hw).1)
    have hr1 : 1 ≤ rho0 b w := hb_ge1.trans (rho0_bounds_norm_zLim hb_ge1 hw).1
    have hG2_eq : mode3 (G0Sol P b w) 2 = zPowUhp b w *
        mode3 (fun r => Complex.exp (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r)) - 1) 1 := by
      unfold G0Sol gLim0
      have hsc : mode3 (fun r => eMode3 r * zPowUhp b w * Complex.exp (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r))) 2 =
          zPowUhp b w * mode3 (fun r => eMode3 r * Complex.exp (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r))) 2 := by
        dsimp [mode3]; ring
      rw [hsc, mode3_eMode3_mul, show (2 - 1 : ZMod 3) = 1 by decide]
      congr 1; obtain ⟨e0, e1, e2⟩ := eMode3_vals
      dsimp [mode3]; simp only [mul_zero, one_mul, mul_one, show (-(1 : ZMod 3)) = 2 by decide,
        show (-(2 : ZMod 3)) = 1 by decide, neg_zero, e0, e1, e2]; ring
    rw [hG2_eq, norm_mul]
    have hm1 : ‖mode3 (fun r => Complex.exp (Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r)) - 1) 1‖ ≤
        4 * (C_u + C_v) * (rho0 b w) ^ (-((2 : ℝ) / 3)) := by
      refine ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 1).trans
        ((pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr_pos.le _))).mpr fun r => ?_)
      have harg1 : ‖Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, one_mul]; exact (norm_add_le _ _).trans (by linarith [hu_le_half w hw, hv_le_half w hw r])
      have harg23 : ‖Complex.I * (u0Sol P b w + v0Sol P b (u0Sol P b) w r)‖ ≤ (C_u + C_v) * (rho0 b w) ^ (-((2 : ℝ) / 3)) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        have hu23 : ‖u0Sol P b w‖ ≤ C_u * (rho0 b w) ^ (-((2 : ℝ) / 3)) :=
          (hsol w hw).2.2.1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : -(4 : ℝ) / 3 ≤ -((2 : ℝ) / 3))) (by linarith))
        exact (norm_add_le _ _).trans (by linarith [((hsol w hw).2.2.2.2.2 r).2.2.2.2.1])
      have hdiff := complex_exp_bounds_taylor3.2.1 harg1 (by simp : ‖(0 : ℂ)‖ ≤ 1)
      rw [Complex.exp_zero, sub_zero] at hdiff
      exact (hdiff.trans (mul_le_mul_of_nonneg_left harg23 (by norm_num))).trans (by ring_nf; rfl)
    calc ‖zPowUhp b w‖ * ‖mode3 _ 1‖
        ≤ (4 * (rho0 b w) ^ (-((2 : ℝ) / 3))) * (4 * (C_u + C_v) * (rho0 b w) ^ (-((2 : ℝ) / 3))) :=
          mul_le_mul ((zPowUhp_bounds_and_derivs hb_ge1).1 w hw) hm1 (norm_nonneg _)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hr_pos.le _))
      _ = C_G20 * ((rho0 b w) ^ (-((2 : ℝ) / 3)) * (rho0 b w) ^ (-((2 : ℝ) / 3))) := by dsimp [C_G20]; ring
      _ = C_G20 * (rho0 b w) ^ (-((4 : ℝ) / 3)) := by rw [← Real.rpow_add hr_pos]; congr 2; norm_num
  have hv2_43 : ∀ w ∈ uhp, ‖mode3 (v0Sol P b (u0Sol P b) w) 2‖ ≤ C_v2 * (rho0 b w) ^ (-((4 : ℝ) / 3)) := fun w hw => by
    have hv_fun : v0Sol P b (u0Sol P b) w = -opB P (fun z r' => Complex.I * G0Sol P b z r') w := by
      ext r; exact ((hsol w hw).2.2.2.2.2 r).2.2.1
    rw [hv_fun, show mode3 (-opB P (fun z r' => Complex.I * G0Sol P b z r') w) 2 =
        -mode3 (opB P (fun z r' => Complex.I * G0Sol P b z r') w) 2 by unfold mode3; simp; ring,
      norm_neg, (opB_props P _).1 w 2]
    exact hK2_43 hb_ge1 (by positivity) hw fun z hz => by
      have hm_I : mode3 (fun r' => Complex.I * G0Sol P b z r') 2 = Complex.I * mode3 (G0Sol P b z) 2 := by
        unfold mode3; ring
      rw [hm_I, norm_mul, Complex.norm_I, one_mul]; exact hG2_43 z hz
  -- (4) Refined mode3 (G0Sol) 2 = I * zPowUhp * mode3 (v0Sol) 1 + O_{8/3}
  have hG2_ref : ∀ s ∈ uhp, ‖mode3 (G0Sol P b s) 2 - Complex.I * zPowUhp b s * mode3 (v0Sol P b (u0Sol P b) s) 1‖ ≤
      C_3 * (rho0 b s) ^ (-((8 : ℝ) / 3)) := fun s hs => by
    have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb_ge1.trans (rho0_bounds_norm_zLim hb_ge1 hs).1)
    have hr1 : 1 ≤ rho0 b s := hb_ge1.trans (rho0_bounds_norm_zLim hb_ge1 hs).1
    let v : ZMod 3 → ℂ := v0Sol P b (u0Sol P b) s
    let E_v : ZMod 3 → ℂ := fun r => Complex.exp (Complex.I * v r)
    have hG2_eq : mode3 (G0Sol P b s) 2 = zPowUhp b s * Complex.exp (Complex.I * u0Sol P b s) * mode3 E_v 1 := by
      unfold G0Sol gLim0
      have hsc : mode3 (fun r => eMode3 r * zPowUhp b s * Complex.exp (Complex.I * (u0Sol P b s + v r))) 2 =
          zPowUhp b s * Complex.exp (Complex.I * u0Sol P b s) * mode3 (fun r => eMode3 r * E_v r) 2 := by
        dsimp [mode3, E_v]
        simp only [mul_add, Complex.exp_add]; ring
      rw [hsc, mode3_eMode3_mul, show (2 - 1 : ZMod 3) = 1 by decide]
    have hEv_m1 : ‖mode3 E_v 1 - Complex.I * mode3 v 1‖ ≤ (C_v2 ^ 2 / 2 + 5 * C_v ^ 3) * (rho0 b s) ^ (-(2 : ℝ)) := by
      let rem3 : ZMod 3 → ℂ := fun r => E_v r - (1 + Complex.I * v r + (Complex.I * v r) ^ 2 / 2)
      have hm_sq : mode3 (fun r => (Complex.I * v r) ^ 2 / 2) 1 = -(mode3 v 2) ^ 2 / 2 := by
        let m1 : ℂ := mode3 v 1
        let m2 : ℂ := mode3 v 2
        have hv_syn : ∀ r, v r = m1 * eMode3 r + m2 * eMode3 (2 * r) := fun r => by
          have h0 : mode3 v 0 = 0 := by rw [(mode3_synth3_identities eps v 0).1]; exact (hsol s hs).2.2.2.2.1
          have hs_id := congrFun (mode3_synth3_identities eps v 0).2.1 r
          dsimp [synth3] at hs_id; rw [h0, mul_zero, zero_add] at hs_id
          simpa [m1, m2, one_mul, mul_comm] using hs_id.symm
        obtain ⟨e0, e1, e2⟩ := eMode3_vals
        have hsq : ∀ r, (Complex.I * v r) ^ 2 = -(m1 * eMode3 r + m2 * eMode3 (2 * r)) ^ 2 := fun r => by
          rw [hv_syn r, mul_pow, Complex.I_sq]; ring
        change (eMode3 (-(1 * 0)) * ((Complex.I * v 0) ^ 2 / 2) +
            eMode3 (-(1 * 1)) * ((Complex.I * v 1) ^ 2 / 2) +
            eMode3 (-(1 * 2)) * ((Complex.I * v 2) ^ 2 / 2)) / 3 = -m2 ^ 2 / 2
        rw [hsq 0, hsq 1, hsq 2]
        simp only [mul_zero, one_mul, mul_one, neg_zero, show (-(1 : ZMod 3)) = 2 by decide,
          show (-(2 : ZMod 3)) = 1 by decide, show (2 * 2 : ZMod 3) = 1 by decide, e0, e1, e2]
        have hrt3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
        ring_nf; simp only [Complex.I_sq, hrt3]; ring
      have hm_split : mode3 E_v 1 - Complex.I * mode3 v 1 = -(mode3 v 2) ^ 2 / 2 + mode3 rem3 1 := by
        rw [← hm_sq]; obtain ⟨e0, e1, e2⟩ := eMode3_vals
        dsimp [mode3, rem3]; simp only [mul_zero, one_mul, mul_one, neg_zero, show (-(1 : ZMod 3)) = 2 by decide,
          show (-(2 : ZMod 3)) = 1 by decide, e0, e1, e2]; ring
      rw [hm_split]
      have h1 : ‖-(mode3 v 2) ^ 2 / 2‖ ≤ (C_v2 ^ 2 / 2) * (rho0 b s) ^ (-(2 : ℝ)) := by
        rw [norm_div, norm_neg, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hv2_43 s hs) 2
        calc ‖mode3 v 2‖ ^ 2 / 2 ≤ (C_v2 * (rho0 b s) ^ (-((4 : ℝ) / 3))) ^ 2 / 2 := div_le_div_of_nonneg_right h2 (by norm_num)
          _ = (C_v2 ^ 2 / 2) * ((rho0 b s) ^ (-((4 : ℝ) / 3)) * (rho0 b s) ^ (-((4 : ℝ) / 3))) := by ring
          _ = (C_v2 ^ 2 / 2) * (rho0 b s) ^ (-((8 : ℝ) / 3)) := by rw [← Real.rpow_add hr_pos]; congr 2; norm_num
          _ ≤ (C_v2 ^ 2 / 2) * (rho0 b s) ^ (-(2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by positivity)
      have h2 : ‖mode3 rem3 1‖ ≤ 5 * C_v ^ 3 * (rho0 b s) ^ (-(2 : ℝ)) := by
        refine ((mode3_synth3_identities eps rem3 0).2.2.2.2.2.1 1).trans
          ((pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr_pos.le _))).mpr fun r => ?_)
        have hv1_r : ‖Complex.I * v r‖ ≤ 1 := by rw [norm_mul, Complex.norm_I, one_mul]; linarith [hv_le_half s hs r]
        have hv23_r : ‖Complex.I * v r‖ ≤ C_v * (rho0 b s) ^ (-((2 : ℝ) / 3)) := by
          rw [norm_mul, Complex.norm_I, one_mul]; exact ((hsol s hs).2.2.2.2.2 r).2.2.2.2.1
        have hrem_b : ‖rem3 r‖ ≤ 5 * ‖Complex.I * v r‖ ^ 3 := by
          have ht3 := complex_exp_bounds_taylor3.2.2 hv1_r
          have hsp : rem3 r = (Complex.exp (Complex.I * v r) - (1 + Complex.I * v r + (Complex.I * v r) ^ 2 / 2 +
              (Complex.I * v r) ^ 3 / 6)) + (Complex.I * v r) ^ 3 / 6 := by dsimp [rem3, E_v]; ring
          rw [hsp]
          have hpow4 : ‖Complex.I * v r‖ ^ 4 ≤ ‖Complex.I * v r‖ ^ 3 := by
            rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) 3) hv1_r
          have h3 : ‖(Complex.I * v r) ^ 3 / 6‖ ≤ ‖Complex.I * v r‖ ^ 3 := by
            rw [norm_div, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num]; linarith [pow_nonneg (norm_nonneg (Complex.I * v r)) 3]
          exact (norm_add_le _ _).trans (by linarith)
        calc ‖rem3 r‖ ≤ 5 * ‖Complex.I * v r‖ ^ 3 := hrem_b
          _ ≤ 5 * (C_v * (rho0 b s) ^ (-((2 : ℝ) / 3))) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv23_r 3) (by norm_num)
          _ = 5 * C_v ^ 3 * ((rho0 b s) ^ (-((2 : ℝ) / 3))) ^ (3 : ℕ) := by ring
          _ = 5 * C_v ^ 3 * (rho0 b s) ^ (-(2 : ℝ)) := by
              rw [← Real.rpow_natCast ((rho0 b s) ^ (-((2 : ℝ) / 3))) 3, ← Real.rpow_mul hr_pos.le]; congr 2; norm_num
      exact (norm_add_le _ _).trans (by linarith)
    have hexp_u : ‖Complex.exp (Complex.I * u0Sol P b s) - 1‖ ≤ 4 * C_u * (rho0 b s) ^ (-((4 : ℝ) / 3)) := by
      have hu1 : ‖Complex.I * u0Sol P b s‖ ≤ 1 := by rw [norm_mul, Complex.norm_I, one_mul]; linarith [hu_le_half s hs]
      have hu43 : ‖Complex.I * u0Sol P b s‖ ≤ C_u * (rho0 b s) ^ (-((4 : ℝ) / 3)) := by
        rw [norm_mul, Complex.norm_I, one_mul, show -((4 : ℝ) / 3) = -(4 : ℝ) / 3 by ring]; exact (hsol s hs).2.2.1
      have hdiff := complex_exp_bounds_taylor3.2.1 hu1 (by simp : ‖(0 : ℂ)‖ ≤ 1)
      rw [Complex.exp_zero, sub_zero] at hdiff
      exact (hdiff.trans (mul_le_mul_of_nonneg_left hu43 (by norm_num))).trans (by ring_nf; rfl)
    have hEv_b : ‖mode3 E_v 1‖ ≤ (C_v + C_v2 ^ 2 / 2 + 5 * C_v ^ 3) * (rho0 b s) ^ (-((2 : ℝ) / 3)) := by
      have hv1_23 : ‖Complex.I * mode3 v 1‖ ≤ C_v * (rho0 b s) ^ (-((2 : ℝ) / 3)) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact ((mode3_synth3_identities eps v 0).2.2.2.2.2.1 1).trans
          ((pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr_pos.le _))).mpr
            fun r => ((hsol s hs).2.2.2.2.2 r).2.2.2.2.1)
      have h1 : ‖mode3 E_v 1 - Complex.I * mode3 v 1‖ ≤ (C_v2 ^ 2 / 2 + 5 * C_v ^ 3) * (rho0 b s) ^ (-((2 : ℝ) / 3)) :=
        hEv_m1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : -(2 : ℝ) ≤ -((2 : ℝ) / 3))) (by positivity))
      have h2 := norm_add_le (mode3 E_v 1 - Complex.I * mode3 v 1) (Complex.I * mode3 v 1)
      rw [sub_add_cancel] at h2; linarith
    rw [hG2_eq, show zPowUhp b s * Complex.exp (Complex.I * u0Sol P b s) * mode3 E_v 1 - Complex.I * zPowUhp b s * mode3 v 1 =
        zPowUhp b s * ((mode3 E_v 1 - Complex.I * mode3 v 1) + (Complex.exp (Complex.I * u0Sol P b s) - 1) * mode3 E_v 1) by ring,
      norm_mul]
    have hprod_b : ‖(Complex.exp (Complex.I * u0Sol P b s) - 1) * mode3 E_v 1‖ ≤
        (4 * C_u * (C_v + C_v2 ^ 2 / 2 + 5 * C_v ^ 3)) * (rho0 b s) ^ (-(2 : ℝ)) := by
      rw [norm_mul]
      calc ‖Complex.exp (Complex.I * u0Sol P b s) - 1‖ * ‖mode3 E_v 1‖
          ≤ (4 * C_u * (rho0 b s) ^ (-((4 : ℝ) / 3))) * ((C_v + C_v2 ^ 2 / 2 + 5 * C_v ^ 3) * (rho0 b s) ^ (-((2 : ℝ) / 3))) :=
            mul_le_mul hexp_u hEv_b (norm_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg hr_pos.le _))
        _ = (4 * C_u * (C_v + C_v2 ^ 2 / 2 + 5 * C_v ^ 3)) * ((rho0 b s) ^ (-((4 : ℝ) / 3)) * (rho0 b s) ^ (-((2 : ℝ) / 3))) := by ring
        _ = (4 * C_u * (C_v + C_v2 ^ 2 / 2 + 5 * C_v ^ 3)) * (rho0 b s) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_add hr_pos]; congr 2; norm_num
    calc ‖zPowUhp b s‖ * ‖(mode3 E_v 1 - Complex.I * mode3 v 1) + (Complex.exp (Complex.I * u0Sol P b s) - 1) * mode3 E_v 1‖
        ≤ (4 * (rho0 b s) ^ (-((2 : ℝ) / 3))) *
            ((C_v2 ^ 2 / 2 + 5 * C_v ^ 3 + 4 * C_u * (C_v + C_v2 ^ 2 / 2 + 5 * C_v ^ 3)) * (rho0 b s) ^ (-(2 : ℝ))) :=
          mul_le_mul ((zPowUhp_bounds_and_derivs hb_ge1).1 s hs) ((norm_add_le _ _).trans (by linarith))
            (norm_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg hr_pos.le _))
      _ = C_3 * ((rho0 b s) ^ (-((2 : ℝ) / 3)) * (rho0 b s) ^ (-(2 : ℝ))) := by dsimp [C_3]; ring
      _ = C_3 * (rho0 b s) ^ (-((8 : ℝ) / 3)) := by rw [← Real.rpow_add hr_pos]; congr 2; norm_num
  -- (5) Final explicit mode3 (G0Sol) 2 expansion
  intro s hs
  have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb_ge1.trans (rho0_bounds_norm_zLim hb_ge1 hs).1)
  have hG2_exp : ‖mode3 (G0Sol P b s) 2 - ((1 / 3 : ℂ) * (zPowUhp b s) ^ 2 -
      (2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * (zPowUhp b s) ^ 2 / zLim b s)‖ ≤
      C_4 * (rho0 b s) ^ (-((8 : ℝ) / 3)) := by
    have hsplit : mode3 (G0Sol P b s) 2 - ((1 / 3 : ℂ) * (zPowUhp b s) ^ 2 -
          (2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * (zPowUhp b s) ^ 2 / zLim b s) =
        (mode3 (G0Sol P b s) 2 - Complex.I * zPowUhp b s * mode3 (v0Sol P b (u0Sol P b) s) 1) +
        zPowUhp b s * (Complex.I * mode3 (v0Sol P b (u0Sol P b) s) 1 -
          (1 / 3 : ℂ) * (zPowUhp b s - (2 * (eps : ℂ) / (3 * ((Real.sqrt 3 : ℝ) : ℂ))) * zPowUhp b s / zLim b s)) := by ring
    rw [hsplit]
    have h2 : ‖zPowUhp b s * (Complex.I * mode3 (v0Sol P b (u0Sol P b) s) 1 -
        (1 / 3 : ℂ) * (zPowUhp b s - (2 * (eps : ℂ) / (3 * ((Real.sqrt 3 : ℝ) : ℂ))) * zPowUhp b s / zLim b s))‖ ≤
        (4 * C_2) * (rho0 b s) ^ (-((8 : ℝ) / 3)) := by
      rw [norm_mul]
      calc ‖zPowUhp b s‖ * ‖_‖
          ≤ (4 * (rho0 b s) ^ (-((2 : ℝ) / 3))) * (C_2 * (rho0 b s) ^ (-(2 : ℝ))) :=
            mul_le_mul ((zPowUhp_bounds_and_derivs hb_ge1).1 s hs) (hv1 s hs) (norm_nonneg _)
              (mul_nonneg (by norm_num) (Real.rpow_nonneg hr_pos.le _))
        _ = (4 * C_2) * ((rho0 b s) ^ (-((2 : ℝ) / 3)) * (rho0 b s) ^ (-(2 : ℝ))) := by ring
        _ = (4 * C_2) * (rho0 b s) ^ (-((8 : ℝ) / 3)) := by rw [← Real.rpow_add hr_pos]; congr 2; norm_num
    exact (norm_add_le _ _).trans (by dsimp [C_4]; linarith [hG2_ref s hs])
  refine ⟨(hG1 s hs).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (Real.rpow_nonneg hr_pos.le _)),
    (hv1 s hs).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (Real.rpow_nonneg hr_pos.le _)),
    (hG2_ref s hs).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hr_pos.le _)),
    hG2_exp.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hr_pos.le _))⟩

end R01
end Splitting
end SmallParameterStandardMap
