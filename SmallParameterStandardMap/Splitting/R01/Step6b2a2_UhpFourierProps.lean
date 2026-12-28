module

public import SmallParameterStandardMap.Splitting.R01.Step6b2a1_ModeFourierTools

@[expose] public section

/-!
# `R01` Stage 6b2a2: Basic Fourier Properties and Convolution Identity for `(hG_r01, hU_r01)`

Proves `uhp_fourier_basic_props`: for `eps ∈ {1, -1}` and `b ≥ b_f`, the exact `L¹(ℝ)` UHP Fourier
transforms `(hG_r01, hU_r01)` are real-valued, continuous on `(0, ∞)`, integrable on `ℝ`, supported
on `(0, ∞)`, invert back to `mode3 (G0Sol P b x)` and `mode3 (U0Sol P b x)`, satisfy the small-`ξ`
remainder bounds `O(ξ)` / `O(ξ^{4/3})`, and satisfy the exact convolution identity
`r01Hat (mode3 (U0 * G0) l) ξ = ∑ j, posConv (hU j) (hG (l - j)) ξ`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

theorem uhp_fourier_basic_props (eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    ∃ b_f C_rem : ℝ, 1026 ≤ b_f ∧ 0 ≤ C_rem ∧ ∀ {b : ℝ}, b_f ≤ b →
      let P := r01KernelPack eps heps
      (∀ l : ZMod 3, ∀ ξ : ℝ, (hG_r01 eps heps b l ξ).im = 0 ∧ (hU_r01 eps heps b l ξ).im = 0) ∧
      (∀ l : ZMod 3, ContinuousOn (hG_r01 eps heps b l) (Ioi (0 : ℝ)) ∧
        ContinuousOn (hU_r01 eps heps b l) (Ioi (0 : ℝ))) ∧
      (∀ l : ZMod 3, Integrable (hG_r01 eps heps b l) volume ∧ Integrable (hU_r01 eps heps b l) volume) ∧
      (∀ l : ZMod 3, ∀ ξ : ℝ, ξ ≤ 0 → hG_r01 eps heps b l ξ = 0 ∧ hU_r01 eps heps b l ξ = 0) ∧
      (∀ l : ZMod 3, ∀ x : ℝ, r01InvHat (hG_r01 eps heps b l) x = mode3 (G0Sol P b (x : ℂ)) l ∧
        r01InvHat (hU_r01 eps heps b l) x = mode3 (U0Sol P b (x : ℂ)) l) ∧
      (∀ l : ZMod 3, Integrable (fun x : ℝ => mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l) volume) ∧
      (∀ l : ZMod 3, ∀ ξ : ℝ,
        r01Hat (fun x : ℝ => mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l) ξ =
          ∑ j : ZMod 3, posConv (hU_r01 eps heps b j) (hG_r01 eps heps b (l - j)) ξ) ∧
      (∀ l : ZMod 3, l ≠ 1 → Integrable (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) l) volume) ∧
      (Integrable (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) 1 - zPowUhp b (x : ℂ)) volume ∧
        Integrable (fun x : ℝ => u0Sol' P b (x : ℂ)) volume) ∧
      (∀ ξ : ℝ, 0 < ξ →
        ‖r01Hat (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) 1 - zPowUhp b (x : ℂ)) ξ‖ ≤ C_rem * ξ ∧
        ‖r01Hat (fun x : ℝ => u0Sol' P b (x : ℂ)) ξ‖ ≤ C_rem * ξ ^ ((4 : ℝ) / 3)) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_h, C_uh, C_vh, C_Gh, hbh1025, hCuh1, hCvh1, hCGh_nn, hholo⟩ := uhp_holo_and_mean_ode P
  obtain ⟨b_1, C_u, C_v, C_v', C_G, C_U, hb1_1025, hCu1, hCv1, hCv'_nn, hCG_nn, hCU_nn, hode⟩ := uhp_sol_ode_and_bounds P
  obtain ⟨b_2, C_Z, hb2_1025, hCZ_nn, hsmZ⟩ := uhp_small_Z_expansions P
  let b_f : ℝ := max (max b_h b_1) (max b_2 (2 * C_u + (2 * C_v) ^ (2 : ℕ) + 1)) + 1
  let C_rem : ℝ := max (Real.exp 1 / (Real.pi * 1) * C_Z) (Real.exp 1 / (Real.pi * (4 / 3)) * C_u)
  refine ⟨b_f, C_rem, by dsimp [b_f]; linarith [le_max_left b_h b_1, le_max_left (max b_h b_1) (max b_2 (2 * C_u + (2 * C_v) ^ (2 : ℕ) + 1))],
    le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro b hb
  let b' : ℝ := b - 1
  have hb'_h : b_h ≤ b' := by dsimp [b', b_f] at *; linarith [le_max_left b_h b_1, le_max_left (max b_h b_1) (max b_2 (2 * C_u + (2 * C_v) ^ (2 : ℕ) + 1))]
  have hb'_1 : b_1 ≤ b' := by dsimp [b', b_f] at *; linarith [le_max_right b_h b_1, le_max_left (max b_h b_1) (max b_2 (2 * C_u + (2 * C_v) ^ (2 : ℕ) + 1))]
  have hb'_2 : b_2 ≤ b' := by dsimp [b', b_f] at *; linarith [le_max_left b_2 (2 * C_u + (2 * C_v) ^ (2 : ℕ) + 1), le_max_right (max b_h b_1) (max b_2 (2 * C_u + (2 * C_v) ^ (2 : ℕ) + 1))]
  have hb_h : b_h ≤ b := by linarith
  have hb_1 : b_1 ≤ b := by linarith
  have hb2 : 2 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hb'1 : 1 ≤ b' := by linarith
  have hb_eq : b' + 1 = b := by dsimp [b']; ring
  have hU_open : IsOpen { s : ℂ | (-1 : ℝ) < s.im } := isOpen_lt continuous_const Complex.continuous_im
  have hsh_in : ∀ s : ℂ, (-1 : ℝ) / 2 ≤ s.im → s + Complex.I ∈ uhp := fun s hs => by
    change 0 ≤ (s + Complex.I).im; simp; linarith
  have hz_sh : ∀ w : ℂ, zLim b w = zLim b' (w + Complex.I) := fun w => by
    unfold zLim; dsimp [b']; push_cast
    calc (b : ℂ) - Complex.I * w = (b : ℂ) - 1 - Complex.I ^ 2 - Complex.I * w := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  have hzp_sh : ∀ w : ℂ, zPowUhp b w = zPowUhp b' (w + Complex.I) := fun w => by unfold zPowUhp; rw [hz_sh]
  have hG_sh : ∀ w r, G0Sol P b w r = G0Sol P b' (w + Complex.I) r := fun w r => by
    unfold G0Sol gLim0; rw [hzp_sh]
    have h := uhp_shift_all_im P b' w; rw [hb_eq] at h
    rw [h.1, h.2.2 r]
  obtain ⟨hdu_big, hdu'_big, hdv_big, _, _, _⟩ := hholo hb_h
  have hdz_big : DifferentiableOn ℂ (zPowUhp b) { s : ℂ | (-1 : ℝ) < s.im } := fun s hs => by
    have h2 : s + Complex.I ∈ uhp := by change 0 ≤ (s + Complex.I).im; simp; linarith [show (-1 : ℝ) < s.im from hs]
    have hd := ((zPowUhp_bounds_and_derivs hb'1).2.1 (s + Complex.I) h2).comp s ((hasDerivAt_id s).add_const Complex.I)
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun w => hzp_sh w)).differentiableAt.differentiableWithinAt
  have hG_diff_big : ∀ r, DifferentiableOn ℂ (fun s => G0Sol P b s r) { s : ℂ | (-1 : ℝ) < s.im } := fun r s hs =>
    (((hdz_big s hs).const_mul (eMode3 r)).mul (((hdu_big s hs).add (hdv_big r s hs)).const_mul Complex.I).cexp)
  have hdv'_diff_big : ∀ r, DifferentiableOn ℂ (fun s => deriv (fun w => v0Sol P b (u0Sol P b) w r) s) { s : ℂ | (-1 : ℝ) < s.im } := fun r =>
    (hdv_big r).deriv hU_open
  have hsol_b' := (hode hb'_1).2.2.2.2.2.2
  have hsol_b := (hode hb_1).2.2.2.2.2.2
  have hG02_43_b' : ∀ w ∈ uhp, ∀ l : ZMod 3, l ≠ 1 → ‖mode3 (G0Sol P b' w) l‖ ≤ (16 * (C_u + C_v)) * (rho0 b' w) ^ (-((4 : ℝ) / 3)) := fun w hw l hl => by
    have hr_pos : 0 < rho0 b' w := lt_of_lt_of_le zero_lt_one (hb'1.trans (rho0_bounds_norm_zLim hb'1 hw).1)
    have hr1 : 1 ≤ rho0 b' w := hb'1.trans (rho0_bounds_norm_zLim hb'1 hw).1
    have h_eq : mode3 (G0Sol P b' w) l = zPowUhp b' w *
        mode3 (fun r => Complex.exp (Complex.I * (u0Sol P b' w + v0Sol P b' (u0Sol P b') w r)) - 1) (l - 1) := by
      unfold G0Sol gLim0
      have hsc : mode3 (fun r => eMode3 r * zPowUhp b' w * Complex.exp (Complex.I * (u0Sol P b' w + v0Sol P b' (u0Sol P b') w r))) l =
          zPowUhp b' w * mode3 (fun r => eMode3 r * Complex.exp (Complex.I * (u0Sol P b' w + v0Sol P b' (u0Sol P b') w r))) l := by
        dsimp [mode3]; ring
      rw [hsc]; congr 1
      have hsub : ∀ c : ZMod 3 → ℂ, mode3 (fun r => eMode3 r * c r) l = mode3 c (l - 1) := fun c => by
        dsimp [mode3]
        have h1 : ∀ r : ZMod 3, eMode3 (-(l * r)) * (eMode3 r * c r) = eMode3 (-((l - 1) * r)) * c r := fun r => by
          rw [← mul_assoc, eMode3_mul_shift]
        rw [h1 0, h1 1, h1 2]
      rw [hsub]
      have hl1 : l - 1 ≠ 0 := sub_ne_zero.mpr hl
      have h10 : mode3 (fun _ => (1 : ℂ)) (l - 1) = 0 := by
        obtain ⟨e0, e1, e2⟩ := eMode3_vals
        have hcases : ∀ k : ZMod 3, k ≠ 0 → k = 1 ∨ k = 2 := by decide
        rcases hcases (l - 1) hl1 with hk | hk <;> rw [hk] <;>
          (dsimp [mode3]; simp only [mul_zero, one_mul, mul_one, neg_zero, show (-(1 : ZMod 3)) = 2 by decide,
            show (-(2 : ZMod 3)) = 1 by decide, show (2 * 2 : ZMod 3) = 1 by decide, e0, e1, e2]; ring)
      have hsub_m : mode3 (fun r => Complex.exp (Complex.I * (u0Sol P b' w + v0Sol P b' (u0Sol P b') w r)) - 1) (l - 1) =
          mode3 (fun r => Complex.exp (Complex.I * (u0Sol P b' w + v0Sol P b' (u0Sol P b') w r))) (l - 1) - mode3 (fun _ => 1) (l - 1) := by
        dsimp [mode3]; ring
      rw [hsub_m, h10, sub_zero]
    rw [h_eq, norm_mul]
    have h2Cu_b' : 2 * C_u + (2 * C_v) ^ (2 : ℕ) + 1 ≤ b' := by
      dsimp [b', b_f] at *; linarith [le_max_right b_2 (2 * C_u + (2 * C_v) ^ (2 : ℕ) + 1),
        le_max_right (max b_h b_1) (max b_2 (2 * C_u + (2 * C_v) ^ (2 : ℕ) + 1))]
    have hu_h : ‖u0Sol P b' w‖ ≤ 1 / 2 := by
      have h1 := (hsol_b' w hw).2.2.1
      have hrb : b' ≤ rho0 b' w := (rho0_bounds_norm_zLim hb'1 hw).1
      have hb_ge : 2 * C_u ≤ rho0 b' w ^ ((4 : ℝ) / 3) :=
        (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * C_v) 2] : 2 * C_u ≤ rho0 b' w).trans (by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : (1 : ℝ) ≤ 4 / 3))
      rw [show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring, Real.rpow_neg hr_pos.le] at h1
      exact h1.trans (by rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]; linarith)
    have hv_h : ∀ r, ‖v0Sol P b' (u0Sol P b') w r‖ ≤ 1 / 2 := fun r => by
      have h1 := ((hsol_b' w hw).2.2.2.2.2 r).2.2.2.2.1
      have hrb : b' ≤ rho0 b' w := (rho0_bounds_norm_zLim hb'1 hw).1
      have hCv3 : (2 * C_v) ^ (3 : ℕ) ≤ rho0 b' w ^ (2 : ℕ) := by
        have : (2 * C_v) ^ 2 ≤ rho0 b' w := by linarith
        nlinarith [hCv1, pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * C_v) 2]
      have hb_ge : 2 * C_v ≤ rho0 b' w ^ ((2 : ℝ) / 3) := by
        have h3 : (2 * C_v) ^ (3 : ℝ) ≤ (rho0 b' w ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) := by
          rw [← Real.rpow_mul hr_pos.le, show ((2 : ℝ) / 3) * 3 = (2 : ℝ) by norm_num]; exact_mod_cast hCv3
        exact (Real.rpow_le_rpow_iff (by linarith) (by positivity) (by norm_num : (0 : ℝ) < 3)).mp h3
      rw [Real.rpow_neg hr_pos.le] at h1
      exact h1.trans (by rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]; linarith)
    have hm1 : ‖mode3 (fun r => Complex.exp (Complex.I * (u0Sol P b' w + v0Sol P b' (u0Sol P b') w r)) - 1) (l - 1)‖ ≤
        4 * (C_u + C_v) * (rho0 b' w) ^ (-((2 : ℝ) / 3)) := by
      refine ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 (l - 1)).trans
        ((pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr_pos.le _))).mpr fun r => ?_)
      have harg1 : ‖Complex.I * (u0Sol P b' w + v0Sol P b' (u0Sol P b') w r)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, one_mul]; exact (norm_add_le _ _).trans (by linarith [hu_h, hv_h r])
      have harg23 : ‖Complex.I * (u0Sol P b' w + v0Sol P b' (u0Sol P b') w r)‖ ≤ (C_u + C_v) * (rho0 b' w) ^ (-((2 : ℝ) / 3)) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        have hu23 : ‖u0Sol P b' w‖ ≤ C_u * (rho0 b' w) ^ (-((2 : ℝ) / 3)) :=
          (hsol_b' w hw).2.2.1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : -(4 : ℝ) / 3 ≤ -((2 : ℝ) / 3))) (by linarith))
        exact (norm_add_le _ _).trans (by linarith [((hsol_b' w hw).2.2.2.2.2 r).2.2.2.2.1])
      have hdiff := complex_exp_bounds_taylor3.2.1 harg1 (by simp : ‖(0 : ℂ)‖ ≤ 1)
      rw [Complex.exp_zero, sub_zero] at hdiff
      exact (hdiff.trans (mul_le_mul_of_nonneg_left harg23 (by norm_num))).trans (by ring_nf; rfl)
    calc ‖zPowUhp b' w‖ * ‖mode3 _ (l - 1)‖
        ≤ (4 * (rho0 b' w) ^ (-((2 : ℝ) / 3))) * (4 * (C_u + C_v) * (rho0 b' w) ^ (-((2 : ℝ) / 3))) :=
          mul_le_mul ((zPowUhp_bounds_and_derivs hb'1).1 w hw) hm1 (norm_nonneg _)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hr_pos.le _))
      _ = (16 * (C_u + C_v)) * ((rho0 b' w) ^ (-((2 : ℝ) / 3)) * (rho0 b' w) ^ (-((2 : ℝ) / 3))) := by ring
      _ = (16 * (C_u + C_v)) * (rho0 b' w) ^ (-((4 : ℝ) / 3)) := by rw [← Real.rpow_add hr_pos]; congr 2; norm_num
  have hu'_props := r01Hat_uhp_O_props (f := u0Sol' P b) (b := b) (C := C_u) (d := 7 / 3)
    hb2 (by linarith) (by norm_num) hdu'_big fun s hs => by
      have h := (uhp_shift_all_im P b' s).2.1; rw [hb_eq] at h
      rw [h, show -((7 : ℝ) / 3) = -(7 : ℝ) / 3 by ring]; exact (hsol_b' _ (hsh_in s hs)).2.2.2.1
  have hG1rem_props := r01Hat_uhp_O_props (f := fun s => mode3 (G0Sol P b s) 1 - zPowUhp b s)
    (b := b) (C := C_Z) (d := 2) hb2 hCZ_nn (by norm_num)
    (fun s hs => (((((hG_diff_big 0 s hs).const_mul _).add ((hG_diff_big 1 s hs).const_mul _)).add
      ((hG_diff_big 2 s hs).const_mul _)).div_const (3 : ℂ)).sub (hdz_big s hs))
    fun s hs => by
      have h1 : mode3 (G0Sol P b s) 1 - zPowUhp b s = mode3 (G0Sol P b' (s + Complex.I)) 1 - zPowUhp b' (s + Complex.I) := by
        unfold mode3; rw [hG_sh s 0, hG_sh s 1, hG_sh s 2, hzp_sh s]
      rw [h1]; exact (hsmZ hb'_2 _ (hsh_in s hs)).1
  have hG02_props : ∀ l : ZMod 3, l ≠ 1 →
      Integrable (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) l) volume ∧
      Continuous (r01Hat (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) l)) ∧
      Integrable (r01Hat (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) l)) volume ∧
      (∀ ξ : ℝ, ξ ≤ 0 → r01Hat (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) l) ξ = 0) ∧
      (∀ x : ℝ, r01InvHat (r01Hat (fun y : ℝ => mode3 (G0Sol P b (y : ℂ)) l)) x = mode3 (G0Sol P b (x : ℂ)) l) := fun l hl => by
    have hp := r01Hat_uhp_O_props (f := fun s => mode3 (G0Sol P b s) l) (b := b) (C := 16 * (C_u + C_v)) (d := 4 / 3)
      hb2 (by positivity) (by norm_num)
      (fun s hs => (((((hG_diff_big 0 s hs).const_mul _).add ((hG_diff_big 1 s hs).const_mul _)).add
        ((hG_diff_big 2 s hs).const_mul _)).div_const (3 : ℂ)))
      fun s hs => by
        have h1 : mode3 (G0Sol P b s) l = mode3 (G0Sol P b' (s + Complex.I)) l := by
          unfold mode3; rw [hG_sh s 0, hG_sh s 1, hG_sh s 2]
        rw [h1]; exact hG02_43_b' _ (hsh_in s hs) l hl
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  have hU12_props : ∀ l : ZMod 3, l ≠ 0 →
      Integrable (fun x : ℝ => mode3 (U0Sol P b (x : ℂ)) l) volume ∧
      Continuous (r01Hat (fun x : ℝ => mode3 (U0Sol P b (x : ℂ)) l)) ∧
      Integrable (r01Hat (fun x : ℝ => mode3 (U0Sol P b (x : ℂ)) l)) volume ∧
      (∀ ξ : ℝ, ξ ≤ 0 → r01Hat (fun x : ℝ => mode3 (U0Sol P b (x : ℂ)) l) ξ = 0) ∧
      (∀ x : ℝ, r01InvHat (r01Hat (fun y : ℝ => mode3 (U0Sol P b (y : ℂ)) l)) x = mode3 (U0Sol P b (x : ℂ)) l) := fun l hl => by
    simp_rw [mode3_U0Sol_eq_v'_of_ne_zero P b _ hl]
    have hp := r01Hat_uhp_O_props (f := fun s => mode3 (fun r => deriv (fun w => v0Sol P b (u0Sol P b) w r) s) l)
      (b := b) (C := C_v') (d := 5 / 3) hb2 hCv'_nn (by norm_num)
      (fun s hs => (((((hdv'_diff_big 0 s hs).const_mul _).add ((hdv'_diff_big 1 s hs).const_mul _)).add
        ((hdv'_diff_big 2 s hs).const_mul _)).div_const (3 : ℂ)))
      fun s hs => by
        have hs1 : (-1 : ℝ) < s.im := by linarith
        have h1 : mode3 (fun r => deriv (fun w => v0Sol P b (u0Sol P b) w r) s) l =
            mode3 (fun r => deriv (fun w => v0Sol P b' (u0Sol P b') w r) (s + Complex.I)) l := by
          have hv_s : ∀ r, deriv (fun w => v0Sol P b (u0Sol P b) w r) s =
              deriv (fun w => v0Sol P b' (u0Sol P b') w r) (s + Complex.I) := fun r => by
            have hwb : (-1 : ℝ) < (s + Complex.I).im := by simp; linarith
            have hd1 := (((hholo hb'_h).2.2.1 r).differentiableAt (hU_open.mem_nhds hwb)).hasDerivAt.comp s
              ((hasDerivAt_id s).add_const Complex.I)
            have hd2 := hd1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hs1) fun y _ => by
              simpa [hb_eq] using (uhp_shift_all_im P b' y).2.2 r)
            simpa using hd2.deriv
          unfold mode3; dsimp only; rw [hv_s 0, hv_s 1, hv_s 2]
        rw [h1]
        have hr_pos : 0 < rho0 b' (s + Complex.I) := lt_of_lt_of_le zero_lt_one (hb'1.trans (rho0_bounds_norm_zLim hb'1 (hsh_in s hs)).1)
        exact ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
          ((pi_norm_le_iff_of_nonneg (mul_nonneg hCv'_nn (Real.rpow_nonneg hr_pos.le _))).mpr
            fun r => ((hsol_b' _ (hsh_in s hs)).2.2.2.2.2 r).2.2.2.2.2.1)
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  have hhG_int : ∀ l, Integrable (hG_r01 eps heps b l) volume := fun l => by
    unfold hG_r01; split_ifs with hl
    · exact ((integrable_gammaKern hb0 (by norm_num)).const_mul _).add hG1rem_props.2.2.1
    · exact (hG02_props l hl).2.2.1
  have hhU_int : ∀ l, Integrable (hU_r01 eps heps b l) volume := fun l => by
    unfold hU_r01; split_ifs with hl
    · exact ((integrable_gammaKern hb0 zero_lt_one).const_mul _).add hu'_props.2.2.1
    · exact (hU12_props l hl).2.2.1
  have hhG_van : ∀ l ξ, ξ ≤ 0 → hG_r01 eps heps b l ξ = 0 := fun l ξ hξ => by
    unfold hG_r01; dsimp only; split_ifs with hl
    · rw [hG1rem_props.2.2.2.1 ξ hξ]; simp [gammaKern, not_lt.mpr hξ]
    · exact (hG02_props l hl).2.2.2.1 ξ hξ
  have hhU_van : ∀ l ξ, ξ ≤ 0 → hU_r01 eps heps b l ξ = 0 := fun l ξ hξ => by
    unfold hU_r01; dsimp only; split_ifs with hl
    · rw [hu'_props.2.2.2.1 ξ hξ]; simp [gammaKern, not_lt.mpr hξ]
    · exact (hU12_props l hl).2.2.2.1 ξ hξ
  have hhG_cont : ∀ l, ContinuousOn (hG_r01 eps heps b l) (Ioi (0 : ℝ)) := fun l => by
    unfold hG_r01; split_ifs with hl
    · have hgc : ContinuousOn (gammaKern b (2 / 3)) (Ioi (0 : ℝ)) := fun ξ₀ hξ₀ => by
        have hgt : 0 < ξ₀ := hξ₀
        have hc_r : ContinuousAt (fun ξ : ℝ => ξ ^ ((2 : ℝ) / 3 - 1) * Real.exp (-b * ξ) / Real.Gamma (2 / 3)) ξ₀ :=
          ((Real.continuousAt_rpow_const ξ₀ ((2 : ℝ) / 3 - 1) (Or.inl hgt.ne')).mul
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id : Continuous fun ξ : ℝ => -b * ξ)).continuousAt)).div_const _
        exact ((Complex.continuous_ofReal.continuousAt.comp hc_r).congr
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun ξ hξ => by dsimp [Function.comp]; simp [gammaKern, mem_Ioi.mp hξ])).continuousWithinAt
      exact (continuousOn_const.mul hgc).add hG1rem_props.2.1.continuousOn
    · exact (hG02_props l hl).2.1.continuousOn
  have hhU_cont : ∀ l, ContinuousOn (hU_r01 eps heps b l) (Ioi (0 : ℝ)) := fun l => by
    unfold hU_r01; split_ifs with hl
    · have hgc : ContinuousOn (gammaKern b 1) (Ioi (0 : ℝ)) := fun ξ₀ hξ₀ => by
        have hc_r : ContinuousAt (fun ξ : ℝ => (1 : ℝ) * Real.exp (-b * ξ) / Real.Gamma 1) ξ₀ :=
          ((continuousAt_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id : Continuous fun ξ : ℝ => -b * ξ)).continuousAt)).div_const _
        exact ((Complex.continuous_ofReal.continuousAt.comp hc_r).congr
          (Filter.eventually_of_mem (Ioi_mem_nhds hξ₀) fun ξ hξ => by dsimp [Function.comp]; simp [gammaKern, mem_Ioi.mp hξ])).continuousWithinAt
      exact (continuousOn_const.mul hgc).add hu'_props.2.1.continuousOn
    · exact (hU12_props l hl).2.1.continuousOn
  have hhG_inv : ∀ l x, r01InvHat (hG_r01 eps heps b l) x = mode3 (G0Sol P b (x : ℂ)) l := fun l x => by
    unfold hG_r01; split_ifs with hl
    · subst hl
      have h1 : Integrable (fun ξ => (((4 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) * gammaKern b (2 / 3) ξ * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))) volume :=
        ((integrable_gammaKern hb0 (by norm_num : (0 : ℝ) < 2 / 3)).const_mul _).norm.mono'
          ((((integrable_gammaKern hb0 (by norm_num : (0 : ℝ) < 2 / 3)).const_mul _).aestronglyMeasurable).mul
            (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).aestronglyMeasurable)
          (Eventually.of_forall fun ξ => by
            rw [norm_mul, show Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one])
      have h2 : Integrable (fun ξ => r01Hat (fun y => mode3 (G0Sol P b (y : ℂ)) 1 - zPowUhp b (y : ℂ)) ξ * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))) volume :=
        hG1rem_props.2.2.1.norm.mono'
          (hG1rem_props.2.1.aestronglyMeasurable.mul
            (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).aestronglyMeasurable)
          (Eventually.of_forall fun ξ => by
            rw [norm_mul, show Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one])
      unfold r01InvHat
      have hsp : (∫ ξ : ℝ, ((((4 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) * gammaKern b (2 / 3) ξ +
            r01Hat (fun y => mode3 (G0Sol P b (y : ℂ)) 1 - zPowUhp b (y : ℂ)) ξ) * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))) =
          (((4 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) * r01InvHat (gammaKern b (2 / 3)) x +
            r01InvHat (r01Hat (fun y => mode3 (G0Sol P b (y : ℂ)) 1 - zPowUhp b (y : ℂ))) x := by
        simp_rw [add_mul]; rw [integral_add h1 h2]; congr 1
        unfold r01InvHat; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ξ => by ring)
      rw [hsp, r01InvHat_gammaKern hb0 (by norm_num) x, hG1rem_props.2.2.2.2.1 x]
      have hzp_eq : (((4 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) * zLim b (x : ℂ) ^ (-((2 / 3 : ℝ) : ℂ)) = zPowUhp b (x : ℂ) := by
        unfold zPowUhp; push_cast; rfl
      rw [hzp_eq]; ring
    · exact (hG02_props l hl).2.2.2.2 x
  have hhU_inv : ∀ l x, r01InvHat (hU_r01 eps heps b l) x = mode3 (U0Sol P b (x : ℂ)) l := fun l x => by
    unfold hU_r01; split_ifs with hl
    · subst hl
      have h1 : Integrable (fun ξ => (2 / 3 : ℂ) * gammaKern b 1 ξ * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))) volume :=
        ((integrable_gammaKern hb0 zero_lt_one).const_mul _).norm.mono'
          ((((integrable_gammaKern hb0 zero_lt_one).const_mul _).aestronglyMeasurable).mul
            (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).aestronglyMeasurable)
          (Eventually.of_forall fun ξ => by
            rw [norm_mul, show Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one])
      have h2 : Integrable (fun ξ => r01Hat (fun y => u0Sol' P b (y : ℂ)) ξ * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))) volume :=
        hu'_props.2.2.1.norm.mono'
          (hu'_props.2.1.aestronglyMeasurable.mul
            (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).aestronglyMeasurable)
          (Eventually.of_forall fun ξ => by
            rw [norm_mul, show Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one])
      unfold r01InvHat
      have hsp : (∫ ξ : ℝ, ((2 / 3 : ℂ) * gammaKern b 1 ξ + r01Hat (fun y => u0Sol' P b (y : ℂ)) ξ) *
            Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))) =
          (2 / 3 : ℂ) * r01InvHat (gammaKern b 1) x + r01InvHat (r01Hat (fun y => u0Sol' P b (y : ℂ))) x := by
        simp_rw [add_mul]; rw [integral_add h1 h2]; congr 1
        unfold r01InvHat; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ξ => by ring)
      rw [hsp, r01InvHat_gammaKern hb0 zero_lt_one x, hu'_props.2.2.2.2.1 x]
      have havg_v' : avg3 (fun r => deriv (fun w => v0Sol P b (u0Sol P b) w r) (x : ℂ)) = 0 := by
        have hveq : (fun r => deriv (fun w => v0Sol P b (u0Sol P b) w r) (x : ℂ)) =
            opB P (fun w r' => U0Sol P b w r' * G0Sol P b w r') (x : ℂ) := by
          ext r; exact ((hsol_b (x : ℂ) (by simp [uhp])).2.2.2.2.2 r).2.2.2.1
        rw [hveq]; exact (opB_props P _).2.1 (x : ℂ)
      rw [(mode3_synth3_identities eps _ 0).1]
      have havg_U : avg3 (U0Sol P b (x : ℂ)) = phi0Uhp b (x : ℂ) + u0Sol' P b (x : ℂ) := by
        unfold U0Sol avg3 at havg_v' ⊢
        have hv0 : deriv (fun w => v0Sol P b (u0Sol P b) w 0) (x : ℂ) +
            deriv (fun w => v0Sol P b (u0Sol P b) w 1) (x : ℂ) +
            deriv (fun w => v0Sol P b (u0Sol P b) w 2) (x : ℂ) = 0 := by
          simpa [div_eq_zero_iff] using havg_v'
        linear_combination (1 / 3 : ℂ) * hv0
      rw [havg_U]; unfold phi0Uhp
      rw [show (-((1 : ℝ) : ℂ)) = (-1 : ℤ) by simp, Complex.cpow_intCast, zpow_neg_one]; ring
    · exact (hU12_props l hl).2.2.2.2 x
  have hreal_GU : ∀ l ξ, (hG_r01 eps heps b l ξ).im = 0 ∧ (hU_r01 eps heps b l ξ).im = 0 := fun l ξ => by
    have hG_rf : ∀ x : ℝ, mode3 (G0Sol P b ((-x : ℝ) : ℂ)) l = starRingEnd ℂ (mode3 (G0Sol P b (x : ℂ)) l) := fun x => by
      simpa using mode3_conj_refl (F := fun y r => G0Sol P b (y : ℂ) r) (fun y r => by
        have h := ((hsol_b (y : ℂ) (by simp [uhp])).2.2.2.2.2 r).2.2.2.2.2.2.2.2.1
        simpa [Complex.conj_ofReal] using h) x l
    have hU_rf : ∀ x : ℝ, mode3 (U0Sol P b ((-x : ℝ) : ℂ)) l = starRingEnd ℂ (mode3 (U0Sol P b (x : ℂ)) l) := fun x => by
      simpa using mode3_conj_refl (F := fun y r => U0Sol P b (y : ℂ) r) (fun y r => by
        have h := ((hsol_b (y : ℂ) (by simp [uhp])).2.2.2.2.2 r).2.2.2.2.2.2.2.2.2
        simpa [Complex.conj_ofReal] using h) x l
    have hgk_im : ∀ d, (gammaKern b d ξ).im = 0 := fun d => by
      unfold gammaKern; split_ifs
      · exact Complex.ofReal_im _
      · exact Complex.zero_im
    constructor
    · unfold hG_r01; split_ifs with hl
      · subst hl; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, zero_mul, hgk_im, mul_zero, add_zero, zero_add]
        refine r01Hat_real_of_conj_refl (fun x => ?_) ξ
        rw [map_sub, ← hG_rf x]; congr 1
        have hz_rf : zLim b ((-x : ℝ) : ℂ) = starRingEnd ℂ (zLim b (x : ℂ)) := by unfold zLim; simp [Complex.conj_I]
        have hz_slit : zLim b (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by unfold zLim; simp [hb0]))
        have hz_ne := Complex.slitPlane_ne_zero hz_slit
        have hzc_ne : zLim b ((-x : ℝ) : ℂ) ≠ 0 := by rw [hz_rf]; exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hz_ne
        have harg_ne : Complex.arg (zLim b (x : ℂ)) ≠ Real.pi := fun h => by
          have ⟨h1, _⟩ := Complex.arg_eq_pi_iff.mp h; have : 0 < (zLim b (x : ℂ)).re := by unfold zLim; simp [hb0]
          linarith
        unfold zPowUhp
        rw [Complex.cpow_def_of_ne_zero hzc_ne, Complex.cpow_def_of_ne_zero hz_ne, hz_rf,
          map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.log_conj _ harg_ne]; simp [map_ofNat]
      · exact r01Hat_real_of_conj_refl hG_rf ξ
    · unfold hU_r01; split_ifs with hl
      · subst hl; simp only [Complex.add_im, Complex.mul_im, show ((2 / 3 : ℂ)).im = 0 by norm_num, zero_mul, hgk_im, mul_zero, add_zero, zero_add]
        refine r01Hat_real_of_conj_refl (fun x => ?_) ξ
        have h0 := hU_rf x
        have havg_v' : ∀ y : ℝ, avg3 (U0Sol P b (y : ℂ)) = phi0Uhp b (y : ℂ) + u0Sol' P b (y : ℂ) := fun y => by
          have hv0 : avg3 (fun r => deriv (fun w => v0Sol P b (u0Sol P b) w r) (y : ℂ)) = 0 := by
            have hveq : (fun r => deriv (fun w => v0Sol P b (u0Sol P b) w r) (y : ℂ)) =
                opB P (fun w r' => U0Sol P b w r' * G0Sol P b w r') (y : ℂ) := by
              ext r; exact ((hsol_b (y : ℂ) (by simp [uhp])).2.2.2.2.2 r).2.2.2.1
            rw [hveq]; exact (opB_props P _).2.1 (y : ℂ)
          unfold U0Sol avg3 at hv0 ⊢
          have hsum : deriv (fun w => v0Sol P b (u0Sol P b) w 0) (y : ℂ) +
              deriv (fun w => v0Sol P b (u0Sol P b) w 1) (y : ℂ) +
              deriv (fun w => v0Sol P b (u0Sol P b) w 2) (y : ℂ) = 0 := by simpa [div_eq_zero_iff] using hv0
          linear_combination (1 / 3 : ℂ) * hsum
        rw [(mode3_synth3_identities eps _ 0).1, (mode3_synth3_identities eps _ 0).1, havg_v' (-x), havg_v' x, map_add] at h0
        have hphi_rf : phi0Uhp b ((-x : ℝ) : ℂ) = starRingEnd ℂ (phi0Uhp b (x : ℂ)) := by
          unfold phi0Uhp zLim; simp [Complex.conj_I, map_div₀, map_mul, map_ofNat]
        rw [hphi_rf] at h0; exact add_left_cancel h0
      · exact r01Hat_real_of_conj_refl hU_rf ξ
  have hUG_int : ∀ l, Integrable (fun x : ℝ => mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l) volume := fun l => by
    have hcont : Continuous (fun x : ℝ => mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l) := by
      have hcU := (hode hb_1).2.2.2.2.2.1; have hcG := (hode hb_1).2.2.2.2.1
      have hcr : ∀ r, Continuous (fun x : ℝ => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) := fun r =>
        ((hcU r).mul (hcG r)).comp_continuous Complex.continuous_ofReal fun x => by simp [uhp]
      unfold mode3
      exact ((((continuous_const.mul (hcr 0)).add (continuous_const.mul (hcr 1))).add
        (continuous_const.mul (hcr 2))).div_const (3 : ℂ))
    refine ((integrable_add_abs_rpow_real hb0 (by norm_num : (1 : ℝ) < 5 / 3)).const_mul (C_U * C_G)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hr_pos : 0 < rho0 b (x : ℂ) := by unfold rho0; simp; linarith [abs_nonneg x]
    have hrx : rho0 b (x : ℂ) = b + |x| := by unfold rho0; simp
    refine ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
      ((pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCU_nn hCG_nn) (Real.rpow_nonneg (by linarith [abs_nonneg x]) _))).mpr fun r => ?_)
    have hp := (hsol_b (x : ℂ) (by simp [uhp])).2.2.2.2.2 r
    rw [norm_mul]
    calc ‖U0Sol P b (x : ℂ) r‖ * ‖G0Sol P b (x : ℂ) r‖
        ≤ (C_U * (rho0 b (x : ℂ)) ^ (-(1 : ℝ))) * (C_G * (rho0 b (x : ℂ)) ^ (-((2 : ℝ) / 3))) :=
          mul_le_mul hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 (norm_nonneg _) (mul_nonneg hCU_nn (Real.rpow_nonneg hr_pos.le _))
      _ = (C_U * C_G) * ((rho0 b (x : ℂ)) ^ (-(1 : ℝ)) * (rho0 b (x : ℂ)) ^ (-((2 : ℝ) / 3))) := by ring
      _ = (C_U * C_G) * (b + |x|) ^ (-((5 : ℝ) / 3)) := by rw [← Real.rpow_add hr_pos, hrx]; congr 2; norm_num
  have hUG_hat_eq : ∀ l ξ, r01Hat (fun x : ℝ => mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l) ξ =
      ∑ j : ZMod 3, posConv (hU_r01 eps heps b j) (hG_r01 eps heps b (l - j)) ξ := fun l ξ => by
    let Cfun : ℝ → ℂ := fun y => ∑ j : ZMod 3, posConv (hU_r01 eps heps b j) (hG_r01 eps heps b (l - j)) y
    have hU_bd : ∀ j, ∃ M₁, 0 ≤ M₁ ∧ ∀ s, 0 < s → ‖hU_r01 eps heps b j s‖ ≤ M₁ := fun j => by
      unfold hU_r01; split_ifs with hj
      · refine ⟨2 / 3 + (2 * Real.pi)⁻¹ * ∫ x : ℝ, ‖u0Sol' P b (x : ℂ)‖, by positivity, fun s hs =>
          (norm_add_le _ _).trans (add_le_add ?_ (r01Hat_norm_le_integral_norm s))⟩
        rw [norm_mul, show ‖(2 / 3 : ℂ)‖ = 2 / 3 by norm_num]
        simp only [gammaKern, hs, ↓reduceIte, sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, div_one,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by nlinarith))
      · exact ⟨(2 * Real.pi)⁻¹ * ∫ x : ℝ, ‖mode3 (U0Sol P b (x : ℂ)) j‖, by positivity,
          fun s _ => r01Hat_norm_le_integral_norm s⟩
    have hG_bd : ∀ k, ∃ M₂, 0 ≤ M₂ ∧ ∀ s, 0 < s → ‖hG_r01 eps heps b k s‖ ≤ M₂ * (s ^ (-((1 : ℝ) / 3)) + 1) := fun k => by
      unfold hG_r01; split_ifs with hk
      · have hG23 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
        let B : ℝ := (2 * Real.pi)⁻¹ * ∫ x : ℝ, ‖mode3 (G0Sol P b (x : ℂ)) 1 - zPowUhp b (x : ℂ)‖
        refine ⟨(4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) + B, by positivity, fun s hs => (norm_add_le _ _).trans ?_⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        simp only [gammaKern, hs, ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_nonneg _)) hG23.le)]
        have he1 : Real.exp (-b * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h1 : (4 : ℝ) ^ ((1 : ℝ) / 3) * (s ^ ((2 : ℝ) / 3 - 1) * Real.exp (-b * s) / Real.Gamma (2 / 3)) ≤
            ((4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3)) * s ^ (-((1 : ℝ) / 3)) := by
          rw [show (2 : ℝ) / 3 - 1 = -((1 : ℝ) / 3) by norm_num]
          calc (4 : ℝ) ^ ((1 : ℝ) / 3) * (s ^ (-((1 : ℝ) / 3)) * Real.exp (-b * s) / Real.Gamma (2 / 3))
              = ((4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3)) * s ^ (-((1 : ℝ) / 3)) * Real.exp (-b * s) := by ring
            _ ≤ _ := mul_le_of_le_one_right (by positivity) he1
        have hBb : ‖r01Hat (fun x => mode3 (G0Sol P b (x : ℂ)) 1 - zPowUhp b (x : ℂ)) s‖ ≤ B := r01Hat_norm_le_integral_norm s
        have hB_nn : 0 ≤ B := by positivity
        dsimp only [P] at hBb ⊢
        nlinarith [Real.rpow_nonneg hs.le (-((1 : ℝ) / 3)), show (0 : ℝ) ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) by positivity]
      · let B : ℝ := (2 * Real.pi)⁻¹ * ∫ x : ℝ, ‖mode3 (G0Sol P b (x : ℂ)) k‖
        have hB_nn : 0 ≤ B := by positivity
        exact ⟨B, hB_nn, fun s hs => (r01Hat_norm_le_integral_norm s).trans
          (by dsimp only [B, P]; nlinarith [Real.rpow_nonneg hs.le (-((1 : ℝ) / 3))])⟩
    have hC_cont : Continuous Cfun := continuous_finsetSum _ fun j _ => by
      obtain ⟨M₁, hM₁, hb₁⟩ := hU_bd j; obtain ⟨M₂, hM₂, hb₂⟩ := hG_bd (l - j)
      exact posConv_continuous hM₁ hM₂ (hhU_cont j) (hhG_cont (l - j)) hb₁ hb₂
    have hC_int : Integrable Cfun volume :=
      integrable_finsetSum _ fun j _ => (r01InvHat_mul_eq_conv (hhU_int j) (hhG_int (l - j)) (hhU_van j) (hhG_van (l - j))).1
    have hC_inv : ∀ x : ℝ, r01InvHat Cfun x = mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l := fun x => by
      have hterm_int : ∀ j, Integrable (fun y => posConv (hU_r01 eps heps b j) (hG_r01 eps heps b (l - j)) y *
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))) volume := fun j =>
        ((r01InvHat_mul_eq_conv (hhU_int j) (hhG_int (l - j)) (hhU_van j) (hhG_van (l - j))).1).norm.mono'
          (((r01InvHat_mul_eq_conv (hhU_int j) (hhG_int (l - j)) (hhU_van j) (hhG_van (l - j))).1).aestronglyMeasurable.mul
            (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [norm_mul, show Complex.I * (x : ℂ) * (y : ℂ) = ((x * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one])
      unfold r01InvHat; dsimp [Cfun]
      simp_rw [Finset.sum_mul]; rw [integral_finsetSum _ fun j _ => hterm_int j, mode3_mul_eq_conv]
      refine Finset.sum_congr rfl fun j _ => ?_
      change r01InvHat (posConv (hU_r01 eps heps b j) (hG_r01 eps heps b (l - j))) x = _
      rw [← (r01InvHat_mul_eq_conv (hhU_int j) (hhG_int (l - j)) (hhU_van j) (hhG_van (l - j))).2 x,
        hhU_inv j x, hhG_inv (l - j) x]
    have hinv_eq : r01InvHat Cfun = fun x : ℝ => mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l :=
      funext hC_inv
    rw [← hinv_eq]; exact r01Hat_r01InvHat_eq hC_cont hC_int (hinv_eq.symm ▸ hUG_int l) ξ
  refine ⟨hreal_GU, fun l => ⟨hhG_cont l, hhU_cont l⟩, fun l => ⟨hhG_int l, hhU_int l⟩,
    fun l ξ hξ => ⟨hhG_van l ξ hξ, hhU_van l ξ hξ⟩, fun l x => ⟨hhG_inv l x, hhU_inv l x⟩,
    hUG_int, hUG_hat_eq, fun l hl => (hG02_props l hl).1, ⟨hG1rem_props.1, hu'_props.1⟩, fun ξ hξ => ?_⟩
  constructor
  · have h1 := hG1rem_props.2.2.2.2.2 ξ hξ
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hξ.le)
  · have h2 := hu'_props.2.2.2.2.2 ξ hξ
    rw [show (7 : ℝ) / 3 - 1 = 4 / 3 by norm_num] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ.le _))

end R01
end Splitting
end SmallParameterStandardMap
