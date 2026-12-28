module

public import SmallParameterStandardMap.Splitting.R01.Step5d4c2b_UhpHolo

@[expose] public section

/-!
# `R01` Stage 5d (Part 4c2c): Two-Step Bootstrap `v0' = O_{5/3}` and Reflection Symmetries on `uhp`

For fixed `P : ModifiedKernelPack eps`, builds on `uhp_holo_and_mean_ode` to prove
`uhp_sol_ode_and_bounds`:
1. Preliminary Cauchy `O_{2/3}` bound on `deriv (v0Sol · r)` via `closedBall (s + I) (1/2) ⊆ openUhp0`.
2. Differentiation of `v0 = -opB P (I * G0)` yielding `v0' = opB P (U0 * G0)` on all of `uhp`.
3. Two-step algebraic bootstrap (`O_{2/3} → O_{4/3} → O_{5/3}`) for `deriv (v0Sol · r)` and `U0Sol = O_1`.
4. Exact reflection symmetries `G0Sol(-conj s)(-r) = conj(G0Sol s r)` and
   `U0Sol(-conj s)(-r) = conj(U0Sol s r)` on `uhp`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology

private lemma opB_uhp_val_bound {eps : ℝ} (P : ModifiedKernelPack eps) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ {b C_g : ℝ} {F : ℂ → ZMod 3 → ℂ} {s : ℂ} (r : ZMod 3),
      1 ≤ b → 0 ≤ C_g → s ∈ uhp → (∀ w ∈ uhp, ∀ r', ‖F w r'‖ ≤ C_g * (rho0 b w) ^ (-d)) →
      ‖opB P F s r‖ ≤ (C_B * C_g) * (rho0 b s) ^ (-d) := by
  choose C0 hC0 hB0 using fun l => opK_uhp_val_bound (P.rapid_B l) hd
  refine ⟨3 * (C0 0 + C0 1 + C0 2), by linarith [hC0 0, hC0 1, hC0 2], fun {b C_g F s} r hb hCg hs hF => ?_⟩
  have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb.trans (rho0_bounds_norm_zLim hb hs).1)
  have hrpow_nn : 0 ≤ (rho0 b s) ^ (-d) := Real.rpow_nonneg hr_pos.le _
  have hnorm_m : ∀ l, ‖opK (P.K_B l) (fun z => mode3 (F z) l) s‖ ≤ (C0 l * C_g) * (rho0 b s) ^ (-d) := fun l =>
    hB0 l hb hCg hs fun w hw => (mode3_synth3_identities eps (F w) 0).2.2.2.2.2.1 l |>.trans
      ((pi_norm_le_iff_of_nonneg (mul_nonneg hCg (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one (hb.trans (rho0_bounds_norm_zLim hb hw).1)).le _))).mpr
        fun r' => hF w hw r')
  unfold opB
  refine (norm_le_pi_norm _ r).trans ((mode3_synth3_identities eps 0 _).2.2.2.2.2.2.trans ?_)
  have hmax : ‖fun l => opK (P.K_B l) (fun z => mode3 (F z) l) s‖ ≤
      ((C0 0 + C0 1 + C0 2) * C_g) * (rho0 b s) ^ (-d) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by linarith [hC0 0, hC0 1, hC0 2]) hCg) hrpow_nn)).mpr (zmod3_cases _ ?_ ?_ ?_)
    · exact (hnorm_m 0).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hC0 1, hC0 2]) hCg) hrpow_nn)
    · exact (hnorm_m 1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hC0 0, hC0 2]) hCg) hrpow_nn)
    · exact (hnorm_m 2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hC0 0, hC0 1]) hCg) hrpow_nn)
  linarith

theorem uhp_sol_ode_and_bounds {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ b_1 C_u C_v C_v' C_G C_U : ℝ,
      1025 ≤ b_1 ∧ 1 ≤ C_u ∧ 1 ≤ C_v ∧ 0 ≤ C_v' ∧ 0 ≤ C_G ∧ 0 ≤ C_U ∧
      ∀ {b : ℝ}, b_1 ≤ b →
        ContinuousOn (u0Sol P b) uhp ∧
        ContinuousOn (u0Sol' P b) uhp ∧
        (∀ r : ZMod 3, ContinuousOn (fun s => v0Sol P b (u0Sol P b) s r) uhp) ∧
        (∀ r : ZMod 3, ContinuousOn (fun s => deriv (fun w => v0Sol P b (u0Sol P b) w r) s) uhp) ∧
        (∀ r : ZMod 3, ContinuousOn (fun s => G0Sol P b s r) uhp) ∧
        (∀ r : ZMod 3, ContinuousOn (fun s => U0Sol P b s r) uhp) ∧
        ∀ s ∈ uhp,
          HasDerivAt (u0Sol P b) (u0Sol' P b s) s ∧
          HasDerivAt (fun w => phi0Uhp b w + u0Sol' P b w) (opM P (forceMean0 P b (u0Sol P b)) s) s ∧
          ‖u0Sol P b s‖ ≤ C_u * (rho0 b s) ^ (-(4 : ℝ) / 3) ∧
          ‖u0Sol' P b s‖ ≤ C_u * (rho0 b s) ^ (-(7 : ℝ) / 3) ∧
          avg3 (v0Sol P b (u0Sol P b) s) = 0 ∧
          ∀ r : ZMod 3,
            HasDerivAt (fun w => v0Sol P b (u0Sol P b) w r)
              (deriv (fun w => v0Sol P b (u0Sol P b) w r) s) s ∧
            HasDerivAt (fun w => G0Sol P b w r) (Complex.I * U0Sol P b s r * G0Sol P b s r) s ∧
            v0Sol P b (u0Sol P b) s r = -opB P (fun w r' => Complex.I * G0Sol P b w r') s r ∧
            deriv (fun w => v0Sol P b (u0Sol P b) w r) s =
              opB P (fun w r' => U0Sol P b w r' * G0Sol P b w r') s r ∧
            ‖v0Sol P b (u0Sol P b) s r‖ ≤ C_v * (rho0 b s) ^ (-((2 : ℝ) / 3)) ∧
            ‖deriv (fun w => v0Sol P b (u0Sol P b) w r) s‖ ≤ C_v' * (rho0 b s) ^ (-((5 : ℝ) / 3)) ∧
            ‖G0Sol P b s r‖ ≤ C_G * (rho0 b s) ^ (-((2 : ℝ) / 3)) ∧
            ‖U0Sol P b s r‖ ≤ C_U * (rho0 b s) ^ (-(1 : ℝ)) ∧
            G0Sol P b (-starRingEnd ℂ s) (-r) = starRingEnd ℂ (G0Sol P b s r) ∧
            U0Sol P b (-starRingEnd ℂ s) (-r) = starRingEnd ℂ (U0Sol P b s r) := by
  obtain ⟨b_h, C_u, C_v, C_G, hbh1025, hCu1, hCv1, hCG_nn, hholo⟩ := uhp_holo_and_mean_ode P
  obtain ⟨b_rf, hbrf1024, hrefl⟩ := uhp_conj_refl_symm P
  obtain ⟨C_B43, hCB43_nn, hB43⟩ := opB_uhp_val_bound P (by norm_num : (0 : ℝ) ≤ 4 / 3)
  obtain ⟨C_B53, hCB53_nn, hB53⟩ := opB_uhp_val_bound P (by norm_num : (0 : ℝ) ≤ 5 / 3)
  let b_1 : ℝ := max b_h (b_rf + 1)
  let C_v43 : ℝ := C_B43 * ((4 / 3 + C_u + 8 * C_v) * C_G)
  let C_v' : ℝ := C_B53 * ((4 / 3 + C_u + C_v43) * C_G)
  let C_U : ℝ := 4 / 3 + C_u + C_v'
  refine ⟨b_1, C_u, C_v, C_v', C_G, C_U, hbh1025.trans (le_max_left _ _), hCu1, hCv1,
    by positivity, hCG_nn, by positivity, ?_⟩
  intro b hb
  have hb_h : b_h ≤ b := (le_max_left _ _).trans hb
  have hb_rf1 : b_rf + 1 ≤ b := (le_max_right _ _).trans hb
  have hb_rf : b_rf ≤ b := by linarith
  have hb'_rf : b_rf ≤ b - 1 := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hb0_pos : 0 < b := by linarith
  obtain ⟨hdiff_u, hdiff_u', hdiff_v, hdiff_v_b', hv_b'_bd, hpt⟩ := hholo hb_h
  have hopen_u : IsOpen openUhp0 := isOpen_lt continuous_const Complex.continuous_im
  have hU_open : IsOpen { s : ℂ | (-1 : ℝ) < s.im } := isOpen_lt continuous_const Complex.continuous_im
  have huhp_sub : uhp ⊆ { s : ℂ | (-1 : ℝ) < s.im } := fun s hs => by
    change (-1 : ℝ) < s.im; linarith [show 0 ≤ s.im from hs]
  have hsh_mem : ∀ s ∈ { s : ℂ | (-1 : ℝ) < s.im }, s + Complex.I ∈ openUhp0 := fun s hs => by
    change 0 < (s + Complex.I).im; simp only [Complex.add_im, Complex.I_im]; linarith [show (-1 : ℝ) < s.im from hs]
  have hcont_u : ContinuousOn (u0Sol P b) uhp := hdiff_u.continuousOn.mono huhp_sub
  have hcont_u' : ContinuousOn (u0Sol' P b) uhp := hdiff_u'.continuousOn.mono huhp_sub
  have hcont_v : ∀ r, ContinuousOn (fun s => v0Sol P b (u0Sol P b) s r) uhp := fun r =>
    (hdiff_v r).continuousOn.mono huhp_sub
  have hcont_v' : ∀ r, ContinuousOn (fun s => deriv (fun w => v0Sol P b (u0Sol P b) w r) s) uhp := fun r =>
    ((hdiff_v r).deriv hU_open).continuousOn.mono huhp_sub
  have hcont_G : ∀ r, ContinuousOn (fun s => G0Sol P b s r) uhp := fun r => by
    have hzc : ContinuousOn (zPowUhp b) uhp := fun s hs => ((zPowUhp_bounds_and_derivs hb1).2.1 s hs).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul hzc).mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hcont_u.add (hcont_v r))))
  have hcont_U : ∀ r, ContinuousOn (fun s => U0Sol P b s r) uhp := fun r => by
    have hpc : ContinuousOn (phi0Uhp b) uhp := fun s hs => (hasDerivAt_phi0Uhp hb0_pos hs).1.continuousAt.continuousWithinAt
    exact (hpc.add hcont_u').add (hcont_v' r)
  -- Step 1: Cauchy O_{2/3} bound on deriv (v0Sol · r) via closedBall (s + I) (1/2) ⊆ openUhp0
  have hv'_23 : ∀ s ∈ uhp, ∀ r : ZMod 3,
      ‖deriv (fun w => v0Sol P b (u0Sol P b) w r) s‖ ≤ 8 * C_v * (rho0 b s) ^ (-((2 : ℝ) / 3)) := fun s hs r => by
    have hsub : closedBall (s + Complex.I) (1 / 2 : ℝ) ⊆ openUhp0 := fun z hz => by
      have h1 : |z.im - (s.im + 1)| ≤ 1 / 2 := by
        simpa [Complex.sub_im, Complex.add_im] using (Complex.abs_im_le_norm (z - (s + Complex.I))).trans (mem_closedBall_iff_norm.mp hz)
      change 0 < z.im; linarith [(abs_le.mp h1).1, show 0 ≤ s.im from hs]
    have hder_eq : deriv (fun w => v0Sol P b (u0Sol P b) w r) s =
        deriv (fun w => v0Sol P (b - 1) (u0Sol P (b - 1)) w r) (s + Complex.I) := by
      have h1 := ((hdiff_v_b' r).differentiableAt (hopen_u.mem_nhds (hsh_mem s (huhp_sub hs)))).hasDerivAt.comp s
        ((hasDerivAt_id s).add_const Complex.I)
      have h2 := h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds (huhp_sub hs)) fun w _ =>
        by simpa [sub_add_cancel] using (uhp_shift_all_im P (b - 1) w).2.2 r)
      simpa using h2.deriv
    rw [hder_eq, ← Complex.cderiv_eq_deriv hopen_u (hdiff_v_b' r) (by norm_num : (0 : ℝ) < 1 / 2) hsub]
    have hrho_eq : rho0 (b - 1) (s + Complex.I) = rho0 b s := by
      unfold rho0; simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im]; ring
    have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb1.trans (rho0_bounds_norm_zLim hb1 hs).1)
    have hsp : ∀ z ∈ sphere (s + Complex.I) (1 / 2 : ℝ),
        ‖v0Sol P (b - 1) (u0Sol P (b - 1)) z r‖ ≤ 4 * C_v * (rho0 b s) ^ (-((2 : ℝ) / 3)) := fun z hz => by
      have hz_u := openUhp0_subset_uhp (hsub (sphere_subset_closedBall hz))
      have hz_diff : ‖z - (s + Complex.I)‖ = 1 / 2 := by simpa [dist_eq_norm] using mem_sphere.mp hz
      have hrho_z : rho0 b s / 2 ≤ rho0 (b - 1) z := by
        have hre : |s.re| - |z.re| ≤ 1 / 2 := by
          have h1 : |z.re - s.re| ≤ 1 / 2 := by
            simpa [Complex.sub_re, Complex.add_re] using (Complex.abs_re_le_norm (z - (s + Complex.I))).trans_eq hz_diff
          rw [abs_sub_comm] at h1
          exact (abs_sub_abs_le_abs_sub s.re z.re).trans h1
        have him : (s.im + 1) - z.im ≤ 1 / 2 := by
          have := (abs_le.mp (by
            simpa [Complex.sub_im, Complex.add_im] using (Complex.abs_im_le_norm (z - (s + Complex.I))).trans_eq hz_diff)).1
          linarith
        have hge2 : 2 ≤ rho0 b s := by linarith [(rho0_bounds_norm_zLim hb1 hs).1]
        unfold rho0 at *; linarith
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hrho_z (by norm_num : -((2 : ℝ) / 3) ≤ 0)
      rw [Real.div_rpow hr_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at hpow
      have h2p : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 : ℝ) / 3 ≤ 2)).trans (by norm_num)
      calc ‖v0Sol P (b - 1) (u0Sol P (b - 1)) z r‖ ≤ C_v * (rho0 (b - 1) z) ^ (-((2 : ℝ) / 3)) := hv_b'_bd z hz_u r
        _ ≤ C_v * ((rho0 b s) ^ (-((2 : ℝ) / 3)) * (2 : ℝ) ^ ((2 : ℝ) / 3)) := mul_le_mul_of_nonneg_left hpow (by linarith)
        _ ≤ C_v * ((rho0 b s) ^ (-((2 : ℝ) / 3)) * 4) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2p (Real.rpow_nonneg hr_pos.le _)) (by linarith)
        _ = 4 * C_v * (rho0 b s) ^ (-((2 : ℝ) / 3)) := by ring
    exact (Complex.norm_cderiv_le (by norm_num) hsp).trans (by ring_nf; rfl)
  -- Step 2: Differentiate v0 = -opB P (I * G0) on openUhp0 and extend to uhp by continuity
  have hUG_b_const : ∀ w ∈ uhp, ∀ r' : ZMod 3, ‖U0Sol P b w r' * G0Sol P b w r'‖ ≤ (4 / 3 + C_u + 8 * C_v) * C_G := fun w hw r' => by
    have hr1 : 1 ≤ rho0 b w := hb1.trans (rho0_bounds_norm_zLim hb1 hw).1
    have hp := (phi0Uhp_norm_bounds hb1 hw).2.1.trans (mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ hr1))
    have hu' := (hpt w hw).2.2.2.1.trans (mul_le_of_le_one_right (by linarith) (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)))
    have hv' := (hv'_23 w hw r').trans (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)))
    have hG := ((hpt w hw).2.2.2.2.2 r').2.2.2.2.trans (mul_le_of_le_one_right hCG_nn (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)))
    rw [norm_mul]; unfold U0Sol
    exact mul_le_mul ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hp hu')) hv')) hG (norm_nonneg _) (by positivity)
  have hv'_eq_opB : ∀ s ∈ uhp, ∀ r : ZMod 3,
      deriv (fun w => v0Sol P b (u0Sol P b) w r) s = opB P (fun w r' => U0Sol P b w r' * G0Sol P b w r') s r := fun s hs r => by
    have hrhs_c : ContinuousOn (fun w => opB P (fun z r' => U0Sol P b z r' * G0Sol P b z r') w r) uhp := by
      unfold opB synth3
      have hm_c : ∀ l : ZMod 3, ContinuousOn (opK (P.K_B l) (fun z => mode3 (fun r' => U0Sol P b z r' * G0Sol P b z r') l)) uhp := fun l => by
        refine (opK_uhp_cont_holo_deriv (B := (4 / 3 + C_u + 8 * C_v) * C_G) (P.rapid_B l) ?_ ?_).1
        · unfold mode3
          exact ((((continuousOn_const.mul ((hcont_U 0).mul (hcont_G 0))).add
            (continuousOn_const.mul ((hcont_U 1).mul (hcont_G 1)))).add
            (continuousOn_const.mul ((hcont_U 2).mul (hcont_G 2)))).div_const (3 : ℂ))
        · intro w hw
          exact ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
            ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r' => hUG_b_const w hw r')
      exact (((continuousOn_const.mul (hm_c 0)).add (continuousOn_const.mul (hm_c 1))).add (continuousOn_const.mul (hm_c 2)))
    refine eqOn_uhp_of_eqOn_openUhp0 (hcont_v' r) hrhs_c (fun z hz => ?_) s hs
    have hmode_d : ∀ l : ZMod 3, HasDerivAt
        (opK (P.K_B l) (fun w => mode3 (fun r' => Complex.I * G0Sol P b w r') l))
        (opK (P.K_B l) (fun w => mode3 (fun r' => -(U0Sol P b w r' * G0Sol P b w r')) l) z) z := fun l => by
      have hg_c : ContinuousOn (fun w => mode3 (fun r' => Complex.I * G0Sol P b w r') l) uhp := by
        unfold mode3
        exact ((((continuousOn_const.mul (continuousOn_const.mul (hcont_G 0))).add
          (continuousOn_const.mul (continuousOn_const.mul (hcont_G 1)))).add
          (continuousOn_const.mul (continuousOn_const.mul (hcont_G 2)))).div_const (3 : ℂ))
      have hg_b : ∀ w ∈ uhp, ‖mode3 (fun r' => Complex.I * G0Sol P b w r') l‖ ≤ C_G := fun w hw => by
        have hr1 : 1 ≤ rho0 b w := hb1.trans (rho0_bounds_norm_zLim hb1 hw).1
        exact ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
          ((pi_norm_le_iff_of_nonneg hCG_nn).mpr fun r' => by
            rw [norm_mul, Complex.norm_I, one_mul]
            exact ((hpt w hw).2.2.2.2.2 r').2.2.2.2.trans (mul_le_of_le_one_right hCG_nn
              (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num))))
      have hg'_c : ContinuousOn (fun w => mode3 (fun r' => -(U0Sol P b w r' * G0Sol P b w r')) l) uhp := by
        unfold mode3
        exact ((((continuousOn_const.mul ((hcont_U 0).mul (hcont_G 0)).neg).add
          (continuousOn_const.mul ((hcont_U 1).mul (hcont_G 1)).neg)).add
          (continuousOn_const.mul ((hcont_U 2).mul (hcont_G 2)).neg)).div_const (3 : ℂ))
      have hg'_b : ∀ w ∈ uhp, ‖mode3 (fun r' => -(U0Sol P b w r' * G0Sol P b w r')) l‖ ≤ (4 / 3 + C_u + 8 * C_v) * C_G := fun w hw =>
        ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
          ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r' => by rw [norm_neg]; exact hUG_b_const w hw r')
      have hgd : ∀ w ∈ openUhp0, HasDerivAt (fun u => mode3 (fun r' => Complex.I * G0Sol P b u r') l)
          (mode3 (fun r' => -(U0Sol P b w r' * G0Sol P b w r')) l) w := fun w hw => by
        have hw_u := openUhp0_subset_uhp hw
        have h1 : ∀ r', HasDerivAt (fun u => Complex.I * G0Sol P b u r') (-(U0Sol P b w r' * G0Sol P b w r')) w := fun r' =>
          (((hpt w hw_u).2.2.2.2.2 r').2.1.const_mul Complex.I).congr_deriv (by
            calc Complex.I * (Complex.I * U0Sol P b w r' * G0Sol P b w r')
                = Complex.I ^ 2 * (U0Sol P b w r' * G0Sol P b w r') := by ring
              _ = -(U0Sol P b w r' * G0Sol P b w r') := by rw [Complex.I_sq]; ring)
        unfold mode3
        exact (((((h1 0).const_mul _).add ((h1 1).const_mul _)).add ((h1 2).const_mul _)).div_const (3 : ℂ))
      exact (opK_uhp_cont_holo_deriv (P.rapid_B l) hg_c hg_b).2.2 hg'_c hg'_b hgd z hz
    have h_opB_d : HasDerivAt (fun w => -opB P (fun u r' => Complex.I * G0Sol P b u r') w r)
        (opB P (fun u r' => U0Sol P b u r' * G0Sol P b u r') z r) z := by
      unfold opB synth3
      have h1 := ((((hmode_d 0).const_mul (eMode3 (0 * r))).add ((hmode_d 1).const_mul (eMode3 (1 * r)))).add
        ((hmode_d 2).const_mul (eMode3 (2 * r)))).neg
      refine h1.congr_deriv ?_
      have hneg_k : ∀ l, opK (P.K_B l) (fun w => mode3 (fun r' => -(U0Sol P b w r' * G0Sol P b w r')) l) z =
          -opK (P.K_B l) (fun w => mode3 (fun r' => U0Sol P b w r' * G0Sol P b w r') l) z := fun l => by
        unfold opK; rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        dsimp [mode3]; ring
      rw [hneg_k 0, hneg_k 1, hneg_k 2]; ring
    have hloc_eq : (fun w => v0Sol P b (u0Sol P b) w r) =ᶠ[𝓝 z]
        (fun w => -opB P (fun u r' => Complex.I * G0Sol P b u r') w r) :=
      Filter.eventually_of_mem (hopen_u.mem_nhds hz) fun w hw => ((hpt w (openUhp0_subset_uhp hw)).2.2.2.2.2 r).2.2.1
    exact (h_opB_d.congr_of_eventuallyEq hloc_eq).deriv
  -- Step 3: Two-step algebraic bootstrap: O_{2/3} -> O_{4/3} -> O_{5/3}
  have hv'_43 : ∀ s ∈ uhp, ∀ r : ZMod 3,
      ‖deriv (fun w => v0Sol P b (u0Sol P b) w r) s‖ ≤ C_v43 * (rho0 b s) ^ (-((4 : ℝ) / 3)) := fun s hs r => by
    rw [hv'_eq_opB s hs r]
    refine hB43 r hb1 (by positivity) hs fun w hw r' => ?_
    have hr_pos : 0 < rho0 b w := lt_of_lt_of_le zero_lt_one (hb1.trans (rho0_bounds_norm_zLim hb1 hw).1)
    have hr1 : 1 ≤ rho0 b w := hb1.trans (rho0_bounds_norm_zLim hb1 hw).1
    have hU23 : ‖U0Sol P b w r'‖ ≤ (4 / 3 + C_u + 8 * C_v) * (rho0 b w) ^ (-((2 : ℝ) / 3)) := by
      have hp : ‖phi0Uhp b w‖ ≤ (4 / 3 : ℝ) * (rho0 b w) ^ (-((2 : ℝ) / 3)) :=
        (phi0Uhp_norm_bounds hb1 hw).2.1.trans (mul_le_mul_of_nonneg_left (by
          rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by norm_num))
      have hu' : ‖u0Sol' P b w‖ ≤ C_u * (rho0 b w) ^ (-((2 : ℝ) / 3)) :=
        (hpt w hw).2.2.2.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by linarith))
      unfold U0Sol
      have h1 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hp hu')) (hv'_23 w hw r'))
      linarith
    rw [norm_mul]
    calc ‖U0Sol P b w r'‖ * ‖G0Sol P b w r'‖
        ≤ ((4 / 3 + C_u + 8 * C_v) * (rho0 b w) ^ (-((2 : ℝ) / 3))) * (C_G * (rho0 b w) ^ (-((2 : ℝ) / 3))) :=
          mul_le_mul hU23 ((hpt w hw).2.2.2.2.2 r').2.2.2.2 (norm_nonneg _)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hr_pos.le _))
      _ = ((4 / 3 + C_u + 8 * C_v) * C_G) * ((rho0 b w) ^ (-((2 : ℝ) / 3)) * (rho0 b w) ^ (-((2 : ℝ) / 3))) := by ring
      _ = ((4 / 3 + C_u + 8 * C_v) * C_G) * (rho0 b w) ^ (-((4 : ℝ) / 3)) := by
          rw [← Real.rpow_add hr_pos]; congr 2; norm_num
  have hv'_53 : ∀ s ∈ uhp, ∀ r : ZMod 3,
      ‖deriv (fun w => v0Sol P b (u0Sol P b) w r) s‖ ≤ C_v' * (rho0 b s) ^ (-((5 : ℝ) / 3)) := fun s hs r => by
    rw [hv'_eq_opB s hs r]
    refine hB53 r hb1 (by positivity) hs fun w hw r' => ?_
    have hr_pos : 0 < rho0 b w := lt_of_lt_of_le zero_lt_one (hb1.trans (rho0_bounds_norm_zLim hb1 hw).1)
    have hr1 : 1 ≤ rho0 b w := hb1.trans (rho0_bounds_norm_zLim hb1 hw).1
    have hU1 : ‖U0Sol P b w r'‖ ≤ (4 / 3 + C_u + C_v43) * (rho0 b w) ^ (-(1 : ℝ)) := by
      have hp : ‖phi0Uhp b w‖ ≤ (4 / 3 : ℝ) * (rho0 b w) ^ (-(1 : ℝ)) := by
        simpa [Real.rpow_neg_one] using (phi0Uhp_norm_bounds hb1 hw).2.1
      have hu' : ‖u0Sol' P b w‖ ≤ C_u * (rho0 b w) ^ (-(1 : ℝ)) :=
        (hpt w hw).2.2.2.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by linarith))
      have hv1 : ‖deriv (fun z => v0Sol P b (u0Sol P b) z r') w‖ ≤ C_v43 * (rho0 b w) ^ (-(1 : ℝ)) :=
        (hv'_43 w hw r').trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by positivity))
      unfold U0Sol
      have h1 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hp hu')) hv1)
      linarith
    rw [norm_mul]
    calc ‖U0Sol P b w r'‖ * ‖G0Sol P b w r'‖
        ≤ ((4 / 3 + C_u + C_v43) * (rho0 b w) ^ (-(1 : ℝ))) * (C_G * (rho0 b w) ^ (-((2 : ℝ) / 3))) :=
          mul_le_mul hU1 ((hpt w hw).2.2.2.2.2 r').2.2.2.2 (norm_nonneg _)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hr_pos.le _))
      _ = ((4 / 3 + C_u + C_v43) * C_G) * ((rho0 b w) ^ (-(1 : ℝ)) * (rho0 b w) ^ (-((2 : ℝ) / 3))) := by ring
      _ = ((4 / 3 + C_u + C_v43) * C_G) * (rho0 b w) ^ (-((5 : ℝ) / 3)) := by
          rw [← Real.rpow_add hr_pos]; congr 2; norm_num
  -- Step 4: Reflection symmetries for G0Sol and U0Sol
  have hrefl_GU : ∀ s ∈ uhp, ∀ r : ZMod 3,
      G0Sol P b (-starRingEnd ℂ s) (-r) = starRingEnd ℂ (G0Sol P b s r) ∧
      U0Sol P b (-starRingEnd ℂ s) (-r) = starRingEnd ℂ (U0Sol P b s r) := fun s hs r => by
    have hrf := hrefl hb_rf s hs
    have hz_rf : zLim b (-starRingEnd ℂ s) = starRingEnd ℂ (zLim b s) := by
      unfold zLim; simp [Complex.conj_ofReal, Complex.conj_I]
    have hzp_rf : zPowUhp b (-starRingEnd ℂ s) = starRingEnd ℂ (zPowUhp b s) := by
      have hz_slit := zLim_mem_slitPlane hb0_pos hs
      have hz_ne := Complex.slitPlane_ne_zero hz_slit
      have hzc_ne : zLim b (-starRingEnd ℂ s) ≠ 0 := by
        rw [hz_rf]; exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hz_ne
      have harg_ne : Complex.arg (zLim b s) ≠ Real.pi := fun h => by
        have ⟨h1, h2⟩ := Complex.arg_eq_pi_iff.mp h
        rcases Complex.mem_slitPlane_iff.mp hz_slit with hre | him
        · linarith
        · exact him h2
      unfold zPowUhp
      rw [Complex.cpow_def_of_ne_zero hzc_ne, Complex.cpow_def_of_ne_zero hz_ne, hz_rf,
        map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.log_conj _ harg_ne]
      simp [map_ofNat]
    have hG_rf : G0Sol P b (-starRingEnd ℂ s) (-r) = starRingEnd ℂ (G0Sol P b s r) := by
      unfold G0Sol gLim0
      rw [hzp_rf, hrf.1, hrf.2.2 r, ← conj_eMode3, map_mul, map_mul, ← Complex.exp_conj]
      congr 1; congr 1; simp [Complex.conj_I]; ring
    have hv'_rf : deriv (fun w => v0Sol P b (u0Sol P b) w (-r)) (-starRingEnd ℂ s) =
        starRingEnd ℂ (deriv (fun w => v0Sol P b (u0Sol P b) w r) s) := by
      have hsr : -starRingEnd ℂ s ∈ uhp := by change 0 ≤ (-starRingEnd ℂ s).im; simp; exact hs
      have h1 := ((hpt (-starRingEnd ℂ s) hsr).2.2.2.2.2 (-r)).1
      have h2 : HasDerivAt (fun w : ℂ => -starRingEnd ℂ (v0Sol P b (u0Sol P b) (-starRingEnd ℂ w) (-r)))
          (starRingEnd ℂ (deriv (fun w => v0Sol P b (u0Sol P b) w (-r)) (-starRingEnd ℂ s))) s := by
        rw [hasDerivAt_iff_tendsto_slope_zero] at h1 ⊢
        have hnegc : Tendsto (fun t : ℂ => -starRingEnd ℂ t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using ((Complex.continuous_conj.tendsto 0).neg).mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => by simpa using ht)
        refine ((Complex.continuous_conj.tendsto _).comp (h1.comp hnegc)).congr fun t => ?_
        dsimp only [Function.comp]
        rw [show -(starRingEnd ℂ) s + -(starRingEnd ℂ) t = -(starRingEnd ℂ) (s + t) by simp [map_add]; ring]
        simp only [smul_eq_mul, map_mul, map_inv₀, map_neg, map_sub,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      have h3 : (fun w => v0Sol P b (u0Sol P b) w r) =ᶠ[𝓝 s]
          (fun w => -starRingEnd ℂ (v0Sol P b (u0Sol P b) (-starRingEnd ℂ w) (-r))) := by
        filter_upwards [hU_open.mem_nhds (huhp_sub hs)] with w hw
        have hw1 : w + Complex.I ∈ uhp := openUhp0_subset_uhp (hsh_mem w hw)
        have hw1_r : -starRingEnd ℂ w + Complex.I = -starRingEnd ℂ (w + Complex.I) := by
          simp [Complex.conj_I]; ring
        have h_eq1 : v0Sol P b (u0Sol P b) w r = v0Sol P (b - 1) (u0Sol P (b - 1)) (w + Complex.I) r := by
          simpa [sub_add_cancel] using (uhp_shift_all_im P (b - 1) w).2.2 r
        have h_eq2 : v0Sol P b (u0Sol P b) (-starRingEnd ℂ w) (-r) =
            v0Sol P (b - 1) (u0Sol P (b - 1)) (-starRingEnd ℂ w + Complex.I) (-r) := by
          simpa [sub_add_cancel] using (uhp_shift_all_im P (b - 1) (-starRingEnd ℂ w)).2.2 (-r)
        have hrf_w := (hrefl hb'_rf (w + Complex.I) hw1).2.2 r
        rw [h_eq1, h_eq2, hw1_r, hrf_w, map_neg, Complex.conj_conj, neg_neg]
      have h4 := (h2.congr_of_eventuallyEq h3).unique ((hpt s hs).2.2.2.2.2 r).1
      have := congrArg (starRingEnd ℂ) h4; simpa using this
    refine ⟨hG_rf, ?_⟩
    unfold U0Sol phi0Uhp
    rw [hz_rf, hrf.2.1, hv'_rf]; simp [map_div₀, map_mul, map_add, map_ofNat]
  refine ⟨hcont_u, hcont_u', hcont_v, hcont_v', hcont_G, hcont_U, fun s hs => ?_⟩
  have hr1 : 1 ≤ rho0 b s := hb1.trans (rho0_bounds_norm_zLim hb1 hs).1
  have hp_s := hpt s hs
  refine ⟨hp_s.1, hp_s.2.1, hp_s.2.2.1, hp_s.2.2.2.1, hp_s.2.2.2.2.1, fun r => ?_⟩
  have hpr := hp_s.2.2.2.2.2 r
  have hU_b : ‖U0Sol P b s r‖ ≤ C_U * (rho0 b s) ^ (-(1 : ℝ)) := by
    have hp : ‖phi0Uhp b s‖ ≤ (4 / 3 : ℝ) * (rho0 b s) ^ (-(1 : ℝ)) := by
      simpa [Real.rpow_neg_one] using (phi0Uhp_norm_bounds hb1 hs).2.1
    have hu' : ‖u0Sol' P b s‖ ≤ C_u * (rho0 b s) ^ (-(1 : ℝ)) :=
      hp_s.2.2.2.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by linarith))
    have hv' : ‖deriv (fun w => v0Sol P b (u0Sol P b) w r) s‖ ≤ C_v' * (rho0 b s) ^ (-(1 : ℝ)) :=
      (hv'_53 s hs r).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by positivity))
    unfold U0Sol C_U
    have h1 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hp hu')) hv')
    linarith
  exact ⟨hpr.1, hpr.2.1, hpr.2.2.1, hv'_eq_opB s hs r, hpr.2.2.2.1, hv'_53 s hs r, hpr.2.2.2.2, hU_b,
    (hrefl_GU s hs r).1, (hrefl_GU s hs r).2⟩

end R01
end Splitting
end SmallParameterStandardMap
