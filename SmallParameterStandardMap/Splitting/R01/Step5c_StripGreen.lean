module

public import SmallParameterStandardMap.Splitting.R01.Step5c_StripInnerGreen

@[expose] public section

/-! # `R01` Stage 5c (Part 2): Scalar Linearized Pendulum Green's Inverse on `stripS a b` (`R01` L113–118) -/
namespace SmallParameterStandardMap
namespace Splitting
namespace R01
open Set Filter Metric MeasureTheory
open scoped Topology Interval

noncomputable def quotStrip (a : ℝ) (F : ℂ → ℂ) (t : ℂ) : ℂ :=
  Complex.wedgeIntegral 0 t (quotDerivStrip a F)
noncomputable def scalarGreenStrip (a : ℝ) (F : ℂ → ℂ) (t : ℂ) : ℂ :=
  phiStrip a t * quotStrip a F t
noncomputable def scalarGreenStripDeriv (a : ℝ) (F : ℂ → ℂ) (t : ℂ) : ℂ :=
  (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t)) * quotStrip a F t +
    (phiStrip a t)⁻¹ * innerGreenStrip a F t

private def C_u_strip : ℝ := (2 : ℝ) ^ 95
private def C_G_strip : ℝ := (2 : ℝ) ^ 120

private lemma scalarGreenStrip_pos_bounds {a b C_F : ℝ} {F : ℂ → ℂ} {t : ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2) (hCF : 0 ≤ C_F)
    (ht : t ∈ stripS a b) (htre : 0 ≤ t.re)
    (hinner_bound : ∀ w ∈ stripS a b,
      ‖innerGreenStrip a F w‖ ≤ (C_in_strip * C_F) * (rhoS a w) ^ (-(10 : ℝ) / 3) * tailL a w)
    (hinner_exp : ∀ {w : ℂ}, w ∈ stripS a b → 1 ≤ a * w.re →
      ‖innerGreenStrip a F w‖ ≤ 4 * C_F * Real.exp (-a * w.re) * a ^ ((10 : ℝ) / 3) * tailL a w)
    (hqd_le1 : ∀ {w : ℂ}, w ∈ stripS a b → a * |w.re| ≤ 1 →
      ‖quotDerivStrip a F w‖ ≤ (K_0_strip * C_F) * (rhoS a w) ^ (-(4 : ℝ) / 3) * tailL a w)
    (hqd_ge1 : ∀ {w : ℂ}, w ∈ stripS a b → 1 ≤ a * w.re →
      ‖quotDerivStrip a F w‖ ≤ 9 * C_F * a ^ ((4 : ℝ) / 3) * Real.exp (a * w.re) * tailL a w)
    (hqd_real_nonneg : ∀ {x : ℝ}, 0 ≤ x →
      ‖quotDerivStrip a F (x : ℂ)‖ ≤
        (K_0_strip * C_F) * a ^ ((4 : ℝ) / 3) * Real.exp (a * x) * tailL a (x : ℂ)) :
    ‖scalarGreenStrip a F t‖ ≤ (C_u_strip * C_F) * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t ∧
    ‖scalarGreenStripDeriv a F t‖ ≤ (C_u_strip * C_F) * (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t := by
  have hK0_pos : 0 < K_0_strip := by unfold K_0_strip C_in_strip; positivity
  have hCin_pos : 0 < C_in_strip := by unfold C_in_strip; positivity
  have hr_pos := rhoS_pos ha hb hab ht
  have ht_nn := (tailL_pos ha.le t).le
  have him_ub : |t.im| ≤ 2 * a⁻¹ := by
    have h1 : |t.im| ≤ Real.pi / (2 * a) := (mem_stripS.mp ht).trans (by linarith [lt_of_lt_of_le zero_lt_one hb])
    exact h1.trans ((div_le_iff₀ (by positivity)).mpr
      (by rw [show 2 * a⁻¹ * (2 * a) = 4 * (a⁻¹ * a) by ring, inv_mul_cancel₀ ha.ne']; linarith [Real.pi_lt_four]))
  rcases le_total (a * t.re) 1 with hat | hat
  · -- Subcase A: `0 ≤ a * t.re ≤ 1`
    have htail_lb : 1 ≤ 256 * tailL a t := by
      unfold tailL; rw [abs_of_nonneg htre]
      have hp : (1 + a * t.re) ^ 8 ≤ 256 :=
        (pow_le_pow_left₀ (by positivity) (by linarith : 1 + a * t.re ≤ 2) 8).trans_eq (by norm_num)
      exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith)
    have ha_le_rho : a ^ ((1 : ℝ) / 3) ≤ (rhoS a t) ^ (-(1 : ℝ) / 3) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hr_pos (rhoS_le_inv_a a t) (by norm_num : -(1 : ℝ) / 3 ≤ 0)
      rwa [one_div, Real.inv_rpow ha.le, show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring,
        Real.rpow_neg ha.le, inv_inv, show -((1 : ℝ) / 3) = -(1 : ℝ) / 3 by ring] at h1
    have hQ_h : ‖∫ x : ℝ in (0 : ℝ)..t.re, quotDerivStrip a F (x : ℂ)‖ ≤
        (4 * K_0_strip * C_F) * (rhoS a t) ^ (-(1 : ℝ) / 3) := by
      have he1 : Real.exp 1 ≤ 4 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have hp : Real.exp 1 * (Real.exp (-1 / 2)) ^ 2 = 1 := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, show (1 : ℝ) + (-1 / 2 + -1 / 2) = 0 by ring, Real.exp_zero]
        nlinarith [Real.exp_pos 1, show (1 / 4 : ℝ) ≤ (Real.exp (-1 / 2)) ^ 2 by nlinarith]
      have h1 : ‖∫ x : ℝ in (0 : ℝ)..t.re, quotDerivStrip a F (x : ℂ)‖ ≤
          ((4 * K_0_strip * C_F) * a ^ ((4 : ℝ) / 3)) * |t.re - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [uIoc_of_le htre] at hx
        have hexp_le : Real.exp (a * x) ≤ 4 := (Real.exp_le_exp.mpr (by nlinarith [hx.2])).trans he1
        calc ‖quotDerivStrip a F (x : ℂ)‖
            ≤ (K_0_strip * C_F) * a ^ ((4 : ℝ) / 3) * Real.exp (a * x) * tailL a (x : ℂ) :=
              hqd_real_nonneg hx.1.le
          _ ≤ (K_0_strip * C_F) * a ^ ((4 : ℝ) / 3) * 4 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
                (tailL_le_one ha.le _) (tailL_pos ha.le _).le (by positivity)
          _ = (4 * K_0_strip * C_F) * a ^ ((4 : ℝ) / 3) := by ring
      have htre_le : |t.re - 0| ≤ a⁻¹ := by
        rw [sub_zero, abs_of_nonneg htre, inv_eq_one_div, le_div_iff₀ ha]; linarith
      calc ‖∫ x : ℝ in (0 : ℝ)..t.re, quotDerivStrip a F (x : ℂ)‖
          ≤ ((4 * K_0_strip * C_F) * a ^ ((4 : ℝ) / 3)) * a⁻¹ :=
            h1.trans (mul_le_mul_of_nonneg_left htre_le (by positivity))
        _ = (4 * K_0_strip * C_F) * a ^ ((1 : ℝ) / 3) := by
            rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 2; norm_num
        _ ≤ (4 * K_0_strip * C_F) * (rhoS a t) ^ (-(1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left ha_le_rho (by positivity)
    have hQ_v : ‖∫ y : ℝ in (0 : ℝ)..t.im, quotDerivStrip a F ((t.re : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (5 * K_0_strip * C_F) * (rhoS a t) ^ (-(1 : ℝ) / 3) := by
      set r := |t.im|
      have hr_nn : 0 ≤ r := abs_nonneg _
      have hpt : ∀ u ∈ Ioc (0 : ℝ) r, ∀ s : ℝ, |s| = 1 →
          ‖quotDerivStrip a F ((t.re : ℂ) + ((s * u : ℝ) : ℂ) * Complex.I)‖ ≤
            (K_0_strip * C_F) * (a ^ ((4 : ℝ) / 3) + (rhoS a t + (r - u)) ^ (-(4 : ℝ) / 3)) := by
        intro u hu s hs1
        set w := (t.re : ℂ) + ((s * u : ℝ) : ℂ) * Complex.I
        have hw_im : |w.im| = u := by simp [w, abs_mul, hs1, abs_of_pos hu.1]
        have hw_mem : w ∈ stripS a b := by rw [mem_stripS, hw_im]; exact hu.2.trans ht
        have hrw_pos := rhoS_pos ha hb hab hw_mem
        have h1 := (hqd_le1 hw_mem (by simpa [w, abs_of_nonneg htre] using hat)).trans
          (mul_le_mul_of_nonneg_left (tailL_le_one ha.le w) (by positivity))
        rw [mul_one] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        set B := Real.pi / (2 * a) - u + |t.re|
        have hB_lb : rhoS a t + (r - u) ≤ B := by
          have h2 : rhoS a t ≤ Real.pi / (2 * a) - r + |t.re| := min_le_right _ _
          dsimp [B]; linarith
        have hB_pos : 0 < B := lt_of_lt_of_le (by linarith [hu.2]) hB_lb
        have hm1 := min_rpow_neg_le_add (one_div_pos.mpr ha) hB_pos ((4 : ℝ) / 3)
        have heq_rho : rhoS a w = min (1 / a) B := by unfold rhoS; rw [hw_im]; simp [w, B]
        rw [← heq_rho, one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv,
          show -((4 : ℝ) / 3) = -(4 : ℝ) / 3 by ring] at hm1
        exact hm1.trans (add_le_add le_rfl
          (Real.rpow_le_rpow_of_nonpos (by linarith [hu.2]) hB_lb (by norm_num : -(4 : ℝ) / 3 ≤ 0)))
      let maj : ℝ → ℝ := fun u =>
        (K_0_strip * C_F) * (a ^ ((4 : ℝ) / 3) + (rhoS a t + (r - u)) ^ (-(4 : ℝ) / 3))
      have hmaj_cont : ContinuousOn (fun u : ℝ => (rhoS a t + (r - u)) ^ (-(4 : ℝ) / 3)) [[(0 : ℝ), r]] := by
        refine ContinuousOn.rpow_const
          (continuousOn_const.add (continuousOn_const.sub continuousOn_id)) fun u hu => Or.inl ?_
        rw [uIcc_of_le hr_nn] at hu; linarith [hu.2]
      have hmaj_int : IntervalIntegrable maj volume 0 r :=
        ((continuousOn_const.add hmaj_cont).const_mul _).intervalIntegrable
      have hnorm_le_maj : ‖∫ y : ℝ in (0 : ℝ)..t.im, quotDerivStrip a F ((t.re : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          ∫ u : ℝ in (0 : ℝ)..r, maj u := by
        rcases le_total (0 : ℝ) t.im with him | him
        · have hr_eq : t.im = r := (abs_of_nonneg him).symm
          rw [hr_eq]
          refine intervalIntegral.norm_integral_le_of_norm_le hr_nn ?_ hmaj_int
          exact Eventually.of_forall fun u hu => by simpa [maj, one_mul] using hpt u hu 1 (by norm_num)
        · have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := r)
            (fun y : ℝ => quotDerivStrip a F ((t.re : ℂ) + (y : ℂ) * Complex.I))
          rw [neg_zero, show -r = t.im by dsimp [r]; rw [abs_of_nonpos him]; ring,
            intervalIntegral.integral_symm 0 t.im] at hc
          have hneg : (∫ y : ℝ in (0 : ℝ)..t.im, quotDerivStrip a F ((t.re : ℂ) + (y : ℂ) * Complex.I)) =
              -(∫ u : ℝ in (0 : ℝ)..r, quotDerivStrip a F ((t.re : ℂ) + ((-u : ℝ) : ℂ) * Complex.I)) := by
            linear_combination hc
          rw [hneg, norm_neg]
          refine intervalIntegral.norm_integral_le_of_norm_le hr_nn ?_ hmaj_int
          exact Eventually.of_forall fun u hu => by simpa [maj, neg_one_mul] using hpt u hu (-1) (by norm_num)
      have hint_rpow : (∫ u : ℝ in (0 : ℝ)..r, (rhoS a t + (r - u)) ^ (-(4 : ℝ) / 3)) ≤
          3 * (rhoS a t) ^ (-(1 : ℝ) / 3) := by
        let P : ℝ → ℝ := fun u => 3 * (rhoS a t + (r - u)) ^ (-(1 : ℝ) / 3)
        have hdP : ∀ u ∈ [[(0 : ℝ), r]], HasDerivAt P ((rhoS a t + (r - u)) ^ (-(4 : ℝ) / 3)) u := by
          intro u hu; rw [uIcc_of_le hr_nn] at hu
          have hpos : 0 < rhoS a t + (r - u) := by linarith [hu.2]
          have hlin : HasDerivAt (fun x : ℝ => rhoS a t + (r - x)) (-1 : ℝ) u := by
            simpa using ((hasDerivAt_id u).const_sub r).const_add (rhoS a t)
          refine ((hlin.rpow_const (p := -(1 : ℝ) / 3) (Or.inl hpos.ne')).const_mul 3).congr_deriv ?_
          rw [show -(1 : ℝ) / 3 - 1 = -(4 : ℝ) / 3 by norm_num]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdP hmaj_cont.intervalIntegrable]
        dsimp [P]; rw [sub_self, add_zero, sub_zero]
        linarith [Real.rpow_nonneg (by positivity : 0 ≤ rhoS a t + r) (-(1 : ℝ) / 3)]
      calc ‖∫ y : ℝ in (0 : ℝ)..t.im, quotDerivStrip a F ((t.re : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ ∫ u : ℝ in (0 : ℝ)..r, maj u := hnorm_le_maj
        _ = (K_0_strip * C_F) * (r * a ^ ((4 : ℝ) / 3) +
              ∫ u : ℝ in (0 : ℝ)..r, (rhoS a t + (r - u)) ^ (-(4 : ℝ) / 3)) := by
            dsimp [maj]
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add intervalIntegrable_const hmaj_cont.intervalIntegrable,
              intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ (5 * K_0_strip * C_F) * (rhoS a t) ^ (-(1 : ℝ) / 3) := by
            have hra : r * a ^ ((4 : ℝ) / 3) ≤ 2 * (rhoS a t) ^ (-(1 : ℝ) / 3) := by
              calc r * a ^ ((4 : ℝ) / 3) ≤ (2 * a⁻¹) * a ^ ((4 : ℝ) / 3) :=
                    mul_le_mul_of_nonneg_right him_ub (by positivity)
                _ = 2 * a ^ ((1 : ℝ) / 3) := by
                    rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 2; norm_num
                _ ≤ 2 * (rhoS a t) ^ (-(1 : ℝ) / 3) := by linarith
            nlinarith [mul_nonneg hK0_pos.le hCF, Real.rpow_nonneg hr_pos.le (-(1 : ℝ) / 3)]
    have hQ_ub : ‖quotStrip a F t‖ ≤ (2304 * K_0_strip * C_F) * (rhoS a t) ^ (-(1 : ℝ) / 3) * tailL a t := by
      have h1 : ‖quotStrip a F t‖ ≤ (9 * K_0_strip * C_F) * (rhoS a t) ^ (-(1 : ℝ) / 3) := by
        unfold quotStrip; rw [wedgeIntegral_zero_apply]
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_I, one_mul]; linarith
      calc ‖quotStrip a F t‖
          ≤ ((9 * K_0_strip * C_F) * (rhoS a t) ^ (-(1 : ℝ) / 3)) * 1 := by rw [mul_one]; exact h1
        _ ≤ ((9 * K_0_strip * C_F) * (rhoS a t) ^ (-(1 : ℝ) / 3)) * (256 * tailL a t) :=
            mul_le_mul_of_nonneg_left htail_lb (by positivity)
        _ = (2304 * K_0_strip * C_F) * (rhoS a t) ^ (-(1 : ℝ) / 3) * tailL a t := by ring
    have hp_amp := phiStrip_amplitude_and_deriv_bounds ha hb hab ht
    constructor
    · unfold scalarGreenStrip; rw [norm_mul]
      calc ‖phiStrip a t‖ * ‖quotStrip a F t‖
          ≤ (6 * (rhoS a t)⁻¹) * ((2304 * K_0_strip * C_F) * (rhoS a t) ^ (-(1 : ℝ) / 3) * tailL a t) :=
            mul_le_mul (base_separatrix_strip_bounds ha hb hab ht).2.2 hQ_ub (norm_nonneg _) (by positivity)
        _ = (13824 * K_0_strip * C_F) * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t := by
            rw [← Real.rpow_neg_one, show (6 * (rhoS a t) ^ (-1 : ℝ)) *
              ((2304 * K_0_strip * C_F) * (rhoS a t) ^ (-(1 : ℝ) / 3) * tailL a t) =
              (13824 * K_0_strip * C_F) * ((rhoS a t) ^ (-1 : ℝ) * (rhoS a t) ^ (-(1 : ℝ) / 3)) * tailL a t by ring,
              ← Real.rpow_add hr_pos]
            congr 3; norm_num
        _ ≤ (C_u_strip * C_F) * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t := by
            have hc_le : 13824 * K_0_strip ≤ C_u_strip := by unfold C_u_strip K_0_strip C_in_strip; norm_num
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc_le hCF) (Real.rpow_nonneg hr_pos.le _)) ht_nn
    · unfold scalarGreenStripDeriv
      have hphi'_ub : ‖-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t)‖ ≤
          (972 * (8 : ℝ) ^ 8) * (rhoS a t) ^ (-(2 : ℝ)) :=
        hp_amp.2.2.2.1.trans ((mul_le_mul_of_nonneg_left (tailL_le_one ha.le t) (by positivity)).trans_eq (mul_one _))
      have hp_inv : ‖(phiStrip a t)⁻¹‖ ≤ 14 * rhoS a t := by
        rw [norm_inv]
        calc (‖phiStrip a t‖)⁻¹ ≤ ((1 / 14 : ℝ) * (rhoS a t)⁻¹)⁻¹ :=
              inv_anti₀ (by positivity) (hp_amp.1 (by rwa [abs_of_nonneg htre]))
          _ = 14 * rhoS a t := by field_simp [hr_pos.ne']
      have ht1 : ‖(-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t)) * quotStrip a F t‖ ≤
          ((972 * (8 : ℝ) ^ 8) * 2304 * K_0_strip * C_F) * (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t := by
        rw [norm_mul]
        calc _ ≤ ((972 * (8 : ℝ) ^ 8) * (rhoS a t) ^ (-(2 : ℝ))) *
                ((2304 * K_0_strip * C_F) * (rhoS a t) ^ (-(1 : ℝ) / 3) * tailL a t) :=
              mul_le_mul hphi'_ub hQ_ub (norm_nonneg _) (by positivity)
          _ = ((972 * (8 : ℝ) ^ 8) * 2304 * K_0_strip * C_F) *
                ((rhoS a t) ^ (-(2 : ℝ)) * (rhoS a t) ^ (-(1 : ℝ) / 3)) * tailL a t := by ring
          _ = _ := by rw [← Real.rpow_add hr_pos]; congr 3; norm_num
      have ht2 : ‖(phiStrip a t)⁻¹ * innerGreenStrip a F t‖ ≤
          (14 * C_in_strip * C_F) * (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t := by
        rw [norm_mul]
        calc _ ≤ (14 * rhoS a t) * ((C_in_strip * C_F) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t) :=
              mul_le_mul hp_inv (hinner_bound t ht) (norm_nonneg _) (by positivity)
          _ = (14 * C_in_strip * C_F) * ((rhoS a t) ^ (1 : ℝ) * (rhoS a t) ^ (-(10 : ℝ) / 3)) * tailL a t := by
              rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hr_pos]; congr 3; norm_num
      have hsum_c : (972 * (8 : ℝ) ^ 8) * 2304 * K_0_strip + 14 * C_in_strip ≤ C_u_strip := by
        unfold C_u_strip K_0_strip C_in_strip; norm_num
      refine ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans ?_
      calc _ = (((972 * (8 : ℝ) ^ 8) * 2304 * K_0_strip + 14 * C_in_strip) * C_F) *
              (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t := by ring
        _ ≤ (C_u_strip * C_F) * (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsum_c hCF) (Real.rpow_nonneg hr_pos.le _)) ht_nn
  · -- Subcase B: `1 ≤ a * t.re`
    have hrho_t : rhoS a t = 1 / a := rhoS_eq_one_div_of_ge_one ha hb ht (by rwa [abs_of_nonneg htre])
    have hrho_p : ∀ p : ℝ, (rhoS a t) ^ (-p) = a ^ p := fun p => by
      rw [hrho_t, one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
    have hQ_h : ‖∫ x : ℝ in (0 : ℝ)..t.re, quotDerivStrip a F (x : ℂ)‖ ≤
        (K_0_strip * C_F * a ^ ((4 : ℝ) / 3)) *
          (t.re * Real.exp (a * t.re / 2) + 256 * tailL a t * a⁻¹ * Real.exp (a * t.re)) := by
      let maj_x : ℝ → ℝ := fun x =>
        (K_0_strip * C_F * a ^ ((4 : ℝ) / 3)) *
          (Real.exp (a * t.re / 2) + (256 * tailL a t) * Real.exp (a * x))
      have hexp_cont : Continuous (fun x : ℝ => Real.exp (a * x)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hmaj_int : IntervalIntegrable maj_x volume 0 t.re :=
        ((continuous_const.add (hexp_cont.const_mul _)).const_mul _).intervalIntegrable 0 t.re
      have h1 : ‖∫ x : ℝ in (0 : ℝ)..t.re, quotDerivStrip a F (x : ℂ)‖ ≤ ∫ x : ℝ in (0 : ℝ)..t.re, maj_x x := by
        refine intervalIntegral.norm_integral_le_of_norm_le htre (Eventually.of_forall fun x hx => ?_) hmaj_int
        have hx_pos : 0 < x := hx.1
        refine (hqd_real_nonneg hx_pos.le).trans ?_
        dsimp [maj_x]; rw [mul_assoc ((K_0_strip * C_F) * a ^ ((4 : ℝ) / 3))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total x (t.re / 2) with hx2 | hx2
        · have h_l : Real.exp (a * x) * tailL a (x : ℂ) ≤ Real.exp (a * t.re / 2) :=
            (mul_le_mul_of_nonneg_left (tailL_le_one ha.le _) (Real.exp_pos _).le).trans
              (by rw [mul_one]; exact Real.exp_le_exp.mpr (by nlinarith))
          linarith [mul_nonneg (by positivity : 0 ≤ 256 * tailL a t) (Real.exp_pos (a * x)).le]
        · have h_r : tailL a (x : ℂ) ≤ 256 * tailL a t := by
            unfold tailL; simp only [Complex.ofReal_re, abs_of_pos hx_pos, abs_of_nonneg htre]
            have hp : (1 + a * t.re) ^ 8 ≤ 256 * (1 + a * x) ^ 8 :=
              (pow_le_pow_left₀ (by positivity) (by nlinarith : 1 + a * t.re ≤ 2 * (1 + a * x)) 8).trans_eq (by ring)
            rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          linarith [mul_le_mul_of_nonneg_right h_r (Real.exp_pos (a * x)).le, Real.exp_pos (a * t.re / 2)]
      have hexp_int_r : (∫ x : ℝ in (0 : ℝ)..t.re, Real.exp (a * x)) ≤ a⁻¹ * Real.exp (a * t.re) := by
        let Q : ℝ → ℝ := fun x => a⁻¹ * Real.exp (a * x)
        have hdQ : ∀ x ∈ [[(0 : ℝ), t.re]], HasDerivAt Q (Real.exp (a * x)) x := fun x _ => by
          have hlin : HasDerivAt (fun s : ℝ => a * s) a x := by simpa using (hasDerivAt_id x).const_mul a
          exact (hlin.exp.const_mul a⁻¹).congr_deriv (by field_simp [ha.ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdQ (hexp_cont.intervalIntegrable 0 t.re)]
        dsimp [Q]; linarith [mul_nonneg (inv_nonneg.mpr ha.le) (Real.exp_pos (a * 0)).le]
      refine h1.trans ?_; dsimp [maj_x]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const ((hexp_cont.intervalIntegrable 0 t.re).const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [mul_le_mul_of_nonneg_left hexp_int_r (by positivity : 0 ≤ 256 * tailL a t)]
    have hQ_v : ‖∫ y : ℝ in (0 : ℝ)..t.im, quotDerivStrip a F ((t.re : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        18 * C_F * a ^ ((1 : ℝ) / 3) * Real.exp (a * t.re) * tailL a t := by
      have h1 : ‖∫ y : ℝ in (0 : ℝ)..t.im, quotDerivStrip a F ((t.re : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (9 * C_F * a ^ ((4 : ℝ) / 3) * Real.exp (a * t.re) * tailL a t) * |t.im - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        have hw_mem : (t.re : ℂ) + (y : ℂ) * Complex.I ∈ stripS a b := by
          rw [mem_stripS]; simpa using (abs_le_of_mem_uIcc_zero (uIoc_subset_uIcc hy)).trans ht
        exact (hqd_ge1 hw_mem (by simpa using hat)).trans_eq (by unfold tailL; simp)
      rw [sub_zero] at h1
      calc _ ≤ (9 * C_F * a ^ ((4 : ℝ) / 3) * Real.exp (a * t.re) * tailL a t) * (2 * a⁻¹) :=
            h1.trans (mul_le_mul_of_nonneg_left him_ub (by positivity))
        _ = 18 * C_F * (a ^ ((4 : ℝ) / 3) * a⁻¹) * Real.exp (a * t.re) * tailL a t := by ring
        _ = 18 * C_F * a ^ ((1 : ℝ) / 3) * Real.exp (a * t.re) * tailL a t := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 4; norm_num
    have hQ_ub : ‖quotStrip a F t‖ ≤ (K_0_strip * C_F * a ^ ((1 : ℝ) / 3)) *
        ((a * t.re) * Real.exp (a * t.re / 2) + 274 * tailL a t * Real.exp (a * t.re)) := by
      unfold quotStrip; rw [wedgeIntegral_zero_apply]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      have ha_split : a ^ ((4 : ℝ) / 3) = a ^ ((1 : ℝ) / 3) * a := by
        rw [← Real.rpow_add_one ha.ne']; congr 1; norm_num
      have hQ_h' := hQ_h.trans_eq (show _ = (K_0_strip * C_F * a ^ ((1 : ℝ) / 3)) *
          ((a * t.re) * Real.exp (a * t.re / 2) + 256 * tailL a t * Real.exp (a * t.re)) by
        rw [ha_split]; field_simp [ha.ne'])
      have h18_le : 18 * C_F * a ^ ((1 : ℝ) / 3) * Real.exp (a * t.re) * tailL a t ≤
          (K_0_strip * C_F * a ^ ((1 : ℝ) / 3)) * (18 * tailL a t * Real.exp (a * t.re)) := by
        have h1 : (1 : ℝ) ≤ K_0_strip := by unfold K_0_strip C_in_strip; norm_num
        calc _ = (1 * (C_F * a ^ ((1 : ℝ) / 3))) * (18 * tailL a t * Real.exp (a * t.re)) := by ring
          _ ≤ (K_0_strip * (C_F * a ^ ((1 : ℝ) / 3))) * (18 * tailL a t * Real.exp (a * t.re)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
          _ = _ := by ring
      linarith
    let C_tail : ℝ := 4 * (32 : ℝ) ^ 8 + 274
    have hu_exp_tail : ((a * t.re) * Real.exp (a * t.re / 2) + 274 * tailL a t * Real.exp (a * t.re)) *
        Real.exp (-a * t.re) ≤ C_tail * tailL a t := by
      set u := a * t.re
      have hu_nn : 0 ≤ u := by linarith
      rw [show -a * t.re = -u by dsimp [u]; ring,
        show ((u * Real.exp (u / 2) + 274 * tailL a t * Real.exp u) * Real.exp (-u)) =
          u * Real.exp (-(u / 2)) + 274 * tailL a t by
        rw [add_mul, mul_assoc u, ← Real.exp_add, mul_assoc (274 * tailL a t), ← Real.exp_add,
          show u / 2 + -u = -(u / 2) by ring, show u + -u = 0 by ring, Real.exp_zero, mul_one] ]
      have h1 : u * Real.exp (-(u / 2)) ≤ 4 * Real.exp (-(u / 4)) := by
        calc u * Real.exp (-(u / 2)) ≤ (4 * Real.exp (u / 4)) * Real.exp (-(u / 2)) :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (u / 4)]) (Real.exp_pos _).le
          _ = 4 * Real.exp (-(u / 4)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have h2 : Real.exp (-(u / 4)) ≤ (32 : ℝ) ^ 8 * tailL a t := by
        have he := exp_neg_le_tail_eight (by positivity : 0 ≤ u / 4)
        have hpow : ((1 + u / 4) ^ 8)⁻¹ ≤ (4 : ℝ) ^ 8 * tailL a t := by
          unfold tailL; rw [abs_of_nonneg htre, show a * t.re = u from rfl]
          have hp : (1 + u) ^ 8 ≤ (4 : ℝ) ^ 8 * (1 + u / 4) ^ 8 :=
            (pow_le_pow_left₀ (by positivity) (by linarith : 1 + u ≤ 4 * (1 + u / 4)) 8).trans_eq (by ring)
          rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        calc Real.exp (-(u / 4)) ≤ (8 : ℝ) ^ 8 * ((4 : ℝ) ^ 8 * tailL a t) :=
              he.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
          _ = (32 : ℝ) ^ 8 * tailL a t := by norm_num [← mul_assoc]
      dsimp [C_tail]; linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4)]
    have hp_amp := (phiStrip_amplitude_and_deriv_bounds ha hb hab ht).2.1 (by rwa [abs_of_nonneg htre])
    rw [abs_of_nonneg htre] at hp_amp
    constructor
    · unfold scalarGreenStrip; rw [norm_mul, show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring, hrho_p]
      have ha4 : a * a ^ ((1 : ℝ) / 3) = a ^ ((4 : ℝ) / 3) := by
        rw [mul_comm, ← Real.rpow_add_one ha.ne']; congr 1; norm_num
      have hc_le : 4 * K_0_strip * C_tail ≤ C_u_strip := by
        unfold C_u_strip K_0_strip C_in_strip; dsimp [C_tail]; norm_num
      calc ‖phiStrip a t‖ * ‖quotStrip a F t‖
          ≤ (4 * a * Real.exp (-a * t.re)) * ((K_0_strip * C_F * a ^ ((1 : ℝ) / 3)) *
              ((a * t.re) * Real.exp (a * t.re / 2) + 274 * tailL a t * Real.exp (a * t.re))) :=
            mul_le_mul hp_amp.2 hQ_ub (norm_nonneg _) (by positivity)
        _ = (4 * K_0_strip * C_F * a ^ ((4 : ℝ) / 3)) *
              (((a * t.re) * Real.exp (a * t.re / 2) + 274 * tailL a t * Real.exp (a * t.re)) *
                Real.exp (-a * t.re)) := by rw [← ha4]; ring
        _ ≤ (4 * K_0_strip * C_F * a ^ ((4 : ℝ) / 3)) * (C_tail * tailL a t) :=
            mul_le_mul_of_nonneg_left hu_exp_tail (by positivity)
        _ = ((4 * K_0_strip * C_tail) * C_F) * a ^ ((4 : ℝ) / 3) * tailL a t := by ring
        _ ≤ (C_u_strip * C_F) * a ^ ((4 : ℝ) / 3) * tailL a t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc_le hCF) (by positivity)) ht_nn
    · unfold scalarGreenStripDeriv
      rw [show -(7 : ℝ) / 3 = -((7 : ℝ) / 3) by ring, hrho_p]
      have hphi'_exp : ‖-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t)‖ ≤
          24 * a ^ 2 * Real.exp (-a * t.re) := by
        set w := (a : ℂ) * t
        have hc_pos : 0 < ‖Complex.cosh w‖ := norm_pos_iff.mpr fun h0 => by
          have hs := sepUnit_re_pos_of_abs_im_lt (stripS_im_lt ha hb ht)
          rw [h0, Complex.zero_re] at hs; exact lt_irrefl 0 hs.1
        have hcosh_inv : (‖Complex.cosh w‖)⁻¹ ≤ 6 * Real.exp (-a * t.re) := by
          have h1 := hp_amp.2; unfold phiStrip at h1
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv] at h1
          exact le_of_mul_le_mul_left
            (h1.trans_eq (show 4 * a * Real.exp (-a * t.re) = (2 * a / 3) * (6 * Real.exp (-a * t.re)) by ring))
            (by positivity)
        have hsinh_ub : ‖Complex.sinh w‖ ≤ Real.exp (a * t.re) := by
          have hw_re : w.re = a * t.re := by simp [w]
          rw [Complex.sinh, norm_div, Complex.norm_ofNat]
          have h1 : ‖Complex.exp w - Complex.exp (-w)‖ ≤ Real.exp (a * t.re) + Real.exp (-(a * t.re)) :=
            (norm_sub_le _ _).trans_eq (by simp [Complex.norm_exp, hw_re])
          linarith [Real.exp_le_exp.mpr (by linarith : -(a * t.re) ≤ a * t.re)]
        rw [(cos_sin_three_fStrip (stripS_im_lt ha hb ht)).2, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
        calc (a ^ 2 / 3) * (2 * ‖Complex.sinh w‖ / ‖Complex.cosh w‖ ^ 2)
            = (2 * a ^ 2 / 3) * ‖Complex.sinh w‖ * ((‖Complex.cosh w‖)⁻¹) ^ 2 := by field_simp [hc_pos.ne']
          _ ≤ (2 * a ^ 2 / 3) * Real.exp (a * t.re) * (6 * Real.exp (-a * t.re)) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsinh_ub (by positivity))
                (pow_le_pow_left₀ (by positivity) hcosh_inv 2) (by positivity) (by positivity)
          _ = 24 * a ^ 2 * ((Real.exp (a * t.re) * Real.exp (-(a * t.re))) * Real.exp (-a * t.re)) := by
              rw [show -a * t.re = -(a * t.re) by ring]; ring
          _ = 24 * a ^ 2 * Real.exp (-a * t.re) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      have hp_inv : ‖(phiStrip a t)⁻¹‖ ≤ (3 / (2 * a)) * Real.exp (a * t.re) := by
        rw [norm_inv]
        calc (‖phiStrip a t‖)⁻¹ ≤ ((2 * a / 3) * Real.exp (-a * t.re))⁻¹ := inv_anti₀ (by positivity) hp_amp.1
          _ = (3 / (2 * a)) * Real.exp (a * t.re) := by
              rw [mul_inv, show -a * t.re = -(a * t.re) by ring, Real.exp_neg, inv_inv]; field_simp [ha.ne']
      have ha7 : a ^ 2 * a ^ ((1 : ℝ) / 3) = a ^ ((7 : ℝ) / 3) := by
        rw [← Real.rpow_two, ← Real.rpow_add ha]; congr 1; norm_num
      have ht1 : ‖(-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t)) * quotStrip a F t‖ ≤
          ((24 * K_0_strip * C_tail) * C_F) * a ^ ((7 : ℝ) / 3) * tailL a t := by
        rw [norm_mul]
        calc _ ≤ (24 * a ^ 2 * Real.exp (-a * t.re)) * ((K_0_strip * C_F * a ^ ((1 : ℝ) / 3)) *
                  ((a * t.re) * Real.exp (a * t.re / 2) + 274 * tailL a t * Real.exp (a * t.re))) :=
              mul_le_mul hphi'_exp hQ_ub (norm_nonneg _) (by positivity)
          _ = (24 * K_0_strip * C_F * a ^ ((7 : ℝ) / 3)) *
                (((a * t.re) * Real.exp (a * t.re / 2) + 274 * tailL a t * Real.exp (a * t.re)) *
                  Real.exp (-a * t.re)) := by rw [← ha7]; ring
          _ ≤ (24 * K_0_strip * C_F * a ^ ((7 : ℝ) / 3)) * (C_tail * tailL a t) :=
              mul_le_mul_of_nonneg_left hu_exp_tail (by positivity)
          _ = ((24 * K_0_strip * C_tail) * C_F) * a ^ ((7 : ℝ) / 3) * tailL a t := by ring
      have ht2 : ‖(phiStrip a t)⁻¹ * innerGreenStrip a F t‖ ≤
          (6 * C_F) * a ^ ((7 : ℝ) / 3) * tailL a t := by
        rw [norm_mul]
        calc _ ≤ ((3 / (2 * a)) * Real.exp (a * t.re)) *
                (4 * C_F * Real.exp (-a * t.re) * a ^ ((10 : ℝ) / 3) * tailL a t) :=
              mul_le_mul hp_inv (hinner_exp ht hat) (norm_nonneg _) (by positivity)
          _ = 6 * C_F * (a⁻¹ * a ^ ((10 : ℝ) / 3)) *
                (Real.exp (a * t.re) * Real.exp (-(a * t.re))) * tailL a t := by
              rw [show -a * t.re = -(a * t.re) by ring]; field_simp [ha.ne']; ring
          _ = (6 * C_F) * a ^ ((7 : ℝ) / 3) * tailL a t := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add ha, ← Real.exp_add, add_neg_cancel,
                Real.exp_zero, mul_one]; congr 3; norm_num
      have hsum_c : 24 * K_0_strip * C_tail + 6 ≤ C_u_strip := by
        unfold C_u_strip K_0_strip C_in_strip; dsimp [C_tail]; norm_num
      refine ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans ?_
      calc _ = ((24 * K_0_strip * C_tail + 6) * C_F) * a ^ ((7 : ℝ) / 3) * tailL a t := by ring
        _ ≤ (C_u_strip * C_F) * a ^ ((7 : ℝ) / 3) * tailL a t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsum_c hCF) (by positivity)) ht_nn

theorem scalarGreenStrip_spec :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ {a b C_F : ℝ} {F : ℂ → ℂ},
      0 < a → a ≤ 1 → 1 ≤ b → a * b ≤ 1 / 2 → 0 ≤ C_F →
      ContinuousOn F (stripS a b) → DifferentiableOn ℂ F (openStripS a b) →
      (∀ t ∈ stripS a b, F (-t) = -F t) → (∀ x : ℝ, (F (x : ℂ)).im = 0) →
      (∀ t ∈ stripS a b, ‖F t‖ ≤ C_F * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t) →
      scalarGreenStrip a F 0 = 0 ∧
      ContinuousOn (scalarGreenStrip a F) (stripS a b) ∧
      ContinuousOn (scalarGreenStripDeriv a F) (stripS a b) ∧
      (∀ t ∈ stripS a b,
        scalarGreenStrip a F (-t) = -scalarGreenStrip a F t ∧
        scalarGreenStripDeriv a F (-t) = scalarGreenStripDeriv a F t) ∧
      (∀ x : ℝ,
        (scalarGreenStrip a F (x : ℂ)).im = 0 ∧
        (scalarGreenStripDeriv a F (x : ℂ)).im = 0) ∧
      (∀ t ∈ openStripS a b,
        HasDerivAt (scalarGreenStrip a F) (scalarGreenStripDeriv a F t) t ∧
        HasDerivAt (scalarGreenStripDeriv a F)
          (-(((a ^ 2 : ℝ) : ℂ)) * Complex.cos (3 * fStrip a t) * scalarGreenStrip a F t - F t) t) ∧
      (∀ t ∈ stripS a b,
        ‖scalarGreenStrip a F t‖ ≤ (C_G * C_F) * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t ∧
        ‖scalarGreenStripDeriv a F t‖ ≤ (C_G * C_F) * (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t ∧
        ‖-(((a ^ 2 : ℝ) : ℂ)) * Complex.cos (3 * fStrip a t) * scalarGreenStrip a F t - F t‖ ≤
          (C_G * C_F) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t) := by
  refine ⟨C_G_strip, by unfold C_G_strip; positivity, ?_⟩
  intro a b C_F F ha ha1 hb hab hCF hF_cont hF_diff hF_odd hF_real hF_bound
  obtain ⟨hH_pos, hU_open, hU_conv, h0_mem, hU_sub⟩ := openStripS_props ha hab
  obtain ⟨hphi_ne, hinner_cont, hd_inner, hinner_even, hinner_real, hq_cont, hq_diff, hq_even, hq_real,
    hinner_bound, hinner_exp, hqd_le1, hqd_ge1, hqd_real_nonneg⟩ :=
    inner_and_quotDerivStrip_spec ha ha1 hb hab hCF hF_cont hF_diff hF_odd hF_real hF_bound
  have hK0_pos : 0 < K_0_strip := by unfold K_0_strip C_in_strip; positivity
  have hCin_pos : 0 < C_in_strip := by unfold C_in_strip; positivity
  have hCu_pos : 0 < C_u_strip := by unfold C_u_strip; positivity
  have hU_im : ∀ {w : ℂ}, w ∈ openStripS a b → ∀ x : ℝ, (x : ℂ) + (w.im : ℂ) * Complex.I ∈ openStripS a b :=
    fun hw x => by rw [mem_openStripS] at hw ⊢; simpa using hw
  have hphi_cont : ContinuousOn (phiStrip a) (stripS a b) := fun t ht =>
    (hasDerivAt_phiStrip (stripS_im_lt ha hb ht)).1.continuousAt.continuousWithinAt
  have hQ_zero : quotStrip a F 0 = 0 := wedgeIntegral_zero_zero _
  have hQ_cont : ContinuousOn (quotStrip a F) (stripS a b) :=
    continuousOn_wedgeIntegral_stripS ha hab hq_cont
  have hQ_odd : ∀ t ∈ stripS a b, quotStrip a F (-t) = -quotStrip a F t := fun t ht => by
    classical
    let q₀ : ℂ → ℂ := fun z => if z ∈ stripS a b then quotDerivStrip a F z else 0
    have hq₀_eq : ∀ z ∈ stripS a b, q₀ z = quotDerivStrip a F z := fun z hz =>
      ite_eq_left_iff.mpr fun h => (h hz).elim
    have hq₀_ev : ∀ z : ℂ, q₀ (-z) = q₀ z := fun z => by
      by_cases hz : z ∈ stripS a b
      · rw [hq₀_eq (-z) (by simpa [mem_stripS] using hz), hq₀_eq z hz, hq_even z hz]
      · rw [show q₀ (-z) = 0 from ite_eq_right_iff.mpr fun h => (hz (by simpa [mem_stripS] using h)).elim,
          show q₀ z = 0 from ite_eq_right_iff.mpr fun h => (hz h).elim]
    unfold quotStrip
    rw [← wedgeIntegral_strip_congr ha hab (by simpa [mem_stripS] using ht) hq₀_eq,
      ← wedgeIntegral_strip_congr ha hab ht hq₀_eq]
    exact wedgeIntegral_zero_neg_of_even (f := q₀) (fun x => hq₀_ev (x : ℂ)) (fun y => hq₀_ev _)
  have hQ_real : ∀ x : ℝ, (quotStrip a F (x : ℂ)).im = 0 := fun x =>
    im_wedgeIntegral_zero_ofReal hq_real x
  have hQ_deriv : ∀ t ∈ openStripS a b, HasDerivAt (quotStrip a F) (quotDerivStrip a F t) t :=
    fun t ht => hasDerivAt_wedgeIntegral_of_im_mem hU_open hU_conv hU_im hq_diff h0_mem ht
  have hu_zero : scalarGreenStrip a F 0 = 0 := by unfold scalarGreenStrip; rw [hQ_zero, mul_zero]
  have hu_cont : ContinuousOn (scalarGreenStrip a F) (stripS a b) := hphi_cont.mul hQ_cont
  have hphi'_cont : ContinuousOn (fun t => -(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t))
      (stripS a b) := fun t ht =>
    (hasDerivAt_phiStrip (stripS_im_lt ha hb ht)).2.continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn (scalarGreenStripDeriv a F) (stripS a b) :=
    (hphi'_cont.mul hQ_cont).add ((hphi_cont.inv₀ hphi_ne).mul hinner_cont)
  have hu_symm : ∀ t ∈ stripS a b,
      scalarGreenStrip a F (-t) = -scalarGreenStrip a F t ∧
      scalarGreenStripDeriv a F (-t) = scalarGreenStripDeriv a F t := fun t ht => by
    refine ⟨by unfold scalarGreenStrip; rw [phiStrip_neg, hQ_odd t ht, mul_neg], ?_⟩
    unfold scalarGreenStripDeriv
    rw [fStrip_neg (stripS_im_lt ha hb ht), mul_neg, Complex.sin_neg,
      hQ_odd t ht, phiStrip_neg, hinner_even t ht]; ring
  have hu_real : ∀ x : ℝ,
      (scalarGreenStrip a F (x : ℂ)).im = 0 ∧
      (scalarGreenStripDeriv a F (x : ℂ)).im = 0 := fun x => by
    refine ⟨by unfold scalarGreenStrip; rw [Complex.mul_im, phiStrip_ofReal, Complex.ofReal_im,
      hQ_real x, mul_zero, zero_mul, add_zero], ?_⟩
    unfold scalarGreenStripDeriv
    rw [fStrip_ofReal,
      show (3 : ℂ) * (((4 * Real.arctan (Real.exp (a * x)) - Real.pi) / 3 : ℝ) : ℂ) =
        ((4 * Real.arctan (Real.exp (a * x)) - Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin,
      show -(((a ^ 2 / 3 : ℝ) : ℂ)) * ((Real.sin (4 * Real.arctan (Real.exp (a * x)) - Real.pi) : ℝ) : ℂ) =
        ((-(a ^ 2 / 3) * Real.sin (4 * Real.arctan (Real.exp (a * x)) - Real.pi) : ℝ) : ℂ) by push_cast; ring,
      phiStrip_ofReal, ← Complex.ofReal_inv, Complex.add_im, Complex.mul_im, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_im, hQ_real x, hinner_real x]
    ring
  have hu_ode : ∀ t ∈ openStripS a b,
      HasDerivAt (scalarGreenStrip a F) (scalarGreenStripDeriv a F t) t ∧
      HasDerivAt (scalarGreenStripDeriv a F)
        (-(((a ^ 2 : ℝ) : ℂ)) * Complex.cos (3 * fStrip a t) * scalarGreenStrip a F t - F t) t := by
    intro t ht
    have hts := hU_sub ht
    have hphi_d := hasDerivAt_phiStrip (stripS_im_lt ha hb hts)
    have hp_ne := hphi_ne t hts
    refine ⟨(hphi_d.1.mul (hQ_deriv t ht)).congr_deriv ?_,
      ((hphi_d.2.mul (hQ_deriv t ht)).add ((hphi_d.1.inv hp_ne).mul (hd_inner t ht))).congr_deriv ?_⟩
    · unfold scalarGreenStripDeriv quotDerivStrip; field_simp [hp_ne]
    · dsimp only [Pi.inv_apply]; unfold scalarGreenStrip quotDerivStrip; field_simp [hp_ne]; ring
  have hpos_u_bounds : ∀ {t : ℂ}, t ∈ stripS a b → 0 ≤ t.re →
      ‖scalarGreenStrip a F t‖ ≤ (C_u_strip * C_F) * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t ∧
      ‖scalarGreenStripDeriv a F t‖ ≤ (C_u_strip * C_F) * (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t :=
    fun ht htre => scalarGreenStrip_pos_bounds ha hb hab hCF ht htre hinner_bound hinner_exp
      hqd_le1 hqd_ge1 hqd_real_nonneg
  have hall_u_bounds : ∀ t ∈ stripS a b,
      ‖scalarGreenStrip a F t‖ ≤ (C_u_strip * C_F) * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t ∧
      ‖scalarGreenStripDeriv a F t‖ ≤ (C_u_strip * C_F) * (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t := by
    intro t ht
    rcases le_total (0 : ℝ) t.re with hre | hre
    · exact hpos_u_bounds ht hre
    · obtain ⟨h1, h2⟩ := hpos_u_bounds (by simpa [mem_stripS] using ht : -t ∈ stripS a b) (by simp; linarith)
      rw [(hu_symm t ht).1, norm_neg, show rhoS a (-t) = rhoS a t by unfold rhoS; simp,
        show tailL a (-t) = tailL a t by unfold tailL; simp] at h1
      rw [(hu_symm t ht).2, show rhoS a (-t) = rhoS a t by unfold rhoS; simp,
        show tailL a (-t) = tailL a t by unfold tailL; simp] at h2
      exact ⟨h1, h2⟩
  refine ⟨hu_zero, hu_cont, hu'_cont, hu_symm, hu_real, hu_ode, fun t ht => ?_⟩
  obtain ⟨hub0, hub1⟩ := hall_u_bounds t ht
  have hr_pos := rhoS_pos ha hb hab ht
  have hc95_le : C_u_strip ≤ C_G_strip := by unfold C_u_strip C_G_strip; norm_num
  have hcos_ub : a ^ 2 * ‖Complex.cos (3 * fStrip a t)‖ ≤ 163 * (rhoS a t) ^ (-(2 : ℝ)) := by
    rw [(cos_sin_three_fStrip (stripS_im_lt ha hb ht)).1]
    have hphi_sq : ‖(2 : ℂ) / (Complex.cosh ((a : ℂ) * t)) ^ 2‖ = (9 / (2 * a ^ 2)) * ‖phiStrip a t‖ ^ 2 := by
      unfold phiStrip
      rw [norm_div, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp [ha.ne']; ring
    have ha_inv : a ^ 2 ≤ ((rhoS a t) ^ 2)⁻¹ := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ ha.le ((le_inv_comm₀ ha hr_pos).mpr ((rhoS_le_inv_a a t).trans_eq (one_div a))) 2
    have hp_ub := (base_separatrix_strip_bounds ha hb hab ht).2.2
    calc a ^ 2 * ‖(2 : ℂ) / (Complex.cosh ((a : ℂ) * t)) ^ 2 - 1‖
        ≤ a ^ 2 * (‖(2 : ℂ) / (Complex.cosh ((a : ℂ) * t)) ^ 2‖ + 1) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by simp)) (sq_nonneg a)
      _ = (9 / 2 : ℝ) * ‖phiStrip a t‖ ^ 2 + a ^ 2 := by rw [hphi_sq]; field_simp [ha.ne']
      _ ≤ (9 / 2 : ℝ) * (6 * (rhoS a t)⁻¹) ^ 2 + ((rhoS a t) ^ 2)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp_ub 2) (by norm_num)) ha_inv
      _ = 163 * (rhoS a t) ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg hr_pos.le, Real.rpow_two]; field_simp [hr_pos.ne']; ring
  refine ⟨hub0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc95_le hCF) (Real.rpow_nonneg hr_pos.le _)) (tailL_pos ha.le t).le),
    hub1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc95_le hCF) (Real.rpow_nonneg hr_pos.le _)) (tailL_pos ha.le t).le), ?_⟩
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg a)]
  have h1 : (a ^ 2 * ‖Complex.cos (3 * fStrip a t)‖) * ‖scalarGreenStrip a F t‖ ≤
      ((163 * C_u_strip) * C_F) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t := by
    calc _ ≤ (163 * (rhoS a t) ^ (-(2 : ℝ))) * ((C_u_strip * C_F) * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t) :=
          mul_le_mul hcos_ub hub0 (norm_nonneg _) (by positivity)
      _ = ((163 * C_u_strip) * C_F) * ((rhoS a t) ^ (-(2 : ℝ)) * (rhoS a t) ^ (-(4 : ℝ) / 3)) * tailL a t := by ring
      _ = _ := by rw [← Real.rpow_add hr_pos]; congr 3; norm_num
  have h2 := hF_bound t ht
  have hc_top : 163 * C_u_strip + 1 ≤ C_G_strip := by unfold C_u_strip C_G_strip; norm_num
  refine (add_le_add h1 h2).trans ?_
  calc _ = ((163 * C_u_strip + 1) * C_F) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t := by ring
    _ ≤ (C_G_strip * C_F) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_top hCF) (Real.rpow_nonneg hr_pos.le _)) (tailL_pos ha.le t).le

end R01
end Splitting
end SmallParameterStandardMap
