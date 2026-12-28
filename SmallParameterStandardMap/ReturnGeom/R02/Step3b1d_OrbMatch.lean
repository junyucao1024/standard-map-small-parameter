module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3b1c2_HMultEqHSaddle

@[expose] public section

/-!
# `R02` Stage 3b1d: Matching `IsSymmetricConnectionData` Orbits with `symCrossingTime`

Builds on `Step3b1c2_HMultEqHSaddle` to prove `orb_matches_symCrossing`: for all sufficiently small
`k > 0` and both sheets `i : Bool`, the symmetric homoclinic orbit `orb` from
`IsSymmetricConnectionData` coincides with the unique symmetric crossing `t₀ = symCrossingTime`,
satisfies `z_orb (-(M + m)) = Ψ_{dep} (sgn * d * exp(t₀ - m h), 0)` for all `m : ℕ`, and has
`((orb 0).1, (orb 0).2) = halfFlightFwd pack loc (K k) (sheetSign i) (t₀, 0)`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

private lemma z_orb_step_and_rev {k : ℝ} (hk0 : 0 < k) (hKinv5 : SmallParameterStandardMap.K k ≤ kMaxInv 5)
    {orb : ℤ → ℝ × ℝ}
    (hstep : ∀ n : ℤ, orb (n + 1) = standardRadianLift k (orb n))
    (hrev : ∀ n : ℤ, orb (-n) = radianReverser k (orb n)) :
    let K := SmallParameterStandardMap.K k
    let z_orb : ℤ → ℂ × ℂ := fun n =>
      radToSlow K (((orb (3 * n)).1 - (n : ℝ) * (2 * Real.pi) : ℝ), ((orb (3 * n)).2 : ℝ))
    (∀ n : ℤ, z_orb (n + 1) = slowStep3 K (z_orb n)) ∧
    (∀ n : ℤ, z_orb (-n) = slowRevPi (z_orb n)) := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKinv5' : |K| ≤ kMaxInv 5 := by rwa [abs_of_pos hK0]
  have hKinv0 : |K| ≤ kMaxInv 0 := hKinv5'.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKinv1 : |K| ≤ kMaxInv (0 + 1) := by
    norm_num; exact hKinv5'.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKs1 : |K| ≤ kMaxSlow 1 :=
    (hKinv5'.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
  set z_orb : ℤ → ℂ × ℂ := fun n =>
    radToSlow K (((orb (3 * n)).1 - (n : ℝ) * (2 * Real.pi) : ℝ), ((orb (3 * n)).2 : ℝ))
  have hrad_step_eq : ∀ z : ℝ × ℝ,
      radianStepC K ((z.1 : ℂ), (z.2 : ℂ)) =
        (((standardRadianLift k z).1 : ℂ), ((standardRadianLift k z).2 : ℂ)) := fun z => by
    unfold radianStepC standardRadianLift; dsimp only
    refine Prod.ext ?_ ?_ <;> (push_cast; ring)
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have h1 : ∀ z : ℝ × ℝ, slowStep K (radToSlow K ((z.1 : ℂ), (z.2 : ℂ))) =
        radToSlow K (((standardRadianLift k z).1 : ℂ), ((standardRadianLift k z).2 : ℂ)) := fun z => by
      unfold slowStep; rw [slowToRad_radToSlow (ρ := 0) le_rfl hK0 (by simp) hKinv0, hrad_step_eq]
    have hadd_step : ∀ (z : ℝ × ℝ) (m : ℤ),
        standardRadianLift k (z.1 - (m : ℝ) * (2 * Real.pi), z.2) =
          ((standardRadianLift k z).1 - (m : ℝ) * (2 * Real.pi), (standardRadianLift k z).2) := fun z m => by
      unfold standardRadianLift; dsimp only
      have hsin : Real.sin (z.1 - (m : ℝ) * (2 * Real.pi)) = Real.sin z.1 := by
        rw [sub_eq_add_neg, show -((m : ℝ) * (2 * Real.pi)) = ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_int_mul_two_pi]
      rw [hsin]; ext <;> ring
    change z_orb (n + 1) = slowStep3 K (z_orb n)
    unfold slowStep3; dsimp only [z_orb]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    rw [h1 ((orb (3 * n)).1 - (n : ℝ) * (2 * Real.pi), (orb (3 * n)).2), hadd_step, ← hstep,
      h1, hadd_step, ← hstep, h1, hadd_step, ← hstep]
    have hidx : 3 * n + 1 + 1 + 1 = 3 * (n + 1) := by ring
    rw [hidx]
    have hcast : (((orb (3 * (n + 1))).1 - (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        (((orb (3 * (n + 1))).1 - ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) + 2 * (Real.pi : ℂ) := by
      push_cast; ring
    dsimp only
    rw [hcast, radToSlow_add_two_pi (ρ := 0)
      (z := ((((orb (3 * (n + 1))).1 - ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ), ((orb (3 * (n + 1))).2 : ℂ)))
      le_rfl (by simp) hKinv0]
    simp
  · have hrad_rev : (((orb (3 * -n)).1 - ((-n : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        (radianRevC K ((((orb (3 * n)).1 - (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ), ((orb (3 * n)).2 : ℂ))).1 ∧
        ((orb (3 * -n)).2 : ℂ) =
        (radianRevC K ((((orb (3 * n)).1 - (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ), ((orb (3 * n)).2 : ℂ))).2 := by
      have hr := hrev (3 * n)
      rw [show -(3 * n) = 3 * -n by ring] at hr
      rw [hr]; unfold radianReverser radianRevC; dsimp only
      refine ⟨by push_cast; ring, ?_⟩
      have hsin : Real.sin ((orb (3 * n)).1 - (n : ℝ) * (2 * Real.pi)) = Real.sin (orb (3 * n)).1 := by
        rw [sub_eq_add_neg, show -((n : ℝ) * (2 * Real.pi)) = ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_int_mul_two_pi]
      rw [← Complex.ofReal_sin, hsin]; push_cast; ring
    have hzs_im : (z_orb n).1.im = 0 := φSlowInv_real_im hKinv0
    have htr := slowToRad_revPi (ρ := 1) (z := z_orb n) (by rw [mem_strip, hzs_im]; norm_num) hKs1
    change slowToRad K (slowRevPi (z_orb n)) = radianRevC K (slowToRad K (z_orb n)) at htr
    rw [slowToRad_radToSlow (ρ := 0) le_rfl hK0 (by simp) hKinv0] at htr
    have hback := congrArg (radToSlow K) htr
    rw [radToSlow_slowToRad (ρ := 0) le_rfl hK0
      (by change |(2 * (Real.pi : ℂ) - (z_orb n).1).im| ≤ 0; simp [hzs_im]) hKinv1] at hback
    change z_orb (-n) = slowRevPi (z_orb n)
    rw [hback]; dsimp only [z_orb]; rw [hrad_rev.1, hrad_rev.2]

private lemma w_tail_eq_dep_axis {h RA R : ℝ} {A : ℂ → ℂ} {w : ℕ → ℂ × ℂ}
    (hh0 : 0 < h) (hA0 : A 0 = 1)
    (hA_bd : ∀ I ∈ ball (0 : ℂ) RA, ‖A I - 1‖ ≤ 1 / 8)
    (hprod : ∀ m : ℕ, (w m).1 * (w m).2 ∈ ball (0 : ℂ) RA)
    (hbd : ∀ m : ℕ, ‖w m‖ ≤ R)
    (hstep : ∀ m : ℕ, w m = sigmaCan h A (w (m + 1))) :
    (w 0).2 = 0 ∧ ∀ m : ℕ, w m = ((w 0).1 * Complex.exp (-((m : ℝ) * h : ℂ)), 0) := by
  have hprod_const : ∀ m : ℕ, (w m).1 * (w m).2 = (w 0).1 * (w 0).2 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      have h1 := sigmaCan_prod_eq h A (w (m + 1))
      rw [← hstep m] at h1; exact h1.symm.trans ih
  set Av := A ((w 0).1 * (w 0).2)
  have hAv_re : 7 / 8 ≤ Av.re := by
    have h1 : |(Av - 1).re| ≤ 1 / 8 := (Complex.abs_re_le_norm _).trans (hA_bd _ (hprod 0))
    simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
  have hw2_grow : ∀ m : ℕ, (w m).2 = Complex.exp ((m : ℝ) * (h : ℂ) * Av) * (w 0).2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := congrArg Prod.snd (hstep m)
      dsimp only [sigmaCan] at h1
      rw [hprod_const (m + 1)] at h1
      have h2 : (w (m + 1)).2 = Complex.exp ((h : ℂ) * Av) * (w m).2 := by
        rw [h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      rw [h2, ih, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hw0_2 : (w 0).2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖(w 0).2‖ := norm_pos_iff.mpr hne
    have hgrow : Tendsto (fun m : ℕ => Real.exp ((m : ℝ) * (h * Av.re)) * ‖(w 0).2‖) atTop atTop :=
      Tendsto.atTop_mul_const hpos
        (Real.tendsto_exp_atTop.comp (Tendsto.atTop_mul_const (by nlinarith) tendsto_natCast_atTop_atTop))
    obtain ⟨m, hm⟩ := (hgrow.eventually (Ioi_mem_atTop R)).exists
    have hle : Real.exp ((m : ℝ) * (h * Av.re)) * ‖(w 0).2‖ ≤ R := by
      have h1 : ‖(w m).2‖ = Real.exp ((m : ℝ) * (h * Av.re)) * ‖(w 0).2‖ := by
        rw [hw2_grow m, norm_mul, Complex.norm_exp]
        congr 2
        have hre : (((m : ℝ) : ℂ) * (h : ℂ) * Av).re = (m : ℝ) * (h * Av.re) := by
          rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          ring
        exact hre
      rw [← h1]
      exact (le_max_right ‖(w m).1‖ ‖(w m).2‖).trans (by rw [← Prod.norm_def]; exact hbd m)
    linarith
  refine ⟨hw0_2, fun m => ?_⟩
  induction m with
  | zero => exact Prod.ext (by simp) hw0_2
  | succ m ih =>
    have h1 := hstep m
    have hp0 : (w (m + 1)).1 * (w (m + 1)).2 = 0 := by rw [hprod_const (m + 1), hw0_2, mul_zero]
    rw [ih] at h1
    dsimp only [sigmaCan] at h1
    rw [hp0, hA0, mul_one] at h1
    have hf1 := congrArg Prod.fst h1
    have hf2 := congrArg Prod.snd h1
    dsimp only at hf1 hf2
    refine Prod.ext ?_ ?_
    · have hinv : (w (m + 1)).1 = (w 0).1 * (Complex.exp (-((m : ℝ) * h : ℂ)) * Complex.exp (-(h : ℂ))) := by
        calc (w (m + 1)).1 = (Complex.exp (h : ℂ) * (w (m + 1)).1) * Complex.exp (-(h : ℂ)) := by
              rw [mul_comm (Complex.exp (h : ℂ)), mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
          _ = ((w 0).1 * Complex.exp (-((m : ℝ) * h : ℂ))) * Complex.exp (-(h : ℂ)) := by rw [← hf1]
          _ = (w 0).1 * (Complex.exp (-((m : ℝ) * h : ℂ)) * Complex.exp (-(h : ℂ))) := mul_assoc _ _ _
      rw [hinv, ← Complex.exp_add]; congr 2; push_cast; ring
    · exact (mul_eq_zero.mp hf2.symm).resolve_left (Complex.exp_ne_zero _)

private lemma psiChart_real_preimage (pack : SaddleChartsPack) {K sgn : ℝ}
    (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀) (hsgn : sgn = 1 ∨ sgn = -1)
    {w : ℂ × ℂ} (hw : w ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32))
    (hreal : (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) w).1.im = 0 ∧
      (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) w).2.im = 0) :
    w.1.im = 0 ∧ w.2.im = 0 := by
  have hw_ρ : w ∈ ball (0 : ℂ × ℂ) pack.ρ₂ :=
    ball_subset_ball (by linarith [pack.hr_inv_le, pack.hr_inv]) hw
  have hconj := holo2_conj_eq_self pack.hρ₂
    (fun z hz => (pack.Ψ_diff_det hK0 hKK₀ (depIdx sgn) z hz).1.differentiableWithinAt)
    (fun x y hx hy => pack.Ψ_real hK0 hKK₀ (depIdx sgn) x y hx hy) hw_ρ
  set Ψ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
  have hΨ_conj : Ψ (starRingEnd ℂ w.1, starRingEnd ℂ w.2) = Ψ w := by
    have h1 := congrArg (fun p : ℂ × ℂ => (starRingEnd ℂ p.1, starRingEnd ℂ p.2)) hconj
    dsimp only at h1
    simp only [Complex.conj_conj] at h1
    change Ψ (starRingEnd ℂ w.1, starRingEnd ℂ w.2) = (starRingEnd ℂ (Ψ w).1, starRingEnd ℂ (Ψ w).2) at h1
    rw [h1]
    exact Prod.ext (Complex.conj_eq_iff_im.mpr hreal.1) (Complex.conj_eq_iff_im.mpr hreal.2)
  have hw_c : (starRingEnd ℂ w.1, starRingEnd ℂ w.2) ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) := by
    rw [mem_ball_zero_iff, Prod.norm_def] at hw ⊢; simpa using hw
  have heq : (starRingEnd ℂ w.1, starRingEnd ℂ w.2) = w := by
    have h1 := congrArg (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn)) hΨ_conj
    dsimp only [Ψ] at h1
    rcases hsgn with rfl | rfl
    · simpa [depIdx, (pack.Ψinv_left hK0 hKK₀ _ hw_c).1, (pack.Ψinv_left hK0 hKK₀ _ hw).1] using h1
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simpa [depIdx, hne, (pack.Ψinv_left hK0 hKK₀ _ hw_c).2, (pack.Ψinv_left hK0 hKK₀ _ hw).2] using h1
  exact ⟨Complex.conj_eq_iff_im.mp (congrArg Prod.fst heq),
         Complex.conj_eq_iff_im.mp (congrArg Prod.snd heq)⟩

private lemma orb_tail_close_at {pack : SaddleChartsPack} {ρ₂_s : ℝ} (hρ_pos : 0 < ρ₂_s)
    (loc : FlightMapLocalData pack ρ₂_s) {k sgn η_w η_z err_k : ℝ}
    (hk0 : 0 < k) (hKK' : SmallParameterStandardMap.K k ≤ loc.K₀') (hsgn : sgn = 1 ∨ sgn = -1)
    (hηw_le : η_w ≤ min (pack.ρ₂ / 16) (pack.r_inv / 256))
    (hηz_pos : 0 < η_z) (hηz_r : η_z ≤ pack.r_inv / 32) (hηz_w : η_z ≤ η_w / (4 * (pack.L_inv + 1)))
    (herr_lt : err_k < η_z / 8) (hKsq : Real.sqrt (SmallParameterStandardMap.K k) ≤ η_z / 800)
    (h3aM : |3 * aScale k * (flightHalfSteps loc.H (SmallParameterStandardMap.K k) : ℝ) - loc.H| ≤ 1 / 16)
    (hax : ∀ u ∈ ball (0 : ℂ) (pack.ρ₂ / 2),
      ‖psiChart (SmallParameterStandardMap.K k) (pack.Φ_sym (SmallParameterStandardMap.K k)) (pack.A_can (SmallParameterStandardMap.K k)) (depIdx sgn) (u, 0) -
        (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2)‖ ≤ η_z)
    {orb : ℤ → ℝ × ℝ}
    (horb_bd : ∀ n : ℤ,
      |(orb n).1 - ((n : ℝ) * ω + Q_conn sgn (aScale k * (n : ℝ)))| ≤ err_k ∧
      |((orb n).2 - P_K k (orb n).1) / aScale k - Y_conn sgn (aScale k * (n : ℝ))| ≤ err_k)
    (m : ℕ) :
    let K := SmallParameterStandardMap.K k
    let M := flightHalfSteps loc.H K
    let depCtr : ℂ × ℂ := (if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ), 0)
    let z_m := radToSlow K (((orb (3 * -(M + m : ℤ))).1 - ((-(M + m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ),
      ((orb (3 * -(M + m : ℤ))).2 : ℝ))
    let u_m : ℝ := sgn * (4 * Real.sqrt 2 / 3) * Real.exp (-(3 * aScale k * ((M + m : ℕ) : ℝ)))
    z_m ∈ ball depCtr (pack.r_inv / 2) ∧
    ‖psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn) z_m - ((u_m : ℂ), 0)‖ ≤ η_w / 2 ∧
    psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn) z_m ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hKinv5 : K ≤ kMaxInv 5 := hKK'.trans loc.hK₀'_inv5
  have ha0 : 0 < aScale k := by rw [← aOfK_K_eq_aScale]; exact aOfK_pos hK0
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  set M := flightHalfSteps loc.H K
  set depCtr : ℂ × ℂ := (if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ), 0)
  set ξ_m : ℝ := -(3 * aScale k * ((M + m : ℕ) : ℝ))
  set u_m : ℝ := sgn * (4 * Real.sqrt 2 / 3) * Real.exp ξ_m
  set n_m : ℤ := -(M + m : ℤ)
  set z_m := radToSlow K (((orb (3 * n_m)).1 - (n_m : ℝ) * (2 * Real.pi) : ℝ), ((orb (3 * n_m)).2 : ℝ))
  have hexp_negH : (4 * Real.sqrt 2 / 3) * Real.exp (-loc.H) = loc.d := by
    rw [loc.hH_eq, Real.exp_neg, Real.exp_log (by have := loc.hd_pos; positivity)]
    field_simp [(show (4 * Real.sqrt 2 / 3 : ℝ) ≠ 0 by positivity)]
  have hξ_le : ξ_m ≤ -loc.H + 1 / 16 := by
    dsimp only [ξ_m]; push_cast
    have hm_nn : 0 ≤ 3 * aScale k * (m : ℝ) := by positivity
    linarith only [(abs_le.mp h3aM).1, hm_nn]
  have hξ_neg : ξ_m < 0 := by linarith only [hξ_le, loc.hH_ge]
  have hexp_116 : Real.exp (1 / 16 : ℝ) ≤ 2 := by
    have h1 : 1 - (1 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 16 : ℝ)).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2; linarith [Real.exp_pos (1 / 16 : ℝ)]
  have hu_abs : |u_m| ≤ 2 * loc.d := by
    dsimp only [u_m]
    rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos (by positivity : 0 < 4 * Real.sqrt 2 / 3),
      abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp ξ_m ≤ Real.exp (-loc.H) * Real.exp (1 / 16) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hξ_le
    calc (4 * Real.sqrt 2 / 3) * Real.exp ξ_m
        ≤ (4 * Real.sqrt 2 / 3) * (Real.exp (-loc.H) * Real.exp (1 / 16)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = loc.d * Real.exp (1 / 16) := by rw [← mul_assoc, hexp_negH]
      _ ≤ loc.d * 2 := mul_le_mul_of_nonneg_left hexp_116 loc.hd_pos.le
      _ = 2 * loc.d := by ring
  have hd_bds : loc.d ≤ pack.r_inv / 256 ∧ loc.d ≤ pack.ρ₂ / 16 := by
    have h1 := (loc.hloc hK0 hKK' 1 (Or.inl rfl) ((2 : ℂ), 0) (by norm_num) (by simp [hρ_pos]) (by simp [loc.hrE_pos])).1
    have h2 := mem_ball_zero_iff.mp h1
    dsimp only [depUV] at h2
    rw [pack.I_zero hK0 hKK₀, pack.A_zero hK0 hKK₀, mul_one, zero_div, mul_zero, zero_mul,
      Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_mul, norm_mul, Complex.ofReal_one, norm_one,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos loc.hd_pos, Complex.norm_exp,
      show (2 : ℂ).re = 2 by norm_num] at h2
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have hp : (2 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
      rw [← Real.exp_natCast_mul] at hp; norm_num at hp; linarith
    exact ⟨by nlinarith [h2.trans_le (min_le_right _ _), loc.hd_pos],
           by nlinarith [h2.trans_le (min_le_left _ _), loc.hd_pos]⟩
  have hu_in32 : ((u_m : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) := by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs]
    linarith only [hu_abs, hd_bds.1, pack.hr_inv]
  have hu_inρ : (u_m : ℂ) ∈ ball (0 : ℂ) (pack.ρ₂ / 2) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    linarith only [hu_abs, hd_bds.2, pack.hρ₂]
  have hconn_eq : connLim sgn (ξ_m : ℂ) =
      (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim (u_m : ℂ)).1), (sepLim (u_m : ℂ)).2) := by
    have h := connLim_matches_sepLim_neg hsgn (ξ := (ξ_m : ℂ)) (by simpa using hξ_neg) (by simp [Real.pi_pos])
    have hu_c : (u_m : ℂ) = (sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp (ξ_m : ℂ) := by
      dsimp only [u_m]; push_cast; rfl
    rw [hu_c]; exact h
  have hconn_ctr : ‖connLim sgn (ξ_m : ℂ) - depCtr‖ ≤ pack.r_inv / 16 := by
    rw [hconn_eq]; dsimp only [depCtr]
    have hsub : (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim (u_m : ℂ)).1), (sepLim (u_m : ℂ)).2) -
        (if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ), 0) = sepLim (u_m : ℂ) := by ext <;> simp
    rw [hsub]
    have h1 := (sepEig_norm_and_bounds (u := (u_m : ℂ)) (by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hu_abs, hd_bds.2, pack.hρ₂_le])).1
    rw [Complex.norm_real, Real.norm_eq_abs] at h1; linarith only [h1, hu_abs, hd_bds.1, pack.hr_inv]
  have hY_le2 : |Y_conn sgn ξ_m| ≤ 2 := by
    unfold Y_conn
    have hexp_pos : 0 < Real.exp ξ_m := Real.exp_pos ξ_m
    have h2 : Real.exp (2 * ξ_m) = Real.exp ξ_m ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hden : 2 * Real.exp ξ_m ≤ 1 + Real.exp (2 * ξ_m) := by rw [h2]; nlinarith [sq_nonneg (Real.exp ξ_m - 1)]
    rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
      abs_of_pos (div_pos hexp_pos (by positivity))]
    have hdiv : Real.exp ξ_m / (1 + Real.exp (2 * ξ_m)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hz_conn : ‖z_m - connLim sgn (ξ_m : ℂ)‖ ≤ η_z := by
    rw [connLim_real_eq hsgn ξ_m]
    have hb := horb_bd (3 * n_m)
    have h3n : aScale k * ((3 * n_m : ℤ) : ℝ) = ξ_m := by dsimp [n_m, ξ_m]; push_cast; ring
    have h3ω : ((3 * n_m : ℤ) : ℝ) * ω = (n_m : ℝ) * (2 * Real.pi) := by unfold ω; push_cast; ring
    have hX_bd : |((orb (3 * n_m)).1 - (n_m : ℝ) * (2 * Real.pi)) - Q_conn sgn ξ_m| ≤ err_k := by
      have heq : ((orb (3 * n_m)).1 - (n_m : ℝ) * (2 * Real.pi)) - Q_conn sgn ξ_m =
          (orb (3 * n_m)).1 - (((3 * n_m : ℤ) : ℝ) * ω + Q_conn sgn (aScale k * ((3 * n_m : ℤ) : ℝ))) := by
        rw [h3ω, h3n]; ring
      rw [heq]; exact hb.1
    have hp_bd : |((orb (3 * n_m)).2 - P_K k ((orb (3 * n_m)).1 - (n_m : ℝ) * (2 * Real.pi))) / aScale k -
        Y_conn sgn ξ_m| ≤ err_k := by
      have hPK : P_K k ((orb (3 * n_m)).1 - (n_m : ℝ) * (2 * Real.pi)) = P_K k (orb (3 * n_m)).1 := by
        rw [sub_eq_add_neg, show -((n_m : ℝ) * (2 * Real.pi)) = ((-n_m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          P_K_add_two_pi_int]
      rw [hPK, ← h3n]; exact hb.2
    have hcl := radToSlow_close_of_PK hk0 hKinv5 hX_bd hp_bd hY_le2
    linarith only [hcl, herr_lt, hKsq]
  have hΨ_conn : ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ((u_m : ℂ), 0) - connLim sgn (ξ_m : ℂ)‖ ≤ η_z := by
    rw [hconn_eq]; exact hax (u_m : ℂ) hu_inρ
  have hz_ball : z_m ∈ ball depCtr (pack.r_inv / 2) := by
    rw [mem_ball, dist_eq_norm]
    have ht := norm_add_le (z_m - connLim sgn (ξ_m : ℂ)) (connLim sgn (ξ_m : ℂ) - depCtr)
    rw [sub_add_sub_cancel] at ht; linarith only [ht, hz_conn, hconn_ctr, hηz_r, pack.hr_inv]
  have hΨ_ball : psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ((u_m : ℂ), 0) ∈ ball depCtr (pack.r_inv / 2) := by
    rw [mem_ball, dist_eq_norm]
    have ht := norm_add_le (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ((u_m : ℂ), 0) - connLim sgn (ξ_m : ℂ))
      (connLim sgn (ξ_m : ℂ) - depCtr)
    rw [sub_add_sub_cancel] at ht; linarith only [ht, hΨ_conn, hconn_ctr, hηz_r, pack.hr_inv]
  have hw_cl : ‖psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn) z_m - ((u_m : ℂ), 0)‖ ≤ η_w / 2 := by
    have hleft : psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn)
        (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ((u_m : ℂ), 0)) = ((u_m : ℂ), 0) := by
      rcases hsgn with rfl | rfl
      · simpa only [depIdx, ite_true] using (pack.Ψinv_left hK0 hKK₀ _ hu_in32).1
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simpa only [depIdx, hne, ite_false] using (pack.Ψinv_left hK0 hKK₀ _ hu_in32).2
    have hlip : ‖psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn) z_m - ((u_m : ℂ), 0)‖ ≤
        pack.L_inv * ‖z_m - psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ((u_m : ℂ), 0)‖ := by
      conv_lhs => rw [← hleft]
      rcases hsgn with rfl | rfl
      · simpa only [depIdx, ite_true] using (pack.Ψinv_lip hK0 hKK₀).1 z_m
          (by simpa only [depCtr, ite_true] using hz_ball)
          _ (by simpa only [depCtr, depIdx, ite_true] using hΨ_ball)
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simpa only [depIdx, hne, ite_false] using (pack.Ψinv_lip hK0 hKK₀).2 z_m
          (by simpa only [depCtr, hne, ite_false] using hz_ball)
          _ (by simpa only [depCtr, depIdx, hne, ite_false] using hΨ_ball)
    have hz_diff : ‖z_m - psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ((u_m : ℂ), 0)‖ ≤ 2 * η_z := by
      have ht := norm_add_le (z_m - connLim sgn (ξ_m : ℂ))
        (connLim sgn (ξ_m : ℂ) - psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ((u_m : ℂ), 0))
      rw [sub_add_sub_cancel, norm_sub_rev (connLim sgn (ξ_m : ℂ))] at ht; linarith only [ht, hz_conn, hΨ_conn]
    have h1 : (4 * (pack.L_inv + 1)) * η_z ≤ η_w := by
      rwa [le_div_iff₀ (by linarith [pack.hLinv_pos]), mul_comm] at hηz_w
    have h2 : pack.L_inv * (2 * η_z) ≤ η_w / 2 := by nlinarith [pack.hLinv_pos, hηz_pos]
    exact hlip.trans ((mul_le_mul_of_nonneg_left hz_diff pack.hLinv_pos.le).trans h2)
  have hw_in : psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn) z_m ∈
      ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) := by
    rw [mem_ball_zero_iff]
    have ht := norm_add_le (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn) z_m - ((u_m : ℂ), 0)) ((u_m : ℂ), 0)
    have hu_n : ‖((u_m : ℂ), (0 : ℂ))‖ = |u_m| := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs]
    rw [sub_add_cancel, hu_n] at ht
    have hη1 : η_w ≤ pack.ρ₂ / 16 := hηw_le.trans (min_le_left _ _)
    have hη2 : η_w ≤ pack.r_inv / 256 := hηw_le.trans (min_le_right _ _)
    exact lt_min (by linarith only [ht, hw_cl, hu_abs, hd_bds.2, hη1, pack.hρ₂])
      (by linarith only [ht, hw_cl, hu_abs, hd_bds.1, hη2, pack.hr_inv])
  exact ⟨hz_ball, hw_cl, hw_in⟩

private lemma orb_match_single_sheet {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s) {k sgn η_w : ℝ}
    (hk0 : 0 < k) (hKK' : SmallParameterStandardMap.K k ≤ loc.K₀') (hsgn : sgn = 1 ∨ sgn = -1)
    (hh_lt : Splitting.R01.hSaddle (SmallParameterStandardMap.K k) < 1 / 32)
    (hηw_d : η_w ≤ loc.d / 8)
    (h3aM : |3 * aScale k * (flightHalfSteps loc.H (SmallParameterStandardMap.K k) : ℝ) - loc.H| ≤ 1 / 16)
    (huniq : ∀ t : ℝ, |t| < 1 / 2 →
      (flightMapRaw pack (SmallParameterStandardMap.K k) sgn loc.d (flightSteps loc.H (SmallParameterStandardMap.K k)) ((t : ℂ), 0)).1 = -(t : ℂ) →
      t = symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) sgn)
    {orb : ℤ → ℝ × ℝ}
    (hstep : ∀ n : ℤ, orb (n + 1) = standardRadianLift k (orb n))
    (hrev : ∀ n : ℤ, orb (-n) = radianReverser k (orb n))
    (htail : ∀ m : ℕ,
      let K := SmallParameterStandardMap.K k
      let M := flightHalfSteps loc.H K
      let depCtr : ℂ × ℂ := (if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ), 0)
      let z_m := radToSlow K (((orb (3 * -(M + m : ℤ))).1 - ((-(M + m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ),
        ((orb (3 * -(M + m : ℤ))).2 : ℝ))
      let u_m : ℝ := sgn * (4 * Real.sqrt 2 / 3) * Real.exp (-(3 * aScale k * ((M + m : ℕ) : ℝ)))
      z_m ∈ ball depCtr (pack.r_inv / 2) ∧
      ‖psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn) z_m - ((u_m : ℂ), 0)‖ ≤ η_w / 2 ∧
      psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn) z_m ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64))) :
    let K := SmallParameterStandardMap.K k
    let h := Splitting.R01.hSaddle K
    let M := flightHalfSteps loc.H K
    let t₀ := symCrossingTime pack ρ₂_s loc K sgn
    let z_orb : ℤ → ℂ × ℂ := fun n =>
      radToSlow K (((orb (3 * n)).1 - (n : ℝ) * (2 * Real.pi) : ℝ), ((orb (3 * n)).2 : ℝ))
    (∀ n : ℤ, z_orb (n + 1) = slowStep3 K (z_orb n)) ∧
    (∀ n : ℤ, z_orb (-n) = slowRevPi (z_orb n)) ∧
    (∀ m : ℕ, z_orb (-(M + m : ℤ)) =
      psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
        ((sgn : ℂ) * (loc.d : ℂ) * Complex.exp ((t₀ : ℂ) - ((m : ℝ) * h : ℂ)), 0)) ∧
    z_orb 0 = (slowStep3 K)^[M] (z_orb (-M)) ∧
    (((orb 0).1 : ℂ), ((orb 0).2 : ℂ)) = halfFlightFwd pack loc K sgn ((t₀ : ℂ), 0) := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hKinv5 : K ≤ kMaxInv 5 := hKK'.trans loc.hK₀'_inv5
  have hKinv5' : |K| ≤ kMaxInv 5 := by rwa [abs_of_pos hK0]
  have hKinv0 : |K| ≤ kMaxInv 0 := hKinv5'.trans (by unfold kMaxInv; gcongr; norm_num)
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 hKK₀).1
  set M := flightHalfSteps loc.H K
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  set z_orb : ℤ → ℂ × ℂ := fun n =>
    radToSlow K (((orb (3 * n)).1 - (n : ℝ) * (2 * Real.pi) : ℝ), ((orb (3 * n)).2 : ℝ))
  obtain ⟨hz_step, hz_rev⟩ := z_orb_step_and_rev hk0 hKinv5 hstep hrev
  set depCtr : ℂ × ℂ := (if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ), 0)
  set w_seq : ℕ → ℂ × ℂ := fun m => psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn) (z_orb (-(M + m : ℤ)))
  have hΨ_w : ∀ m : ℕ, psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (w_seq m) = z_orb (-(M + m : ℤ)) := fun m => by
    have hz_b : z_orb (-(M + m : ℤ)) ∈ ball depCtr (pack.r_inv / 2) := (htail m).1
    rcases hsgn with rfl | rfl
    · have hz_b' : z_orb (-(M + m : ℤ)) ∈ ball ((ω : ℂ), (0 : ℂ)) pack.r_inv :=
        ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv) (by simpa only [depCtr, ite_true] using hz_b)
      have h1 := (pack.Ψinv1_props hK0 hKK₀ _ hz_b').2.2.2
      dsimp only [w_seq, depIdx]; simp only [ite_true]; exact h1
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      have hz_b' : z_orb (-(M + m : ℤ)) ∈ ball (2 * (ω : ℂ), (0 : ℂ)) pack.r_inv :=
        ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv) (by simpa only [depCtr, hne, ite_false] using hz_b)
      have h1 := (pack.Ψinv2_props hK0 hKK₀ _ hz_b').2.2.2
      dsimp only [w_seq, depIdx]; simp only [hne, ite_false]; exact h1
  have hw_step : ∀ m : ℕ, w_seq m = sigmaCan h (pack.A_can K) (w_seq (m + 1)) := fun m => by
    have h1 : psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (w_seq m) =
        psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (sigmaCan h (pack.A_can K) (w_seq (m + 1))) := by
      rw [hΨ_w m, ← pack.Ψ_step3 hK0 hKK₀ (depIdx sgn) (w_seq (m + 1)) (ball_subset_ball (min_le_left _ _) (htail (m + 1)).2.2),
        hΨ_w (m + 1), ← hz_step]
      congr 1; push_cast; ring
    obtain ⟨_, hsig_in⟩ := sigmaCan_ball64_to_ball32 hK0 hKK₀ (by linarith) (htail (m + 1)).2.2
    have hwm_32 : w_seq m ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) :=
      ball_subset_ball ((min_le_right _ _).trans (by linarith [pack.hr_inv])) (htail m).2.2
    have h2 := congrArg (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn)) h1
    rcases hsgn with rfl | rfl
    · dsimp only [depIdx] at h2; simp only [ite_true] at h2
      rw [(pack.Ψinv_left hK0 hKK₀ _ hwm_32).1, (pack.Ψinv_left hK0 hKK₀ _ hsig_in).1] at h2
      exact h2
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      dsimp only [depIdx] at h2; simp only [hne, ite_false] at h2
      rw [(pack.Ψinv_left hK0 hKK₀ _ hwm_32).2, (pack.Ψinv_left hK0 hKK₀ _ hsig_in).2] at h2
      exact h2
  obtain ⟨hw0_2, hw_axis⟩ := w_tail_eq_dep_axis (w := w_seq) (R := pack.r_inv / 64) hh0 (pack.A_zero hK0 hKK₀)
    (pack.A_bd hK0 hKK₀)
    (fun m => (sigmaCan_ball64_to_ball32 hK0 hKK₀ (by linarith) (htail m).2.2).1)
    (fun m => ((mem_ball_zero_iff.mp (htail m).2.2).trans_le (min_le_right _ _)).le) hw_step
  have hz_negM_real : (z_orb (-M)).1.im = 0 ∧ (z_orb (-M)).2.im = 0 := by
    have hq_im : (z_orb (-M)).1.im = 0 := φSlowInv_real_im hKinv0
    refine ⟨hq_im, ?_⟩
    have hKs1 : |K| ≤ kMaxSlow 1 :=
      (hKinv5'.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
    set q := (z_orb (-M)).1
    have hq_eq : q = (q.re : ℂ) := Complex.ext rfl (by simpa using hq_im)
    have hφ'_im : (deriv (φSlow K) q).im = 0 := by
      have h1 := (slowToRad_real_im (q := q.re) (Y := 1) hKs1).2
      have h2 := (slowToRad_real_im (q := q.re) (Y := 0) hKs1).2
      unfold slowToRad at h1 h2; dsimp only at h1 h2
      rw [Complex.ofReal_zero, mul_zero, zero_div, add_zero] at h2
      rw [Complex.ofReal_one, mul_one, Complex.add_im, h2, zero_add] at h1
      have hne : deriv (φSlow K) (q.re : ℂ) ≠ 0 := deriv_φSlow_ne_zero (ρ := 0) le_rfl (by simp) hKinv0
      have hdiv : ((aOfK K : ℂ) / deriv (φSlow K) (q.re : ℂ)).im =
          -(aOfK K) * (deriv (φSlow K) (q.re : ℂ)).im / Complex.normSq (deriv (φSlow K) (q.re : ℂ)) := by
        rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im]
        ring
      rw [hdiv] at h1
      have hnum : -(aOfK K) * (deriv (φSlow K) (q.re : ℂ)).im = 0 :=
        (div_eq_zero_iff.mp h1).resolve_right (Complex.normSq_pos.mpr hne).ne'
      rw [hq_eq]
      exact (mul_eq_zero.mp hnum).resolve_left (neg_ne_zero.mpr (aOfK_pos hK0).ne')
    have hL_im : (LSlow K q).im = 0 := by rw [hq_eq]; exact LSlow_real_im (hKs1.trans (by unfold kMaxSlow; gcongr; norm_num))
    change (deriv (φSlow K) q * (((orb (3 * -(M : ℤ))).2 : ℂ) - LSlow K q) / (aOfK K : ℂ)).im = 0
    rw [Complex.div_ofReal_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_im, hφ'_im, hL_im]; ring
  have hw0_real := psiChart_real_preimage pack hK0 hKK₀ hsgn
    (ball_subset_ball ((min_le_right _ _).trans (by linarith [pack.hr_inv])) (htail 0).2.2)
    (by
      have h0 : z_orb (-(M + (0 : ℕ) : ℤ)) = z_orb (-M) := by simp
      rw [hΨ_w 0, h0]; exact hz_negM_real)
  have hexp_negH : (4 * Real.sqrt 2 / 3) * Real.exp (-loc.H) = loc.d := by
    rw [loc.hH_eq, Real.exp_neg, Real.exp_log (by have := loc.hd_pos; positivity)]
    field_simp [(show (4 * Real.sqrt 2 / 3 : ℝ) ≠ 0 by positivity)]
  have hu0_pos : 0 < sgn * (w_seq 0).1.re ∧ |sgn * (w_seq 0).1.re / loc.d - 1| < 1 / 4 := by
    set u0 : ℝ := sgn * (4 * Real.sqrt 2 / 3) * Real.exp (-(3 * aScale k * ((M + (0 : ℕ) : ℕ) : ℝ)))
    have hcl : ‖w_seq 0 - ((u0 : ℂ), 0)‖ ≤ η_w / 2 := (htail 0).2.1
    have hre : |(w_seq 0).1.re - u0| ≤ η_w / 2 := by
      have hfst : ‖(w_seq 0 - ((u0 : ℂ), 0)).1‖ ≤ ‖w_seq 0 - ((u0 : ℂ), 0)‖ := by
        rw [Prod.norm_def]; exact le_max_left _ _
      exact (Complex.abs_re_le_norm (w_seq 0 - ((u0 : ℂ), 0)).1).trans (hfst.trans hcl)
    have hu0_eq : sgn * u0 = loc.d * Real.exp (loc.H - 3 * aScale k * (M : ℝ)) := by
      dsimp only [u0]; simp only [add_zero]
      have he : Real.exp (-(3 * aScale k * (M : ℝ))) = Real.exp (-loc.H) * Real.exp (loc.H - 3 * aScale k * (M : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he]
      calc sgn * (sgn * (4 * Real.sqrt 2 / 3) * (Real.exp (-loc.H) * Real.exp (loc.H - 3 * aScale k * (M : ℝ))))
          = sgn ^ 2 * ((4 * Real.sqrt 2 / 3) * Real.exp (-loc.H)) * Real.exp (loc.H - 3 * aScale k * (M : ℝ)) := by ring
        _ = loc.d * Real.exp (loc.H - 3 * aScale k * (M : ℝ)) := by rw [hsgn_sq, one_mul, hexp_negH]
    have hdiff_u0 : |sgn * u0 - loc.d| ≤ loc.d / 8 := by
      rw [hu0_eq, show loc.d * Real.exp (loc.H - 3 * aScale k * (M : ℝ)) - loc.d =
          loc.d * (Real.exp (loc.H - 3 * aScale k * (M : ℝ)) - 1) by ring, abs_mul, abs_of_pos loc.hd_pos]
      have hτ : |loc.H - 3 * aScale k * (M : ℝ)| ≤ 1 / 16 := by rwa [abs_sub_comm]
      have hexp_1 : |Real.exp (loc.H - 3 * aScale k * (M : ℝ)) - 1| ≤ 1 / 8 := by
        set τ := loc.H - 3 * aScale k * (M : ℝ)
        rcases le_or_gt τ 0 with hle | hgt
        · have h1 : 1 + τ ≤ Real.exp τ := by linarith [Real.add_one_le_exp τ]
          have h2 : Real.exp τ ≤ 1 := Real.exp_le_one_iff.mpr hle
          rw [abs_of_nonpos (by linarith)]; linarith [(abs_le.mp hτ).1]
        · have h1 : 1 - τ ≤ Real.exp (-τ) := by linarith [Real.add_one_le_exp (-τ)]
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos τ).le
          rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos τ).ne'] at h2
          rw [abs_of_nonneg (by linarith [Real.one_le_exp hgt.le])]; nlinarith [(abs_le.mp hτ).2]
      nlinarith [loc.hd_pos]
    have hsw : |sgn * (w_seq 0).1.re - sgn * u0| ≤ loc.d / 16 := by
      rw [← mul_sub, abs_mul, hsgn_abs, one_mul]; linarith only [hre, hηw_d]
    have htot : |sgn * (w_seq 0).1.re - loc.d| ≤ 3 * loc.d / 16 := by
      have htri := abs_sub_le (sgn * (w_seq 0).1.re) (sgn * u0) loc.d; linarith only [htri, hsw, hdiff_u0]
    refine ⟨by linarith only [(abs_le.mp htot).1, loc.hd_pos], ?_⟩
    rw [div_sub_one loc.hd_pos.ne', abs_div, abs_of_pos loc.hd_pos, div_lt_iff₀ loc.hd_pos]
    linarith only [htot, loc.hd_pos]
  set t_orb : ℝ := Real.log (sgn * (w_seq 0).1.re / loc.d)
  have ht_orb_lt : |t_orb| < 1 / 2 := by
    have hlo : 3 / 4 < sgn * (w_seq 0).1.re / loc.d := by linarith only [(abs_lt.mp hu0_pos.2).1]
    have hhi : sgn * (w_seq 0).1.re / loc.d < 5 / 4 := by linarith only [(abs_lt.mp hu0_pos.2).2]
    rw [abs_lt]; constructor
    · rw [Real.lt_log_iff_exp_lt (div_pos hu0_pos.1 loc.hd_pos)]
      have h1 : Real.exp (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
        have h2 : (4 / 3 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith only [Real.add_one_le_exp (1 / 2 : ℝ)]
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(1 / 2 : ℝ))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3; linarith only [h3]
      linarith only [h1, hlo]
    · rw [Real.log_lt_iff_lt_exp (div_pos hu0_pos.1 loc.hd_pos)]
      linarith only [hhi, Real.add_one_le_exp (1 / 2 : ℝ)]
  have hw0_eq_dep : w_seq 0 = depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t_orb : ℂ), 0) := by
    dsimp only [depUV]
    rw [pack.I_zero hK0 hKK₀, pack.A_zero hK0 hKK₀, mul_one, zero_div, mul_zero, zero_mul]
    refine Prod.ext ?_ hw0_2
    apply Complex.ext
    · rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
        Real.exp_log (div_pos hu0_pos.1 loc.hd_pos)]
      have halg : sgn * loc.d * (sgn * (w_seq 0).1.re / loc.d) = (w_seq 0).1.re := by
        rw [mul_assoc, mul_div_cancel₀ _ loc.hd_pos.ne', ← mul_assoc, ← sq, hsgn_sq, one_mul]
      exact halg.symm
    · rw [hw0_real.1, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hz_iter : ∀ (j : ℕ) (n : ℤ), (slowStep3 K)^[j] (z_orb n) = z_orb (n + j) := fun j => by
    induction j with
    | zero => intro n; simp
    | succ j ih =>
      intro n; rw [Function.iterate_succ_apply', ih n, ← hz_step]; congr 1; push_cast; ring
  have hS_torb : (flightMapRaw pack K sgn loc.d (flightSteps loc.H K) ((t_orb : ℂ), 0)).1 = -(t_orb : ℂ) := by
    have hN_eq : (slowStep3 K)^[flightSteps loc.H K]
        (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t_orb : ℂ), 0))) =
        psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn)
          (arrUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-(t_orb : ℂ), 0)) := by
      rw [← hw0_eq_dep]
      have hz0 := hΨ_w 0; simp only [Nat.cast_zero, add_zero] at hz0
      rw [hz0, hz_iter, show (-(M : ℤ)) + (flightSteps loc.H K : ℤ) = (M : ℤ) by
        unfold flightSteps M; push_cast; ring]
      have hr : z_orb (M : ℤ) = slowRevPi (z_orb (-(M : ℤ))) := by
        have h := hz_rev (-(M : ℤ)); rwa [neg_neg] at h
      rw [hr, ← hz0, hw0_eq_dep, ← swap_depUV]
      have hmem : depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t_orb : ℂ), 0) ∈ ball (0 : ℂ × ℂ) pack.ρ₂ :=
        hw0_eq_dep ▸ ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂])) (htail 0).2.2
      rcases hsgn with rfl | rfl
      · simpa only [depIdx, arrIdx, ite_true] using (pack.Ψ_rev hK0 hKK₀ _ hmem).2.1
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simpa only [depIdx, arrIdx, hne, ite_false] using (pack.Ψ_rev hK0 hKK₀ _ hmem).2.2
    unfold flightMapRaw; rw [hN_eq]
    have harr_32 : arrUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-(t_orb : ℂ), 0) ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) := by
      rw [← swap_depUV, ← hw0_eq_dep, mem_ball_zero_iff, Prod.norm_def]
      have h1 : ‖w_seq 0‖ < pack.r_inv / 32 := (mem_ball_zero_iff.mp (htail 0).2.2).trans_le
        ((min_le_right _ _).trans (by linarith [pack.hr_inv] : pack.r_inv / 64 ≤ pack.r_inv / 32))
      rw [Prod.norm_def] at h1
      change max ‖(w_seq 0).2‖ ‖(w_seq 0).1‖ < pack.r_inv / 32
      rwa [max_comm]
    have hinv : psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)
        (psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn)
          (arrUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-(t_orb : ℂ), 0))) =
        arrUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-(t_orb : ℂ), 0) := by
      rcases hsgn with rfl | rfl
      · simpa only [arrIdx, ite_true] using (pack.Ψinv_left hK0 hKK₀ _ harr_32).2
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simpa only [arrIdx, hne, ite_false] using (pack.Ψinv_left hK0 hKK₀ _ harr_32).1
    rw [hinv]
    have htd := arrTD_arrUV (A := pack.A_can K) (E_fn := pack.E K) (I_of_E := pack.I_of_E K)
      (p := (-(t_orb : ℂ), 0)) hsgn loc.hd_pos
      (by rw [pack.I_zero hK0 hKK₀, pack.A_zero hK0 hKK₀]; exact one_ne_zero)
      (by rw [pack.I_zero hK0 hKK₀, pack.E_zero hK0 hKK₀])
      (by rw [pack.I_zero hK0 hKK₀, pack.A_zero hK0 hKK₀, mul_one]; simp [Real.pi_pos])
    rw [htd]
  have ht_eq : t_orb = t₀ := huniq t_orb ht_orb_lt hS_torb
  have hw0_t0 : (w_seq 0).1 = (sgn : ℂ) * (loc.d : ℂ) * Complex.exp (t₀ : ℂ) := by
    have h1 := congrArg Prod.fst hw0_eq_dep
    rw [ht_eq] at h1
    simpa [depUV, pack.I_zero hK0 hKK₀, pack.A_zero hK0 hKK₀] using h1
  have hz_tail_eq : ∀ m : ℕ, z_orb (-(M + m : ℤ)) =
      psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
        ((sgn : ℂ) * (loc.d : ℂ) * Complex.exp ((t₀ : ℂ) - ((m : ℝ) * h : ℂ)), 0) := fun m => by
    rw [← hΨ_w m, hw_axis m, hw0_t0, mul_assoc, ← Complex.exp_add, sub_eq_add_neg]
  have hz0_eq : z_orb 0 = (slowStep3 K)^[M] (z_orb (-M)) := by
    rw [hz_iter M (-M), neg_add_cancel]
  have horb0_eq : (((orb 0).1 : ℂ), ((orb 0).2 : ℂ)) = halfFlightFwd pack loc K sgn ((t₀ : ℂ), 0) := by
    unfold halfFlightFwd
    have hdep0 : depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t₀ : ℂ), 0) =
        ((sgn : ℂ) * (loc.d : ℂ) * Complex.exp (t₀ : ℂ), 0) := by
      dsimp only [depUV]; rw [pack.I_zero hK0 hKK₀, pack.A_zero hK0 hKK₀]; simp
    have hz0' : z_orb (-(M : ℤ)) =
        psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          ((sgn : ℂ) * (loc.d : ℂ) * Complex.exp (t₀ : ℂ), 0) := by
      simpa only [Nat.cast_zero, add_zero, zero_mul, Complex.ofReal_zero, sub_zero] using hz_tail_eq 0
    rw [hdep0, ← hz0', ← hz0_eq]
    dsimp only [z_orb]; simp only [mul_zero, Int.cast_zero, zero_mul, sub_zero]
    exact (slowToRad_radToSlow (ρ := 0) le_rfl hK0 (by simp) hKinv0).symm
  exact ⟨hz_step, hz_rev, hz_tail_eq, hz0_eq, horb0_eq⟩

/-- For small `k > 0`, both symmetric homoclinic orbits from `IsSymmetricConnectionData` coincide
with the unique symmetric crossing `t₀ = symCrossingTime` and satisfy the exact backward axis
representation `z_orb (-(M + m)) = Ψ_{dep} (sgn * d * exp(t₀ - m * h), 0)`. -/
theorem orb_matches_symCrossing {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult : ℝ → ℝ}
    (hconn : IsSymmetricConnectionData d_plus d_minus h_mult) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ),
      let K := SmallParameterStandardMap.K k
      let h := Splitting.R01.hSaddle K
      let M := flightHalfSteps loc.H K
      0 < K ∧ K ≤ loc.K₀' ∧ h_mult k = h ∧
      ∀ i : Bool,
        let sgn := sheetSign i
        let d_i := if i then d_plus k else d_minus k
        let t₀ := symCrossingTime pack ρ₂_s loc K sgn
        ∃ orb v_pos v_neg : ℤ → ℝ × ℝ,
          (∀ n : ℤ, orb (n + 1) = standardRadianLift k (orb n)) ∧
          (orb 0).1 = Real.pi ∧
          (∀ n : ℤ, orb (-n) = radianReverser k (orb n)) ∧
          (∀ n : ℤ, v_pos (n + 1) = matApp (standardRadianDeriv k (orb n)) (v_pos n)) ∧
          (∀ n : ℤ, v_neg (n + 1) = matApp (standardRadianDeriv k (orb n)) (v_neg n)) ∧
          (v_pos 0).1 ≠ 0 ∧ (v_neg 0).1 ≠ 0 ∧
          Tendsto (fun n : ℕ => norm2 (v_pos (n : ℤ))) atTop (𝓝 0) ∧
          Tendsto (fun n : ℕ => norm2 (v_neg (-(n : ℤ)))) atTop (𝓝 0) ∧
          d_i = (v_pos 0).2 / (v_pos 0).1 - (v_neg 0).2 / (v_neg 0).1 ∧
          let z_orb : ℤ → ℂ × ℂ := fun n =>
            radToSlow K (((orb (3 * n)).1 - (n : ℝ) * (2 * Real.pi) : ℝ), ((orb (3 * n)).2 : ℝ))
          (∀ n : ℤ, z_orb (n + 1) = slowStep3 K (z_orb n)) ∧
          (∀ n : ℤ, z_orb (-n) = slowRevPi (z_orb n)) ∧
          (∀ m : ℕ, z_orb (-(M + m : ℤ)) =
            psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
              ((sgn : ℂ) * (loc.d : ℂ) * Complex.exp ((t₀ : ℂ) - ((m : ℝ) * h : ℂ)), 0)) ∧
          z_orb 0 = (slowStep3 K)^[M] (z_orb (-M)) ∧
          (((orb 0).1 : ℂ), ((orb 0).2 : ℂ)) = halfFlightFwd pack loc K sgn ((t₀ : ℂ), 0) := by
  have ⟨_, _, err, herr_lim, hdata⟩ := hconn
  obtain ⟨K_sym, hKsym, hsym_all⟩ := exists_unique_symCrossing hρ_pos hρ_lt loc
  set η_w : ℝ := min (min (pack.ρ₂ / 16) (pack.r_inv / 256)) (loc.d / 8)
  have hηw_pos : 0 < η_w := by
    dsimp [η_w]; have := pack.hρ₂; have := pack.hr_inv; have := loc.hd_pos; positivity
  set η_z : ℝ := min (pack.r_inv / 32) (η_w / (4 * (pack.L_inv + 1)))
  have hηz_pos : 0 < η_z := by dsimp [η_z]; have := pack.hr_inv; have := pack.hLinv_pos; positivity
  obtain ⟨K_ax, hKax, hax⟩ := pack.axis_limit η_z hηz_pos
  have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      change 0 < 2 * Real.pi * k; positivity
  have herr_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ), err k < η_z / 8 := herr_lim.eventually (Iio_mem_nhds (by positivity))
  have hK_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      K k ≤ min (min loc.K₀' K_sym) (min K_ax ((η_z / 800) ^ 2)) :=
    hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds (by have := loc.hK₀'_pos; positivity)))
  have hh_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ), Splitting.R01.hSaddle (K k) < 1 / 32 :=
    (Splitting.R01.tendsto_hSaddle_zero.comp hKt).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))
  have hrat_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      |Splitting.R01.hSaddle (K k) / (3 * aScale k) - 1| < 1 / (64 * (loc.H + 1)) := by
    have h1 := (Splitting.R01.tendsto_hSaddle_div_scale.comp hKt).eventually
      (Metric.ball_mem_nhds (1 : ℝ) (by have := loc.hH_ge; positivity : 0 < 1 / (64 * (loc.H + 1))))
    filter_upwards [h1] with k hk
    simpa [Real.dist_eq, aScale, SmallParameterStandardMap.K] using hk
  filter_upwards [self_mem_nhdsWithin, h_mult_eq_hSaddle_of_conn_data pack hconn,
    hdata, herr_sm, hK_sm, hh_sm, hrat_sm] with
      k (hk0 : 0 < k) hhm_eq hp0_data herr_lt hK_le hh_lt hrat_lt
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKK' : K ≤ loc.K₀' := hK_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hKKsym : K ≤ K_sym := hK_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hKKax : K ≤ K_ax := hK_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKsq : Real.sqrt K ≤ η_z / 800 := by
    have h1 : K ≤ (η_z / 800) ^ 2 := hK_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc Real.sqrt K ≤ Real.sqrt ((η_z / 800) ^ 2) := Real.sqrt_le_sqrt h1
      _ = η_z / 800 := Real.sqrt_sq (by positivity)
  set h := Splitting.R01.hSaddle K
  set M := flightHalfSteps loc.H K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 hKK₀).1
  have ha0 : 0 < aScale k := by rw [← aOfK_K_eq_aScale]; exact aOfK_pos hK0
  have h3aM_dist : |3 * aScale k * (M : ℝ) - loc.H| ≤ 1 / 16 := by
    have hMh_dist : |(M : ℝ) * h - loc.H| ≤ h / 2 := by
      have hN := flightSteps_dist (by linarith [loc.hH_ge] : 0 < loc.H) hh0
      have h2 : (flightSteps loc.H K : ℝ) = 2 * (M : ℝ) := by unfold flightSteps M; push_cast; ring
      rw [h2] at hN
      have heq : 2 * (M : ℝ) * h - 2 * loc.H = 2 * ((M : ℝ) * h - loc.H) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hN; linarith
    have hMh_le : (M : ℝ) * h ≤ loc.H + 1 := by linarith [(abs_le.mp hMh_dist).2, hh_lt]
    have hrat_half : |h / (3 * aScale k) - 1| < 1 / 2 :=
      hrat_lt.trans_le (by have := loc.hH_ge; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have h3a_le : 3 * aScale k ≤ 2 * h := by
      have : 1 / 2 < h / (3 * aScale k) := by linarith [(abs_lt.mp hrat_half).1]
      rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hdiff : |3 * aScale k - h| ≤ (1 / (32 * (loc.H + 1))) * h := by
      have heq : |3 * aScale k - h| = (3 * aScale k) * |h / (3 * aScale k) - 1| := by
        rw [show h / (3 * aScale k) - 1 = -(3 * aScale k - h) / (3 * aScale k) by field_simp [ha0.ne']; ring,
          abs_div, abs_neg, abs_of_pos (by positivity : 0 < 3 * aScale k), mul_div_cancel₀ _ (by positivity)]
      rw [heq]
      calc 3 * aScale k * |h / (3 * aScale k) - 1|
          ≤ (2 * h) * (1 / (64 * (loc.H + 1))) := mul_le_mul h3a_le hrat_lt.le (abs_nonneg _) (by positivity)
        _ = (1 / (32 * (loc.H + 1))) * h := by field_simp [(by linarith [loc.hH_ge] : loc.H + 1 ≠ 0)]; ring
    have h1 : |3 * aScale k * (M : ℝ) - (M : ℝ) * h| ≤ 1 / 32 := by
      rw [show 3 * aScale k * (M : ℝ) - (M : ℝ) * h = (3 * aScale k - h) * (M : ℝ) by ring,
        abs_mul, show |(M : ℝ)| = (M : ℝ) from abs_of_nonneg (Nat.cast_nonneg M)]
      calc |3 * aScale k - h| * (M : ℝ)
          ≤ ((1 / (32 * (loc.H + 1))) * h) * (M : ℝ) := mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg M)
        _ = (1 / (32 * (loc.H + 1))) * ((M : ℝ) * h) := by ring
        _ ≤ (1 / (32 * (loc.H + 1))) * (loc.H + 1) := mul_le_mul_of_nonneg_left hMh_le (by have := loc.hH_ge; positivity)
        _ = 1 / 32 := by field_simp [(by linarith [loc.hH_ge] : loc.H + 1 ≠ 0)]
    have ht := abs_sub_le (3 * aScale k * (M : ℝ)) ((M : ℝ) * h) loc.H
    linarith
  obtain ⟨_, _, _, _, hsheets⟩ := hp0_data
  refine ⟨hK0, hKK', hhm_eq, fun i => ?_⟩
  obtain ⟨orb, hstep, horb0_1, hrev, horb_bd, _, v_pos, v_neg, hvp_s, hvn_s, hvp0, hvn0, hvp_l, hvn_l, hdi⟩ := hsheets i
  have hsgn : sheetSign i = 1 ∨ sheetSign i = -1 := by cases i <;> simp [sheetSign]
  have htail := orb_tail_close_at hρ_pos loc hk0 hKK' hsgn (min_le_left _ _)
    hηz_pos (min_le_left _ _) (min_le_right _ _) herr_lt hKsq h3aM_dist
    (fun u hu => (hax hK0 (le_min hKK₀ hKKax) (sheetSign i) hsgn u hu).1) horb_bd
  obtain ⟨hz_s, hz_r, hz_t, hz0, ho0⟩ := orb_match_single_sheet loc hk0 hKK' hsgn hh_lt
    (min_le_right _ _) h3aM_dist (hsym_all hK0 (le_min hKK' hKKsym) (sheetSign i) hsgn).2.2.1 hstep hrev htail
  exact ⟨orb, v_pos, v_neg, hstep, horb0_1, hrev, hvp_s, hvn_s, hvp0, hvn0, hvp_l, hvn_l, hdi,
    hz_s, hz_r, hz_t, hz0, ho0⟩

end SmallParameterStandardMap.ReturnGeom.R02
