module

public import SmallParameterStandardMap.Splitting.R01.Step1_Period3Saddle
public import SmallParameterStandardMap.Splitting.R01.Step7b1a_ExactCorr

@[expose] public section

/-!
# `R01` Stage 7b1b: Exact Symmetric Homoclinic Orbit, Slow Profile `(1)`, and Period-3 Saddle Tail

Constructs `exactOrb eps heps a : ℤ → ℝ × ℝ` from `exists_exact_odd_homoclinic_corr` and proves:
1. `exactOrb (n + 1) = radianStep K (exactOrb n)`, `(exactOrb 0).1 = π`, and
   `exactOrb (-n) = radianRev K (exactOrb n)`.
2. Exact slow-profile approximation (`R01` / `R02` eq. `(1)`):
   `X_n - (n ω + Q_conn eps (a n)) = O(a^{2/3})` and
   `(p_n - P_K_rad K X_n) / a - Y_conn eps (a n) = O(a^{1/3})`.
3. Exact identification `ω + vFrozenR K (π/3) 2 = pSaddle K` and forward/backward `3 m` tail
   convergence of `exactOrb` to the exact period-3 saddle orbit of `Step1_Period3Saddle`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric
open scoped Topology

/-! ## 1. Exact `Q_conn`, `Y_conn`, and `pSaddle` identifications -/

lemma fStrip_re_eq_arctan (a x : ℝ) :
    (fStrip a (x : ℂ)).re = (4 * Real.arctan (Real.exp (a * x)) - Real.pi) / 3 := by
  let g : ℝ → ℝ := fun t => (fStrip a (t : ℂ)).re - (4 * Real.arctan (Real.exp (a * t)) - Real.pi) / 3
  have hg_d : ∀ t : ℝ, HasDerivAt g 0 t := fun t => by
    have hf : HasDerivAt (fun s : ℝ => (fStrip a (s : ℂ)).re) ((2 * a / 3) / Real.cosh (a * t)) t := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_fStrip (a := a) (t := (t : ℂ)) (by simp [Real.pi_pos])).comp_ofReal)
      refine h1.congr_deriv ?_
      change (phiStrip a (t : ℂ)).re = _; rw [phiStrip_ofReal, Complex.ofReal_re]
    have ha_t : HasDerivAt (fun s : ℝ => Real.exp (a * s)) (Real.exp (a * t) * a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).exp
    have harc : HasDerivAt (fun s : ℝ => (4 * Real.arctan (Real.exp (a * s)) - Real.pi) / 3)
        ((4 * ((1 + (Real.exp (a * t)) ^ 2)⁻¹ * (Real.exp (a * t) * a))) / 3) t := by
      have h1 := (ha_t.arctan.const_mul (4 : ℝ)).sub_const Real.pi
      exact (h1.div_const (3 : ℝ)).congr_deriv (by ring)
    refine (hf.sub harc).congr_deriv ?_
    rw [Real.cosh_eq, Real.exp_neg]
    have he : Real.exp (a * t) ≠ 0 := (Real.exp_pos _).ne'
    have hd1 : Real.exp (a * t) + (Real.exp (a * t))⁻¹ ≠ 0 := by positivity
    have hd2 : 1 + Real.exp (a * t) ^ 2 ≠ 0 := by positivity
    field_simp [he, hd1, hd2]; ring
  have hg_const : g x = g 0 := is_const_of_deriv_eq_zero
    (fun t => (hg_d t).differentiableAt) (fun t => (hg_d t).deriv) x 0
  have hf0 : fStrip a 0 = 0 := by
    unfold fStrip sepUnit; simp
  have hg0 : g 0 = 0 := by
    dsimp [g]; rw [hf0, Complex.zero_re, mul_zero, Real.exp_zero, Real.arctan_one]; ring
  rw [hg0] at hg_const; dsimp [g] at hg_const; linarith

lemma phiStrip_re_eq_Y_conn (eps a x : ℝ) :
    eps * (phiStrip a (x : ℂ)).re = a * Y_conn eps (a * x) := by
  rw [phiStrip_ofReal, Complex.ofReal_re, Y_conn, Real.cosh_eq, Real.exp_neg,
    show 2 * (a * x) = a * x + a * x by ring, Real.exp_add]
  have he : Real.exp (a * x) ≠ 0 := (Real.exp_pos _).ne'
  have hd1 : Real.exp (a * x) + (Real.exp (a * x))⁻¹ ≠ 0 := by positivity
  have hd2 : 1 + Real.exp (a * x) * Real.exp (a * x) ≠ 0 := by positivity
  field_simp [he, hd1, hd2]; ring

lemma vFrozen_pi_div_three_eq_pSaddle {K : ℝ} (hK0 : 0 < K) (hK64 : |K| ≤ 1 / 64) :
    vFrozenR K (Real.pi / 3) 1 = 0 ∧
    vFrozenR K (Real.pi / 3) 0 = -vFrozenR K (Real.pi / 3) 2 ∧
    ω + vFrozenR K (Real.pi / 3) 2 = pSaddle K := by
  obtain ⟨hreal, hodd, hshift, havg_p, -⟩ := vFrozen_symmetries hK64
  have hq_im : |((Real.pi / 3 : ℝ) : ℂ).im| ≤ 1 := by simp
  have hqn_im : |((-(Real.pi / 3) : ℝ) : ℂ).im| ≤ 1 := by simp
  have hpi_eq : ((Real.pi / 3 : ℝ) : ℂ) = ((-(Real.pi / 3) : ℝ) : ℂ) + (omega3 : ℂ) := by
    unfold omega3; push_cast; ring
  have hv1_zero : vFrozen K ((Real.pi / 3 : ℝ) : ℂ) 1 = 0 := by
    have h1 : vFrozen K ((Real.pi / 3 : ℝ) : ℂ) 1 = -vFrozen K ((Real.pi / 3 : ℝ) : ℂ) 1 := by
      calc vFrozen K ((Real.pi / 3 : ℝ) : ℂ) 1
          = vFrozen K (((-(Real.pi / 3) : ℝ) : ℂ) + (omega3 : ℂ)) 1 := by rw [← hpi_eq]
        _ = vFrozen K ((-(Real.pi / 3) : ℝ) : ℂ) (1 + 1) := hshift hqn_im 1
        _ = vFrozen K (-((Real.pi / 3 : ℝ) : ℂ)) (-1) := by
            rw [show (1 + 1 : ZMod 3) = -1 by decide, show ((-(Real.pi / 3) : ℝ) : ℂ) = -((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring]
        _ = -vFrozen K ((Real.pi / 3 : ℝ) : ℂ) 1 := hodd hq_im 1
    exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * _ = 0)).resolve_left (by norm_num)
  have hv1_re : vFrozenR K (Real.pi / 3) 1 = 0 := by unfold vFrozenR; rw [hv1_zero, Complex.zero_re]
  have hv0_eq : vFrozenR K (Real.pi / 3) 0 = -vFrozenR K (Real.pi / 3) 2 := by
    have havg := avg3_vFrozen hK64 hq_im
    have hsum : vFrozen K ((Real.pi / 3 : ℝ) : ℂ) 0 + vFrozen K ((Real.pi / 3 : ℝ) : ℂ) 1 +
        vFrozen K ((Real.pi / 3 : ℝ) : ℂ) 2 = 0 := by
      dsimp [avg3] at havg; linear_combination (3 : ℂ) * havg
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.zero_re, hv1_zero] at hre
    unfold vFrozenR; linarith
  refine ⟨hv1_re, hv0_eq, ?_⟩
  set p : ℝ := ω + vFrozenR K (Real.pi / 3) 2
  have hfix2 := congrFun (vFrozen_spec hK64 hq_im).2 2
  have havg_p' : avg3 (frozenForce K ((Real.pi / 3 : ℝ) : ℂ) (vFrozen K ((Real.pi / 3 : ℝ) : ℂ))) = 0 := by
    simpa using havg_p
  dsimp [frozenStep, projP, frozenForce] at hfix2
  rw [havg_p', sub_zero] at hfix2
  have hv2_c : vFrozen K ((Real.pi / 3 : ℝ) : ℂ) 2 = (vFrozenR K (Real.pi / 3) 2 : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]; exact hreal (Real.pi / 3) 2
  have harg : phase3 2 ((Real.pi / 3 : ℝ) : ℂ) + vFrozen K ((Real.pi / 3 : ℝ) : ℂ) 2 = ((p + Real.pi : ℝ) : ℂ) := by
    rw [hv2_c]; unfold phase3 omega3; dsimp [p, ω]
    have hv2 : ((2 : ZMod 3).val : ℝ) = 2 := by exact_mod_cast (by decide : (2 : ZMod 3).val = 2)
    rw [hv2]; push_cast; ring
  rw [harg, ← Complex.ofReal_sin, Real.sin_add_pi] at hfix2
  have hre2 := congrArg Complex.re hfix2
  rw [hv2_c, show -(-(K : ℂ) * ((-Real.sin p : ℝ) : ℂ) / 3) = ((-(K / 3 * Real.sin p) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re, Complex.ofReal_re] at hre2
  have heq_p : saddleEq K p = 0 := by
    unfold saddleEq; dsimp only [p, ω] at hre2 ⊢; linarith
  have hv2_abs : |vFrozenR K (Real.pi / 3) 2| ≤ 16 * K := by
    have h := (norm_le_pi_norm (vFrozen K ((Real.pi / 3 : ℝ) : ℂ)) 2).trans (norm_vFrozen_le hK64 hq_im)
    rw [abs_of_pos hK0] at h; exact (Complex.abs_re_le_norm _).trans h
  have hK_le : K ≤ 1 / 64 := by rwa [abs_of_pos hK0] at hK64
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hp_gt0 : 0 < p := by
    have := (abs_le.mp hv2_abs).1; dsimp [p, ω]; linarith
  have hp_lt_pi : p < Real.pi := by
    have := (abs_le.mp hv2_abs).2; dsimp [p, ω]; linarith
  have hsin_pos : 0 < Real.sin p := Real.sin_pos_of_pos_of_lt_pi hp_gt0 hp_lt_pi
  have hp_mem : p ∈ Ioo (Real.pi / 2) (2 * Real.pi / 3) := by
    have h1 := (abs_le.mp hv2_abs).1
    refine ⟨by dsimp [p, ω]; linarith, ?_⟩
    unfold saddleEq at heq_p; nlinarith
  have huniq := (exists_unique_pSaddle hK0 (by linarith : K < 1)).choose_spec.2 p ⟨heq_p, hp_mem⟩
  have hps : pSaddle K = (exists_unique_pSaddle hK0 (by linarith : K < 1)).choose := by
    unfold pSaddle; simp [hK0, show K < 1 by linarith]
  rw [hps]; exact huniq

/-! ## 2. Exact orbit definition, slow profile `(1)`, and tail convergence -/

noncomputable def exactCorrSeq (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) : L2Z0 :=
  let h := exists_exact_odd_homoclinic_corr heps
  if ha : 0 < a ∧ a ≤ h.choose then (h.choose_spec.choose_spec.2.2.2 ha.1 ha.2).choose else 0

noncomputable def exactOrbX (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) : ℝ :=
  (n : ℝ) * ω + Real.pi + eps * (Yseq eps heps a n + (exactCorrSeq eps heps a).1 n)

noncomputable def exactOrb (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) : ℝ × ℝ :=
  (exactOrbX eps heps a n, exactOrbX eps heps a n - exactOrbX eps heps a (n - 1))

private lemma exactCorrSeq_spec {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ a_d C_d : ℝ, 0 < a_d ∧ a_d ≤ 1 ∧ 1 ≤ C_d ∧ ∀ {a : ℝ}, 0 < a → a ≤ a_d →
      let K : ℝ := 2 * a ^ ((2 : ℝ) / 3)
      let η : ℝ := Real.pi / (2 * a)
      ‖exactCorrSeq eps heps a‖ ≤ C_d / a ^ 2 * Real.exp (-T_r01 * η) ∧
      (∀ n : ℤ, (exactCorrSeq eps heps a).1 (-n) = -(exactCorrSeq eps heps a).1 n) ∧
      (∀ n : ℤ, Δseq (fun m => Yseq eps heps a m + (exactCorrSeq eps heps a).1 m) n =
        -K * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + (exactCorrSeq eps heps a).1 n)) := by
  let h := exists_exact_odd_homoclinic_corr heps
  refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.1, fun {a} ha0 ha_le => ?_⟩
  have hcond : 0 < a ∧ a ≤ h.choose := ⟨ha0, ha_le⟩
  unfold exactCorrSeq; simp only [hcond]
  exact (h.choose_spec.choose_spec.2.2.2 ha0 ha_le).choose_spec

private lemma fStrip_step_diff_le {a : ℝ} (ha0 : 0 < a) (n : ℤ) :
    |(fStrip a ((n : ℝ) : ℂ)).re - (fStrip a (((n - 1 : ℤ) : ℝ) : ℂ)).re - (phiStrip a ((n : ℝ) : ℂ)).re| ≤
      (2 / 3) * a ^ 2 := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (fStrip a (s : ℂ)).re) ((phiStrip a (t : ℂ)).re) t := fun t =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_fStrip (a := a) (t := (t : ℂ)) (by simp [Real.pi_pos])).comp_ofReal)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (phiStrip a (s : ℂ)).re)
      ((-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a (t : ℂ))).re) t := fun t =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_phiStrip (a := a) (t := (t : ℂ)) (by simp [Real.pi_pos])).1.comp_ofReal)
  have hlip_phi : ∀ x y : ℝ, |(phiStrip a (x : ℂ)).re - (phiStrip a (y : ℂ)).re| ≤ (a ^ 2 / 3) * |x - y| := fun x y => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => (phiStrip a (s : ℂ)).re)
      (f' := fun t : ℝ => (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a (t : ℂ))).re) (s := Set.univ)
      (fun t _ => (hd2 t).hasDerivWithinAt) (fun t _ => by
        rw [Real.norm_eq_abs]
        have hf_eq : fStrip a (t : ℂ) = (((fStrip a (t : ℂ)).re : ℝ) : ℂ) := by
          apply Complex.ext
          · simp
          · rw [Complex.ofReal_im, fStrip_ofReal, Complex.ofReal_im]
        rw [hf_eq, show (3 : ℂ) * (((fStrip a (t : ℂ)).re : ℝ) : ℂ) = ((3 * (fStrip a (t : ℂ)).re : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sin, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re, abs_mul, abs_neg,
          abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 3)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
      convex_univ (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using h
  let g : ℝ → ℝ := fun t => (fStrip a (t : ℂ)).re - (fStrip a ((n : ℝ) : ℂ)).re - (phiStrip a ((n : ℝ) : ℂ)).re * (t - (n : ℝ))
  have hgd : ∀ t : ℝ, HasDerivAt g ((phiStrip a (t : ℂ)).re - (phiStrip a ((n : ℝ) : ℂ)).re) t := fun t =>
    ((hd1 t).sub_const _).sub (by simpa using ((hasDerivAt_id t).sub_const (n : ℝ)).const_mul ((phiStrip a ((n : ℝ) : ℂ)).re))
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := fun t => (phiStrip a (t : ℂ)).re - (phiStrip a ((n : ℝ) : ℂ)).re)
    (s := Icc ((n : ℝ) - 1) (n : ℝ)) (fun t _ => (hgd t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact (hlip_phi t n).trans (mul_le_of_le_one_right (by positivity) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])))
    (convex_Icc _ _) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  have hgn : g (n : ℝ) = 0 := by dsimp [g]; ring
  rw [hgn, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hrew : g ((n : ℝ) - 1) = -((fStrip a ((n : ℝ) : ℂ)).re - (fStrip a (((n - 1 : ℤ) : ℝ) : ℂ)).re - (phiStrip a ((n : ℝ) : ℂ)).re) := by
    dsimp [g]; push_cast; ring
  rw [hrew, abs_neg, show (n : ℝ) - 1 - (n : ℝ) = -1 by ring, abs_neg, abs_one, mul_one] at hmv
  linarith [sq_nonneg a]

private lemma Q_conn_step_diff_le {eps : ℝ} (heps : eps = 1 ∨ eps = -1) {a : ℝ} (ha0 : 0 < a) (n : ℤ) :
    |Q_conn eps (a * (n : ℝ)) - Q_conn eps (a * ((n - 1 : ℤ) : ℝ))| ≤ a := by
  have heps_abs : |eps| = 1 := by rcases heps with rfl | rfl <;> norm_num
  have hdQ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Q_conn eps (a * s)) (eps * (phiStrip a (t : ℂ)).re) t := fun t => by
    have h1 : ∀ s : ℝ, Q_conn eps (a * s) = Real.pi + eps * (fStrip a (s : ℂ)).re := fun s => by
      unfold Q_conn; rw [fStrip_re_eq_arctan]; ring
    rw [funext h1]
    have hf := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_fStrip (a := a) (t := (t : ℂ)) (by simp [Real.pi_pos])).comp_ofReal)
    simpa using (hf.const_mul eps).const_add Real.pi
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => Q_conn eps (a * s))
    (f' := fun t : ℝ => eps * (phiStrip a (t : ℂ)).re) (s := Set.univ) (C := a)
    (fun t _ => (hdQ t).hasDerivWithinAt) (fun t _ => by
      rw [Real.norm_eq_abs, abs_mul, heps_abs, one_mul, phiStrip_ofReal, Complex.ofReal_re, abs_div,
        abs_of_pos (by positivity : 0 < 2 * a / 3), abs_of_pos (Real.cosh_pos _)]
      exact (div_le_self (by positivity) (Real.one_le_cosh _)).trans (by linarith))
    convex_univ (mem_univ (((n - 1 : ℤ) : ℝ))) (mem_univ (n : ℝ))
  simpa [Real.norm_eq_abs, show (n : ℝ) - ((n - 1 : ℤ) : ℝ) = 1 by push_cast; ring] using h

private lemma exactOrb_tail_convergence_aux {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    {a b R_u C_v : ℝ} (ha0 : 0 < a) (hab : a * b ≤ 1 / 2)
    (hK64 : |2 * a ^ ((2 : ℝ) / 3)| ≤ 1 / 64)
    (hU_ball : MemUBall a b R_u (uSol (r01KernelPack eps heps) a))
    (hv_end : ∀ r : ZMod 3,
      EndValSpec a b R_u ((2 : ℝ) / 3) C_v (vEndPos a r) (vEndNeg a r)
        (fun U t => vSol (r01KernelPack eps heps) a U t r))
    (hrev : ∀ n : ℤ, exactOrb eps heps a (-n) = radianRev (2 * a ^ ((2 : ℝ) / 3)) (exactOrb eps heps a n)) :
    let K_a : ℝ := 2 * a ^ ((2 : ℝ) / 3)
    let p := pSaddle K_a
    let z_p : ℝ × ℝ := if eps = 1 then (2 * Real.pi - p, 2 * Real.pi - 2 * p) else (p, p)
    let z_m : ℝ × ℝ := if eps = 1 then (p, p) else (2 * Real.pi - p, 2 * Real.pi - 2 * p)
    Tendsto (fun m : ℕ => ((exactOrb eps heps a (3 * (m : ℤ))).1 - (m : ℝ) * (2 * Real.pi),
      (exactOrb eps heps a (3 * (m : ℤ))).2)) atTop (𝓝 z_p) ∧
    Tendsto (fun m : ℕ => ((exactOrb eps heps a (-(3 * (m : ℤ)))).1 + (m : ℝ) * (2 * Real.pi),
      (exactOrb eps heps a (-(3 * (m : ℤ)))).2)) atTop (𝓝 z_m) := by
  let P := r01KernelPack eps heps
  let K_a : ℝ := 2 * a ^ ((2 : ℝ) / 3)
  have hKa_pos : 0 < K_a := by dsimp [K_a]; positivity
  have hKa_lt1 : K_a < 1 := by have h := hK64; rw [abs_of_pos hKa_pos] at h; linarith
  have hreal_smem : ∀ x : ℝ, (x : ℂ) ∈ stripS a b := fun x =>
    (openStripS_props ha0 hab).2.2.2.2 (by rw [mem_openStripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha0 hab).1)
  have hrpow_x : ∀ (x d : ℝ), (rhoS a (x : ℂ)) ^ (-d) = a ^ d := fun x d => by
    rw [rhoS_ofReal ha0 x, one_div, Real.inv_rpow ha0.le, Real.rpow_neg ha0.le, inv_inv]
  obtain ⟨hv1_0, hv0_neg, hp_eq⟩ := vFrozen_pi_div_three_eq_pSaddle hKa_pos hK64
  have hd_to0 : Tendsto (fun n : ℕ => (exactCorrSeq eps heps a).1 (n : ℤ)) atTop (𝓝 0) := by
    have hs : Summable (fun n : ℕ => ((exactCorrSeq eps heps a).1 (n : ℤ)) ^ 2) :=
      (summable_sq_L2Z (exactCorrSeq eps heps a).1).comp_injective (i := fun n : ℕ => (n : ℤ)) fun _ _ h => Int.ofNat.inj h
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hs.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hrt
    exact squeeze_zero_norm (fun n => by dsimp; rw [Real.sqrt_sq_eq_abs]) hrt
  have hf_to_pi3 : Tendsto (fun x : ℝ => (fStrip a (x : ℂ)).re) atTop (𝓝 (Real.pi / 3)) := by
    have h1 : Tendsto (fun x : ℝ => (4 * Real.arctan (Real.exp (a * x)) - Real.pi) / 3) atTop
        (𝓝 ((4 * (Real.pi / 2) - Real.pi) / 3)) :=
      ((((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha0))).const_mul 4).sub_const Real.pi).div_const 3
    rw [show (4 * (Real.pi / 2) - Real.pi) / 3 = Real.pi / 3 by ring] at h1
    exact h1.congr fun x => (fStrip_re_eq_arctan a x).symm
  have htailL_to0 : Tendsto (fun x : ℝ => tailL a (x : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (1 + a * x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_id.const_mul_atTop ha0))
    refine squeeze_zero' (Eventually.of_forall fun x => (tailL_pos ha0.le (x : ℂ)).le) ?_ (by simpa using h1.pow 8)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    unfold tailL; simp only [Complex.ofReal_re, abs_of_nonneg hx]; exact le_rfl
  have hu_to0 : Tendsto (fun x : ℝ => ((uSol P a).1 (x : ℂ)).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun x => ?_) (by simpa [mul_zero] using htailL_to0.const_mul (R_u * a ^ ((4 : ℝ) / 3)))
    have h := (hU_ball.2.2.2.2 (x : ℂ) (hreal_smem x)).1
    rw [show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring, hrpow_x] at h
    exact (Complex.abs_re_le_norm _).trans h
  have hv_to_end : ∀ r : ZMod 3, Tendsto (fun x : ℝ => (vSol P a (uSol P a) (x : ℂ) r).re) atTop (𝓝 (vFrozenR K_a (Real.pi / 3) r)) := fun r => by
    have h0 : Tendsto (fun x : ℝ => (vSol P a (uSol P a) (x : ℂ) r - vEndPos a r).re) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using htailL_to0.const_mul (C_v * a ^ ((2 : ℝ) / 3)))
      filter_upwards [Filter.eventually_ge_atTop (1 / a)] with x hx
      have hax : 1 ≤ a * (x : ℂ).re := by
        rw [Complex.ofReal_re]; have h1 := (div_le_iff₀ ha0).mp hx; linarith
      have h := (hv_end r).tail_p hU_ball (x : ℂ) (hreal_smem x) hax
      simpa [Real.norm_eq_abs] using (Complex.abs_re_le_norm _).trans h
    have h1 := h0.add_const (vFrozenR K_a (Real.pi / 3) r)
    rw [zero_add] at h1
    refine h1.congr fun x => ?_
    have hev : (vEndPos a r).re = vFrozenR K_a (Real.pi / 3) r := by
      unfold vEndPos vFrozenR; dsimp [K_a]; push_cast; rfl
    rw [Complex.sub_re, hev]; ring
  have hY_mod_lim : ∀ k : ℤ,
      Tendsto (fun m : ℕ => Yseq eps heps a (3 * (m : ℤ) + k) + (exactCorrSeq eps heps a).1 (3 * (m : ℤ) + k))
        atTop (𝓝 (Real.pi / 3 + vFrozenR K_a (Real.pi / 3) (epsMod3 eps * (k : ZMod 3)))) := fun k => by
    have hreal_atTop : Tendsto (fun m : ℕ => ((3 * (m : ℤ) + k : ℤ) : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun m : ℕ => 3 * (m : ℝ) + (k : ℝ)) atTop atTop :=
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_add tendsto_const_nhds
      exact h1.congr fun m => by push_cast; rfl
    have hYd : Tendsto (fun m : ℕ => (exactCorrSeq eps heps a).1 (3 * (m : ℤ) + k)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hd_to0 ⊢; intro δ hδ
      obtain ⟨N, hN⟩ := hd_to0 δ hδ
      refine ⟨N + k.natAbs, fun m hm => ?_⟩
      have hnn : 0 ≤ 3 * (m : ℤ) + k := by omega
      have hge : N ≤ (3 * (m : ℤ) + k).toNat := by omega
      have hcast : (((3 * (m : ℤ) + k).toNat : ℕ) : ℤ) = 3 * (m : ℤ) + k := Int.toNat_of_nonneg hnn
      simpa [hcast] using hN _ hge
    have hsum := ((hf_to_pi3.comp hreal_atTop).add (hu_to0.comp hreal_atTop)).add
      ((hv_to_end (epsMod3 eps * (k : ZMod 3))).comp hreal_atTop) |>.add hYd
    rw [add_zero, add_zero] at hsum
    refine hsum.congr fun m => ?_
    have hmod : epsMod3 eps * ((3 * (m : ℤ) + k : ℤ) : ZMod 3) = epsMod3 eps * (k : ZMod 3) := by
      push_cast; simp [show (3 : ZMod 3) = 0 by decide]
    have hmc : (((3 * (m : ℤ) + k : ℤ) : ℝ) : ℂ) = ((3 * (m : ℤ) + k : ℤ) : ℂ) := Complex.ofReal_intCast _
    unfold Yseq ySol; dsimp [P, Function.comp_apply]; rw [hmod, ← hmc]
  have hX_0 := hY_mod_lim 0; have hX_m1 := hY_mod_lim (-1)
  have hfwd : Tendsto (fun m : ℕ => ((exactOrb eps heps a (3 * (m : ℤ))).1 - (m : ℝ) * (2 * Real.pi),
      (exactOrb eps heps a (3 * (m : ℤ))).2)) atTop
      (𝓝 (if eps = 1 then (2 * Real.pi - pSaddle K_a, 2 * Real.pi - 2 * pSaddle K_a) else (pSaddle K_a, pSaddle K_a))) := by
    have h1 : Tendsto (fun m : ℕ => Real.pi + eps * (Yseq eps heps a (3 * (m : ℤ) + 0) + (exactCorrSeq eps heps a).1 (3 * (m : ℤ) + 0)))
        atTop (𝓝 (Real.pi + eps * (Real.pi / 3 + vFrozenR K_a (Real.pi / 3) (epsMod3 eps * (0 : ZMod 3))))) :=
      (hX_0.const_mul eps).const_add Real.pi
    have h2 : Tendsto (fun m : ℕ => ω + eps * ((Yseq eps heps a (3 * (m : ℤ) + 0) + (exactCorrSeq eps heps a).1 (3 * (m : ℤ) + 0)) -
        (Yseq eps heps a (3 * (m : ℤ) + (-1)) + (exactCorrSeq eps heps a).1 (3 * (m : ℤ) + (-1)))))
        atTop (𝓝 (ω + eps * ((Real.pi / 3 + vFrozenR K_a (Real.pi / 3) (epsMod3 eps * (0 : ZMod 3))) -
          (Real.pi / 3 + vFrozenR K_a (Real.pi / 3) (epsMod3 eps * ((-1 : ℤ) : ZMod 3)))))) :=
      ((hX_0.sub hX_m1).const_mul eps).const_add ω
    have hpair := h1.prodMk_nhds h2
    have heq_fn : (fun m : ℕ => ((exactOrb eps heps a (3 * (m : ℤ))).1 - (m : ℝ) * (2 * Real.pi),
        (exactOrb eps heps a (3 * (m : ℤ))).2)) =
        fun m : ℕ => (Real.pi + eps * (Yseq eps heps a (3 * (m : ℤ) + 0) + (exactCorrSeq eps heps a).1 (3 * (m : ℤ) + 0)),
          ω + eps * ((Yseq eps heps a (3 * (m : ℤ) + 0) + (exactCorrSeq eps heps a).1 (3 * (m : ℤ) + 0)) -
            (Yseq eps heps a (3 * (m : ℤ) + (-1)) + (exactCorrSeq eps heps a).1 (3 * (m : ℤ) + (-1))))) := by
      funext m; ext <;> (unfold exactOrb exactOrbX ω; simp only [add_zero, ← sub_eq_add_neg]; push_cast; ring)
    rw [heq_fn]
    rcases heps with rfl | rfl
    · simp only [↓reduceIte, epsMod3, mul_zero, Int.cast_neg, Int.cast_one, one_mul,
        show (-1 : ZMod 3) = 2 by decide] at hpair ⊢
      convert hpair using 2; ext <;> (dsimp [ω] at hp_eq ⊢; linarith)
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, epsMod3, mul_zero, Int.cast_neg, Int.cast_one,
        show (-1 : ZMod 3) * (-1 : ZMod 3) = 1 by decide] at hpair ⊢
      convert hpair using 2; ext <;> (dsimp [ω] at hp_eq ⊢; linarith)
  refine ⟨hfwd, ?_⟩
  have hrev_cont : Continuous (radianRev K_a) := by unfold radianRev; fun_prop
  have hbwd := (hrev_cont.tendsto _).comp hfwd
  have hfn_bwd : (radianRev K_a ∘ fun m : ℕ => ((exactOrb eps heps a (3 * (m : ℤ))).1 - (m : ℝ) * (2 * Real.pi),
      (exactOrb eps heps a (3 * (m : ℤ))).2)) =
      fun m : ℕ => ((exactOrb eps heps a (-(3 * (m : ℤ)))).1 + (m : ℝ) * (2 * Real.pi),
        (exactOrb eps heps a (-(3 * (m : ℤ)))).2) := by
    funext m; dsimp [Function.comp_apply, radianRev]
    have hr := hrev (3 * (m : ℤ)); dsimp [radianRev] at hr
    rw [show (exactOrb eps heps a (3 * (m : ℤ))).1 - (m : ℝ) * (2 * Real.pi) =
        (exactOrb eps heps a (3 * (m : ℤ))).1 + ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, hr]
    ext
    · dsimp; push_cast; ring
    · dsimp
  rw [hfn_bwd] at hbwd
  have hp_eq_s := pSaddle_eq hKa_pos hKa_lt1
  rcases heps with rfl | rfl
  · simp only [↓reduceIte] at hbwd ⊢
    convert hbwd using 2; dsimp [radianRev]; rw [Real.sin_two_pi_sub]; ext <;> dsimp <;> linarith
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hbwd ⊢
    convert hbwd using 2; dsimp [radianRev]; ext
    · dsimp
    · dsimp; linarith

private lemma exactOrb_momentum_profile_aux {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    {a b R_u C_vf C_f : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hab : a * b ≤ 1 / 2)
    (hRu1 : 1 ≤ R_u) (hCvf1 : 1 ≤ C_vf)
    (hd_le_a2 : ‖exactCorrSeq eps heps a‖ ≤ a ^ 2)
    (hU_ball : MemUBall a b R_u (uSol (r01KernelPack eps heps) a))
    (hu1_bd : ∀ x : ℝ, |((uSol (r01KernelPack eps heps) a).2.1 (x : ℂ)).re| ≤ R_u * a ^ ((7 : ℝ) / 3))
    (hv_approx : ∀ (x : ℝ) (r : ZMod 3),
      |(vSol (r01KernelPack eps heps) a (uSol (r01KernelPack eps heps) a) (x : ℂ) r).re -
        (2 * a ^ ((2 : ℝ) / 3) / 3) * Real.sin ((r.val : ℝ) * ω + wProfile eps heps a x)| ≤
        (C_vf + 4 * C_f) * a ^ ((4 : ℝ) / 3))
    (hv_bd : ∀ (x : ℝ) (r : ZMod 3),
      |(vSol (r01KernelPack eps heps) a (uSol (r01KernelPack eps heps) a) (x : ℂ) r).re| ≤
        (C_vf + 32) * a ^ ((2 : ℝ) / 3))
    (hQ_bd : ∀ n : ℤ,
      |exactOrbX eps heps a n - ((n : ℝ) * ω + Q_conn eps (a * (n : ℝ)))| ≤
        (R_u + C_vf + 32 + 1) * a ^ ((2 : ℝ) / 3)) (n : ℤ) :
    let K_a : ℝ := 2 * a ^ ((2 : ℝ) / 3)
    let C_x : ℝ := R_u + C_vf + 32 + 1
    let C_p : ℝ := 2 / 3 + R_u + 2 * C_vf + 8 * C_f + 4 * C_x + 4
    |((exactOrb eps heps a n).2 -
      (ω - (K_a / 6) * (Real.sin (exactOrbX eps heps a n + ω) - Real.sin (exactOrbX eps heps a n - ω)) -
        (K_a / 2) * Real.sin (exactOrbX eps heps a n))) / a - Y_conn eps (a * (n : ℝ))| ≤
      C_p * a ^ ((1 : ℝ) / 3) := by
  intro K_a C_x C_p
  let P := r01KernelPack eps heps
  have heps_sq : eps ^ 2 = 1 := by rcases heps with rfl | rfl <;> norm_num
  have heps_abs : |eps| = 1 := by rcases heps with rfl | rfl <;> norm_num
  have heps_sin : ∀ u : ℝ, eps * Real.sin (eps * u) = Real.sin u := fun u => by
    rcases heps with rfl | rfl
    · simp
    · simp [Real.sin_neg]
  have hsin_sum : Real.sin (exactOrbX eps heps a n + ω) + Real.sin (exactOrbX eps heps a n) +
      Real.sin (exactOrbX eps heps a n - ω) = 0 := by
    rw [Real.sin_add, Real.sin_sub]
    have hcw : Real.cos ω = -(1 / 2 : ℝ) := by unfold ω; exact cos_two_pi_div_three
    rw [hcw]; ring
  have hPK_id : (ω - (K_a / 6) * (Real.sin (exactOrbX eps heps a n + ω) - Real.sin (exactOrbX eps heps a n - ω)) -
      (K_a / 2) * Real.sin (exactOrbX eps heps a n)) =
      ω - (K_a / 3) * Real.sin (exactOrbX eps heps a n) + (K_a / 3) * Real.sin (exactOrbX eps heps a n - ω) := by
    linear_combination -(K_a / 6) * hsin_sum
  have hv_sin_err : ∀ m : ℤ,
      |eps * (vSol P a (uSol P a) ((m : ℝ) : ℂ) (epsMod3 eps * (m : ZMod 3))).re -
        (-(K_a / 3) * Real.sin (exactOrbX eps heps a m))| ≤ (C_vf + 4 * C_f + C_x) * a ^ ((4 : ℝ) / 3) := fun m => by
    have h1 := hv_approx (m : ℝ) (epsMod3 eps * (m : ZMod 3))
    have hph := (phase3_eps_mod_sin_cos heps m (wProfile eps heps a m)).1
    have hsin_m : eps * ((K_a / 3) * Real.sin (eps * (m : ℝ) * ω + wProfile eps heps a m)) =
        -(K_a / 3) * Real.sin ((m : ℝ) * ω + Real.pi + eps * wProfile eps heps a m) := by
      have harg : eps * (m : ℝ) * ω + wProfile eps heps a m = eps * ((m : ℝ) * ω + eps * wProfile eps heps a m) := by
        linear_combination -wProfile eps heps a m * heps_sq
      rw [harg, show eps * (K_a / 3 * Real.sin _) = (K_a / 3) * (eps * Real.sin _) by ring, heps_sin,
        show (m : ℝ) * ω + Real.pi + eps * wProfile eps heps a m =
          ((m : ℝ) * ω + eps * wProfile eps heps a m) + Real.pi by ring, Real.sin_add_pi]; ring
    have hXm_diff : |exactOrbX eps heps a m - ((m : ℝ) * ω + Real.pi + eps * wProfile eps heps a m)| ≤
        (C_vf + 32 + 1) * a ^ ((2 : ℝ) / 3) := by
      have hsub : exactOrbX eps heps a m - ((m : ℝ) * ω + Real.pi + eps * wProfile eps heps a m) =
          eps * ((vSol P a (uSol P a) ((m : ℝ) : ℂ) (epsMod3 eps * (m : ZMod 3))).re + (exactCorrSeq eps heps a).1 m) := by
        unfold exactOrbX Yseq ySol wProfile; dsimp [P]; ring
      rw [hsub, abs_mul, heps_abs, one_mul]
      have ha2 : a ^ 2 ≤ a ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_natCast a 2]; exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by norm_num)
      have hv1 := hv_bd (m : ℝ) (epsMod3 eps * (m : ZMod 3))
      have hd1 : |(exactCorrSeq eps heps a).1 m| ≤ a ^ 2 := (abs_apply_le_norm_L2Z _ m).trans hd_le_a2
      exact (abs_add_le _ _).trans (by linarith)
    have hsin_lip : |(-(K_a / 3) * Real.sin ((m : ℝ) * ω + Real.pi + eps * wProfile eps heps a m)) -
        (-(K_a / 3) * Real.sin (exactOrbX eps heps a m))| ≤ C_x * a ^ ((4 : ℝ) / 3) := by
      set A := (m : ℝ) * ω + Real.pi + eps * wProfile eps heps a m
      set B := exactOrbX eps heps a m
      rw [show -(K_a / 3) * Real.sin A - -(K_a / 3) * Real.sin B = -(K_a / 3) * (Real.sin A - Real.sin B) by ring,
        abs_mul, abs_neg, abs_of_pos (by dsimp [K_a]; positivity : 0 < K_a / 3)]
      have ha43 : a ^ ((2 : ℝ) / 3) * a ^ ((2 : ℝ) / 3) = a ^ ((4 : ℝ) / 3) := by rw [← Real.rpow_add ha0]; norm_num
      have hlip : |Real.sin A - Real.sin B| ≤ (C_vf + 32 + 1) * a ^ ((2 : ℝ) / 3) :=
        (Real.abs_sin_sub_sin_le A B).trans ((abs_sub_comm A B).le.trans hXm_diff)
      calc (K_a / 3) * |Real.sin A - Real.sin B| ≤ (K_a / 3) * ((C_vf + 32 + 1) * a ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hlip (by dsimp [K_a]; positivity)
        _ = (2 / 3) * (C_vf + 32 + 1) * a ^ ((4 : ℝ) / 3) := by dsimp [K_a]; rw [← ha43]; ring
        _ ≤ C_x * a ^ ((4 : ℝ) / 3) := mul_le_mul_of_nonneg_right (by dsimp [C_x]; linarith) (by positivity)
    rw [hph] at h1
    have h1' : |eps * (vSol P a (uSol P a) ((m : ℝ) : ℂ) (epsMod3 eps * (m : ZMod 3))).re -
        (-(K_a / 3) * Real.sin ((m : ℝ) * ω + Real.pi + eps * wProfile eps heps a m))| ≤
        (C_vf + 4 * C_f) * a ^ ((4 : ℝ) / 3) := by
      rw [← hsin_m, ← mul_sub, abs_mul, heps_abs, one_mul]; exact h1
    have htri := abs_add_le
      (eps * (vSol P a (uSol P a) ((m : ℝ) : ℂ) (epsMod3 eps * (m : ZMod 3))).re -
        (-(K_a / 3) * Real.sin ((m : ℝ) * ω + Real.pi + eps * wProfile eps heps a m)))
      ((-(K_a / 3) * Real.sin ((m : ℝ) * ω + Real.pi + eps * wProfile eps heps a m)) -
        (-(K_a / 3) * Real.sin (exactOrbX eps heps a m)))
    rw [show _ + _ = eps * (vSol P a (uSol P a) ((m : ℝ) : ℂ) (epsMod3 eps * (m : ZMod 3))).re -
        (-(K_a / 3) * Real.sin (exactOrbX eps heps a m)) by ring] at htri
    linarith
  have hf_diff := fStrip_step_diff_le ha0 n
  have hu_diff : |((uSol P a).1 ((n : ℝ) : ℂ)).re - ((uSol P a).1 (((n - 1 : ℤ) : ℝ) : ℂ)).re| ≤ R_u * a ^ ((7 : ℝ) / 3) := by
    have hdu : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((uSol P a).1 (s : ℂ)).re) (((uSol P a).2.1 (t : ℂ)).re) t := fun t =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((hU_ball.2.2.2.1 (t : ℂ) (by rw [mem_openStripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha0 hab).1)).1.comp_ofReal)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => ((uSol P a).1 (s : ℂ)).re)
      (f' := fun t : ℝ => ((uSol P a).2.1 (t : ℂ)).re) (s := Set.univ)
      (fun t _ => (hdu t).hasDerivWithinAt) (fun t _ => by simpa [Real.norm_eq_abs] using hu1_bd t)
      convex_univ (mem_univ (((n - 1 : ℤ) : ℝ))) (mem_univ (n : ℝ))
    simpa [Real.norm_eq_abs, show (n : ℝ) - ((n - 1 : ℤ) : ℝ) = 1 by push_cast; ring] using h
  have hsin_prev : |(K_a / 3) * Real.sin (exactOrbX eps heps a (n - 1)) -
      (K_a / 3) * Real.sin (exactOrbX eps heps a n - ω)| ≤ 2 * C_x * a ^ ((4 : ℝ) / 3) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by dsimp [K_a]; positivity : 0 < K_a / 3)]
    have hX_gap : |exactOrbX eps heps a (n - 1) - (exactOrbX eps heps a n - ω)| ≤ (2 * C_x + 1) * a ^ ((2 : ℝ) / 3) := by
      have hq1 := hQ_bd n; have hq2 := hQ_bd (n - 1)
      have hQ_lip := Q_conn_step_diff_le heps ha0 n
      have ha1_23 : a ≤ a ^ ((2 : ℝ) / 3) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by norm_num : (2 : ℝ) / 3 ≤ 1)
      have hsplit : exactOrbX eps heps a (n - 1) - (exactOrbX eps heps a n - ω) =
          (exactOrbX eps heps a (n - 1) - (((n - 1 : ℤ) : ℝ) * ω + Q_conn eps (a * ((n - 1 : ℤ) : ℝ)))) -
          (exactOrbX eps heps a n - ((n : ℝ) * ω + Q_conn eps (a * (n : ℝ)))) -
          (Q_conn eps (a * (n : ℝ)) - Q_conn eps (a * ((n - 1 : ℤ) : ℝ))) := by push_cast; ring
      rw [hsplit]
      refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_; dsimp [C_x]; linarith
    have ha43 : a ^ ((2 : ℝ) / 3) * a ^ ((2 : ℝ) / 3) = a ^ ((4 : ℝ) / 3) := by rw [← Real.rpow_add ha0]; norm_num
    calc (K_a / 3) * |Real.sin _ - Real.sin _|
        ≤ (K_a / 3) * ((2 * C_x + 1) * a ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans hX_gap) (by dsimp [K_a]; positivity)
      _ = (2 / 3) * (2 * C_x + 1) * a ^ ((4 : ℝ) / 3) := by dsimp [K_a]; rw [← ha43]; ring
      _ ≤ 2 * C_x * a ^ ((4 : ℝ) / 3) := mul_le_mul_of_nonneg_right (by dsimp [C_x]; linarith) (by positivity)
  rw [hPK_id]
  set numP : ℝ := (exactOrb eps heps a n).2 -
    (ω - (K_a / 3) * Real.sin (exactOrbX eps heps a n) + (K_a / 3) * Real.sin (exactOrbX eps heps a n - ω))
  have hnum_eq : numP - a * Y_conn eps (a * (n : ℝ)) =
      eps * ((fStrip a ((n : ℝ) : ℂ)).re - (fStrip a (((n - 1 : ℤ) : ℝ) : ℂ)).re - (phiStrip a ((n : ℝ) : ℂ)).re) +
      eps * (((uSol P a).1 ((n : ℝ) : ℂ)).re - ((uSol P a).1 (((n - 1 : ℤ) : ℝ) : ℂ)).re) +
      (eps * (vSol P a (uSol P a) ((n : ℝ) : ℂ) (epsMod3 eps * (n : ZMod 3))).re - (-(K_a / 3) * Real.sin (exactOrbX eps heps a n))) -
      (eps * (vSol P a (uSol P a) (((n - 1 : ℤ) : ℝ) : ℂ) (epsMod3 eps * ((n - 1 : ℤ) : ZMod 3))).re -
        (-(K_a / 3) * Real.sin (exactOrbX eps heps a (n - 1)))) +
      ((K_a / 3) * Real.sin (exactOrbX eps heps a (n - 1)) - (K_a / 3) * Real.sin (exactOrbX eps heps a n - ω)) +
      eps * ((exactCorrSeq eps heps a).1 n - (exactCorrSeq eps heps a).1 (n - 1)) := by
    rw [← phiStrip_re_eq_Y_conn]; dsimp only [numP]; unfold exactOrb exactOrbX Yseq ySol; dsimp [P]
    push_cast; ring
  rw [show numP / a - Y_conn eps (a * (n : ℝ)) = (numP - a * Y_conn eps (a * (n : ℝ))) / a by field_simp [ha0.ne'],
    abs_div, abs_of_pos ha0, div_le_iff₀ ha0, hnum_eq]
  have ha2_43 : a ^ 2 ≤ a ^ ((4 : ℝ) / 3) := by rw [← Real.rpow_natCast a 2]; exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by norm_num)
  have ha73_43 : a ^ ((7 : ℝ) / 3) ≤ a ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by norm_num)
  have ha_13 : C_p * a ^ ((1 : ℝ) / 3) * a = C_p * a ^ ((4 : ℝ) / 3) := by
    rw [mul_assoc, show a ^ ((1 : ℝ) / 3) * a = a ^ ((1 : ℝ) / 3) * a ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add ha0]; norm_num
  rw [ha_13]
  have hd_diff : |eps * ((exactCorrSeq eps heps a).1 n - (exactCorrSeq eps heps a).1 (n - 1))| ≤ 2 * a ^ ((4 : ℝ) / 3) := by
    rw [abs_mul, heps_abs, one_mul]
    have hd1 : |(exactCorrSeq eps heps a).1 n| ≤ a ^ 2 := (abs_apply_le_norm_L2Z _ n).trans hd_le_a2
    have hd2 : |(exactCorrSeq eps heps a).1 (n - 1)| ≤ a ^ 2 := (abs_apply_le_norm_L2Z _ (n - 1)).trans hd_le_a2
    exact (abs_sub _ _).trans (by linarith)
  have he1 : |eps * ((fStrip a ((n : ℝ) : ℂ)).re - (fStrip a (((n - 1 : ℤ) : ℝ) : ℂ)).re - (phiStrip a ((n : ℝ) : ℂ)).re)| ≤
      (2 / 3) * a ^ ((4 : ℝ) / 3) := by
    rw [abs_mul, heps_abs, one_mul]; exact hf_diff.trans (by nlinarith)
  have he2 : |eps * (((uSol P a).1 ((n : ℝ) : ℂ)).re - ((uSol P a).1 (((n - 1 : ℤ) : ℝ) : ℂ)).re)| ≤
      R_u * a ^ ((4 : ℝ) / 3) := by
    rw [abs_mul, heps_abs, one_mul]; exact hu_diff.trans (by nlinarith [hRu1])
  have he3 := hv_sin_err n; have he4 := hv_sin_err (n - 1)
  simp only [Complex.ofReal_intCast] at he1 he2 he3 he4
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)).trans ?_
  dsimp [C_p]; linarith [Real.rpow_nonneg ha0.le ((4 : ℝ) / 3)]

theorem exactOrb_step_profile_and_tail {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ a_orb C_orb : ℝ, 0 < a_orb ∧ a_orb ≤ 1 ∧ 1 ≤ C_orb ∧ ∀ {a : ℝ}, 0 < a → a ≤ a_orb →
      let K_a : ℝ := 2 * a ^ ((2 : ℝ) / 3)
      let η : ℝ := Real.pi / (2 * a)
      ‖exactCorrSeq eps heps a‖ ≤ C_orb / a ^ 2 * Real.exp (-T_r01 * η) ∧
      (∀ n : ℤ, (exactCorrSeq eps heps a).1 (-n) = -(exactCorrSeq eps heps a).1 n) ∧
      (∀ n : ℤ, Δseq (fun m => Yseq eps heps a m + (exactCorrSeq eps heps a).1 m) n =
        -K_a * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n + (exactCorrSeq eps heps a).1 n)) ∧
      (∀ n : ℤ, exactOrb eps heps a (n + 1) = radianStep K_a (exactOrb eps heps a n)) ∧
      (exactOrb eps heps a 0).1 = Real.pi ∧
      (∀ n : ℤ, exactOrb eps heps a (-n) = radianRev K_a (exactOrb eps heps a n)) ∧
      (∀ n : ℤ, |exactOrbX eps heps a n - ((n : ℝ) * ω + Q_conn eps (a * (n : ℝ)))| ≤ C_orb * a ^ ((2 : ℝ) / 3)) ∧
      (∀ n : ℤ,
        |((exactOrb eps heps a n).2 -
          (ω - (K_a / 6) * (Real.sin (exactOrbX eps heps a n + ω) - Real.sin (exactOrbX eps heps a n - ω)) -
            (K_a / 2) * Real.sin (exactOrbX eps heps a n))) / a - Y_conn eps (a * (n : ℝ))| ≤
          C_orb * a ^ ((1 : ℝ) / 3)) ∧
      (let p := pSaddle K_a
       let z_p : ℝ × ℝ := if eps = 1 then (2 * Real.pi - p, 2 * Real.pi - 2 * p) else (p, p)
       let z_m : ℝ × ℝ := if eps = 1 then (p, p) else (2 * Real.pi - p, 2 * Real.pi - 2 * p)
       Tendsto (fun m : ℕ => ((exactOrb eps heps a (3 * (m : ℤ))).1 - (m : ℝ) * (2 * Real.pi),
         (exactOrb eps heps a (3 * (m : ℤ))).2)) atTop (𝓝 z_p) ∧
       Tendsto (fun m : ℕ => ((exactOrb eps heps a (-(3 * (m : ℤ)))).1 + (m : ℝ) * (2 * Real.pi),
         (exactOrb eps heps a (-(3 * (m : ℤ)))).2)) atTop (𝓝 z_m)) := by
  let P := r01KernelPack eps heps
  obtain ⟨a_d, C_d, had_pos, had_le1, hCd1, hd_all⟩ := exactCorrSeq_spec heps
  obtain ⟨b_u, R_u, hbu1024, hRu1, hsmall_u, hu_all⟩ := uSol_exists_and_eq P
  obtain ⟨b_v, C_v, hbv1024, hCv0, hv_all⟩ := vSol_exists_endVal_and_symm P
  obtain ⟨b_vf, C_vf, hbvf1024, hCvf1, hvf_all⟩ := vSol_sub_vFrozen_real_bound P
  obtain ⟨C_f, hCf_nn, hvf_cm⟩ := vFrozen_cubic_mean_bound
  obtain ⟨b_inv, hbinv_1026, hinv_all⟩ := sampled_real_inv_and_identities heps
  let b : ℝ := max (max b_u b_v) (max b_vf b_inv) + 4
  have hb_u : b_u ≤ b := by dsimp [b]; linarith [le_max_left b_u b_v, le_max_left (max b_u b_v) (max b_vf b_inv)]
  have hb_v : b_v ≤ b := by dsimp [b]; linarith [le_max_right b_u b_v, le_max_left (max b_u b_v) (max b_vf b_inv)]
  have hb_vf : b_vf ≤ b := by dsimp [b]; linarith [le_max_left b_vf b_inv, le_max_right (max b_u b_v) (max b_vf b_inv)]
  have hb_inv : b_inv + 3 ≤ b := by dsimp [b]; linarith [le_max_right b_vf b_inv, le_max_right (max b_u b_v) (max b_vf b_inv)]
  have hb1024 : 1024 ≤ b := le_trans hbu1024 hb_u
  have hsmall_b : R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hb_u (by norm_num)) (by linarith)).trans hsmall_u
  have hcb_pos : 0 < T_r01 * (Real.pi / 2) := mul_pos T_r01_pos (by positivity)
  have hexp_small : ∃ a_e : ℝ, 0 < a_e ∧ ∀ {a : ℝ}, 0 < a → a ≤ a_e →
      C_d / a ^ 2 * Real.exp (-T_r01 * (Real.pi / (2 * a))) ≤ a ^ 2 := by
    let c := T_r01 * (Real.pi / 2)
    let a_e := c ^ 5 / (3125 * C_d)
    refine ⟨a_e, by dsimp [a_e, c]; positivity, fun {a} ha0 ha_le => ?_⟩
    have hexp5 : (c / (5 * a)) ^ 5 ≤ Real.exp (c / a) := by
      have h1 : (c / (5 * a)) ^ 5 ≤ (Real.exp (c / (5 * a))) ^ 5 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c / (5 * a))]) 5
      rwa [← Real.exp_natCast_mul, show (5 : ℕ) * (c / (5 * a)) = c / a by push_cast; field_simp [ha0.ne']] at h1
    have hca : a * (3125 * C_d) ≤ c ^ 5 := (le_div_iff₀ (by positivity)).mp ha_le
    have hle : C_d ≤ a ^ 4 * Real.exp (c / a) := by
      have h1 : C_d ≤ a ^ 4 * (c / (5 * a)) ^ 5 := by
        rw [show a ^ 4 * (c / (5 * a)) ^ 5 = c ^ 5 / (3125 * a) by field_simp [ha0.ne']; ring,
          le_div_iff₀ (by positivity : 0 < 3125 * a)]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hexp5 (by positivity))
    have heq_e : Real.exp (-T_r01 * (Real.pi / (2 * a))) = (Real.exp (c / a))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; dsimp [c]; ring
    rw [heq_e, show C_d / a ^ 2 * (Real.exp (c / a))⁻¹ =
        C_d / (a ^ 2 * Real.exp (c / a)) by field_simp [ha0.ne', (Real.exp_pos _).ne'],
      div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨a_e, hae_pos, hae_bd⟩ := hexp_small
  let a_orb : ℝ := min (min a_d a_e) (1 / (2 * b))
  have haorb_pos : 0 < a_orb := lt_min (lt_min had_pos hae_pos) (by positivity)
  have haorb_le1 : a_orb ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans had_le1
  let C_x : ℝ := R_u + C_vf + 32 + 1
  let C_p : ℝ := 2 / 3 + R_u + 2 * C_vf + 8 * C_f + 4 * C_x + 4
  let C_orb : ℝ := max (max C_d C_x) C_p
  refine ⟨a_orb, C_orb, haorb_pos, haorb_le1, le_trans hCd1 ((le_max_left _ _).trans (le_max_left _ _)), fun {a} ha0 ha_le => ?_⟩
  have ha_d : a ≤ a_d := ha_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha_e : a ≤ a_e := ha_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hab : a * b ≤ 1 / 2 := by
    have h1 : a ≤ 1 / (2 * b) := ha_le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity : 0 < 2 * b)] at h1; linarith
  have ha_inv : a * (b_inv + 3) ≤ 1 / 2 := by nlinarith
  obtain ⟨ha1, hK64⟩ := a_rpow_small_of_b_ge_1024 ha0 hb1024 hab
  let K_a : ℝ := 2 * a ^ ((2 : ℝ) / 3)
  have hKa_pos : 0 < K_a := by dsimp [K_a]; positivity
  have hKa_le1 : K_a ≤ 1 := by
    have h := hK64; rw [abs_of_pos hKa_pos] at h; linarith
  obtain ⟨hd_norm, hd_odd, hd_eq⟩ := hd_all ha0 ha_d
  have hd_le_a2 : ‖exactCorrSeq eps heps a‖ ≤ a ^ 2 := hd_norm.trans (hae_bd ha0 ha_e)
  have hd_norm_orb : ‖exactCorrSeq eps heps a‖ ≤ C_orb / a ^ 2 * Real.exp (-T_r01 * (Real.pi / (2 * a))) :=
    hd_norm.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (sq_nonneg a)) (Real.exp_pos _).le)
  have heps_sq : eps ^ 2 = 1 := by rcases heps with rfl | rfl <;> norm_num
  have heps_abs : |eps| = 1 := by rcases heps with rfl | rfl <;> norm_num
  have heps_sin : ∀ u : ℝ, eps * Real.sin (eps * u) = Real.sin u := fun u => by
    rcases heps with rfl | rfl
    · simp
    · simp [Real.sin_neg]
  -- 1. Exact orbit recurrence, `X_0 = π`, and reverser symmetry
  have hstep : ∀ n : ℤ, exactOrb eps heps a (n + 1) = radianStep K_a (exactOrb eps heps a n) := fun n => by
    have hΔX : Δseq (exactOrbX eps heps a) n = K_a * Real.sin (exactOrbX eps heps a n) := by
      have h1 : Δseq (exactOrbX eps heps a) n = eps * Δseq (fun m => Yseq eps heps a m + (exactCorrSeq eps heps a).1 m) n := by
        unfold Δseq exactOrbX; push_cast; ring
      rw [h1, hd_eq n]
      have harg : eps * (n : ℝ) * ω + Yseq eps heps a n + (exactCorrSeq eps heps a).1 n =
          eps * ((n : ℝ) * ω + eps * (Yseq eps heps a n + (exactCorrSeq eps heps a).1 n)) := by
        linear_combination -(Yseq eps heps a n + (exactCorrSeq eps heps a).1 n) * heps_sq
      rw [harg, show eps * (-K_a * Real.sin _) = -K_a * (eps * Real.sin _) by ring, heps_sin]
      have hpi : exactOrbX eps heps a n = ((n : ℝ) * ω + eps * (Yseq eps heps a n + (exactCorrSeq eps heps a).1 n)) + Real.pi := by
        unfold exactOrbX; ring
      rw [hpi, Real.sin_add_pi]; ring
    unfold exactOrb radianStep; unfold Δseq at hΔX
    ext
    · dsimp; linarith
    · dsimp; simp only [add_sub_cancel_right]; linarith
  have hX0 : (exactOrb eps heps a 0).1 = Real.pi := by
    have hY0 : Yseq eps heps a 0 = 0 := by have h := ((hinv_all ha0 ha_inv).2.2.2 0).1; rw [neg_zero] at h; linarith
    have hd0 : (exactCorrSeq eps heps a).1 0 = 0 := (exactCorrSeq eps heps a).2
    change exactOrbX eps heps a 0 = Real.pi
    unfold exactOrbX; simp [hY0, hd0]
  have hrev : ∀ n : ℤ, exactOrb eps heps a (-n) = radianRev K_a (exactOrb eps heps a n) :=
    radianOrbit_rev_symm K_a (exactOrb eps heps a) hstep hX0
  -- Strip bounds on `uSol` and `vSol` on `ℝ`
  obtain ⟨hU_ball, _, _, _, _, hU_real, _⟩ := hu_all ha0 hb_u hab
  obtain ⟨hv_end, _⟩ := hv_all ha0 hb_v hab (by linarith) hsmall_b
  have hreal_smem : ∀ x : ℝ, (x : ℂ) ∈ stripS a b := fun x =>
    (openStripS_props ha0 hab).2.2.2.2 (by rw [mem_openStripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha0 hab).1)
  have hrpow_x : ∀ (x d : ℝ), (rhoS a (x : ℂ)) ^ (-d) = a ^ d := fun x d => by
    rw [rhoS_ofReal ha0 x, one_div, Real.inv_rpow ha0.le, Real.rpow_neg ha0.le, inv_inv]
  have hu0_bd : ∀ x : ℝ, |((uSol P a).1 (x : ℂ)).re| ≤ R_u * a ^ ((4 : ℝ) / 3) := fun x => by
    have h := (hU_ball.2.2.2.2 (x : ℂ) (hreal_smem x)).1
    rw [show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring, hrpow_x] at h
    exact (Complex.abs_re_le_norm _).trans ((h.trans (mul_le_mul_of_nonneg_left (tailL_le_one ha0.le _) (by positivity))).trans_eq (mul_one _))
  have hu1_bd : ∀ x : ℝ, |((uSol P a).2.1 (x : ℂ)).re| ≤ R_u * a ^ ((7 : ℝ) / 3) := fun x => by
    have h := (hU_ball.2.2.2.2 (x : ℂ) (hreal_smem x)).2.1
    rw [show -(7 : ℝ) / 3 = -((7 : ℝ) / 3) by ring, hrpow_x] at h
    exact (Complex.abs_re_le_norm _).trans ((h.trans (mul_le_mul_of_nonneg_left (tailL_le_one ha0.le _) (by positivity))).trans_eq (mul_one _))
  have hwf_im0 : ∀ x : ℝ, (fStrip a (x : ℂ) + (uSol P a).1 (x : ℂ)).im = 0 := fun x => by
    rw [Complex.add_im, fStrip_ofReal, Complex.ofReal_im, (hU_real x).1, add_zero]
  have hv_approx : ∀ (x : ℝ) (r : ZMod 3),
      |(vSol P a (uSol P a) (x : ℂ) r).re - (K_a / 3) * Real.sin ((r.val : ℝ) * ω + wProfile eps heps a x)| ≤
        (C_vf + 4 * C_f) * a ^ ((4 : ℝ) / 3) := fun x r => by
    have h1 := hvf_all ha0 hb_vf hab (by linarith) hsmall_b hU_ball (fun u => (hU_real u).1) x r
    have h2 := (hvf_cm hK64 (by rw [hwf_im0 x, abs_zero]; norm_num)).2.1 r
    have hwf_eq : fStrip a (x : ℂ) + (uSol P a).1 (x : ℂ) = (wProfile eps heps a x : ℂ) := by
      apply Complex.ext
      · unfold wProfile; dsimp [P]
      · rw [Complex.ofReal_im]; exact hwf_im0 x
    have hsin_eq : (((K_a : ℂ) / 3) * Complex.sin (phase3 r (fStrip a (x : ℂ) + (uSol P a).1 (x : ℂ)))).re =
        (K_a / 3) * Real.sin ((r.val : ℝ) * ω + wProfile eps heps a x) := by
      rw [hwf_eq]; unfold phase3 omega3
      have harg : (((r.val : ℝ) * (2 * Real.pi / 3) : ℝ) : ℂ) + (wProfile eps heps a x : ℂ) =
          (((r.val : ℝ) * ω + wProfile eps heps a x : ℝ) : ℂ) := by unfold ω; push_cast; ring
      rw [harg, ← Complex.ofReal_sin,
        show ((K_a : ℂ) / 3) * ((Real.sin ((r.val : ℝ) * ω + wProfile eps heps a x) : ℝ) : ℂ) =
          (((K_a / 3) * Real.sin ((r.val : ℝ) * ω + wProfile eps heps a x) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have ha53_43 : a ^ ((5 : ℝ) / 3) ≤ a ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by norm_num)
    have hK2 : K_a ^ 2 = 4 * a ^ ((4 : ℝ) / 3) := by
      dsimp [K_a]; rw [mul_pow, ← Real.rpow_natCast (a ^ ((2 : ℝ) / 3)) 2, ← Real.rpow_mul ha0.le]; norm_num
    rw [← hsin_eq, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ((norm_sub_le_norm_sub_add_norm_sub _ (vFrozen K_a (fStrip a (x : ℂ) + (uSol P a).1 (x : ℂ)) r) _).trans ?_)
    rw [hK2] at h2
    calc _ ≤ C_vf * a ^ ((5 : ℝ) / 3) + C_f * (4 * a ^ ((4 : ℝ) / 3)) := add_le_add h1 h2
      _ ≤ C_vf * a ^ ((4 : ℝ) / 3) + 4 * C_f * a ^ ((4 : ℝ) / 3) := by nlinarith [ha53_43, hCvf1]
      _ = (C_vf + 4 * C_f) * a ^ ((4 : ℝ) / 3) := by ring
  have hv_bd : ∀ (x : ℝ) (r : ZMod 3), |(vSol P a (uSol P a) (x : ℂ) r).re| ≤ (C_vf + 32) * a ^ ((2 : ℝ) / 3) := fun x r => by
    have h1 := hvf_all ha0 hb_vf hab (by linarith) hsmall_b hU_ball (fun u => (hU_real u).1) x r
    have h2 := (norm_le_pi_norm (vFrozen K_a (fStrip a (x : ℂ) + (uSol P a).1 (x : ℂ))) r).trans
      (norm_vFrozen_le hK64 (by rw [hwf_im0 x, abs_zero]; norm_num))
    rw [abs_of_pos hKa_pos] at h2
    have ha53_23 : a ^ ((5 : ℝ) / 3) ≤ a ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by norm_num)
    refine (Complex.abs_re_le_norm _).trans ?_
    have htri := norm_le_norm_sub_add (vSol P a (uSol P a) (x : ℂ) r)
      (vFrozen K_a (fStrip a (x : ℂ) + (uSol P a).1 (x : ℂ)) r)
    dsimp [K_a] at h2; nlinarith [htri, h1, h2, ha53_23, hCvf1]
  -- 2. Slow-profile bounds
  have hQ_bd : ∀ n : ℤ, |exactOrbX eps heps a n - ((n : ℝ) * ω + Q_conn eps (a * (n : ℝ)))| ≤ C_x * a ^ ((2 : ℝ) / 3) := fun n => by
    have hdiff : exactOrbX eps heps a n - ((n : ℝ) * ω + Q_conn eps (a * (n : ℝ))) =
        eps * (((uSol P a).1 ((n : ℝ) : ℂ)).re + (vSol P a (uSol P a) ((n : ℝ) : ℂ) (epsMod3 eps * (n : ZMod 3))).re +
          (exactCorrSeq eps heps a).1 n) := by
      unfold exactOrbX Q_conn Yseq ySol; dsimp [P]
      rw [show eps * (4 * Real.arctan (Real.exp (a * (n : ℝ))) - Real.pi) / 3 =
        eps * ((4 * Real.arctan (Real.exp (a * (n : ℝ))) - Real.pi) / 3) by ring,
        ← fStrip_re_eq_arctan a (n : ℝ), Complex.ofReal_intCast]
      ring
    rw [hdiff, abs_mul, heps_abs, one_mul]
    have ha43 : a ^ ((4 : ℝ) / 3) ≤ a ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by norm_num)
    have ha2 : a ^ 2 ≤ a ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast a 2]; exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by norm_num)
    have hdn : |(exactCorrSeq eps heps a).1 n| ≤ a ^ 2 := (abs_apply_le_norm_L2Z _ n).trans hd_le_a2
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    have h1 := hu0_bd (n : ℝ); have h2 := hv_bd (n : ℝ) (epsMod3 eps * (n : ZMod 3))
    simp only [Complex.ofReal_intCast] at h1 h2
    dsimp [C_x]; nlinarith only [h1, h2, hdn, ha43, ha2, hRu1, Real.rpow_nonneg ha0.le ((2 : ℝ) / 3)]
  have hY_bd : ∀ n : ℤ,
      |((exactOrb eps heps a n).2 -
        (ω - (K_a / 6) * (Real.sin (exactOrbX eps heps a n + ω) - Real.sin (exactOrbX eps heps a n - ω)) -
          (K_a / 2) * Real.sin (exactOrbX eps heps a n))) / a - Y_conn eps (a * (n : ℝ))| ≤
        C_p * a ^ ((1 : ℝ) / 3) := fun n =>
    exactOrb_momentum_profile_aux heps ha0 ha1 hab hRu1 hCvf1 hd_le_a2 hU_ball hu1_bd hv_approx hv_bd hQ_bd n
  -- 3. Forward and backward `3 m` tail convergence to exact period-3 saddle orbit
  have htail := exactOrb_tail_convergence_aux heps ha0 hab hK64 hU_ball hv_end hrev
  exact ⟨hd_norm_orb, hd_odd, hd_eq, hstep, hX0, hrev,
    fun n => (hQ_bd n).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)),
    fun n => (hY_bd n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
    htail⟩

end R01
end Splitting
end SmallParameterStandardMap
