module

public import SmallParameterStandardMap.Splitting.R01.Step6c1b1a_PhiStripAndContour
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# `R01` Stage 6c1b1b: Strip Fourier Identities, Support Cutoffs, and `R01` Eq. `(8)` Bounds

Exports `strip_fourier_identities_and_bounds` for `P := r01KernelPack eps heps` (`0 < a`, `b_F ≤ b`,
`a * b ≤ 1 / 2`, `l : ZMod 3`, `ξ : ℝ`):
1. Reality of `r01Hat (mode3 ySol' l)` & `r01Hat (mode3 forceY' l)`, pure imaginarity of
   `r01Hat (mode3 defectE l)`, and mode-negation symmetries under `ξ ↦ -ξ`.
2. Exact multiplier identities for `mode3 ySol' l` and `mode3 defectE l`, yielding compact
   frequency support `r01Hat (mode3 ySol' l) ξ = 0` for `|ξ| ≥ T'_r01` and
   `r01Hat (mode3 defectE l) ξ = 0` for `|ξ| ≤ T_r01`.
3. `R01` eq. `(8)` exponential decay bounds:
   - `‖r01Hat (mode3 ySol' l) ξ‖ ≤ C_8 * exp (b * T'_r01) * exp (-(π / (2 a)) * |ξ|)`,
   - `‖r01Hat (mode3 forceY' l) ξ‖ ≤ C_8 * exp (-(π / (2 a) - b) * |ξ|)`,
   - `‖r01Hat (mode3 defectE l) ξ‖ ≤ C_8 * exp (-(π / (2 a) - b) * |ξ|) * min 1 (|ξ|⁻¹)`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology

private lemma mode3_neg_arg (v : ZMod 3 → ℂ) (l : ZMod 3) :
    mode3 (fun r => v (-r)) l = mode3 v (-l) := by
  revert l; refine zmod3_cases _ ?_ ?_ ?_ <;>
    (unfold mode3; simp only [zero_mul, one_mul, mul_one, mul_zero, neg_zero,
      show (-(1 : ZMod 3)) = 2 by decide, show (-(2 : ZMod 3)) = 1 by decide,
      show (2 * 2 : ZMod 3) = 1 by decide]; ring)

private lemma mode3_const_eq_zero (c : ℂ) {l : ZMod 3} (hl : l ≠ 0) :
    mode3 (fun _ => c) l = 0 :=
  zmod3_cases (fun r => r ≠ 0 → mode3 (fun _ => c) r = 0)
    (fun h => absurd rfl h)
    (fun _ => by
      unfold mode3; simp only [mul_zero, mul_one, one_mul, neg_zero,
        show (-(1 : ZMod 3)) = 2 by decide, show (-(2 : ZMod 3)) = 1 by decide,
        eMode3_vals]; ring)
    (fun _ => by
      unfold mode3; simp only [mul_zero, mul_one, one_mul, neg_zero,
        show (-(1 : ZMod 3)) = 2 by decide, show (-(2 : ZMod 3)) = 1 by decide,
        show (2 * 2 : ZMod 3) = 1 by decide, eMode3_vals]; ring)
    l hl

private lemma integrable_mul_exp_neg_I {g : ℝ → ℂ} (hg : Integrable g volume) (ν : ℝ) :
    Integrable (fun x : ℝ => g x * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ))) volume :=
  hg.norm.mono' (hg.aestronglyMeasurable.mul
    (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul, show -Complex.I * (x : ℂ) * (ν : ℂ) = ((-(x * ν) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])

theorem strip_fourier_identities_and_bounds {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ b_F C_8 : ℝ, 1026 ≤ b_F ∧ 1 ≤ C_8 ∧ ∀ {a b : ℝ},
      0 < a → b_F ≤ b → a * b ≤ 1 / 2 →
      let P := r01KernelPack eps heps
      ∀ (l : ZMod 3) (ξ : ℝ),
        (r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) ξ).im = 0 ∧
        (r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ξ).im = 0 ∧
        (r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ).re = 0 ∧
        r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) (-ξ) =
          r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) (-l)) ξ ∧
        r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) (-ξ) =
          -r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) (-l)) ξ ∧
        (l ≠ 0 → r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) ξ =
          -((multB_r01 eps l ξ : ℂ)) * r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ξ) ∧
        (T'_r01 ≤ |ξ| → r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) ξ = 0) ∧
        Complex.I * (ξ : ℂ) * r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ =
          (1 - (chi_r01 ξ : ℂ)) * r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ξ ∧
        (|ξ| ≤ T_r01 → r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ = 0) ∧
        ‖r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) ξ‖ ≤
          C_8 * Real.exp (b * T'_r01) * Real.exp (-(Real.pi / (2 * a)) * |ξ|) ∧
        ‖r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ξ‖ ≤
          C_8 * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) ∧
        ‖r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ‖ ≤
          C_8 * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) ∧
        (ξ ≠ 0 → ‖r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ‖ ≤
          C_8 * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) / |ξ|) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_0, hb0_1026, hholo_all⟩ := strip_profile_holo_and_opB eps heps
  obtain ⟨b_p, C_p, hbp_1026, hCp_nn, hprof_all⟩ := strip_profile_bounds eps heps
  obtain ⟨b_s, hbs_1026, hsymm_all⟩ := strip_profile_symm_and_defect_alg heps
  obtain ⟨b_d, C_d, hbd_1026, hCd1, hdef_all⟩ := strip_defect_bounds heps
  obtain ⟨b_u, R_u, hbu1024, hRu1, _, hu_all⟩ := uSol_exists_and_eq P
  let b_F : ℝ := max (max (max b_0 b_p) (max b_s b_d)) (b_u + 2)
  let C_8 : ℝ := max 1 (max (2 + R_u / (Real.pi * (4 / 3)) + C_p / (Real.pi * (2 / 3)))
    (max (C_p / (Real.pi * (2 / 3))) (C_d / (Real.pi * (2 / 3)))))
  refine ⟨b_F, C_8, le_trans hb0_1026 (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)), le_max_left _ _, ?_⟩
  intro a b ha hb hab
  let b1 : ℝ := b - 1
  have hb_0 : b_0 ≤ b := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hb
  have hb_p : b_p ≤ b := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hb
  have hb_s : b_s ≤ b := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hb
  have hb_d : b_d ≤ b := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hb
  have hb1_u : b_u ≤ b1 := by dsimp [b1, b_F] at hb ⊢; linarith [le_max_right (max (max b_0 b_p) (max b_s b_d)) (b_u + 2)]
  have hb_ge2 : 2 ≤ b := by linarith
  have hb_ge1 : 1 ≤ b := by linarith
  have hab1 : a * b1 ≤ 1 / 2 := by dsimp [b1]; nlinarith
  obtain ⟨hdiff_all, _, _, _, hderiv_all⟩ := hholo_all ha hb_0 hab
  have hprof := hprof_all ha hb_p hab
  obtain ⟨hsymm, hreal, _, hmode_nz, hmode0⟩ := hsymm_all ha hb_s hab
  have hdef := hdef_all ha hb_d hab
  obtain ⟨hU_ball1, _, _, _, _, _, hu_deriv1⟩ := hu_all ha hb1_u hab1
  have hstrip_sub1 : stripS a b ⊆ openStripS a b1 := fun z hz => by
    rw [mem_openStripS]; have h1 : |z.im| ≤ Real.pi / (2 * a) - b := hz; dsimp [b1]; linarith
  have hU_open1 : IsOpen (openStripS a b1) := (openStripS_props ha hab1).2.1
  have hreal_mem : ∀ x : ℝ, (x : ℂ) ∈ stripS a b := fun x => by
    rw [mem_stripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha hab).1.le
  have hmode_holo : ∀ (F : ℂ → ZMod 3 → ℂ), (∀ r, DifferentiableOn ℂ (fun t => F t r) (openStripS a b1)) →
      ∀ l, DifferentiableOn ℂ (fun t => mode3 (F t) l) (openStripS a b1) := fun F hF l => by
    unfold mode3
    exact (((((differentiableOn_const _).mul (hF 0)).add ((differentiableOn_const _).mul (hF 1))).add
      ((differentiableOn_const _).mul (hF 2))).div_const (3 : ℂ))
  have hmode_bd : ∀ (F : ℂ → ZMod 3 → ℂ) (C' d' : ℝ), 0 ≤ C' →
      (∀ t ∈ stripS a b, ∀ r, ‖F t r‖ ≤ C' * (rhoS a t) ^ (-d') * tailL a t) →
      ∀ l t, t ∈ stripS a b → ‖mode3 (F t) l‖ ≤ C' * (rhoS a t) ^ (-d') * tailL a t := fun F C' d' hC' hF l t ht =>
    ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
      ((pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hC' (Real.rpow_nonneg (rhoS_pos ha hb_ge1 hab ht).le _))
        (tailL_pos ha.le t).le)).mpr (hF t ht))
  have hdiff_N' : ∀ r, DifferentiableOn ℂ (fun t => forceY' P a t r) (openStripS a b1) := fun r =>
    ((hdiff_all r).2.2.1).deriv hU_open1
  have hdiff_E' : ∀ r, DifferentiableOn ℂ (fun t => defectE' P a t r) (openStripS a b1) := fun r =>
    ((hdiff_all r).2.2.2).deriv hU_open1
  have hdiff_v' : ∀ r, DifferentiableOn ℂ (fun t => deriv (fun w => vSol P a (uSol P a) w r) t) (openStripS a b1) := fun r => by
    have hv_eq : EqOn (fun t => deriv (fun w => vSol P a (uSol P a) w r) t)
        (fun t => ySol' P a t r - (phiStrip a t + (uSol P a).2.1 t)) (openStripS a b1) := fun t _ => by unfold ySol'; ring
    have hphi_d : DifferentiableOn ℂ (phiStrip a) (openStripS a b1) := fun z hz =>
      ((hasDerivAt_phiStrip (stripS_im_lt ha (by linarith : 1 ≤ b1) ((openStripS_props ha hab1).2.2.2.2 hz))).1.differentiableAt).differentiableWithinAt
    have hu1_d : DifferentiableOn ℂ (uSol P a).2.1 (openStripS a b1) := fun z hz =>
      ((hU_ball1.2.2.2.1 z hz).2.differentiableAt).differentiableWithinAt
    exact (((hdiff_all r).2.1).sub (hphi_d.add hu1_d)).congr hv_eq
  dsimp only; intro l ξ
  have hN'_int := strip_star_integrable_and_vanish ha hb_ge1 hab (by norm_num : (0 : ℝ) ≤ 5 / 3) hCp_nn
    ((hmode_holo _ hdiff_N' l).continuousOn.mono hstrip_sub1) (hmode_bd _ C_p (5 / 3) hCp_nn (fun t ht r => (hprof t ht r).2.2) l)
  have hE_int := strip_star_integrable_and_vanish ha hb_ge1 hab (by norm_num : (0 : ℝ) ≤ 5 / 3) (by linarith)
    ((hmode_holo (defectE P a) (fun r => (hdiff_all r).2.2.2) l).continuousOn.mono hstrip_sub1)
    (hmode_bd (defectE P a) C_d (5 / 3) (by linarith) (fun t ht r => (hdef t ht r).2.2.1) l)
  have hE'_int := strip_star_integrable_and_vanish ha hb_ge1 hab (by norm_num : (0 : ℝ) ≤ 5 / 3) (by linarith)
    ((hmode_holo _ hdiff_E' l).continuousOn.mono hstrip_sub1) (hmode_bd _ C_d (5 / 3) (by linarith) (fun t ht r => (hdef t ht r).2.2.2) l)
  have hy'_int := strip_star_integrable_and_vanish ha hb_ge1 hab zero_le_one hCp_nn
    ((hmode_holo (ySol' P a) (fun r => (hdiff_all r).2.1) l).continuousOn.mono hstrip_sub1)
    (hmode_bd (ySol' P a) C_p 1 hCp_nn (fun t ht r => (hprof t ht r).1) l)
  have hfm_cont : ContinuousOn (forceMean P a (uSol P a)) (stripS a b) :=
    ((hmode_holo _ (fun r => (hdiff_all r).2.2.1) 0).continuousOn.mono hstrip_sub1).congr fun t ht => (hmode0 t ht).2.2.1.symm
  have hfm_int := strip_star_integrable_and_vanish ha hb_ge1 hab (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
    hfm_cont (fun t ht => (hdef t ht 0).1)
  have hopM_cont : ContinuousOn (opM P (forceMean P a (uSol P a))) (stripS a b) := by
    have hhol : DifferentiableOn ℂ (fun z => phiStrip a z + (uSol P a).2.1 z) (openStripS a b1) :=
      fun z hz => ((hu_deriv1 z hz).2.differentiableAt).differentiableWithinAt
    exact ((hhol.deriv hU_open1).continuousOn.congr fun z hz => ((hu_deriv1 z hz).2.deriv).symm).mono hstrip_sub1
  have hopM_int := strip_star_integrable_and_vanish ha hb_ge1 hab (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
    hopM_cont (fun t ht => (hdef t ht 0).2.1)
  -- Symmetries & reality/imaginarity
  have hconj_even : ∀ (F : ℂ → ZMod 3 → ℂ),
      (∀ x : ℝ, ∀ r, F (-(x : ℂ)) (-r) = F (x : ℂ) r) → (∀ x : ℝ, ∀ r, (F (x : ℂ) r).im = 0) →
      (r01Hat (fun x : ℝ => mode3 (F (x : ℂ)) l) ξ).im = 0 ∧
      r01Hat (fun x : ℝ => mode3 (F (x : ℂ)) l) (-ξ) = r01Hat (fun x : ℝ => mode3 (F (x : ℂ)) (-l)) ξ := fun F hev hre => by
    have hcr : ∀ x : ℝ, mode3 (F ((-x : ℝ) : ℂ)) l = (starRingEnd ℂ) (mode3 (F (x : ℂ)) l) := fun x =>
      mode3_conj_refl (F := fun u r => F (u : ℂ) r)
        (fun u r => by rw [Complex.ofReal_neg, hev u r, Complex.conj_eq_iff_im.mpr (hre u r)]) x l
    have hml : ∀ x : ℝ, mode3 (F ((-x : ℝ) : ℂ)) l = mode3 (F (x : ℂ)) (-l) := fun x => by
      have h1 : F ((-x : ℝ) : ℂ) = fun r => F (x : ℂ) (-r) := funext fun r => by simpa using hev x (-r)
      rw [h1]; exact mode3_neg_arg (F (x : ℂ)) l
    refine ⟨r01Hat_real_of_conj_refl hcr ξ, ?_⟩
    unfold r01Hat fourierIntegral; congr 1
    rw [← MeasureTheory.integral_neg_eq_self (fun x : ℝ => mode3 (F (x : ℂ)) l * Complex.exp (-Complex.I * (x : ℂ) * ((-ξ : ℝ) : ℂ)))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [hml x]; congr 2; push_cast; ring
  have hy'_sym := hconj_even (ySol' P a) (fun x r => (hsymm (x : ℂ) (hreal_mem x) r).2.1) (fun x r => (hreal x r).2.1)
  have hN'_sym := hconj_even (forceY' P a) (fun x r => (hsymm (x : ℂ) (hreal_mem x) r).2.2.2.1) (fun x r => (hreal x r).2.2.2.1)
  have hE_sym : (r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ).re = 0 ∧
      r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) (-ξ) = -r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) (-l)) ξ := by
    have hcr : ∀ x : ℝ, Complex.I * mode3 (defectE P a ((-x : ℝ) : ℂ)) l =
        (starRingEnd ℂ) (Complex.I * mode3 (defectE P a (x : ℂ)) l) := fun x => by
      have h1 := mode3_conj_refl (F := fun u r => Complex.I * defectE P a (u : ℂ) r) (fun u r => by
        rw [Complex.ofReal_neg, (hsymm (u : ℂ) (hreal_mem u) r).2.2.2.2.1, map_mul, Complex.conj_I,
          Complex.conj_eq_iff_im.mpr (hreal u r).2.2.2.2.1]; ring) x l
      have hmul : ∀ u : ℝ, mode3 (fun r => Complex.I * defectE P a (u : ℂ) r) l = Complex.I * mode3 (defectE P a (u : ℂ)) l := fun u => by
        unfold mode3; ring
      simpa only [hmul] using h1
    have him : (r01Hat (fun x : ℝ => Complex.I * mode3 (defectE P a (x : ℂ)) l) ξ).im = 0 :=
      r01Hat_real_of_conj_refl hcr ξ
    rw [r01Hat_const_mul, Complex.I_mul_im] at him
    have hml : ∀ x : ℝ, mode3 (defectE P a ((-x : ℝ) : ℂ)) l = -mode3 (defectE P a (x : ℂ)) (-l) := fun x => by
      have h1 : defectE P a ((-x : ℝ) : ℂ) = fun r => -defectE P a (x : ℂ) (-r) := funext fun r => by
        simpa using (hsymm (x : ℂ) (hreal_mem x) (-r)).2.2.2.2.1
      rw [h1, show mode3 (fun r => -defectE P a (x : ℂ) (-r)) l = -mode3 (fun r => defectE P a (x : ℂ) (-r)) l by unfold mode3; ring,
        mode3_neg_arg]
    refine ⟨him, ?_⟩
    unfold r01Hat fourierIntegral
    rw [← MeasureTheory.integral_neg_eq_self (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l * Complex.exp (-Complex.I * (x : ℂ) * ((-ξ : ℝ) : ℂ)))]
    rw [← mul_neg, ← integral_neg]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [hml x, show -Complex.I * ((-x : ℝ) : ℂ) * ((-ξ : ℝ) : ℂ) = -Complex.I * (x : ℂ) * (ξ : ℂ) by push_cast; ring]; ring
  -- Exact Fourier equations for `mode3 ySol' l` and `mode3 defectE l` (for ALL `ν : ℝ`)
  have hy'_nz : ∀ ν : ℝ, l ≠ 0 → r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) ν =
      -((multB_r01 eps l ν : ℂ)) * r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ν := fun ν hl => by
    have hfun : (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) =
        fun x : ℝ => (-1 : ℂ) * (∫ τ : ℝ, kernelOfMult (fun s => (multB_r01 eps l s : ℂ)) τ * mode3 (forceY' P a ((x - τ : ℝ) : ℂ)) l) := by
      ext x; rw [(hmode_nz (x : ℂ) (hreal_mem x) l hl).2.1]; unfold opK
      change -(∫ τ : ℝ, kernelOfMult (fun s => (multB_r01 eps l s : ℂ)) τ * mode3 (forceY' P a ((x : ℂ) - (τ : ℂ))) l) = _
      simp only [← Complex.ofReal_sub]; ring
    rw [hfun, r01Hat_const_mul, r01Hat_opK (ψ := fun s => (multB_r01 eps l s : ℂ))
      (Complex.ofRealCLM.contDiff.comp (contDiff_multB_r01 heps l))
      (fun s hs => by simp [multB_r01_eq_zero_of_le_abs eps l hs]) hN'_int.1 ν]; ring
  have hy'0_eq : ∀ ν : ℝ, Complex.I * (ν : ℂ) * r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) 0) ν =
      ((multM_r01 ν : ℂ)) * r01Hat (fun x : ℝ => forceMean P a (uSol P a) (x : ℂ)) ν := fun ν => by
    have hfun : (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) 0) = fun x : ℝ => phiStrip a (x : ℂ) + (uSol P a).2.1 (x : ℂ) :=
      funext fun x => (hmode0 (x : ℂ) (hreal_mem x)).2.1
    have hd : ∀ x : ℝ, HasDerivAt (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) 0) (opM P (forceMean P a (uSol P a)) (x : ℂ)) x := fun x => by
      rw [hfun]; exact (hu_deriv1 (x : ℂ) (hstrip_sub1 (hreal_mem x))).2.comp_ofReal
    have hy'0_int := strip_star_integrable_and_vanish ha hb_ge1 hab zero_le_one hCp_nn
      ((hmode_holo (ySol' P a) (fun r => (hdiff_all r).2.1) 0).continuousOn.mono hstrip_sub1)
      (hmode_bd (ySol' P a) C_p 1 hCp_nn (fun t ht r => (hprof t ht r).1) 0)
    have hderiv_hat := r01Hat_deriv
      (f := fun x : ℝ => mode3 (ySol' P a (x : ℂ)) 0)
      (f' := fun x : ℝ => opM P (forceMean P a (uSol P a)) (x : ℂ))
      (((hmode_holo (ySol' P a) (fun r => (hdiff_all r).2.1) 0).continuousOn.mono hstrip_sub1).comp_continuous Complex.continuous_ofReal hreal_mem)
      (hopM_cont.comp_continuous Complex.continuous_ofReal hreal_mem)
      hd hy'0_int.1 hopM_int.1 ⟨hy'0_int.2.1, hy'0_int.2.2⟩ ν
    rw [← hderiv_hat]
    have hop : (fun x : ℝ => opM P (forceMean P a (uSol P a)) (x : ℂ)) =
        fun x : ℝ => ∫ τ : ℝ, kernelOfMult (fun s => (multM_r01 s : ℂ)) τ * forceMean P a (uSol P a) ((x - τ : ℝ) : ℂ) := by
      ext x; unfold opM opK; push_cast; rfl
    rw [hop, r01Hat_opK (ψ := fun s => (multM_r01 s : ℂ)) (Complex.ofRealCLM.contDiff.comp contDiff_multM_r01)
      (fun s hs => by simp [multM_r01_eq_zero_of_le_abs hs]) hfm_int.1 ν]
  have hy'_supp : T'_r01 ≤ |ξ| → r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) ξ = 0 := fun hξ => by
    by_cases hl : l = 0
    · subst hl
      have hξ_ne : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by intro h0; rw [h0, abs_zero] at hξ; linarith [T'_r01_pos])
      have hmul := hy'0_eq ξ
      rw [multM_r01_eq_zero_of_le_abs hξ, Complex.ofReal_zero, zero_mul] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero Complex.I_ne_zero hξ_ne)
    · rw [hy'_nz ξ hl, multB_r01_eq_zero_of_le_abs eps l hξ, Complex.ofReal_zero, neg_zero, zero_mul]
  have hE_eq : ∀ ν : ℝ, Complex.I * (ν : ℂ) * r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ν =
      (1 - (chi_r01 ν : ℂ)) * r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ν := fun ν => by
    have hd_E : ∀ x : ℝ, HasDerivAt (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) (mode3 (defectE' P a (x : ℂ)) l) x := fun x => by
      have hcr : ∀ s, HasDerivAt (fun u : ℝ => defectE P a (u : ℂ) s) (defectE' P a (x : ℂ) s) x := fun s =>
        (hderiv_all (x : ℂ) (hreal_mem x) s).2.2.1.comp_ofReal
      unfold mode3
      exact (((((hcr 0).const_mul _).add ((hcr 1).const_mul _)).add ((hcr 2).const_mul _)).div_const (3 : ℂ))
    have hE'_hat := r01Hat_deriv
      (f := fun x : ℝ => mode3 (defectE P a (x : ℂ)) l)
      (f' := fun x : ℝ => mode3 (defectE' P a (x : ℂ)) l)
      (((hmode_holo (defectE P a) (fun r => (hdiff_all r).2.2.2) l).continuousOn.mono hstrip_sub1).comp_continuous Complex.continuous_ofReal hreal_mem)
      (((hmode_holo (defectE' P a) hdiff_E' l).continuousOn.mono hstrip_sub1).comp_continuous Complex.continuous_ofReal hreal_mem)
      hd_E hE_int.1 hE'_int.1 ⟨hE_int.2.1, hE_int.2.2⟩ ν
    rw [← hE'_hat]
    by_cases hl : l = 0
    · subst hl
      have hfun : (fun x : ℝ => mode3 (defectE' P a (x : ℂ)) 0) = fun x : ℝ =>
          mode3 (forceY' P a (x : ℂ)) 0 -
            (mode3 (ySol' P a ((x + 1 : ℝ) : ℂ)) 0 - 2 * mode3 (ySol' P a (x : ℂ)) 0 + mode3 (ySol' P a ((x + (-1) : ℝ) : ℂ)) 0) := by
        ext x; rw [(hmode0 (x : ℂ) (hreal_mem x)).2.2.2.2]
        have h1 : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; rfl
        have h2 : (x : ℂ) - 1 = ((x + (-1) : ℝ) : ℂ) := by push_cast; ring
        rw [h1, h2, (hmode0 _ (hreal_mem (x + 1))).2.1, (hmode0 _ (hreal_mem x)).2.1, (hmode0 _ (hreal_mem (x + (-1)))).2.1]
      have hlin_sub : r01Hat (fun x : ℝ => mode3 (defectE' P a (x : ℂ)) 0) ν =
          r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) 0) ν -
          (Complex.exp (Complex.I * (1 : ℂ) * (ν : ℂ)) - 2 + Complex.exp (Complex.I * (-1 : ℂ) * (ν : ℂ))) *
            r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) 0) ν := by
        rw [hfun]
        have hsh_p := r01Hat_shift_real (f := fun x : ℝ => mode3 (ySol' P a (x : ℂ)) 0) 1 ν
        have hsh_m := r01Hat_shift_real (f := fun x : ℝ => mode3 (ySol' P a (x : ℂ)) 0) (-1) ν
        unfold r01Hat fourierIntegral at hsh_p hsh_m ⊢
        have hi1 := integrable_mul_exp_neg_I hN'_int.1 ν
        have hi2 := integrable_mul_exp_neg_I (hy'_int.1.comp_add_right (1 : ℝ)) ν
        have hi3 := (integrable_mul_exp_neg_I hy'_int.1 ν).const_mul (2 : ℂ)
        have hi4 := integrable_mul_exp_neg_I (hy'_int.1.comp_add_right (-1 : ℝ)) ν
        have hi23 : Integrable (fun x : ℝ =>
            mode3 (ySol' P a ((x + 1 : ℝ) : ℂ)) 0 * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ)) -
              2 * (mode3 (ySol' P a (x : ℂ)) 0 * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ)))) volume :=
          hi2.sub hi3
        have hi234 : Integrable (fun x : ℝ =>
            (mode3 (ySol' P a ((x + 1 : ℝ) : ℂ)) 0 * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ)) -
              2 * (mode3 (ySol' P a (x : ℂ)) 0 * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ)))) +
              mode3 (ySol' P a ((x + (-1) : ℝ) : ℂ)) 0 * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ))) volume :=
          hi23.add hi4
        have hcomb : (∫ x : ℝ, (mode3 (forceY' P a (x : ℂ)) 0 -
            (mode3 (ySol' P a ((x + 1 : ℝ) : ℂ)) 0 - 2 * mode3 (ySol' P a (x : ℂ)) 0 + mode3 (ySol' P a ((x + (-1) : ℝ) : ℂ)) 0)) *
            Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ))) =
            (∫ x : ℝ, mode3 (forceY' P a (x : ℂ)) 0 * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ))) -
            ((∫ x : ℝ, mode3 (ySol' P a ((x + 1 : ℝ) : ℂ)) 0 * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ))) -
              2 * (∫ x : ℝ, mode3 (ySol' P a (x : ℂ)) 0 * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ))) +
              (∫ x : ℝ, mode3 (ySol' P a ((x + (-1) : ℝ) : ℂ)) 0 * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ)))) := by
          rw [← integral_const_mul, ← integral_sub hi2 hi3, ← integral_add hi23 hi4, ← integral_sub hi1 hi234]
          exact integral_congr_ae (Eventually.of_forall fun x => by ring)
        rw [hcomb, mul_sub, mul_add, mul_sub,
          show (2 * Real.pi : ℂ)⁻¹ * (2 * ∫ x : ℝ, mode3 (ySol' P a (x : ℂ)) 0 * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ))) =
            2 * ((2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, mode3 (ySol' P a (x : ℂ)) 0 * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ))) by ring,
          hsh_p, hsh_m]; push_cast; ring
      rw [hlin_sub]
      have hfm_deriv : r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) 0) ν =
          Complex.I * (ν : ℂ) * r01Hat (fun x : ℝ => forceMean P a (uSol P a) (x : ℂ)) ν := by
        have hd_fm : ∀ x : ℝ, HasDerivAt (fun u : ℝ => forceMean P a (uSol P a) (u : ℂ)) (mode3 (forceY' P a (x : ℂ)) 0) x := fun x => by
          have hcr : ∀ s, HasDerivAt (fun u : ℝ => forceY P a (u : ℂ) s) (forceY' P a (x : ℂ) s) x := fun s =>
            (hderiv_all (x : ℂ) (hreal_mem x) s).2.1.comp_ofReal
          have heq : (fun u : ℝ => forceMean P a (uSol P a) (u : ℂ)) = fun u : ℝ => mode3 (forceY P a (u : ℂ)) 0 :=
            funext fun u => ((hmode0 (u : ℂ) (hreal_mem u)).2.2.1).symm
          rw [heq]; unfold mode3
          exact (((((hcr 0).const_mul _).add ((hcr 1).const_mul _)).add ((hcr 2).const_mul _)).div_const (3 : ℂ))
        exact r01Hat_deriv (hfm_cont.comp_continuous Complex.continuous_ofReal hreal_mem)
          (((hmode_holo _ hdiff_N' 0).continuousOn.mono hstrip_sub1).comp_continuous Complex.continuous_ofReal hreal_mem)
          hd_fm hfm_int.1 hN'_int.1 ⟨hfm_int.2.1, hfm_int.2.2⟩ ν
      by_cases hν0 : ν = 0
      · subst hν0; rw [hfm_deriv]; simp [chi_r01_zero]; left; norm_num
      · have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0
        have htrig : Complex.exp (Complex.I * (1 : ℂ) * (ν : ℂ)) - 2 + Complex.exp (Complex.I * (-1 : ℂ) * (ν : ℂ)) =
            ((-4 * (Real.sin (ν / 2)) ^ 2 : ℝ) : ℂ) := by
          have hcos : Complex.exp (Complex.I * (1 : ℂ) * (ν : ℂ)) + Complex.exp (Complex.I * (-1 : ℂ) * (ν : ℂ)) =
              ((2 * Real.cos ν : ℝ) : ℂ) := by
            rw [show Complex.I * (1 : ℂ) * (ν : ℂ) = (ν : ℂ) * Complex.I by ring,
              show Complex.I * (-1 : ℂ) * (ν : ℂ) = -(ν : ℂ) * Complex.I by ring,
              show ((2 * Real.cos ν : ℝ) : ℂ) = 2 * Complex.cos (ν : ℂ) by simp [Complex.ofReal_cos],
              Complex.cos]; field_simp
          have hhalf : 2 * Real.cos ν - 2 = -4 * (Real.sin (ν / 2)) ^ 2 := by
            have := Real.cos_two_mul' (ν / 2); rw [show 2 * (ν / 2) = ν by ring] at this
            nlinarith [Real.sin_sq_add_cos_sq (ν / 2)]
          calc _ = (Complex.exp (Complex.I * (1 : ℂ) * (ν : ℂ)) + Complex.exp (Complex.I * (-1 : ℂ) * (ν : ℂ))) - 2 := by ring
            _ = ((2 * Real.cos ν - 2 : ℝ) : ℂ) := by rw [hcos]; push_cast; ring
            _ = ((-4 * (Real.sin (ν / 2)) ^ 2 : ℝ) : ℂ) := by rw [hhalf]
        have hmult_id : (-4 * (Real.sin (ν / 2)) ^ 2) * multM_r01 ν = -(ν ^ 2 * chi_r01 ν) := by
          by_cases hbig : T'_r01 ≤ |ν|
          · rw [multM_r01_eq_zero_of_le_abs hbig, chi_r01_eq_zero_of_le_abs hbig]; ring
          · push Not at hbig
            have hlt_2pi : |ν| < 2 * Real.pi := by
              have := T'_r01_lt_omega; unfold ω at this; linarith [Real.pi_pos]
            have hsin_ne : Real.sin (ν / 2) ≠ 0 := by
              have hlt : |ν / 2| < Real.pi := by
                rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
              rcases lt_or_gt_of_ne (div_ne_zero hν0 (two_ne_zero : (2 : ℝ) ≠ 0)) with h1 | h1
              · exact (Real.sin_neg_of_neg_of_neg_pi_lt h1 (by linarith [(abs_lt.mp hlt).1])).ne
              · exact (Real.sin_pos_of_pos_of_lt_pi h1 (abs_lt.mp hlt).2).ne'
            unfold multM_r01
            simp only [hlt_2pi, ↓reduceIte]
            rw [Real.sinc_of_ne_zero (div_ne_zero hν0 (two_ne_zero : (2 : ℝ) ≠ 0))]
            field_simp [hsin_ne, hν0]; ring
        have hmult_c : ((-4 * (Real.sin (ν / 2)) ^ 2 : ℝ) : ℂ) * (multM_r01 ν : ℂ) =
            -((ν : ℂ) ^ 2 * (chi_r01 ν : ℂ)) := by exact_mod_cast hmult_id
        have hkey : (Complex.I * (ν : ℂ)) * (((-4 * (Real.sin (ν / 2)) ^ 2 : ℝ) : ℂ) *
            r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) 0) ν) =
            (Complex.I * (ν : ℂ)) * ((chi_r01 ν : ℂ) * r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) 0) ν) := by
          calc _ = ((-4 * (Real.sin (ν / 2)) ^ 2 : ℝ) : ℂ) * (Complex.I * (ν : ℂ) * r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) 0) ν) := by ring
            _ = ((-4 * (Real.sin (ν / 2)) ^ 2 : ℝ) : ℂ) * ((multM_r01 ν : ℂ) * r01Hat (fun x : ℝ => forceMean P a (uSol P a) (x : ℂ)) ν) := by rw [hy'0_eq ν]
            _ = (-((ν : ℂ) ^ 2 * (chi_r01 ν : ℂ))) * r01Hat (fun x : ℝ => forceMean P a (uSol P a) (x : ℂ)) ν := by rw [← mul_assoc, hmult_c]
            _ = (Complex.I * (ν : ℂ)) * ((chi_r01 ν : ℂ) * (Complex.I * (ν : ℂ) * r01Hat (fun x : ℝ => forceMean P a (uSol P a) (x : ℂ)) ν)) := by
                ring_nf; rw [Complex.I_sq]; ring
            _ = _ := by rw [hfm_deriv]
        rw [htrig, mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hνc) hkey]; ring
    · have hfun : (fun x : ℝ => mode3 (defectE' P a (x : ℂ)) l) = fun x : ℝ =>
          mode3 (forceY' P a (x : ℂ)) l -
            ∫ τ : ℝ, kernelOfMult (fun s => (chi_r01 s : ℂ)) τ * mode3 (forceY' P a ((x - τ : ℝ) : ℂ)) l := by
        ext x; rw [(hmode_nz (x : ℂ) (hreal_mem x) l hl).2.2.2]; unfold opK kernelChi_r01; push_cast; rfl
      have hconv_int : Integrable (fun x : ℝ => ∫ τ : ℝ, kernelOfMult (fun s => (chi_r01 s : ℂ)) τ * mode3 (forceY' P a ((x - τ : ℝ) : ℂ)) l) volume := by
        have heq : (fun x : ℝ => ∫ τ : ℝ, kernelOfMult (fun s => (chi_r01 s : ℂ)) τ * mode3 (forceY' P a ((x - τ : ℝ) : ℂ)) l) =
            fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l - mode3 (defectE' P a (x : ℂ)) l := by
          ext x; have h := congrFun hfun x; linear_combination h
        rw [heq]; exact hN'_int.1.sub hE'_int.1
      have hsub_hat : r01Hat (fun x : ℝ => mode3 (defectE' P a (x : ℂ)) l) ν =
          r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ν -
            r01Hat (fun x : ℝ => ∫ τ : ℝ, kernelOfMult (fun s => (chi_r01 s : ℂ)) τ * mode3 (forceY' P a ((x - τ : ℝ) : ℂ)) l) ν := by
        rw [hfun]; unfold r01Hat fourierIntegral
        rw [← mul_sub, ← integral_sub (integrable_mul_exp_neg_I hN'_int.1 ν) (integrable_mul_exp_neg_I hconv_int ν)]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [hsub_hat, r01Hat_opK (ψ := fun s => (chi_r01 s : ℂ)) (Complex.ofRealCLM.contDiff.comp contDiff_chi_r01)
        (fun s hs => by simp [chi_r01_eq_zero_of_le_abs hs]) hN'_int.1 ν]; ring
  have hE_supp : |ξ| ≤ T_r01 → r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ = 0 := fun hξ => by
    by_cases hξ0 : ξ = 0
    · subst hξ0
      have hzero_near : ∀ᶠ ν : ℝ in 𝓝[≠] (0 : ℝ), r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ν = 0 := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) T_r01_pos), self_mem_nhdsWithin] with ν hν hν0
        have h1 := hE_eq ν
        rw [chi_r01_eq_one_of_abs_le (by simpa [Real.dist_eq] using (mem_ball.mp hν).le), Complex.ofReal_one, sub_self, zero_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hν0))
      exact tendsto_nhds_unique (((r01Hat_continuous_of_integrable hE_int.1).tendsto 0).mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hzero_near.mono fun _ h => h.symm))
    · have h1 := hE_eq ξ
      rw [chi_r01_eq_one_of_abs_le hξ, Complex.ofReal_one, sub_self, zero_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ0))
  -- Exponential decay bounds (`R01` eq. (8))
  have hN'_exp : ‖r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ξ‖ ≤
      (C_p / (Real.pi * (2 / 3))) * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) := by
    simpa [show (5 : ℝ) / 3 - 1 = 2 / 3 by norm_num] using
      (r01Hat_strip_contour_shift ha hb_ge2 hab (by norm_num : (1 : ℝ) < 5 / 3) (by norm_num : (5 : ℝ) / 3 ≤ 8)
        hCp_nn (hmode_holo _ hdiff_N' l) (hmode_bd _ C_p (5 / 3) hCp_nn (fun t ht r => (hprof t ht r).2.2) l) ξ).2
  have hE_exp : ‖r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ‖ ≤
      (C_d / (Real.pi * (2 / 3))) * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) := by
    simpa [show (5 : ℝ) / 3 - 1 = 2 / 3 by norm_num] using
      (r01Hat_strip_contour_shift ha hb_ge2 hab (by norm_num : (1 : ℝ) < 5 / 3) (by norm_num : (5 : ℝ) / 3 ≤ 8)
        (by linarith) (hmode_holo (defectE P a) (fun r => (hdiff_all r).2.2.2) l)
        (hmode_bd (defectE P a) C_d (5 / 3) (by linarith) (fun t ht r => (hdef t ht r).2.2.1) l) ξ).2
  have hE_exp_div : ξ ≠ 0 → ‖r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ‖ ≤
      C_8 * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) / |ξ| := fun hξ0 => by
    have hnorm := congrArg norm (hE_eq ξ)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
      show 1 - (chi_r01 ξ : ℂ) = ((1 - chi_r01 ξ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [chi_r01_le_one ξ])] at hnorm
    have h1 : |ξ| * ‖r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ‖ ≤
        C_8 * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) := by
      rw [hnorm]
      calc (1 - chi_r01 ξ) * ‖r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ξ‖
          ≤ 1 * ‖r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ξ‖ :=
            mul_le_mul_of_nonneg_right (by linarith [chi_r01_nonneg ξ]) (norm_nonneg _)
        _ ≤ C_8 * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) := by
            rw [one_mul]; exact hN'_exp.trans (mul_le_mul_of_nonneg_right
              (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (Real.exp_pos _).le)
    exact (le_div_iff₀' (abs_pos.mpr hξ0)).mpr h1
  have hy'_exp : ‖r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) ξ‖ ≤
      C_8 * Real.exp (b * T'_r01) * Real.exp (-(Real.pi / (2 * a)) * |ξ|) := by
    by_cases hbig : T'_r01 ≤ |ξ|
    · rw [hy'_supp hbig, norm_zero]; positivity
    · push Not at hbig
      have hfactor : Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) ≤
          Real.exp (b * T'_r01) * Real.exp (-(Real.pi / (2 * a)) * |ξ|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hbase : ‖r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) ξ‖ ≤
          (2 + R_u / (Real.pi * (4 / 3)) + C_p / (Real.pi * (2 / 3))) * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) := by
        by_cases hl : l = 0
        · subst hl
          have hfun : (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) 0) =
              fun x : ℝ => phiStrip a (x : ℂ) + (uSol P a).2.1 (x : ℂ) :=
            funext fun x => (hmode0 (x : ℂ) (hreal_mem x)).2.1
          have hu1_d : DifferentiableOn ℂ (uSol P a).2.1 (openStripS a b1) := fun z hz =>
            ((hU_ball1.2.2.2.1 z hz).2.differentiableAt).differentiableWithinAt
          have hu1_bd : ∀ t ∈ stripS a b, ‖(uSol P a).2.1 t‖ ≤ R_u * (rhoS a t) ^ (-((7 : ℝ) / 3)) * tailL a t := fun t ht =>
            by simpa [show -((7 : ℝ) / 3) = -(7 : ℝ) / 3 by ring] using (hU_ball1.2.2.2.2 t ((openStripS_props ha hab1).2.2.2.2 (hstrip_sub1 ht))).2.1
          have hu1_int := strip_star_integrable_and_vanish ha hb_ge1 hab (by norm_num : (0 : ℝ) ≤ 7 / 3) (by linarith)
            (hu1_d.continuousOn.mono hstrip_sub1) hu1_bd
          have hphi_d' : DifferentiableOn ℂ (phiStrip a) (openStripS a b1) := fun z hz =>
            ((hasDerivAt_phiStrip (stripS_im_lt ha (by linarith : 1 ≤ b1) ((openStripS_props ha hab1).2.2.2.2 hz))).1.differentiableAt).differentiableWithinAt
          have hphi_int' := strip_star_integrable_and_vanish ha hb_ge1 hab zero_le_one (by norm_num : (0 : ℝ) ≤ 16 * 512 * 40320)
            (hphi_d'.continuousOn.mono hstrip_sub1) (fun t ht => phiStrip_star_bound ha hb_ge1 hab ht)
          have hadd_hat : r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) 0) ξ =
              r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ξ + r01Hat (fun x : ℝ => (uSol P a).2.1 (x : ℂ)) ξ := by
            rw [hfun]; unfold r01Hat fourierIntegral
            rw [← mul_add, ← integral_add (integrable_mul_exp_neg_I hphi_int'.1 ξ) (integrable_mul_exp_neg_I hu1_int.1 ξ)]
            congr 1; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
          have hphi_b : ‖r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ξ‖ ≤ 2 * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) := by
            have h1 := r01Hat_phiStrip_approx ha ξ
            have h2 : ‖r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ξ‖ ≤
                (2 / 3) * Real.exp (-(Real.pi / (2 * a)) * |ξ|) + Real.exp (-2 * (Real.pi / (2 * a)) * |ξ|) := by
              have htri := norm_le_norm_sub_add (r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ξ)
                (((2 / 3 : ℝ) * Real.exp (-(Real.pi / (2 * a)) * |ξ|) : ℝ) : ℂ)
              rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at htri; linarith
            have he1 : Real.exp (-2 * (Real.pi / (2 * a)) * |ξ|) ≤ Real.exp (-(Real.pi / (2 * a)) * |ξ|) :=
              Real.exp_le_exp.mpr (by nlinarith [div_pos Real.pi_pos (by positivity : 0 < 2 * a), abs_nonneg ξ])
            have he2 : Real.exp (-(Real.pi / (2 * a)) * |ξ|) ≤ Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) :=
              Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])
            linarith [Real.exp_pos (-(Real.pi / (2 * a) - b) * |ξ|)]
          have hu1_b : ‖r01Hat (fun x : ℝ => (uSol P a).2.1 (x : ℂ)) ξ‖ ≤
              (R_u / (Real.pi * (4 / 3))) * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) := by
            simpa [show (7 : ℝ) / 3 - 1 = 4 / 3 by norm_num] using
              (r01Hat_strip_contour_shift ha hb_ge2 hab (by norm_num : (1 : ℝ) < 7 / 3) (by norm_num : (7 : ℝ) / 3 ≤ 8)
                (by linarith) hu1_d hu1_bd ξ).2
          rw [hadd_hat]; refine (norm_add_le _ _).trans ?_
          have hnn : 0 ≤ (C_p / (Real.pi * (2 / 3))) * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) := by positivity
          linarith
        · have hv'_eq : (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) =
              fun x : ℝ => mode3 (fun r => deriv (fun w => vSol P a (uSol P a) w r) (x : ℂ)) l := by
            ext x
            have h1 : mode3 (ySol' P a (x : ℂ)) l = mode3 (fun _ => phiStrip a (x : ℂ) + (uSol P a).2.1 (x : ℂ)) l +
                mode3 (fun r => deriv (fun w => vSol P a (uSol P a) w r) (x : ℂ)) l := by unfold ySol' mode3; ring
            rw [h1, mode3_const_eq_zero _ hl, zero_add]
          rw [hv'_eq]
          have hv'_b : ‖r01Hat (fun x : ℝ => mode3 (fun r => deriv (fun w => vSol P a (uSol P a) w r) (x : ℂ)) l) ξ‖ ≤
              (C_p / (Real.pi * (2 / 3))) * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) := by
            simpa [show (5 : ℝ) / 3 - 1 = 2 / 3 by norm_num] using
              (r01Hat_strip_contour_shift ha hb_ge2 hab (by norm_num : (1 : ℝ) < 5 / 3) (by norm_num : (5 : ℝ) / 3 ≤ 8)
                hCp_nn (hmode_holo _ hdiff_v' l) (hmode_bd _ C_p (5 / 3) hCp_nn (fun t ht r => (hprof t ht r).2.1) l) ξ).2
          have hnn : 0 ≤ (2 + R_u / (Real.pi * (4 / 3))) * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) := by positivity
          linarith
      calc ‖r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) ξ‖
          ≤ C_8 * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) :=
            hbase.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
        _ ≤ C_8 * (Real.exp (b * T'_r01) * Real.exp (-(Real.pi / (2 * a)) * |ξ|)) :=
            mul_le_mul_of_nonneg_left hfactor (by dsimp [C_8]; positivity)
        _ = C_8 * Real.exp (b * T'_r01) * Real.exp (-(Real.pi / (2 * a)) * |ξ|) := by ring
  exact ⟨hy'_sym.1, hN'_sym.1, hE_sym.1, hy'_sym.2, hE_sym.2, hy'_nz ξ, hy'_supp, hE_eq ξ, hE_supp,
    hy'_exp,
    hN'_exp.trans (mul_le_mul_of_nonneg_right (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (Real.exp_pos _).le),
    hE_exp.trans (mul_le_mul_of_nonneg_right (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (Real.exp_pos _).le),
    hE_exp_div⟩

end R01
end Splitting
end SmallParameterStandardMap
