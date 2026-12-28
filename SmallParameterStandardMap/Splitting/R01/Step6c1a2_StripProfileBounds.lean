module

public import SmallParameterStandardMap.Splitting.R01.Step6c1a1_StripDiffAlg
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# `R01` Stage 6c1a2: Holomorphicity, `v' = -opB forceY'`, and Uniform Strip Profile Bounds

1. `strip_profile_holo_and_opB`: holomorphicity of `ySol, ySol', forceY, defectE` on
   `openStripS a (b - 1)`, `‖forceY‖ ≤ 288`, `‖-K cos(...)‖ ≤ 288 * rhoS^(-2/3)`,
   and `deriv (vSol P a (uSol P a) · r) t = -opB P (forceY' P a) t r` on `stripS a b`.
2. `strip_profile_bounds`: uniform-in-`a` `sSup` bootstrap giving
   `‖ySol'‖ ≤ C_p * rhoS^(-1) * tailL` and `‖v'‖, ‖forceY'‖ ≤ C_p * rhoS^(-5/3) * tailL` on `stripS a b`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

theorem strip_profile_holo_and_opB (eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    ∃ b_0 : ℝ, 1026 ≤ b_0 ∧ ∀ {a b : ℝ},
      0 < a → b_0 ≤ b → a * b ≤ 1 / 2 →
      let P := r01KernelPack eps heps
      (∀ r : ZMod 3,
        DifferentiableOn ℂ (fun t => ySol P a t r) (openStripS a (b - 1)) ∧
        DifferentiableOn ℂ (fun t => ySol' P a t r) (openStripS a (b - 1)) ∧
        DifferentiableOn ℂ (fun t => forceY P a t r) (openStripS a (b - 1)) ∧
        DifferentiableOn ℂ (fun t => defectE P a t r) (openStripS a (b - 1))) ∧
      (∀ t ∈ stripS a (b - 1), ∀ r : ZMod 3, ‖forceY P a t r‖ ≤ 288) ∧
      (∀ t ∈ stripS a (b - 1), ∀ r : ZMod 3,
        ‖-(((2 * a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) *
          Complex.cos (phase3 r (fStrip a t + (uSol P a).1 t) + vSol P a (uSol P a) t r)‖ ≤
          288 * (rhoS a t) ^ (-((2 : ℝ) / 3))) ∧
      (∀ t ∈ openStripS a (b - 1), ∀ r : ZMod 3,
        forceY' P a t r =
          -(((2 * a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) *
            Complex.cos (phase3 r (fStrip a t + (uSol P a).1 t) + vSol P a (uSol P a) t r) * ySol' P a t r) ∧
      (∀ t ∈ stripS a b, ∀ r : ZMod 3,
        HasDerivAt (fun w => ySol P a w r) (ySol' P a t r) t ∧
        HasDerivAt (fun w => forceY P a w r) (forceY' P a t r) t ∧
        HasDerivAt (fun w => defectE P a w r) (defectE' P a t r) t ∧
        deriv (fun w => vSol P a (uSol P a) w r) t = -opB P (forceY' P a) t r) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_u, R_u, hbu1024, hRu1, hsmall_u, hu_all⟩ := uSol_exists_and_eq P
  obtain ⟨b_v, _, hbv1024, _, hv_all⟩ := vSol_exists_endVal_and_symm P
  let b_0 : ℝ := max b_u b_v + 2
  refine ⟨b_0, by dsimp [b_0]; linarith [le_max_left b_u b_v], ?_⟩
  intro a b ha hb hab
  let b1 : ℝ := b - 1
  let b12 : ℝ := b - 1 / 2
  have hb1_u : b_u ≤ b1 := by dsimp [b1, b_0] at *; linarith [le_max_left b_u b_v]
  have hb1_v : b_v ≤ b1 := by dsimp [b1, b_0] at *; linarith [le_max_right b_u b_v]
  have hb1_ge1 : 1 ≤ b1 := by linarith
  have hab1 : a * b1 ≤ 1 / 2 := by dsimp [b1]; nlinarith
  have hab12 : a * b12 ≤ 1 / 2 := by dsimp [b12]; nlinarith
  have hsmall1 : R_u * b1 ^ (-(4 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hb1_u (by norm_num)) (by linarith)).trans hsmall_u
  obtain ⟨hU_ball1, _, _, _, _, _, hU_deriv1⟩ := hu_all ha hb1_u hab1
  obtain ⟨hv_end1, hv_props1⟩ := hv_all ha hb1_v hab1 (by linarith) hsmall1
  obtain ⟨hv_b1, _, hv_fix1, _, _, _⟩ := hv_props1 hU_ball1
  have hstrip_sub12 : stripS a b12 ⊆ openStripS a b1 := fun z hz => by
    rw [mem_openStripS]; have h1 : |z.im| ≤ Real.pi / (2 * a) - b12 := hz; dsimp [b1, b12] at *; linarith
  have hstrip_sub : stripS a b ⊆ openStripS a b12 := fun z hz => by
    rw [mem_openStripS]; have h1 : |z.im| ≤ Real.pi / (2 * a) - b := hz; dsimp [b12]; linarith
  have hstrip_sub1 : stripS a b ⊆ openStripS a b1 := fun z hz => hstrip_sub12 ((openStripS_props ha hab12).2.2.2.2 (hstrip_sub hz))
  have hU_open1 : IsOpen (openStripS a b1) := (openStripS_props ha hab1).2.1
  have hdfu1 : ∀ t ∈ openStripS a b1, HasDerivAt (fun z => fStrip a z + (uSol P a).1 z) (phiStrip a t + (uSol P a).2.1 t) t :=
    fun t ht => (hU_deriv1 t ht).1
  have hdy1 : ∀ r, DifferentiableOn ℂ (fun t => ySol P a t r) (openStripS a b1) := fun r t ht =>
    ((hdfu1 t ht).differentiableAt.differentiableWithinAt).add ((hv_end1 r).holo hU_ball1 t ht)
  have hdy'1 : ∀ r, DifferentiableOn ℂ (fun t => ySol' P a t r) (openStripS a b1) := fun r t ht =>
    ((hU_deriv1 t ht).2.differentiableAt.differentiableWithinAt).add (((hv_end1 r).holo hU_ball1).deriv hU_open1 t ht)
  have hdN1 : ∀ r, DifferentiableOn ℂ (fun t => forceY P a t r) (openStripS a b1) := fun r t ht => by
    have heq : (fun z => forceY P a z r) = fun z => -(((2 * a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) *
        Complex.sin (phase3 r (fStrip a z + (uSol P a).1 z) + vSol P a (uSol P a) z r) :=
      funext fun z => forceY_eq_neg_K_sin P a z r
    rw [heq]
    exact (((((hdfu1 t ht).differentiableAt.differentiableWithinAt.const_add _).add
      ((hv_end1 r).holo hU_ball1 t ht)).csin).const_mul _)
  have hdE1 : ∀ r, DifferentiableOn ℂ (fun t => defectE P a t r) (openStripS a b1) := fun r t ht => by
    have htp : t + 1 ∈ openStripS a b1 := by rw [mem_openStripS] at ht ⊢; simpa using ht
    have htm : t - 1 ∈ openStripS a b1 := by rw [mem_openStripS] at ht ⊢; simpa using ht
    have h1 : DifferentiableWithinAt ℂ (fun z => ySol P a (z + 1) (r + epsMod3 eps)) (openStripS a b1) t :=
      (((hdy1 (r + epsMod3 eps)).differentiableAt (hU_open1.mem_nhds htp)).comp t
        (differentiableAt_id.add (differentiableAt_const 1))).differentiableWithinAt
    have h2 : DifferentiableWithinAt ℂ (fun z => ySol P a (z - 1) (r - epsMod3 eps)) (openStripS a b1) t :=
      (((hdy1 (r - epsMod3 eps)).differentiableAt (hU_open1.mem_nhds htm)).comp t
        (differentiableAt_id.sub (differentiableAt_const 1))).differentiableWithinAt
    exact (hdN1 r t ht).sub ((h1.sub ((hdy1 r t ht).const_mul 2)).add h2)
  have hdy_has : ∀ t ∈ openStripS a b1, ∀ r, HasDerivAt (fun w => ySol P a w r) (ySol' P a t r) t := fun t ht r =>
    (hdfu1 t ht).add (((hv_end1 r).holo hU_ball1).differentiableAt (hU_open1.mem_nhds ht)).hasDerivAt
  have hN'_eq : ∀ t ∈ openStripS a b1, ∀ r, forceY' P a t r =
      -(((2 * a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) *
        Complex.cos (phase3 r (fStrip a t + (uSol P a).1 t) + vSol P a (uSol P a) t r) * ySol' P a t r := fun t ht r => by
    have heq : (fun w => forceY P a w r) = fun w => -(((2 * a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) *
        Complex.sin (phase3 r (fStrip a w + (uSol P a).1 w) + vSol P a (uSol P a) w r) :=
      funext fun w => forceY_eq_neg_K_sin P a w r
    have harg : HasDerivAt (fun w => phase3 r (fStrip a w + (uSol P a).1 w) + vSol P a (uSol P a) w r) (ySol' P a t r) t := by
      unfold phase3 ySol'
      exact (((hasDerivAt_const t _).add (hdfu1 t ht)).add
        (((hv_end1 r).holo hU_ball1).differentiableAt (hU_open1.mem_nhds ht)).hasDerivAt).congr_deriv (by ring)
    unfold forceY'; rw [heq]
    exact (((harg.csin).const_mul (-(((2 * a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)))).congr_deriv (by ring)).deriv
  have hexp_term_bd : ∀ t ∈ stripS a b1, ∀ r : ZMod 3,
      ‖eMode3 r * ampA a (uSol P a) t * Complex.exp (Complex.I * vSol P a (uSol P a) t r)‖ ≤ 144 * (rhoS a t) ^ (-((2 : ℝ) / 3)) ∧
      ‖eMode3 (-r) * ampB a (uSol P a) t * Complex.exp (-Complex.I * vSol P a (uSol P a) t r)‖ ≤ 144 * (rhoS a t) ^ (-((2 : ℝ) / 3)) := fun t ht r => by
    have hb0 := base_separatrix_strip_bounds ha hb1_ge1 hab1 ht
    have h16 : (16 : ℝ) ^ ((2 : ℝ) / 3) ≤ 16 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one 16)
    have hr_pos := rhoS_pos ha hb1_ge1 hab1 ht
    have hu1 : ‖(uSol P a).1 t‖ ≤ 1 := by
      have h1 := (hU_ball1.2.2.2.2 t ht).1
      have hrp := Real.rpow_le_rpow_of_nonpos (by linarith) (b_le_rhoS ha hab1 ht) (by norm_num : -(4 : ℝ) / 3 ≤ 0)
      exact (h1.trans (mul_le_mul_of_nonneg_left (tailL_le_one ha.le t) (by positivity))).trans
        (by rw [mul_one]; exact (mul_le_mul_of_nonneg_left hrp (by linarith)).trans hsmall1)
    have hexp_le3 : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖Complex.exp z‖ ≤ 3 := fun z hz => by
      rw [Complex.norm_exp]; exact (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)).trans (by linarith [Real.exp_one_lt_d9])
    constructor
    · rw [norm_mul, norm_mul, norm_eMode3, one_mul]; unfold ampA expSignF expSignU; rw [norm_mul]
      have h1 : ‖(((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * Complex.exp (((1 : ℝ) : ℂ) * Complex.I * fStrip a t)‖ ≤ 16 * (rhoS a t) ^ (-((2 : ℝ) / 3)) := by
        simpa [one_mul, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring] using
          hb0.1.trans (mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg hr_pos.le _))
      have h2 := hexp_le3 (((1 : ℝ) : ℂ) * Complex.I * (uSol P a).1 t) (by simp only [Complex.ofReal_one, one_mul, norm_mul, Complex.norm_I]; exact hu1)
      have h3 := hexp_le3 (Complex.I * vSol P a (uSol P a) t r) (by rw [norm_mul, Complex.norm_I, one_mul]; exact hv_b1 t ht r)
      exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)).trans (by ring_nf; rfl)
    · rw [norm_mul, norm_mul, norm_eMode3, one_mul]; unfold ampB expSignF expSignU; rw [norm_mul]
      have h1 : ‖(((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * Complex.exp (((-1 : ℝ) : ℂ) * Complex.I * fStrip a t)‖ ≤ 16 * (rhoS a t) ^ (-((2 : ℝ) / 3)) := by
        simpa [show ((-1 : ℝ) : ℂ) * Complex.I * fStrip a t = -Complex.I * fStrip a t by push_cast; ring,
          show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring] using
          hb0.2.1.trans (mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg hr_pos.le _))
      have h2 := hexp_le3 (((-1 : ℝ) : ℂ) * Complex.I * (uSol P a).1 t) (by
        rw [show ((-1 : ℝ) : ℂ) * Complex.I * (uSol P a).1 t = -(Complex.I * (uSol P a).1 t) by push_cast; ring,
          norm_neg, norm_mul, Complex.norm_I, one_mul]; exact hu1)
      have h3 := hexp_le3 (-Complex.I * vSol P a (uSol P a) t r) (by rw [neg_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]; exact hv_b1 t ht r)
      exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)).trans (by ring_nf; rfl)
  have hN_288 : ∀ t ∈ stripS a b1, ∀ r : ZMod 3, ‖forceY P a t r‖ ≤ 288 := fun t ht r => by
    unfold forceY forcePair; rw [norm_mul, Complex.norm_I, one_mul]
    have hr_le1 : (rhoS a t) ^ (-((2 : ℝ) / 3)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hb1_ge1.trans (b_le_rhoS ha hab1 ht)) (by norm_num)
    obtain ⟨hA, hB⟩ := hexp_term_bd t ht r
    exact (norm_sub_le _ _).trans (by nlinarith)
  have hKcos_bd : ∀ t ∈ stripS a b1, ∀ r : ZMod 3,
      ‖-(((2 * a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) *
        Complex.cos (phase3 r (fStrip a t + (uSol P a).1 t) + vSol P a (uSol P a) t r)‖ ≤
      288 * (rhoS a t) ^ (-((2 : ℝ) / 3)) := fun t ht r => by
    have hcos_eq : -(((2 * a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) *
        Complex.cos (phase3 r (fStrip a t + (uSol P a).1 t) + vSol P a (uSol P a) t r) =
        -(eMode3 r * ampA a (uSol P a) t * Complex.exp (Complex.I * vSol P a (uSol P a) t r) +
          eMode3 (-r) * ampB a (uSol P a) t * Complex.exp (-Complex.I * vSol P a (uSol P a) t r)) := by
      have hp : eMode3 r * ampA a (uSol P a) t * Complex.exp (Complex.I * vSol P a (uSol P a) t r) =
          (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * Complex.exp ((phase3 r (fStrip a t + (uSol P a).1 t) + vSol P a (uSol P a) t r) * Complex.I) := by
        unfold eMode3 ampA expSignF expSignU phase3
        calc _ = (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * (Complex.exp (Complex.I * ((r.val : ℝ) : ℂ) * (omega3 : ℂ)) *
              Complex.exp (((1 : ℝ) : ℂ) * Complex.I * fStrip a t) * Complex.exp (((1 : ℝ) : ℂ) * Complex.I * (uSol P a).1 t) *
              Complex.exp (Complex.I * vSol P a (uSol P a) t r)) := by ring
          _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
      have hm : eMode3 (-r) * ampB a (uSol P a) t * Complex.exp (-Complex.I * vSol P a (uSol P a) t r) =
          (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * Complex.exp (-(phase3 r (fStrip a t + (uSol P a).1 t) + vSol P a (uSol P a) t r) * Complex.I) := by
        rw [eMode3_neg_eq_exp_neg]; unfold ampB expSignF expSignU phase3
        calc _ = (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * (Complex.exp (-Complex.I * ((r.val : ℝ) : ℂ) * (omega3 : ℂ)) *
              Complex.exp (((-1 : ℝ) : ℂ) * Complex.I * fStrip a t) * Complex.exp (((-1 : ℝ) : ℂ) * Complex.I * (uSol P a).1 t) *
              Complex.exp (-Complex.I * vSol P a (uSol P a) t r)) := by ring
          _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hp, hm, Complex.cos]; push_cast; ring
    rw [hcos_eq, norm_neg]
    obtain ⟨hA, hB⟩ := hexp_term_bd t ht r
    exact (norm_add_le _ _).trans (by linarith)
  have hv'_eq_opB : ∀ t ∈ stripS a b, ∀ r : ZMod 3,
      deriv (fun w => vSol P a (uSol P a) w r) t = -opB P (forceY' P a) t r := fun t ht r => by
    have hN'b : ∀ z ∈ stripS a b12, ∀ s : ZMod 3, ‖forceY' P a z s‖ ≤ 4 * 288 := fun z hz s => by
      have hsub : closedBall z (1 / 4 : ℝ) ⊆ openStripS a b1 := fun w hw => by
        rw [mem_openStripS]
        have h1 : |w.im - z.im| ≤ 1 / 4 := by simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - z)).trans (mem_closedBall_iff_norm.mp hw)
        have h2 : |z.im| ≤ Real.pi / (2 * a) - b12 := hz
        have h3 : |w.im| ≤ |z.im| + |w.im - z.im| := by simpa using abs_add_le z.im (w.im - z.im)
        dsimp [b1, b12] at *; linarith
      unfold forceY'
      rw [← Complex.cderiv_eq_deriv hU_open1 (hdN1 s) (by norm_num : (0 : ℝ) < 1 / 4) hsub]
      refine (Complex.norm_cderiv_le (by norm_num : (0 : ℝ) < 1 / 4) (M := 288) fun w hw =>
        hN_288 w ((openStripS_props ha hab1).2.2.2.2 (hsub (sphere_subset_closedBall hw))) s).trans (by norm_num)
    have hmode_d : ∀ l : ZMod 3, HasDerivAt (opK (P.K_B l) (fun w => mode3 (forceY P a w) l))
        (opK (P.K_B l) (fun w => mode3 (forceY' P a w) l) t) t := fun l => by
      have hc1 : ContinuousOn (fun w => mode3 (forceY P a w) l) (stripS a b12) :=
        (((((hdN1 0).continuousOn.const_mul _).add ((hdN1 1).continuousOn.const_mul _)).add
          ((hdN1 2).continuousOn.const_mul _)).div_const (3 : ℂ)).mono hstrip_sub12
      have hc2 : ContinuousOn (fun w => mode3 (forceY' P a w) l) (stripS a b12) :=
        ((((((hdN1 0).deriv hU_open1).continuousOn.const_mul _).add (((hdN1 1).deriv hU_open1).continuousOn.const_mul _)).add
          (((hdN1 2).deriv hU_open1).continuousOn.const_mul _)).div_const (3 : ℂ)).mono hstrip_sub12
      have hd : ∀ z ∈ openStripS a b12, HasDerivAt (fun w => mode3 (forceY P a w) l) (mode3 (forceY' P a z) l) z := fun z hz => by
        have hz1 : z ∈ openStripS a b1 := hstrip_sub12 ((openStripS_props ha hab12).2.2.2.2 hz)
        exact ((((((hdN1 0).differentiableAt (hU_open1.mem_nhds hz1)).hasDerivAt.const_mul _).add
          (((hdN1 1).differentiableAt (hU_open1.mem_nhds hz1)).hasDerivAt.const_mul _)).add
          (((hdN1 2).differentiableAt (hU_open1.mem_nhds hz1)).hasDerivAt.const_mul _)).div_const (3 : ℂ))
      exact conv_strip_hasDerivAt (P.rapid_B l) ha hab12 hc1 hc2 hd
        (fun z hz => ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
          ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr (hN_288 z ((openStripS_props ha hab1).2.2.2.2 (hstrip_sub12 hz)))))
        (fun z hz => ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr (hN'b z hz)))
        (hstrip_sub ht)
    have hopB_d : HasDerivAt (fun w => -opB P (forceY P a) w r) (-opB P (forceY' P a) t r) t := by
      unfold opB
      have h0 : HasDerivAt (fun w => eMode3 (0 * r) * opK (P.K_B 0) (fun z => mode3 (forceY P a z) 0) w)
          (eMode3 (0 * r) * opK (P.K_B 0) (fun z => mode3 (forceY' P a z) 0) t) t :=
        (hmode_d 0).const_mul (eMode3 (0 * r))
      exact ((h0.add ((hmode_d 1).const_mul (eMode3 (1 * r)))).add ((hmode_d 2).const_mul (eMode3 (2 * r)))).neg
    have heq_ev : (fun w => vSol P a (uSol P a) w r) =ᶠ[𝓝 t] fun w => -opB P (forceY P a) w r :=
      Filter.eventually_of_mem ((openStripS_props ha hab12).2.1.mem_nhds (hstrip_sub ht)) fun w hw =>
        hv_fix1 w ((openStripS_props ha hab1).2.2.2.2 (hstrip_sub12 ((openStripS_props ha hab12).2.2.2.2 hw))) r
    exact (hopB_d.congr_of_eventuallyEq heq_ev).deriv
  dsimp only
  exact ⟨fun r => ⟨hdy1 r, hdy'1 r, hdN1 r, hdE1 r⟩, hN_288, hKcos_bd, hN'_eq,
    fun t ht r => ⟨hdy_has t (hstrip_sub1 ht) r,
      ((hdN1 r).differentiableAt (hU_open1.mem_nhds (hstrip_sub1 ht))).hasDerivAt,
      ((hdE1 r).differentiableAt (hU_open1.mem_nhds (hstrip_sub1 ht))).hasDerivAt,
      hv'_eq_opB t ht r⟩⟩

theorem strip_profile_bounds (eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    ∃ b_p C_p : ℝ, 1026 ≤ b_p ∧ 0 ≤ C_p ∧ ∀ {a b : ℝ},
      0 < a → b_p ≤ b → a * b ≤ 1 / 2 →
      let P := r01KernelPack eps heps
      (∀ t ∈ stripS a b, ∀ r : ZMod 3,
        ‖ySol' P a t r‖ ≤ C_p * (rhoS a t) ^ (-(1 : ℝ)) * tailL a t ∧
        ‖deriv (fun w => vSol P a (uSol P a) w r) t‖ ≤ C_p * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t ∧
        ‖forceY' P a t r‖ ≤ C_p * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_0, hb0_1026, hholo_all⟩ := strip_profile_holo_and_opB eps heps
  obtain ⟨b_u, R_u, hbu1024, hRu1, hsmall_u, hu_all⟩ := uSol_exists_and_eq P
  obtain ⟨b_v, C_v, hbv1024, hCv1, hv_all⟩ := vSol_exists_endVal_and_symm P
  obtain ⟨C_K1, hCK1_nn, hCK1_bd⟩ := conv_strip_star_bound (P.rapid_B 1) (by norm_num : (0 : ℝ) ≤ 5 / 3)
  obtain ⟨C_K2, hCK2_nn, hCK2_bd⟩ := conv_strip_star_bound (P.rapid_B 2) (by norm_num : (0 : ℝ) ≤ 5 / 3)
  let C_B53 : ℝ := C_K1 + C_K2
  have hCB53_nn : 0 ≤ C_B53 := add_nonneg hCK1_nn hCK2_nn
  let C_w' : ℝ := 16 * 512 * 40320 + R_u
  have hCw'_nn : 0 ≤ C_w' := by dsimp [C_w']; linarith
  let C_v' : ℝ := 2 * C_B53 * (288 * C_w')
  have hCv'_nn : 0 ≤ C_v' := by dsimp [C_v']; positivity
  let C_N' : ℝ := 288 * (C_w' + C_v')
  let C_p : ℝ := max (C_w' + C_v') (max C_v' C_N')
  let b_p : ℝ := max (max b_0 (max b_u b_v + 2)) ((2 * C_B53 * 288 + 1) ^ (2 : ℕ) + 1026)
  have hbp1026 : 1026 ≤ b_p := by
    have h1 : (2 * C_B53 * 288 + 1) ^ (2 : ℕ) + 1026 ≤ b_p := le_max_right _ _
    linarith [sq_nonneg (2 * C_B53 * 288 + 1)]
  refine ⟨b_p, C_p, hbp1026, by dsimp [C_p]; positivity, ?_⟩
  intro a b ha hb hab
  let b1 : ℝ := b - 1
  have hb_0 : b_0 ≤ b := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hb1_u : b_u ≤ b1 := by dsimp [b1, b_p] at *; linarith [le_max_left b_u b_v, le_max_right b_0 (max b_u b_v + 2), le_max_left (max b_0 (max b_u b_v + 2)) ((2 * C_B53 * 288 + 1) ^ (2 : ℕ) + 1026)]
  have hb1_v : b_v ≤ b1 := by dsimp [b1, b_p] at *; linarith [le_max_right b_u b_v, le_max_right b_0 (max b_u b_v + 2), le_max_left (max b_0 (max b_u b_v + 2)) ((2 * C_B53 * 288 + 1) ^ (2 : ℕ) + 1026)]
  have hb1_ge1 : 1 ≤ b1 := by linarith
  have hb_ge1 : 1 ≤ b := by linarith
  have hab1 : a * b1 ≤ 1 / 2 := by dsimp [b1]; nlinarith
  have ha1 : a ≤ 1 := (a_rpow_small_of_b_ge_1024 ha (by linarith) hab).1
  have hsmall1 : R_u * b1 ^ (-(4 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hb1_u (by norm_num)) (by linarith)).trans hsmall_u
  obtain ⟨_, _, hKcos_bd, hN'_eq, hderiv_all⟩ := hholo_all ha hb_0 hab
  obtain ⟨hU_ball1, _, _, _, _, _, _⟩ := hu_all ha hb1_u hab1
  obtain ⟨hU_ball, _, _, _, _, _, _⟩ := hu_all ha (by linarith) hab
  obtain ⟨hv_end1, _⟩ := hv_all ha hb1_v hab1 (by linarith) hsmall1
  have hstrip_sub1 : stripS a b ⊆ openStripS a b1 := fun z hz => by
    rw [mem_openStripS]; have h1 : |z.im| ≤ Real.pi / (2 * a) - b := hz; dsimp [b1]; linarith
  have hU_open1 : IsOpen (openStripS a b1) := (openStripS_props ha hab1).2.1
  have hv'_raw : ∃ M_raw : ℝ, 0 ≤ M_raw ∧ ∀ t ∈ stripS a b, ∀ r : ZMod 3,
      ‖deriv (fun w => vSol P a (uSol P a) w r) t‖ ≤ M_raw * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by
    let M_raw : ℝ := 4 * (3 ^ (8 : ℕ) * C_v + 2 ^ (8 : ℕ) * C_v) * (1 / a) ^ ((5 : ℝ) / 3)
    refine ⟨M_raw, by positivity, fun t ht r => ?_⟩
    have hsub : closedBall t (1 / 4 : ℝ) ⊆ openStripS a b1 := fun w hw => by
      rw [mem_openStripS]
      have h1 : |w.im - t.im| ≤ 1 / 4 := by simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - t)).trans (mem_closedBall_iff_norm.mp hw)
      have h2 : |t.im| ≤ Real.pi / (2 * a) - b := ht
      have h3 : |w.im| ≤ |t.im| + |w.im - t.im| := by simpa using abs_add_le t.im (w.im - t.im)
      dsimp [b1]; linarith
    have hr_pos := rhoS_pos ha hb_ge1 hab ht
    have h1a : 1 ≤ (1 / a) ^ ((5 : ℝ) / 3) * (rhoS a t) ^ (-((5 : ℝ) / 3)) := by
      have hinv : (1 / a) ^ ((5 : ℝ) / 3) * (1 / a) ^ (-((5 : ℝ) / 3)) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      exact hinv.symm.trans_le (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr_pos (rhoS_le_inv_a a t) (by norm_num)) (by positivity))
    have ha23_le1 : a ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one ha.le ha1 (by norm_num)
    have htail_sp : ∀ w ∈ sphere t (1 / 4 : ℝ), tailL a w ≤ 2 ^ (8 : ℕ) * tailL a t := fun w hw => by
      have hre : |t.re| - |w.re| ≤ 1 / 4 := by
        have h1 : |w.re - t.re| ≤ 1 / 4 := by simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - t)).trans_eq (by simpa [dist_eq_norm] using mem_sphere.mp hw)
        rw [abs_sub_comm] at h1; exact (abs_sub_abs_le_abs_sub t.re w.re).trans h1
      have hbase : 1 + a * |t.re| ≤ 2 * (1 + a * |w.re|) := by nlinarith [abs_nonneg w.re]
      unfold tailL
      have hpow : (1 + a * |t.re|) ^ 8 ≤ 2 ^ 8 * (1 + a * |w.re|) ^ 8 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase 8
      have hp1 : 0 < (1 + a * |t.re|) ^ 8 := by positivity
      have hp2 : 0 < (1 + a * |w.re|) ^ 8 := by positivity
      rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hp2 hp1, one_mul]; exact hpow
    have hfinish : ∀ X : ℝ, X ≤ 4 * (3 ^ (8 : ℕ) * C_v + 2 ^ (8 : ℕ) * C_v) * tailL a t →
        X ≤ M_raw * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := fun X hX => by
      calc X ≤ 4 * (3 ^ (8 : ℕ) * C_v + 2 ^ (8 : ℕ) * C_v) * (1 * tailL a t) := by linarith
        _ ≤ 4 * (3 ^ (8 : ℕ) * C_v + 2 ^ (8 : ℕ) * C_v) * (((1 / a) ^ ((5 : ℝ) / 3) * (rhoS a t) ^ (-((5 : ℝ) / 3))) * tailL a t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1a (tailL_pos ha.le t).le) (by positivity)
        _ = M_raw * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by dsimp [M_raw]; ring
    apply hfinish
    by_cases hp2 : 2 ≤ a * t.re
    · have hdeq : deriv (fun w => vSol P a (uSol P a) w r) t = deriv (fun w => vSol P a (uSol P a) w r - vEndPos a r) t :=
        (((((hv_end1 r).holo hU_ball1).differentiableAt (hU_open1.mem_nhds (hstrip_sub1 ht))).hasDerivAt.sub
          (hasDerivAt_const t (vEndPos a r))).congr_deriv (sub_zero _)).deriv.symm
      have hdiff_sub : DifferentiableOn ℂ (fun w => vSol P a (uSol P a) w r - vEndPos a r) (openStripS a b1) :=
        ((hv_end1 r).holo hU_ball1).sub (differentiableOn_const (vEndPos a r))
      rw [hdeq, ← Complex.cderiv_eq_deriv hU_open1 hdiff_sub (by norm_num : (0 : ℝ) < 1 / 4) hsub]
      have hsp : ∀ w ∈ sphere t (1 / 4 : ℝ), ‖vSol P a (uSol P a) w r - vEndPos a r‖ ≤ (2 ^ (8 : ℕ) * C_v) * tailL a t := fun w hw => by
        have hw1 : w ∈ stripS a b1 := (openStripS_props ha hab1).2.2.2.2 (hsub (sphere_subset_closedBall hw))
        have hre : 1 ≤ a * w.re := by
          have h1 : |w.re - t.re| ≤ 1 / 4 := by simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - t)).trans_eq (by simpa [dist_eq_norm] using mem_sphere.mp hw)
          nlinarith [(abs_le.mp h1).1]
        exact ((hv_end1 r).tail_p hU_ball1 w hw1 hre).trans
          ((mul_le_mul (mul_le_mul_of_nonneg_left ha23_le1 (by linarith)) (htail_sp w hw) (tailL_pos ha.le w).le (by positivity)).trans (by ring_nf; rfl))
      exact (Complex.norm_cderiv_le (by norm_num : (0 : ℝ) < 1 / 4) hsp).trans (by nlinarith [tailL_pos ha.le t])
    · by_cases hn2 : 2 ≤ -a * t.re
      · have hdeq : deriv (fun w => vSol P a (uSol P a) w r) t = deriv (fun w => vSol P a (uSol P a) w r - vEndNeg a r) t :=
          (((((hv_end1 r).holo hU_ball1).differentiableAt (hU_open1.mem_nhds (hstrip_sub1 ht))).hasDerivAt.sub
            (hasDerivAt_const t (vEndNeg a r))).congr_deriv (sub_zero _)).deriv.symm
        have hdiff_sub : DifferentiableOn ℂ (fun w => vSol P a (uSol P a) w r - vEndNeg a r) (openStripS a b1) :=
          ((hv_end1 r).holo hU_ball1).sub (differentiableOn_const (vEndNeg a r))
        rw [hdeq, ← Complex.cderiv_eq_deriv hU_open1 hdiff_sub (by norm_num : (0 : ℝ) < 1 / 4) hsub]
        have hsp : ∀ w ∈ sphere t (1 / 4 : ℝ), ‖vSol P a (uSol P a) w r - vEndNeg a r‖ ≤ (2 ^ (8 : ℕ) * C_v) * tailL a t := fun w hw => by
          have hw1 : w ∈ stripS a b1 := (openStripS_props ha hab1).2.2.2.2 (hsub (sphere_subset_closedBall hw))
          have hre : 1 ≤ -a * w.re := by
            have h1 : |w.re - t.re| ≤ 1 / 4 := by simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - t)).trans_eq (by simpa [dist_eq_norm] using mem_sphere.mp hw)
            nlinarith [(abs_le.mp h1).2]
          exact ((hv_end1 r).tail_n hU_ball1 w hw1 hre).trans
            ((mul_le_mul (mul_le_mul_of_nonneg_left ha23_le1 (by linarith)) (htail_sp w hw) (tailL_pos ha.le w).le (by positivity)).trans (by ring_nf; rfl))
        exact (Complex.norm_cderiv_le (by norm_num : (0 : ℝ) < 1 / 4) hsp).trans (by nlinarith [tailL_pos ha.le t])
      · push Not at hp2 hn2
        have htl : (3 ^ (8 : ℕ) : ℝ)⁻¹ ≤ tailL a t := by
          unfold tailL
          have hle : 1 + a * |t.re| ≤ 3 := by rcases abs_cases t.re with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> linarith
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle 8)
        rw [← Complex.cderiv_eq_deriv hU_open1 ((hv_end1 r).holo hU_ball1) (by norm_num : (0 : ℝ) < 1 / 4) hsub]
        have hsp : ∀ w ∈ sphere t (1 / 4 : ℝ), ‖vSol P a (uSol P a) w r‖ ≤ C_v := fun w hw => by
          have hw1 : w ∈ stripS a b1 := (openStripS_props ha hab1).2.2.2.2 (hsub (sphere_subset_closedBall hw))
          have hr_le1 : (rhoS a w) ^ (-((2 : ℝ) / 3)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (hb1_ge1.trans (b_le_rhoS ha hab1 hw1)) (by norm_num)
          exact ((hv_end1 r).val hU_ball1 w hw1).trans (by nlinarith)
        have h1 : ‖Complex.cderiv (1 / 4) (fun w => vSol P a (uSol P a) w r) t‖ ≤ 4 * C_v :=
          (Complex.norm_cderiv_le (by norm_num : (0 : ℝ) < 1 / 4) hsp).trans (by ring_nf; rfl)
        calc ‖Complex.cderiv (1 / 4) (fun w => vSol P a (uSol P a) w r) t‖ ≤ 4 * (3 ^ (8 : ℕ) * C_v) * (3 ^ (8 : ℕ) : ℝ)⁻¹ := by linarith
          _ ≤ _ := by nlinarith [htl, tailL_pos ha.le t]
  have hphiu'_bd : ∀ t ∈ stripS a b, ‖phiStrip a t + (uSol P a).2.1 t‖ ≤ C_w' * (rhoS a t) ^ (-(1 : ℝ)) * tailL a t := fun t ht => by
    have h1 := phiStrip_star_bound ha hb_ge1 hab ht
    have h2 := (hU_ball.2.2.2.2 t ht).2.1
    have hr1 : 1 ≤ rhoS a t := hb_ge1.trans (b_le_rhoS ha hab ht)
    have h2' : ‖(uSol P a).2.1 t‖ ≤ R_u * (rhoS a t) ^ (-(1 : ℝ)) * tailL a t :=
      h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : -(7 : ℝ) / 3 ≤ -(1 : ℝ))) (by linarith)) (tailL_pos ha.le t).le)
    exact (norm_add_le _ _).trans (by dsimp [C_w']; linarith)
  have hv'_unif : ∀ t ∈ stripS a b, ∀ r : ZMod 3,
      ‖deriv (fun w => vSol P a (uSol P a) w r) t‖ ≤ C_v' * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by
    obtain ⟨M_raw, _, hMraw⟩ := hv'_raw
    let S : Set ℝ := { x : ℝ | ∃ t ∈ stripS a b, ∃ r : ZMod 3,
      x = ‖deriv (fun w => vSol P a (uSol P a) w r) t‖ / ((rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t) }
    have h0_mem : (0 : ℂ) ∈ stripS a b := by
      change |(0 : ℂ).im| ≤ Real.pi / (2 * a) - b; simp only [Complex.zero_im, abs_zero]
      rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
    have hS_ne : S.Nonempty := ⟨_, ⟨0, h0_mem, 0, rfl⟩⟩
    have hS_bdd : BddAbove S := ⟨M_raw, fun x ⟨t, ht, r, hx⟩ => by
      have hden : 0 < (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t :=
        mul_pos (Real.rpow_pos_of_pos (rhoS_pos ha hb_ge1 hab ht) _) (tailL_pos ha.le t)
      rw [hx, div_le_iff₀ hden]; simpa [mul_assoc] using hMraw t ht r⟩
    let M : ℝ := sSup S
    have hM_nn : 0 ≤ M :=
      le_trans (div_nonneg (norm_nonneg _)
        (mul_pos (Real.rpow_pos_of_pos (rhoS_pos ha hb_ge1 hab h0_mem) _) (tailL_pos ha.le 0)).le)
        (le_csSup hS_bdd ⟨0, h0_mem, 0, rfl⟩)
    have hM_bd : ∀ t ∈ stripS a b, ∀ r : ZMod 3,
        ‖deriv (fun w => vSol P a (uSol P a) w r) t‖ ≤ M * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := fun t ht r => by
      have hden : 0 < (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t :=
        mul_pos (Real.rpow_pos_of_pos (rhoS_pos ha hb_ge1 hab ht) _) (tailL_pos ha.le t)
      have h1 : ‖deriv (fun w => vSol P a (uSol P a) w r) t‖ / ((rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t) ≤ M :=
        le_csSup hS_bdd ⟨t, ht, r, rfl⟩
      rw [div_le_iff₀ hden] at h1; linarith
    have hN'_M : ∀ t ∈ stripS a b, ∀ r : ZMod 3,
        ‖forceY' P a t r‖ ≤ (288 * C_w' + 288 * b ^ (-((2 : ℝ) / 3)) * M) * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := fun t ht r => by
      have ht1 : t ∈ stripS a b1 := (openStripS_props ha hab1).2.2.2.2 (hstrip_sub1 ht)
      rw [hN'_eq t (hstrip_sub1 ht) r, norm_mul]
      have hr_pos := rhoS_pos ha hb_ge1 hab ht
      have hrb : (rhoS a t) ^ (-((2 : ℝ) / 3)) ≤ b ^ (-((2 : ℝ) / 3)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (b_le_rhoS ha hab ht) (by norm_num)
      have hy' : ‖ySol' P a t r‖ ≤ C_w' * (rhoS a t) ^ (-(1 : ℝ)) * tailL a t + M * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t :=
        (norm_add_le _ _).trans (add_le_add (hphiu'_bd t ht) (hM_bd t ht r))
      have hmul := mul_le_mul (hKcos_bd t ht1 r) hy' (norm_nonneg _) (by positivity)
      have hp1 : (rhoS a t) ^ (-((2 : ℝ) / 3)) * (rhoS a t) ^ (-(1 : ℝ)) = (rhoS a t) ^ (-((5 : ℝ) / 3)) := by
        rw [← Real.rpow_add hr_pos]; congr 1; norm_num
      have h_rh := mul_le_mul_of_nonneg_right hrb (Real.rpow_nonneg hr_pos.le (-((5 : ℝ) / 3)))
      have h1' : 288 * (rhoS a t) ^ (-((2 : ℝ) / 3)) * (C_w' * (rhoS a t) ^ (-(1 : ℝ)) * tailL a t) =
          288 * C_w' * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by rw [← hp1]; ring
      have h2' : 288 * (rhoS a t) ^ (-((2 : ℝ) / 3)) * (M * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t) ≤
          288 * b ^ (-((2 : ℝ) / 3)) * M * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by
        calc _ = 288 * M * tailL a t * ((rhoS a t) ^ (-((2 : ℝ) / 3)) * (rhoS a t) ^ (-((5 : ℝ) / 3))) := by ring
          _ ≤ 288 * M * tailL a t * (b ^ (-((2 : ℝ) / 3)) * (rhoS a t) ^ (-((5 : ℝ) / 3))) :=
              mul_le_mul_of_nonneg_left h_rh (mul_nonneg (mul_nonneg (by norm_num) hM_nn) (tailL_pos ha.le t).le)
          _ = _ := by ring
      exact hmul.trans (by linarith)
    have hM_step : M ≤ C_B53 * (288 * C_w' + 288 * b ^ (-((2 : ℝ) / 3)) * M) := by
      refine csSup_le hS_ne fun x ⟨t, ht, r, hx⟩ => ?_
      have hden : 0 < (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t :=
        mul_pos (Real.rpow_pos_of_pos (rhoS_pos ha hb_ge1 hab ht) _) (tailL_pos ha.le t)
      rw [hx, div_le_iff₀ hden, (hderiv_all t ht r).2.2.2, norm_neg]
      unfold opB synth3
      have h0 : opK (P.K_B 0) (fun z => mode3 (forceY' P a z) 0) t = 0 := by simp [opK, P.K_B_zero]
      have hC_nn : 0 ≤ 288 * C_w' + 288 * b ^ (-((2 : ℝ) / 3)) * M :=
        add_nonneg (mul_nonneg (by norm_num) hCw'_nn)
          (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) hM_nn)
      have hmode_bd : ∀ l : ZMod 3, ∀ u ∈ stripS a b,
          ‖mode3 (forceY' P a u) l‖ ≤ (288 * C_w' + 288 * b ^ (-((2 : ℝ) / 3)) * M) * (rhoS a u) ^ (-((5 : ℝ) / 3)) * tailL a u := fun l u hu =>
        ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
          ((pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg (rhoS_pos ha hb_ge1 hab hu).le _)) (tailL_pos ha.le u).le)).mpr (hN'_M u hu))
      have hb1_op := hCK1_bd ha ha1 hb_ge1 hab hC_nn ht (hmode_bd 1)
      have hb2_op := hCK2_bd ha ha1 hb_ge1 hab hC_nn ht (hmode_bd 2)
      dsimp only; rw [h0, mul_zero, zero_add]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_eMode3, one_mul, norm_mul, norm_eMode3, one_mul]
      dsimp [C_B53]; unfold opK; linarith
    have hcontr : C_B53 * (288 * b ^ (-((2 : ℝ) / 3))) ≤ 1 / 2 := by
      have hb_big : (2 * C_B53 * 288 + 1) ^ (2 : ℕ) ≤ b := by
        dsimp [b_p] at hb; linarith [le_max_right (max b_0 (max b_u b_v + 2)) ((2 * C_B53 * 288 + 1) ^ (2 : ℕ) + 1026)]
      have hbp : 2 * C_B53 * 288 + 1 ≤ b ^ ((2 : ℝ) / 3) := by
        have h1 : 2 * C_B53 * 288 + 1 ≤ b ^ ((1 : ℝ) / 2) := by
          have hsq : (2 * C_B53 * 288 + 1) ^ (2 : ℝ) ≤ (b ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by
            rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ b), show ((1 : ℝ) / 2) * 2 = 1 by norm_num, Real.rpow_one]
            exact_mod_cast hb_big
          exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 2)).mp hsq
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hb_ge1 (by norm_num : (1 : ℝ) / 2 ≤ 2 / 3))
      rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ b), ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      linarith
    have hM_le : M ≤ C_v' := by
      have h1 : C_B53 * (288 * b ^ (-((2 : ℝ) / 3)) * M) ≤ (1 / 2) * M := by
        calc C_B53 * (288 * b ^ (-((2 : ℝ) / 3)) * M)
            = (C_B53 * (288 * b ^ (-((2 : ℝ) / 3)))) * M := by ring
          _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hcontr hM_nn
      dsimp [C_v']; linarith [hM_step, h1]
    exact fun t ht r => (hM_bd t ht r).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg (rhoS_pos ha hb_ge1 hab ht).le _)) (tailL_pos ha.le t).le)
  have hy'_unif : ∀ t ∈ stripS a b, ∀ r : ZMod 3, ‖ySol' P a t r‖ ≤ (C_w' + C_v') * (rhoS a t) ^ (-(1 : ℝ)) * tailL a t := fun t ht r => by
    have hr1 : 1 ≤ rhoS a t := hb_ge1.trans (b_le_rhoS ha hab ht)
    have hv1 : ‖deriv (fun w => vSol P a (uSol P a) w r) t‖ ≤ C_v' * (rhoS a t) ^ (-(1 : ℝ)) * tailL a t :=
      (hv'_unif t ht r).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : -((5 : ℝ) / 3) ≤ -(1 : ℝ))) (by positivity)) (tailL_pos ha.le t).le)
    exact (norm_add_le _ _).trans (by linarith [hphiu'_bd t ht])
  have hN'_unif : ∀ t ∈ stripS a b, ∀ r : ZMod 3, ‖forceY' P a t r‖ ≤ C_N' * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := fun t ht r => by
    have ht1 : t ∈ stripS a b1 := (openStripS_props ha hab1).2.2.2.2 (hstrip_sub1 ht)
    rw [hN'_eq t (hstrip_sub1 ht) r, norm_mul]
    have hr_pos := rhoS_pos ha hb_ge1 hab ht
    have hp : (rhoS a t) ^ (-((2 : ℝ) / 3)) * (rhoS a t) ^ (-(1 : ℝ)) = (rhoS a t) ^ (-((5 : ℝ) / 3)) := by
      rw [← Real.rpow_add hr_pos]; congr 1; norm_num
    exact (mul_le_mul (hKcos_bd t ht1 r) (hy'_unif t ht r) (norm_nonneg _) (by positivity)).trans
      (by rw [show 288 * (rhoS a t) ^ (-((2 : ℝ) / 3)) * ((C_w' + C_v') * (rhoS a t) ^ (-(1 : ℝ)) * tailL a t) =
            C_N' * ((rhoS a t) ^ (-((2 : ℝ) / 3)) * (rhoS a t) ^ (-(1 : ℝ))) * tailL a t by dsimp [C_N']; ring, hp])
  dsimp only; intro t ht r
  have hr_nn := Real.rpow_nonneg (rhoS_pos ha hb_ge1 hab ht).le
  have htl_nn := (tailL_pos ha.le t).le
  exact ⟨(hy'_unif t ht r).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (hr_nn _)) htl_nn),
    (hv'_unif t ht r).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (hr_nn _)) htl_nn),
    (hN'_unif t ht r).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (hr_nn _)) htl_nn)⟩

end R01
end Splitting
end SmallParameterStandardMap
