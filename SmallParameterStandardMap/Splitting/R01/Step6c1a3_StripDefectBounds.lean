module

public import SmallParameterStandardMap.Splitting.R01.Step6c1a2_StripProfileBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

@[expose] public section

/-!
# `R01` Stage 6c1a3: Strip Profile Symmetries, Mode-3 Defect Formulas, and Uniform Defect Bounds

1. `kernelChi_r01`: rapid-decay convolution kernel of `χ_r01` with `∫ kernelChi_r01 = 1`.
2. `strip_profile_symm_and_defect_alg`: odd/even symmetries, real-line reality, and exact mode-3
   representations of `ySol`, `ySol'`, `forceY`, `defectE`, `defectE'` on `stripS a b`.
3. `strip_defect_bounds`: uniform-in-`a` bounds `O(rhoS^(-2) * tailL)` for `forceMean` and
   `opM forceMean`, and `O(rhoS^(-5/3) * tailL)` for `defectE` and `defectE'` on `stripS a b`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology Interval

noncomputable def kernelChi_r01 : ℝ → ℂ := kernelOfMult (fun ξ => (chi_r01 ξ : ℂ))

lemma rapidKernel_kernelChi_r01 : RapidKernel kernelChi_r01 := by
  refine ⟨kernelOfMult_continuous (Complex.continuous_ofReal.comp continuous_chi_r01), fun m => ?_⟩
  obtain ⟨C_m, hCm, hbd⟩ := kernelOfMult_rapid_decay
    (Complex.ofRealCLM.contDiff.comp contDiff_chi_r01)
    (fun ξ hξ => by simp [chi_r01_eq_zero_of_le_abs hξ]) m
  exact ⟨C_m, hCm, fun τ => (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hbd τ)⟩

lemma integral_kernelChi_r01 : ∫ τ : ℝ, kernelChi_r01 τ = 1 := by
  have h := integral_kernelOfMult_fourier (ψ := fun ξ => (chi_r01 ξ : ℂ))
    (Complex.ofRealCLM.contDiff.comp contDiff_chi_r01)
    (fun ξ hξ => by simp [chi_r01_eq_zero_of_le_abs hξ]) 0
  simpa [kernelChi_r01, chi_r01_zero] using h

private lemma deriv_im_eq_zero_of_real {f : ℂ → ℂ} {f' : ℂ} {x : ℝ}
    (hd : HasDerivAt f f' (x : ℂ)) (hreal : ∀ u : ℝ, (f (u : ℂ)).im = 0) :
    f'.im = 0 := by
  have h1 : HasDerivAt (fun u : ℝ => (f (u : ℂ)).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
  have h0 : (fun u : ℝ => (f (u : ℂ)).im) = fun _ => (0 : ℝ) := funext hreal
  rw [h0] at h1
  exact h1.unique (hasDerivAt_const x (0 : ℝ))

private lemma deriv_neg_eq_of_odd {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ} {t : ℂ}
    (ht : t ∈ U) (_hnt : -t ∈ U)
    (hodd : ∀ z ∈ U, f (-z) = -g z)
    (hdf : HasDerivAt f (deriv f (-t)) (-t)) (hdg : HasDerivAt g (deriv g t) t) :
    deriv f (-t) = deriv g t := by
  have h1 : HasDerivAt (fun z => f (-z)) (-deriv f (-t)) t :=
    (hdf.comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun z => -g z) (-deriv g t) t := hdg.neg
  have heq : (fun z => f (-z)) =ᶠ[𝓝 t] (fun z => -g z) :=
    Filter.eventually_of_mem (hU.mem_nhds ht) hodd
  have hneg := (h1.congr_of_eventuallyEq heq.symm).unique h2
  exact neg_inj.mp hneg

private lemma second_diff_eq_integral {w w' w'' : ℂ → ℂ} {t : ℂ}
    (hw1 : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt w (w' (t + (s : ℂ))) (t + (s : ℂ)) ∧ HasDerivAt w (w' (t - (s : ℂ))) (t - (s : ℂ)))
    (hw2 : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt w' (w'' (t + (s : ℂ))) (t + (s : ℂ)) ∧ HasDerivAt w' (w'' (t - (s : ℂ))) (t - (s : ℂ)))
    (hc : ContinuousOn (fun s : ℝ => ((1 - s : ℝ) : ℂ) * (w'' (t + (s : ℂ)) + w'' (t - (s : ℂ)))) (uIcc (0 : ℝ) 1)) :
    w (t + 1) - 2 * w t + w (t - 1) =
      ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * (w'' (t + (s : ℂ)) + w'' (t - (s : ℂ))) := by
  let H : ℝ → ℂ := fun s =>
    ((1 - s : ℝ) : ℂ) * (w' (t + (s : ℂ)) - w' (t - (s : ℂ))) + (w (t + (s : ℂ)) + w (t - (s : ℂ)))
  have hH : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt H (((1 - s : ℝ) : ℂ) * (w'' (t + (s : ℂ)) + w'' (t - (s : ℂ)))) s := fun s hs => by
    have h1 : HasDerivAt (fun x : ℝ => ((1 - x : ℝ) : ℂ)) (-1) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).ofReal_comp
    have hwp : HasDerivAt (fun x : ℝ => w (t + (x : ℂ))) (w' (t + (s : ℂ))) s := by
      have h := ((hw1 s hs).1.comp (s : ℂ) ((hasDerivAt_const (s : ℂ) t).add (hasDerivAt_id (s : ℂ)))).comp_ofReal
      simpa [Function.comp] using h
    have hwm : HasDerivAt (fun x : ℝ => w (t - (x : ℂ))) (-w' (t - (s : ℂ))) s := by
      have h := ((hw1 s hs).2.comp (s : ℂ) ((hasDerivAt_const (s : ℂ) t).sub (hasDerivAt_id (s : ℂ)))).comp_ofReal
      simpa [Function.comp] using h
    have hwp' : HasDerivAt (fun x : ℝ => w' (t + (x : ℂ))) (w'' (t + (s : ℂ))) s := by
      have h := ((hw2 s hs).1.comp (s : ℂ) ((hasDerivAt_const (s : ℂ) t).add (hasDerivAt_id (s : ℂ)))).comp_ofReal
      simpa [Function.comp] using h
    have hwm' : HasDerivAt (fun x : ℝ => w' (t - (x : ℂ))) (-w'' (t - (s : ℂ))) s := by
      have h := ((hw2 s hs).2.comp (s : ℂ) ((hasDerivAt_const (s : ℂ) t).sub (hasDerivAt_id (s : ℂ)))).comp_ofReal
      simpa [Function.comp] using h
    exact ((h1.mul (hwp'.sub hwm')).add (hwp.add hwm)).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hH (hc.intervalIntegrable)
  rw [hint]; dsimp [H]; simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_self, sub_zero,
    zero_mul, one_mul, add_zero, zero_add]; ring

private lemma second_diff_deriv_eq_integral {w' w'' : ℂ → ℂ} {t : ℂ}
    (hw2 : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt w' (w'' (t + (s : ℂ))) (t + (s : ℂ)) ∧ HasDerivAt w' (w'' (t - (s : ℂ))) (t - (s : ℂ)))
    (hc : ContinuousOn (fun s : ℝ => w'' (t + (s : ℂ)) - w'' (t - (s : ℂ))) (uIcc (0 : ℝ) 1)) :
    w' (t + 1) - 2 * w' t + w' (t - 1) =
      ∫ s in (0 : ℝ)..1, (w'' (t + (s : ℂ)) - w'' (t - (s : ℂ))) := by
  let G : ℝ → ℂ := fun s => w' (t + (s : ℂ)) + w' (t - (s : ℂ))
  have hG : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt G (w'' (t + (s : ℂ)) - w'' (t - (s : ℂ))) s := fun s hs => by
    have hwp' : HasDerivAt (fun x : ℝ => w' (t + (x : ℂ))) (w'' (t + (s : ℂ))) s := by
      have h := ((hw2 s hs).1.comp (s : ℂ) ((hasDerivAt_const (s : ℂ) t).add (hasDerivAt_id (s : ℂ)))).comp_ofReal
      simpa [Function.comp] using h
    have hwm' : HasDerivAt (fun x : ℝ => w' (t - (x : ℂ))) (-w'' (t - (s : ℂ))) s := by
      have h := ((hw2 s hs).2.comp (s : ℂ) ((hasDerivAt_const (s : ℂ) t).sub (hasDerivAt_id (s : ℂ)))).comp_ofReal
      simpa [Function.comp] using h
    exact (hwp'.add hwm').congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hc.intervalIntegrable)
  rw [hint]; dsimp [G]; simp only [add_zero, sub_zero]; ring

theorem strip_profile_symm_and_defect_alg {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ b_s : ℝ, 1026 ≤ b_s ∧ ∀ {a b : ℝ},
      0 < a → b_s ≤ b → a * b ≤ 1 / 2 →
      let P := r01KernelPack eps heps
      (∀ t ∈ stripS a b, ∀ r : ZMod 3,
        ySol P a (-t) (-r) = -ySol P a t r ∧
        ySol' P a (-t) (-r) = ySol' P a t r ∧
        forceY P a (-t) (-r) = -forceY P a t r ∧
        forceY' P a (-t) (-r) = forceY' P a t r ∧
        defectE P a (-t) (-r) = -defectE P a t r ∧
        defectE' P a (-t) (-r) = defectE' P a t r) ∧
      (∀ (x : ℝ) (r : ZMod 3),
        (ySol P a (x : ℂ) r).im = 0 ∧
        (ySol' P a (x : ℂ) r).im = 0 ∧
        (forceY P a (x : ℂ) r).im = 0 ∧
        (forceY' P a (x : ℂ) r).im = 0 ∧
        (defectE P a (x : ℂ) r).im = 0 ∧
        (defectE' P a (x : ℂ) r).im = 0) ∧
      (∀ t ∈ stripS a b, ∀ r : ZMod 3,
        defectE' P a t r = forceY' P a t r - diffEps eps (ySol' P a) t r) ∧
      (∀ t ∈ stripS a b, ∀ l : ZMod 3, l ≠ 0 →
        mode3 (ySol P a t) l = mode3 (vSol P a (uSol P a) t) l ∧
        mode3 (ySol' P a t) l = -opK (P.K_B l) (fun w => mode3 (forceY' P a w) l) t ∧
        mode3 (defectE P a t) l =
          mode3 (forceY P a t) l - opK kernelChi_r01 (fun w => mode3 (forceY P a w) l) t ∧
        mode3 (defectE' P a t) l =
          mode3 (forceY' P a t) l - opK kernelChi_r01 (fun w => mode3 (forceY' P a w) l) t) ∧
      (∀ t ∈ stripS a b,
        mode3 (ySol P a t) 0 = fStrip a t + (uSol P a).1 t ∧
        mode3 (ySol' P a t) 0 = phiStrip a t + (uSol P a).2.1 t ∧
        mode3 (forceY P a t) 0 = forceMean P a (uSol P a) t ∧
        mode3 (defectE P a t) 0 = forceMean P a (uSol P a) t -
          ((fStrip a (t + 1) + (uSol P a).1 (t + 1)) - 2 * (fStrip a t + (uSol P a).1 t) +
            (fStrip a (t - 1) + (uSol P a).1 (t - 1))) ∧
        mode3 (defectE' P a t) 0 = mode3 (forceY' P a t) 0 -
          ((phiStrip a (t + 1) + (uSol P a).2.1 (t + 1)) - 2 * (phiStrip a t + (uSol P a).2.1 t) +
            (phiStrip a (t - 1) + (uSol P a).2.1 (t - 1)))) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_0, hb0_1026, hholo_all⟩ := strip_profile_holo_and_opB eps heps
  obtain ⟨b_p, C_p, hbp_1026, hCp1, hprof_all⟩ := strip_profile_bounds eps heps
  obtain ⟨b_u, R_u, hbu1024, hRu1, hsmall_u, hu_all⟩ := uSol_exists_and_eq P
  obtain ⟨b_v, C_v, hbv1024, _, hv_all⟩ := vSol_exists_endVal_and_symm P
  let b_s : ℝ := max (max b_0 b_p) (max b_u b_v + 2)
  refine ⟨b_s, le_trans hb0_1026 ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro a b ha hb hab
  let b1 : ℝ := b - 1
  have hb_0 : b_0 ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hb_p : b_p ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hb1_u : b_u ≤ b1 := by dsimp [b1, b_s] at hb ⊢; linarith [le_max_left b_u b_v, le_max_right (max b_0 b_p) (max b_u b_v + 2)]
  have hb1_v : b_v ≤ b1 := by dsimp [b1, b_s] at hb ⊢; linarith [le_max_right b_u b_v, le_max_right (max b_0 b_p) (max b_u b_v + 2)]
  have hb1_ge1 : 1 ≤ b1 := by linarith
  have hb_ge1 : 1 ≤ b := by linarith
  have hab1 : a * b1 ≤ 1 / 2 := by dsimp [b1]; nlinarith
  have hsmall1 : R_u * b1 ^ (-(4 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hb1_u (by norm_num)) (by linarith)).trans hsmall_u
  obtain ⟨hdiff_all, hN_bd1, _, _, hderiv_all⟩ := hholo_all ha hb_0 hab
  have hprof := hprof_all ha hb_p hab
  obtain ⟨hU_ball1, _, _, _, hu_odd1, hu_real1, _⟩ := hu_all ha hb1_u hab1
  obtain ⟨_, hv_props1⟩ := hv_all ha hb1_v hab1 (by linarith) hsmall1
  obtain ⟨_, _, hv_fix1, hv_avg1, _, hv_symm1⟩ := hv_props1 hU_ball1
  have hu_conj1 : ∀ x : ℝ, (starRingEnd ℂ) ((uSol P a).1 (x : ℂ)) = (uSol P a).1 (x : ℂ) := fun x =>
    Complex.conj_eq_iff_im.mpr (hu_real1 x).1
  obtain ⟨hv_odd1, hv_real1⟩ := hv_symm1 hu_odd1 hu_conj1
  have hstrip_sub1 : stripS a b ⊆ openStripS a b1 := fun z hz => by
    rw [mem_openStripS]; have h1 : |z.im| ≤ Real.pi / (2 * a) - b := hz; dsimp [b1]; linarith
  have hU_open1 : IsOpen (openStripS a b1) := (openStripS_props ha hab1).2.1
  have hU_sub1 : openStripS a b1 ⊆ stripS a b1 := (openStripS_props ha hab1).2.2.2.2
  -- Oddness on `stripS a b1` (hence on `openStripS a b1` and `stripS a b`)
  have hy_odd1 : ∀ t ∈ stripS a b1, ∀ r : ZMod 3, ySol P a (-t) (-r) = -ySol P a t r := fun t ht r => by
    unfold ySol; rw [fStrip_neg (stripS_im_lt ha hb1_ge1 ht), hu_odd1 t ht, hv_odd1 t ht r]; ring
  have hN_odd1 : ∀ t ∈ stripS a b1, ∀ r : ZMod 3, forceY P a (-t) (-r) = -forceY P a t r := fun t ht r => by
    obtain ⟨hoddA, _, _⟩ := ampA_ampB_symmetries ha hb1_ge1 hu_odd1 hu_conj1
    unfold forceY forcePair; rw [(hoddA t ht).1, (hoddA t ht).2, hv_odd1 t ht r]; simp only [mul_neg, neg_mul, neg_neg]; ring
  have hE_odd1 : ∀ t ∈ stripS a b1, ∀ r : ZMod 3, defectE P a (-t) (-r) = -defectE P a t r := fun t ht r => by
    have htp : t + 1 ∈ stripS a b1 := by simpa [stripS] using ht
    have htm : t - 1 ∈ stripS a b1 := by simpa [stripS] using ht
    have h1 : -t + 1 = -(t - 1) := by ring
    have h2 : -t - 1 = -(t + 1) := by ring
    have hr1 : -r + epsMod3 eps = -(r - epsMod3 eps) := by ring
    have hr2 : -r - epsMod3 eps = -(r + epsMod3 eps) := by ring
    unfold defectE diffEps
    rw [hN_odd1 t ht r, h1, h2, hr1, hr2, hy_odd1 (t - 1) htm (r - epsMod3 eps),
      hy_odd1 t ht r, hy_odd1 (t + 1) htp (r + epsMod3 eps)]; ring
  -- Reality on `ℝ`
  have hreal_mem : ∀ x : ℝ, (x : ℂ) ∈ stripS a b := fun x => by
    rw [mem_stripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha hab).1.le
  have hy_real : ∀ (x : ℝ) (r : ZMod 3), (ySol P a (x : ℂ) r).im = 0 := fun x r => by
    unfold ySol; simp only [Complex.add_im, fStrip_ofReal a x, Complex.ofReal_im, (hu_real1 x).1, hv_real1 x r, add_zero]
  have hN_real : ∀ (x : ℝ) (r : ZMod 3), (forceY P a (x : ℂ) r).im = 0 := fun x r => by
    rw [forceY_eq_neg_K_sin]
    have harg : phase3 r (fStrip a (x : ℂ) + (uSol P a).1 (x : ℂ)) + vSol P a (uSol P a) (x : ℂ) r =
        (((r.val : ℝ) * omega3 + (4 * Real.arctan (Real.exp (a * x)) - Real.pi) / 3 +
          ((uSol P a).1 (x : ℂ)).re + (vSol P a (uSol P a) (x : ℂ) r).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [phase3, fStrip_ofReal a x]; ring
      · simp [phase3, fStrip_ofReal a x, (hu_real1 x).1, hv_real1 x r]
    rw [harg, ← Complex.ofReal_sin, ← Complex.ofReal_neg, ← Complex.ofReal_mul]; exact Complex.ofReal_im _
  have hE_real : ∀ (x : ℝ) (r : ZMod 3), (defectE P a (x : ℂ) r).im = 0 := fun x r => by
    unfold defectE diffEps
    have h1 : ((x : ℂ) + 1) = ((x + 1 : ℝ) : ℂ) := by push_cast; rfl
    have h2 : ((x : ℂ) - 1) = ((x - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      hN_real x r, hy_real (x + 1) _, hy_real x r, hy_real (x - 1) _, mul_zero, zero_mul, sub_zero, add_zero]
  -- Exact derivative of `defectE`
  have hE'_eq : ∀ t ∈ stripS a b, ∀ r : ZMod 3, defectE' P a t r = forceY' P a t r - diffEps eps (ySol' P a) t r := fun t ht r => by
    have htp : t + 1 ∈ stripS a b := by simpa [stripS] using ht
    have htm : t - 1 ∈ stripS a b := by simpa [stripS] using ht
    have hd1 : HasDerivAt (fun w => ySol P a (w + 1) (r + epsMod3 eps)) (ySol' P a (t + 1) (r + epsMod3 eps)) t := by
      have h := (hderiv_all (t + 1) htp (r + epsMod3 eps)).1
      exact (h.comp t ((hasDerivAt_id' t).add_const (1 : ℂ))).congr_deriv (mul_one _)
    have hd2 : HasDerivAt (fun w => ySol P a (w - 1) (r - epsMod3 eps)) (ySol' P a (t - 1) (r - epsMod3 eps)) t := by
      have h := (hderiv_all (t - 1) htm (r - epsMod3 eps)).1
      exact (h.comp t ((hasDerivAt_id' t).sub_const (1 : ℂ))).congr_deriv (mul_one _)
    have hd_all : HasDerivAt (fun w => defectE P a w r) (forceY' P a t r - diffEps eps (ySol' P a) t r) t := by
      exact ((hderiv_all t ht r).2.1).sub (((hd1.sub (((hderiv_all t ht r).1).const_mul (2 : ℂ))).add hd2))
    exact hd_all.deriv.symm ▸ rfl
  -- Part 1: symmetries on `stripS a b`
  have hsymm : ∀ t ∈ stripS a b, ∀ r : ZMod 3,
      ySol P a (-t) (-r) = -ySol P a t r ∧ ySol' P a (-t) (-r) = ySol' P a t r ∧
      forceY P a (-t) (-r) = -forceY P a t r ∧ forceY' P a (-t) (-r) = forceY' P a t r ∧
      defectE P a (-t) (-r) = -defectE P a t r ∧ defectE' P a (-t) (-r) = defectE' P a t r := fun t ht r => by
    have hnt : -t ∈ stripS a b := by simpa [stripS] using ht
    have hdy : ySol' P a (-t) (-r) = ySol' P a t r := by
      have h1 := (hderiv_all (-t) hnt (-r)).1
      have h2 := (hderiv_all t ht r).1
      rw [← h1.deriv, ← h2.deriv]
      exact deriv_neg_eq_of_odd hU_open1 (hstrip_sub1 ht) (hstrip_sub1 hnt)
        (fun z hz => hy_odd1 z (hU_sub1 hz) r) (by rwa [h1.deriv]) (by rwa [h2.deriv])
    have hdN : forceY' P a (-t) (-r) = forceY' P a t r :=
      deriv_neg_eq_of_odd hU_open1 (hstrip_sub1 ht) (hstrip_sub1 hnt)
        (fun z hz => hN_odd1 z (hU_sub1 hz) r) (hderiv_all (-t) hnt (-r)).2.1 (hderiv_all t ht r).2.1
    have hdE : defectE' P a (-t) (-r) = defectE' P a t r :=
      deriv_neg_eq_of_odd hU_open1 (hstrip_sub1 ht) (hstrip_sub1 hnt)
        (fun z hz => hE_odd1 z (hU_sub1 hz) r) (hderiv_all (-t) hnt (-r)).2.2.1 (hderiv_all t ht r).2.2.1
    exact ⟨hy_odd1 t (hU_sub1 (hstrip_sub1 ht)) r, hdy, hN_odd1 t (hU_sub1 (hstrip_sub1 ht)) r, hdN,
      hE_odd1 t (hU_sub1 (hstrip_sub1 ht)) r, hdE⟩
  -- Part 2: reality on `ℝ`
  have hreal : ∀ (x : ℝ) (r : ZMod 3),
      (ySol P a (x : ℂ) r).im = 0 ∧ (ySol' P a (x : ℂ) r).im = 0 ∧
      (forceY P a (x : ℂ) r).im = 0 ∧ (forceY' P a (x : ℂ) r).im = 0 ∧
      (defectE P a (x : ℂ) r).im = 0 ∧ (defectE' P a (x : ℂ) r).im = 0 := fun x r =>
    ⟨hy_real x r, deriv_im_eq_zero_of_real (hderiv_all (x : ℂ) (hreal_mem x) r).1 (fun u => hy_real u r),
     hN_real x r, deriv_im_eq_zero_of_real (hderiv_all (x : ℂ) (hreal_mem x) r).2.1 (fun u => hN_real u r),
     hE_real x r, deriv_im_eq_zero_of_real (hderiv_all (x : ℂ) (hreal_mem x) r).2.2.1 (fun u => hE_real u r)⟩
  -- Helper: `mode3` of a constant function over `ZMod 3` vanishes for `l ≠ 0`
  have hmode_const : ∀ (c : ℂ) (l : ZMod 3), l ≠ 0 → mode3 (fun _ => c) l = 0 := fun c l hl => by
    revert l; refine zmod3_cases _ (fun h => absurd rfl h) (fun _ => ?_) (fun _ => ?_)
    all_goals (unfold mode3; simp only [mul_zero, mul_one, one_mul, neg_zero,
      show (-(1 : ZMod 3)) = 2 by decide, show (-(2 : ZMod 3)) = 1 by decide,
      show (2 * 2 : ZMod 3) = 1 by decide, eMode3_vals]; ring)
  -- Part 4: nonzero modes `l ≠ 0`
  have hN_cont : ∀ r, ContinuousOn (fun w => forceY P a w r) (stripS a b) := fun r =>
    ((hdiff_all r).2.2.1.continuousOn).mono hstrip_sub1
  have hN'_cont : ∀ r, ContinuousOn (fun w => forceY' P a w r) (stripS a b) := fun r => by
    have hhol : DifferentiableOn ℂ (fun w => forceY' P a w r) (openStripS a b1) :=
      ((hdiff_all r).2.2.1).deriv hU_open1
    exact hhol.continuousOn.mono hstrip_sub1
  have hN'_bd : ∀ t ∈ stripS a b, ∀ r, ‖forceY' P a t r‖ ≤ C_p := fun t ht r => by
    have hr1 : 1 ≤ rhoS a t := hb_ge1.trans (b_le_rhoS ha hab ht)
    exact (((hprof t ht r).2.2).trans (mul_le_mul (mul_le_of_le_one_right (by linarith)
      (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num))) (tailL_le_one ha.le t)
      (tailL_pos ha.le t).le (by linarith))).trans_eq (mul_one _)
  have hmode_nz : ∀ t ∈ stripS a b, ∀ l : ZMod 3, l ≠ 0 →
      mode3 (ySol P a t) l = mode3 (vSol P a (uSol P a) t) l ∧
      mode3 (ySol' P a t) l = -opK (P.K_B l) (fun w => mode3 (forceY' P a w) l) t ∧
      mode3 (defectE P a t) l = mode3 (forceY P a t) l - opK kernelChi_r01 (fun w => mode3 (forceY P a w) l) t ∧
      mode3 (defectE' P a t) l = mode3 (forceY' P a t) l - opK kernelChi_r01 (fun w => mode3 (forceY' P a w) l) t := by
    intro t ht l hl
    have hy_m : ∀ z ∈ stripS a b, mode3 (ySol P a z) l = mode3 (vSol P a (uSol P a) z) l := fun z _ => by
      have hlin : mode3 (ySol P a z) l = mode3 (fun _ => fStrip a z + (uSol P a).1 z) l +
          mode3 (vSol P a (uSol P a) z) l := by unfold ySol mode3; ring
      rw [hlin, hmode_const _ l hl, zero_add]
    have hy'_m : ∀ z ∈ stripS a b, mode3 (ySol' P a z) l = -opK (P.K_B l) (fun w => mode3 (forceY' P a w) l) z := fun z hz => by
      have hlin : mode3 (ySol' P a z) l = mode3 (fun _ => phiStrip a z + (uSol P a).2.1 z) l +
          mode3 (fun r => deriv (fun w => vSol P a (uSol P a) w r) z) l := by unfold ySol' mode3; ring
      have hv_eq : (fun r => deriv (fun w => vSol P a (uSol P a) w r) z) =
          (fun r => -opB P (forceY' P a) z r) := funext fun r => (hderiv_all z hz r).2.2.2
      rw [hlin, hmode_const _ l hl, zero_add, hv_eq]
      have hneg : mode3 (fun r => -opB P (forceY' P a) z r) l = -mode3 (opB P (forceY' P a) z) l := by unfold mode3; ring
      rw [hneg, (opB_props P (forceY' P a)).1 z l]
    have htp : t + 1 ∈ stripS a b := by simpa [stripS] using ht
    have htm : t - 1 ∈ stripS a b := by simpa [stripS] using ht
    have hv_opB : ∀ z ∈ stripS a b, mode3 (vSol P a (uSol P a) z) l = mode3 (fun r => -opB P (forceY P a) z r) l := fun z hz => by
      have hz1 : z ∈ stripS a b1 := hU_sub1 (hstrip_sub1 hz)
      have heq : vSol P a (uSol P a) z = fun r => -opB P (forceY P a) z r := funext fun r => by
        rw [hv_fix1 z hz1 r]; rfl
      rw [heq]
    have hdiff_y : mode3 (diffEps eps (ySol P a) t) l =
        opK kernelChi_r01 (fun w => mode3 (forceY P a w) l) t := by
      rw [mode3_diffEps_eq heps (ySol P a) t l, hy_m (t + 1) htp, hy_m t ht, hy_m (t - 1) htm,
        hv_opB (t + 1) htp, hv_opB t ht, hv_opB (t - 1) htm, ← mode3_diffEps_eq heps (fun w r => -opB P (forceY P a) w r) t l]
      exact mode3_diffEps_neg_opB heps (by norm_num : (0 : ℝ) ≤ 288) hN_cont
        (fun z hz r => hN_bd1 z (hU_sub1 (hstrip_sub1 hz)) r) ht hl
    have hdiff_y' : mode3 (diffEps eps (ySol' P a) t) l =
        opK kernelChi_r01 (fun w => mode3 (forceY' P a w) l) t := by
      have hmy' : ∀ z ∈ stripS a b, mode3 (ySol' P a z) l = mode3 (fun r => -opB P (forceY' P a) z r) l := fun z hz => by
        rw [hy'_m z hz]; have hneg : mode3 (fun r => -opB P (forceY' P a) z r) l = -mode3 (opB P (forceY' P a) z) l := by unfold mode3; ring
        rw [hneg, (opB_props P (forceY' P a)).1 z l]
      rw [mode3_diffEps_eq heps (ySol' P a) t l, hmy' (t + 1) htp, hmy' t ht, hmy' (t - 1) htm,
        ← mode3_diffEps_eq heps (fun w r => -opB P (forceY' P a) w r) t l]
      exact mode3_diffEps_neg_opB heps (by linarith : (0 : ℝ) ≤ C_p) hN'_cont hN'_bd ht hl
    have hE_m : mode3 (defectE P a t) l = mode3 (forceY P a t) l - mode3 (diffEps eps (ySol P a) t) l := by
      unfold defectE mode3; ring
    have hE'_m : mode3 (defectE' P a t) l = mode3 (forceY' P a t) l - mode3 (diffEps eps (ySol' P a) t) l := by
      have heq : defectE' P a t = fun r => forceY' P a t r - diffEps eps (ySol' P a) t r := funext (hE'_eq t ht)
      rw [heq]; unfold mode3; ring
    exact ⟨hy_m t ht, hy'_m t ht, by rw [hE_m, hdiff_y], by rw [hE'_m, hdiff_y']⟩
  -- Part 5: zero mode `l = 0`
  have hmode0 : ∀ t ∈ stripS a b,
      mode3 (ySol P a t) 0 = fStrip a t + (uSol P a).1 t ∧
      mode3 (ySol' P a t) 0 = phiStrip a t + (uSol P a).2.1 t ∧
      mode3 (forceY P a t) 0 = forceMean P a (uSol P a) t ∧
      mode3 (defectE P a t) 0 = forceMean P a (uSol P a) t -
        ((fStrip a (t + 1) + (uSol P a).1 (t + 1)) - 2 * (fStrip a t + (uSol P a).1 t) +
          (fStrip a (t - 1) + (uSol P a).1 (t - 1))) ∧
      mode3 (defectE' P a t) 0 = mode3 (forceY' P a t) 0 -
        ((phiStrip a (t + 1) + (uSol P a).2.1 (t + 1)) - 2 * (phiStrip a t + (uSol P a).2.1 t) +
          (phiStrip a (t - 1) + (uSol P a).2.1 (t - 1))) := by
    intro t ht
    have hy0 : ∀ z ∈ stripS a b, mode3 (ySol P a z) 0 = fStrip a z + (uSol P a).1 z := fun z hz => by
      have hv0 := hv_avg1 z (hU_sub1 (hstrip_sub1 hz))
      unfold avg3 at hv0
      unfold ySol mode3; simp only [zero_mul, neg_zero, eMode3_vals, one_mul]
      linear_combination hv0
    have hy'0 : ∀ z ∈ stripS a b, mode3 (ySol' P a z) 0 = phiStrip a z + (uSol P a).2.1 z := fun z hz => by
      have hv'0 : avg3 (fun r => deriv (fun w => vSol P a (uSol P a) w r) z) = 0 := by
        have heq : (fun r => deriv (fun w => vSol P a (uSol P a) w r) z) =
            (fun r => -opB P (forceY' P a) z r) := funext fun r => (hderiv_all z hz r).2.2.2
        rw [heq]; unfold avg3
        have hm0 : mode3 (opB P (forceY' P a) z) 0 = 0 := by
          rw [(opB_props P (forceY' P a)).1 z 0]; simp [opK, P.K_B_zero]
        unfold mode3 at hm0; simp only [zero_mul, neg_zero, eMode3_vals, one_mul] at hm0
        linear_combination -hm0
      unfold avg3 at hv'0
      unfold ySol' mode3; simp only [zero_mul, neg_zero, eMode3_vals, one_mul]
      linear_combination hv'0
    have hN0 : mode3 (forceY P a t) 0 = forceMean P a (uSol P a) t := by
      unfold forceY forceMean mode3 avg3; simp only [zero_mul, neg_zero, eMode3_vals, one_mul]
    have htp : t + 1 ∈ stripS a b := by simpa [stripS] using ht
    have htm : t - 1 ∈ stripS a b := by simpa [stripS] using ht
    have hE0 : mode3 (defectE P a t) 0 = forceMean P a (uSol P a) t -
        ((fStrip a (t + 1) + (uSol P a).1 (t + 1)) - 2 * (fStrip a t + (uSol P a).1 t) +
          (fStrip a (t - 1) + (uSol P a).1 (t - 1))) := by
      have h1 : mode3 (defectE P a t) 0 = mode3 (forceY P a t) 0 - mode3 (diffEps eps (ySol P a) t) 0 := by
        unfold defectE mode3; ring
      rw [h1, hN0, mode3_diffEps_eq heps (ySol P a) t 0]
      simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, inv_one]
      rw [hy0 (t + 1) htp, hy0 t ht, hy0 (t - 1) htm]
    have hE'0 : mode3 (defectE' P a t) 0 = mode3 (forceY' P a t) 0 -
        ((phiStrip a (t + 1) + (uSol P a).2.1 (t + 1)) - 2 * (phiStrip a t + (uSol P a).2.1 t) +
          (phiStrip a (t - 1) + (uSol P a).2.1 (t - 1))) := by
      have heq : defectE' P a t = fun r => forceY' P a t r - diffEps eps (ySol' P a) t r := funext (hE'_eq t ht)
      have h1 : mode3 (defectE' P a t) 0 = mode3 (forceY' P a t) 0 - mode3 (diffEps eps (ySol' P a) t) 0 := by
        rw [heq]; unfold mode3; ring
      rw [h1, mode3_diffEps_eq heps (ySol' P a) t 0]
      simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, inv_one]
      rw [hy'0 (t + 1) htp, hy'0 t ht, hy'0 (t - 1) htm]
    exact ⟨hy0 t ht, hy'0 t ht, hN0, hE0, hE'0⟩
  exact ⟨hsymm, hreal, hE'_eq, hmode_nz, hmode0⟩

theorem strip_forceMean_bounds {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ b_f C_f : ℝ, 1026 ≤ b_f ∧ 1 ≤ C_f ∧ ∀ {a b : ℝ},
      0 < a → b_f ≤ b → a * b ≤ 1 / 2 →
      let P := r01KernelPack eps heps
      ∀ t ∈ stripS a b,
        ‖forceMean P a (uSol P a) t‖ ≤ C_f * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t ∧
        ‖opM P (forceMean P a (uSol P a)) t‖ ≤ C_f * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := by
  let P := r01KernelPack eps heps
  obtain ⟨b_u, R_u, hbu1024, hRu1, hsmall_u, hu_all⟩ := uSol_exists_and_eq P
  obtain ⟨b_fm, C_fm0, hbfm1024, hCfm0, hfm_all⟩ := forceMean_sub_cubicMain_starVal P
  obtain ⟨C_KM, hCKM_nn, hCKM_bd⟩ := conv_strip_star_bound P.rapid_M (by norm_num : (0 : ℝ) ≤ 2)
  have hCamp_nn : 0 ≤ C_amp := by unfold C_amp; positivity
  let C_3 : ℝ := (1 / 6 : ℝ) * (2 * (2 * C_amp * C_amp) * C_amp + 2 * (2 * C_amp * C_amp) * C_amp)
  have hC3_nn : 0 ≤ C_3 := by positivity
  let C_fm : ℝ := 256 * C_3 + C_fm0
  let C_f : ℝ := max 1 (max C_fm (C_KM * C_fm))
  let b_f : ℝ := max 1026 (max b_u b_fm)
  refine ⟨b_f, C_f, le_max_left _ _, le_max_left _ _, ?_⟩
  intro a b ha hb hab
  have hb_u : b_u ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb_fm : b_fm ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hb_ge1 : 1 ≤ b := by linarith [le_max_left (1026 : ℝ) (max b_u b_fm)]
  have ha1 : a ≤ 1 := (a_rpow_small_of_b_ge_1024 ha (by linarith) hab).1
  have hsmall_b : R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hb_u (by norm_num)) (by linarith)).trans hsmall_u
  obtain ⟨hU_ball, _, _, _, _, _, _⟩ := hu_all ha hb_u hab
  have hfm_spec := hfm_all ha hb_fm hab (by linarith) hsmall_b
  have hcm_bd : ∀ t ∈ stripS a b, ‖cubicMain a (uSol P a) t‖ ≤ (256 * C_3) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := by
    obtain ⟨hA, hB⟩ := ampA_ampB_jet2 ha hb_ge1 hab (by linarith) hsmall_b
    have hA2 := hA.toEndVal.mul ha hb_ge1 hab hA.toEndVal
    have hB2 := hB.toEndVal.mul ha hb_ge1 hab hB.toEndVal
    rw [show (2 : ℝ) / 3 + 2 / 3 = 4 / 3 by norm_num] at hA2 hB2
    have hA3 := hA2.mul ha hb_ge1 hab hA.toEndVal
    have hB3 := hB2.mul ha hb_ge1 hab hB.toEndVal
    rw [show (4 : ℝ) / 3 + 2 / 3 = 2 by norm_num] at hA3 hB3
    have hcub := (hA3.sub hB3).const_mul (Complex.I / 6)
    rw [norm_div, Complex.norm_I, show ‖(6 : ℂ)‖ = 6 by norm_num] at hcub
    have heq_cm : ∀ t, (Complex.I / 6) * (ampA a (uSol P a) t * ampA a (uSol P a) t * ampA a (uSol P a) t -
        ampB a (uSol P a) t * ampB a (uSol P a) t * ampB a (uSol P a) t) = cubicMain a (uSol P a) t := fun t => by
      rw [cubicMain_eq_amp ha (uSol P a) t]; ring
    have hz_end := cubicMain_end_zero a
    intro t ht
    have hr_pos := rhoS_pos ha hb_ge1 hab ht
    by_cases hp : 1 ≤ a * t.re
    · have h1 := hcub.tail_p hU_ball t ht hp
      rw [heq_cm, show (Complex.I / 6) * (endExp 1 a * endExp 1 a * endExp 1 a - endExp (-1) a * endExp (-1) a * endExp (-1) a) = 0 by
        rw [show endExp 1 a * endExp 1 a * endExp 1 a = (endExp 1 a) ^ 3 by ring,
          show endExp (-1) a * endExp (-1) a * endExp (-1) a = (endExp (-1) a) ^ 3 by ring]; exact hz_end.1, sub_zero] at h1
      have hrho_eq : a ^ (2 : ℝ) = (rhoS a t) ^ (-(2 : ℝ)) := by
        have hpos_re : 0 < t.re := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hp) ha.le
        rw [rhoS_eq_one_div_of_ge_one ha hb_ge1 ht (by rw [abs_of_pos hpos_re]; exact hp),
          one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
      rw [hrho_eq] at h1
      change ‖cubicMain a (uSol P a) t‖ ≤ C_3 * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr_pos.le _)) (tailL_pos ha.le t).le)
    · by_cases hn : 1 ≤ -a * t.re
      · have h1 := hcub.tail_n hU_ball t ht hn
        rw [heq_cm, show (Complex.I / 6) * (endExp (-1) a * endExp (-1) a * endExp (-1) a - endExp 1 a * endExp 1 a * endExp 1 a) = 0 by
          rw [show endExp 1 a * endExp 1 a * endExp 1 a = (endExp 1 a) ^ 3 by ring,
            show endExp (-1) a * endExp (-1) a * endExp (-1) a = (endExp (-1) a) ^ 3 by ring]; exact hz_end.2, sub_zero] at h1
        have hrho_eq : a ^ (2 : ℝ) = (rhoS a t) ^ (-(2 : ℝ)) := by
          have hneg_re : t.re < 0 := by nlinarith
          rw [rhoS_eq_one_div_of_ge_one ha hb_ge1 ht (by rw [abs_of_neg hneg_re]; linarith),
            one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
        rw [hrho_eq] at h1
        change ‖cubicMain a (uSol P a) t‖ ≤ C_3 * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr_pos.le _)) (tailL_pos ha.le t).le)
      · push Not at hp hn
        have htl : (1 / 256 : ℝ) ≤ tailL a t := by
          unfold tailL
          have hle : 1 + a * |t.re| ≤ 2 := by rcases abs_cases t.re with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> linarith
          rw [show (1 / 256 : ℝ) = (2 ^ 8)⁻¹ by norm_num]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle 8)
        have hv := hcub.val hU_ball t ht; rw [heq_cm] at hv
        change ‖cubicMain a (uSol P a) t‖ ≤ C_3 * (rhoS a t) ^ (-(2 : ℝ)) at hv
        calc ‖cubicMain a (uSol P a) t‖ ≤ C_3 * (rhoS a t) ^ (-(2 : ℝ)) := hv
          _ = (256 * C_3) * (rhoS a t) ^ (-(2 : ℝ)) * (1 / 256) := by ring
          _ ≤ (256 * C_3) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t :=
              mul_le_mul_of_nonneg_left htl (mul_nonneg (by positivity) (Real.rpow_nonneg hr_pos.le _))
  have hfm_bd : ∀ t ∈ stripS a b, ‖forceMean P a (uSol P a) t‖ ≤ C_fm * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := fun t ht => by
    have hr1 : 1 ≤ rhoS a t := hb_ge1.trans (b_le_rhoS ha hab ht)
    have hrem : ‖forceMean P a (uSol P a) t - cubicMain a (uSol P a) t‖ ≤ C_fm0 * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t :=
      (hfm_spec.val hU_ball t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : -((10 : ℝ) / 3) ≤ -(2 : ℝ))) (by linarith)) (tailL_pos ha.le t).le)
    rw [show forceMean P a (uSol P a) t = cubicMain a (uSol P a) t + (forceMean P a (uSol P a) t - cubicMain a (uSol P a) t) by ring]
    exact (norm_add_le _ _).trans (by dsimp [C_fm]; linarith [hcm_bd t ht, hrem])
  dsimp only; intro t ht
  have hr2_nn := Real.rpow_nonneg (rhoS_pos ha hb_ge1 hab ht).le (-(2 : ℝ))
  have htl_nn := (tailL_pos ha.le t).le
  exact ⟨(hfm_bd t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hr2_nn) htl_nn),
    (hCKM_bd ha ha1 hb_ge1 hab (by dsimp [C_fm]; positivity) ht hfm_bd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hr2_nn) htl_nn)⟩

theorem strip_defect_bounds {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ b_d C_d : ℝ, 1026 ≤ b_d ∧ 1 ≤ C_d ∧ ∀ {a b : ℝ},
      0 < a → b_d ≤ b → a * b ≤ 1 / 2 →
      let P := r01KernelPack eps heps
      ∀ t ∈ stripS a b, ∀ r : ZMod 3,
        ‖forceMean P a (uSol P a) t‖ ≤ C_d * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t ∧
        ‖opM P (forceMean P a (uSol P a)) t‖ ≤ C_d * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t ∧
        ‖defectE P a t r‖ ≤ C_d * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t ∧
        ‖defectE' P a t r‖ ≤ C_d * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by
  let P := r01KernelPack eps heps
  obtain ⟨b_s, hbs_1026, hsymm_all⟩ := strip_profile_symm_and_defect_alg heps
  obtain ⟨b_0, hb0_1026, hholo_all⟩ := strip_profile_holo_and_opB eps heps
  obtain ⟨b_p, C_p, hbp_1026, hCp1, hprof_all⟩ := strip_profile_bounds eps heps
  obtain ⟨b_f, C_f, hbf_1026, hCf1, hfm_all⟩ := strip_forceMean_bounds heps
  obtain ⟨b_u, _, hbu1024, _, _, hu_all⟩ := uSol_exists_and_eq P
  obtain ⟨C_K1, hCK1_nn, hCK1_bd⟩ := conv_strip_taylor1_bound rapidKernel_kernelChi_r01 (by norm_num : (0 : ℝ) ≤ 2 / 3)
  obtain ⟨C_Ks, hCKs_nn, hCKs_bd⟩ := conv_strip_star_bound rapidKernel_kernelChi_r01 (by norm_num : (0 : ℝ) ≤ 5 / 3)
  let C_d0 : ℝ := C_f + 2 * (2 ^ (10 : ℕ) * C_f)
  let C_d0' : ℝ := C_p + 2 * (2 ^ (10 : ℕ) * C_f)
  let C_dnz : ℝ := C_K1 * C_p
  let C_dnz' : ℝ := (1 + C_Ks) * C_p
  let C_d : ℝ := max C_f (max (C_d0 + 2 * C_dnz) (C_d0' + 2 * C_dnz'))
  let b_d : ℝ := max (max b_s (max b_0 b_p)) (max b_f (b_u + 2))
  refine ⟨b_d, C_d, le_trans hbs_1026 ((le_max_left _ _).trans (le_max_left _ _)), hCf1.trans (le_max_left _ _), ?_⟩
  intro a b ha hb hab
  let b1 : ℝ := b - 1
  have hb_s : b_s ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hb_0 : b_0 ≤ b := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hb
  have hb_p : b_p ≤ b := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hb
  have hb_f : b_f ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb1_u : b_u ≤ b1 := by dsimp [b1, b_d] at hb ⊢; linarith [le_max_right b_f (b_u + 2), le_max_right (max b_s (max b_0 b_p)) (max b_f (b_u + 2))]
  have hb_ge1 : 1 ≤ b := by linarith
  have hab1 : a * b1 ≤ 1 / 2 := by dsimp [b1]; nlinarith
  have ha1 : a ≤ 1 := (a_rpow_small_of_b_ge_1024 ha (by linarith) hab).1
  obtain ⟨_, _, _, hmode_nz, hmode0⟩ := hsymm_all ha hb_s hab
  obtain ⟨hdiff_all, hN_bd1, _, _, hderiv_all⟩ := hholo_all ha hb_0 hab
  have hprof := hprof_all ha hb_p hab
  have hfm_both := hfm_all ha hb_f hab
  obtain ⟨_, _, _, _, _, _, hu_deriv1⟩ := hu_all ha hb1_u hab1
  have hstrip_sub1 : stripS a b ⊆ openStripS a b1 := fun z hz => by
    rw [mem_openStripS]; have h1 : |z.im| ≤ Real.pi / (2 * a) - b := hz; dsimp [b1]; linarith
  have hshift_w2 : ∀ t ∈ stripS a b, ∀ s ∈ uIcc (0 : ℝ) 1,
      ‖opM P (forceMean P a (uSol P a)) (t + (s : ℂ))‖ ≤ (2 ^ (10 : ℕ) * C_f) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t ∧
      ‖opM P (forceMean P a (uSol P a)) (t - (s : ℂ))‖ ≤ (2 ^ (10 : ℕ) * C_f) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := by
    have hstep : ∀ t ∈ stripS a b, ∀ τ : ℝ, |τ| ≤ 1 →
        ‖opM P (forceMean P a (uSol P a)) (t - (τ : ℂ))‖ ≤ (2 ^ (10 : ℕ) * C_f) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := fun t ht τ hτ => by
      have htτ := sub_real_mem_stripS ht τ
      have hr_pos := rhoS_pos ha hb_ge1 hab ht
      have hrho : (rhoS a (t - (τ : ℂ))) ^ (-(2 : ℝ)) ≤ 2 ^ (2 : ℕ) * (rhoS a t) ^ (-(2 : ℝ)) := by
        have h1 : rhoS a t / 2 ≤ rhoS a (t - (τ : ℂ)) :=
          (div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr ((rhoS_translate_le ha hb_ge1 ht τ).trans
            (mul_le_mul_of_nonneg_right (by linarith) (rhoS_pos ha hb_ge1 hab htτ).le))
        have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (by norm_num)) h1 (by norm_num : -(2 : ℝ) ≤ 0)
        rw [Real.div_rpow hr_pos.le (by norm_num), div_eq_mul_inv, show ((2 : ℝ) ^ (-(2 : ℝ)))⁻¹ = 2 ^ (2 : ℕ) by norm_num, mul_comm] at h2
        exact h2
      have htl : tailL a (t - (τ : ℂ)) ≤ 2 ^ (8 : ℕ) * tailL a t :=
        (tailL_translate_le ha.le ha1 t τ).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 8) (tailL_pos ha.le t).le)
      exact (hfm_both _ htτ).2.trans (by
        calc C_f * (rhoS a (t - (τ : ℂ))) ^ (-(2 : ℝ)) * tailL a (t - (τ : ℂ))
            ≤ C_f * (2 ^ (2 : ℕ) * (rhoS a t) ^ (-(2 : ℝ))) * (2 ^ (8 : ℕ) * tailL a t) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrho (by linarith)) htl (tailL_pos ha.le _).le (by positivity)
          _ = (2 ^ (10 : ℕ) * C_f) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := by ring)
    intro t ht s hs
    have hs_abs : |s| ≤ 1 := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs; rw [abs_of_nonneg hs.1]; exact hs.2
    exact ⟨by simpa [sub_neg_eq_add] using hstep t ht (-s) (by simpa using hs_abs), hstep t ht s hs_abs⟩
  have hw_c : ContinuousOn (opM P (forceMean P a (uSol P a))) (stripS a b) := by
    have hhol : DifferentiableOn ℂ (fun z => phiStrip a z + (uSol P a).2.1 z) (openStripS a b1) :=
      fun z hz => ((hu_deriv1 z hz).2.differentiableAt).differentiableWithinAt
    have heq : EqOn (opM P (forceMean P a (uSol P a))) (deriv (fun z => phiStrip a z + (uSol P a).2.1 z)) (openStripS a b1) :=
      fun z hz => ((hu_deriv1 z hz).2.deriv).symm
    exact ((hhol.deriv (openStripS_props ha hab1).2.1).continuousOn.congr heq).mono hstrip_sub1
  have hKn : Integrable (fun τ : ℝ => ‖kernelChi_r01 τ‖) volume := by
    simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow rapidKernel_kernelChi_r01 le_rfl
  have hK_int : Integrable kernelChi_r01 volume :=
    hKn.mono' rapidKernel_kernelChi_r01.1.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl)
  dsimp only; intro t ht r
  have hr_pos := rhoS_pos ha hb_ge1 hab ht
  have hr1 : 1 ≤ rhoS a t := hb_ge1.trans (b_le_rhoS ha hab ht)
  have hr_le : (rhoS a t) ^ (-(2 : ℝ)) ≤ (rhoS a t) ^ (-((5 : ℝ) / 3)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have htl_nn : 0 ≤ tailL a t := (tailL_pos ha.le t).le
  have hE0_bd : ‖mode3 (defectE P a t) 0‖ ≤ C_d0 * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by
    rw [(hmode0 t ht).2.2.2.1]
    rw [second_diff_eq_integral (w := fun z => fStrip a z + (uSol P a).1 z)
      (w' := fun z => phiStrip a z + (uSol P a).2.1 z) (w'' := opM P (forceMean P a (uSol P a))) (t := t)
      (fun s _ => ⟨(hu_deriv1 _ (hstrip_sub1 (by simpa [stripS] using ht))).1,
        (hu_deriv1 _ (hstrip_sub1 (by simpa [stripS] using ht))).1⟩)
      (fun s _ => ⟨(hu_deriv1 _ (hstrip_sub1 (by simpa [stripS] using ht))).2,
        (hu_deriv1 _ (hstrip_sub1 (by simpa [stripS] using ht))).2⟩)
      (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).mul
        ((hw_c.comp (continuous_const.add Complex.continuous_ofReal).continuousOn fun s _ => by simpa [stripS] using ht).add
         (hw_c.comp (continuous_const.sub Complex.continuous_ofReal).continuousOn fun s _ => by simpa [stripS] using ht)))]
    have hint_bd : ‖∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) *
        (opM P (forceMean P a (uSol P a)) (t + (s : ℂ)) + opM P (forceMean P a (uSol P a)) (t - (s : ℂ)))‖ ≤
        2 * (2 ^ (10 : ℕ) * C_f) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun s : ℝ => ((1 - s : ℝ) : ℂ) *
          (opM P (forceMean P a (uSol P a)) (t + (s : ℂ)) + opM P (forceMean P a (uSol P a)) (t - (s : ℂ))))
        (C := 2 * (2 ^ (10 : ℕ) * C_f) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t) fun s hs => by
        have hs' : s ∈ uIcc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs)
        have h1s : ‖((1 - s : ℝ) : ℂ)‖ ≤ 1 := by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs'
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hs'.2])]; linarith [hs'.1]
        have h2s := hshift_w2 t ht s hs'
        rw [norm_mul]
        exact (mul_le_mul h1s (norm_add_le _ _) (norm_nonneg _) zero_le_one).trans (by linarith [h2s.1, h2s.2])
      simpa using hle
    exact ((norm_sub_le _ _).trans (by dsimp [C_d0]; linarith [(hfm_both t ht).1, hint_bd])).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by dsimp [C_d0]; linarith)) htl_nn)
  have hE'0_bd : ‖mode3 (defectE' P a t) 0‖ ≤ C_d0' * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by
    rw [(hmode0 t ht).2.2.2.2]
    rw [second_diff_deriv_eq_integral (w' := fun z => phiStrip a z + (uSol P a).2.1 z)
      (w'' := opM P (forceMean P a (uSol P a))) (t := t)
      (fun s _ => ⟨(hu_deriv1 _ (hstrip_sub1 (by simpa [stripS] using ht))).2,
        (hu_deriv1 _ (hstrip_sub1 (by simpa [stripS] using ht))).2⟩)
      ((hw_c.comp (continuous_const.add Complex.continuous_ofReal).continuousOn fun s _ => by simpa [stripS] using ht).sub
       (hw_c.comp (continuous_const.sub Complex.continuous_ofReal).continuousOn fun s _ => by simpa [stripS] using ht))]
    have hint_bd : ‖∫ s in (0 : ℝ)..1,
        (opM P (forceMean P a (uSol P a)) (t + (s : ℂ)) - opM P (forceMean P a (uSol P a)) (t - (s : ℂ)))‖ ≤
        2 * (2 ^ (10 : ℕ) * C_f) * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun s : ℝ => opM P (forceMean P a (uSol P a)) (t + (s : ℂ)) - opM P (forceMean P a (uSol P a)) (t - (s : ℂ)))
        (C := 2 * (2 ^ (10 : ℕ) * C_f) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t) fun s hs => by
        have hs' : s ∈ uIcc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs)
        have h2s := hshift_w2 t ht s hs'
        exact (norm_sub_le _ _).trans (by linarith [h2s.1, h2s.2])
      exact (by simpa using hle : _ ≤ 2 * (2 ^ (10 : ℕ) * C_f) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by positivity)) htl_nn)
    have hmN'0 : ‖mode3 (forceY' P a t) 0‖ ≤ C_p * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t :=
      ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 0).trans
        ((pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCp1 (Real.rpow_nonneg hr_pos.le _)) htl_nn)).mpr
          fun s => (hprof t ht s).2.2)
    exact (norm_sub_le _ _).trans (by dsimp [C_d0']; linarith [hmN'0, hint_bd])
  have hEnz_bd : ∀ l : ZMod 3, l ≠ 0 →
      ‖mode3 (defectE P a t) l‖ ≤ C_dnz * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t ∧
      ‖mode3 (defectE' P a t) l‖ ≤ C_dnz' * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := fun l hl => by
    have hmN' : ∀ u ∈ stripS a b, ‖mode3 (forceY' P a u) l‖ ≤ C_p * (rhoS a u) ^ (-((5 : ℝ) / 3)) * tailL a u := fun u hu =>
      ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
        ((pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCp1 (Real.rpow_nonneg (rhoS_pos ha hb_ge1 hab hu).le _))
          (tailL_pos ha.le u).le)).mpr fun s => (hprof u hu s).2.2)
    have h1 : ‖mode3 (defectE P a t) l‖ ≤ C_dnz * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by
      rw [(hmode_nz t ht l hl).2.2.1]
      have hint1 : Integrable (fun τ : ℝ => kernelChi_r01 τ * mode3 (forceY P a (t - (τ : ℂ))) l) volume := by
        have hcr : ∀ s, Continuous (fun τ : ℝ => forceY P a (t - (τ : ℂ)) s) := fun s =>
          ((hdiff_all s).2.2.1.continuousOn).comp_continuous (continuous_const.sub Complex.continuous_ofReal)
            fun τ => hstrip_sub1 (sub_real_mem_stripS ht τ)
        have hmeas : AEStronglyMeasurable (fun τ : ℝ => kernelChi_r01 τ * mode3 (forceY P a (t - (τ : ℂ))) l) volume := by
          unfold mode3
          exact (rapidKernel_kernelChi_r01.1.mul (((((continuous_const.mul (hcr 0)).add (continuous_const.mul (hcr 1))).add
            (continuous_const.mul (hcr 2))).div_const (3 : ℂ)))).aestronglyMeasurable
        refine (hKn.const_mul (288 : ℝ)).mono' hmeas (Eventually.of_forall fun τ => ?_)
        have hmb : ‖mode3 (forceY P a (t - (τ : ℂ))) l‖ ≤ 288 :=
          ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
            ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun s =>
              hN_bd1 _ ((openStripS_props ha hab1).2.2.2.2 (hstrip_sub1 (sub_real_mem_stripS ht τ))) s)
        rw [norm_mul, mul_comm (288 : ℝ)]; exact mul_le_mul_of_nonneg_left hmb (norm_nonneg _)
      have hsub : (∫ τ : ℝ, kernelChi_r01 τ * (mode3 (forceY P a (t - (τ : ℂ))) l - mode3 (forceY P a t) l)) =
          opK kernelChi_r01 (fun w => mode3 (forceY P a w) l) t - mode3 (forceY P a t) l := by
        unfold opK
        rw [show (fun τ : ℝ => kernelChi_r01 τ * (mode3 (forceY P a (t - (τ : ℂ))) l - mode3 (forceY P a t) l)) =
            (fun τ : ℝ => kernelChi_r01 τ * mode3 (forceY P a (t - (τ : ℂ))) l - kernelChi_r01 τ * mode3 (forceY P a t) l) by
            ext τ; ring,
          integral_sub hint1 (hK_int.mul_const _), integral_mul_const, integral_kernelChi_r01, one_mul]
      rw [show mode3 (forceY P a t) l - opK kernelChi_r01 (fun w => mode3 (forceY P a w) l) t =
          -(∫ τ : ℝ, kernelChi_r01 τ * (mode3 (forceY P a (t - (τ : ℂ))) l - mode3 (forceY P a t) l)) by rw [hsub]; ring, norm_neg]
      have hd_m : ∀ σ : ℝ, HasDerivAt (fun x : ℝ => mode3 (forceY P a (t - (x : ℂ))) l)
          (-mode3 (forceY' P a (t - (σ : ℂ))) l) σ := fun σ => by
        have hcr : ∀ s, HasDerivAt (fun x : ℝ => forceY P a (t - (x : ℂ)) s) (-forceY' P a (t - (σ : ℂ)) s) σ := fun s => by
          have h := ((hderiv_all _ (sub_real_mem_stripS ht σ) s).2.1.comp (σ : ℂ)
            ((hasDerivAt_const (σ : ℂ) t).sub (hasDerivAt_id (σ : ℂ)))).comp_ofReal
          simpa [Function.comp] using h
        unfold mode3
        exact (((((hcr 0).const_mul _).add ((hcr 1).const_mul _)).add ((hcr 2).const_mul _)).div_const (3 : ℂ)).congr_deriv (by ring)
      simpa [show ((2 : ℝ) / 3 + 1) = (5 : ℝ) / 3 by norm_num, C_dnz] using
        hCK1_bd (g := fun w => mode3 (forceY P a w) l) ha ha1 hb_ge1 hab hCp1 ht hd_m
          (by simpa [show ((2 : ℝ) / 3 + 1) = (5 : ℝ) / 3 by norm_num] using hmN')
    have h2 : ‖mode3 (defectE' P a t) l‖ ≤ C_dnz' * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by
      rw [(hmode_nz t ht l hl).2.2.2]
      exact (norm_sub_le _ _).trans (by dsimp [C_dnz']; unfold opK; linarith [hmN' t ht, hCKs_bd ha ha1 hb_ge1 hab hCp1 ht hmN'])
    exact ⟨h1, h2⟩
  have hrecon : ∀ (v : ZMod 3 → ℂ) (B0 Bnz : ℝ),
      ‖mode3 v 0‖ ≤ B0 → ‖mode3 v 1‖ ≤ Bnz → ‖mode3 v 2‖ ≤ Bnz → ‖v r‖ ≤ B0 + 2 * Bnz := fun v B0 Bnz h0 h1 h2 => by
    rw [← congrFun (mode3_synth3_identities eps v 0).2.1 r]; unfold synth3
    calc ‖eMode3 (0 * r) * mode3 v 0 + eMode3 (1 * r) * mode3 v 1 + eMode3 (2 * r) * mode3 v 2‖
        ≤ ‖eMode3 (0 * r) * mode3 v 0‖ + ‖eMode3 (1 * r) * mode3 v 1‖ + ‖eMode3 (2 * r) * mode3 v 2‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖mode3 v 0‖ + ‖mode3 v 1‖ + ‖mode3 v 2‖ := by simp only [norm_mul, norm_eMode3, one_mul]
      _ ≤ B0 + 2 * Bnz := by linarith
  have hE_bd : ‖defectE P a t r‖ ≤ (C_d0 + 2 * C_dnz) * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by
    have h := hrecon (defectE P a t) _ _ hE0_bd (hEnz_bd 1 (by decide)).1 (hEnz_bd 2 (by decide)).1; linarith
  have hE'_bd : ‖defectE' P a t r‖ ≤ (C_d0' + 2 * C_dnz') * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := by
    have h := hrecon (defectE' P a t) _ _ hE'0_bd (hEnz_bd 1 (by decide)).2 (hEnz_bd 2 (by decide)).2; linarith
  have hr2_nn : 0 ≤ (rhoS a t) ^ (-(2 : ℝ)) := Real.rpow_nonneg hr_pos.le _
  have hr53_nn : 0 ≤ (rhoS a t) ^ (-((5 : ℝ) / 3)) := Real.rpow_nonneg hr_pos.le _
  exact ⟨(hfm_both t ht).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hr2_nn) htl_nn),
    (hfm_both t ht).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hr2_nn) htl_nn),
    hE_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hr53_nn) htl_nn),
    hE'_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hr53_nn) htl_nn)⟩

end R01
end Splitting
end SmallParameterStandardMap
