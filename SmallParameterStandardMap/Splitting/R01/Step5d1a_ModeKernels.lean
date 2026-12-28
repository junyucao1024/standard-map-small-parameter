module

public import SmallParameterStandardMap.Splitting.R01.Step4_FrozenPeriodic
public import SmallParameterStandardMap.Splitting.R01.Step5a_SeparatrixODE

@[expose] public section

/-!
# `R01` Stage 5d (Part 1a): `ZMod 3` Mode Operators, `forcePair` Cubic Mean, and `ModifiedKernelPack`

1. `ZMod 3` Fourier characters `eMode3`, mode projections `mode3` & synthesis `synth3`, mode
   representations of `projP` and `skewQ eps`, exponential-pair nonlinearity `forcePair`, exact
   degree 1–4 polynomial mean cancellations over `ℂ`, and `Complex.exp` Taylor bounds.
2. Abstract `ModifiedKernelPack eps` encapsulating the rapid-decay kernels `K_B` and `K_M`,
   their symmetries and 0th/1st moments, and convolution operators `opK`, `opB`, `opM`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology

/-! ## 1. `ZMod 3` Fourier modes, `forcePair` cubic mean cancellation, and `Complex.exp` Taylor -/

noncomputable def eMode3 (k : ZMod 3) : ℂ :=
  Complex.exp (Complex.I * ((k.val : ℝ) : ℂ) * (omega3 : ℂ))

lemma eMode3_vals :
    let rt3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
    eMode3 0 = 1 ∧
    eMode3 1 = -(1 / 2 : ℂ) + (rt3 / 2) * Complex.I ∧
    eMode3 2 = -(1 / 2 : ℂ) - (rt3 / 2) * Complex.I := by
  intro rt3
  obtain ⟨hs0, hc0, hs1, hc1, hs2, hc2⟩ := sin_cos_phase3 0
  simp only [Complex.sin_zero, Complex.cos_zero, mul_zero, mul_one, zero_add, sub_zero]
    at hs0 hc0 hs1 hc1 hs2 hc2
  have hexp : ∀ r : ZMod 3, eMode3 r = Complex.cos (phase3 r 0) + Complex.sin (phase3 r 0) * Complex.I := by
    intro r; unfold eMode3 phase3
    rw [add_zero, show Complex.I * ((r.val : ℝ) : ℂ) * (omega3 : ℂ) =
      (((r.val : ℝ) * omega3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  refine ⟨?_, ?_, ?_⟩
  · rw [hexp 0, hc0, hs0]; ring
  · rw [hexp 1, hc1, hs1]
  · rw [hexp 2, hc2, hs2]; dsimp [rt3]; ring

lemma norm_eMode3 (k : ZMod 3) : ‖eMode3 k‖ = 1 := by
  unfold eMode3
  rw [show Complex.I * ((k.val : ℝ) : ℂ) * (omega3 : ℂ) =
    (((k.val : ℝ) * omega3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma conj_eMode3 (k : ZMod 3) : starRingEnd ℂ (eMode3 k) = eMode3 (-k) := by
  obtain ⟨e0, e1, e2⟩ := eMode3_vals
  revert k; refine zmod3_cases _ ?_ ?_ ?_
  · rw [show (-0 : ZMod 3) = 0 by decide, e0, map_one]
  · rw [show (-1 : ZMod 3) = 2 by decide, e1, e2]
    simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat, sub_eq_add_neg]
  · rw [show (-2 : ZMod 3) = 1 by decide, e2, e1]
    simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]

lemma eMode3_neg_eq_exp_neg (r : ZMod 3) :
    eMode3 (-r) = Complex.exp (-Complex.I * ((r.val : ℝ) : ℂ) * (omega3 : ℂ)) := by
  rw [← conj_eMode3 r]; unfold eMode3
  rw [← Complex.exp_conj]; congr 1
  simp [Complex.conj_I, Complex.conj_ofReal]

noncomputable def mode3 (u : ZMod 3 → ℂ) (l : ZMod 3) : ℂ :=
  (eMode3 (-(l * 0)) * u 0 + eMode3 (-(l * 1)) * u 1 + eMode3 (-(l * 2)) * u 2) / 3

noncomputable def synth3 (c : ZMod 3 → ℂ) (r : ZMod 3) : ℂ :=
  eMode3 (0 * r) * c 0 + eMode3 (1 * r) * c 1 + eMode3 (2 * r) * c 2

noncomputable def pCoeff (l : ZMod 3) : ℂ := if l = 0 then 0 else (1 / 3 : ℂ)

noncomputable def qCoeff (eps : ℝ) (l : ZMod 3) : ℂ :=
  if l = 0 then 0
  else if l = 1 then (Complex.I * (eps : ℂ)) / (3 * ((Real.sqrt 3 : ℝ) : ℂ))
  else -(Complex.I * (eps : ℂ)) / (3 * ((Real.sqrt 3 : ℝ) : ℂ))

lemma mode3_synth3_identities (eps : ℝ) (u c : ZMod 3 → ℂ) :
    mode3 u 0 = avg3 u ∧
    synth3 (mode3 u) = u ∧
    mode3 (synth3 c) = c ∧
    synth3 (fun l => pCoeff l * mode3 u l) = projP u ∧
    synth3 (fun l => qCoeff eps l * mode3 u l) = skewQ eps u ∧
    (∀ l, ‖mode3 u l‖ ≤ ‖u‖) ∧
    ‖synth3 c‖ ≤ 3 * ‖c‖ := by
  obtain ⟨e0, e1, e2⟩ := eMode3_vals
  set rt3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hrt3_ne : rt3 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrt3_sq : rt3 ^ 2 = 3 := by
    dsimp [rt3]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hisq : Complex.I ^ 2 = -1 := Complex.I_sq
  have hn0 : (-0 : ZMod 3) = 0 := by decide
  have hn1 : (-(1 : ZMod 3)) = 2 := by decide
  have hn2 : (-(2 : ZMod 3)) = 1 := by decide
  have hm0 : mode3 u 0 = avg3 u := by
    dsimp [mode3, avg3]; simp only [zero_mul, hn0, e0, one_mul]
  have hsm : synth3 (mode3 u) = u := by
    ext r; revert r; refine zmod3_cases _ ?_ ?_ ?_
    · dsimp [synth3, mode3, rt3] at *
      simp only [zero_mul, mul_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
        hn0, hn1, hn2, e0, e1, e2]; ring
    · dsimp [synth3, mode3, rt3] at *
      simp only [zero_mul, mul_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
        hn0, hn1, hn2, e0, e1, e2]
      ring_nf; rw [hrt3_sq, hisq]; ring
    · dsimp [synth3, mode3, rt3] at *
      simp only [zero_mul, mul_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
        hn0, hn1, hn2, e0, e1, e2]
      ring_nf; rw [hrt3_sq, hisq]; ring
  have hms : mode3 (synth3 c) = c := by
    ext l; revert l; refine zmod3_cases _ ?_ ?_ ?_
    · dsimp [mode3, synth3, rt3] at *
      simp only [zero_mul, mul_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
        hn0, e0, e1, e2]; ring
    · dsimp [mode3, synth3, rt3] at *
      simp only [zero_mul, mul_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
        hn0, hn1, hn2, e0, e1, e2]
      ring_nf; rw [hrt3_sq, hisq]; ring
    · dsimp [mode3, synth3, rt3] at *
      simp only [zero_mul, mul_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
        hn0, hn1, hn2, e0, e1, e2]
      ring_nf; rw [hrt3_sq, hisq]; ring
  have hp : synth3 (fun l => pCoeff l * mode3 u l) = projP u := by
    ext r; revert r; refine zmod3_cases _ ?_ ?_ ?_
    · dsimp [synth3, pCoeff, mode3, projP, avg3, rt3] at *
      simp only [↓reduceIte, show (2 : ZMod 3) ≠ 0 by decide,
        zero_mul, mul_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
        hn0, hn1, hn2, e0, e1, e2]; ring
    · dsimp [synth3, pCoeff, mode3, projP, avg3, rt3] at *
      simp only [↓reduceIte, show (2 : ZMod 3) ≠ 0 by decide,
        zero_mul, mul_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
        hn0, hn1, hn2, e0, e1, e2]
      ring_nf; rw [hrt3_sq, hisq]; ring
    · dsimp [synth3, pCoeff, mode3, projP, avg3, rt3] at *
      simp only [↓reduceIte, show (2 : ZMod 3) ≠ 0 by decide,
        zero_mul, mul_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
        hn0, hn1, hn2, e0, e1, e2]
      ring_nf; rw [hrt3_sq, hisq]; ring
  have hq : synth3 (fun l => qCoeff eps l * mode3 u l) = skewQ eps u := by
    ext r; revert r; refine zmod3_cases _ ?_ ?_ ?_
    · dsimp [synth3, qCoeff, mode3, skewQ, rt3] at *
      simp only [↓reduceIte, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
      rw [show (0 + 1 : ZMod 3) = 1 by decide, show (0 - 1 : ZMod 3) = 2 by decide]
      simp only [zero_mul, mul_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
        hn0, hn1, hn2, e0, e1, e2]
      field_simp [hrt3_ne]; ring_nf; rw [hisq]; ring
    · dsimp [synth3, qCoeff, mode3, skewQ, rt3] at *
      simp only [↓reduceIte, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
      rw [show (1 + 1 : ZMod 3) = 2 by decide, show (1 - 1 : ZMod 3) = 0 by decide]
      simp only [zero_mul, mul_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
        hn0, hn1, hn2, e0, e1, e2]
      field_simp [hrt3_ne]; ring_nf; rw [hisq]; ring
    · dsimp [synth3, qCoeff, mode3, skewQ, rt3] at *
      simp only [↓reduceIte, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
      rw [show (2 + 1 : ZMod 3) = 0 by decide, show (2 - 1 : ZMod 3) = 1 by decide]
      simp only [zero_mul, mul_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
        hn0, hn1, hn2, e0, e1, e2]
      field_simp [hrt3_ne]; ring_nf; rw [hisq]; ring
  refine ⟨hm0, hsm, hms, hp, hq, fun l => ?_, ?_⟩
  · dsimp [mode3]; rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
    have h1 := norm_add3_le (eMode3 (-(l * 0)) * u 0) (eMode3 (-(l * 1)) * u 1) (eMode3 (-(l * 2)) * u 2)
    simp only [norm_mul, norm_eMode3, one_mul] at h1
    linarith [norm_le_pi_norm u 0, norm_le_pi_norm u 1, norm_le_pi_norm u 2]
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg c))]
    intro r; dsimp [synth3]
    have h1 := (norm_add3_le (eMode3 (0 * r) * c 0) (eMode3 (1 * r) * c 1) (eMode3 (2 * r) * c 2)).trans_eq
      (by rw [norm_mul, norm_mul, norm_mul, norm_eMode3, norm_eMode3, norm_eMode3, one_mul, one_mul, one_mul])
    linarith [norm_le_pi_norm c 0, norm_le_pi_norm c 1, norm_le_pi_norm c 2]

noncomputable def forcePair (A B : ℂ) (r : ZMod 3) (δ : ℂ) : ℂ :=
  Complex.I * (eMode3 r * A * Complex.exp (Complex.I * δ) -
    eMode3 (-r) * B * Complex.exp (-Complex.I * δ))

lemma forcePair_eq_neg_mul_sin (K : ℝ) (q δ : ℂ) (r : ZMod 3) :
    forcePair (((K / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * q))
      (((K / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * q)) r δ =
      -(K : ℂ) * Complex.sin (phase3 r q + δ) := by
  have hp : eMode3 r * (((K / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * q)) * Complex.exp (Complex.I * δ) =
      ((K / 2 : ℝ) : ℂ) * Complex.exp ((phase3 r q + δ) * Complex.I) := by
    unfold eMode3 phase3
    calc _ = ((K / 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((r.val : ℝ) : ℂ) * (omega3 : ℂ)) *
          Complex.exp (Complex.I * q) * Complex.exp (Complex.I * δ)) := by ring
      _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
  have hm : eMode3 (-r) * (((K / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * q)) * Complex.exp (-Complex.I * δ) =
      ((K / 2 : ℝ) : ℂ) * Complex.exp (-(phase3 r q + δ) * Complex.I) := by
    rw [eMode3_neg_eq_exp_neg]; unfold phase3
    calc _ = ((K / 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * ((r.val : ℝ) : ℂ) * (omega3 : ℂ)) *
          Complex.exp (-Complex.I * q) * Complex.exp (-Complex.I * δ)) := by ring
      _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
  unfold forcePair; rw [hp, hm, Complex.sin]; push_cast; ring

noncomputable def fp0 (A B : ℂ) (r : ZMod 3) : ℂ := Complex.I * (eMode3 r * A - eMode3 (-r) * B)
noncomputable def fp1 (A B : ℂ) (r : ZMod 3) : ℂ := -(eMode3 r * A + eMode3 (-r) * B)
noncomputable def fp2 (A B : ℂ) (r : ZMod 3) : ℂ := -Complex.I * (eMode3 r * A - eMode3 (-r) * B)
noncomputable def fp3 (A B : ℂ) (r : ZMod 3) : ℂ := eMode3 r * A + eMode3 (-r) * B

noncomputable def vf1 (A B : ℂ) : ZMod 3 → ℂ := fun r => -projP (fp0 A B) r
noncomputable def vf2 (A B : ℂ) : ZMod 3 → ℂ := fun r => -projP (fun s => fp1 A B s * vf1 A B s) r
noncomputable def vf3 (A B : ℂ) : ZMod 3 → ℂ :=
  fun r => -projP (fun s => fp1 A B s * vf2 A B s + (1 / 2 : ℂ) * fp2 A B s * (vf1 A B s) ^ 2) r

/-- Global polynomial degree 1–4 mean cancellations for `forcePair A B` over all `A, B ∈ ℂ`. -/
theorem forcePair_mean_cancellations (A B : ℂ) :
    avg3 (fp0 A B) = 0 ∧
    (∀ r, vf1 A B r = -fp0 A B r / 3) ∧
    avg3 (fun r => fp1 A B r * vf1 A B r) = 0 ∧
    avg3 (fun r => fp1 A B r * vf2 A B r + (1 / 2 : ℂ) * fp2 A B r * (vf1 A B r) ^ 2) =
      (Complex.I / 6) * (A ^ 3 - B ^ 3) ∧
    avg3 (fun r => fp1 A B r * vf3 A B r + fp2 A B r * vf1 A B r * vf2 A B r +
      (1 / 6 : ℂ) * fp3 A B r * (vf1 A B r) ^ 3) = 0 := by
  obtain ⟨e0, e1, e2⟩ := eMode3_vals
  set rt3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hrt3 : rt3 ^ 2 = 3 := by dsimp [rt3]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hrt3_4 : rt3 ^ 4 = 9 := by calc rt3 ^ 4 = (rt3 ^ 2) ^ 2 := by ring
    _ = 9 := by rw [hrt3]; norm_num
  have hisq : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi3 : Complex.I ^ 3 = -Complex.I := by calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -Complex.I := by rw [hisq]; ring
  have hi5 : Complex.I ^ 5 = Complex.I := by
    calc Complex.I ^ 5 = (Complex.I ^ 2) ^ 2 * Complex.I := by ring
      _ = Complex.I := by rw [hisq]; ring
  have hi7 : Complex.I ^ 7 = -Complex.I := by
    calc Complex.I ^ 7 = (Complex.I ^ 2) ^ 3 * Complex.I := by ring
      _ = -Complex.I := by rw [hisq]; ring
  have hd1 : avg3 (fp0 A B) = 0 := by
    dsimp [avg3, fp0]
    simp only [show (-0 : ZMod 3) = 0 by decide, show (-1 : ZMod 3) = 2 by decide,
      show (-2 : ZMod 3) = 1 by decide, e0, e1, e2]; ring
  have hv1 : ∀ r, vf1 A B r = -fp0 A B r / 3 := fun r => by
    dsimp [vf1, projP]; rw [hd1]; ring
  have hd2 : avg3 (fun r => fp1 A B r * vf1 A B r) = 0 := by
    simp_rw [hv1]; dsimp [avg3, fp0, fp1]
    simp only [show (-0 : ZMod 3) = 0 by decide, show (-1 : ZMod 3) = 2 by decide,
      show (-2 : ZMod 3) = 1 by decide, e0, e1, e2]
    ring_nf; simp only [hrt3, hi3]; ring
  have hv2 : ∀ r, vf2 A B r = -(fp1 A B r * vf1 A B r) / 3 := fun r => by
    dsimp [vf2, projP]; rw [hd2]; ring
  have hd3 : avg3 (fun r => fp1 A B r * vf2 A B r + (1 / 2 : ℂ) * fp2 A B r * (vf1 A B r) ^ 2) =
      (Complex.I / 6) * (A ^ 3 - B ^ 3) := by
    simp_rw [hv2, hv1]; dsimp [avg3, fp0, fp1, fp2]
    simp only [show (-0 : ZMod 3) = 0 by decide, show (-1 : ZMod 3) = 2 by decide,
      show (-2 : ZMod 3) = 1 by decide, e0, e1, e2]
    ring_nf; simp only [hrt3, hi3, hi5]; ring
  have hv3 : ∀ r, vf3 A B r = -((fp1 A B r * vf2 A B r + (1 / 2 : ℂ) * fp2 A B r * (vf1 A B r) ^ 2) -
      (Complex.I / 6) * (A ^ 3 - B ^ 3)) / 3 := fun r => by
    dsimp [vf3, projP]; rw [hd3]; ring
  refine ⟨hd1, hv1, hd2, hd3, ?_⟩
  simp_rw [hv3, hv2, hv1]; dsimp [avg3, fp0, fp1, fp2, fp3]
  simp only [show (-0 : ZMod 3) = 0 by decide, show (-1 : ZMod 3) = 2 by decide,
    show (-2 : ZMod 3) = 1 by decide, e0, e1, e2]
  ring_nf; simp only [hrt3, hrt3_4, hi3, hi5, hi7]; ring

lemma complex_exp_bounds_taylor3 :
    (∀ {z : ℂ}, ‖z‖ ≤ 1 → ‖Complex.exp z‖ ≤ 4) ∧
    (∀ {z₁ z₂ : ℂ}, ‖z₁‖ ≤ 1 → ‖z₂‖ ≤ 1 → ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ 4 * ‖z₁ - z₂‖) ∧
    (∀ {z : ℂ}, ‖z‖ ≤ 1 →
      ‖Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)‖ ≤ 4 * ‖z‖ ^ 4) := by
  have he1 : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hp : Real.exp 1 * (Real.exp (-1 / 2)) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, show (1 : ℝ) + (-1 / 2 + -1 / 2) = 0 by ring, Real.exp_zero]
    nlinarith [Real.exp_pos 1, show (1 / 4 : ℝ) ≤ (Real.exp (-1 / 2)) ^ 2 by nlinarith]
  have hbd : ∀ {z : ℂ}, ‖z‖ ≤ 1 → ‖Complex.exp z‖ ≤ 4 := fun {z} hz => by
    rw [Complex.norm_exp]; exact (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)).trans he1
  have hlip : ∀ {z₁ z₂ : ℂ}, ‖z₁‖ ≤ 1 → ‖z₂‖ ≤ 1 →
      ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ 4 * ‖z₁ - z₂‖ := fun {z₁ z₂} h1 h2 => by
    have hm := norm_apply_le_of_radial_deriv (g := fun w => Complex.exp (z₂ + w) - Complex.exp z₂)
      (g' := fun w => Complex.exp (z₂ + w)) (z := z₁ - z₂) (M := 4) (by simp)
      (fun t _ => by
        simpa using ((Complex.hasDerivAt_exp (z₂ + (t : ℂ) * (z₁ - z₂))).comp ((t : ℂ) * (z₁ - z₂))
          ((hasDerivAt_id _).const_add z₂)).sub_const (Complex.exp z₂))
      (fun t ht => hbd (by
        have hid : z₂ + (t : ℂ) * (z₁ - z₂) = ((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * z₁ := by
          push_cast; ring
        rw [hid]
        calc ‖((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * z₁‖
            ≤ ‖((1 - t : ℝ) : ℂ) * z₂‖ + ‖(t : ℂ) * z₁‖ := norm_add_le _ _
          _ = (1 - t) * ‖z₂‖ + t * ‖z₁‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
          _ ≤ 1 := by nlinarith [ht.1, ht.2, h1, h2]))
    simpa [add_sub_cancel] using hm
  refine ⟨hbd, hlip, fun {z} hz => ?_⟩
  let r3 : ℂ → ℂ := fun w => Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)
  let r2 : ℂ → ℂ := fun w => Complex.exp w - (1 + w + w ^ 2 / 2)
  let r1 : ℂ → ℂ := fun w => Complex.exp w - (1 + w)
  let r0 : ℂ → ℂ := fun w => Complex.exp w - 1
  have hd0 : ∀ w, HasDerivAt r0 (Complex.exp w) w := fun w => (Complex.hasDerivAt_exp w).sub_const 1
  have hd1 : ∀ w, HasDerivAt r1 (r0 w) w := fun w =>
    ((Complex.hasDerivAt_exp w).sub ((hasDerivAt_const w 1).add (hasDerivAt_id w))).congr_deriv (by dsimp [r0]; ring)
  have hd2 : ∀ w, HasDerivAt r2 (r1 w) w := fun w => by
    have hp : HasDerivAt (fun u : ℂ => u ^ 2 / 2) w w :=
      (((hasDerivAt_pow 2 w).div_const 2)).congr_deriv (by ring)
    exact ((Complex.hasDerivAt_exp w).sub (((hasDerivAt_const w 1).add (hasDerivAt_id w)).add hp)).congr_deriv
      (by dsimp [r1]; ring)
  have hd3 : ∀ w, HasDerivAt r3 (r2 w) w := fun w => by
    have hp2 : HasDerivAt (fun u : ℂ => u ^ 2 / 2) w w :=
      (((hasDerivAt_pow 2 w).div_const 2)).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun u : ℂ => u ^ 3 / 6) (w ^ 2 / 2) w :=
      (((hasDerivAt_pow 3 w).div_const 6)).congr_deriv (by ring)
    exact ((Complex.hasDerivAt_exp w).sub ((((hasDerivAt_const w 1).add (hasDerivAt_id w)).add hp2).add hp3)).congr_deriv
      (by dsimp [r2]; ring)
  have hsub : ∀ {w : ℂ} {t : ℝ}, ‖w‖ ≤ 1 → t ∈ Icc (0 : ℝ) 1 → ‖(t : ℂ) * w‖ ≤ 1 := fun hw ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hw (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hb0 : ∀ {w : ℂ}, ‖w‖ ≤ 1 → ‖r0 w‖ ≤ 4 * ‖w‖ := fun {w} hw =>
    norm_apply_le_of_radial_deriv (by simp [r0]) (fun t _ => hd0 _) fun t ht => hbd (hsub hw ht)
  have hb1 : ∀ {w : ℂ}, ‖w‖ ≤ 1 → ‖r1 w‖ ≤ 4 * ‖w‖ ^ 2 := fun {w} hw => by
    have h := norm_apply_le_of_radial_deriv (by simp [r1]) (fun t _ => hd1 _) (M := 4 * ‖w‖) fun t ht => by
      refine (hb0 (hsub hw ht)).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg w]
    exact h.trans_eq (by ring)
  have hb2 : ∀ {w : ℂ}, ‖w‖ ≤ 1 → ‖r2 w‖ ≤ 4 * ‖w‖ ^ 3 := fun {w} hw => by
    have h := norm_apply_le_of_radial_deriv (by simp [r2]) (fun t _ => hd2 _) (M := 4 * ‖w‖ ^ 2) fun t ht => by
      refine (hb1 (hsub hw ht)).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, mul_pow]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith [pow_nonneg (norm_nonneg w) 2]
    exact h.trans_eq (by ring)
  have h := norm_apply_le_of_radial_deriv (by simp [r3]) (fun t _ => hd3 _) (M := 4 * ‖z‖ ^ 3) fun t ht => by
    refine (hb2 (hsub hz ht)).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, mul_pow]
    have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht.1 ht.2
    nlinarith [pow_nonneg (norm_nonneg z) 3]
  exact h.trans_eq (by ring)

/-! ## 2. `ModifiedKernelPack` and convolution operators `opK`, `opB`, `opM` -/

noncomputable def opK (K : ℝ → ℂ) (g : ℂ → ℂ) (t : ℂ) : ℂ :=
  ∫ τ : ℝ, K τ * g (t - (τ : ℂ))

structure ModifiedKernelPack (eps : ℝ) where
  heps : eps = 1 ∨ eps = -1
  K_B : ZMod 3 → ℝ → ℂ
  K_M : ℝ → ℂ
  rapid_B : ∀ l : ZMod 3, RapidKernel (K_B l)
  rapid_M : RapidKernel K_M
  K_B_zero : ∀ τ : ℝ, K_B 0 τ = 0
  K_B_conj : ∀ (l : ZMod 3) (τ : ℝ), starRingEnd ℂ (K_B l τ) = K_B (-l) τ
  K_B_symm : ∀ (l : ZMod 3) (τ : ℝ), K_B (-l) (-τ) = K_B l τ
  K_M_even : ∀ τ : ℝ, K_M (-τ) = K_M τ
  K_M_real : ∀ τ : ℝ, (K_M τ).im = 0
  int_K_B : ∀ l : ZMod 3, (∫ τ : ℝ, K_B l τ) = pCoeff l
  moment1_K_B : ∀ l : ZMod 3, -(∫ τ : ℝ, (τ : ℂ) * K_B l τ) = qCoeff eps l
  int_K_M : (∫ τ : ℝ, K_M τ) = 1
  moment1_K_M : (∫ τ : ℝ, (τ : ℂ) * K_M τ) = 0

noncomputable def opB {eps : ℝ} (P : ModifiedKernelPack eps)
    (F : ℂ → ZMod 3 → ℂ) (t : ℂ) : ZMod 3 → ℂ :=
  synth3 (fun l => opK (P.K_B l) (fun z => mode3 (F z) l) t)

noncomputable def opM {eps : ℝ} (P : ModifiedKernelPack eps) (g : ℂ → ℂ) (t : ℂ) : ℂ :=
  opK P.K_M g t

lemma opB_props {eps : ℝ} (P : ModifiedKernelPack eps) (F : ℂ → ZMod 3 → ℂ) :
    (∀ (t : ℂ) (l : ZMod 3), mode3 (opB P F t) l = opK (P.K_B l) (fun z => mode3 (F z) l) t) ∧
    (∀ t : ℂ, avg3 (opB P F t) = 0) ∧
    (∀ (c : ZMod 3 → ℂ) (t : ℂ), opB P (fun _ => c) t = projP c) ∧
    ((∀ (x : ℝ) (r : ZMod 3), (F (x : ℂ) r).im = 0) →
      ∀ (x : ℝ) (r : ZMod 3), (opB P F (x : ℂ) r).im = 0) := by
  have hm : ∀ (t : ℂ) (l : ZMod 3), mode3 (opB P F t) l = opK (P.K_B l) (fun z => mode3 (F z) l) t :=
    fun t l => congrFun (mode3_synth3_identities eps (opB P F t)
      (fun l' => opK (P.K_B l') (fun z => mode3 (F z) l') t)).2.2.1 l
  refine ⟨hm, fun t => ?_, fun c t => ?_, fun hreal x r => ?_⟩
  · rw [← (mode3_synth3_identities eps (opB P F t) 0).1, hm t 0]
    simp [opK, P.K_B_zero]
  · unfold opB
    have hc : (fun l => opK (P.K_B l) (fun _ => mode3 c l) t) = fun l => pCoeff l * mode3 c l := by
      ext l; unfold opK; rw [integral_mul_const, P.int_K_B l]
    rw [hc, (mode3_synth3_identities eps c 0).2.2.2.1]
  · apply Complex.conj_eq_iff_im.mp
    have hcm : ∀ (y : ℝ) (l : ZMod 3), starRingEnd ℂ (mode3 (F (y : ℂ)) l) = mode3 (F (y : ℂ)) (-l) := by
      intro y l; dsimp [mode3]
      simp only [map_div₀, map_add, map_mul, map_ofNat, conj_eMode3,
        Complex.conj_eq_iff_im.mpr (hreal y _), neg_mul, neg_neg]
    have hck : ∀ l : ZMod 3, starRingEnd ℂ (opK (P.K_B l) (fun z => mode3 (F z) l) (x : ℂ)) =
        opK (P.K_B (-l)) (fun z => mode3 (F z) (-l)) (x : ℂ) := fun l => by
      unfold opK; rw [← integral_conj]; refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      dsimp only
      rw [map_mul, P.K_B_conj, show (x : ℂ) - (τ : ℂ) = ((x - τ : ℝ) : ℂ) by push_cast; rfl, hcm (x - τ) l]
    dsimp [opB, synth3]
    simp only [map_add, map_mul, conj_eMode3, hck, neg_zero,
      show (-(0 * r) : ZMod 3) = 0 * r by ring,
      show (-(1 * r) : ZMod 3) = 2 * r by decide +revert,
      show (-(2 * r) : ZMod 3) = 1 * r by decide +revert,
      show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide]
    ring

lemma opB_odd_strip {eps a b : ℝ} (P : ModifiedKernelPack eps) {F : ℂ → ZMod 3 → ℂ}
    (hodd : ∀ z ∈ stripS a b, ∀ s : ZMod 3, F (-z) (-s) = -F z s)
    {t : ℂ} (ht : t ∈ stripS a b) (r : ZMod 3) :
    opB P F (-t) (-r) = -opB P F t r := by
  have hm_odd : ∀ z ∈ stripS a b, ∀ l : ZMod 3, mode3 (F (-z)) l = -mode3 (F z) (-l) := by
    intro z hz l; dsimp [mode3]
    rw [show F (-z) 0 = -F z 0 from by simpa using hodd z hz 0,
      show F (-z) 1 = -F z 2 from by simpa [show (-2 : ZMod 3) = 1 by decide] using hodd z hz 2,
      show F (-z) 2 = -F z 1 from by simpa [show (-1 : ZMod 3) = 2 by decide] using hodd z hz 1]
    simp only [mul_zero, mul_one, neg_zero, neg_mul,
      show (l * 2 : ZMod 3) = -(l * 1) by decide +revert, neg_neg]
    ring
  have hk_odd : ∀ l : ZMod 3, opK (P.K_B l) (fun z => mode3 (F z) l) (-t) =
      -opK (P.K_B (-l)) (fun z => mode3 (F z) (-l)) t := fun l => by
    unfold opK
    rw [← MeasureTheory.integral_neg_eq_self (fun τ : ℝ => P.K_B l τ * mode3 (F (-t - (τ : ℂ))) l) volume,
      ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only
    have h1 : -t - ((-τ : ℝ) : ℂ) = -(t - (τ : ℂ)) := by push_cast; ring
    have h2 : P.K_B l (-τ) = P.K_B (-l) τ := by
      have h := P.K_B_symm l (-τ); rw [neg_neg] at h; exact h.symm
    rw [h1, hm_odd (t - (τ : ℂ)) (sub_real_mem_stripS ht τ) l, h2]; ring
  dsimp [opB, synth3]
  simp only [hk_odd, neg_zero, show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide,
    show (0 * -r : ZMod 3) = 0 * r by ring,
    show (1 * -r : ZMod 3) = 2 * r by decide +revert,
    show (2 * -r : ZMod 3) = 1 * r by decide +revert]
  ring

lemma opM_symmetries {eps a b : ℝ} (P : ModifiedKernelPack eps) {g : ℂ → ℂ} :
    ((∀ x : ℝ, (g (x : ℂ)).im = 0) → ∀ x : ℝ, (opM P g (x : ℂ)).im = 0) ∧
    ((∀ z ∈ stripS a b, g (-z) = -g z) → ∀ t ∈ stripS a b, opM P g (-t) = -opM P g t) := by
  refine ⟨fun hreal x => ?_, fun hodd t ht => ?_⟩
  · apply Complex.conj_eq_iff_im.mp; unfold opM opK; rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only
    rw [map_mul, Complex.conj_eq_iff_im.mpr (P.K_M_real τ),
      show (x : ℂ) - (τ : ℂ) = ((x - τ : ℝ) : ℂ) by push_cast; rfl,
      Complex.conj_eq_iff_im.mpr (hreal (x - τ))]
  · unfold opM opK
    rw [← MeasureTheory.integral_neg_eq_self (fun τ : ℝ => P.K_M τ * g (-t - (τ : ℂ))) volume,
      ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only
    rw [P.K_M_even τ, show -t - ((-τ : ℝ) : ℂ) = -(t - (τ : ℂ)) by push_cast; ring,
      hodd (t - (τ : ℂ)) (sub_real_mem_stripS ht τ)]; ring

end R01
end Splitting
end SmallParameterStandardMap
