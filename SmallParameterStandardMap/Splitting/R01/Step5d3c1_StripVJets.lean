module

public import SmallParameterStandardMap.Splitting.R01.Step5d3b_StripNonzeroV

@[expose] public section

/-!
# `R01` Stage 5d (Part 3c1): Formal Degree 1–3 Jets `v1, v2, v3` and Direct `O_{8/3}` Bootstrap

For fixed `P : ModifiedKernelPack eps`, `b ≥ b_v`, `0 < a`, `a * b ≤ 1 / 2`, `0 ≤ R_u`,
`R_u * b ^ (-4 / 3) ≤ 1`:
1. `fp_jets`: `Jet2Spec (2 / 3)` for `fp0, fp1, fp2, fp3` of `(ampA a, ampB a)` with exact first
   derivatives `(fp0)' = (phi + u') * fp1` and `(fp1)' = (phi + u') * fp2`.
2. `vJet1, vJet2, vJet3`: formal degree 1–3 terms `v1 = -opB fp0`, `v2 = -opB (fp1 * v1)`,
   `v3 = -opB (fp1 * v2 + (1/2) fp2 * v1^2)` in `Jet2Spec` of orders `2/3, 4/3, 2`, together with
   their `opB_jet2_taylor` `StarValSpec` remainders.
3. Direct 3-step `EndValSpec` bootstrap (no extra contraction needed):
   - `vSol - vJet1` in `EndValSpec (4 / 3)`
   - `vSol - (vJet1 + vJet2)` in `EndValSpec 2`
   - `vSol - (vJet1 + vJet2 + vJet3)` in `EndValSpec (8 / 3)`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology

/-! ## 1. `fp0..fp3` in `Jet2Spec (2 / 3)` and exact derivative formulas -/

noncomputable def fp0U (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := fp0 (ampA a U t) (ampB a U t) r
noncomputable def fp1U (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := fp1 (ampA a U t) (ampB a U t) r
noncomputable def fp2U (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := fp2 (ampA a U t) (ampB a U t) r
noncomputable def fp3U (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := fp3 (ampA a U t) (ampB a U t) r
noncomputable def fp0U' (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := (phiStrip a t + U.2.1 t) * fp1U a U t r
noncomputable def fp1U' (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := (phiStrip a t + U.2.1 t) * fp2U a U t r
noncomputable def fp2U' (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := (phiStrip a t + U.2.1 t) * fp3U a U t r
noncomputable def fp0U'' (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ :=
  Complex.I * (eMode3 r * ampADeriv2 a U t - eMode3 (-r) * ampBDeriv2 a U t)
noncomputable def fp1U'' (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ :=
  -(eMode3 r * ampADeriv2 a U t + eMode3 (-r) * ampBDeriv2 a U t)
noncomputable def fp2U'' (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ :=
  -Complex.I * (eMode3 r * ampADeriv2 a U t - eMode3 (-r) * ampBDeriv2 a U t)

lemma fp_jets {a b R_u : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hRu : 0 ≤ R_u) (hsmall : R_u * b ^ (-(4 : ℝ) / 3) ≤ 1) (r : ZMod 3) :
    Jet2Spec a b R_u ((2 : ℝ) / 3) (2 * C_amp) (fp0 (endExp 1 a) (endExp (-1) a) r)
      (fp0 (endExp (-1) a) (endExp 1 a) r) (fun U t => fp0U a U t r) (fun U t => fp0U' a U t r)
      (fun U t => fp0U'' a U t r) ∧
    Jet2Spec a b R_u ((2 : ℝ) / 3) (2 * C_amp) (fp1 (endExp 1 a) (endExp (-1) a) r)
      (fp1 (endExp (-1) a) (endExp 1 a) r) (fun U t => fp1U a U t r) (fun U t => fp1U' a U t r)
      (fun U t => fp1U'' a U t r) ∧
    Jet2Spec a b R_u ((2 : ℝ) / 3) (2 * C_amp) (fp2 (endExp 1 a) (endExp (-1) a) r)
      (fp2 (endExp (-1) a) (endExp 1 a) r) (fun U t => fp2U a U t r) (fun U t => fp2U' a U t r)
      (fun U t => fp2U'' a U t r) ∧
    EndValSpec a b R_u ((2 : ℝ) / 3) (2 * C_amp) (fp3 (endExp 1 a) (endExp (-1) a) r)
      (fp3 (endExp (-1) a) (endExp 1 a) r) (fun U t => fp3U a U t r) := by
  obtain ⟨hA, hB⟩ := ampA_ampB_jet2 ha hb hab hRu hsmall
  have hAr := hA.const_mul (eMode3 r); rw [norm_eMode3, one_mul] at hAr
  have hBr := hB.const_mul (eMode3 (-r)); rw [norm_eMode3, one_mul] at hBr
  have hsub := hAr.sub hBr; rw [show C_amp + C_amp = 2 * C_amp by ring] at hsub
  have hadd := hAr.add hBr; rw [show C_amp + C_amp = 2 * C_amp by ring] at hadd
  have h0 := hsub.const_mul Complex.I; rw [Complex.norm_I, one_mul] at h0
  have h1 := hadd.const_mul (-1 : ℂ); rw [norm_neg, norm_one, one_mul] at h1
  have h2 := hsub.const_mul (-Complex.I); rw [norm_neg, Complex.norm_I, one_mul] at h2
  have heq0' : (fun U t => Complex.I * (eMode3 r * ampADeriv1 a U t - eMode3 (-r) * ampBDeriv1 a U t)) =
      (fun U t => fp0U' a U t r) := by
    ext U t; unfold fp0U' fp1U fp1 ampADeriv1 ampBDeriv1
    linear_combination (eMode3 r * ampA a U t + eMode3 (-r) * ampB a U t) * (phiStrip a t + U.2.1 t) * Complex.I_sq
  have heq1' : (fun U t => (-1 : ℂ) * (eMode3 r * ampADeriv1 a U t + eMode3 (-r) * ampBDeriv1 a U t)) =
      (fun U t => fp1U' a U t r) := by
    ext U t; unfold fp1U' fp2U fp2 ampADeriv1 ampBDeriv1; ring
  have heq2' : (fun U t => -Complex.I * (eMode3 r * ampADeriv1 a U t - eMode3 (-r) * ampBDeriv1 a U t)) =
      (fun U t => fp2U' a U t r) := by
    ext U t; unfold fp2U' fp3U fp3 ampADeriv1 ampBDeriv1
    linear_combination -(eMode3 r * ampA a U t + eMode3 (-r) * ampB a U t) * (phiStrip a t + U.2.1 t) * Complex.I_sq
  rw [heq0'] at h0; rw [heq1'] at h1; rw [heq2'] at h2
  have h1_clean : Jet2Spec a b R_u ((2 : ℝ) / 3) (2 * C_amp) (fp1 (endExp 1 a) (endExp (-1) a) r)
      (fp1 (endExp (-1) a) (endExp 1 a) r) (fun U t => fp1U a U t r) (fun U t => fp1U' a U t r)
      (fun U t => fp1U'' a U t r) := by
    simpa only [neg_one_mul, fp1U, fp1, fp1U''] using h1
  exact ⟨h0, h1_clean, h2, hadd.toEndVal⟩

/-! ## 2. Formal jets `vJet1, vJet2, vJet3` and their `opB` Taylor remainders -/

noncomputable def vJet1 {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := -opB P (fp0U a U) t r
noncomputable def vJet1' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := -opB P (fp0U' a U) t r
noncomputable def vJet1'' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := -opB P (fp0U'' a U) t r
noncomputable def gJet1 {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := fp1U a U t r * vJet1 P a U t r
noncomputable def gJet1' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ :=
  fp1U' a U t r * vJet1 P a U t r + fp1U a U t r * vJet1' P a U t r
noncomputable def gJet1'' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ :=
  fp1U'' a U t r * vJet1 P a U t r + 2 * fp1U' a U t r * vJet1' P a U t r + fp1U a U t r * vJet1'' P a U t r
noncomputable def vJet2 {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := -opB P (gJet1 P a U) t r
noncomputable def vJet2' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := -opB P (gJet1' P a U) t r
noncomputable def vJet2'' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) (t : ℂ) (r : ZMod 3) : ℂ := -opB P (gJet1'' P a U) t r

noncomputable def gJet2 {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet)
    (t : ℂ) (r : ZMod 3) : ℂ :=
  fp1U a U t r * vJet2 P a U t r + (1 / 2 : ℂ) * (fp2U a U t r * (vJet1 P a U t r * vJet1 P a U t r))
noncomputable def gJet2' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet)
    (t : ℂ) (r : ZMod 3) : ℂ :=
  (fp1U' a U t r * vJet2 P a U t r + fp1U a U t r * vJet2' P a U t r) +
    (1 / 2 : ℂ) * (fp2U' a U t r * (vJet1 P a U t r * vJet1 P a U t r) +
      fp2U a U t r * (vJet1' P a U t r * vJet1 P a U t r + vJet1 P a U t r * vJet1' P a U t r))
noncomputable def gJet2'' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet)
    (t : ℂ) (r : ZMod 3) : ℂ :=
  (fp1U'' a U t r * vJet2 P a U t r + 2 * fp1U' a U t r * vJet2' P a U t r +
      fp1U a U t r * vJet2'' P a U t r) +
    (1 / 2 : ℂ) * (fp2U'' a U t r * (vJet1 P a U t r * vJet1 P a U t r) +
      2 * fp2U' a U t r * (vJet1' P a U t r * vJet1 P a U t r + vJet1 P a U t r * vJet1' P a U t r) +
      fp2U a U t r * (vJet1'' P a U t r * vJet1 P a U t r + 2 * vJet1' P a U t r * vJet1' P a U t r +
        vJet1 P a U t r * vJet1'' P a U t r))

noncomputable def vJet3 {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet)
    (t : ℂ) (r : ZMod 3) : ℂ := -opB P (gJet2 P a U) t r
noncomputable def vJet3' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet)
    (t : ℂ) (r : ZMod 3) : ℂ := -opB P (gJet2' P a U) t r
noncomputable def vJet3'' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet)
    (t : ℂ) (r : ZMod 3) : ℂ := -opB P (gJet2'' P a U) t r

theorem vJet123_specs {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ C_J : ℝ, 1 ≤ C_J ∧ ∀ {a b R_u : ℝ},
      0 < a → a ≤ 1 → 1 ≤ b → a * b ≤ 1 / 2 → 0 ≤ R_u → R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 →
      ∀ r : ZMod 3,
        Jet2Spec a b R_u ((2 : ℝ) / 3) C_J
          (vf1 (endExp 1 a) (endExp (-1) a) r) (vf1 (endExp (-1) a) (endExp 1 a) r)
          (fun U t => vJet1 P a U t r) (fun U t => vJet1' P a U t r) (fun U t => vJet1'' P a U t r) ∧
        StarValSpec a b R_u ((5 : ℝ) / 3) C_J
          (fun U t => vJet1 P a U t r - (-projP (fp0U a U t) r)) ∧
        StarValSpec a b R_u ((8 : ℝ) / 3) C_J
          (fun U t => vJet1' P a U t r - (-projP (fp0U' a U t) r)) ∧
        StarValSpec a b R_u ((8 : ℝ) / 3) C_J
          (fun U t => vJet1 P a U t r - (-projP (fp0U a U t) r - skewQ eps (fp0U' a U t) r)) ∧
        Jet2Spec a b R_u ((4 : ℝ) / 3) C_J
          (vf2 (endExp 1 a) (endExp (-1) a) r) (vf2 (endExp (-1) a) (endExp 1 a) r)
          (fun U t => vJet2 P a U t r) (fun U t => vJet2' P a U t r) (fun U t => vJet2'' P a U t r) ∧
        StarValSpec a b R_u ((7 : ℝ) / 3) C_J
          (fun U t => vJet2 P a U t r - (-projP (gJet1 P a U t) r)) ∧
        StarValSpec a b R_u ((10 : ℝ) / 3) C_J
          (fun U t => vJet2 P a U t r - (-projP (gJet1 P a U t) r - skewQ eps (gJet1' P a U t) r)) ∧
        Jet2Spec a b R_u 2 C_J
          (vf3 (endExp 1 a) (endExp (-1) a) r) (vf3 (endExp (-1) a) (endExp 1 a) r)
          (fun U t => vJet3 P a U t r) (fun U t => vJet3' P a U t r) (fun U t => vJet3'' P a U t r) ∧
        StarValSpec a b R_u 3 C_J
          (fun U t => vJet3 P a U t r - (-projP (gJet2 P a U t) r)) := by
  obtain ⟨C1, hC1, hB1⟩ := opB_jet2_taylor P (by norm_num : (0 : ℝ) ≤ 2 / 3)
  obtain ⟨C2, hC2, hB2⟩ := opB_jet2_taylor P (by norm_num : (0 : ℝ) ≤ 4 / 3)
  obtain ⟨C3, hC3, hB3⟩ := opB_jet2_taylor P (by norm_num : (0 : ℝ) ≤ 2)
  let K1 : ℝ := C1 * (2 * C_amp)
  let Kg1 : ℝ := 8 * (2 * C_amp) * K1
  let K2 : ℝ := C2 * Kg1
  let Kg2 : ℝ := 8 * (2 * C_amp) * K2 + (1 / 2) * (8 * (2 * C_amp) * (8 * K1 * K1))
  let K3 : ℝ := C3 * Kg2
  let C_J : ℝ := max 1 (K1 + K2 + K3)
  have hCamp_nn : 0 ≤ C_amp := by unfold C_amp; positivity
  have hK1_nn : 0 ≤ K1 := (by positivity); have hKg1_nn : 0 ≤ Kg1 := (by positivity)
  have hK2_nn : 0 ≤ K2 := (by positivity); have hKg2_nn : 0 ≤ Kg2 := (by positivity)
  have hK3_nn : 0 ≤ K3 := (by positivity)
  have hK1_le : K1 ≤ C_J := (le_max_right _ _).trans' (by linarith)
  have hK2_le : K2 ≤ C_J := (le_max_right _ _).trans' (by linarith)
  have hK3_le : K3 ≤ C_J := (le_max_right _ _).trans' (by linarith)
  refine ⟨C_J, le_max_left _ _, ?_⟩
  intro a b R_u ha ha1 hb hab hRu hsmall
  have hmonoS : ∀ {d C' : ℝ} {f : UJet → ℂ → ℂ}, C' ≤ C_J →
      StarValSpec a b R_u d C' f → StarValSpec a b R_u d C_J f := fun hle hf =>
    ⟨hf.hC.trans hle, fun {_} hU => hf.cont hU, fun {_} hU => hf.diff hU,
      fun {_} hU t ht => (hf.val hU t ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _)) (tailL_pos ha.le t).le),
      fun {_ _ _} hU₁ hU₂ hM hD t ht => (hf.var hU₁ hU₂ hM hD t ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM)
          (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _)) (tailL_pos ha.le t).le)⟩
  have hmonoJ : ∀ {d C' : ℝ} {p q : ℂ} {f f' f'' : UJet → ℂ → ℂ}, C' ≤ C_J →
      Jet2Spec a b R_u d C' p q f f' f'' → Jet2Spec a b R_u d C_J p q f f' f'' := fun hle hf =>
    ⟨hf.hC.trans hle,
      hf.end_pos.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ha.le _)),
      hf.end_neg.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ha.le _)),
      fun {_} hU => hf.cont hU, fun {_} hU => hf.deriv hU,
      fun {_} hU t ht => ⟨(hf.val hU t ht).1.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _)),
        (hf.val hU t ht).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _)) (tailL_pos ha.le t).le),
        (hf.val hU t ht).2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _)) (tailL_pos ha.le t).le)⟩,
      fun {_} hU t ht hat => (hf.tail_p hU t ht hat).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ha.le _)) (tailL_pos ha.le t).le),
      fun {_} hU t ht hat => (hf.tail_n hU t ht hat).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ha.le _)) (tailL_pos ha.le t).le),
      fun {_ _ _} hU₁ hU₂ hM hD t ht => ⟨(hf.var hU₁ hU₂ hM hD t ht).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM) (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _)) (tailL_pos ha.le t).le),
        (hf.var hU₁ hU₂ hM hD t ht).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM) (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _)) (tailL_pos ha.le t).le),
        (hf.var hU₁ hU₂ hM hD t ht).2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM) (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _)) (tailL_pos ha.le t).le)⟩⟩
  have hnegS : ∀ {d C' : ℝ} {f : UJet → ℂ → ℂ},
      StarValSpec a b R_u d C' f → StarValSpec a b R_u d C' (fun U t => -f U t) := fun hf => by
    have h := hf.const_mul (-1 : ℂ); rw [norm_neg, norm_one, one_mul] at h; simpa only [neg_one_mul] using h
  have hnegJ : ∀ {d C' : ℝ} {p q : ℂ} {f f' f'' : UJet → ℂ → ℂ},
      Jet2Spec a b R_u d C' p q f f' f'' →
      Jet2Spec a b R_u d C' (-p) (-q) (fun U t => -f U t) (fun U t => -f' U t) (fun U t => -f'' U t) := fun hf => by
    have h := hf.const_mul (-1 : ℂ); rw [norm_neg, norm_one, one_mul] at h; simpa only [neg_one_mul] using h
  have hs1 := hB1 ha ha1 hb hab (fun s => (fp_jets ha hb hab hRu hsmall s).1)
  have hv1 : ∀ s : ZMod 3, Jet2Spec a b R_u ((2 : ℝ) / 3) K1
      (vf1 (endExp 1 a) (endExp (-1) a) s) (vf1 (endExp (-1) a) (endExp 1 a) s)
      (fun U t => vJet1 P a U t s) (fun U t => vJet1' P a U t s) (fun U t => vJet1'' P a U t s) :=
    fun s => hnegJ (hs1 s).1
  have hg1 : ∀ s : ZMod 3, Jet2Spec a b R_u ((4 : ℝ) / 3) Kg1
      (fp1 (endExp 1 a) (endExp (-1) a) s * vf1 (endExp 1 a) (endExp (-1) a) s)
      (fp1 (endExp (-1) a) (endExp 1 a) s * vf1 (endExp (-1) a) (endExp 1 a) s)
      (fun U t => gJet1 P a U t s) (fun U t => gJet1' P a U t s) (fun U t => gJet1'' P a U t s) := fun s => by
    have hm := (fp_jets ha hb hab hRu hsmall s).2.1.mul ha hb hab (hv1 s)
    rwa [show (2 : ℝ) / 3 + 2 / 3 = 4 / 3 by norm_num] at hm
  have hs2 := hB2 ha ha1 hb hab hg1
  have hv2 : ∀ s : ZMod 3, Jet2Spec a b R_u ((4 : ℝ) / 3) K2
      (vf2 (endExp 1 a) (endExp (-1) a) s) (vf2 (endExp (-1) a) (endExp 1 a) s)
      (fun U t => vJet2 P a U t s) (fun U t => vJet2' P a U t s) (fun U t => vJet2'' P a U t s) :=
    fun s => hnegJ (hs2 s).1
  have hg2 : ∀ s : ZMod 3, Jet2Spec a b R_u 2 Kg2
      (fp1 (endExp 1 a) (endExp (-1) a) s * vf2 (endExp 1 a) (endExp (-1) a) s +
        (1 / 2 : ℂ) * fp2 (endExp 1 a) (endExp (-1) a) s * (vf1 (endExp 1 a) (endExp (-1) a) s) ^ 2)
      (fp1 (endExp (-1) a) (endExp 1 a) s * vf2 (endExp (-1) a) (endExp 1 a) s +
        (1 / 2 : ℂ) * fp2 (endExp (-1) a) (endExp 1 a) s * (vf1 (endExp (-1) a) (endExp 1 a) s) ^ 2)
      (fun U t => gJet2 P a U t s) (fun U t => gJet2' P a U t s) (fun U t => gJet2'' P a U t s) := fun s => by
    have ht1 := (fp_jets ha hb hab hRu hsmall s).2.1.mul ha hb hab (hv2 s)
    rw [show (2 : ℝ) / 3 + 4 / 3 = 2 by norm_num] at ht1
    have hv1sq := (hv1 s).mul ha hb hab (hv1 s)
    rw [show (2 : ℝ) / 3 + 2 / 3 = 4 / 3 by norm_num] at hv1sq
    have ht2 := ((fp_jets ha hb hab hRu hsmall s).2.2.1.mul ha hb hab hv1sq).const_mul (1 / 2 : ℂ)
    rw [show (2 : ℝ) / 3 + 4 / 3 = 2 by norm_num, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at ht2
    have hsum := ht1.add ht2
    have he1 : ∀ A B : ℂ, fp1 A B s * vf2 A B s + (1 / 2 : ℂ) * (fp2 A B s * (vf1 A B s * vf1 A B s)) =
        fp1 A B s * vf2 A B s + (1 / 2 : ℂ) * fp2 A B s * (vf1 A B s) ^ 2 := fun A B => by ring
    rw [he1, he1] at hsum; exact hsum
  have hs3 := hB3 ha ha1 hb hab hg2
  intro r
  refine ⟨hmonoJ hK1_le (hv1 r),
    hmonoS hK1_le (by
      have h := hnegS (hs1 r).2.1; rw [show (2 : ℝ) / 3 + 1 = 5 / 3 by norm_num] at h
      have heq : (fun U t => -(opB P (fp0U a U) t r - projP (fp0U a U t) r)) =
          (fun U t => vJet1 P a U t r - (-projP (fp0U a U t) r)) := by ext U t; unfold vJet1; ring
      rwa [heq] at h),
    hmonoS hK1_le (by
      have h := hnegS (hs1 r).2.2.1; rw [show (2 : ℝ) / 3 + 2 = 8 / 3 by norm_num] at h
      have heq : (fun U t => -(opB P (fp0U' a U) t r - projP (fp0U' a U t) r)) =
          (fun U t => vJet1' P a U t r - (-projP (fp0U' a U t) r)) := by ext U t; unfold vJet1'; ring
      rwa [heq] at h),
    hmonoS hK1_le (by
      have h := hnegS (hs1 r).2.2.2; rw [show (2 : ℝ) / 3 + 2 = 8 / 3 by norm_num] at h
      have heq : (fun U t => -(opB P (fp0U a U) t r - projP (fp0U a U t) r - skewQ eps (fp0U' a U t) r)) =
          (fun U t => vJet1 P a U t r - (-projP (fp0U a U t) r - skewQ eps (fp0U' a U t) r)) := by
        ext U t; unfold vJet1; ring
      rwa [heq] at h),
    hmonoJ hK2_le (hv2 r),
    hmonoS hK2_le (by
      have h := hnegS (hs2 r).2.1; rw [show (4 : ℝ) / 3 + 1 = 7 / 3 by norm_num] at h
      have heq : (fun U t => -(opB P (gJet1 P a U) t r - projP (gJet1 P a U t) r)) =
          (fun U t => vJet2 P a U t r - (-projP (gJet1 P a U t) r)) := by ext U t; unfold vJet2; ring
      rwa [heq] at h),
    hmonoS hK2_le (by
      have h := hnegS (hs2 r).2.2.2; rw [show (4 : ℝ) / 3 + 2 = 10 / 3 by norm_num] at h
      have heq : (fun U t => -(opB P (gJet1 P a U) t r - projP (gJet1 P a U t) r - skewQ eps (gJet1' P a U t) r)) =
          (fun U t => vJet2 P a U t r - (-projP (gJet1 P a U t) r - skewQ eps (gJet1' P a U t) r)) := by
        ext U t; unfold vJet2; ring
      rwa [heq] at h),
    hmonoJ hK3_le (hnegJ (hs3 r).1),
    hmonoS hK3_le (by
      have h := hnegS (hs3 r).2.1; rw [show (2 : ℝ) + 1 = 3 by norm_num] at h
      have heq : (fun U t => -(opB P (gJet2 P a U) t r - projP (gJet2 P a U t) r)) =
          (fun U t => vJet3 P a U t r - (-projP (gJet2 P a U t) r)) := by ext U t; unfold vJet3; ring
      rwa [heq] at h)⟩

/-! ## 3. `opB_add_eq` and direct 3-step `EndValSpec` bootstrap -/

lemma opB_add_eq {eps a b M : ℝ} (P : ModifiedKernelPack eps) {F₁ F₂ : ℂ → ZMod 3 → ℂ}
    (hM : 0 ≤ M)
    (hc₁ : ∀ s, ContinuousOn (fun z => F₁ z s) (stripS a b))
    (hc₂ : ∀ s, ContinuousOn (fun z => F₂ z s) (stripS a b))
    (hb₁ : ∀ z ∈ stripS a b, ∀ s, ‖F₁ z s‖ ≤ M)
    (hb₂ : ∀ z ∈ stripS a b, ∀ s, ‖F₂ z s‖ ≤ M)
    {t : ℂ} (ht : t ∈ stripS a b) (r : ZMod 3) :
    opB P F₁ t r + opB P F₂ t r = opB P (fun z s => F₁ z s + F₂ z s) t r := by
  have hneg_b : opB P (fun z s => -F₂ z s) t r = -opB P F₂ t r := by
    have h0 := opB_sub_eq P (F₁ := fun _ _ => 0) (F₂ := F₂)
      (fun _ => continuousOn_const) hc₂ (fun _ _ _ => by simpa using hM) hb₂ ht r
    have hz0 : opB P (fun _ _ => 0) t r = 0 := by
      rw [(opB_props P (fun _ _ => (0 : ℂ))).2.2.1]; dsimp [projP, avg3]; ring
    rw [hz0, zero_sub] at h0; simpa only [zero_sub] using h0.symm
  have hs := opB_sub_eq P (F₁ := F₁) (F₂ := fun z s => -F₂ z s) hc₁
    (fun s => (hc₂ s).neg) hb₁ (fun z hz s => by simpa [norm_neg] using hb₂ z hz s) ht r
  rw [hneg_b] at hs; simpa only [sub_neg_eq_add] using hs

lemma EndValSpec.unif_bound {a b R_u d C : ℝ} {p q : ℂ} {f : UJet → ℂ → ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2) (hd : 0 ≤ d)
    (hf : EndValSpec a b R_u d C p q f) {U : UJet} (hU : MemUBall a b R_u U)
    {z : ℂ} (hz : z ∈ stripS a b) : ‖f U z‖ ≤ C := by
  have hr1 : 1 ≤ rhoS a z := hb.trans (b_le_rhoS ha hab hz)
  exact ((hf.val hU z hz).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 (neg_nonpos.mpr hd)) hf.hC)).trans_eq
    (by rw [Real.one_rpow, mul_one])

theorem vSol_jet3_bootstrap {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ (b_v C_v C_B : ℝ), 1024 ≤ b_v ∧ 1 ≤ C_v ∧ 1 ≤ C_B ∧
      ∀ {a b R_u : ℝ}, 0 < a → b_v ≤ b → a * b ≤ 1 / 2 → 0 ≤ R_u →
        R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 →
        (∀ r : ZMod 3, EndValSpec a b R_u ((2 : ℝ) / 3) C_v (vEndPos a r) (vEndNeg a r)
          (fun U t => vSol P a U t r)) ∧
        (∀ r : ZMod 3, EndValSpec a b R_u ((4 : ℝ) / 3) C_B
          (vEndPos a r - vf1 (endExp 1 a) (endExp (-1) a) r)
          (vEndNeg a r - vf1 (endExp (-1) a) (endExp 1 a) r)
          (fun U t => vSol P a U t r - vJet1 P a U t r)) ∧
        (∀ r : ZMod 3, EndValSpec a b R_u 2 C_B
          (vEndPos a r - (vf1 (endExp 1 a) (endExp (-1) a) r + vf2 (endExp 1 a) (endExp (-1) a) r))
          (vEndNeg a r - (vf1 (endExp (-1) a) (endExp 1 a) r + vf2 (endExp (-1) a) (endExp 1 a) r))
          (fun U t => vSol P a U t r - (vJet1 P a U t r + vJet2 P a U t r))) ∧
        (∀ r : ZMod 3, EndValSpec a b R_u ((8 : ℝ) / 3) C_B
          (vEndPos a r - (vf1 (endExp 1 a) (endExp (-1) a) r + vf2 (endExp 1 a) (endExp (-1) a) r +
            vf3 (endExp 1 a) (endExp (-1) a) r))
          (vEndNeg a r - (vf1 (endExp (-1) a) (endExp 1 a) r + vf2 (endExp (-1) a) (endExp 1 a) r +
            vf3 (endExp (-1) a) (endExp 1 a) r))
          (fun U t => vSol P a U t r - (vJet1 P a U t r + vJet2 P a U t r + vJet3 P a U t r))) ∧
        (∀ r : ZMod 3, EndValSpec a b R_u ((10 : ℝ) / 3) C_B
          (fpRem4 (endExp 1 a) (endExp (-1) a) r (vEndPos a r))
          (fpRem4 (endExp (-1) a) (endExp 1 a) r (vEndNeg a r))
          (fun U t => fpRem4 (ampA a U t) (ampB a U t) r (vSol P a U t r))) := by
  obtain ⟨b_v, C_v, hbv1024, hCv1, hv_all⟩ := vSol_exists_endVal_and_symm P
  obtain ⟨C_J, hCJ1, hJ_all⟩ := vJet123_specs P
  obtain ⟨CB4, hCB4, hB4⟩ := opB_endVal P (by norm_num : (0 : ℝ) ≤ 4 / 3)
  obtain ⟨CB6, hCB6, hB6⟩ := opB_endVal P (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨CB8, hCB8, hB8⟩ := opB_endVal P (by norm_num : (0 : ℝ) ≤ 8 / 3)
  have hCamp_nn : 0 ≤ C_amp := by unfold C_amp; positivity
  let C_rem4 : ℝ := 2 * C_amp * (5 * C_v ^ 4) + 2 * C_amp * (5 * C_v ^ 4)
  let C_t1 : ℝ := 2 * (2 * C_amp) * C_v
  let C_t2 : ℝ := (1 / 2) * (2 * (2 * C_amp) * (2 * C_v * C_v))
  let C_t3 : ℝ := (1 / 6) * (2 * (2 * C_amp) * (2 * C_v * (2 * C_v * C_v)))
  let C_d1 : ℝ := CB4 * (C_t1 + C_t2 + C_t3 + C_rem4)
  let C_d2 : ℝ := CB6 * (2 * (2 * C_amp) * C_d1 + C_t2 + C_t3 + C_rem4)
  let C_d3 : ℝ := CB8 * (2 * (2 * C_amp) * C_d2 + (1 / 2) * (2 * (2 * C_amp) * (2 * C_d1 * (C_v + C_J))) +
    C_t3 + C_rem4)
  let C_B : ℝ := max 1 (C_rem4 + C_d1 + C_d2 + C_d3)
  have hnn : 0 ≤ C_rem4 ∧ 0 ≤ C_t1 ∧ 0 ≤ C_t2 ∧ 0 ≤ C_t3 ∧ 0 ≤ C_d1 ∧ 0 ≤ C_d2 ∧ 0 ≤ C_d3 :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  refine ⟨b_v, C_v, C_B, hbv1024, hCv1, le_max_left _ _, ?_⟩
  intro a b R_u ha hbv hab hRu hsmall
  have hb1024 : 1024 ≤ b := hbv1024.trans hbv; have hb1 : 1 ≤ b := by linarith
  obtain ⟨ha1, hK64⟩ := a_rpow_small_of_b_ge_1024 ha hb1024 hab
  obtain ⟨hv_ev, hv_rest⟩ := hv_all ha hbv hab hRu hsmall
  obtain ⟨hAJ, hBJ⟩ := ampA_ampB_jet2 ha hb1 hab hRu hsmall
  have hAE := hAJ.toEndVal; have hBE := hBJ.toEndVal
  have hfp := fun s => fp_jets ha hb1 hab hRu hsmall s
  have hJ := hJ_all ha ha1 hb1 hab hRu hsmall
  have hp1 : ∀ s : ZMod 3, ‖vEndPos a s‖ ≤ 1 := fun s => by
    dsimp [vEndPos]
    exact (norm_le_pi_norm _ s).trans (by simpa [mem_closedBall, dist_zero_right] using (vFrozen_spec hK64 (by simp)).1)
  have hn1 : ∀ s : ZMod 3, ‖vEndNeg a s‖ ≤ 1 := fun s => by
    dsimp [vEndNeg]
    exact (norm_le_pi_norm _ s).trans (by simpa [mem_closedBall, dist_zero_right] using (vFrozen_spec hK64 (by simp)).1)
  have hrem4 : ∀ s : ZMod 3, EndValSpec a b R_u ((10 : ℝ) / 3) C_rem4
      (fpRem4 (endExp 1 a) (endExp (-1) a) s (vEndPos a s))
      (fpRem4 (endExp (-1) a) (endExp 1 a) s (vEndNeg a s))
      (fun U t => fpRem4 (ampA a U t) (ampB a U t) s (vSol P a U t s)) := fun s => by
    have he_p := (hv_ev s).comp_expRem4 (Or.inl rfl) ha hb1 hab (hp1 s) (hn1 s) (fun {_} hU t ht => (hv_rest hU).1 t ht s)
    have he_m := (hv_ev s).comp_expRem4 (Or.inr rfl) ha hb1 hab (hp1 s) (hn1 s) (fun {_} hU t ht => (hv_rest hU).1 t ht s)
    rw [show 4 * ((2 : ℝ) / 3) = 8 / 3 by norm_num] at he_p he_m
    have h1 := (hAE.const_mul (eMode3 s)).mul ha hb1 hab he_p
    have h2 := (hBE.const_mul (eMode3 (-s))).mul ha hb1 hab he_m
    rw [norm_eMode3, one_mul, show (2 : ℝ) / 3 + 8 / 3 = 10 / 3 by norm_num] at h1 h2
    have hsub := (h1.sub h2).const_mul Complex.I; rw [Complex.norm_I, one_mul] at hsub
    simpa [fpRem4, one_mul, neg_one_mul] using hsub
  have hneg_opB : ∀ {d C' : ℝ} {p q : ZMod 3 → ℂ} {F : UJet → ℂ → ZMod 3 → ℂ},
      (∀ s, EndValSpec a b R_u d C' (p s) (q s) (fun U t => F U t s)) →
      ∀ {C_op : ℝ},
      (∀ {C'' : ℝ} {p' q' : ZMod 3 → ℂ} {G : UJet → ℂ → ZMod 3 → ℂ},
        (∀ s, EndValSpec a b R_u d C'' (p' s) (q' s) (fun U t => G U t s)) →
        ∀ r, EndValSpec a b R_u d (C_op * C'') (projP p' r) (projP q' r) (fun U t => opB P (G U) t r)) →
      ∀ r, EndValSpec a b R_u d (C_op * C') (-projP p r) (-projP q r) (fun U t => -opB P (F U) t r) := by
    intro d C' p q F hF C_op hop r
    have h := (hop hF r).const_mul (-1 : ℂ); rw [norm_neg, norm_one, one_mul] at h
    simpa only [neg_one_mul] using h
  have hfp_sub_opB : ∀ {H : UJet → ℂ → ZMod 3 → ℂ} {p q : ZMod 3 → ℂ} {d C' : ℝ},
      0 ≤ d → (∀ s, EndValSpec a b R_u d C' (p s) (q s) (fun U t => H U t s)) →
      ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b, ∀ r : ZMod 3,
      vSol P a U t r - (-opB P (H U) t r) =
        -opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (vSol P a U z s) - H U z s) t r := by
    intro H p q d C' hd hH U hU t ht r
    have hc1 : ∀ s, ContinuousOn (fun z => forcePair (ampA a U z) (ampB a U z) s (vSol P a U z s)) (stripS a b) := fun s => by
      unfold forcePair
      exact continuousOn_const.mul
        (((continuousOn_const.mul (hAE.cont hU)).mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ((hv_ev s).cont hU)))).sub
        ((continuousOn_const.mul (hBE.cont hU)).mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ((hv_ev s).cont hU)))))
    have hb1' : ∀ z ∈ stripS a b, ∀ s, ‖forcePair (ampA a U z) (ampB a U z) s (vSol P a U z s)‖ ≤ 8 * C_amp + C' := fun z hz s => by
      have h1 := norm_forcePair_le (A := ampA a U z) (B := ampB a U z) (r := s) ((hv_rest hU).1 z hz s)
      have ha_u := hAE.unif_bound ha hb1 hab (by norm_num) hU hz
      have hb_u := hBE.unif_bound ha hb1 hab (by norm_num) hU hz
      linarith [(hH 0).hC]
    have hb2' : ∀ z ∈ stripS a b, ∀ s, ‖H U z s‖ ≤ 8 * C_amp + C' := fun z hz s =>
      ((hH s).unif_bound ha hb1 hab hd hU hz).trans (by linarith)
    rw [(hv_rest hU).2.2.1 t ht r, vStep, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
      show opB P (H U) t r - opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (vSol P a U z s)) t r =
        -(opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (vSol P a U z s)) t r - opB P (H U) t r) by ring,
      opB_sub_eq P hc1 (fun s => (hH s).cont hU) hb1' hb2' ht r]
  have ht1 : ∀ s, EndValSpec a b R_u ((4 : ℝ) / 3) C_t1
      (fp1 (endExp 1 a) (endExp (-1) a) s * vEndPos a s) (fp1 (endExp (-1) a) (endExp 1 a) s * vEndNeg a s)
      (fun U t => fp1U a U t s * vSol P a U t s) := fun s => by
    have h := (hfp s).2.1.toEndVal.mul ha hb1 hab (hv_ev s)
    rwa [show (2 : ℝ) / 3 + 2 / 3 = 4 / 3 by norm_num] at h
  have hvsq : ∀ s, EndValSpec a b R_u ((4 : ℝ) / 3) (2 * C_v * C_v)
      ((vEndPos a s) ^ 2) ((vEndNeg a s) ^ 2) (fun U t => (vSol P a U t s) ^ 2) := fun s => by
    have h := (hv_ev s).mul ha hb1 hab (hv_ev s)
    rw [show (2 : ℝ) / 3 + 2 / 3 = 4 / 3 by norm_num] at h; simpa only [sq] using h
  have ht2 : ∀ s, EndValSpec a b R_u 2 C_t2
      ((1 / 2 : ℂ) * (fp2 (endExp 1 a) (endExp (-1) a) s * (vEndPos a s) ^ 2))
      ((1 / 2 : ℂ) * (fp2 (endExp (-1) a) (endExp 1 a) s * (vEndNeg a s) ^ 2))
      (fun U t => (1 / 2 : ℂ) * (fp2U a U t s * (vSol P a U t s) ^ 2)) := fun s => by
    have h := ((hfp s).2.2.1.toEndVal.mul ha hb1 hab (hvsq s)).const_mul (1 / 2 : ℂ)
    rwa [show (2 : ℝ) / 3 + 4 / 3 = 2 by norm_num, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h
  have hvcub : ∀ s, EndValSpec a b R_u 2 (2 * C_v * (2 * C_v * C_v))
      ((vEndPos a s) ^ 3) ((vEndNeg a s) ^ 3) (fun U t => (vSol P a U t s) ^ 3) := fun s => by
    have h := (hv_ev s).mul ha hb1 hab (hvsq s)
    rw [show (2 : ℝ) / 3 + 4 / 3 = 2 by norm_num] at h; simpa only [pow_succ'] using h
  have ht3 : ∀ s, EndValSpec a b R_u ((8 : ℝ) / 3) C_t3
      ((1 / 6 : ℂ) * (fp3 (endExp 1 a) (endExp (-1) a) s * (vEndPos a s) ^ 3))
      ((1 / 6 : ℂ) * (fp3 (endExp (-1) a) (endExp 1 a) s * (vEndNeg a s) ^ 3))
      (fun U t => (1 / 6 : ℂ) * (fp3U a U t s * (vSol P a U t s) ^ 3)) := fun s => by
    have h := ((hfp s).2.2.2.mul ha hb1 hab (hvcub s)).const_mul (1 / 6 : ℂ)
    rwa [show (2 : ℝ) / 3 + 2 = 8 / 3 by norm_num, show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num] at h
  have hcongr : ∀ {d C' : ℝ} {p q : ℂ} {f g : UJet → ℂ → ℂ},
      EndValSpec a b R_u d C' p q f →
      (∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b, g U t = f U t) →
      EndValSpec a b R_u d C' p q g := fun hf heq =>
    ⟨hf.hC, hf.end_pos, hf.end_neg,
      fun {_} hU => (hf.cont hU).congr fun t ht => heq hU t ht,
      fun {_} hU => (hf.holo hU).congr fun t ht => heq hU t ((openStripS_props ha hab).2.2.2.2 ht),
      fun {_} hU t ht => by rw [heq hU t ht]; exact hf.val hU t ht,
      fun {_} hU t ht hat => by rw [heq hU t ht]; exact hf.tail_p hU t ht hat,
      fun {_} hU t ht hat => by rw [heq hU t ht]; exact hf.tail_n hU t ht hat,
      fun {_ _ _} hU₁ hU₂ hM hD t ht => by rw [heq hU₁ t ht, heq hU₂ t ht]; exact hf.var hU₁ hU₂ hM hD t ht⟩
  have hvend_fix_p : ∀ r, vEndPos a r = -projP (fun s => forcePair (endExp 1 a) (endExp (-1) a) s (vEndPos a s)) r := fun r => by
    have h := congrFun (vFrozen_spec hK64 (by simp : |((Real.pi / 3 : ℂ)).im| ≤ 1)).2 r
    dsimp [vEndPos, frozenStep] at h ⊢; rw [← h]; congr 2; ext s; exact (forcePair_endExp_eq_frozenForce a s (vEndPos a)).1.symm
  have hvend_fix_n : ∀ r, vEndNeg a r = -projP (fun s => forcePair (endExp (-1) a) (endExp 1 a) s (vEndNeg a s)) r := fun r => by
    have h := congrFun (vFrozen_spec hK64 (by simp : |(-(Real.pi / 3 : ℂ)).im| ≤ 1)).2 r
    dsimp [vEndNeg, frozenStep] at h ⊢; rw [← h]; congr 2; ext s; exact (forcePair_endExp_eq_frozenForce a s (vEndNeg a)).2.symm
  have hproj_sub : ∀ u v : ZMod 3 → ℂ, ∀ r, -projP u r - (-projP v r) = -projP (fun s => u s - v s) r :=
    fun u v r => by rw [projP_sub, neg_sub, neg_sub_neg]
  have hg1_e : ∀ s, EndValSpec a b R_u ((4 : ℝ) / 3) (2 * (2 * C_amp) * C_J)
      (fp1 (endExp 1 a) (endExp (-1) a) s * vf1 (endExp 1 a) (endExp (-1) a) s)
      (fp1 (endExp (-1) a) (endExp 1 a) s * vf1 (endExp (-1) a) (endExp 1 a) s)
      (fun U t => gJet1 P a U t s) := fun s => by
    have h := (hfp s).2.1.toEndVal.mul ha hb1 hab (hJ s).1.toEndVal
    rwa [show (2 : ℝ) / 3 + 2 / 3 = 4 / 3 by norm_num] at h
  have hg2_e : ∀ s, EndValSpec a b R_u 2 (2 * (2 * C_amp) * C_J + (1 / 2) * (2 * (2 * C_amp) * (2 * C_J * C_J)))
      (fp1 (endExp 1 a) (endExp (-1) a) s * vf2 (endExp 1 a) (endExp (-1) a) s +
        (1 / 2 : ℂ) * (fp2 (endExp 1 a) (endExp (-1) a) s * (vf1 (endExp 1 a) (endExp (-1) a) s * vf1 (endExp 1 a) (endExp (-1) a) s)))
      (fp1 (endExp (-1) a) (endExp 1 a) s * vf2 (endExp (-1) a) (endExp 1 a) s +
        (1 / 2 : ℂ) * (fp2 (endExp (-1) a) (endExp 1 a) s * (vf1 (endExp (-1) a) (endExp 1 a) s * vf1 (endExp (-1) a) (endExp 1 a) s)))
      (fun U t => gJet2 P a U t s) := fun s => by
    have h1 := (hfp s).2.1.toEndVal.mul ha hb1 hab (hJ s).2.2.2.2.1.toEndVal
    rw [show (2 : ℝ) / 3 + 4 / 3 = 2 by norm_num] at h1
    have hv1sq := (hJ s).1.toEndVal.mul ha hb1 hab (hJ s).1.toEndVal
    rw [show (2 : ℝ) / 3 + 2 / 3 = 4 / 3 by norm_num] at hv1sq
    have h2 := ((hfp s).2.2.1.toEndVal.mul ha hb1 hab hv1sq).const_mul (1 / 2 : ℂ)
    rw [show (2 : ℝ) / 3 + 4 / 3 = 2 by norm_num, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h2
    exact h1.add h2
  -- Step 1: `vSol - vJet1` in `EndValSpec (4 / 3)`
  have hd1 : ∀ r, EndValSpec a b R_u ((4 : ℝ) / 3) C_d1
      (vEndPos a r - vf1 (endExp 1 a) (endExp (-1) a) r)
      (vEndNeg a r - vf1 (endExp (-1) a) (endExp 1 a) r)
      (fun U t => vSol P a U t r - vJet1 P a U t r) := by
    have hrhs : ∀ s, EndValSpec a b R_u ((4 : ℝ) / 3) (C_t1 + C_t2 + C_t3 + C_rem4)
        (forcePair (endExp 1 a) (endExp (-1) a) s (vEndPos a s) - fp0 (endExp 1 a) (endExp (-1) a) s)
        (forcePair (endExp (-1) a) (endExp 1 a) s (vEndNeg a s) - fp0 (endExp (-1) a) (endExp 1 a) s)
        (fun U t => forcePair (ampA a U t) (ampB a U t) s (vSol P a U t s) - fp0U a U t s) := fun s => by
      have hsum := (((ht1 s).add ((ht2 s).mono_order ha ha1 hb1 hab (by norm_num))).add
        ((ht3 s).mono_order ha ha1 hb1 hab (by norm_num))).add ((hrem4 s).mono_order ha ha1 hb1 hab (by norm_num))
      have heq_fp : ∀ A B w : ℂ, fp1 A B s * w + (1 / 2 : ℂ) * (fp2 A B s * w ^ 2) +
          (1 / 6 : ℂ) * (fp3 A B s * w ^ 3) + fpRem4 A B s w = forcePair A B s w - fp0 A B s := fun A B w => by
        rw [forcePair_eq_taylor3_add_fpRem4]; ring
      rw [heq_fp, heq_fp] at hsum; exact hcongr hsum fun {_} _ t _ => (heq_fp _ _ _).symm
    intro r
    have hop := hneg_opB hrhs (fun hG => hB4 ha ha1 hb1 hab hG) r
    have hp_eq : -projP (fun s => forcePair (endExp 1 a) (endExp (-1) a) s (vEndPos a s) - fp0 (endExp 1 a) (endExp (-1) a) s) r =
        vEndPos a r - vf1 (endExp 1 a) (endExp (-1) a) r := by rw [← hproj_sub, ← hvend_fix_p r]; rfl
    have hn_eq : -projP (fun s => forcePair (endExp (-1) a) (endExp 1 a) s (vEndNeg a s) - fp0 (endExp (-1) a) (endExp 1 a) s) r =
        vEndNeg a r - vf1 (endExp (-1) a) (endExp 1 a) r := by rw [← hproj_sub, ← hvend_fix_n r]; rfl
    rw [hp_eq, hn_eq] at hop
    exact hcongr hop fun {U} hU t ht => hfp_sub_opB (by norm_num) (fun s => (hfp s).1.toEndVal) hU t ht r
  -- Step 2: `vSol - (vJet1 + vJet2)` in `EndValSpec 2`
  have hd2 : ∀ r, EndValSpec a b R_u 2 C_d2
      (vEndPos a r - (vf1 (endExp 1 a) (endExp (-1) a) r + vf2 (endExp 1 a) (endExp (-1) a) r))
      (vEndNeg a r - (vf1 (endExp (-1) a) (endExp 1 a) r + vf2 (endExp (-1) a) (endExp 1 a) r))
      (fun U t => vSol P a U t r - (vJet1 P a U t r + vJet2 P a U t r)) := by
    have hH := fun s => (hfp s).1.toEndVal.add ((hg1_e s).mono_order ha ha1 hb1 hab (by norm_num))
    have hrhs : ∀ s, EndValSpec a b R_u 2 (2 * (2 * C_amp) * C_d1 + C_t2 + C_t3 + C_rem4)
        (forcePair (endExp 1 a) (endExp (-1) a) s (vEndPos a s) -
          (fp0 (endExp 1 a) (endExp (-1) a) s + fp1 (endExp 1 a) (endExp (-1) a) s * vf1 (endExp 1 a) (endExp (-1) a) s))
        (forcePair (endExp (-1) a) (endExp 1 a) s (vEndNeg a s) -
          (fp0 (endExp (-1) a) (endExp 1 a) s + fp1 (endExp (-1) a) (endExp 1 a) s * vf1 (endExp (-1) a) (endExp 1 a) s))
        (fun U t => forcePair (ampA a U t) (ampB a U t) s (vSol P a U t s) - (fp0U a U t s + gJet1 P a U t s)) := fun s => by
      have ha1' := (hfp s).2.1.toEndVal.mul ha hb1 hab (hd1 s)
      rw [show (2 : ℝ) / 3 + 4 / 3 = 2 by norm_num] at ha1'
      have hsum := ((ha1'.add (ht2 s)).add ((ht3 s).mono_order ha ha1 hb1 hab (by norm_num))).add
        ((hrem4 s).mono_order ha ha1 hb1 hab (by norm_num))
      have heq_fp : ∀ A B w u1 : ℂ, fp1 A B s * (w - u1) + (1 / 2 : ℂ) * (fp2 A B s * w ^ 2) +
          (1 / 6 : ℂ) * (fp3 A B s * w ^ 3) + fpRem4 A B s w =
          forcePair A B s w - (fp0 A B s + fp1 A B s * u1) := fun A B w u1 => by
        rw [forcePair_eq_taylor3_add_fpRem4]; ring
      rw [heq_fp, heq_fp] at hsum; exact hcongr hsum fun {_} _ t _ => (heq_fp _ _ _ _).symm
    intro r
    have hop := hneg_opB hrhs (fun hG => hB6 ha ha1 hb1 hab hG) r
    have hp_eq : -projP (fun s => forcePair (endExp 1 a) (endExp (-1) a) s (vEndPos a s) -
          (fp0 (endExp 1 a) (endExp (-1) a) s + fp1 (endExp 1 a) (endExp (-1) a) s * vf1 (endExp 1 a) (endExp (-1) a) s)) r =
        vEndPos a r - (vf1 (endExp 1 a) (endExp (-1) a) r + vf2 (endExp 1 a) (endExp (-1) a) r) := by
      rw [← hproj_sub, ← hvend_fix_p r, projP_add, neg_add]
      rfl
    have hn_eq : -projP (fun s => forcePair (endExp (-1) a) (endExp 1 a) s (vEndNeg a s) -
          (fp0 (endExp (-1) a) (endExp 1 a) s + fp1 (endExp (-1) a) (endExp 1 a) s * vf1 (endExp (-1) a) (endExp 1 a) s)) r =
        vEndNeg a r - (vf1 (endExp (-1) a) (endExp 1 a) r + vf2 (endExp (-1) a) (endExp 1 a) r) := by
      rw [← hproj_sub, ← hvend_fix_n r, projP_add, neg_add]
      rfl
    rw [hp_eq, hn_eq] at hop
    refine hcongr hop fun {U} hU t ht => ?_
    have hadd := opB_add_eq P (M := 2 * C_amp + 2 * (2 * C_amp) * C_J) (by positivity)
      (fun s => (hfp s).1.toEndVal.cont hU) (fun s => (hg1_e s).cont hU)
      (fun z hz s => ((hfp s).1.toEndVal.unif_bound ha hb1 hab (by norm_num) hU hz).trans
        (by have : 0 ≤ 2 * (2 * C_amp) * C_J := (by positivity); linarith))
      (fun z hz s => ((hg1_e s).unif_bound ha hb1 hab (by norm_num) hU hz).trans (by linarith)) ht r
    have hv12 : vJet1 P a U t r + vJet2 P a U t r = -opB P (fun z s => fp0U a U z s + gJet1 P a U z s) t r := by
      unfold vJet1 vJet2; rw [← hadd]; ring
    rw [hv12]; exact hfp_sub_opB (by norm_num) hH hU t ht r
  -- Step 3: `vSol - (vJet1 + vJet2 + vJet3)` in `EndValSpec (8 / 3)`
  have hd3 : ∀ r, EndValSpec a b R_u ((8 : ℝ) / 3) C_d3
      (vEndPos a r - (vf1 (endExp 1 a) (endExp (-1) a) r + vf2 (endExp 1 a) (endExp (-1) a) r +
        vf3 (endExp 1 a) (endExp (-1) a) r))
      (vEndNeg a r - (vf1 (endExp (-1) a) (endExp 1 a) r + vf2 (endExp (-1) a) (endExp 1 a) r +
        vf3 (endExp (-1) a) (endExp 1 a) r))
      (fun U t => vSol P a U t r - (vJet1 P a U t r + vJet2 P a U t r + vJet3 P a U t r)) := by
    have hH := fun s => ((hfp s).1.toEndVal.add ((hg1_e s).mono_order ha ha1 hb1 hab (by norm_num))).add
      ((hg2_e s).mono_order ha ha1 hb1 hab (by norm_num))
    have hrhs : ∀ s, EndValSpec a b R_u ((8 : ℝ) / 3)
        (2 * (2 * C_amp) * C_d2 + (1 / 2) * (2 * (2 * C_amp) * (2 * C_d1 * (C_v + C_J))) + C_t3 + C_rem4)
        (forcePair (endExp 1 a) (endExp (-1) a) s (vEndPos a s) -
          (fp0 (endExp 1 a) (endExp (-1) a) s + fp1 (endExp 1 a) (endExp (-1) a) s * vf1 (endExp 1 a) (endExp (-1) a) s +
            (fp1 (endExp 1 a) (endExp (-1) a) s * vf2 (endExp 1 a) (endExp (-1) a) s +
              (1 / 2 : ℂ) * (fp2 (endExp 1 a) (endExp (-1) a) s * (vf1 (endExp 1 a) (endExp (-1) a) s * vf1 (endExp 1 a) (endExp (-1) a) s)))))
        (forcePair (endExp (-1) a) (endExp 1 a) s (vEndNeg a s) -
          (fp0 (endExp (-1) a) (endExp 1 a) s + fp1 (endExp (-1) a) (endExp 1 a) s * vf1 (endExp (-1) a) (endExp 1 a) s +
            (fp1 (endExp (-1) a) (endExp 1 a) s * vf2 (endExp (-1) a) (endExp 1 a) s +
              (1 / 2 : ℂ) * (fp2 (endExp (-1) a) (endExp 1 a) s * (vf1 (endExp (-1) a) (endExp 1 a) s * vf1 (endExp (-1) a) (endExp 1 a) s)))))
        (fun U t => forcePair (ampA a U t) (ampB a U t) s (vSol P a U t s) - (fp0U a U t s + gJet1 P a U t s + gJet2 P a U t s)) := fun s => by
      have ha1' := (hfp s).2.1.toEndVal.mul ha hb1 hab (hd2 s)
      rw [show (2 : ℝ) / 3 + 2 = 8 / 3 by norm_num] at ha1'
      have hsq_diff := (hd1 s).mul ha hb1 hab ((hv_ev s).add (hJ s).1.toEndVal)
      rw [show (4 : ℝ) / 3 + 2 / 3 = 2 by norm_num] at hsq_diff
      have ha2' := ((hfp s).2.2.1.toEndVal.mul ha hb1 hab hsq_diff).const_mul (1 / 2 : ℂ)
      rw [show (2 : ℝ) / 3 + 2 = 8 / 3 by norm_num, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at ha2'
      have hsum := ((ha1'.add ha2').add (ht3 s)).add ((hrem4 s).mono_order ha ha1 hb1 hab (by norm_num))
      have heq_fp : ∀ A B w u1 u2 : ℂ, fp1 A B s * (w - (u1 + u2)) +
          (1 / 2 : ℂ) * (fp2 A B s * ((w - u1) * (w + u1))) +
          (1 / 6 : ℂ) * (fp3 A B s * w ^ 3) + fpRem4 A B s w =
          forcePair A B s w - (fp0 A B s + fp1 A B s * u1 + (fp1 A B s * u2 + (1 / 2 : ℂ) * (fp2 A B s * (u1 * u1)))) :=
        fun A B w u1 u2 => by rw [forcePair_eq_taylor3_add_fpRem4]; ring
      rw [heq_fp, heq_fp] at hsum; exact hcongr hsum fun {_} _ t _ => (heq_fp _ _ _ _ _).symm
    intro r
    have hop := hneg_opB hrhs (fun hG => hB8 ha ha1 hb1 hab hG) r
    have hp_eq : -projP (fun s => forcePair (endExp 1 a) (endExp (-1) a) s (vEndPos a s) -
          (fp0 (endExp 1 a) (endExp (-1) a) s + fp1 (endExp 1 a) (endExp (-1) a) s * vf1 (endExp 1 a) (endExp (-1) a) s +
            (fp1 (endExp 1 a) (endExp (-1) a) s * vf2 (endExp 1 a) (endExp (-1) a) s +
              (1 / 2 : ℂ) * (fp2 (endExp 1 a) (endExp (-1) a) s * (vf1 (endExp 1 a) (endExp (-1) a) s * vf1 (endExp 1 a) (endExp (-1) a) s))))) r =
        vEndPos a r - (vf1 (endExp 1 a) (endExp (-1) a) r + vf2 (endExp 1 a) (endExp (-1) a) r + vf3 (endExp 1 a) (endExp (-1) a) r) := by
      rw [← hproj_sub, ← hvend_fix_p r, projP_add, projP_add, neg_add, neg_add]
      simp only [vf3, sq, mul_assoc]
      rfl
    have hn_eq : -projP (fun s => forcePair (endExp (-1) a) (endExp 1 a) s (vEndNeg a s) -
          (fp0 (endExp (-1) a) (endExp 1 a) s + fp1 (endExp (-1) a) (endExp 1 a) s * vf1 (endExp (-1) a) (endExp 1 a) s +
            (fp1 (endExp (-1) a) (endExp 1 a) s * vf2 (endExp (-1) a) (endExp 1 a) s +
              (1 / 2 : ℂ) * (fp2 (endExp (-1) a) (endExp 1 a) s * (vf1 (endExp (-1) a) (endExp 1 a) s * vf1 (endExp (-1) a) (endExp 1 a) s))))) r =
        vEndNeg a r - (vf1 (endExp (-1) a) (endExp 1 a) r + vf2 (endExp (-1) a) (endExp 1 a) r + vf3 (endExp (-1) a) (endExp 1 a) r) := by
      rw [← hproj_sub, ← hvend_fix_n r, projP_add, projP_add, neg_add, neg_add]
      simp only [vf3, sq, mul_assoc]
      rfl
    rw [hp_eq, hn_eq] at hop
    refine hcongr hop fun {U} hU t ht => ?_
    let M1 : ℝ := 2 * C_amp + 2 * (2 * C_amp) * C_J
    let M2 : ℝ := M1 + (2 * (2 * C_amp) * C_J + (1 / 2) * (2 * (2 * C_amp) * (2 * C_J * C_J)))
    have hM1_nn : 0 ≤ M1 := by dsimp [M1]; positivity
    have hM2_nn : 0 ≤ M2 := by dsimp [M2]; positivity
    have h12 := opB_add_eq P hM1_nn (fun s => (hfp s).1.toEndVal.cont hU) (fun s => (hg1_e s).cont hU)
      (fun z hz s => ((hfp s).1.toEndVal.unif_bound ha hb1 hab (by norm_num) hU hz).trans
        (by dsimp [M1]; have : 0 ≤ 2 * (2 * C_amp) * C_J := (by positivity); linarith))
      (fun z hz s => ((hg1_e s).unif_bound ha hb1 hab (by norm_num) hU hz).trans (by dsimp [M1]; linarith)) ht r
    have h123 := opB_add_eq P (F₁ := fun z s => fp0U a U z s + gJet1 P a U z s) (F₂ := gJet2 P a U) hM2_nn
      (fun s => ((hfp s).1.toEndVal.cont hU).add ((hg1_e s).cont hU)) (fun s => (hg2_e s).cont hU)
      (fun z hz s => (norm_add_le _ _).trans (by
        have a0 := (hfp s).1.toEndVal.unif_bound ha hb1 hab (by norm_num) hU hz
        have a1 := (hg1_e s).unif_bound ha hb1 hab (by norm_num) hU hz
        dsimp [M2, M1]; have : 0 ≤ 2 * (2 * C_amp) * C_J + (1 / 2) * (2 * (2 * C_amp) * (2 * C_J * C_J)) := (by positivity)
        linarith))
      (fun z hz s => ((hg2_e s).unif_bound ha hb1 hab (by norm_num) hU hz).trans (by dsimp [M2]; linarith)) ht r
    have hv123 : vJet1 P a U t r + vJet2 P a U t r + vJet3 P a U t r =
        -opB P (fun z s => fp0U a U z s + gJet1 P a U z s + gJet2 P a U z s) t r := by
      unfold vJet1 vJet2 vJet3; rw [← h123, ← h12]; ring
    rw [hv123]; exact hfp_sub_opB (by norm_num) hH hU t ht r
  exact ⟨hv_ev,
    fun r => (hd1 r).mono_const ha hb1 hab ((le_max_right _ _).trans' (by linarith)),
    fun r => (hd2 r).mono_const ha hb1 hab ((le_max_right _ _).trans' (by linarith)),
    fun r => (hd3 r).mono_const ha hb1 hab ((le_max_right _ _).trans' (by linarith)),
    fun r => (hrem4 r).mono_const ha hb1 hab ((le_max_right _ _).trans' (by linarith))⟩

end R01
end Splitting
end SmallParameterStandardMap
