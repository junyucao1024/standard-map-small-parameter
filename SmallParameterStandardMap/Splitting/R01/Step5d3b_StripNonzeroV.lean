module

public import SmallParameterStandardMap.Splitting.R01.Step4_FrozenPeriodic
public import SmallParameterStandardMap.Splitting.R01.Step5d2c_BaseAmplitudes
public import SmallParameterStandardMap.Splitting.R01.Step5d3a_EndValAlgebra
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-!
# `R01` Stage 5d (Part 3b): Nonzero-Mean Strip Fixed Point `vSol`

Constructs `vSol P a U` solving
`v(t, r) = -opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (v z s)) t r`
for fixed `P : ModifiedKernelPack eps`, `b ≥ b_v(P) ≥ 1024`, `0 < a`, `a * b ≤ 1 / 2`,
`0 ≤ R_u`, `R_u * b ^ (-4 / 3) ≤ 1`, and `MemUBall a b R_u U` via Picard iterates `vIter`:
1. `EndValSpec a b R_u (2 / 3) C_v (vEndPos a r) (vEndNeg a r) (fun U t => vSol P a U t r)`
   with `C_v` independent of `(R_u, a, b)`.
2. Uniform geometric convergence `‖vSol P a U t r - vIter P a U m t r‖ ≤ 2 * (1 / 2) ^ m`.
3. Exact fixed-point equation, uniqueness in `‖v‖ ≤ 1`, `avg3 = 0`, odd reflection, and reality on `ℝ`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

/-! ## 1. Definitions and elementary `forcePair` / parameter bounds -/

noncomputable def vStep {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet)
    (v : ℂ → ZMod 3 → ℂ) (t : ℂ) (r : ZMod 3) : ℂ :=
  -opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (v z s)) t r

noncomputable def vIter {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) :
    ℕ → ℂ → ZMod 3 → ℂ
  | 0, _, _ => 0
  | m + 1, t, r => vStep P a U (vIter P a U m) t r

noncomputable def vSol {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet)
    (t : ℂ) (r : ZMod 3) : ℂ :=
  limUnder atTop (fun m => vIter P a U m t r)

noncomputable def vEndPos (a : ℝ) : ZMod 3 → ℂ := vFrozen (2 * a ^ ((2 : ℝ) / 3)) (Real.pi / 3 : ℂ)
noncomputable def vEndNeg (a : ℝ) : ZMod 3 → ℂ := vFrozen (2 * a ^ ((2 : ℝ) / 3)) (-(Real.pi / 3 : ℂ))
noncomputable def vEndIter (a : ℝ) (q : ℂ) : ℕ → ZMod 3 → ℂ
  | 0 => 0
  | m + 1 => frozenStep (2 * a ^ ((2 : ℝ) / 3)) q (vEndIter a q m)

lemma a_rpow_small_of_b_ge_1024 {a b : ℝ} (ha : 0 < a) (hb : 1024 ≤ b) (hab : a * b ≤ 1 / 2) :
    a ≤ 1 ∧ |2 * a ^ ((2 : ℝ) / 3)| ≤ 1 / 64 := by
  have ha_le : a ≤ 1 / 2048 := by nlinarith
  have hpow : a ^ ((2 : ℝ) / 3) ≤ 1 / 128 := by
    have h1 : a ^ ((2 : ℝ) / 3) ≤ (1 / 2048 : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow ha.le ha_le (by norm_num)
    have h2 : ((1 / 2048 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤ (1 / 128 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
    have h3 : (1 / 2048 : ℝ) ^ ((2 : ℝ) / 3) ≤ 1 / 128 := by
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0); linarith
    exact h1.trans h3
  exact ⟨ha_le.trans (by norm_num), by rw [abs_of_nonneg (by positivity)]; linarith⟩

lemma norm_forcePair_le {A B w : ℂ} {r : ZMod 3} (hw : ‖w‖ ≤ 1) :
    ‖forcePair A B r w‖ ≤ 4 * (‖A‖ + ‖B‖) := by
  obtain ⟨hexp_b, _, _⟩ := complex_exp_bounds_taylor3
  have hI : ‖Complex.I‖ = 1 := Complex.norm_I; have hnI : ‖-Complex.I‖ = 1 := by rw [norm_neg, hI]
  have hp : ‖Complex.I * w‖ ≤ 1 := by rw [norm_mul, hI, one_mul]; exact hw
  have hm : ‖-Complex.I * w‖ ≤ 1 := by rw [norm_mul, hnI, one_mul]; exact hw
  unfold forcePair; rw [norm_mul, hI, one_mul]; refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, norm_eMode3, one_mul]
  linarith [mul_le_mul_of_nonneg_left (hexp_b hp) (norm_nonneg A), mul_le_mul_of_nonneg_left (hexp_b hm) (norm_nonneg B)]

lemma norm_forcePair_sub_le {A₁ B₁ A₂ B₂ w₁ w₂ : ℂ} {r : ZMod 3}
    (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1) :
    ‖forcePair A₁ B₁ r w₁ - forcePair A₂ B₂ r w₂‖ ≤
      4 * (‖A₁ - A₂‖ + ‖B₁ - B₂‖) + 4 * (‖A₂‖ + ‖B₂‖) * ‖w₁ - w₂‖ := by
  obtain ⟨hexp_b, hexp_lip, _⟩ := complex_exp_bounds_taylor3
  have hI : ‖Complex.I‖ = 1 := Complex.norm_I; have hnI : ‖-Complex.I‖ = 1 := by rw [norm_neg, hI]
  have h1p : ‖Complex.I * w₁‖ ≤ 1 := by rw [norm_mul, hI, one_mul]; exact hw₁
  have h1m : ‖-Complex.I * w₁‖ ≤ 1 := by rw [norm_mul, hnI, one_mul]; exact hw₁
  have h2p : ‖Complex.I * w₂‖ ≤ 1 := by rw [norm_mul, hI, one_mul]; exact hw₂
  have h2m : ‖-Complex.I * w₂‖ ≤ 1 := by rw [norm_mul, hnI, one_mul]; exact hw₂
  unfold forcePair
  rw [show Complex.I * (eMode3 r * A₁ * Complex.exp (Complex.I * w₁) -
          eMode3 (-r) * B₁ * Complex.exp (-Complex.I * w₁)) -
        Complex.I * (eMode3 r * A₂ * Complex.exp (Complex.I * w₂) -
          eMode3 (-r) * B₂ * Complex.exp (-Complex.I * w₂)) =
      Complex.I * ((eMode3 r * (A₁ - A₂) * Complex.exp (Complex.I * w₁) -
          eMode3 (-r) * (B₁ - B₂) * Complex.exp (-Complex.I * w₁)) +
        (eMode3 r * A₂ * (Complex.exp (Complex.I * w₁) - Complex.exp (Complex.I * w₂)) -
          eMode3 (-r) * B₂ * (Complex.exp (-Complex.I * w₁) - Complex.exp (-Complex.I * w₂)))) by ring,
    norm_mul, hI, one_mul]
  refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))).trans ?_
  simp only [norm_mul, norm_eMode3, one_mul]
  have hlp := hexp_lip h1p h2p; rw [← mul_sub, norm_mul, hI, one_mul] at hlp
  have hlm := hexp_lip h1m h2m; rw [← mul_sub, norm_mul, hnI, one_mul] at hlm
  linarith [mul_le_mul_of_nonneg_left (hexp_b h1p) (norm_nonneg (A₁ - A₂)),
    mul_le_mul_of_nonneg_left (hexp_b h1m) (norm_nonneg (B₁ - B₂)),
    mul_le_mul_of_nonneg_left hlp (norm_nonneg A₂),
    mul_le_mul_of_nonneg_left hlm (norm_nonneg B₂)]

lemma forcePair_endExp_eq_frozenForce (a : ℝ) (r : ZMod 3) (v : ZMod 3 → ℂ) :
    forcePair (endExp 1 a) (endExp (-1) a) r (v r) =
      frozenForce (2 * a ^ ((2 : ℝ) / 3)) (Real.pi / 3 : ℂ) v r ∧
    forcePair (endExp (-1) a) (endExp 1 a) r (v r) =
      frozenForce (2 * a ^ ((2 : ℝ) / 3)) (-(Real.pi / 3 : ℂ)) v r := by
  have hK2 : (2 * a ^ ((2 : ℝ) / 3)) / 2 = a ^ ((2 : ℝ) / 3) := by ring
  constructor
  · have h := forcePair_eq_neg_mul_sin (2 * a ^ ((2 : ℝ) / 3)) (Real.pi / 3 : ℂ) (v r) r
    rw [hK2] at h; simpa [endExp, frozenForce, one_mul, neg_one_mul, neg_mul] using h
  · have h := forcePair_eq_neg_mul_sin (2 * a ^ ((2 : ℝ) / 3)) (-(Real.pi / 3 : ℂ)) (v r) r
    rw [hK2, show Complex.I * -(Real.pi / 3 : ℂ) = (((-1 : ℝ) : ℂ) * Complex.I * (Real.pi / 3 : ℂ)) by push_cast; ring,
      show -Complex.I * -(Real.pi / 3 : ℂ) = (((1 : ℝ) : ℂ) * Complex.I * (Real.pi / 3 : ℂ)) by push_cast; ring] at h
    exact h

lemma vEndIter_spec {a : ℝ} {q : ℂ} (hK : |2 * a ^ ((2 : ℝ) / 3)| ≤ 1 / 64) (hq : |q.im| ≤ 1) :
    (∀ m : ℕ, vEndIter a q m ∈ closedBall 0 1) ∧
    (∀ m : ℕ, ∀ r : ZMod 3, ‖vEndIter a q m r‖ ≤ 1) ∧
    (∀ m : ℕ, ‖vEndIter a q m - vFrozen (2 * a ^ ((2 : ℝ) / 3)) q‖ ≤ (1 / 2 : ℝ) ^ m * 2) ∧
    (∀ r : ZMod 3, Tendsto (fun m => vEndIter a q m r) atTop
      (𝓝 (vFrozen (2 * a ^ ((2 : ℝ) / 3)) q r))) := by
  obtain ⟨hmaps, hlip⟩ := frozenStep_maps_and_contracts hK hq
  obtain ⟨hf_mem, hf_fix⟩ := vFrozen_spec hK hq
  have hmem : ∀ m : ℕ, vEndIter a q m ∈ closedBall 0 1 := by
    intro m; induction m with
    | zero => exact mem_closedBall_self zero_le_one
    | succ m ih => exact hmaps ih
  have h1 : ∀ m : ℕ, ∀ r : ZMod 3, ‖vEndIter a q m r‖ ≤ 1 := fun m r =>
    (norm_le_pi_norm _ r).trans (by simpa [mem_closedBall, dist_zero_right] using hmem m)
  have hrate : ∀ m : ℕ, ‖vEndIter a q m - vFrozen (2 * a ^ ((2 : ℝ) / 3)) q‖ ≤ (1 / 2 : ℝ) ^ m * 2 := by
    intro m; induction m with
    | zero =>
      simp only [vEndIter, zero_sub, norm_neg, pow_zero, one_mul]
      have hf1 : ‖vFrozen (2 * a ^ ((2 : ℝ) / 3)) q‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hf_mem
      linarith
    | succ m ih =>
      rw [vEndIter, ← hf_fix]
      calc _ ≤ (16 * |2 * a ^ ((2 : ℝ) / 3)|) * ‖vEndIter a q m - vFrozen (2 * a ^ ((2 : ℝ) / 3)) q‖ :=
            hlip _ (hmem m) _ hf_mem
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * 2) := mul_le_mul (by linarith) ih (norm_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (m + 1) * 2 := by rw [pow_succ']; ring
  refine ⟨hmem, h1, hrate, fun r => ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  have hp : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  calc ‖vEndIter a q m r - vFrozen (2 * a ^ ((2 : ℝ) / 3)) q r‖
      ≤ ‖vEndIter a q m - vFrozen (2 * a ^ ((2 : ℝ) / 3)) q‖ :=
        norm_le_pi_norm (vEndIter a q m - vFrozen (2 * a ^ ((2 : ℝ) / 3)) q) r
    _ ≤ (1 / 2 : ℝ) ^ m * 2 := hrate m
    _ ≤ (1 / 2 : ℝ) ^ N * 2 := mul_le_mul_of_nonneg_right hp zero_le_two
    _ < ε := by linarith

lemma norm_mode3_le {v : ZMod 3 → ℂ} {M : ℝ} (hv : ∀ s : ZMod 3, ‖v s‖ ≤ M) (l : ZMod 3) :
    ‖mode3 v l‖ ≤ M := by
  unfold mode3; rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
  have hk : ∀ s : ZMod 3, ‖eMode3 (-(l * s)) * v s‖ ≤ M := fun s => by
    rw [norm_mul, norm_eMode3, one_mul]; exact hv s
  linarith [norm_add3_le (eMode3 (-(l * 0)) * v 0) (eMode3 (-(l * 1)) * v 1) (eMode3 (-(l * 2)) * v 2),
    hk 0, hk 1, hk 2]

lemma opB_sup_bound {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ C_B0 : ℝ, 0 ≤ C_B0 ∧ ∀ {a b M : ℝ} {F : ℂ → ZMod 3 → ℂ},
      0 < a → 1 ≤ b → a * b ≤ 1 / 2 → 0 ≤ M →
      (∀ z ∈ stripS a b, ∀ s : ZMod 3, ‖F z s‖ ≤ M) →
      ∀ t ∈ stripS a b, ∀ r : ZMod 3, ‖opB P F t r‖ ≤ C_B0 * M := by
  let C_B0 : ℝ := (∫ τ : ℝ, ‖P.K_B 0 τ‖) + (∫ τ : ℝ, ‖P.K_B 1 τ‖) + (∫ τ : ℝ, ‖P.K_B 2 τ‖)
  have hnn : ∀ l : ZMod 3, 0 ≤ ∫ τ : ℝ, ‖P.K_B l τ‖ := fun l => integral_nonneg fun _ => norm_nonneg _
  refine ⟨C_B0, by dsimp [C_B0]; linarith [hnn 0, hnn 1, hnn 2], ?_⟩
  intro a b M F _ _ _ hM hF t ht r
  have hopK : ∀ l : ZMod 3, ‖opK (P.K_B l) (fun z => mode3 (F z) l) t‖ ≤ (∫ τ : ℝ, ‖P.K_B l τ‖) * M := fun l => by
    unfold opK
    have hKn : Integrable (fun τ : ℝ => ‖P.K_B l τ‖) volume := by
      simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow (P.rapid_B l) le_rfl
    calc ‖∫ τ : ℝ, P.K_B l τ * mode3 (F (t - (τ : ℂ))) l‖
        ≤ ∫ τ : ℝ, ‖P.K_B l τ * mode3 (F (t - (τ : ℂ))) l‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ τ : ℝ, ‖P.K_B l τ‖ * M := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hKn.mul_const M) (Eventually.of_forall fun τ => by
            dsimp only; rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_mode3_le (hF _ (sub_real_mem_stripS ht τ)) l) (norm_nonneg _))
      _ = (∫ τ : ℝ, ‖P.K_B l τ‖) * M := integral_mul_const M _
  unfold opB synth3; refine (norm_add3_le _ _ _).trans ?_
  simp only [norm_mul, norm_eMode3, one_mul]; dsimp [C_B0]; linarith [hopK 0, hopK 1, hopK 2]

lemma opB_sub_eq {eps a b M : ℝ} (P : ModifiedKernelPack eps) {F₁ F₂ : ℂ → ZMod 3 → ℂ}
    (hc₁ : ∀ s : ZMod 3, ContinuousOn (fun z => F₁ z s) (stripS a b))
    (hc₂ : ∀ s : ZMod 3, ContinuousOn (fun z => F₂ z s) (stripS a b))
    (hb₁ : ∀ z ∈ stripS a b, ∀ s : ZMod 3, ‖F₁ z s‖ ≤ M)
    (hb₂ : ∀ z ∈ stripS a b, ∀ s : ZMod 3, ‖F₂ z s‖ ≤ M)
    {t : ℂ} (ht : t ∈ stripS a b) (r : ZMod 3) :
    opB P F₁ t r - opB P F₂ t r = opB P (fun z s => F₁ z s - F₂ z s) t r := by
  have hint : ∀ (F : ℂ → ZMod 3 → ℂ), (∀ s, ContinuousOn (fun z => F z s) (stripS a b)) →
      (∀ z ∈ stripS a b, ∀ s, ‖F z s‖ ≤ M) → ∀ l : ZMod 3,
      Integrable (fun τ : ℝ => P.K_B l τ * mode3 (F (t - (τ : ℂ))) l) volume := fun F hc hb l => by
    have hKn : Integrable (fun τ : ℝ => ‖P.K_B l τ‖) volume := by
      simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow (P.rapid_B l) le_rfl
    have hmc : ContinuousOn (fun z => mode3 (F z) l) (stripS a b) := by
      unfold mode3
      exact (((continuousOn_const.mul (hc 0)).add (continuousOn_const.mul (hc 1))).add
        (continuousOn_const.mul (hc 2))).div_const 3
    refine (hKn.mul_const M).mono'
      (((P.rapid_B l).1.mul (hmc.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
        fun τ => sub_real_mem_stripS ht τ)).aestronglyMeasurable)
      (Eventually.of_forall fun τ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left
          (norm_mode3_le (hb _ (sub_real_mem_stripS ht τ)) l) (norm_nonneg _))
  have hkl : ∀ l : ZMod 3, opK (P.K_B l) (fun z => mode3 (F₁ z) l) t -
      opK (P.K_B l) (fun z => mode3 (F₂ z) l) t =
      opK (P.K_B l) (fun z => mode3 (fun s => F₁ z s - F₂ z s) l) t := fun l => by
    unfold opK; rw [← integral_sub (hint F₁ hc₁ hb₁ l) (hint F₂ hc₂ hb₂ l)]
    exact integral_congr_ae (Eventually.of_forall fun τ => by dsimp [mode3]; ring)
  unfold opB synth3
  calc _ = eMode3 (0 * r) * (opK (P.K_B 0) (fun z => mode3 (F₁ z) 0) t - opK (P.K_B 0) (fun z => mode3 (F₂ z) 0) t) +
          eMode3 (1 * r) * (opK (P.K_B 1) (fun z => mode3 (F₁ z) 1) t - opK (P.K_B 1) (fun z => mode3 (F₂ z) 1) t) +
          eMode3 (2 * r) * (opK (P.K_B 2) (fun z => mode3 (F₁ z) 2) t - opK (P.K_B 2) (fun z => mode3 (F₂ z) 2) t) := by ring
    _ = _ := by rw [hkl 0, hkl 1, hkl 2]

/-! ## 2. Main `vSol` existence, `EndValSpec`, fixed point, uniqueness, and symmetries -/

theorem vSol_exists_endVal_and_symm {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ (b_v C_v : ℝ), 1024 ≤ b_v ∧ 1 ≤ C_v ∧
      ∀ {a b R_u : ℝ}, 0 < a → b_v ≤ b → a * b ≤ 1 / 2 → 0 ≤ R_u →
        R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 →
        (∀ r : ZMod 3, EndValSpec a b R_u ((2 : ℝ) / 3) C_v (vEndPos a r) (vEndNeg a r)
          (fun U t => vSol P a U t r)) ∧
        (∀ {U}, MemUBall a b R_u U →
          (∀ t ∈ stripS a b, ∀ r : ZMod 3, ‖vSol P a U t r‖ ≤ 1) ∧
          (∀ m : ℕ, ∀ t ∈ stripS a b, ∀ r : ZMod 3,
            ‖vSol P a U t r - vIter P a U m t r‖ ≤ 2 * (1 / 2 : ℝ) ^ m) ∧
          (∀ t ∈ stripS a b, ∀ r : ZMod 3, vSol P a U t r = vStep P a U (vSol P a U) t r) ∧
          (∀ t ∈ stripS a b, avg3 (vSol P a U t) = 0) ∧
          (∀ w : ℂ → ZMod 3 → ℂ,
            (∀ s, ContinuousOn (fun z => w z s) (stripS a b)) →
            (∀ z ∈ stripS a b, ∀ s, ‖w z s‖ ≤ 1) →
            (∀ z ∈ stripS a b, ∀ s, w z s = vStep P a U w z s) →
            ∀ t ∈ stripS a b, ∀ r, w t r = vSol P a U t r) ∧
          ((∀ z ∈ stripS a b, U.1 (-z) = -U.1 z) →
            (∀ x : ℝ, starRingEnd ℂ (U.1 (x : ℂ)) = U.1 (x : ℂ)) →
            (∀ t ∈ stripS a b, ∀ r : ZMod 3, vSol P a U (-t) (-r) = -vSol P a U t r) ∧
            (∀ (x : ℝ) (r : ZMod 3), (vSol P a U (x : ℂ) r).im = 0))) := by
  obtain ⟨C_B0, hCB0, hB0⟩ := opB_sup_bound P
  obtain ⟨C_Be, hCBe, hBe⟩ := opB_endVal P (by norm_num : (0 : ℝ) ≤ 2 / 3)
  let C_v : ℝ := max 1 (2 * C_Be * (8 * C_amp + 8))
  have hCv1 : 1 ≤ C_v := le_max_left _ _; have hCv0 : 0 ≤ C_v := by linarith
  have hCamp_ge1 : 1 ≤ C_amp := by unfold C_amp; norm_num
  have hCamp_nn : 0 ≤ C_amp := by linarith
  let K_b : ℝ := max 1 (16 * (C_B0 + C_Be + 1) * (C_amp + C_v + 1))
  let b_v : ℝ := max 1024 (K_b ^ (2 : ℕ))
  have hKb1 : 1 ≤ K_b := le_max_left _ _; have hbv1024 : 1024 ≤ b_v := le_max_left _ _
  refine ⟨b_v, C_v, hbv1024, hCv1, ?_⟩
  intro a b R_u ha hbv hab hRu hsmall
  have hb1024 : 1024 ≤ b := hbv1024.trans hbv; have hb1 : 1 ≤ b := by linarith
  obtain ⟨ha1, hK64⟩ := a_rpow_small_of_b_ge_1024 ha hb1024 hab
  have hK_b_le : K_b * b ^ (-((2 : ℝ) / 3)) ≤ 1 := by
    have hb_pos : 0 < b := by linarith
    have h2 : (K_b ^ (2 : ℕ)) ^ ((2 : ℝ) / 3) ≤ b ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hbv) (by norm_num)
    have h3 : (K_b ^ (2 : ℕ)) ^ ((2 : ℝ) / 3) = K_b ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast K_b 2, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
    have h5 : K_b ≤ b ^ ((2 : ℝ) / 3) :=
      ((Real.rpow_one K_b).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hKb1 (by norm_num))).trans (h3 ▸ h2)
    rw [Real.rpow_neg hb_pos.le]
    exact (mul_inv_le_iff₀ (Real.rpow_pos_of_pos hb_pos _)).mpr (by linarith)
  have hb_rpow_nn : 0 ≤ b ^ (-((2 : ℝ) / 3)) := Real.rpow_nonneg (by linarith) _
  have hCv_b1 : C_v * b ^ (-((2 : ℝ) / 3)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans' (by nlinarith)) hb_rpow_nn).trans hK_b_le
  have h8Camp_b : 8 * C_amp * b ^ (-((2 : ℝ) / 3)) ≤ 1 / (2 * (C_B0 + C_Be + 1)) := by
    have h2 := (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans' (by nlinarith :
      16 * (C_B0 + C_Be + 1) * C_amp ≤ 16 * (C_B0 + C_Be + 1) * (C_amp + C_v + 1))) hb_rpow_nn).trans hK_b_le
    rw [le_div_iff₀ (by positivity)]; linarith
  have hB0_lip : C_B0 * (8 * C_amp * b ^ (-((2 : ℝ) / 3))) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left h8Camp_b hCB0).trans (by
      rw [show C_B0 * (1 / (2 * (C_B0 + C_Be + 1))) = C_B0 / (2 * (C_B0 + C_Be + 1)) by ring,
        div_le_div_iff₀ (by positivity) zero_lt_two]; linarith)
  have hBe_lip : C_Be * (8 * C_amp * b ^ (-((2 : ℝ) / 3))) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left h8Camp_b hCBe).trans (by
      rw [show C_Be * (1 / (2 * (C_B0 + C_Be + 1))) = C_Be / (2 * (C_B0 + C_Be + 1)) by ring,
        div_le_div_iff₀ (by positivity) zero_lt_two]; linarith)
  have ha_le_b : a ^ ((2 : ℝ) / 3) ≤ b ^ (-((2 : ℝ) / 3)) := by
    have ha_le : a ≤ b⁻¹ := by
      have : a ≤ 1 / b := (le_div_iff₀ (by linarith)).mpr (by linarith); rwa [one_div] at this
    rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
    exact Real.rpow_le_rpow ha.le ha_le (by norm_num)
  obtain ⟨hAJ, hBJ⟩ := ampA_ampB_jet2 ha hb1 hab hRu hsmall
  have hAE := hAJ.toEndVal; have hBE := hBJ.toEndVal
  obtain ⟨_, hp_b1, _, hp_lim⟩ := vEndIter_spec hK64 (by simp : |((Real.pi / 3 : ℂ)).im| ≤ 1)
  obtain ⟨_, hn_b1, _, hn_lim⟩ := vEndIter_spec hK64 (by simp : |(-(Real.pi / 3 : ℂ)).im| ≤ 1)
  have hiter_ev : ∀ m : ℕ, ∀ r : ZMod 3,
      EndValSpec a b R_u ((2 : ℝ) / 3) C_v (vEndIter a (Real.pi / 3 : ℂ) m r)
        (vEndIter a (-(Real.pi / 3 : ℂ)) m r) (fun U t => vIter P a U m t r) := by
    intro m; induction m with
    | zero =>
      intro r
      have h0 : ‖(0 : ℂ)‖ ≤ C_v * a ^ ((2 : ℝ) / 3) := by rw [norm_zero]; positivity
      refine ⟨hCv0, h0, h0, fun {_} _ => continuousOn_const, fun {_} _ => differentiableOn_const 0,
        fun {_} _ t ht => by dsimp [vIter]; rw [norm_zero]; exact mul_nonneg hCv0 (Real.rpow_nonneg (rhoS_pos ha hb1 hab ht).le _),
        fun {_} _ t _ _ => by dsimp [vIter, vEndIter]; rw [sub_self, norm_zero]; exact mul_nonneg (mul_nonneg hCv0 (Real.rpow_nonneg ha.le _)) (tailL_pos ha.le t).le,
        fun {_} _ t _ _ => by dsimp [vIter, vEndIter]; rw [sub_self, norm_zero]; exact mul_nonneg (mul_nonneg hCv0 (Real.rpow_nonneg ha.le _)) (tailL_pos ha.le t).le,
        fun {_ _ _} _ _ hM _ t ht => by
          dsimp [vIter]; rw [sub_self, norm_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg hCv0 hM) (Real.rpow_nonneg (rhoS_pos ha hb1 hab ht).le _)) (tailL_pos ha.le t).le⟩
    | succ m ih =>
      let C_f : ℝ := 8 * C_amp + 8 + 8 * C_amp * b ^ (-((2 : ℝ) / 3)) * C_v
      have hCf_nn : 0 ≤ C_f := by positivity
      have hBe_Cf : C_Be * C_f ≤ C_v := by
        have h1 : 2 * C_Be * (8 * C_amp + 8) ≤ C_v := le_max_right _ _
        have h2 : C_Be * (8 * C_amp * b ^ (-((2 : ℝ) / 3)) * C_v) ≤ (1 / 2) * C_v := by
          calc _ = (C_Be * (8 * C_amp * b ^ (-((2 : ℝ) / 3)))) * C_v := by ring
            _ ≤ (1 / 2) * C_v := mul_le_mul_of_nonneg_right hBe_lip hCv0
        dsimp [C_f]; linarith
      have hv1 : ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b, ∀ s : ZMod 3, ‖vIter P a U m t s‖ ≤ 1 :=
        fun {U} hU t ht s =>
          ((ih s).val hU t ht).trans
            ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (b_le_rhoS ha hab ht) (by norm_num)) hCv0).trans hCv_b1)
      have hf_ev : ∀ s : ZMod 3, EndValSpec a b R_u ((2 : ℝ) / 3) C_f
          (frozenForce (2 * a ^ ((2 : ℝ) / 3)) (Real.pi / 3 : ℂ) (vEndIter a (Real.pi / 3 : ℂ) m) s)
          (frozenForce (2 * a ^ ((2 : ℝ) / 3)) (-(Real.pi / 3 : ℂ)) (vEndIter a (-(Real.pi / 3 : ℂ)) m) s)
          (fun U t => forcePair (ampA a U t) (ampB a U t) s (vIter P a U m t s)) := by
        intro s
        have hend_eq := forcePair_endExp_eq_frozenForce a s
        have hend_norm : ∀ σ : ℝ, ‖endExp σ a‖ = a ^ ((2 : ℝ) / 3) := fun σ => by
          unfold endExp
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
            show (σ : ℂ) * Complex.I * (Real.pi / 3 : ℂ) = ((σ * (Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have htail_gen : ∀ {U} {σ : ℝ} {q_end : ℂ} {t : ℂ}, MemUBall a b R_u U → t ∈ stripS a b →
            ‖q_end‖ ≤ 1 →
            ‖ampA a U t - endExp σ a‖ ≤ C_amp * a ^ ((2 : ℝ) / 3) * tailL a t →
            ‖ampB a U t - endExp (-σ) a‖ ≤ C_amp * a ^ ((2 : ℝ) / 3) * tailL a t →
            ‖vIter P a U m t s - q_end‖ ≤ C_v * a ^ ((2 : ℝ) / 3) * tailL a t →
            ‖forcePair (ampA a U t) (ampB a U t) s (vIter P a U m t s) -
              forcePair (endExp σ a) (endExp (-σ) a) s q_end‖ ≤ C_f * a ^ ((2 : ℝ) / 3) * tailL a t := by
          intro U σ q_end t hU ht hq1 hta htb htv
          refine (norm_forcePair_sub_le (hv1 hU t ht s) hq1).trans ?_
          rw [hend_norm, hend_norm]
          have h8 : 8 * a ^ ((2 : ℝ) / 3) * C_v ≤ 8 * C_amp * b ^ (-((2 : ℝ) / 3)) * C_v := by
            have := mul_le_mul_of_nonneg_left (ha_le_b.trans (le_mul_of_one_le_left hb_rpow_nn hCamp_ge1)) (by norm_num : (0 : ℝ) ≤ 8)
            exact (mul_le_mul_of_nonneg_right this hCv0).trans_eq (by ring)
          have hm := mul_le_mul_of_nonneg_left htv (show 0 ≤ 4 * (a ^ ((2 : ℝ) / 3) + a ^ ((2 : ℝ) / 3)) by positivity)
          have ha_nn := Real.rpow_nonneg ha.le ((2 : ℝ) / 3); have htl_nn := (tailL_pos ha.le t).le
          calc _ ≤ (8 * C_amp + 8 * a ^ ((2 : ℝ) / 3) * C_v) * a ^ ((2 : ℝ) / 3) * tailL a t := by linarith
            _ ≤ C_f * a ^ ((2 : ℝ) / 3) * tailL a t :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C_f]; linarith) ha_nn) htl_nn
        refine ⟨hCf_nn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← (hend_eq (vEndIter a (Real.pi / 3 : ℂ) m)).1]
          refine (norm_forcePair_le (hp_b1 m s)).trans ?_
          rw [hend_norm, hend_norm]
          have hCf8 : 8 ≤ C_f := by dsimp [C_f]; have h0 : 0 ≤ 8 * C_amp * b ^ (-((2 : ℝ) / 3)) * C_v := (by positivity); linarith
          calc 4 * (a ^ ((2 : ℝ) / 3) + a ^ ((2 : ℝ) / 3)) = 8 * a ^ ((2 : ℝ) / 3) := by ring
            _ ≤ C_f * a ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_right hCf8 (Real.rpow_nonneg ha.le _)
        · rw [← (hend_eq (vEndIter a (-(Real.pi / 3 : ℂ)) m)).2]
          refine (norm_forcePair_le (hn_b1 m s)).trans ?_
          rw [hend_norm, hend_norm]
          have hCf8 : 8 ≤ C_f := by dsimp [C_f]; have h0 : 0 ≤ 8 * C_amp * b ^ (-((2 : ℝ) / 3)) * C_v := (by positivity); linarith
          calc 4 * (a ^ ((2 : ℝ) / 3) + a ^ ((2 : ℝ) / 3)) = 8 * a ^ ((2 : ℝ) / 3) := by ring
            _ ≤ C_f * a ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_right hCf8 (Real.rpow_nonneg ha.le _)
        · intro U hU; unfold forcePair
          exact continuousOn_const.mul
            (((continuousOn_const.mul (hAE.cont hU)).mul
              (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ((ih s).cont hU)))).sub
            ((continuousOn_const.mul (hBE.cont hU)).mul
              (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ((ih s).cont hU)))))
        · intro U hU; unfold forcePair
          exact (differentiableOn_const _).mul
            ((((differentiableOn_const _).mul (hAE.holo hU)).mul
              (((differentiableOn_const _).mul ((ih s).holo hU)).cexp)).sub
            (((differentiableOn_const _).mul (hBE.holo hU)).mul
              (((differentiableOn_const _).mul ((ih s).holo hU)).cexp)))
        · intro U hU t ht
          have hr_nn := Real.rpow_nonneg (rhoS_pos ha hb1 hab ht).le (-((2 : ℝ) / 3))
          refine (norm_forcePair_le (hv1 hU t ht s)).trans ?_
          have hAB := add_le_add (hAE.val hU t ht) (hBE.val hU t ht)
          have h8C : 8 * C_amp ≤ C_f := by dsimp [C_f]; have h0 : 0 ≤ 8 * C_amp * b ^ (-((2 : ℝ) / 3)) * C_v := (by positivity); linarith
          calc 4 * (‖ampA a U t‖ + ‖ampB a U t‖) ≤ (8 * C_amp) * (rhoS a t) ^ (-((2 : ℝ) / 3)) := by linarith
            _ ≤ C_f * (rhoS a t) ^ (-((2 : ℝ) / 3)) := mul_le_mul_of_nonneg_right h8C hr_nn
        · intro U hU t ht hat
          rw [← (hend_eq (vEndIter a (Real.pi / 3 : ℂ) m)).1]
          exact htail_gen hU ht (hp_b1 m s) (hAE.tail_p hU t ht hat) (hBE.tail_p hU t ht hat) ((ih s).tail_p hU t ht hat)
        · intro U hU t ht hat
          rw [← (hend_eq (vEndIter a (-(Real.pi / 3 : ℂ)) m)).2]
          have ht_n := htail_gen (σ := -1) hU ht (hn_b1 m s) (hAE.tail_n hU t ht hat)
            (by simpa [neg_neg] using hBE.tail_n hU t ht hat) ((ih s).tail_n hU t ht hat)
          rwa [neg_neg] at ht_n
        · intro U₁ U₂ M hU₁ hU₂ hM hD t ht
          refine (norm_forcePair_sub_le (hv1 hU₁ t ht s) (hv1 hU₂ t ht s)).trans ?_
          have h1 := add_le_add (hAE.var hU₁ hU₂ hM hD t ht) (hBE.var hU₁ hU₂ hM hD t ht)
          have h2 := add_le_add (hAE.val hU₂ t ht) (hBE.val hU₂ t ht)
          have hr_pos := rhoS_pos ha hb1 hab ht
          have hr_b : (rhoS a t) ^ (-((2 : ℝ) / 3)) ≤ b ^ (-((2 : ℝ) / 3)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (b_le_rhoS ha hab ht) (by norm_num)
          have h4AB : 4 * (‖ampA a U₂ t‖ + ‖ampB a U₂ t‖) ≤ 8 * C_amp * b ^ (-((2 : ℝ) / 3)) :=
            (by linarith : 4 * (‖ampA a U₂ t‖ + ‖ampB a U₂ t‖) ≤ 8 * C_amp * (rhoS a t) ^ (-((2 : ℝ) / 3))).trans
              (mul_le_mul_of_nonneg_left hr_b (by positivity))
          have hprod : 4 * (‖ampA a U₂ t‖ + ‖ampB a U₂ t‖) * ‖vIter P a U₁ m t s - vIter P a U₂ m t s‖ ≤
              (8 * C_amp * b ^ (-((2 : ℝ) / 3)) * C_v) * M * (rhoS a t) ^ (-((2 : ℝ) / 3 + 4 / 3)) * tailL a t :=
            (mul_le_mul h4AB ((ih s).var hU₁ hU₂ hM hD t ht) (norm_nonneg _) (by positivity)).trans_eq (by ring)
          calc _ ≤ (8 * C_amp + 8 * C_amp * b ^ (-((2 : ℝ) / 3)) * C_v) * M *
                (rhoS a t) ^ (-((2 : ℝ) / 3 + 4 / 3)) * tailL a t := by linarith
            _ ≤ (C_f * M) * (rhoS a t) ^ (-((2 : ℝ) / 3 + 4 / 3)) * tailL a t :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by dsimp [C_f]; linarith) hM) (Real.rpow_nonneg hr_pos.le _))
                  (tailL_pos ha.le t).le
      intro r
      have hop := (hBe ha ha1 hb1 hab hf_ev r).const_mul (-1 : ℂ)
      rw [norm_neg, norm_one, one_mul] at hop
      simp only [neg_one_mul] at hop
      exact hop.mono_const ha hb1 hab hBe_Cf
  have hstep_lip : ∀ {U}, MemUBall a b R_u U → ∀ {w₁ w₂ : ℂ → ZMod 3 → ℂ} {D : ℝ},
      0 ≤ D →
      (∀ s, ContinuousOn (fun z => w₁ z s) (stripS a b)) → (∀ s, ContinuousOn (fun z => w₂ z s) (stripS a b)) →
      (∀ z ∈ stripS a b, ∀ s, ‖w₁ z s‖ ≤ 1) → (∀ z ∈ stripS a b, ∀ s, ‖w₂ z s‖ ≤ 1) →
      (∀ z ∈ stripS a b, ∀ s, ‖w₁ z s - w₂ z s‖ ≤ D) →
      ∀ t ∈ stripS a b, ∀ r : ZMod 3, ‖vStep P a U w₁ t r - vStep P a U w₂ t r‖ ≤ (1 / 2 : ℝ) * D := by
    intro U hU w₁ w₂ D hD hc₁ hc₂ hb₁ hb₂ hdiff t ht r
    have hf_cont : ∀ (w : ℂ → ZMod 3 → ℂ), (∀ s, ContinuousOn (fun z => w z s) (stripS a b)) →
        ∀ s, ContinuousOn (fun z => forcePair (ampA a U z) (ampB a U z) s (w z s)) (stripS a b) := fun w hc s => by
      unfold forcePair
      exact continuousOn_const.mul
        (((continuousOn_const.mul (hAE.cont hU)).mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (hc s)))).sub
        ((continuousOn_const.mul (hBE.cont hU)).mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (hc s)))))
    have hAB_unif : ∀ z ∈ stripS a b, ‖ampA a U z‖ + ‖ampB a U z‖ ≤ 2 * C_amp * b ^ (-((2 : ℝ) / 3)) := fun z hz =>
      (by linarith [hAE.val hU z hz, hBE.val hU z hz] : ‖ampA a U z‖ + ‖ampB a U z‖ ≤ 2 * C_amp * (rhoS a z) ^ (-((2 : ℝ) / 3))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (b_le_rhoS ha hab hz) (by norm_num)) (by positivity))
    have hf_bd : ∀ (w : ℂ → ZMod 3 → ℂ), (∀ z ∈ stripS a b, ∀ s, ‖w z s‖ ≤ 1) →
        ∀ z ∈ stripS a b, ∀ s, ‖forcePair (ampA a U z) (ampB a U z) s (w z s)‖ ≤ 8 * C_amp * b ^ (-((2 : ℝ) / 3)) :=
      fun w hb z hz s => (norm_forcePair_le (hb z hz s)).trans (by linarith [hAB_unif z hz])
    unfold vStep
    rw [show -opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (w₁ z s)) t r -
          -opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (w₂ z s)) t r =
        -(opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (w₁ z s)) t r -
          opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (w₂ z s)) t r) by ring,
      norm_neg, opB_sub_eq P (hf_cont w₁ hc₁) (hf_cont w₂ hc₂) (hf_bd w₁ hb₁) (hf_bd w₂ hb₂) ht r]
    have hdf : ∀ z ∈ stripS a b, ∀ s,
        ‖forcePair (ampA a U z) (ampB a U z) s (w₁ z s) - forcePair (ampA a U z) (ampB a U z) s (w₂ z s)‖ ≤
          (8 * C_amp * b ^ (-((2 : ℝ) / 3))) * D := fun z hz s => by
      have hb := norm_forcePair_sub_le (r := s) (A₁ := ampA a U z) (B₁ := ampB a U z)
        (A₂ := ampA a U z) (B₂ := ampB a U z) (hb₁ z hz s) (hb₂ z hz s)
      rw [sub_self, sub_self, norm_zero, add_zero, mul_zero, zero_add] at hb
      exact hb.trans (mul_le_mul (by linarith [hAB_unif z hz]) (hdiff z hz s) (norm_nonneg _) (by positivity))
    calc _ ≤ C_B0 * ((8 * C_amp * b ^ (-((2 : ℝ) / 3))) * D) := hB0 ha hb1 hab (by positivity) hdf t ht r
      _ = (C_B0 * (8 * C_amp * b ^ (-((2 : ℝ) / 3)))) * D := by ring
      _ ≤ (1 / 2 : ℝ) * D := mul_le_mul_of_nonneg_right hB0_lip hD
  have hiter_b1 : ∀ {U}, MemUBall a b R_u U → ∀ m t, t ∈ stripS a b → ∀ r, ‖vIter P a U m t r‖ ≤ 1 :=
    fun {U} hU m t ht r =>
      ((hiter_ev m r).val hU t ht).trans
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (b_le_rhoS ha hab ht) (by norm_num)) hCv0).trans hCv_b1)
  have hiter_step : ∀ {U}, MemUBall a b R_u U → ∀ m : ℕ, ∀ t ∈ stripS a b, ∀ r : ZMod 3,
      ‖vIter P a U (m + 1) t r - vIter P a U m t r‖ ≤ (1 / 2 : ℝ) ^ m := by
    intro U hU m; induction m with
    | zero => intro t ht r; rw [pow_zero, vIter, sub_zero]; exact hiter_b1 hU 1 t ht r
    | succ m ih =>
      intro t ht r; rw [pow_succ']
      exact hstep_lip hU (by positivity) (fun s => (hiter_ev (m + 1) s).cont hU)
        (fun s => (hiter_ev m s).cont hU) (hiter_b1 hU (m + 1)) (hiter_b1 hU m) ih t ht r
  have hiter_cauchy : ∀ {U}, MemUBall a b R_u U → ∀ m k : ℕ, ∀ t ∈ stripS a b, ∀ r : ZMod 3,
      ‖vIter P a U (m + k) t r - vIter P a U m t r‖ ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro U hU m k t ht r
    have hsum : ∀ n : ℕ, ‖vIter P a U (m + n) t r - vIter P a U m t r‖ ≤
        2 * (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ n) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [show m + (n + 1) = (m + n) + 1 by omega,
          show vIter P a U (m + n + 1) t r - vIter P a U m t r =
            (vIter P a U (m + n + 1) t r - vIter P a U (m + n) t r) +
            (vIter P a U (m + n) t r - vIter P a U m t r) by ring]
        have hs := hiter_step hU (m + n) t ht r; rw [pow_add] at hs
        calc _ ≤ (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ n + 2 * (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ n) :=
              (norm_add_le _ _).trans (add_le_add hs ih)
          _ = 2 * (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) := by ring
          _ = _ := by rw [← pow_succ]
    have hnn := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)
    exact (hsum k).trans (by linarith)
  have hconv_unif : ∀ {U}, MemUBall a b R_u U →
      (∀ t ∈ stripS a b, ∀ r : ZMod 3, Tendsto (fun m => vIter P a U m t r) atTop (𝓝 (vSol P a U t r))) ∧
      (∀ m : ℕ, ∀ t ∈ stripS a b, ∀ r : ZMod 3, ‖vSol P a U t r - vIter P a U m t r‖ ≤ 2 * (1 / 2 : ℝ) ^ m) ∧
      (∀ r : ZMod 3, ContinuousOn (fun t => vSol P a U t r) (stripS a b)) ∧
      (∀ r : ZMod 3, DifferentiableOn ℂ (fun t => vSol P a U t r) (openStripS a b)) := by
    intro U hU
    have hpt : ∀ t ∈ stripS a b, ∀ r : ZMod 3,
        Tendsto (fun m => vIter P a U m t r) atTop (𝓝 (vSol P a U t r)) := fun t ht r => by
      have hcau : CauchySeq (fun m => vIter P a U m t r) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨N, fun m hm n hn => ?_⟩; rw [dist_eq_norm]
        rcases le_total m n with hmn | hnm
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; rw [norm_sub_rev]
          have hp : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
          linarith [hiter_cauchy hU m k t ht r]
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
          have hp : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
          linarith [hiter_cauchy hU n k t ht r]
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
      rwa [vSol, hy.limUnder_eq]
    have hrate : ∀ m : ℕ, ∀ t ∈ stripS a b, ∀ r : ZMod 3,
        ‖vSol P a U t r - vIter P a U m t r‖ ≤ 2 * (1 / 2 : ℝ) ^ m := fun m t ht r =>
      le_of_tendsto ((((hpt t ht r).comp (tendsto_add_atTop_nat m)).sub_const _).norm)
        (Eventually.of_forall fun k => by simpa [add_comm] using hiter_cauchy hU m k t ht r)
    have hunif : ∀ r : ZMod 3, TendstoUniformlyOn (fun m t => vIter P a U m t r)
        (fun t => vSol P a U t r) atTop (stripS a b) := fun r => by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
      refine Filter.eventually_atTop.mpr ⟨N, fun m hm t ht => ?_⟩; rw [dist_eq_norm]
      have hp : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      linarith [hrate m t ht r]
    refine ⟨hpt, hrate, fun r => (hunif r).continuousOn (Eventually.of_forall fun m => (hiter_ev m r).cont hU).frequently,
      fun r => ((hunif r).mono (openStripS_props ha hab).2.2.2.2).tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun m => (hiter_ev m r).holo hU) (openStripS_props ha hab).2.1⟩
  have hv_ev : ∀ r : ZMod 3, EndValSpec a b R_u ((2 : ℝ) / 3) C_v (vEndPos a r) (vEndNeg a r)
      (fun U t => vSol P a U t r) := fun r =>
    ⟨hCv0, le_of_tendsto (hp_lim r).norm (Eventually.of_forall fun m => (hiter_ev m r).end_pos),
      le_of_tendsto (hn_lim r).norm (Eventually.of_forall fun m => (hiter_ev m r).end_neg),
      fun {_} hU => (hconv_unif hU).2.2.1 r, fun {_} hU => (hconv_unif hU).2.2.2 r,
      fun {_} hU t ht => le_of_tendsto ((hconv_unif hU).1 t ht r).norm
        (Eventually.of_forall fun m => (hiter_ev m r).val hU t ht),
      fun {_} hU t ht hat => le_of_tendsto (((hconv_unif hU).1 t ht r).sub (hp_lim r)).norm
        (Eventually.of_forall fun m => (hiter_ev m r).tail_p hU t ht hat),
      fun {_} hU t ht hat => le_of_tendsto (((hconv_unif hU).1 t ht r).sub (hn_lim r)).norm
        (Eventually.of_forall fun m => (hiter_ev m r).tail_n hU t ht hat),
      fun {_ _ _} hU₁ hU₂ hM hD t ht =>
        le_of_tendsto (((hconv_unif hU₁).1 t ht r).sub ((hconv_unif hU₂).1 t ht r)).norm
          (Eventually.of_forall fun m => (hiter_ev m r).var hU₁ hU₂ hM hD t ht)⟩
  refine ⟨hv_ev, fun {U} hU => ?_⟩
  have hv1 : ∀ t ∈ stripS a b, ∀ r : ZMod 3, ‖vSol P a U t r‖ ≤ 1 := fun t ht r =>
    le_of_tendsto ((hconv_unif hU).1 t ht r).norm (Eventually.of_forall fun m => hiter_b1 hU m t ht r)
  have hfix : ∀ t ∈ stripS a b, ∀ r : ZMod 3, vSol P a U t r = vStep P a U (vSol P a U) t r := fun t ht r => by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hlim0 : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
      have h1 := ((h0.comp (tendsto_add_atTop_nat 1)).const_mul 2).add ((h0.const_mul 2).const_mul (1 / 2))
      simpa only [Function.comp_apply, mul_zero, add_zero] using h1
    have hle0 : ‖vSol P a U t r - vStep P a U (vSol P a U) t r‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (Eventually.of_forall fun m => ?_)
      rw [show vSol P a U t r - vStep P a U (vSol P a U) t r =
        (vSol P a U t r - vIter P a U (m + 1) t r) + (vStep P a U (vIter P a U m) t r - vStep P a U (vSol P a U) t r) by
        unfold vIter; ring]
      refine (norm_add_le _ _).trans (add_le_add ((hconv_unif hU).2.1 (m + 1) t ht r) ?_)
      refine hstep_lip hU (by positivity) (fun s => (hiter_ev m s).cont hU) (hconv_unif hU).2.2.1
        (hiter_b1 hU m) hv1 (fun z hz s => by rw [norm_sub_rev]; exact (hconv_unif hU).2.1 m z hz s) t ht r
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
  have havg : ∀ t ∈ stripS a b, avg3 (vSol P a U t) = 0 := fun t ht => by
    have heq : vSol P a U t = fun r => -opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (vSol P a U z s)) t r := by
      ext r; exact hfix t ht r
    rw [heq, show avg3 (fun r => -opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (vSol P a U z s)) t r) =
      -avg3 (opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (vSol P a U z s)) t) by dsimp [avg3]; ring,
      (opB_props P _).2.1 t, neg_zero]
  have huniq : ∀ w : ℂ → ZMod 3 → ℂ, (∀ s, ContinuousOn (fun z => w z s) (stripS a b)) →
      (∀ z ∈ stripS a b, ∀ s, ‖w z s‖ ≤ 1) → (∀ z ∈ stripS a b, ∀ s, w z s = vStep P a U w z s) →
      ∀ t ∈ stripS a b, ∀ r, w t r = vSol P a U t r := fun w hwc hwb hwfix => by
    have hpow : ∀ k : ℕ, ∀ z ∈ stripS a b, ∀ s : ZMod 3, ‖w z s - vSol P a U z s‖ ≤ 2 * (1 / 2 : ℝ) ^ k := by
      intro k; induction k with
      | zero => intro z hz s; rw [pow_zero, mul_one]; exact (norm_sub_le _ _).trans (by linarith [hwb z hz s, hv1 z hz s])
      | succ k ih =>
        intro z hz s; rw [hwfix z hz s, hfix z hz s, pow_succ]
        exact (hstep_lip hU (by positivity) hwc (hconv_unif hU).2.2.1 hwb hv1 ih z hz s).trans_eq (by ring)
    intro t ht r
    have hle0 : ‖w t r - vSol P a U t r‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2) (Eventually.of_forall fun k => hpow k t ht r)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
  refine ⟨hv1, (hconv_unif hU).2.1, hfix, havg, huniq, fun hodd hreal => ?_⟩
  obtain ⟨hAB_odd, _, hfp_real⟩ := ampA_ampB_symmetries ha hb1 hodd hreal
  have hiter_symm : ∀ m : ℕ, (∀ t ∈ stripS a b, ∀ r : ZMod 3, vIter P a U m (-t) (-r) = -vIter P a U m t r) ∧
      (∀ (x : ℝ) (r : ZMod 3), (vIter P a U m (x : ℂ) r).im = 0) := by
    intro m; induction m with
    | zero => exact ⟨fun _ _ _ => by simp [vIter], fun _ _ => by simp [vIter]⟩
    | succ m ih =>
      refine ⟨fun t ht r => ?_, fun x r => ?_⟩
      · change -opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (vIter P a U m z s)) (-t) (-r) =
          -(-opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (vIter P a U m z s)) t r)
        rw [opB_odd_strip P (fun z hz s => by
          rw [ih.1 z hz s, (hAB_odd z hz).1, (hAB_odd z hz).2]; unfold forcePair
          simp only [neg_neg, mul_neg, neg_mul]; ring) ht r]
      · change (-opB P (fun z s => forcePair (ampA a U z) (ampB a U z) s (vIter P a U m z s)) (x : ℂ) r).im = 0
        rw [Complex.neg_im, neg_eq_zero]
        refine (opB_props P _).2.2.2 (fun y s => ?_) x r
        rw [hfp_real y s (vIter P a U m (y : ℂ) s)]
        have hUr : (U.1 (y : ℂ)).im = 0 := by have := congrArg Complex.im (hreal y); simp at this; linarith
        have harg : phase3 s (fStrip a (y : ℂ) + U.1 (y : ℂ)) + vIter P a U m (y : ℂ) s =
            (((s.val : ℝ) * omega3 + (4 * Real.arctan (Real.exp (a * y)) - Real.pi) / 3 +
              (U.1 (y : ℂ)).re + (vIter P a U m (y : ℂ) s).re : ℝ) : ℂ) := by
          apply Complex.ext
          · simp [phase3, fStrip_ofReal]; ring
          · simp [phase3, fStrip_ofReal, hUr, ih.2 y s]
        rw [harg, ← Complex.ofReal_sin, ← Complex.ofReal_neg, ← Complex.ofReal_mul]; exact Complex.ofReal_im _
  refine ⟨fun t ht r => ?_, fun x r => ?_⟩
  · have hnt : -t ∈ stripS a b := by simpa [stripS] using ht
    exact tendsto_nhds_unique ((hconv_unif hU).1 (-t) hnt (-r))
      (by simpa [fun m => (hiter_symm m).1 t ht r] using ((hconv_unif hU).1 t ht r).neg)
  · have hx : (x : ℂ) ∈ stripS a b := by simp [stripS]; linarith [(openStripS_props ha hab).1]
    have h1 : Tendsto (fun m => (vIter P a U m (x : ℂ) r).im) atTop (𝓝 (vSol P a U (x : ℂ) r).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp ((hconv_unif hU).1 (x : ℂ) hx r)
    have h2 : Tendsto (fun m => (vIter P a U m (x : ℂ) r).im) atTop (𝓝 0) := by
      simpa only [fun m => (hiter_symm m).2 x r] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    exact tendsto_nhds_unique h1 h2

end R01
end Splitting
end SmallParameterStandardMap
