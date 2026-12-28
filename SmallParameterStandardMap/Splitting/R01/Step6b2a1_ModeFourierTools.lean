module

public import SmallParameterStandardMap.Splitting.R01.Step5d4c2d_UhpSmallZ
public import SmallParameterStandardMap.Splitting.R01.Step6b1_GammaAndFourierInv

@[expose] public section

/-!
# `R01` Stage 6b2a1: Mode-3 Fourier Tools, `posConv` Continuity, and `(hG_r01, hU_r01)`

Proves:
1. `eMode3_mul_shift`, `mode3_mul_eq_conv`: mode-3 discrete Fourier shift and convolution identities.
2. `mode3_conj_refl`, `r01Hat_real_of_conj_refl`, `r01Hat_norm_le_integral_norm`: reality and `L^∞` bound for `r01Hat`.
3. `posConv_continuous`: continuity on `ℝ` of `posConv h₁ h₂` for bounded `h₁` and `O(s^{-1/3} + 1)` `h₂`.
4. Definitions of the `L¹(ℝ)` UHP Fourier transforms `hG_r01`, `hU_r01` and `mode3_U0Sol_eq_v'_of_ne_zero`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

/-! ## 1. Mode-3 algebra and reality of `r01Hat` under reflection symmetry -/

lemma eMode3_mul_shift (l r : ZMod 3) :
    eMode3 (-(l * r)) * eMode3 r = eMode3 (-((l - 1) * r)) := by
  have hrt3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  revert l r
  refine zmod3_cases _ ?_ ?_ ?_ <;> refine zmod3_cases _ ?_ ?_ ?_ <;>
    simp only [eMode3_vals, mul_zero, zero_mul, neg_zero, one_mul, mul_one,
      show (0 - 1 : ZMod 3) = 2 by decide, show (1 - 1 : ZMod 3) = 0 by decide,
      show (2 - 1 : ZMod 3) = 1 by decide, show (-(1 : ZMod 3)) = 2 by decide,
      show (-(2 : ZMod 3)) = 1 by decide, show (2 * 2 : ZMod 3) = 1 by decide] <;>
    (ring_nf; try rw [Complex.I_sq]; try rw [hrt3]; ring)

lemma mode3_mul_eq_conv (a b : ZMod 3 → ℂ) (l : ZMod 3) :
    mode3 (fun r => a r * b r) l = ∑ j : ZMod 3, mode3 a j * mode3 b (l - j) := by
  have ha := congrFun (mode3_synth3_identities 1 a 0).2.1
  have hb := congrFun (mode3_synth3_identities 1 b 0).2.1
  let a0 := mode3 a 0; let a1 := mode3 a 1; let a2 := mode3 a 2
  let b0 := mode3 b 0; let b1 := mode3 b 1; let b2 := mode3 b 2
  have ha' : ∀ r, a r = a0 + a1 * eMode3 r + a2 * eMode3 (2 * r) := fun r => by
    have h := (ha r).symm; dsimp [synth3] at h
    rw [zero_mul, (eMode3_vals).1, one_mul, one_mul] at h
    dsimp [a0, a1, a2]; linear_combination h
  have hb' : ∀ r, b r = b0 + b1 * eMode3 r + b2 * eMode3 (2 * r) := fun r => by
    have h := (hb r).symm; dsimp [synth3] at h
    rw [zero_mul, (eMode3_vals).1, one_mul, one_mul] at h
    dsimp [b0, b1, b2]; linear_combination h
  have hsum : (∑ j : ZMod 3, mode3 a j * mode3 b (l - j)) =
      a0 * mode3 b (l - 0) + a1 * mode3 b (l - 1) + a2 * mode3 b (l - 2) := by
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp [a0, a1, a2]; ring
  rw [hsum]
  obtain ⟨e0, e1, e2⟩ := eMode3_vals
  have hrt3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  clear hsum
  revert l; refine zmod3_cases _ ?_ ?_ ?_
  · change (eMode3 (-(0 * 0)) * (a 0 * b 0) + eMode3 (-(0 * 1)) * (a 1 * b 1) +
        eMode3 (-(0 * 2)) * (a 2 * b 2)) / 3 = a0 * b0 + a1 * b2 + a2 * b1
    rw [ha' 0, ha' 1, ha' 2, hb' 0, hb' 1, hb' 2]
    simp only [mul_zero, zero_mul, neg_zero, one_mul, mul_one, show (2 * 2 : ZMod 3) = 1 by decide, e0, e1, e2]
    ring_nf; simp only [Complex.I_sq, hrt3]; ring
  · change (eMode3 (-(1 * 0)) * (a 0 * b 0) + eMode3 (-(1 * 1)) * (a 1 * b 1) +
        eMode3 (-(1 * 2)) * (a 2 * b 2)) / 3 = a0 * b1 + a1 * b0 + a2 * b2
    rw [ha' 0, ha' 1, ha' 2, hb' 0, hb' 1, hb' 2]
    simp only [mul_zero, neg_zero, one_mul, mul_one, show (-(1 : ZMod 3)) = 2 by decide,
      show (-(2 : ZMod 3)) = 1 by decide, show (2 * 2 : ZMod 3) = 1 by decide, e0, e1, e2]
    ring_nf; simp only [Complex.I_sq, hrt3]; ring
  · change (eMode3 (-(2 * 0)) * (a 0 * b 0) + eMode3 (-(2 * 1)) * (a 1 * b 1) +
        eMode3 (-(2 * 2)) * (a 2 * b 2)) / 3 = a0 * b2 + a1 * b1 + a2 * b0
    rw [ha' 0, ha' 1, ha' 2, hb' 0, hb' 1, hb' 2]
    simp only [mul_zero, neg_zero, one_mul, mul_one, show (-(1 : ZMod 3)) = 2 by decide,
      show (-(2 : ZMod 3)) = 1 by decide, show (2 * 2 : ZMod 3) = 1 by decide, e0, e1, e2]
    ring_nf; simp only [Complex.I_sq, hrt3]; ring

lemma mode3_conj_refl {F : ℝ → ZMod 3 → ℂ}
    (hrefl : ∀ (x : ℝ) (r : ZMod 3), F (-x) (-r) = starRingEnd ℂ (F x r)) (x : ℝ) (l : ZMod 3) :
    mode3 (F (-x)) l = starRingEnd ℂ (mode3 (F x) l) := by
  have h1 : ∀ r : ZMod 3, F (-x) r = starRingEnd ℂ (F x (-r)) := fun r => by
    simpa [neg_neg] using hrefl x (-r)
  have hl1 : ∀ k : ZMod 3, -(k * 2) = k := by decide
  have hl2 : ∀ k : ZMod 3, -k = k * 2 := by decide
  unfold mode3
  rw [h1 0, h1 1, h1 2, map_div₀, map_add, map_add, map_mul, map_mul, map_mul, map_ofNat,
    conj_eMode3, conj_eMode3, conj_eMode3]
  simp only [neg_zero, show -(1 : ZMod 3) = 2 by decide, show -(2 : ZMod 3) = 1 by decide,
    mul_zero, mul_one, hl1 l, hl2 l]
  ring

lemma r01Hat_real_of_conj_refl {f : ℝ → ℂ} (hf : ∀ x : ℝ, f (-x) = starRingEnd ℂ (f x)) (ξ : ℝ) :
    (r01Hat f ξ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold r01Hat fourierIntegral
  rw [map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, ← integral_conj]
  congr 1
  rw [← MeasureTheory.integral_neg_eq_self (fun x : ℝ => f x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; rw [map_mul, ← hf x, ← Complex.exp_conj]
  congr 2; simp [Complex.conj_I, Complex.conj_ofReal]

lemma r01Hat_norm_le_integral_norm {f : ℝ → ℂ} (ξ : ℝ) :
    ‖r01Hat f ξ‖ ≤ (2 * Real.pi)⁻¹ * ∫ x : ℝ, ‖f x‖ := by
  unfold r01Hat fourierIntegral
  rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun x => ?_))) (by positivity)
  dsimp only
  rw [norm_mul, show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ## 2. Continuity of `posConv` on `ℝ` -/

private lemma integrableOn_sub_rpow_Ioo (ξ : ℝ) :
    IntegrableOn (fun s : ℝ => (ξ - s) ^ (-((1 : ℝ) / 3))) (Ioo (0 : ℝ) ξ) volume := by
  have h0 : IntegrableOn (fun u : ℝ => u ^ (-((1 : ℝ) / 3))) (Ioo (0 : ℝ) ξ) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ξ)
      (by norm_num : -(1 : ℝ) < -((1 : ℝ) / 3))).1).mono_set Ioo_subset_Ioc_self
  have hmp : MeasurePreserving (fun s : ℝ => ξ - s) volume volume :=
    Measure.measurePreserving_sub_left volume ξ
  have hpre : (fun s : ℝ => ξ - s) ⁻¹' Ioo (0 : ℝ) ξ = Ioo (0 : ℝ) ξ := by
    ext s; simp only [mem_preimage, mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have h1 : Integrable (((Ioo (0 : ℝ) ξ).indicator fun u : ℝ => u ^ (-((1 : ℝ) / 3))) ∘ fun s => ξ - s) volume :=
    (hmp.integrable_comp_emb (MeasurableEquiv.subLeft ξ).measurableEmbedding).mpr
      ((integrable_indicator_iff measurableSet_Ioo).mpr h0)
  rw [← integrable_indicator_iff measurableSet_Ioo]
  refine h1.congr (Eventually.of_forall fun s => ?_)
  dsimp [Function.comp]
  by_cases hs : s ∈ Ioo (0 : ℝ) ξ
  · have hs' : ξ - s ∈ Ioo (0 : ℝ) ξ := by rw [← hpre] at hs; exact hs
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
  · have hs' : ξ - s ∉ Ioo (0 : ℝ) ξ := by rw [← hpre] at hs; exact hs
    rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']

lemma posConv_continuous {h₁ h₂ : ℝ → ℂ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hc₁ : ContinuousOn h₁ (Ioi (0 : ℝ))) (hc₂ : ContinuousOn h₂ (Ioi (0 : ℝ)))
    (hb₁ : ∀ s : ℝ, 0 < s → ‖h₁ s‖ ≤ M₁)
    (hb₂ : ∀ s : ℝ, 0 < s → ‖h₂ s‖ ≤ M₂ * (s ^ (-((1 : ℝ) / 3)) + 1)) :
    Continuous (posConv h₁ h₂) := by
  have h13_int : IntegrableOn (fun t : ℝ => (1 - t) ^ (-((1 : ℝ) / 3)) + 1) (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_sub_rpow_Ioo 1).add (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hchg : ∀ {ξ : ℝ}, 0 < ξ → posConv h₁ h₂ ξ =
      (ξ : ℂ) * ∫ t in Ioo (0 : ℝ) 1, h₁ (ξ * t) * h₂ (ξ * (1 - t)) := fun {ξ} hξ => by
    unfold posConv; simp only [hξ, ↓reduceIte]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hξ.le]
    have hcomp := intervalIntegral.integral_comp_mul_left (f := fun s : ℝ => h₁ s * h₂ (ξ - s))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := ξ) hξ.ne'
    rw [mul_zero, mul_one] at hcomp
    have h1 : (∫ s in (0 : ℝ)..ξ, h₁ s * h₂ (ξ - s)) =
        ξ • ∫ t in (0 : ℝ)..1, h₁ (ξ * t) * h₂ (ξ - ξ * t) := by
      rw [hcomp, ← mul_smul, mul_inv_cancel₀ hξ.ne', one_smul]
    rw [h1, Complex.real_smul, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by rw [show ξ - ξ * t = ξ * (1 - t) by ring]
  rw [continuous_iff_continuousAt]; intro ξ₀
  rcases lt_trichotomy ξ₀ 0 with hlt | rfl | hgt
  · exact (continuousAt_const (y := (0 : ℂ))).congr (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun ξ hξ => by
      unfold posConv; simp [not_lt.mpr (le_of_lt (mem_Iio.mp hξ))])
  · rw [ContinuousAt, Metric.tendsto_nhds, show posConv h₁ h₂ 0 = 0 by simp [posConv]]
    intro ε hε
    have hlim0 : Tendsto (fun ξ : ℝ => M₁ * M₂ * ((3 / 2 : ℝ) * ξ ^ ((2 : ℝ) / 3) + ξ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hp : Tendsto (fun ξ : ℝ => ξ ^ ((2 : ℝ) / 3)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)] using
          (Real.continuousAt_rpow_const (0 : ℝ) ((2 : ℝ) / 3) (Or.inr (by norm_num))).tendsto
      simpa using ((hp.const_mul (3 / 2 : ℝ)).add tendsto_id).const_mul (M₁ * M₂)
    filter_upwards [Metric.tendsto_nhds.mp hlim0 ε hε] with ξ hξ
    rw [dist_eq_norm, sub_zero] at hξ ⊢
    by_cases hpos : 0 < ξ
    · unfold posConv; simp only [hpos, ↓reduceIte]
      have hdom_int : IntegrableOn (fun s : ℝ => M₁ * (M₂ * ((ξ - s) ^ (-((1 : ℝ) / 3)) + 1))) (Ioo (0 : ℝ) ξ) volume :=
        (((integrableOn_sub_rpow_Ioo ξ).add (integrableOn_const (hs := measure_Ioo_lt_top.ne))).const_mul M₂).const_mul M₁
      have hval : (∫ s in Ioo (0 : ℝ) ξ, M₁ * (M₂ * ((ξ - s) ^ (-((1 : ℝ) / 3)) + 1))) =
          M₁ * M₂ * ((3 / 2 : ℝ) * ξ ^ ((2 : ℝ) / 3) + ξ) := by
        rw [integral_const_mul, integral_const_mul, ← mul_assoc]
        congr 1
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpos.le]
        have hi1 : IntervalIntegrable (fun s : ℝ => (ξ - s) ^ (-((1 : ℝ) / 3))) volume 0 ξ := by
          have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ξ)
            (by norm_num : -(1 : ℝ) < -((1 : ℝ) / 3))).comp_sub_left ξ
          simpa using h.symm
        rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
          intervalIntegral.integral_comp_sub_left (fun u => u ^ (-((1 : ℝ) / 3))) ξ, sub_self, sub_zero,
          integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -((1 : ℝ) / 3))),
          Real.zero_rpow (by norm_num), sub_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
        norm_num; ring
      have hbd_ξ : ‖∫ s in Ioo (0 : ℝ) ξ, h₁ s * h₂ (ξ - s)‖ ≤ M₁ * M₂ * ((3 / 2 : ℝ) * ξ ^ ((2 : ℝ) / 3) + ξ) := by
        calc ‖∫ s in Ioo (0 : ℝ) ξ, h₁ s * h₂ (ξ - s)‖
            ≤ ∫ s in Ioo (0 : ℝ) ξ, ‖h₁ s * h₂ (ξ - s)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ s in Ioo (0 : ℝ) ξ, M₁ * (M₂ * ((ξ - s) ^ (-((1 : ℝ) / 3)) + 1)) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hdom_int
                (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
              dsimp only; rw [norm_mul]
              exact mul_le_mul (hb₁ s hs.1) (hb₂ (ξ - s) (sub_pos.mpr hs.2)) (norm_nonneg _) hM₁
          _ = M₁ * M₂ * ((3 / 2 : ℝ) * ξ ^ ((2 : ℝ) / 3) + ξ) := hval
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hξ
      exact hbd_ξ.trans_lt hξ
    · unfold posConv; simp only [hpos, ↓reduceIte, norm_zero]; exact hε
  · have hint_cont : ContinuousAt (fun ξ : ℝ => ∫ t in Ioo (0 : ℝ) 1, h₁ (ξ * t) * h₂ (ξ * (1 - t))) ξ₀ := by
      rw [ContinuousAt]
      let K : ℝ := M₁ * M₂ * max ((ξ₀ / 2) ^ (-((1 : ℝ) / 3))) 1
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t => K * ((1 - t) ^ (-((1 : ℝ) / 3)) + 1)) ?_ ?_ (h13_int.const_mul K) ?_
      · filter_upwards [Ioi_mem_nhds hgt] with ξ hξ
        have hξ_pos : 0 < ξ := hξ
        have hc : ContinuousOn (fun t : ℝ => h₁ (ξ * t) * h₂ (ξ * (1 - t))) (Ioo (0 : ℝ) 1) :=
          (hc₁.comp (continuous_const.mul continuous_id).continuousOn fun t (ht : t ∈ Ioo (0 : ℝ) 1) => mul_pos hξ_pos ht.1).mul
            (hc₂.comp (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
              fun t (ht : t ∈ Ioo (0 : ℝ) 1) => mul_pos hξ_pos (sub_pos.mpr ht.2))
        exact hc.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [Ioi_mem_nhds (by linarith : ξ₀ / 2 < ξ₀)] with ξ hξ
        have hξ_gt : ξ₀ / 2 < ξ := hξ
        have hξ_pos : 0 < ξ := by linarith
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
        rw [norm_mul]
        have h1 := hb₁ (ξ * t) (mul_pos hξ_pos ht.1)
        have h2 := hb₂ (ξ * (1 - t)) (mul_pos hξ_pos (sub_pos.mpr ht.2))
        rw [Real.mul_rpow hξ_pos.le (sub_pos.mpr ht.2).le] at h2
        have hξ_le : ξ ^ (-((1 : ℝ) / 3)) ≤ (ξ₀ / 2) ^ (-((1 : ℝ) / 3)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hξ_gt.le (by norm_num)
        have hmax1 : ξ ^ (-((1 : ℝ) / 3)) ≤ max ((ξ₀ / 2) ^ (-((1 : ℝ) / 3))) 1 := hξ_le.trans (le_max_left _ _)
        have hmax2 : (1 : ℝ) ≤ max ((ξ₀ / 2) ^ (-((1 : ℝ) / 3))) 1 := le_max_right _ _
        have hsum : ξ ^ (-((1 : ℝ) / 3)) * (1 - t) ^ (-((1 : ℝ) / 3)) + 1 ≤
            max ((ξ₀ / 2) ^ (-((1 : ℝ) / 3))) 1 * ((1 - t) ^ (-((1 : ℝ) / 3)) + 1) := by
          nlinarith [Real.rpow_nonneg (sub_pos.mpr ht.2).le (-((1 : ℝ) / 3))]
        calc ‖h₁ (ξ * t)‖ * ‖h₂ (ξ * (1 - t))‖
            ≤ M₁ * (M₂ * (ξ ^ (-((1 : ℝ) / 3)) * (1 - t) ^ (-((1 : ℝ) / 3)) + 1)) :=
              mul_le_mul h1 h2 (norm_nonneg _) hM₁
          _ ≤ M₁ * (M₂ * (max ((ξ₀ / 2) ^ (-((1 : ℝ) / 3))) 1 * ((1 - t) ^ (-((1 : ℝ) / 3)) + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hM₂) hM₁
          _ = K * ((1 - t) ^ (-((1 : ℝ) / 3)) + 1) := by dsimp [K]; ring
      · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
        have h1 : ContinuousAt (fun ξ : ℝ => h₁ (ξ * t)) ξ₀ :=
          ContinuousAt.comp (g := h₁) (f := fun ξ : ℝ => ξ * t)
            (hc₁.continuousAt (Ioi_mem_nhds (mul_pos hgt ht.1)))
            (continuous_id.mul continuous_const).continuousAt
        have h2 : ContinuousAt (fun ξ : ℝ => h₂ (ξ * (1 - t))) ξ₀ :=
          ContinuousAt.comp (g := h₂) (f := fun ξ : ℝ => ξ * (1 - t))
            (hc₂.continuousAt (Ioi_mem_nhds (mul_pos hgt (sub_pos.mpr ht.2))))
            (continuous_id.mul continuous_const).continuousAt
        exact (h1.mul h2).tendsto
    exact (Complex.continuous_ofReal.continuousAt.mul hint_cont).congr
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun ξ hξ => (hchg hξ).symm)

/-! ## 3. Exact UHP Fourier transforms `(hG_r01, hU_r01)` -/

noncomputable def hG_r01 (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (b : ℝ) (l : ZMod 3) (ξ : ℝ) : ℂ :=
  let P := r01KernelPack eps heps
  if l = 1 then
    (((4 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) * gammaKern b (2 / 3) ξ +
      r01Hat (fun x => mode3 (G0Sol P b (x : ℂ)) 1 - zPowUhp b (x : ℂ)) ξ
  else
    r01Hat (fun x => mode3 (G0Sol P b (x : ℂ)) l) ξ

noncomputable def hU_r01 (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (b : ℝ) (l : ZMod 3) (ξ : ℝ) : ℂ :=
  let P := r01KernelPack eps heps
  if l = 0 then
    (2 / 3 : ℂ) * gammaKern b 1 ξ + r01Hat (fun x => u0Sol' P b (x : ℂ)) ξ
  else
    r01Hat (fun x => mode3 (U0Sol P b (x : ℂ)) l) ξ

lemma mode3_U0Sol_eq_v'_of_ne_zero {eps : ℝ} (P : ModifiedKernelPack eps) (b : ℝ) (s : ℂ)
    {l : ZMod 3} (hl : l ≠ 0) :
    mode3 (U0Sol P b s) l = mode3 (fun r => deriv (fun w => v0Sol P b (u0Sol P b) w r) s) l := by
  have hcases : ∀ k : ZMod 3, k ≠ 0 → k = 1 ∨ k = 2 := by decide
  obtain ⟨e0, e1, e2⟩ := eMode3_vals
  rcases hcases l hl with rfl | rfl <;>
    (unfold mode3 U0Sol; simp only [mul_zero, one_mul, mul_one, neg_zero, show (-(1 : ZMod 3)) = 2 by decide,
      show (-(2 : ZMod 3)) = 1 by decide, show (2 * 2 : ZMod 3) = 1 by decide, e0, e1, e2]; ring)

end R01
end Splitting
end SmallParameterStandardMap
